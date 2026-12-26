"""Hermetic numerical checks for the relative anti-concentration paper.

Three independent families of checks, standard library only:
  1. the weighted characteristic-function bound, by enumeration;
  2. a centred skewed law, with exact binomial double sums;
  3. a heavy-tailed law, by Fourier inversion of the two sums.
"""

# Standard Library
from cmath import exp as cexp
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from itertools import product
import json
from math import (atan, comb, cos, exp, factorial, gamma, log, log1p, pi,
                  sin, sqrt)
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent


def round_down(val, places):
    """Outward-safe floor to `places` decimal digits."""
    step = Decimal(10)**(-places)
    return float(Decimal.from_float(val).quantize(step, rounding=ROUND_FLOOR))


def steady(val):
    """The same data with 12 significant digits in every float.

    The last digits of a sum of sines and exponentials depend on the
    machine's mathematical library. The printed values are rounded
    outward from the unrounded ones, before this.
    """
    if isinstance(val, float):
        return float(f'{val:.12g}')
    if isinstance(val, dict):
        return {k: steady(v) for k, v in val.items()}
    if isinstance(val, (list, tuple)):
        return [steady(v) for v in val]
    return val


def round_up(val, places):
    """Outward-safe ceiling to `places` decimal digits."""
    step = Decimal(10)**(-places)
    return float(
        Decimal.from_float(val).quantize(step, rounding=ROUND_CEILING))


# ---- 1. the weighted characteristic-function bound -----------------------
def unit(vec):
    norm = sqrt(sum(x * x for x in vec))
    return [x / norm for x in vec]


def weighted_fourier(law, a, v, t):
    """Return |E[(1+T^2) e(tS)]|, U and min |phi_j|, over all atoms."""
    phi = [sum(p * cexp(2j * pi * t * x * c) for x, p in law) for c in a]
    u = sum(1 - abs(z)**2 for z in phi)
    total = 0j
    for atoms in product(law, repeat=len(a)):
        mass = 1.0
        s = w = 0.0
        for (x, p), c, d in zip(atoms, a, v):
            mass *= p
            s += x * c
            w += x * d
        total += mass * (1 + w * w) * cexp(2j * pi * t * s)
    return abs(total), u, min(abs(z) for z in phi)


def fourier_trials():
    laws = [
        [(-1, 2 / 3), (2, 1 / 3)],
        [(-1, 1 / 2), (1, 1 / 2)],
        [(-1, 9 / 10), (9, 1 / 10)],
    ]
    pairs = [
        ([1, 1, 1, 1, 1], [1, -1, 1, -1, 1]),
        ([1, 2, 4, 8, 16], [5, 3, 2, -1, 1]),
        ([1, 1, 2, 3, 5], [1, 1, 2, 3, 5]),
        ([1, 0, 0, 0, 0], [0, 0, 1, 1, 0]),
    ]
    trials, zeros, worst, capped = 0, 0, 0.0, True
    for law in laws:
        var = sum(x * x * p for x, p in law)
        for a, v in pairs:
            norm = sqrt(sum(x * x for x in a))
            for i in range(33):
                # t = i |a| / 16, so every entry of t a is in Z/16.
                t = i * norm / 16
                lhs, u, low = weighted_fourier(law, unit(a), unit(v), t)
                rhs = (exp(-u / 2) + var * exp((1 - u) / 2)
                       + var * u * exp(1 - u / 2))
                cap = (1 + var * (exp(0.5) + 4)) * exp(-u / 4)
                capped = capped and rhs <= cap * (1 + 1e-12)
                worst = max(worst, lhs / rhs)
                zeros += low < 1e-12
                trials += 1
    return trials, zeros, worst, capped


# ---- 2. a centred skewed law with finite variance ------------------------
def binomial_weights(k):
    """Exact integer weights for sum of k copies of X in {-1, 2}."""
    return [(-k + 3 * j, comb(k, j) << (k - j)) for j in range(k + 1)]


def skewed_probability(n, n_eps):
    """Exact P(|A+B| <= 2^(-i/2) |A-B|) for 0 <= i < n_eps, all atoms."""
    k = n // 2
    half = binomial_weights(k)
    counts = [0] * n_eps
    for x, wx in half:
        for y, wy in half:
            s2 = (x + y)**2
            w2 = (x - y)**2
            mass = wx * wy
            for i in range(n_eps):
                if (s2 << i) > w2:
                    break
                counts[i] += mass
    denom = 3**(2 * k)
    return [float(Fraction(c, denom)) for c in counts]


def flat_lcd(m, gam):
    """Essential LCD of the flat unit vector on m coordinates."""
    return max(10 / 11 * sqrt(m), sqrt(m) - gam)


def scan_flat_lcd(m, gam, steps):
    """Smallest grid point meeting the definition, found by scanning."""
    for i in range(1, steps + 1):
        x = 2 * i / steps
        dist = sqrt(m) * abs(x - round(x))
        if dist <= min(gam, x * sqrt(m) / 10) + 1e-12:
            return x * sqrt(m)
    return float('inf')


def lattice_distance(vec, t):
    """Distance from t * vec to the integer lattice."""
    return sqrt(sum((t * c - round(t * c))**2 for c in vec))


def lcd_curve(vec, gam, top, steps):
    """Sampled distances up to `top`, and the first admissible t."""
    curve, first = [], None
    for i in range(1, steps + 1):
        t = top * i / steps
        dist = lattice_distance(vec, t)
        curve.append((t, dist))
        if first is None and dist <= min(gam, t / 10):
            first = t
    return curve, first


# ---- 3. heavy tails ------------------------------------------------------
def deficit(t):
    """1 - E cos(t X) for the density (3/4)|x|^(-5/2) on |x| >= 1."""
    out = -1.5 * gamma(-1.5) * cos(3 * pi / 4) * t**1.5
    for k in range(1, 60):
        term = (-1)**k * t**(2 * k) / (factorial(2 * k) * (2 * k - 1.5))
        out += 1.5 * term
        if abs(term) < 1e-18 * out:
            break
    return out


def deficit_by_quadrature(t, steps=20000):
    """The same quantity from the density, with x = y^(-2)."""
    # E(1 - cos tX) = 3 int_0^1 y^2 (1 - cos(t / y^2)) dy.
    h = 1 / steps
    return 3 * h * sum(
        (h * (i + 0.5))**2 * (1 - cos(t / (h * (i + 0.5))**2))
        for i in range(steps))


def grid(top, count):
    """Simpson nodes and weights on [0, top]; the node 0 is dropped."""
    h = top / count
    return [(h * i, h / 3 * (1 if i == count else 4 if i % 2 else 2))
            for i in range(1, count + 1)]


def sum_transform(number, top=2.6, count=4800):
    """Nodes s and weights of the scaled sum of `number` power-law copies.

    The scaled sum is Z = number^(-2/3) (X_1 + ... + X_number), and s = w^2
    removes the square-root behaviour of the transform at the origin.
    """
    scale = float(number)**(-2 / 3)
    out = []
    for w, g in grid(top, count):
        gap = deficit(w * w * scale)
        char = 1 - gap
        if char == 0:
            continue
        power = number * (log1p(-gap) if gap < 0.5 else log(abs(char)))
        if power > -40:
            sign = -1 if char < 0 and number % 2 else 1
            out.append((w * w, g * 2 / w * sign * exp(power)))
    return out


def ball(nodes, rho):
    """P(|Z| <= rho) from (2/pi) int sin(rho s) phi(s) ds / s."""
    out = 2 / pi * sum(g * sin(rho * s) for s, g in nodes)
    return min(1.0, max(0.0, out))


def pair_bracket(left, right, ratio, rhos):
    """Lower and upper sums for P(|Z| <= ratio |Z'|), Z' split in cells."""
    far = [ball(right, r) for r in rhos]
    near = [ball(left, ratio * r) for r in rhos]
    cells = [(far[i + 1] - far[i], near[i], near[i + 1])
             for i in range(len(rhos) - 1)]
    low = sum(p * x for p, x, _ in cells) + near[-1] * (1 - far[-1])
    high = sum(p * y for p, _, y in cells) + near[0] * far[0] + 1 - far[-1]
    return low, high


def cauchy_pair(ratio):
    """Exact P(|Z| <= ratio |Z'|), independent Cauchy Z and Z', ratio > 1."""
    big = log(ratio)
    return 1 - 4 / pi**2 * sum(
        exp(-k * big) * (big / k + 1 / k**2) for k in range(1, 400, 2))


def main() -> None:
    em = Emitter()

    # 1. weighted characteristic function
    trials, zeros, worst, capped = fourier_trials()
    worst_up = round_up(worst, 3)
    em.check('weighted Fourier bound in every trial', worst <= 1 + 1e-9)
    em.check('bound is at most the exp(-U/4) form', capped)
    em.check('some trials have a vanishing factor', zeros > 0)
    em.check('fourier_worst rounds outward upward',
             Decimal(f'{worst_up:.3f}') >= Decimal.from_float(worst))
    em.emit('fourier_trials', trials,
            note='weighted characteristic-function trials')
    em.emit('fourier_zeros', zeros, note='trials with a vanishing factor')
    em.emit('fourier_worst', worst_up, fmt='.3f',
            note='outward-rounded upper bound on largest ratio over all trials')

    # 2. centred law with finite variance
    for m in (16, 64):
        for gam in (0.05 * sqrt(m), sqrt(m)):
            scan = scan_flat_lcd(m, gam, 22000)
            em.check(f'flat LCD formula, m={m}, gamma={gam:.1f}',
                     abs(scan - flat_lcd(m, gam)) <= 2 * sqrt(m) / 22000
                     + 1e-9)
    eps_list = [2**(-i / 2) for i in range(25)]
    sizes = (12, 48, 192, 768)
    skew, worst_skew = {}, 0.0
    for n in sizes:
        lcd = flat_lcd(n, sqrt(n))
        probs = skewed_probability(n, len(eps_list))
        top = max(p / (eps + 1 / lcd) for p, eps in zip(probs, eps_list))
        top_up = round_up(top, 3)
        em.check(f'skew_ratio_{n} rounds outward upward',
                 Decimal(f'{top_up:.3f}') >= Decimal.from_float(top))
        worst_skew = max(worst_skew, top)
        skew[n] = probs
        em.emit(f'skew_floor_{n}', probs[-1], fmt='.4f',
                note=f'exact probability at the smallest |b|, n={n}')
        em.emit(f'skew_lcd_{n}', 1 / lcd, fmt='.4f',
                note=f'reciprocal essential LCD, n={n}')
        em.emit(f'skew_quarter_{n}', probs[4], fmt='.4f',
                note=f'exact probability at |b| = 1/4, n={n}')
        em.emit(f'skew_ratio_{n}', top_up, fmt='.3f',
                note=f'outward-rounded upper bound on ratio to |b| + 1/D, n={n}')
    worst_skew_up = round_up(worst_skew, 3)
    em.check('skewed ratios stay below one', worst_skew < 1)
    em.check('skew_worst rounds outward upward',
             Decimal(f'{worst_skew_up:.3f}') >= Decimal.from_float(worst_skew))
    em.emit('skew_points', len(eps_list) * len(sizes),
            note='pairs (n, |b|) for the skewed law')
    em.emit('skew_worst', worst_skew_up, fmt='.3f',
            note='outward-rounded upper bound on ratio to |b| + 1/D over grid')

    # 3. heavy tails, after validating the transform and the quadrature
    em.check('power-law transform agrees with its density', all(
        abs(deficit(t) - deficit_by_quadrature(t)) < 2e-4
        for t in (0.05, 0.4, 1.3)))
    cauchy = [(w * w, g * 2 / w * exp(-w * w)) for w, g in grid(6.4, 8000)]
    em.check('quadrature reproduces the Cauchy distribution', all(
        abs(ball(cauchy, r) - 2 / pi * atan(r)) < 1e-7
        for r in (0.01, 0.3, 1, 5, 40)))
    cells = [10**(-3 + 4.6 * i / 120) for i in range(121)]
    low, high = pair_bracket(cauchy, cauchy, 3.0, cells)
    em.check('pair bracket contains the exact Cauchy value',
             low <= cauchy_pair(3.0) <= high)

    rows = []
    for m in (16, 256, 4096, 65536):
        big = m**10
        left, right = sum_transform(m), sum_transform(big)
        # |a.X| = m^(1/6) |Z| and |b.X| = N^(1/6) |Z'| / m.
        ratio = float(big)**(1 / 6) / m**(7 / 6)
        rhos = [10**(-4 + 5.6 * i / 240) for i in range(241)]
        rhos = [r for r in rhos if ratio * r <= 150]
        low, high = pair_bracket(left, right, ratio, rhos)
        lcd = flat_lcd(m, sqrt(m + big))
        rhs = 1 / m + 1 / lcd
        low_dn = round_down(low, 3)
        high_up = round_up(high, 3)
        factor_dn = round_down(low / rhs, 1)
        rows.append(dict(m=m, low=low, high=high, norm=1 / m, lcd=1 / lcd,
                         rhs=rhs))
        em.check(f'heavy-tail bracket is ordered, m={m}', low <= high)
        em.check(
            f'heavy-tail displayed endpoints round outward, m={m}',
            Decimal(f'{low_dn:.3f}') <= Decimal.from_float(low)
            and Decimal.from_float(high) <= Decimal(f'{high_up:.3f}')
            and Decimal(f'{factor_dn:.1f}') <= Decimal.from_float(low / rhs))
        em.emit(f'heavy_low_{m}', low_dn, fmt='.3f',
                note=f'outward-rounded lower end of computed bracket, m={m}')
        em.emit(f'heavy_high_{m}', high_up, fmt='.3f',
                note=f'outward-rounded upper end of computed bracket, m={m}')
        em.emit(f'heavy_rhs_{m}', rhs, fmt='.4f',
                note=f'|b| + 1/D, m={m}')
        em.emit(f'heavy_factor_{m}', factor_dn, fmt='.1f',
                note=f'outward-rounded lower bound on low / (|b|+1/D), m={m}')
    em.check('left side increases and right side decreases', all(
        x['low'] < y['low'] and x['rhs'] > y['rhs']
        for x, y in zip(rows, rows[1:])))
    max_gap = max(r['high'] - r['low'] for r in rows)
    gap_up = round_up(max_gap, 3)
    em.check('heavy_gap rounds outward upward',
             Decimal(f'{gap_up:.3f}') >= Decimal.from_float(max_gap))
    em.emit('heavy_gap', gap_up, fmt='.3f',
            note='outward-rounded upper bound on unrounded bracket widths')

    # curves for the mechanism figure
    curve, first = lcd_curve([3 / 5, 4 / 5], 0.45, 6.0, 1200)
    em.check('the (3,4)/5 vector has its first admissible t near 10/3',
             first is not None and abs(first - 10 / 3) <= 6 / 1200 + 1e-12)
    em.emit('lcd_demo', first, fmt='.2f',
            note='essential LCD of (3/5, 4/5) at accuracy 0.45, sampled')
    m_demo = 4096
    left, right = sum_transform(m_demo), sum_transform(m_demo**10)
    near = [(r, ball(left, r / m_demo**(1 / 6)))
            for r in (10**(-2 + 4.7 * i / 90) for i in range(91))]
    far = [(r, ball(right, r / m_demo**(2 / 3)))
           for r in (10**(-1 + 5.5 * i / 90) for i in range(91))]

    (HERE / 'anticonc_data.json').write_text(json.dumps(steady(dict(
        eps=eps_list, skew={str(k): v for k, v in skew.items()},
        lcd={str(n): 1 / flat_lcd(n, sqrt(n)) for n in sizes},
        heavy=rows, lcd_curve=curve, lcd_first=first, near=near, far=far,
        m_demo=m_demo)), indent=1) + '\n')
    em.save()


if __name__ == '__main__':
    main()
