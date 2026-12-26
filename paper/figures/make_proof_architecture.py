"""Generate proof_architecture.png (proof map and Lean theorem names)."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch


NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
GREEN = '#0F766E'
SLATE = '#475569'
CARD = '#F8FAFC'


def card(ax, x, y, w, h, title, lines, color):
    ax.add_patch(FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0.006,rounding_size=0.018',
        facecolor=CARD, edgecolor=color, linewidth=1.2, zorder=2))
    ax.add_patch(FancyBboxPatch(
        (x, y + h - 0.105), w, 0.105,
        boxstyle='round,pad=0.006,rounding_size=0.018',
        facecolor=color, edgecolor=color, linewidth=1.0, zorder=3))
    ax.text(x + w / 2, y + h - 0.052, title, ha='center', va='center',
            fontsize=7.2, fontweight='bold', color='white', zorder=4)
    step = (h - 0.135) / len(lines)
    for i, line in enumerate(lines):
        ax.text(x + w / 2, y + h - 0.125 - (i + 0.5) * step, line,
                ha='center', va='center', fontsize=6.5, color='#1E293B',
                zorder=4)


def arrow(ax, start, end):
    ax.add_patch(FancyArrowPatch(
        start, end, arrowstyle='-|>,head_length=4.2,head_width=2.6',
        color=SLATE, linewidth=1.2, zorder=5))


def main() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    })
    fig, ax = plt.subplots(figsize=(7.40, 2.75), dpi=300)
    fig.patch.set_facecolor('white')
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')

    w, h = 0.215, 0.36
    xs = [0.012, 0.268, 0.524, 0.778]
    top, low = 0.60, 0.13
    card(ax, xs[0], top, w, h, 'Centering', [
        r'$|E\,X_j e(ta_jX_j)|\leq\sigma\sqrt{u_j}$',
        r'$|E(1+T^2)e(tS)|\leq A\,e^{-U/4}$',
        'weighted Fourier bound'], NAVY)
    card(ax, xs[1], top, w, h, 'Lattice geometry', [
        r'$U\geq 8p\,E_*\,d(tY)^2$',
        r'on $|J|\leq D/2$, $0<z<\gamma/2$:',
        r'$|\{d\leq z\}|\leq 20z$'], NAVY)
    card(ax, xs[2], top, w, h, 'Weighted small ball', [
        r'$E[(1+T^2)1_{|S|\leq h}]$',
        r'$\leq C(h+1/D+e^{-c\gamma^2})$',
        '(Theorem 3)'], TEAL)
    card(ax, xs[3], top, w, h, 'Sufficiency', [
        r'dyadic shells of $|T|$',
        r'with weights $4^{1-k}$',
        '(Proposition 11)'], TEAL)
    card(ax, xs[0], low, w, h, 'Condition fails', [
        'infinite second moment,',
        'or finite second moment',
        'and nonzero mean'], CRIMSON)
    card(ax, xs[1], low, w, h, 'Spreading', [
        r'$P(|X_1+\cdots+X_N|\leq R\sqrt{N})$',
        r'$\to 0$ for every $R$',
        '(Lemma 13)'], CRIMSON)
    card(ax, xs[2], low, w, h, 'Disjoint blocks', [
        r'$a$ flat on $m$ coordinates,',
        r'$b$ flat on $N$ others',
        'P near 1, bound near 0'], CRIMSON)
    card(ax, xs[3], low, w, h, 'Characterization', [
        'holds if and only if',
        r'$E X_1=0$ and $E X_1^2<\infty$',
        '(Theorem 2)'], GREEN)

    for y in (top + h / 2, low + h / 2):
        for i in range(3):
            arrow(ax, (xs[i] + w + 0.008, y), (xs[i + 1] - 0.008, y))
    arrow(ax, (xs[3] + w / 2, top - 0.01), (xs[3] + w / 2, low + h + 0.015))
    ax.text(0.5, 0.045, 'The Lean 4 proofs follow these steps, with larger explicit '
            'constants; the numerical checks are outside them.',
            ha='center', va='center', fontsize=6.9, color=NAVY)

    out = Path(__file__).resolve().parent / 'proof_architecture.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


if __name__ == '__main__':
    main()
