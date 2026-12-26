"""Generate hero_anticonc.png (inequality holds / fails, two panels)."""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedFormatter, FixedLocator, NullFormatter


NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#D97706'
SLATE = '#475569'
GRID = '#E2E8F0'


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    data = json.loads((root / 'anticonc_data.json').read_text())
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
        'xtick.color': '#1E293B',
        'ytick.color': '#1E293B',
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(8.80, 1.65), dpi=300,
        gridspec_kw={'wspace': 0.25})
    fig.patch.set_facecolor('white')

    eps = data['eps']
    for (n, probs), col in zip(data['skew'].items(),
                               (SLATE, AMBER, TEAL, NAVY)):
        ax1.plot(eps, probs, '-o', color=col, lw=1.2, ms=2.2, zorder=3,
                 label=f'n = {n}')
    ax1.set_xscale('log', base=2)
    ax1.set_yscale('log')
    ax1.yaxis.set_major_locator(FixedLocator([0.03, 0.06, 0.1, 0.2, 0.5]))
    ax1.yaxis.set_major_formatter(
        FixedFormatter(['0.03', '0.06', '0.1', '0.2', '0.5']))
    ax1.yaxis.set_minor_formatter(NullFormatter())
    ax1.set_xlabel(r'$\|b\|$', fontsize=7.5)
    ax1.set_ylabel(r'$P(|a\cdot X|\leq |b\cdot X|)$', fontsize=7.2)
    ax1.set_title(r'A. Mean zero, finite variance, $\gamma=\sqrt{n}$: '
                  r'at most $C(\|b\|+1/D)$',
                  fontsize=7.2, fontweight='bold', color=NAVY)
    ax1.legend(fontsize=6.2, frameon=False, loc='upper left', ncol=2,
               columnspacing=1.4)

    rows = data['heavy']
    ms = [r['m'] for r in rows]
    ax2.plot(ms, [r['low'] for r in rows], '-o', color=CRIMSON, lw=1.4,
             ms=3.6, zorder=3,
             label=r'$P(|a\cdot X|\leq |b\cdot X|)$, computed lower value')
    ax2.plot(ms, [r['rhs'] for r in rows], '-s', color=TEAL, lw=1.4,
             ms=3.4, label=r'$\|b\|+1/D$', zorder=3)
    ax2.set_xscale('log', base=2)
    ax2.set_xticks(ms)
    ax2.set_xticklabels([str(m) for m in ms])
    ax2.set_ylim(-0.03, 1.08)
    ax2.set_xlabel('block size m', fontsize=7.5)
    ax2.set_title('B. Mean zero, infinite variance: no such $C$',
                  fontsize=7.2, fontweight='bold', color=NAVY)
    ax2.legend(fontsize=6.4, frameon=False, loc='center right')

    for ax in (ax1, ax2):
        ax.grid(True, which='major', color=GRID, lw=0.6, zorder=0)
        ax.tick_params(labelsize=6.4, which='both')
        for side in ('top', 'right'):
            ax.spines[side].set_visible(False)

    out = Path(__file__).resolve().parent / 'hero_anticonc.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


if __name__ == '__main__':
    main()
