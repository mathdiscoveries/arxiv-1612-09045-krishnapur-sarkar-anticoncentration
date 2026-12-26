"""Generate mechanism.png (essential LCD, and the separation of scales)."""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#B45309'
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
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.40, 1.85), dpi=300,
        gridspec_kw={'wspace': 0.29})
    fig.patch.set_facecolor('white')

    ts = [t for t, _ in data['lcd_curve']]
    ds = [d for _, d in data['lcd_curve']]
    first = data['lcd_first']
    ax1.plot(ts, ds, color=NAVY, lw=1.3, zorder=3,
             label=r'dist$(ta,\mathbb{Z}^2)$, $a=(3,4)/5$')
    ax1.plot(ts, [min(0.45, t / 10) for t in ts], color=CRIMSON, lw=1.2,
             ls='--', zorder=3, label=r'$\min(\gamma,\,t/10)$')
    ax1.axvline(first, color=AMBER, lw=1.0, zorder=2)
    ax1.annotate(r'$D_\gamma(a)$', xy=(first, 0.73), xytext=(4.0, 0.73),
                 fontsize=7.6, color=AMBER, va='center',
                 arrowprops=dict(arrowstyle='->', color=AMBER, lw=0.9))
    ax1.set_xlabel('t', fontsize=7.5)
    ax1.set_ylabel('distance / threshold', fontsize=7.2)
    ax1.set_ylim(0, 0.92)
    ax1.set_xlim(0, 6)
    ax1.set_title('A. First near-return to the lattice', fontsize=7.6,
                  fontweight='bold', color=NAVY)
    ax1.legend(fontsize=6.3, frameon=False, loc='upper left', ncol=2)

    ax2.plot([r for r, _ in data['near']], [p for _, p in data['near']],
             color=TEAL, lw=1.5, label=r'$P(|a\cdot X|\leq R)$')
    ax2.plot([r for r, _ in data['far']], [p for _, p in data['far']],
             color=CRIMSON, lw=1.5, label=r'$P(|b\cdot X|\leq R)$')
    ax2.set_xscale('log')
    ax2.set_xlabel('threshold R', fontsize=7.5)
    ax2.set_ylabel('probability', fontsize=7.2)
    ax2.set_ylim(-0.03, 1.08)
    ax2.set_title(f'B. Heavy tails separate the scales (m = {data["m_demo"]})',
                  fontsize=7.6, fontweight='bold', color=NAVY)
    ax2.legend(fontsize=6.5, frameon=False, loc='upper left')

    for ax in (ax1, ax2):
        ax.grid(True, color=GRID, lw=0.6, zorder=0)
        ax.tick_params(labelsize=6.5)
        for side in ('top', 'right'):
            ax.spines[side].set_visible(False)

    out = Path(__file__).resolve().parent / 'mechanism.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


if __name__ == '__main__':
    main()
