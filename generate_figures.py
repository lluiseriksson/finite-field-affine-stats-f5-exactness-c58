#!/usr/bin/env python3
"""
Generate publication-quality 3-panel figure `fig_c58_frontier.pdf` and `.png`
(300 DPI, Computer Modern typography) for Cycle 58.
"""

from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 9.3,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.2,
        "xtick.labelsize": 8.4,
        "ytick.labelsize": 8.4,
        "legend.fontsize": 7.6,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.8, 4.35), dpi=300)
    plt.subplots_adjust(left=0.06, right=0.988, top=0.86, bottom=0.16, wspace=0.31)

    # ------------------------------------------------------------------
    # Panel (a): Gap closure & F_5 full-dimension exactness across 5 regimes
    # ------------------------------------------------------------------
    ax = axes[0]
    labels = [r"$(3, 2)$", r"$(3, d \geq 3)$", r"$(4, 2)$", r"$(4, d \geq 3)$", r"$(5, d \geq 3)$"]
    c0_vals = [
        Fraction(16, 27),
        Fraction(416, 729),
        Fraction(45, 64),
        Fraction(2835, 4096),
        Fraction(11904, 15625),
    ]
    ceil_vals = [Fraction(2, 3), Fraction(2, 3), Fraction(3, 4), Fraction(3, 4), Fraction(4, 5)]
    drop_c56 = [Fraction(3, 7 * 9), Fraction(11, 40 * 9), Fraction(13, 48 * 16), Fraction(9, 26 * 16), Fraction(31, 40 * 25)]
    drop_c57 = [Fraction(7, 16 * 9), Fraction(13, 32 * 9), Fraction(11, 36 * 16), Fraction(11, 28 * 16), Fraction(13, 14 * 25)]
    drop_c58 = [Fraction(11, 160), Fraction(7, 120), Fraction(89, 2560), Fraction(31, 800), Fraction(3971, 100000)]

    closed_56 = [float(100 * dc / (cl - c0)) for dc, cl, c0 in zip(drop_c56, ceil_vals, c0_vals)]
    closed_57 = [float(100 * dc / (cl - c0)) for dc, cl, c0 in zip(drop_c57, ceil_vals, c0_vals)]
    closed_58_raw = [float(100 * dc / (cl - c0)) for dc, cl, c0 in zip(drop_c58, ceil_vals, c0_vals)]
    # Cap (5, d>=3) at 100% since non-full-line bound 0.76029 < 0.7603 < c_5(inf,0) resolves exactness
    closed_58_plot = [min(100.0, v) for v in closed_58_raw]

    y = np.arange(len(labels))
    h = 0.26
    ax.barh(y - h, closed_56, height=h, color="#b8cde0", edgecolor="#486b91", linewidth=0.65, label="Cycle 56")
    ax.barh(y, closed_57, height=h, color="#5690c2", edgecolor="#204f7a", linewidth=0.65, label="Cycle 57")
    ax.barh(y + h, closed_58_plot, height=h, color="#124e82", edgecolor="#082845", linewidth=0.75, label="Cycle 58")

    ax.axvline(100.0, color="#8a1c14", linestyle=":", linewidth=1.1)

    for i, (v56, v57, v58) in enumerate(zip(closed_56, closed_57, closed_58_plot)):
        ax.text(v56 + 1.2, y[i] - h, f"{v56:.1f}%", va="center", ha="left", fontsize=7.0, color="#486b91")
        ax.text(v57 + 1.2, y[i], f"{v57:.1f}%", va="center", ha="left", fontsize=7.0, color="#204f7a")
        lbl58 = "100% (EXACT)" if i == 4 else f"{v58:.1f}%"
        ax.text(v58 + 1.2, y[i] + h, lbl58, va="center", ha="left", fontsize=7.1, fontweight="bold", color="#082845")

    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.set_xlim(0, 144)
    ax.set_xlabel(r"Gap Closed Toward $c_q(d_0, 0)$ (%)")
    ax.set_title(r"(a) Gap Closure & Exact $\mathbb{F}_5$ Resolution")
    ax.legend(loc="center right", bbox_to_anchor=(0.99, 0.50), frameon=True, framealpha=0.95, edgecolor="#cccccc")
    ax.grid(axis="x", linestyle=":", alpha=0.45)

    # ------------------------------------------------------------------
    # Panel (b): q^2 * drop across q and Cycle 58 universal floors
    # ------------------------------------------------------------------
    ax = axes[1]
    qs = [3, 4, 5, 7, 8, 9]
    x_pos = np.arange(len(qs))

    c5_3 = Fraction(4, 5) * Fraction(24, 25) * Fraction(124, 125)
    c5_inf_lb = Fraction(7603, 10000)

    def exact_q2_drop(q: int, d: int) -> float:
        p = Fraction(1)
        for j in range(1, d + 1):
            p *= Fraction(q**j - 1, q**j)
        return float(q * q * (Fraction(q - 1, q) - p))

    q2_d2 = [float(Fraction(99, 160)), float(Fraction(89, 160)), exact_q2_drop(5, 2), exact_q2_drop(7, 2), exact_q2_drop(8, 2), exact_q2_drop(9, 2)]
    q2_d3 = [float(Fraction(21, 40)), float(Fraction(31, 50)), float(25 * (Fraction(4, 5) - c5_3)), exact_q2_drop(7, 3), exact_q2_drop(8, 3), exact_q2_drop(9, 3)]

    w = 0.34
    ax.bar(x_pos - w / 2, q2_d2, width=w, color="#d97724", edgecolor="#7c3d0a", linewidth=0.7, label=r"$d = 2$ (Cycle 58)")
    ax.bar(x_pos + w / 2, q2_d3, width=w, color="#198276", edgecolor="#0c463f", linewidth=0.7, label=r"$d \geq 3$ (Cycle 58 / Exact)")

    # Show the F_5 d>=3 non-full-line stability barrier 3971/4000 = 0.99275 above exact c_5(3,0) gap
    ax.plot(x_pos[2] + w / 2, 3971 / 4000, marker="^", markersize=5.5, color="#8a1c14", linestyle="none",
            label=r"$\mathbb{F}_5$ non-line cut: $0.99275$")

    ax.axhline(21 / 40, color="#b84a14", linestyle="--", linewidth=1.2, label=r"Univ. $q \geq 3, d \geq 2$: $21/40 = 0.525$")
    ax.axhline(89 / 160, color="#0c5e54", linestyle="-.", linewidth=1.2, label=r"Univ. $q \geq 4, d \geq 2$: $89/160 \approx 0.556$")
    ax.axhline(31 / 50, color="#254c8f", linestyle=":", linewidth=1.25, label=r"Univ. $q \geq 4, d \geq 3$: $31/50 = 0.620$")
    ax.axhline(11 / 36, color="#888888", linestyle=(0, (2, 2)), linewidth=0.95, label=r"C57 Univ. $d \geq 2$: $11/36 \approx 0.306$")

    lbl_box = dict(facecolor="white", alpha=0.80, edgecolor="none", pad=0.4)
    for i, (v2, v3) in enumerate(zip(q2_d2, q2_d3)):
        ax.text(x_pos[i] - w / 2, v2 + 0.022, f"{v2:.3f}", ha="center", va="bottom", fontsize=6.3, rotation=90, bbox=lbl_box)
        if i == 2:
            ax.text(x_pos[i] + w / 2, 1.03, f"{v3:.3f} (exact)", ha="center", va="bottom", fontsize=6.2, rotation=90, bbox=lbl_box)
        else:
            ax.text(x_pos[i] + w / 2, v3 + 0.022, f"{v3:.3f}", ha="center", va="bottom", fontsize=6.3, rotation=90, bbox=lbl_box)

    ax.set_xticks(x_pos)
    ax.set_xticklabels([str(q) for q in qs])
    ax.set_xlabel("Field Size $q$")
    ax.set_ylabel(r"Normalized Drop $q^2(\frac{q-1}{q} - \lambda_q^*(d,1))$")
    ax.set_ylim(0, 1.92)
    ax.set_title("(b) Normalized Drops & Universal Floors")
    ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=6.1, columnspacing=0.65)
    ax.grid(axis="y", linestyle=":", alpha=0.45)

    # ------------------------------------------------------------------
    # Panel (c): Exact AG(3,4) hyperplane spectra vs C57 2D fiber duality (k=4..14)
    # ------------------------------------------------------------------
    ax = axes[2]
    ks = np.arange(4, 15)
    free34_n1 = {4: 44, 5: 44, 6: 48, 7: 38, 8: 35, 9: 29, 10: 25, 11: 21, 12: 18, 13: 16, 14: 15}
    has34_n1 = {5: 52, 6: 44, 7: 40, 8: 36, 9: 28, 10: 24, 11: 19, 12: 16, 13: 14, 14: 12}
    c57_f42_2d = {9: 32, 10: 29, 11: 23, 12: 21, 13: 19, 14: 17}

    drop_free = [0.75 - free34_n1[k] / 84.0 for k in ks]
    ks_has = np.arange(5, 15)
    drop_has = [0.75 - has34_n1[k] / 84.0 for k in ks_has]
    ks_2d = np.arange(9, 15)
    drop_c57_2d = [0.75 - c57_f42_2d[k] / 84.0 for k in ks_2d]
    drop_free_k2d = [0.75 - free34_n1[k] / 84.0 for k in ks_2d]

    ax.plot(ks_2d, drop_c57_2d, "o--", color="#8c9eb2", markersize=4.2, linewidth=1.25, label="Cycle 57 (2D Fiber Dual $K=9..14$)")
    ax.plot(ks, drop_free, "s-", color="#b82419", markersize=4.6, linewidth=1.65, label=r"Cycle 58 Exact $\mathrm{AG}(3,4)$ Free")
    ax.plot(ks_has, drop_has, "^-", color="#196f3d", markersize=4.4, linewidth=1.4, label=r"Cycle 58 Exact $\mathrm{AG}(3,4)$ Has-Line")
    ax.fill_between(ks_2d, drop_c57_2d, drop_free_k2d, color="#f5b7b1", alpha=0.42, label="Exact Spectrum Gain ($k=9..14$)")

    ax.set_xlabel(r"Projection Weight $k$ in $\mathrm{AG}(3, 4)$")
    ax.set_ylabel(r"Shortfall Lower Bound $\frac{3}{4} - p_1$")
    ax.set_xlim(3.6, 14.4)
    ax.set_ylim(0.10, 0.66)
    ax.set_xticks(ks)
    ax.set_title(r"(c) Exact $\mathrm{AG}(3,4)$ Cliff Closing $(4, 2)$")
    ax.legend(loc="lower right", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=7.0)
    ax.grid(True, linestyle=":", alpha=0.45)

    fig.savefig("fig_c58_frontier.pdf")
    fig.savefig("fig_c58_frontier.png", dpi=300)
    print("Saved fig_c58_frontier.pdf and fig_c58_frontier.png cleanly.")


if __name__ == "__main__":
    main()
