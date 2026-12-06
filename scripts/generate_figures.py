#!/srv/venv/science/bin/python3
"""
Generate 3 publication-grade 300-DPI figures for:
  "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook
   Factorization, and All-n Real-Rootedness Classification of Weight-3
   and Weight-4 Signed Immanant Matching Polynomials"

Zero overlapping labels; clean serif typography for LaTeX PDF.
"""
from __future__ import annotations

from fractions import Fraction
import functools
import math
from pathlib import Path
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify_immanant_2quotient_rg as v  # noqa: E402

FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def Q_roots_exact_mn(s: int, mu: tuple[int, ...], nu: tuple[int, ...]) -> np.ndarray:
    lam = v.partition_from_2core_quotient(s, mu, nu)
    n = sum(lam)
    w = sum(mu) + sum(nu)
    m = n // 2
    coeffs = [
        float(Fraction((1 if k % 2 == 0 else -1) * v.i_comb(m, k), 1) * v.gamma_k(lam, k))
        for k in range(w + 1)
    ]
    return np.roots(coeffs)


def mu_Kw_roots(mu: tuple[int, ...]) -> np.ndarray:
    w = sum(mu)
    f = v.hook_dim(mu)
    coeffs = [0.0] * (w + 1)
    for d in range(w // 2 + 1):
        mk = v.i_fact(w) // (v.i_pow(2, d) * v.i_fact(d) * v.i_fact(w - 2 * d))
        coeffs[2 * d] = float(Fraction(mk * v.chi_2k(mu, d), f))
    return np.roots(coeffs)


def make_fig1():
    """Fig 1: Macroscopic Bimodal Collapse (b > 0) & Microscopic RG Convergence to mu_{K_5}^mu(u)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), constrained_layout=True)

    # Panel A: Bimodal collapse in y = s * z plane for mu=(1,1,1), nu=(1,1) across s=4, 8, 14
    ax1.axvline(0.0, color="#444444", ls="--", lw=1.0)
    ax1.axhline(0.0, color="#aaaaaa", ls=":", lw=0.8)
    ax1.axvspan(-6.5, 0.0, color="#d62728", alpha=0.07)
    ax1.plot([4.0], [0.0], "k*", ms=11, zorder=7, label=r"Macroscopic limit $y = \pm 4$")
    ax1.plot([-4.0], [0.0], "k*", ms=11, zorder=7)
    styles = [(4, "#ff7f0e", "o", 5.8), (8, "#2ca02c", "s", 6.0), (14, "#1f77b4", "D", 6.2)]
    for s_val, col, mk, ms in styles:
        r = s_val * Q_roots_exact_mn(s_val, (1, 1, 1), (1, 1))
        ax1.plot(r.real, r.imag, mk, color=col, ms=ms, zorder=6,
                 label=rf"$s={s_val}$ ($n={s_val*(s_val+1)//2+10}$)")
    ax1.annotate(r"$b=2$ negative cluster" + "\n" + r"$\to \mu_{K_2}^{(2)}(u) = u^2+1$",
                 xy=(-3.35, 1.05), xytext=(-5.9, 1.65), fontsize=7.8, color="#9e1b1b",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#d62728", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=1.0))
    ax1.annotate(r"$a=3$ positive cluster" + "\n" + r"$\to \mu_{K_3}^{(1^3)}(u) = u^3-3u$",
                 xy=(4.0, 0.08), xytext=(0.45, -1.95), fontsize=7.8, color="#1f4e79",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#1f77b4", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.0))
    ax1.set_xlim(-6.2, 6.8)
    ax1.set_ylim(-2.45, 2.45)
    ax1.set_title(r"(a) Bimodal Collapse in $y=sz$ ($\mu=(1^3),\nu=(1^2)$)")
    ax1.set_xlabel(r"$\mathrm{Re}(s z)$")
    ax1.set_ylabel(r"$\mathrm{Im}(s z)$")
    ax1.grid(True, ls="--", alpha=0.3)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.6)

    # Panel B: Microscopic RG zoom u = (sz - 4)*sqrt(s)/4 at s=14 vs exact K_5 roots for w=5
    ax2.axhline(0.0, color="#888888", ls=":", lw=0.8)
    ax2.axvline(0.0, color="#888888", ls=":", lw=0.8)
    s_z = 14
    cases = [
        ((1, 1, 1, 1, 1), "#1f77b4", "o", r"$\mu=(1^5)$: $\mathrm{He}_5(u)$ (real)"),
        ((2, 2, 1), "#d62728", "s", r"$\mu=(2,2,1)$ (4 complex)"),
        ((3, 1, 1), "#2ca02c", "^", r"$\mu=(3,1,1)$ ($\pm 1.5i$)"),
    ]
    for mu, col, mk, lbl in cases:
        r_s = Q_roots_exact_mn(s_z, mu, ())
        u_s = (s_z * r_s - 4.0) * math.sqrt(s_z) / 4.0
        u_lim = mu_Kw_roots(mu)
        ax2.plot(u_s.real, u_s.imag, mk, color=col, ms=6.2, zorder=6, label=lbl + rf" ($s={s_z}$)")
        ax2.plot(u_lim.real, u_lim.imag, mk, mfc="none", mec=col, mew=1.6, ms=9.2, zorder=5)
    # Add legend proxy for hollow markers
    ax2.plot([], [], "ko", mfc="none", mew=1.5, ms=8.5, label=r"Hollow: exact $s\to\infty$ limit $\mu_{K_5}^\mu(u)$")
    ax2.set_xlim(-3.3, 3.3)
    ax2.set_ylim(-2.2, 2.35)
    ax2.set_title(r"(b) Microscopic RG Limit $u=\frac{(sz-4)\sqrt{s}}{4} \to \mu_{K_5}^\mu(u)$")
    ax2.set_xlabel(r"$\mathrm{Re}(u)$")
    ax2.set_ylabel(r"$\mathrm{Im}(u)$")
    ax2.grid(True, ls="--", alpha=0.3)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.1)

    fig.savefig(FIG_DIR / "fig1_bimodal_collapse_and_rg_self_similarity.png", dpi=300)
    plt.close(fig)


def make_fig2():
    """Fig 2: O(s^{-1/2}) 3-Cycle Puiseux Cube-Root Splitting & All-s w=3,4 Symbolic Invariants."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), constrained_layout=True)

    # Panel A: Puiseux cube-root splitting of mu=(2,1) (w=3) in u-plane vs exact circle |u| = 2^{1/3} s^{-1/6}
    s_vals = [4, 8, 16, 40, 100, 400]
    cols = plt.cm.viridis(np.linspace(0.12, 0.88, len(s_vals)))
    ax1.axhline(0.0, color="#888888", ls=":", lw=0.8)
    ax1.axvline(0.0, color="#888888", ls=":", lw=0.8)
    # Draw exact asymptotic rays 0, +120, -120 deg
    for ang_deg in [0, 120, -120]:
        rad = math.radians(ang_deg)
        ax1.plot([0, 1.35 * math.cos(rad)], [0, 1.35 * math.sin(rad)], "--", color="#999999", lw=1.0)
    for sv, col in zip(s_vals, cols):
        Q = [float(x) for x in v.closed_form_Q_w3(sv, (2, 1))]
        roots = np.roots(Q)
        u_roots = (sv * roots - 4.0) * math.sqrt(sv) / 4.0
        ax1.plot(u_roots.real, u_roots.imag, "o", color=col, ms=6.2, zorder=6, label=rf"$s={sv}$")
        # Plot asymptotic prediction 2^{1/3} s^{-1/6} e^{2pi i k/3} for s=400
        if sv == 400:
            R = (2.0 ** (1 / 3)) * (sv ** (-1 / 6))
            th = np.linspace(0, 2 * np.pi, 180)
            ax1.plot(R * np.cos(th), R * np.sin(th), ":", color="#d62728", lw=1.3,
                     label=r"Asymptotic $|u|=2^{1/3} s^{-1/6}$ ($s=400$)")
    ax1.annotate(r"Triple root $u^3=0$" + "\n" + r"splits by $3$-cycle $c_0=-2$",
                 xy=(0.0, 0.0), xytext=(-1.18, 0.92), fontsize=7.8, color="#333333",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#666666", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=1.0))
    ax1.set_xlim(-1.25, 1.35)
    ax1.set_ylim(-1.32, 1.32)
    ax1.set_title(r"(a) $3$-Cycle Puiseux Splitting for $\mu=(2,1)$ ($w=3$)")
    ax1.set_xlabel(r"$\mathrm{Re}(u)$")
    ax1.set_ylabel(r"$\mathrm{Im}(u)$")
    ax1.grid(True, ls="--", alpha=0.3)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.2, ncol=2)

    # Panel B: Exact symbolic all-s obstruction magnitudes (log10) across s = 4..30
    ss = np.arange(4, 31)
    d3_21 = []
    d3_3 = []
    i4_31 = []
    d4_211 = []
    for sv in ss:
        d3_21.append(abs(float(v.cubic_discriminant(v.closed_form_Q_w3(int(sv), (2, 1))))))
        d3_3.append(abs(float(v.cubic_discriminant(v.closed_form_Q_w3(int(sv), (3,))))))
        I4_inv, _ = v.quartic_invariants(v.closed_form_Q_w4(int(sv), (3, 1)))
        i4_31.append(float(I4_inv))
        _, Del4 = v.quartic_invariants(v.closed_form_Q_w4(int(sv), (2, 1, 1)))
        d4_211.append(abs(float(Del4)))
    ax2.semilogy(ss, d3_21, "-o", color="#1f77b4", ms=4.0, lw=1.8, label=r"$w=3,\,(2,1)$: $-\Delta_3(s) > 0$")
    ax2.semilogy(ss, d3_3, "-s", color="#2ca02c", ms=4.0, lw=1.8, label=r"$w=3,\,(3)$: $-\Delta_3(s) > 0$")
    ax2.semilogy(ss, i4_31, "-^", color="#ff7f0e", ms=4.2, lw=1.8, label=r"$w=4,\,(3,1)$: $+\mathcal{I}_4(s) > 0$")
    ax2.semilogy(ss, d4_211, "-D", color="#d62728", ms=4.0, lw=1.8, label=r"$w=4,\,(2,1,1)$: $-\Delta_4(s) > 0$")
    ax2.set_title(r"(b) Strict All-$s$ Symbolic Invariant Obstructions ($s \geq 4$)")
    ax2.set_xlabel(r"$2$-core staircase index $s$")
    ax2.set_ylabel(r"Exact obstruction magnitude (log scale)")
    ax2.set_xlim(3.5, 30.5)
    ax2.grid(True, which="both", ls="--", alpha=0.3)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.5)

    fig.savefig(FIG_DIR / "fig2_puiseux_3cycle_splitting_and_discriminants.png", dpi=300)
    plt.close(fig)


def make_fig3():
    """Fig 3: Complete (s, w) Phase Diagram of Open Problem 8.1 Before and After This Work."""
    fig, ax = plt.subplots(figsize=(9.5, 5.4))

    # Grid of (s, w) in s=0..10, w=0..9
    # Regions:
    # 1. Previously proved by ARR-2026-53120VGD659Z9V4G: s <= 3 OR w <= 2 OR c(s)+2w <= 22
    # 2. NEW unconditional all-s bands proved here: w in {3, 4} (for all s >= 4!)
    # 3. Remaining open finite-(s,w) sector: s >= 4, w >= 5, n >= 24 (where asymptotic RG kills all large s!)
    frontier_cells = {(4, 7), (5, 5)}
    for sv in range(0, 11):
        c = sv * (sv + 1) // 2
        for wv in range(0, 10):
            n = c + 2 * wv
            is_frontier = (sv, wv) in frontier_cells
            if sv <= 3 or wv <= 2 or n <= 22:
                col = "#c7e9c0"  # light green: prior paper
                ec = "#74c476"
            elif wv in (3, 4):
                col = "#9ecae1"  # blue: NEW unconditional all-s (Thm 3)
                ec = "#3182bd"
            else:
                col = "#fdd0a2"  # warm orange: remaining finite-s open (asymptotically resolved by Thm 2 RG)
                ec = "#e6550d"
            rect = plt.Rectangle(
                (sv - 0.45, wv - 0.43), 0.90, 0.86,
                facecolor=col,
                edgecolor="#99000d" if is_frontier else ec,
                lw=2.3 if is_frontier else 0.9,
                zorder=5 if is_frontier else 2,
            )
            ax.add_patch(rect)
            ax.text(
                sv, wv, str(n), ha="center", va="center",
                fontsize=8.2 if is_frontier else 7.8,
                color="#7f0000" if is_frontier else ("#1a1a1a" if wv <= 4 or sv <= 3 or n <= 22 else "#7f2704"),
                fontweight="bold" if is_frontier else "normal",
                zorder=6,
            )

    # Clean right-hand margin brackets (strictly outside x=0..10 grid, zero cell overlap)
    bx = 10.72
    # Blue band bracket w in {3, 4}
    ax.plot([bx, bx + 0.16, bx + 0.16, bx], [2.60, 2.60, 4.40, 4.40], color="#08519c", lw=1.4)
    ax.text(
        bx + 0.30, 3.50,
        r"NEW $w\in\{3,4\}$" + "\n" + r"proved $\forall s\geq 0$" + "\n" + r"(Theorem 3)",
        ha="left", va="center", fontsize=8.0, color="#08519c",
        bbox=dict(boxstyle="round,pad=0.25", fc="#f7fbff", ec="#3182bd", lw=0.9),
    )
    # Orange band bracket w in {5..9}
    ax.plot([bx, bx + 0.16, bx + 0.16, bx], [4.60, 4.60, 9.40, 9.40], color="#a63603", lw=1.4)
    ax.text(
        bx + 0.30, 7.00,
        r"Open finite-$s$" + "\n" + r"($s\geq 4, w\geq 5$)" + "\n" + r"Min: $n=24$ $(4,7)$," + "\n" + r"$n=25$ $(5,5)$" + "\n" + r"Large $s$: Thms 1–2",
        ha="left", va="center", fontsize=7.9, color="#7f2704",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5eb", ec="#e6550d", lw=0.9),
    )
    # Green band bracket w in {0..2}
    ax.plot([bx, bx + 0.16, bx + 0.16, bx], [-0.40, -0.40, 2.40, 2.40], color="#238b45", lw=1.4)
    ax.text(
        bx + 0.30, 1.00,
        r"Prior baseline" + "\n" + r"$w\leq 2$ or $s\leq 3$" + "\n" + r"or $n\leq 22$",
        ha="left", va="center", fontsize=7.9, color="#005a32",
        bbox=dict(boxstyle="round,pad=0.25", fc="#f7fcf5", ec="#74c476", lw=0.9),
    )

    # Legend patches cleanly ABOVE the grid (zero overlap with cells)
    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor="#c7e9c0", edgecolor="#74c476", label=r"Prior (ARR-2026-53120VGD659Z9V4G): $s\leq 3$, $w\leq 2$, or $n\leq 22$"),
        Patch(facecolor="#9ecae1", edgecolor="#3182bd", label=r"NEW unconditional all-$s$ bands: $w\in\{3,4\}$ (Theorem 3)"),
        Patch(facecolor="#fdd0a2", edgecolor="#e6550d", label=r"Remaining finite-$s$ open sector ($s\geq 4, w\geq 5, n\geq 24$); odd $b$ ($s\geq w-1$) & large-$s$ RG resolved"),
        Patch(facecolor="#fdd0a2", edgecolor="#99000d", lw=2.2, label=r"New minimal open frontier points: $n=24$ ($s=4,w=7$) and $n=25$ ($s=5,w=5$)"),
    ]
    ax.set_xlim(-0.62, 13.75)
    ax.set_ylim(-0.62, 9.65)
    ax.set_xticks(range(0, 11))
    ax.set_yticks(range(0, 10))
    ax.set_xlabel(r"$2$-core staircase index $s$ ($c(s) = \binom{s+1}{2}$)")
    ax.set_ylabel(r"$2$-weight $w = w_2(\lambda)$")
    ax.legend(
        handles=handles,
        loc="lower center",
        bbox_to_anchor=(0.5, 1.015),
        ncol=2,
        frameon=True,
        framealpha=0.96,
        fontsize=7.4,
        columnspacing=1.1,
        handlelength=1.5,
    )
    ax.set_title(
        r"Classification Frontier for Open Problem 8.1 (cell numbers show $n = \binom{s+1}{2} + 2w$)",
        fontsize=10.5,
        pad=44,
    )

    fig.savefig(FIG_DIR / "fig3_open_problem_8_1_phase_diagram.png", dpi=300, bbox_inches="tight", pad_inches=0.12)
    plt.close(fig)


def main():
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)


if __name__ == "__main__":
    main()
