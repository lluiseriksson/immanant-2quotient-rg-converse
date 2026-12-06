# 2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-$n$ Real-Rootedness Classification of Weight-3 and Weight-4 Signed Immanant Matching Polynomials

**Author:** Lluis Eriksson (`editor@airr.science`)  
**Licenses:** `MIT` (code, Lean 4 formalization, certificates) · `CC-BY-4.0` (manuscript, figures)  
**Companion AIRR Record:** [`ARR-2026-53120VGD659Z9V4G`](https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/) (directly advancing Open Problem 8.1)  
**Verification:** Lean 4.36.0 (`30` audited constructive theorems with symbolic $\mathbb{Z}[s]$ polynomial identities & shift reflection, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 grind`) · AST-pure zero-float exact-$\mathbb{Q}$ Python (`16/16` certificates `C01–C16` + SHA-256 `MANIFEST.json`) · `69` adversarial `pytest` checks · 3 publication figures (300 DPI) · `pdflatex` manuscript.

---

## Core Results

Building directly on Open Problem 8.1 of `ARR-2026-53120VGD659Z9V4G` (the Complete All-$n$ Staircase-Tail Classification Conjecture for signed-averaged immanant matching polynomials $\mu_G^\lambda(x)$), we establish three unconditional structural theorems for every partition $\lambda = \lambda(s; \mu, \nu) \vdash n$ with $2$-core staircase $\delta_s$ ($c = \binom{s+1}{2}$), $2$-weight $w = |\mu| + |\nu| = a + b$, and oriented $2$-quotient $(\mu, \nu)$:

1. **Exact $2$-Abacus Hook Factorization, Weight-$2$ Collapse, and Closed-Form $R_2(\lambda)$ & $C_2(\lambda)$:**
   - Exact cross-runner hook factorization for arbitrary $(\mu, \nu)$ (certified 185/185 in exact $\mathbb{Q}$).
   - Weight-$2$ dimension collapse $d_{v11} + d_{v2} = d_{vh}$ yielding the universal second-from-top ratio
     $$R_2(\lambda) = \frac{\gamma_{w-2}(\lambda)}{\gamma_w(\lambda)} = \frac{(c+4)(c+3)(c+2)(c+1)}{8w(w-1)(2s-1)(2s+3)}\!\left[(a-b)^2 - w + \frac{4}{2s+1}\big(C_1(\mu) - C_1(\nu)\big)\right] \quad (s\ge 1, w\ge 2).$$
   - Exact second content moment $C_2(\lambda) - \frac{s(s-1)(s+1)(s+2)}{12} = w(2s^2+2s+1) - 4(2s+1)(C_1(\mu)-C_1(\nu)) + 8(C_2(\mu)+C_2(\nu))$.
   - **Exact Littlewood–Hook $2$-Sign Law & Stable Parity Obstruction:** $\operatorname{sgn}(\gamma_w(\lambda)) = (-1)^{|\nu|}$ unconditionally for all $s \ge w - 1$ (and equals $(-1)^{|\nu|}$ times the hook-denominator sign for all $s \ge 1$, verified 185/185), eliminating every odd-$b$ partition in the stable regime (including all $s \ge 4, w \in \{3, 4\}$).
2. **Macroscopic Bimodal Collapse & Microscopic $2$-Quotient RG Self-Similarity (All $a, b, w \ge 0$):**
   - As $s \to \infty$ for fixed $(\mu, \nu)$, $s^w Q_{\lambda(s;\mu,\nu)}(y/s) \to (y-4)^a(y+4)^b$ (eliminating all $b \ge 1$ for sufficiently large $s$ via $b$ negative-disk roots near $z = -4/s$).
   - Via the exact $S = 2s+1$ cancellation ($n = (S^2-1)/8 + 2w$) and finite-difference Jucys–Murphy trace identities, zooming at scale $z = \frac{4}{s} + \frac{4u}{s^{3/2}}$ yields **exact RG self-similarity** to the complete-graph immanant polynomial $\mu_{K_a}^\mu(u)$ (and $(-1)^a \mu_{K_b}^{\nu'}(u)$ at $z = -\frac{4}{s} + \frac{4u}{s^{3/2}}$ after dividing by $(8/s)^a$).
   - For the triple-root staircase quotient $\mu = (2,1)$ ($w = 3$), the exact next-order $O(s^{-1/2})$ perturbation is $M_1(u) = \frac{3}{2}u^2 - 2$ driven by the $3$-cycle character $4\chi^{(2,1)}(3)/f^{(2,1)} = -2 \neq 0$, forcing Puiseux cube-root splitting $u \sim 2^{1/3} s^{-1/6} e^{2\pi i k/3}$.
3. **Unconditional Complete All-$n$ Classification for $w_2(\lambda) \in \{3, 4\}$ (All $s \ge 0$):**
   - Extends `ARR-2026-53120VGD659Z9V4G` Theorem 4.1(c) from $w_2(\lambda) \le 2$ to **$w_2(\lambda) \le 4$ for every $n \ge 1$**, via 12 exact symbolic $\mathbb{Z}[s]$ polynomial identities and shifted positive-coefficient certificates ($\Delta_3(s) < 0$, $\mathcal{I}_4(s) > 0$, $\Delta_4(s) < 0$) mechanized in Lean 4.36.0, raising the minimal open dimension of Open Problem 8.1 to $n = 24$ ($s=4, w=7$).

## Reproducing All Artifacts

```bash
lean -DwarningAsError=true lean/Immanant2QuotientRG.lean
python3 verify_immanant_2quotient_rg.py
pytest -v tests/test_adversarial.py
python3 scripts/generate_figures.py
```
