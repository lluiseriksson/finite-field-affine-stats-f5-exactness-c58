# All-Dimension $\mathbb{F}_5$ Subspace-Hitting Exactness, Pure-Cubic $\psi_\theta(k)$ Stability, and Universal Thresholds $\frac{21}{40 q^2}$

Machine-verified and zero-float verified proof companion for **Cycle 58** (`ARR-2026-205YJZQ4C29RNABR`, by **Lluis Eriksson**, Östersund, Sweden).

## Summary of Proven Breakthroughs

For prime powers $q \ge 3$ and dimensions $d \ge 2$, define $\lambda^*_q(d, 1) := \limsup_{n \to \infty} \max_{A \subseteq \mathbb{F}_q^n} \mathbb{P}_{F \in \mathrm{Aff}_d(\mathbb{F}_q^n)}(|F \cap A| = 1)$ and $c_q(d, 0) := \prod_{j=1}^d (1 - q^{-j})$. Prior work resolved exactness $\lambda^*_q(d, 1) = c_q(d, 0)$ for all $q \ge 7, d \ge 2$ and for $(q, d) = (5, 2)$ ($\frac{96}{125}$). In Cycle 58 we **resolve exactness completely for $\mathbb{F}_5$ in all dimensions $d \ge 2$** and push every remaining open regime in $\mathbb{F}_3$ and $\mathbb{F}_4$ past the $\frac{1}{2 q^2}$ barrier under $100\%$ formally verified Pure-Cubic $\psi_\theta(k)$ stability:

| Regime | Cycle 57 $\lambda^*$ | **Cycle 58 $\lambda^*$** | Exact Drop $\frac{q-1}{q} - \lambda^*$ | Normalized $q^2 \times \mathrm{Drop}$ | Asymptotic Target / Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $(3, 2)$ | $\frac{89}{144}$ | **$\frac{287}{480} = \frac{2}{3} - \frac{11}{160}$** | $\frac{11}{160} = 0.06875$ | $\frac{99}{160} = 0.61875$ | $c_3(2,0)=\frac{16}{27}$ (`92.8%` gap closed) |
| $(3, d \ge 3)$ | $\frac{179}{288}$ | **$\frac{73}{120} = \frac{2}{3} - \frac{7}{120}$** | $\frac{7}{120} \approx 0.05833$ | $\frac{21}{40} = 0.52500$ | $c_3(3,0)=\frac{416}{729}$ (`60.8%` gap closed) |
| $(4, 2)$ | $\frac{421}{576}$ | **$\frac{1831}{2560} = \frac{3}{4} - \frac{89}{2560}$** | $\frac{89}{2560} \approx 0.03477$ | $\frac{89}{160} = 0.55625$ | $c_4(2,0)=\frac{45}{64}$ (`74.2%` gap closed) |
| $(4, d \ge 3)$ | $\frac{325}{448}$ | **$\frac{569}{800} = \frac{3}{4} - \frac{31}{800}$** | $\frac{31}{800} = 0.03875$ | $\frac{31}{50} = 0.62000$ | $c_4(3,0)=\frac{2835}{4096}$ (`67.0%` gap closed) |
| $(5, d \ge 3)$ | $\frac{267}{350}$ | **$c_5(d, 0)$ (non-line $\le \frac{76029}{100000}$)** | Exact $c_5(d, 0)$ ($\ge \frac{596}{625 q^2}$) | Exact ($0.95360$ at $d=3$) | **EXACTNESS RESOLVED ALL $d \ge 2$** ($\frac{76029}{100000} < \frac{7603}{10000} < c_5(\infty,0)$) |

**Universal Corollaries:**
- **Complete $\mathbb{F}_5$ Exactness ($\forall d \ge 2$):** $\lambda^*_5(d, 1) = c_5(d, 0)$ for every $d \ge 2$, closing all prime powers $q \ge 5, d \ge 2$.
- **All $q \ge 3, d \ge 2$:** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{21}{40 q^2}$ (**surpassing $\frac{1}{2 q^2}$ universally**, up from $\frac{11}{36 q^2}$).
- **All $q \ge 4, d \ge 2$:** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{89}{160 q^2}$ (up from $\frac{11}{36 q^2}$).
- **All $q \ge 4, d \ge 3$:** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{31}{50 q^2}$ (up from $\frac{11}{28 q^2}$).

## Key Innovations in Cycle 58

1. **All-Weight Pure-Cubic $\psi_\theta(k)$ + Cauchy-Schwarz Sound JBS Certificate:**
   Replacing $L^2$-truncated quadratic cutoffs with an unconditionally sound Cauchy-Schwarz / integer-cut second-moment bound (`p1_jbs_sound`) and exact projective/affine line-multiplicity bound $L_{\max}(q,k)$, all heavy-fiber contributions $k \ge q+1$ are bounded on an exact Pure-Cubic $\psi_\theta(k)$ Bernstein-Secant basis (`61` piecewise-cubic $\psi_\theta$ intervals across all $8$ regime branches $(3,2), (3,3), (3,\ge 4), (4,2), (4,3), (4,\ge 4), (5,3), (5,\ge 4)$, with Cantelli variance drop `drop_cant`), plus Stepped-SoS quadratic Subcase 2b tail stability ($\dim(\pi(F)) = d$ and $< d$) and an $8$-corner collinear $S_3$-triad stability certificate at $\eta_0 = \frac{3347}{10000}$ ($\tilde{\eta}_0 = \frac{5}{8}\eta_0 < \frac{2}{9}$) in $\mathbb{F}_5^n$.
2. **Simplex-Vertex $1$-Hit Bound & Complete $k=9, 10$ $\mathrm{AG}(r, 5)$ Dominance ($r = 2 \dots \infty$):**
   Resolves all affine span dimensions for $k = 9$ and $k = 10$ line-free subsets over $\mathbb{F}_5$: for $k=9$, exact $\mathrm{AG}(3,5)$ search ($155$ planes) gives $N_1 \le 74 < 80$ (so $5 \cdot 74 = 370 \le 400$), analytical $2$-direction & Case II classification in $\mathrm{AG}(4,5)$ gives $N_1 \le 400/780$, $1$-non-axis + $5$-star direction-counting in $\mathrm{AG}(5,5)$ gives $N_1 \le 1920/3905$, and the Simplex-Vertex bound proves $N_1 \le 9 \cdot 4^{r-1} \le \frac{20}{39} \frac{5(5^r-1)}{4}$ for all $r \ge 6$ ($\mathrm{drop}_{\mathrm{free}}(5, 9, d \ge 3) \ge \frac{56}{195}$). For $k=10$, complete dimension-by-dimension bounds ($\mathrm{AG}(2,5) \le 13/30$, $\mathrm{AG}(3,5) \le 73/155$, $\mathrm{AG}(4,5) \le 370/780$, $\mathrm{AG}(5,5) \le 1760/3905$, $\mathrm{AG}(6,5) \le 8512/19530$, $\mathrm{AG}(7,5) \le 40960/97655$, and $r \ge 8$ decay $\le \frac{2\cdot 4^8}{5^8-1} \le \frac{37}{78}$) secure $\mathrm{drop}_{\mathrm{free}}(5, 10, d \ge 3) \ge \frac{127}{390}$ unconditionally. Combined with Theorem 1 ($p_{\mathrm{pair}} \in [\frac{31}{780}, \frac{1}{25}]$), non-full-line densities yield $\le \frac{7618}{10000} < \frac{11904}{15625} = c_5(3,0)$ at $d=3$ and $\le \frac{76029}{100000} < \frac{7603}{10000} < c_5(\infty, 0) \le c_5(d, 0)$ for all $d \ge 4$.
3. **Exact High-Weight $\mathrm{AG}(3, 4)$ Spectra up to $k = 14$ & $\mathrm{AG}(4,4)$ Line-Free $k=5..9$:**
   Using $\mathrm{AGL}(3,4)$ orbit/stabilizer reduction ($|G_{c2}| = 12$ on collinear triples), we determine the exact hyperplane $1$-hitting maxima in $\mathrm{AG}(3,4)$ across $k = 4 \dots 14$: $\{44, 44, 48, 38, 35, 29, 25, 21, 18, 16, 15\}$ (line-free) and $\{52, 44, 40, 36, 28, 24, 19, 16, 14, 12\}$ ($k = 5 \dots 14$, has-line), plus exact $\mathrm{AG}(4,4)$ line-free ($k = 5..9 \to \{135, 135, 123, 120, 109\}$), $23$ exact 2D fiber duals, and $54$ strictly $\nu=0$ partition duals.

## Verification Architecture & Reproducibility

1. **Dual Standalone Zero-Float Stdlib Python Suites (`verify_zero_float.py`, `verify_independent.py`):**
   Zero cross-module imports, each AST-audited against all `float` literals and `float(...)` calls, verifying all stability branches (including $p_{\mathrm{pair}} \in [\frac{31}{780}, \frac{1}{25}]$ and $8$-corner $S_3$-triad at $\eta_0 = \frac{3347}{10000}$, plus $\dim(\pi(F)) < d$), $[c_{\mathrm{lb}}, 1]$ basin grids, finite-field spectra up to $\mathrm{AG}(8,3)$, $\mathrm{AG}(6,4)$, $\mathrm{AG}(7,5)$ plus all-$r$ simplex-vertex cuts ($k=9, 10$), all $23$ 2D fiber B&B certificates (with negative rejection checks), $54$ $\nu=0$ partition duals, Cantelli variance drops (`drop_cant`), all $61$ Pure-Cubic $\psi_\theta$ Bernsteins across $8$ regime branches, zero-gap Subcase 2b, and $\mathbb{F}_5$ / universal corollaries.
   ```bash
   python3 verify_zero_float.py
   python3 verify_independent.py
   ```
2. **Zero-Dependency Lean 4.31.0 Formalization (`Lean4/`):**
   Pure Lean `v4.31.0` core (`0 sorry`, `0 warnings`, `0 Classical.choice`, `0 Lean.ofReduceBool`) proving key algebraic stability and second-moment lemmas (`basin_indicator_quadratic_ineq_int`, `jbs_second_moment_t_cut_int`, `jbs_cauchy_schwarz_identity_int`, `cantelli_pointwise_int`, `psi_theta_pointwise_int`, `s3_triad_collinear_pairwise_ineq_int`, `quad_1d_convex_max_int`) alongside kernel-verified rational Euler tails, $5$ stability branches (conservative $S = 10^8$ fixed-point `Int` $8$-corner $S_3$-triad prover), multinomial/analytic $\mathbb{F}_4$/$\mathbb{F}_5$ high-dimension cuts (`thm_c58_analytic_cuts`, `k=9` and `k=10` across all $r \ge 2$), $54$ partition duals, Cantelli variance drops (`dropCant`), all $61$ Pure-Cubic $\psi_\theta$ Bernsteins across $8$ regime branches ($d=2, d=3, d\ge 4$), Subcase 2b tails, $\mathbb{F}_5$ exactness inequalities ($d=3$ and $d\ge 4$), and all universal corollaries (`AuditAxioms.lean`), parameterized over the explicit hypothesis typeclass `CertifiedSpectraAnd2DFiberTables` for exhaustive finite-field DFS and 2D-fiber certificates independently verified by both Python suites.
   ```bash
   cd Lean4
   lake build
   lake env lean AuditAxioms.lean
   ```

## License

MIT License. Copyright (c) 2026 Lluis Eriksson (`editor@airr.science`).
