# All-Dimension $\mathbb{F}_5$ Subspace-Hitting Exactness, High-Weight $\mathrm{AG}(3,4)$ Spectra, and Universal Thresholds $\frac{13}{40 q^2}$

Machine-verified and zero-float verified proof companion for **Cycle 58** (`ARR-2026-205YJZQ4C29RNABR`, by **Lluis Eriksson**, Östersund, Sweden).

## Summary of Proven Breakthroughs

For prime powers $q \ge 3$ and dimensions $d \ge 2$, define $\lambda^*_q(d, 1) := \limsup_{n \to \infty} \max_{A \subseteq \mathbb{F}_q^n} \mathbb{P}_{F \in \mathrm{Aff}_d(\mathbb{F}_q^n)}(|F \cap A| = 1)$ and $c_q(d, 0) := \prod_{j=1}^d (1 - q^{-j})$. Prior work resolved exactness $\lambda^*_q(d, 1) = c_q(d, 0)$ for all $q \ge 7, d \ge 2$ and for $(q, d) = (5, 2)$ ($\frac{96}{125}$). In Cycle 58 we **resolve exactness completely for $\mathbb{F}_5$ in all dimensions $d \ge 2$** and sharpen every remaining open regime in $\mathbb{F}_3$ and $\mathbb{F}_4$:

| Regime | Cycle 57 $\lambda^*$ | **Cycle 58 $\lambda^*$** | Exact Drop $\frac{q-1}{q} - \lambda^*$ | Normalized $q^2 \times \mathrm{Drop}$ | Asymptotic Target / Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $(3, 2)$ | $\frac{89}{144}$ | **$\frac{1483}{2400} = \frac{2}{3} - \frac{39}{800}$** | $\frac{39}{800} = 0.04875$ | $\frac{351}{800} = 0.43875$ | $c_3(2,0)=\frac{16}{27}$ (`65.8%` gap closed) |
| $(3, d \ge 3)$ | $\frac{179}{288}$ | **$\frac{4661}{7500} = \frac{2}{3} - \frac{113}{2500}$** | $\frac{113}{2500} = 0.04520$ | $\frac{1017}{2500} = 0.40680 > \frac{13}{32}$ | $c_3(3,0)=\frac{416}{729}$ (`47.1%` gap closed) |
| $(4, 2)$ | $\frac{421}{576}$ | **$\frac{467}{640} = \frac{3}{4} - \frac{13}{640}$** | $\frac{13}{640} \approx 0.02031$ | $\frac{13}{40} = 0.32500$ | $c_4(2,0)=\frac{45}{64}$ (`43.3%` gap closed) |
| $(4, d \ge 3)$ | $\frac{325}{448}$ | **$\frac{185}{256} = \frac{3}{4} - \frac{7}{256}$** | $\frac{7}{256} \approx 0.02734$ | $\frac{7}{16} = 0.43750$ | $c_4(3,0)=\frac{2835}{4096}$ (`47.3%` gap closed) |
| $(5, d \ge 3)$ | $\frac{267}{350}$ | **$c_5(d, 0)$ (non-line $\le \frac{757}{1000}$)** | Exact $c_5(d, 0)$ ($\ge \frac{43}{1000}$ non-line) | Exact ($1.07500$ non-line) | **EXACTNESS RESOLVED ALL $d \ge 2$** ($\frac{757}{1000} < \frac{7603}{10000} < c_5(\infty,0)$) |

**Universal Corollaries:**
- **Complete $\mathbb{F}_5$ Exactness ($\forall d \ge 2$):** $\lambda^*_5(d, 1) = c_5(d, 0)$ for every $d \ge 2$, closing all prime powers $q \ge 5, d \ge 2$.
- **All $q \ge 3, d \ge 2$:** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{13}{40 q^2}$ (up from $\frac{11}{36 q^2}$).
- **All $q \ge 3, d \ge 3$:** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{13}{32 q^2}$ (up from $\frac{11}{28 q^2}$).
- **All $q \ge 4, d \ge 3$:** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{7}{16 q^2}$ (up from $\frac{11}{28 q^2}$).

## Key Innovations in Cycle 58

1. **Simplex-Vertex $1$-Hit Bound & Complete $k=9$ $\mathrm{AG}(r, 5)$ Dominance ($r = 2 \dots \infty$):**
   Resolves all affine span dimensions for $k = 9$ line-free subsets over $\mathbb{F}_5$: exact search in $\mathrm{AG}(3,5)$ ($155$ planes) gives $N_1 \le 74 < 80$ (so $5 \cdot 74 = 370 \le 400$); analytical 2-direction & Case II classification in $\mathrm{AG}(4,5)$ gives $N_1 \le 400/780$; $1$-non-axis + $5$-star direction-counting in $\mathrm{AG}(5,5)$ gives $N_1 \le 1920/3905$; and the elementary **Simplex-Vertex $1$-Hit Bound** proves $N_1 \le 9 \cdot 4^{r-1} \le \frac{20}{39} \frac{5(5^r-1)}{4}$ for all $r \ge 6$. Together with $r = 2$ ($\frac{16}{30} \to \frac{400}{780}$), this unconditionally secures $\mathrm{drop}_{\mathrm{free}}(5, 9, d \ge 3) \ge \frac{56}{195}$ across every dimension $d \ge 3$, pushing the Bernstein-Secant certificate to $0.7570 < 0.7603 < c_5(\infty, 0) \le c_5(d, 0)$.
2. **Exact High-Weight $\mathrm{AG}(3, 4)$ Spectra up to $k = 14$ & $\mathrm{AG}(4,4)$ Line-Free $k=5..9$:**
   Using $\mathrm{AGL}(3,4)$ stabilizer-chain reduction with exact Case~1 ($3$-free) and Case~2 ($3$-collinear) decomposition, we determine the exact hyperplane $1$-hitting maxima in $\mathrm{AG}(3,4)$ across $k = 4 \dots 14$: $\{44, 44, 48, 38, 35, 29, 25, 21, 18, 16, 15\}$ (line-free) and $\{52, 44, 40, 36, 28, 24, 19, 16, 14, 12\}$ ($k = 5 \dots 14$, has-line), outperforming the 2D fiber duals across $k = 9 \dots 14$ and lifting $(4, 2)$ to $\frac{467}{640}$. Similarly, exact $\mathrm{AG}(4,4)$ line-free ($k = 5..9 \to \{135, 135, 123, 120, 109\}$), $\mathrm{AG}(5,4)$ line-free ($k=9 \le 378 \le 464$), and $r = 5 \dots 8$ $\mathbb{F}_4$ cuts secure $\mathrm{drop}_{\mathrm{free}}(4, 8, d \ge 3) = \frac{115}{340}$ and $\mathrm{drop}_{\mathrm{free}}(4, 9, d \ge 3) = \frac{139}{340}$, raising $(4, d \ge 3)$ to $\frac{185}{256}$.

## Verification Architecture & Reproducibility

1. **Dual Standalone Zero-Float Stdlib Python Suites (`verify_zero_float.py`, `verify_independent.py`):**
   Zero cross-module imports, each AST-audited against all `float` literals and `float(...)` calls, verifying all stability branches, finite-field spectra up to $\mathrm{AG}(8,3)$, $\mathrm{AG}(6,4)$, $\mathrm{AG}(5,5)$ plus all-$r$ simplex-vertex cuts, all $17$ 2D fiber B&B certificates (with negative rejection checks), $46$ partition duals, $45$ Bernstein-Secant cubics, Subcase 2b, and $\mathbb{F}_5$ / universal corollaries.
   ```bash
   python3 verify_zero_float.py
   python3 verify_independent.py
   ```
2. **Zero-Dependency Lean 4.31.0 Formalization (`Lean4/`):**
   Pure Lean `v4.31.0` core (`0 sorry`, `0 warnings`, `0 Classical.choice`, `0 Lean.ofReduceBool`) kernel-verifying all rational Euler tails, $5$ stability branches, multinomial/analytic $\mathbb{F}_4$/$\mathbb{F}_5$ high-dimension cuts (`thm_c58_analytic_cuts`), `simplex_vertex_hit_bound`, $46$ partition duals, $45$ Bernstein cubics, Subcase 2b tails, $\mathbb{F}_5$ all-dimension exactness inequality (`757/1000 < 7603/10000`), and all universal corollaries alongside `#print axioms` audit (`AuditAxioms.lean`).
   ```bash
   cd Lean4
   lake build
   lake env lean AuditAxioms.lean
   ```

## License

MIT License. Copyright (c) 2026 Lluis Eriksson (`editor@airr.science`).
