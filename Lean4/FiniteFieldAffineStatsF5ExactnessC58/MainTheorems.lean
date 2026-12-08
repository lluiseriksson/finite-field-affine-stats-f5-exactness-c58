/-
  FiniteFieldAffineStatsF5ExactnessC58/MainTheorems.lean
  Top-level master theorems bundling all verified results of Cycle 58 (ARR-2026-205YJZQ4C29RNABR):
    1. `theorem_1_quotient_l1_stability` (kernel-decided)
    2. `theorem_2_spectra_and_duals_c58` (kernel-decided core spectra, analytic Simplex-Vertex & F_4/F_5 cuts, all 46 partition duals)
    3. `theorem_3_f5_all_d_exactness_and_universal` (kernel-decided 45 Bernstein cubics, Subcase 2b, complete F_5 all-d exactness, and universal bounds)
-/

import FiniteFieldAffineStatsF5ExactnessC58.Basic
import FiniteFieldAffineStatsF5ExactnessC58.Stability
import FiniteFieldAffineStatsF5ExactnessC58.Spectra
import FiniteFieldAffineStatsF5ExactnessC58.PartitionAndBernstein

namespace C58

theorem theorem_1_quotient_l1_stability :
    checkEulerBounds = true ∧
    checkF3StabilityBranch 2 (qNorm 16 27) (qNorm 2 27) (qNorm 21 40) (qNorm 7 8) = true ∧
    checkF3StabilityBranch 3 (qNorm 5601 10000) (qNorm 1 9) (qNorm 3 5) (qNorm 7 8) = true ∧
    checkF4StabilityBranch 2 (qNorm 45 64) (qNorm 2 5) (qNorm 17 20) = true ∧
    checkF4StabilityBranch 3 (qNorm 6885 10000) (qNorm 2 5) (qNorm 17 20) = true ∧
    checkF5StabilityBranch = true :=
  ⟨thm_euler_lower_bounds, thm_f3_d2_stability, thm_f3_d3_stability,
   thm_f4_d2_stability, thm_f4_d3_stability, thm_f5_d3_stability⟩

theorem theorem_2_spectra_and_duals_c58 :
    checkAG23Exact = true ∧
    checkAG24HasExact = true ∧
    checkAG25Q5K9 = true ∧
    checkHighDimsAnalytical = true ∧
    checkC58AnalyticCuts = true ∧
    checkAll46PartitionDuals = true :=
  ⟨thm_ag23_exact, thm_ag24_has_exact, thm_ag25_q5_k9_drop_47_195,
   thm_high_dims_exact, thm_c58_analytic_cuts, thm_all_46_partition_duals_exact⟩

theorem theorem_3_f5_all_d_exactness_and_universal
    (_hDual : CertifiedSpectraAnd2DFiberTables) :
    checkRegimeCert 32 3 2 60 (qNorm 1079 5000) (qNorm 37 20) (qNorm 19 5) (qNorm 39 800) (qNorm 75 100) pieces32 = true ∧
    checkRegimeCert 33 3 3 80 (qNorm 1079 5000) (qNorm 37 20) (qNorm 27 10) (qNorm 113 2500) (qNorm 97 100) pieces33 = true ∧
    checkRegimeCert 42 4 2 100 (qNorm 2499 10000) (qNorm 29 10) (qNorm 13 5) (qNorm 13 640) (qNorm 93 100) pieces42 = true ∧
    checkRegimeCert 43 4 3 60 (qNorm 2499 10000) (qNorm 72 25) (qNorm 11 5) (qNorm 7 256) (qNorm 91 100) pieces43 = true ∧
    checkRegimeCert 53 5 3 120 (qNorm 667 2000) (qNorm 189 50) (qNorm 3 2) (qNorm 43 1000) (qNorm 85 100) pieces53 = true ∧
    checkUniversalCorollaries = true :=
  ⟨thm_cert_3_2, thm_cert_3_3, thm_cert_4_2, thm_cert_4_3, thm_cert_5_3, thm_universal_corollaries⟩

end C58