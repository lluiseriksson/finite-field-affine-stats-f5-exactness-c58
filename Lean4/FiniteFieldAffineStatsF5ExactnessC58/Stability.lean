/-
  FiniteFieldAffineStatsF5ExactnessC58/Stability.lean
  Theorem 1 formalization in zero-dependency Lean 4.31.0:
    - Exact infinite Euler product lower bounds for q = 3, 4, 5,
    - Exact Bilinear Quotient-L^1 Basin inequality across [0, u_max] x [0, v_max],
    - Exact 5-branch Stability verification:
        * F_3^n (d=2 and d>=3) at eta0 = 1079/5000 (adaptive Stepped-SoS + 512 dyadic check),
        * F_4^n (d=2 and d>=3) at eta0 = 2499/10000 (et = 8/9*eta0, q_alpha = 8/3, 40-interval Cantelli),
        * F_5^n (d>=3) at eta0 = 3347/10000 (et = 5/8*eta0, q_alpha = 5/2, 40-interval Cantelli
          + explicit pointwise slope condition + adaptive grouped S_3-triad box check).
-/

import FiniteFieldAffineStatsF5ExactnessC58.Basic

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace C58

/-! ### 1. Exact Euler Product Tail Lower Bounds -/

def prodFactor (q j : Nat) : Q :=
  qNorm (Int.ofNat (q ^ j - 1)) (q ^ j)

def partialEulerProd (q : Nat) : Nat → Q
  | 0 => qOne
  | k + 1 => partialEulerProd q k * prodFactor q (k + 1)

def checkEulerBounds : Bool :=
  let N := 12
  let tail (q : Nat) : Q := qOne - qNorm 1 ((q - 1) * (q ^ N))
  let lb3 := partialEulerProd 3 N * tail 3
  let lb4 := partialEulerProd 4 N * tail 4
  let lb5 := partialEulerProd 5 N * tail 5
  qLt (qNorm 5601 10000) lb3 &&
  qLt (qNorm 6885 10000) lb4 &&
  qLt (qNorm 7603 10000) lb5 &&
  (partialEulerProd 3 2 == qNorm 16 27) &&
  (partialEulerProd 4 2 == qNorm 45 64)

theorem thm_euler_lower_bounds : checkEulerBounds = true := by decide

/-! ### 2. Exact Quotient-Projection L^1 Stability Bilinear Basin Checker -/

/-- Check corner non-positivity of bilinear/convex excess over `[0, u_max] x [0, v_max] x [c_lb, 1]`.
    By affinity in `ptr`, convexity in `v`, and linearity in `u`, checking `ptrLo = c_lb` and `1`
    (alongside `ptrHi`) certifies `[0, u_max] x [0, v_max] x [c_lb, 1]`. -/
def checkBilinearBasin (q : Nat) (uMax vMax ptrLo ptrHi a0 aq : Q) : Bool :=
  let A0 := qOfNat 2 * a0 - qSq a0
  let Aq := qOfNat 2 * aq - qSq aq
  let corner (ptr u v : Q) : Bool :=
    let ex := ptr * (-A0 * u - Aq * v + (A0 + qOfNat 2 * Aq) * u * v + qSq aq * qSq v)
      + ((qOne - ptr) / qOfNat (q - 1)) * u + (qOne - ptr) * v
    qLe ex qZero
  qLe qZero a0 && qLe a0 qOne && qLe qZero aq && qLe aq qOne &&
  qLt qZero uMax && qLt uMax qOne && qLt qZero vMax && qLt vMax qOne &&
  qLt qZero ptrLo && qLe ptrLo ptrHi && qLe ptrHi qOne &&
  corner ptrLo uMax qZero && corner ptrLo qZero vMax && corner ptrLo uMax vMax &&
  corner ptrHi uMax qZero && corner ptrHi qZero vMax && corner ptrHi uMax vMax &&
  corner qOne uMax qZero && corner qOne qZero vMax && corner qOne uMax vMax

/-- Universal scaled pointwise indicator bound:
    `D^2 * 1_{U=0,Z=0 or U=1,Z=1} <= (D - a0*U - aq*Z)^2 + (2*D*(a0+aq) - (a0+aq)^2)*U*Z`
    proved over `Int` for `0 <= D`, `0 <= a0 <= D`, `0 <= aq <= D`, `U in {0, 1}`, and `0 <= Z`. -/
theorem basin_indicator_quadratic_ineq_int (D a0 aq U Z : Int)
    (hD : 0 ≤ D) (ha0l : 0 ≤ a0) (ha0u : a0 ≤ D) (haql : 0 ≤ aq) (haqu : aq ≤ D)
    (hU : U = 0 ∨ U = 1) (hZ : 0 ≤ Z) :
    D * D * (if U = 0 ∧ Z = 0 then 1 else if U = 1 ∧ Z = 1 then 1 else 0) ≤
      (D - a0 * U - aq * Z) * (D - a0 * U - aq * Z) +
      (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) * U * Z := by
  have _ := hD
  have hsq : ∀ x : Int, 0 ≤ x * x := fun x =>
    match Int.le_total x 0 with
    | Or.inl h => Int.mul_nonneg_of_nonpos_of_nonpos h h
    | Or.inr h => Int.mul_nonneg h h
  rcases hU with hU0 | hU1
  · subst hU0
    by_cases hZ0 : Z = 0
    · subst hZ0; simp
    · simp [hZ0, Int.mul_zero, Int.sub_zero, Int.add_zero]
      exact hsq (D - aq * Z)
  · subst hU1
    by_cases hZ0 : Z = 0
    · subst hZ0; simp; exact hsq (D - a0)
    · by_cases hZ1 : Z = 1
      · subst hZ1
        have hId :
            (D - a0 - aq) * (D - a0 - aq) +
            (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) = D * D := by
          have hs : D - a0 - aq = D - (a0 + aq) := by omega
          rw [hs, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have ha1 : (a0 + aq) * D = D * (a0 + aq) := Int.mul_comm (a0 + aq) D
          have h2 : 2 * D * (a0 + aq) = 2 * (D * (a0 + aq)) := Int.mul_assoc 2 D (a0 + aq)
          rw [ha1, h2]; omega
        simp
        rw [hId]
        exact Int.le_refl _
      · have hSqNonneg : 0 ≤ (D - a0 - aq * Z) * (D - a0 - aq * Z) := hsq _
        have hCoef : 0 ≤ (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) := by
          have hFact : 2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq) = (a0 + aq) * (2 * D - (a0 + aq)) := by
            rw [Int.mul_sub, Int.mul_comm (a0 + aq) (2 * D)]
          rw [hFact]
          exact Int.mul_nonneg (by omega) (by omega)
        have hTail : 0 ≤ (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) * Z :=
          Int.mul_nonneg hCoef hZ
        simp [hZ1]
        exact Int.add_nonneg hSqNonneg hTail

/-- Exact discrete grouped `S_3`-triad pointwise indicator inequality:
    for `X1, X2, X3 in {0, 1}` and tail `T >= 0` with `1_{T=1} <= T - 2*P`. -/
theorem s3_triad_indicator_ineq_int (X1 X2 X3 T P : Int)
    (h1 : X1 = 0 ∨ X1 = 1) (h2 : X2 = 0 ∨ X2 = 1) (h3 : X3 = 0 ∨ X3 = 1)
    (hT : 0 ≤ T) (hP : (if T = 1 then (1 : Int) else 0) ≤ T - 2 * P) :
    (if X1 + X2 + X3 + T = 1 then (1 : Int) else 0) ≤
      (X1 + X2 + X3 - 2 * (X1 * X2 + X1 * X3 + X2 * X3) + 3 * X1 * X2 * X3) + (T - 2 * P) := by
  have _ := hT
  rcases h1 with h1v | h1v <;> rcases h2 with h2v | h2v <;> rcases h3 with h3v | h3v <;>
    (subst h1v; subst h2v; subst h3v; simp at *; try split at hP <;> split <;> omega)

/-- Exact collinear pairwise-independent triple expectation bound over `Int`:
    for `X1, X2, X3 in {0, 1}`, both `X1*X2*X3 <= X2*X3` and `(1-X1)(1-X2)(1-X3) >= 0` hold. -/
theorem s3_triad_collinear_pairwise_ineq_int (X1 X2 X3 : Int)
    (h1 : X1 = 0 ∨ X1 = 1) (h2 : X2 = 0 ∨ X2 = 1) (h3 : X3 = 0 ∨ X3 = 1) :
    X1 * X2 * X3 ≤ X2 * X3 ∧
    X1 * X2 * X3 ≤ 1 - X1 - X2 - X3 + (X1 * X2 + X1 * X3 + X2 * X3) := by
  rcases h1 with h1v | h1v <;> rcases h2 with h2v | h2v <;> rcases h3 with h3v | h3v <;>
    (subst h1v; subst h2v; subst h3v; simp)

/-- 1D coordinate-convex quadratic extremum on `[lo, hi]` over `Int`:
    if `0 <= a` and `lo <= x <= hi`, `(hi - lo) * P(x) <= (hi - x) * P(lo) + (x - lo) * P(hi)`,
    so any coordinate-convex quadratic achieves its box maximum at an endpoint (`8` box corners). -/
theorem quad_1d_convex_max_int (a b c x lo hi : Int)
    (ha : 0 ≤ a) (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    (hi - lo) * (a * x * x + b * x + c) ≤
      (hi - x) * (a * lo * lo + b * lo + c) + (x - lo) * (a * hi * hi + b * hi + c) := by
  have hsq : ∀ u v : Int, u * u - v * v = (u - v) * (u + v) := by
    intro u v
    simp only [Int.sub_mul, Int.mul_add]
    have hcomm : u * v = v * u := Int.mul_comm u v
    omega
  have hc : (hi - x) * c + (x - lo) * c - (hi - lo) * c = 0 := by
    rw [← Int.add_mul]
    have hsum : (hi - x) + (x - lo) = hi - lo := by omega
    rw [hsum]; exact Int.sub_self ((hi - lo) * c)
  have hb : (hi - x) * (b * lo) + (x - lo) * (b * hi) - (hi - lo) * (b * x) = 0 := by
    have t1 : (hi - x) * (b * lo) = (hi - x) * lo * b := by ac_rfl
    have t2 : (x - lo) * (b * hi) = (x - lo) * hi * b := by ac_rfl
    have t3 : (hi - lo) * (b * x) = (hi - lo) * x * b := by ac_rfl
    rw [t1, t2, t3, ← Int.add_mul, ← Int.sub_mul]
    have z : (hi - x) * lo + (x - lo) * hi - (hi - lo) * x = 0 := by
      simp only [Int.sub_mul]
      have p1 : hi * lo = lo * hi := Int.mul_comm hi lo
      have p2 : x * lo = lo * x := Int.mul_comm x lo
      have p3 : x * hi = hi * x := Int.mul_comm x hi
      omega
    rw [z, Int.zero_mul]
  have haId :
      (hi - x) * (a * lo * lo) + (x - lo) * (a * hi * hi) - (hi - lo) * (a * x * x) =
        a * ((hi - x) * (x - lo) * (hi - lo)) := by
    have m1 : (hi - x) * (a * lo * lo) = a * ((hi - x) * (lo * lo)) := by ac_rfl
    have m2 : (x - lo) * (a * hi * hi) = a * ((x - lo) * (hi * hi)) := by ac_rfl
    have m3 : (hi - lo) * (a * x * x) = a * ((hi - lo) * (x * x)) := by ac_rfl
    rw [m1, m2, m3, ← Int.mul_add, ← Int.mul_sub]
    congr 1
    have hde : (hi - x) * (lo * lo) + (x - lo) * (hi * hi) - (hi - lo) * (x * x) =
        (x - lo) * (hi * hi - x * x) - (hi - x) * (x * x - lo * lo) := by
      simp only [Int.mul_sub, Int.sub_mul]
      omega
    rw [hde, hsq hi x, hsq x lo]
    have k1 : (x - lo) * ((hi - x) * (hi + x)) = (hi - x) * (x - lo) * (hi + x) := by ac_rfl
    have k2 : (hi - x) * ((x - lo) * (x + lo)) = (hi - x) * (x - lo) * (x + lo) := by ac_rfl
    rw [k1, k2, ← Int.mul_sub]
    congr 1
    omega
  have hdiff :
      ((hi - x) * (a * lo * lo + b * lo + c) + (x - lo) * (a * hi * hi + b * hi + c)) -
        (hi - lo) * (a * x * x + b * x + c) =
      a * ((hi - x) * (x - lo) * (hi - lo)) := by
    simp only [Int.mul_add]
    omega
  have hnn1 : 0 ≤ hi - lo := by omega
  have hnn2 : 0 ≤ hi - x := by omega
  have hnn3 : 0 ≤ x - lo := by omega
  have hprod : 0 ≤ a * ((hi - x) * (x - lo) * (hi - lo)) :=
    Int.mul_nonneg ha (Int.mul_nonneg (Int.mul_nonneg hnn2 hnn3) hnn1)
  omega

/-! ### 3. Root / SoS / Adaptive Box Checkers (Fuel-Bounded, Zero `let rec` Issues) -/

def steppedSumSq (R U : Q) : Q :=
  if qLe R qZero || qLe U qZero then qZero
  else
    let k := qFloorNat (rDiv R U)
    let rem := rSub R (rMul (qOfNat k) U)
    rAdd (rMul (qOfNat k) (rSq U)) (rSq rem)

def f3BoxEmpty (fuel : Nat) (shi rm sig : Q) (checkCd : Bool) (MA MB rA rB : Q) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    let cond := if checkCd then qLt (rMul (rSub qOne shi) MB) rA else qLt MB rA
    if cond then true
    else
      let diff := rSub MB rA
      let Rmax := if qLe diff qZero then qZero else diff
      let Umax := qMin rB (rDiv (rMul rm MB) rA)
      if qLt (rAdd (rSq rB) (steppedSumSq Rmax Umax)) (rMul sig (rSq MA)) then true
      else
        if qLe (rSub rB rA) (rSub MB MA) then
          let MM := rMid MA MB
          f3BoxEmpty f shi rm sig checkCd MA MM rA rB &&
          f3BoxEmpty f shi rm sig checkCd MM MB rA rB
        else
          let rM := rMid rA rB
          f3BoxEmpty f shi rm sig checkCd MA MB rA rM &&
          f3BoxEmpty f shi rm sig checkCd MA MB rM rB

def checkF3StabilityBranch (dMin : Nat) (cLb missCd a0 aq : Q) : Bool :=
  let eta0 := qNorm 1079 5000
  let disc := qNorm 46233 125000
  let rp := qMid qOne disc
  let rm := qDiv (qOne - disc) (qOfNat 2)
  let sig := ((qOne - eta0) * (qOne - eta0) - rm) / (qOne - rm)
  let Mmax := qNorm 22839 10000
  let slo := qNorm 677 5000
  let shi := qNorm 332 625
  let ptrHi := if dMin == 2 then qNorm 16 27 else qNorm 416 729
  let muMin := rp / (qOne - shi)
  let M1 := qNorm 9 5
  let pp := qNorm (Int.ofNat (3 ^ dMin - 1)) (3 * (3 ^ (dMin + 1) - 1))
  let ppHi := qNorm 1 9
  let qd := qOfNat (3 ^ dMin)
  let c0Ok := qLt qOne (qd * rp) && qLt (qd / qSq (qd * rp - qOne)) cLb
  let cltd := missCd + (qOne - missCd) * qNorm 3 2 * rm
  let cgt2 := qOne / (qOfNat 9 * sig)
  let vtxOk := qLe (qSq disc) (qOne - qOfNat 4 * eta0) && qLt (qOfNat 2 * rm) rp
  let rootOk :=
    qLt (qOfNat 3 * qSq slo - qOfNat 2 * slo + eta0) qZero &&
    qLt (qOfNat 3 * qSq shi - qOfNat 2 * shi + eta0) qZero &&
    qLt qOne (sig * Mmax)
  let basinOk := checkBilinearBasin 3 (qOne - rp) (slo / (qOne - slo)) cLb ptrHi a0 aq
  let branchOk := c0Ok && qLt cltd cLb && qLt cgt2 cLb
  let boxesOk :=
    f3BoxEmpty 22 shi rm sig true muMin Mmax rp qOne &&
    f3BoxEmpty 22 shi rm sig false M1 Mmax rp qOne
  let cd1End := qLt qOne (sig * qSq M1) &&
    qLe (qOfNat 2 * ppHi * sig * M1) (qNorm 1 3) &&
    qLt (M1 / qOfNat 3 - pp * (sig * qSq M1 - qOne)) cLb &&
    qLt (rm * M1 / qOfNat 3) cLb
  vtxOk && rootOk && basinOk && branchOk && boxesOk && cd1End

def cantelli40CheckAux (sig rm cLb muMin step : Q) : Nat → Bool
  | 0 => true
  | i + 1 =>
    if !cantelli40CheckAux sig rm cLb muMin step i then false
    else
      let uA := muMin + qOfNat i * step
      let uB := muMin + qOfNat (i + 1) * step
      let vtx := qOne / (qOfNat 2 * sig)
      let v0 := qMax qZero (qMax (uA - sig * qSq uA) (uB - sig * qSq uB))
      let vmax := if qLe uA vtx && qLe vtx uB then qMax v0 (qOne / (qOfNat 4 * sig)) else v0
      let cant := vmax / (vmax + qSq (uA - qOne))
      let nt := qMin qOne (rm * uB)
      qLt cant cLb && qLt (cLb * cant + (qOne - cLb) * nt) cLb

def checkF4StabilityBranch (dMin : Nat) (cLb a0 aq : Q) : Bool :=
  let eta0 := qNorm 2499 10000
  let et := qNorm 8 9 * eta0
  let disc := qNorm 166933 500000
  let rp := qMid qOne disc
  let rm := qDiv (qOne - disc) (qOfNat 2)
  let sig := ((qOne - eta0) * (qOne - eta0) - rm) / (qOne - rm)
  let Mmax := qNorm 581 200
  let slo := qNorm 317 2000
  let shi := qNorm 1183 2000
  let ptrHi := if dMin == 2 then qNorm 45 64 else qNorm 2835 4096
  let muMin := rp / (qOne - shi)
  let pp := qNorm (Int.ofNat (4 ^ dMin - 1)) (4 * (4 ^ (dMin + 1) - 1))
  let ppHi := qNorm 1 16
  let qd := qOfNat (4 ^ dMin)
  let c0Ok := qLt qOne (qd * rp) && qLt (qd / qSq (qd * rp - qOne)) cLb
  let missCd := if dMin == 2 then qNorm 3 64 else qNorm 1 16
  let qa := qNorm 8 3
  let step := (Mmax - muMin) / qOfNat 40
  c0Ok &&
  qLe (qSq disc) (qOne - qOfNat 4 * et) &&
  qLt (qOfNat 2 * rm) rp &&
  qLt qOne (sig * Mmax) &&
  qLt (qa * qSq slo - qOfNat 2 * slo + eta0) qZero &&
  qLt (qa * qSq shi - qOfNat 2 * shi + eta0) qZero &&
  checkBilinearBasin 4 (qOne - rp) (slo / (qOne - slo)) cLb ptrHi a0 aq &&
  qLt (missCd + (qOne - missCd) * qNorm 4 3 * rm) cLb &&
  qLt (qOne / (qOfNat 16 * sig)) cLb &&
  qLt muMin Mmax &&
  cantelli40CheckAux sig rm cLb muMin step 40 &&
  qLe (qOfNat 2 * ppHi * sig * Mmax) (qNorm 1 4) &&
  qLt (Mmax / qOfNat 4 - pp * (sig * qSq Mmax - qOne)) cLb &&
  qLt (rm * Mmax / qOfNat 4) cLb

def fdivPos (a b : Int) : Int := if a ≤ 0 then 0 else a / b
def cdivPos (a b : Int) : Int := if a ≤ 0 then 0 else (a + b - 1) / b

/-- Conservative fixed-point Int (`S = 10^8`, zero-GCD) adaptive grouped `S_3`-triad box prover
    on `[M0, Mmax] x [rp, 1] x [0, 1]^2` across `pp5 in [31/780, 1/25]` (`lcm = 19500`). -/
def f5TriadBox (fuel : Nat) (rmHi sigLo S mA mB r1A r1B r2A r2B r3A r3B : Int) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if mB < r1A || r1B < r2A || mB < r1A + r2A || r2B < r3A || mB < r1A + r2A + r3A then
      true
    else
      let remMax := max 0 (mB - r1A - r2A - r3A)
      let r4Ub := min r3B remMax
      let tailMax2 :=
        if r3B ≤ 0 then 0
        else
          let qt := remMax / r3B
          let remt := remMax - qt * r3B
          qt * r3B * r3B + remt * remt
      if S * (r1B * r1B + r2B * r2B + r3B * r3B + tailMax2) < sigLo * mA * mA then
        true
      else
        let rhsThresh := 7603 * 19500 * S * S
        let s123Min := r1A * r2A + r1A * r3A + r2A * r3A
        let p123MinHi := cdivPos (r1A * r2A * r3A) S
        let sigMA2 := fdivPos (sigLo * mA * mA) S
        let z2Lb := max 0 (sigMA2 - r1B * r1B - r2B * r2B - r3B * r3B - r4Ub * r4Ub)
        let v1Nc := 3900 * mB * S - (2 * 775 * s123Min - 468 * p123MinHi + 775 * z2Lb)
        let ncOk1 := v1Nc * 10000 < rhsThresh
        let isCol := S * s123Min ≤ 2 * rmHi * mB
        let leafOk : Bool :=
          if !ncOk1 then false
          else if !isCol then true
          else
            let p1A2A := r1A * r2A; let p1A2B := r1A * r2B; let p1B2A := r1B * r2A; let p1B2B := r1B * r2B
            let p1A3A := r1A * r3A; let p1A3B := r1A * r3B; let p1B3A := r1B * r3A; let p1B3B := r1B * r3B
            let p2A3A := r2A * r3A; let p2A3B := r2A * r3B; let p2B3A := r2B * r3A; let p2B3B := r2B * r3B
            let la000 := 2 * (p1A2A + p1A3A) - p2A3A; let la001 := 2 * (p1A2A + p1A3B) - p2A3B
            let la010 := 2 * (p1A2B + p1A3A) - p2B3A; let la011 := 2 * (p1A2B + p1A3B) - p2B3B
            let la100 := 2 * (p1B2A + p1B3A) - p2A3A; let la101 := 2 * (p1B2A + p1B3B) - p2A3B
            let la110 := 2 * (p1B2B + p1B3A) - p2B3A; let la111 := 2 * (p1B2B + p1B3B) - p2B3B
            let laMin := min (min (min la000 la001) (min la010 la011)) (min (min la100 la101) (min la110 la111))
            let s1A := r1A - S; let s1B := r1B - S
            let s00 := s1A + r2A; let s01 := s1A + r2B; let s10 := s1B + r2A; let s11 := s1B + r2B
            let lb000 := 3 * S * (s00 + r3A) - (p1A2A + p1A3A + p2A3A)
            let lb001 := 3 * S * (s00 + r3B) - (p1A2A + p1A3B + p2A3B)
            let lb010 := 3 * S * (s01 + r3A) - (p1A2B + p1A3A + p2B3A)
            let lb011 := 3 * S * (s01 + r3B) - (p1A2B + p1A3B + p2B3B)
            let lb100 := 3 * S * (s10 + r3A) - (p1B2A + p1B3A + p2A3A)
            let lb101 := 3 * S * (s10 + r3B) - (p1B2A + p1B3B + p2A3B)
            let lb110 := 3 * S * (s11 + r3A) - (p1B2B + p1B3A + p2B3A)
            let lb111 := 3 * S * (s11 + r3B) - (p1B2B + p1B3B + p2B3B)
            let lbMin := min (min (min lb000 lb001) (min lb010 lb011)) (min (min lb100 lb101) (min lb110 lb111))
            let twoS3PLb := max laMin lbMin
            let v1Col775 := 3900 * mB * S - 775 * (twoS3PLb + z2Lb)
            let v1Col780 := 3900 * mB * S - 780 * (twoS3PLb + z2Lb)
            if max v1Col775 v1Col780 * 10000 < rhsThresh then true
            else if z2Lb ≤ 0 then false
            else
              let r4Eq3 := r1B + r2B + 2 * r3B ≤ mA
              let c3 : Int := if r4Eq3 then 2 else 1
              let q1A := r1A * r1A; let q1B := r1B * r1B
              let q2A := r2A * r2A; let q2B := r2B * r2B
              let q3A := c3 * (r3A * r3A); let q3B := c3 * (r3B * r3B)
              let ss000 := q1A + q2A + q3A; let ss001 := q1A + q2A + q3B
              let ss010 := q1A + q2B + q3A; let ss011 := q1A + q2B + q3B
              let ss100 := q1B + q2A + q3A; let ss101 := q1B + q2A + q3B
              let ss110 := q1B + q2B + q3A; let ss111 := q1B + q2B + q3B
              let gaMax := max (max (max (ss000 - la000) (ss001 - la001)) (max (ss010 - la010) (ss011 - la011)))
                               (max (max (ss100 - la100) (ss101 - la101)) (max (ss110 - la110) (ss111 - la111)))
              let gbMax := max (max (max (ss000 - lb000) (ss001 - lb001)) (max (ss010 - lb010) (ss011 - lb011)))
                               (max (max (ss100 - lb100) (ss101 - lb101)) (max (ss110 - lb110) (ss111 - lb111)))
              let gColUb := min gaMax gbMax
              let extraR4 := if r4Eq3 then 0 else r4Ub * r4Ub
              let sigMB2 := fdivPos (sigLo * mB * mB) S
              let diff2 := sigMB2 - (extraR4 + gColUb)
              let v2Col775 := 3900 * mB * S - 775 * diff2
              let v2Col780 := 3900 * mB * S - 780 * diff2
              max v2Col775 v2Col780 * 10000 < rhsThresh
        if leafOk then true
        else
          let dM := (mB - mA) / 5
          let dr1 := r1B - r1A
          let dr2 := r2B - r2A
          let dr3 := r3B - r3A
          if dr1 ≤ dM && dr2 ≤ dM && dr3 ≤ dM then
            let mM := (mA + mB) / 2
            f5TriadBox f rmHi sigLo S mA mM r1A r1B r2A r2B r3A r3B &&
            f5TriadBox f rmHi sigLo S mM mB r1A r1B r2A r2B r3A r3B
          else if dr2 ≤ dr1 && dr3 ≤ dr1 then
            let rM := (r1A + r1B) / 2
            f5TriadBox f rmHi sigLo S mA mB r1A rM r2A r2B r3A r3B &&
            f5TriadBox f rmHi sigLo S mA mB rM r1B r2A r2B r3A r3B
          else if dr3 ≤ dr2 then
            let rM := (r2A + r2B) / 2
            f5TriadBox f rmHi sigLo S mA mB r1A r1B r2A rM r3A r3B &&
            f5TriadBox f rmHi sigLo S mA mB r1A r1B rM r2B r3A r3B
          else
            let rM := (r3A + r3B) / 2
            f5TriadBox f rmHi sigLo S mA mB r1A r1B r2A r2B r3A rM &&
            f5TriadBox f rmHi sigLo S mA mB r1A r1B r2A r2B rM r3B

def checkF5StabilityBranch : Bool :=
  let eta0 := qNorm 3347 10000
  let et := qNorm 5 8 * eta0
  let cLb := qNorm 7603 10000
  let disc := qNorm 202021 500000
  let rp := qMid qOne disc
  let rm := qDiv (qOne - disc) (qOfNat 2)
  let sig := ((qOne - eta0) * (qOne - eta0) - rm) / (qOne - rm)
  let Mmax := qNorm 9707 2000
  let slo := qNorm 149 625
  let shi := qNorm 351 625
  let muMin := rp / (qOne - shi)
  let pp5 := qNorm 31 780
  let pp5Hi := qNorm 1 25
  let qd5 := qOfNat 125
  let c0Ok := qLt qOne (qd5 * rp) && qLt (qd5 / qSq (qd5 * rp - qOne)) cLb
  let M0 := qNorm 38 10
  let qa := qNorm 5 2
  let missCd := qNorm 1 25
  let step := (Mmax - muMin) / qOfNat 40
  let S : Int := 100000000
  let rmHi := cdivPos (rm.num * S) (Int.ofNat rm.den)
  let sigLo := fdivPos (sig.num * S) (Int.ofNat sig.den)
  let mB := cdivPos (Mmax.num * S) (Int.ofNat Mmax.den)
  let rpLo := fdivPos (rp.num * S) (Int.ofNat rp.den)
  c0Ok &&
  qLe (qSq disc) (qOne - qOfNat 4 * et) &&
  qLt (qOfNat 2 * rm) rp &&
  qLt qOne (sig * Mmax) &&
  qLt qOne (sig * qSq M0) &&
  qLt (qa * qSq slo - qOfNat 2 * slo + eta0) qZero &&
  qLt (qa * qSq shi - qOfNat 2 * shi + eta0) qZero &&
  checkBilinearBasin 5 (qOne - rp) (slo / (qOne - slo)) cLb (qNorm 11904 15625) (qNorm 17 20) (qNorm 31 40) &&
  qLt (missCd + (qOne - missCd) * qNorm 5 4 * rm) cLb &&
  qLt (qOne / (qOfNat 25 * sig)) cLb &&
  cantelli40CheckAux sig rm cLb muMin step 40 &&
  qLe (qOfNat 2 * pp5Hi * sig * Mmax) (qNorm 1 5) &&
  qLt (rm * Mmax / qOfNat 5) cLb &&
  qLt (M0 / qOfNat 5 - pp5 * (sig * qSq M0 - qOne)) cLb &&
  f5TriadBox 36 rmHi sigLo S 380000000 mB rpLo S 0 S 0 S

theorem thm_f3_d2_stability : checkF3StabilityBranch 2 (qNorm 16 27) (qNorm 2 27) (qNorm 21 40) (qNorm 7 8) = true := by decide
theorem thm_f3_d3_stability : checkF3StabilityBranch 3 (qNorm 5601 10000) (qNorm 1 9) (qNorm 3 5) (qNorm 7 8) = true := by decide
theorem thm_f4_d2_stability : checkF4StabilityBranch 2 (qNorm 45 64) (qNorm 2 5) (qNorm 17 20) = true := by decide
theorem thm_f4_d3_stability : checkF4StabilityBranch 3 (qNorm 6885 10000) (qNorm 2 5) (qNorm 17 20) = true := by decide
theorem thm_f5_d3_stability : checkF5StabilityBranch = true := by decide

end C58
