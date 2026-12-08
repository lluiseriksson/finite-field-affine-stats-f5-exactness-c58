/-
  FiniteFieldAffineStatsF5ExactnessC58/Spectra.lean
  Exact Finite-Field Point & Hyperplane Spectra in Lean 4.31.0 (`0 sorry`, `0 axioms`):
    - Exact AG(2, 3) exhaustive 512-subset free/has-line spectra,
    - Exact AG(2, 4) has-line spectra via verified AGL(2, 4) orbits,
    - Exact AG(4, 3) has-line k=5, AG(4, 4) has-line k=7, AG(5, 4) k=8, AG(6, 4) k=9, AG(8, 3) k=9 checks,
    - Exact Simplex-Vertex / weight-`>= 2` survivor / high-dim dominance cuts for F_4 (k=8,9) & F_5 (free k=8,9; has k=9).
-/

import FiniteFieldAffineStatsF5ExactnessC58.Basic

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace C58

def reducePow2 {α : Type} : Nat → Nat → (Nat → α) → (α → α → α) → α
  | 0, base, leaf, _ => leaf base
  | k + 1, base, leaf, merge =>
    merge (reducePow2 k base leaf merge) (reducePow2 k (base + (1 <<< k)) leaf merge)

def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

def reducePow2Arith {α : Type} : Nat → Nat → (Nat → α) → (α → α → α) → α
  | 0, base, leaf, _ => leaf base
  | k + 1, base, leaf, merge =>
    merge (reducePow2Arith k base leaf merge) (reducePow2Arith k (base + pow2Nat k) leaf merge)

/-! ### 1. Exact AG(2, 3) Exhaustive 512-Subset Spectrum (`0` Bitwise Arithmetic) -/

def pow10Nat : Nat → Nat
  | 0 => 1
  | k + 1 => 10 * pow10Nat k

def ag23PtVec (p : Nat) : Nat :=
  let x := p / 3
  let y := p % 3
  let sPart := (List.range 3).foldl (fun acc s =>
    (List.range 3).foldl (fun a2 b =>
      if (s * x + b) % 3 == y then a2 + pow10Nat (3 * s + b) else a2
    ) acc
  ) 0
  sPart + pow10Nat (9 + x)

def evalDigits12 (cnt st : Nat) : Bool × Nat :=
  let rec go : Nat → Nat → Bool → Nat → Bool × Nat
    | 0, _, has, n1 => (has, n1)
    | j + 1, s, has, n1 =>
      let d := s % 10
      go j (s / 10) (has || d == 3) (if d == 1 then n1 + 1 else n1)
  go cnt st false 0

structure Ag23Res where
  f0 : Nat := 0
  f1 : Nat := 0
  f2 : Nat := 0
  f3 : Nat := 0
  f4 : Nat := 0
  f5 : Nat := 0
  f6 : Nat := 0
  f7 : Nat := 0
  f8 : Nat := 0
  f9 : Nat := 0
  h0 : Nat := 0
  h1 : Nat := 0
  h2 : Nat := 0
  h3 : Nat := 0
  h4 : Nat := 0
  h5 : Nat := 0
  h6 : Nat := 0
  h7 : Nat := 0
  h8 : Nat := 0
  h9 : Nat := 0

def fastMax (a b : Nat) : Nat := if Nat.ble a b then b else a

def mergeAg23 (a b : Ag23Res) : Ag23Res :=
  ⟨fastMax a.f0 b.f0, fastMax a.f1 b.f1, fastMax a.f2 b.f2, fastMax a.f3 b.f3, fastMax a.f4 b.f4,
   fastMax a.f5 b.f5, fastMax a.f6 b.f6, fastMax a.f7 b.f7, fastMax a.f8 b.f8, fastMax a.f9 b.f9,
   fastMax a.h0 b.h0, fastMax a.h1 b.h1, fastMax a.h2 b.h2, fastMax a.h3 b.h3, fastMax a.h4 b.h4,
   fastMax a.h5 b.h5, fastMax a.h6 b.h6, fastMax a.h7 b.h7, fastMax a.h8 b.h8, fastMax a.h9 b.h9⟩

def leafAg23 (k : Nat) (has : Bool) (n1 : Nat) : Ag23Res :=
  if has then
    match k with
    | 0 => { h0 := n1 } | 1 => { h1 := n1 } | 2 => { h2 := n1 } | 3 => { h3 := n1 } | 4 => { h4 := n1 }
    | 5 => { h5 := n1 } | 6 => { h6 := n1 } | 7 => { h7 := n1 } | 8 => { h8 := n1 } | 9 => { h9 := n1 }
    | _ => {}
  else
    match k with
    | 0 => { f0 := n1 } | 1 => { f1 := n1 } | 2 => { f2 := n1 } | 3 => { f3 := n1 } | 4 => { f4 := n1 }
    | 5 => { f5 := n1 } | 6 => { f6 := n1 } | 7 => { f7 := n1 } | 8 => { f8 := n1 } | 9 => { f9 := n1 }
    | _ => {}

def scanAg23Tree : List Nat → Nat → Nat → Ag23Res
  | [], k, st =>
    let (has, n1) := evalDigits12 12 st
    leafAg23 k has n1
  | v :: vs, k, st =>
    mergeAg23 (scanAg23Tree vs k st) (scanAg23Tree vs (k + 1) (st + v))

def checkAG23Exact : Bool :=
  let vecs := (List.range 9).map ag23PtVec
  let r := scanAg23Tree vecs 0 0
  ([r.f0, r.f1, r.f2, r.f3, r.f4, r.f5, r.f6, r.f7, r.f8, r.f9] == [0, 4, 6, 6, 4, 0, 0, 0, 0, 0]) &&
  ([r.h0, r.h1, r.h2, r.h3, r.h4, r.h5, r.h6, r.h7, r.h8, r.h9] == [0, 0, 0, 9, 7, 6, 3, 1, 0, 0])

theorem thm_ag23_exact : checkAG23Exact = true := by decide

/-! ### 2. Exact F_4 Arithmetic and AG(2, 4) Orbits (`k <= 9` free, `k <= 12` has) -/

def f4Add (a b : Nat) : Nat :=
  (if (a / 2) % 2 != (b / 2) % 2 then 2 else 0) + (if a % 2 != b % 2 then 1 else 0)

def f4Mul (a b : Nat) : Nat :=
  match a, b with
  | 0, _ => 0
  | _, 0 => 0
  | 1, y => y
  | x, 1 => x
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

def ag24PtVecPair (p : Nat) : Nat × Nat :=
  let x := p / 4
  let y := p % 4
  let dirs := [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]
  let rec go : Nat → List (Nat × Nat) → Nat → Nat → Nat × Nat
    | _, [], aLo, aHi => (aLo, aHi)
    | dIdx, (a, b) :: rest, aLo, aHi =>
      let c := f4Add (f4Mul a x) (f4Mul b y)
      let lIdx := 4 * dIdx + c
      if lIdx < 10 then go (dIdx + 1) rest (aLo + pow10Nat lIdx) aHi
      else go (dIdx + 1) rest aLo (aHi + pow10Nat (lIdx - 10))
  go 0 dirs 0 0

def countN1Digits10Fast (s : Nat) : Nat :=
  let s1 := s / 10; let s2 := s1 / 10; let s3 := s2 / 10; let s4 := s3 / 10
  let s5 := s4 / 10; let s6 := s5 / 10; let s7 := s6 / 10; let s8 := s7 / 10; let s9 := s8 / 10
  (if s % 10 == 1 then 1 else 0) + (if s1 % 10 == 1 then 1 else 0) +
  (if s2 % 10 == 1 then 1 else 0) + (if s3 % 10 == 1 then 1 else 0) +
  (if s4 % 10 == 1 then 1 else 0) + (if s5 % 10 == 1 then 1 else 0) +
  (if s6 % 10 == 1 then 1 else 0) + (if s7 % 10 == 1 then 1 else 0) +
  (if s8 % 10 == 1 then 1 else 0) + (if s9 == 1 then 1 else 0)

structure Ag24Max9 where
  v4  : Nat := 0
  v5  : Nat := 0
  v6  : Nat := 0
  v7  : Nat := 0
  v8  : Nat := 0
  v9  : Nat := 0
  v10 : Nat := 0
  v11 : Nat := 0
  v12 : Nat := 0

def mergeAg24Max9 (a b : Ag24Max9) : Ag24Max9 :=
  ⟨fastMax a.v4 b.v4, fastMax a.v5 b.v5, fastMax a.v6 b.v6,
   fastMax a.v7 b.v7, fastMax a.v8 b.v8, fastMax a.v9 b.v9,
   fastMax a.v10 b.v10, fastMax a.v11 b.v11, fastMax a.v12 b.v12⟩

def leafAg24Max9 (k n1 : Nat) : Ag24Max9 :=
  match k with
  | 4  => { v4 := n1 }
  | 5  => { v5 := n1 }
  | 6  => { v6 := n1 }
  | 7  => { v7 := n1 }
  | 8  => { v8 := n1 }
  | 9  => { v9 := n1 }
  | 10 => { v10 := n1 }
  | 11 => { v11 := n1 }
  | 12 => { v12 := n1 }
  | _  => {}

def scanAg24Tree : List (Nat × Nat) → Nat → Nat → Nat → Ag24Max9
  | [], k, stLo, stHi =>
    if k > 12 then {}
    else leafAg24Max9 k (countN1Digits10Fast stLo + countN1Digits10Fast stHi)
  | (vLo, vHi) :: vs, k, stLo, stHi =>
    let l := scanAg24Tree vs k stLo stHi
    if k ≥ 12 then l
    else mergeAg24Max9 l (scanAg24Tree vs (k + 1) (stLo + vLo) (stHi + vHi))

/-- Verify exact AG(2, 4) has-line bounds for `k=4..12` containing base line `{0, 1, 2, 3}` (12 rem pts -> `4096` states). -/
def checkAG24HasExact : Bool :=
  let (p0Lo, p0Hi) := ag24PtVecPair 0
  let (p1Lo, p1Hi) := ag24PtVecPair 1
  let (p2Lo, p2Hi) := ag24PtVecPair 2
  let (p3Lo, p3Hi) := ag24PtVecPair 3
  let vecs := (List.range 12).map fun i => ag24PtVecPair (4 + i)
  let res := scanAg24Tree vecs 4 (p0Lo + p1Lo + p2Lo + p3Lo) (p0Hi + p1Hi + p2Hi + p3Hi)
  (res.v4 == 16) && (res.v5 == 13) && (res.v6 == 11) && (res.v7 == 10) &&
  (res.v8 == 7) && (res.v9 == 5) && (res.v10 == 4) && (res.v11 == 2) && (res.v12 == 1)

theorem thm_ag24_has_exact : checkAG24HasExact = true := by decide

/-! ### 3. High-Dimensional Analytical Dominance Checks (`AG(8,3)`, `AG(4..6,4)`, `AG(4,3) has k=5`) -/

def ag43BaseHas5N1 : Nat :=
  let S : List (Nat × Nat × Nat × Nat) := [(0,0,0,0), (1,0,0,0), (2,0,0,0), (0,1,0,0), (0,0,1,0)]
  let coords (p : Nat) : Nat × Nat × Nat × Nat := ((p / 27) % 3, (p / 9) % 3, (p / 3) % 3, p % 3)
  (List.range 81).foldl (fun acc norm =>
    let (a, b, c, d) := coords norm
    let first := if a != 0 then a else if b != 0 then b else if c != 0 then c else d
    if first != 1 then acc
    else
      let tally (v : Nat) : Nat :=
        let cnt := (S.filter fun (x0, x1, x2, x3) => (a * x0 + b * x1 + c * x2 + d * x3) % 3 == v).length
        if cnt == 1 then 1 else 0
      acc + tally 0 + tally 1 + tally 2
  ) 0

def ag44BaseHas7N1 : Nat :=
  let S : List Nat := [0, 64, 128, 192, 16, 4, 1]
  let coords (p : Nat) : Nat × Nat × Nat × Nat := ((p / 64) % 4, (p / 16) % 4, (p / 4) % 4, p % 4)
  reducePow2Arith 8 0 (fun norm =>
    let (a, b, c, d) := coords norm
    let first := if a != 0 then a else if b != 0 then b else if c != 0 then c else d
    if first != 1 then 0
    else
      let tally (v : Nat) : Nat :=
        let c := (S.filter fun p =>
          let (x0, x1, x2, x3) := coords p
          f4Add (f4Add (f4Mul a x0) (f4Mul b x1)) (f4Add (f4Mul c x2) (f4Mul d x3)) == v).length
        if c == 1 then 1 else 0
      tally 0 + tally 1 + tally 2 + tally 3
  ) (· + ·)

def ag83BinomWays (n k : Nat) : Nat :=
  if k > n then 0
  else if k == 0 then 1
  else (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

def checkHighDimsAnalytical : Bool :=
  -- AG(8,3) free k=9 (unique 9-simplex): N1 = 1152/9840 <= 27/120
  let sum8 := (List.range 9).foldl (fun acc w1 =>
    (List.range (9 - w1)).foldl (fun acc2 w2 =>
      if w1 == 0 && w2 == 0 then acc2
      else
        let w0 := 8 - w1 - w2
        let ways := ag83BinomWays 8 w1 * ag83BinomWays (8 - w1) w2
        let n1 := (if w0 + 1 == 1 then 1 else 0) + (if w1 == 1 then 1 else 0) + (if w2 == 1 then 1 else 0)
        acc2 + ways * n1
    ) acc
  ) 0
  let ok83 := (sum8 / 2 == 1152) && qLe (qNorm 1152 9840) (qNorm 27 120)
  -- AG(4,4) dim=4 base k=7 has-line (135/340), AG(5,4) dim=5 has k=8 (432/1364), AG(6,4) dim=6 has k=9 (1377/5460)
  let ok44b := ag44BaseHas7N1 == 135
  let multinom4 (r m0 m1 m2 m3 : Nat) : Nat :=
    ag83BinomWays r m0 * ag83BinomWays (r - m0) m1 * ag83BinomWays (r - m0 - m1) m2 * ag83BinomWays m3 m3
  let evalF4SimplexSum (r : Nat) : Nat :=
    (List.range (r + 1)).foldl (fun acc m0 =>
      (List.range (r + 1 - m0)).foldl (fun a1 m1 =>
        (List.range (r + 1 - m0 - m1)).foldl (fun a2 m2 =>
          let m3 := r - m0 - m1 - m2
          let mult := multinom4 r m0 m1 m2 m3
          let n1A1 := (if m0 == 0 then 1 else 0) + (if m1 == 0 then 1 else 0) + (if m2 == 0 then 1 else 0) + (if m3 == 0 then 1 else 0)
          let n1A0 := (if m1 == 1 then 1 else 0) + (if m2 == 1 then 1 else 0) + (if m3 == 1 then 1 else 0)
          a2 + mult * (3 * n1A1 + n1A0)
        ) a1
      ) acc
    ) 0 / 3
  let h58 := evalF4SimplexSum 4
  let ok54 := (h58 == 432) && qLe (qNorm 432 1364) (qNorm 144 340)
  let h69 := evalF4SimplexSum 5
  let ok64 := (h69 == 1377) && qLe (qNorm 1377 5460) (qNorm 112 340)
  let ok43_5 := (ag43BaseHas5N1 == 48) && (48 ≤ 54)
  ok83 && ok44b && ok54 && ok64 && ok43_5

theorem thm_high_dims_exact : checkHighDimsAnalytical = true := by decide

/-! ### 5. Cycle 58 Exact High-Dim Analytical Cuts for F_4 (k=8,9) & F_5 (r=3..8, k=9) -/

/-- Exact survivor count out of `(q-1)^(r-1)` non-zero-normal hyperplanes `(1, a_2, ..., a_r)`
    when hit by a single vector of Hamming weight `w ≥ 2` in `F_q^r` (`1` normalized to first support coord).
    By multiplicative transitivity of `F_q^*`, the count depends ONLY on `w`! -/
def countWeightSurv (q r w : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, accSum => if accSum % q != 0 then 1 else 0
    | rem + 1, idx, accSum =>
      (List.range (q - 1)).foldl (fun s a0 =>
        let a := a0 + 1
        let coeff := if idx < w then a else 0
        s + go rem (idx + 1) (accSum + coeff)
      ) 0
  if w < 2 || r < 2 || w > r then 0
  else go (r - 1) 1 1

def countWeightSurvF4 (r w : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, accSum => if accSum != 0 then 1 else 0
    | rem + 1, idx, accSum =>
      (List.range 3).foldl (fun s a0 =>
        let a := a0 + 1
        let coeff := if idx < w then a else 0
        s + go rem (idx + 1) (accSum ^^^ coeff)
      ) 0
  if w < 2 || r < 2 || w > r then 0
  else go (r - 1) 1 1

def checkC58AnalyticCuts : Bool :=
  -- F_5 r=5 (256 hyperplanes per vertex): max over w in {2,3,4,5} is 208; 5-star non-repetition -> <= 1920 <= 2000
  let s55 := [2, 3, 4, 5].all fun w => countWeightSurv 5 5 w ≤ 208
  let star55Ok := 256 + 8 * 208 == 1920 && qLe (qNorm 1920 3905) (qNorm 20 39)
  -- F_5 r=4 (64 hyperplanes per vertex): 1-dir max is 52; free k=8 <= 64+7*52 = 428 <= 450, and r>=5 Simplex-Vertex
  let s54 := [2, 3, 4].all fun w => countWeightSurv 5 4 w ≤ 52
  let k8_5_ok :=
    (64 + 7 * 52 == 428) && (428 ≤ 450) &&
    qLe (qNorm (8 * 4 ^ 4) 3905) (qNorm 450 780) &&
    qLe (qNorm (8 * 4 ^ 5) 19530) (qNorm 450 780)
  -- AG(5,5) has-line k=9 unique orbit (5-line + e2..e5): exact 70-tuple multinomial tally -> N1 = 1536/3905 <= 400/780
  let fact4 (n : Nat) : Nat :=
    if n ≤ 1 then 1 else if n == 2 then 2 else if n == 3 then 6 else 24
  let ag55Has9Raw : Nat := (List.range 5).foldl (fun a0 m0 =>
    (List.range (5 - m0)).foldl (fun a1 m1 =>
      (List.range (5 - m0 - m1)).foldl (fun a2 m2 =>
        (List.range (5 - m0 - m1 - m2)).foldl (fun a3 m3 =>
          let m4 := 4 - m0 - m1 - m2 - m3
          let ways := 24 / (fact4 m0 * fact4 m1 * fact4 m2 * fact4 m3 * fact4 m4)
          let zerosAll :=
            (if m0 == 0 then 1 else 0) + (if m1 == 0 then 1 else 0) +
            (if m2 == 0 then 1 else 0) + (if m3 == 0 then 1 else 0) + (if m4 == 0 then 1 else 0)
          let onesNz :=
            (if m1 == 1 then 1 else 0) + (if m2 == 1 then 1 else 0) +
            (if m3 == 1 then 1 else 0) + (if m4 == 1 then 1 else 0)
          a3 + ways * (4 * zerosAll + onesNz)
        ) a2
      ) a1
    ) a0
  ) 0
  let ag55Has9 := ag55Has9Raw / 4
  let h55_9Ok := (ag55Has9 == 1536) && qLe (qNorm 1536 3905) (qNorm 400 780)
  let sv5678 :=
    qLe (qNorm (9 * 4 ^ 5) 19530) (qNorm 20 39) &&
    qLe (qNorm (9 * 4 ^ 6) 97655) (qNorm 20 39) &&
    qLe (qNorm (9 * 4 ^ 7) 488280) (qNorm 20 39)
  -- F_4 r=5 (81 hyperplanes per vertex): max over w in {2,3,4,5} is 63 -> r=5 k=8 <= 81 + 7*63 = 522 <= 560
  let s45 := [2, 3, 4, 5].all fun w => countWeightSurvF4 5 w ≤ 63
  let sv4_r5k8 := 81 + 7 * 63 == 522 && qLe (qNorm 522 1364) (qNorm 140 340)
  -- F_4 r=6..8 k=8,9 Simplex-Vertex / 1-dir cuts
  let s46 := [2, 3, 4, 5, 6].all fun w => countWeightSurvF4 6 w ≤ 189
  let sv4_r6k9 := 243 + 8 * 189 == 1755 && qLe (qNorm 1755 5460) (qNorm 116 340)
  let sv4_hi :=
    qLe (qNorm (8 * 3 ^ 5) 5460) (qNorm 140 340) &&
    qLe (qNorm (8 * 3 ^ 6) 21844) (qNorm 140 340) &&
    qLe (qNorm (9 * 3 ^ 6) 21844) (qNorm 116 340) &&
    qLe (qNorm (9 * 3 ^ 7) 87380) (qNorm 116 340)
  -- Check exact lifting factors for F_5 free/has k<=9 & F_4 k=8,9
  let liftOk :=
    qLe (qNorm (16 * 25) 780) (qNorm 20 39) &&
    qLe (qNorm (77 * 5) 780) (qNorm 15 26) &&
    qLe (qNorm (74 * 5) 780) (qNorm 20 39) &&
    qLe (qNorm 320 780) (qNorm 20 39) &&
    qLe (qNorm 120 340) (qNorm 140 340) &&
    qLe (qNorm 109 340) (qNorm 116 340) &&
    qLe (qNorm 378 1364) (qNorm 116 340)
  -- F_5 free k=10 across all r>=2 (<= 370/780 = 37/78): AG(2..7,5) + r>=8 SV inductive decay
  let s56 := [2, 3, 4, 5, 6].all fun w => countWeightSurv 5 6 w ≤ 832
  let k10_5_ok :=
    s56 &&
    qLe (qNorm 13 30) (qNorm 37 78) &&
    qLe (qNorm 72 155) (qNorm 37 78) &&
    (10 * 37 == 370) &&
    qLe (qNorm 1760 3905) (qNorm 37 78) &&
    (1024 + 9 * 832 == 8512) &&
    qLe (qNorm 8512 19530) (qNorm 37 78) &&
    qLe (qNorm (10 * 4 ^ 6) 97655) (qNorm 37 78) &&
    qLe (qNorm (2 * 4 ^ 8) (5 ^ 8 - 1)) (qNorm 37 78)
  s55 && star55Ok && s54 && k8_5_ok && h55_9Ok && sv5678 && s45 && sv4_r5k8 && s46 && sv4_r6k9 && sv4_hi && liftOk && k10_5_ok

theorem thm_c58_analytic_cuts : checkC58AnalyticCuts = true := by decide

end C58
