/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HY84DensityAndPPrintableCore

/-!
# Sparse `NP` Sets, `E = NE` Four-Way Collapse, and Density-Graded Translation

This module formalizes Flagship Theorem 1 and the density-graded translation theorems of
Juris Hartmanis and Yaacov Yesha, *"Computation times of NP sets of different densities"*,
*Theoretical Computer Science* **34**(1–2):17–32 (1984), `doi:10.1016/0304-3975(84)90111-7`
(together with the Book 1974 / Hartmanis–Immerman–Sewelson 1985 tally-to-sparse synthesis).

## Main Contents

1. **Unary Arithmetic, Length Guards, and Cantor Pairing in `WProg` (`Section 1`):**
   - `progLenLe` (decides `|v| ≤ |cap|` in `O(|cap|)` steps), `progMulUnary`, `progPowUnary`,
     `progPolyUnary`, `progPow2Succ`, and unary Cantor pairing `progDec2`, `progEnc2`, `progDec4`,
     `progEnc4`.
2. **Exact Binary ↔ Tally Padding (`Section 2`):**
   - `toTally` and `fromTally`, concrete `WProg` converters `progInvDyadic` (`O(m^2)`) and
     `progDyadicTally` (`O(2^|x|)`), proving exact equivalences `inE_iff_toTally_inP` and
     `inNE_iff_toTally_inNP`.
3. **Hartmanis–Yesha Census and Bit-Extraction Tally Reduction (`Section 3`):**
   - Computable tally languages `tallyCountLang S` and `tallyBitLang S`, exact uniqueness at true
     census (`validSliceSubset_eq_sliceEq`, `tallyBitLang_exact_census`), and concrete `InNP`
     verifiers `tallyCountLang_inNP` and `tallyBitLang_inNP` valid for every `S ∈ InNP`.
4. **Flagship Theorem 1 & Density-Graded `NP` Collapse (`Section 4`):**
   - Constructive `WProg` slice/prefix printer `progReconstructLe` yielding the density-graded
     deterministic time bound `hy84_density_graded_printable_and_inDTIME`.
   - **Flagship Theorem 1 (`hy84_four_way_collapse`):**
     `E = NE ↔ TALLY ∩ NP ⊆ P ↔ (∀ S ∈ SPARSE ∩ NP, IsPPrintable S) ↔ SPARSE ∩ NP ⊆ P`.
   - Corollaries: `hy84_P_eq_NP_implies_E_eq_NE`, `hy84_exists_sparse_in_NP_diff_P_iff_E_ne_NE`,
     `hy84_E_eq_NE_implies_EXP_eq_NEXP`, and `hy84_logCumSparse_NP_subset_P_implies_EE_eq_NEE`.
-/

set_option autoImplicit false

namespace PNP.HY84

private theorem mul_succ_le_sq (c : Nat) : c * (c + 1) ≤ (c + 1) ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_succ c)

private theorem succ_mul_succ2_le (k : Nat) : (k + 1) * (k + 2) ≤ 2 * (k + 1) ^ 2 := by
  rw [Nat.pow_two]
  have h := Nat.mul_le_mul_left (k + 1) (show k + 2 ≤ 2 * (k + 1) by omega)
  rwa [← Nat.mul_assoc, Nat.mul_comm (k + 1) 2, Nat.mul_assoc] at h

private theorem sum_sq_add_one_le_sq_sum {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ^ 2 + b ^ 2 + 1 ≤ (a + b) ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h : 1 ≤ a * b := Nat.mul_le_mul ha hb; omega

private theorem mul_add_six_le_six_sq (x : Nat) : (x + 1) * (x + 6) ≤ 6 * (x + 1) ^ 2 := by
  rw [Nat.pow_two]
  have h := Nat.mul_le_mul_left (x + 1) (show x + 6 ≤ 6 * (x + 1) by omega)
  rwa [← Nat.mul_assoc, Nat.mul_comm (x + 1) 6, Nat.mul_assoc] at h

private theorem mul_two_succ_le_three_sq {x : Nat} (hx : 1 ≤ x) : x * (2 * x + 1) ≤ 3 * x ^ 2 := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, mul_comm x 2, Nat.mul_assoc, ← Nat.pow_two]
  have h := Nat.le_mul_of_pos_left x hx; rw [← Nat.pow_two] at h; omega

private theorem sq_succ_add_one_le (x : Nat) : (x + 1) ^ 2 + 1 ≤ (x + 2) ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add]; omega

private theorem poly_coeff_lin (a b P : Nat) (hP : 4096 ≤ P) :
    a + 160 + (b * P + 350 * 64 + 600) + 200 ≤ 8 * (a + b + 1) * P + 2000 := by
  have h1 : a ≤ 8 * (a * P) :=
    le_trans (Nat.le_mul_of_pos_right a (by omega)) (Nat.le_mul_of_pos_left _ (by decide))
  have h2 : b * P ≤ 8 * (b * P) := Nat.le_mul_of_pos_left _ (by decide)
  have h3 : 23360 ≤ 8 * P := by omega
  calc a + 160 + (b * P + 350 * 64 + 600) + 200
      = a + b * P + 23360 := by omega
    _ ≤ 8 * (a * P) + 8 * (b * P) + 8 * P := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = 8 * (a + b + 1) * P := by
      rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.one_mul, ← Nat.mul_add, ← Nat.mul_add]
    _ ≤ 8 * (a + b + 1) * P + 2000 := Nat.le_add_right _ _

private theorem mul_succ_pow_le (a b m k d : Nat) (ha : a + 1 ≤ m) (hb : b + 1 ≤ m) :
    (a + 1) * (k * (b + 1) ^ d) ≤ k * m ^ (d + 1) := by
  have hm : (a + 1) * (b + 1) ^ d ≤ m ^ (d + 1) := by
    calc (a + 1) * (b + 1) ^ d ≤ m * m ^ d := Nat.mul_le_mul ha (Nat.pow_le_pow_left hb d)
      _ = m ^ (d + 1) := by rw [pow_succ, mul_comm]
  calc (a + 1) * (k * (b + 1) ^ d) = k * ((a + 1) * (b + 1) ^ d) := by rw [Nat.mul_left_comm]
    _ ≤ k * m ^ (d + 1) := Nat.mul_le_mul_left k hm

private theorem succ_mul_witness_le {a w Wc Wd m : Nat} (ha : a + 1 ≤ m) (hw : w ≤ Wc * m ^ Wd) :
    (a + 1) * w ≤ Wc * m ^ (Wd + 1) := by
  calc (a + 1) * w ≤ m * (Wc * m ^ Wd) := Nat.mul_le_mul ha hw
    _ = Wc * (m ^ Wd * m) := by rw [Nat.mul_left_comm, Nat.mul_comm m]
    _ = Wc * m ^ (Wd + 1) := by rw [← pow_succ]

private theorem mul_mul_two_mul_eq (B : Nat) : B * (B * (2 * B)) = 2 * B ^ 3 := by
  calc B * (B * (2 * B)) = 2 * (B ^ 2 * B) := by
        rw [Nat.mul_left_comm B 2, Nat.mul_left_comm B 2, ← Nat.pow_two, mul_comm B (B ^ 2)]
    _ = 2 * B ^ 3 := by rw [← pow_succ]

private theorem checkSlice_step_mul_distrib (c w a b n : Nat) :
    (c + 1) * (80 * w + 15 * a + b + 20 * n + 200) =
      80 * ((c + 1) * w) + 15 * ((c + 1) * a) + (c + 1) * b + 20 * ((c + 1) * n) + 200 * (c + 1) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    Nat.mul_left_comm (c + 1) 80, Nat.mul_left_comm (c + 1) 15,
    Nat.mul_left_comm (c + 1) 20, Nat.mul_comm (c + 1) 200]

private theorem witness_bound_le (n c cw dw ylen : Nat) (hn : n ≤ ylen) (hc : c ≤ ylen) :
    c * (4 * n + 2 * (cw * (n + 1) ^ dw) + 3) ≤ (2 * cw + 10) * (ylen + 1) ^ (dw + 2) := by
  have h1 : (n + 1) ^ dw ≤ (ylen + 1) ^ (dw + 1) :=
    le_trans (Nat.pow_le_pow_left (by omega) dw) (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : ylen + 1 ≤ (ylen + 1) ^ (dw + 1) := Nat.le_self_pow (by omega) _
  have h3 : 1 ≤ (ylen + 1) ^ (dw + 1) := Nat.one_le_pow _ _ (by omega)
  have hcw1 : cw * (n + 1) ^ dw ≤ cw * (ylen + 1) ^ (dw + 1) := Nat.mul_le_mul_left cw h1
  have h4 : 4 * n + 2 * (cw * (n + 1) ^ dw) + 3 ≤ (2 * cw + 10) * (ylen + 1) ^ (dw + 1) := by
    have hd : (2 * cw + 10) * (ylen + 1) ^ (dw + 1) =
        2 * (cw * (ylen + 1) ^ (dw + 1)) + 10 * (ylen + 1) ^ (dw + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega
  calc c * (4 * n + 2 * (cw * (n + 1) ^ dw) + 3)
      ≤ (ylen + 1) * ((2 * cw + 10) * (ylen + 1) ^ (dw + 1)) := Nat.mul_le_mul (by omega) h4
    _ = (2 * cw + 10) * ((ylen + 1) ^ (dw + 1) * (ylen + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (ylen + 1)]
    _ = (2 * cw + 10) * (ylen + 1) ^ (dw + 2) := by rw [← pow_succ]

private theorem evalTo_fstVar (i : Nat) (env : List Word) (v : Word) (hv : env.getD i [] = v) :
    EvalTo (.unary .fstW (.var i)) env (fstWord v) (1 + (v.length + 1)) := by
  simp only [List.getD_eq_getElem?_getD] at hv
  simpa [evalWUnOp, wUnOpCost, hv] using evalTo_unary (op := .fstW) (evalTo_var i env)

private theorem evalTo_sndVar (i : Nat) (env : List Word) (v : Word) (hv : env.getD i [] = v) :
    EvalTo (.unary .sndW (.var i)) env (sndWord v) (1 + (v.length + 1)) := by
  simp only [List.getD_eq_getElem?_getD] at hv
  simpa [evalWUnOp, wUnOpCost, hv] using evalTo_unary (op := .sndW) (evalTo_var i env)

private theorem evalTo_pairW {p q : WProg} {env : List Word} {a b : Word} {ua ub : Nat}
    (ha : EvalTo p env a ua) (hb : EvalTo q env b ub) :
    EvalTo (.binary .pairW p q) env (pairWord a b) (ua + ub + (2 * a.length + b.length + 2)) := by
  simpa [evalWBinOp, wBinOpCost] using evalTo_binary (op := .pairW) ha hb

/-! ## Section 1: Unary Arithmetic, Length Guards, and Cantor Pairing in `WProg` -/

/-- 2-argument `WProg` testing `v.length ≤ cap.length` (`var 0 = v`, `var 1 = cap`) by applying
`tailW` `cap.length` times and testing `isNil`. -/
def progLenLe : WProg :=
  .unary .isNil (.loopBits (.var 1) (.var 0) (.unary .tailW (.var 1)))

/-- Loop invariant for dropping `bs.length` elements via `tailW`. -/
theorem evalLoop_dropTail (bs : Word) (env : List Word) (v : Word) :
    EvalLoopTo bs (.unary .tailW (.var 1)) env v (v.drop bs.length) (3 * bs.length) := by
  induction bs generalizing v with
  | nil => simpa using evalLoopTo_nil _ _ _
  | cons b bs ih =>
    have hstep : EvalTo (.unary .tailW (.var 1)) ([b] :: v :: env) v.tail (1 + 1) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .tailW) (evalTo_var 1 ([b] :: v :: env))
    have hrest := ih v.tail
    have hdrop : v.drop (b :: bs).length = v.tail.drop bs.length := by
      cases v <;> simp
    rw [hdrop]
    have h := evalLoopTo_cons hstep hrest
    have hu : 1 + 1 + 3 * bs.length + 1 = 3 * (b :: bs).length := by simp; omega
    rwa [hu] at h

/-- Evaluation of `progLenLe` on `[v, cap]`: outputs `[decide (v.length ≤ cap.length)]` in
`3 * cap.length + 4` steps. -/
theorem evalTo_progLenLe_exact (v cap : Word) :
    EvalTo progLenLe [v, cap] [decide (v.length ≤ cap.length)] (3 * cap.length + 4) := by
  have hlp := evalTo_loopBits (evalTo_var 1 [v, cap]) (evalTo_var 0 [v, cap])
    (evalLoop_dropTail cap [v, cap] v)
  have hnil := evalTo_unary (op := .isNil) hlp
  have heq : (v.drop cap.length).isEmpty = decide (v.length ≤ cap.length) := by
    by_cases h : v.length ≤ cap.length
    · simp [h, List.drop_eq_nil_of_le h]
    · have hne : v.drop cap.length ≠ [] := by
        intro hemp; have := congrArg List.length hemp; simp at this; omega
      cases hdv : v.drop cap.length with
      | nil => exact absurd hdv hne
      | cons _ _ => simp [h]
  have hEq : 1 + 1 + 3 * cap.length + 1 + 1 = 3 * cap.length + 4 := by omega
  simpa [progLenLe, evalWUnOp, wUnOpCost, heq, hEq] using hnil

/-- 2-argument `WProg` multiplying unary lengths: `[tally a, tally b] ↦ tally (a * b)`. -/
def progMulUnary : WProg :=
  .loopBits (.var 0) (.const []) (.binary .appendW (.var 1) (.var 3))

/-- Loop invariant for `progMulUnary`. -/
theorem evalLoop_progMulUnary (bs : Word) (a b cur : Nat) :
    ∃ u ≤ bs.length * (cur + (bs.length + 1) * b + 5),
      EvalLoopTo bs (.binary .appendW (.var 1) (.var 3)) [tally a, tally b]
        (tally cur) (tally (cur + bs.length * b)) u := by
  induction bs generalizing cur with
  | nil => exact ⟨0, by simp, by simpa using evalLoopTo_nil _ _ _⟩
  | cons bit bs ih =>
    have happ : tally cur ++ tally b = tally (cur + b) := by simp [tally]
    have hstep : EvalTo (.binary .appendW (.var 1) (.var 3))
        ([bit] :: tally cur :: [tally a, tally b]) (tally (cur + b)) (1 + 1 + (cur + b + 1)) := by
      simpa [evalWBinOp, wBinOpCost, happ] using
        evalTo_binary (op := .appendW)
          (evalTo_var 1 ([bit] :: tally cur :: [tally a, tally b]))
          (evalTo_var 3 ([bit] :: tally cur :: [tally a, tally b]))
    rcases ih (cur + b) with ⟨u₂, hu₂, hrest⟩
    have heq : cur + (bit :: bs).length * b = cur + b + bs.length * b := by
      simp only [List.length_cons]; ring
    rw [heq]
    refine ⟨_, ?_, evalLoopTo_cons hstep hrest⟩
    simp only [List.length_cons]
    have hu2' : u₂ ≤ bs.length * (cur + (bs.length + 1 + 1) * b + 5) := by
      rwa [show cur + (bs.length + 1 + 1) * b + 5 = cur + b + (bs.length + 1) * b + 5 by ring]
    have hdist : (bs.length + 1) * (cur + (bs.length + 1 + 1) * b + 5) =
        bs.length * (cur + (bs.length + 1 + 1) * b + 5) + (cur + (bs.length + 1 + 1) * b + 5) := by ring
    have hb_le : b ≤ (bs.length + 1 + 1) * b := Nat.le_mul_of_pos_left b (by omega)
    rw [hdist]; omega

/-- Evaluation of `progMulUnary` on `[tally a, tally b]`: outputs `tally (a * b)`. -/
theorem evalTo_progMulUnary (a b : Nat) :
    ∃ u ≤ a * ((a + 1) * b + 5) + 5,
      EvalTo progMulUnary [tally a, tally b] (tally (a * b)) u := by
  rcases evalLoop_progMulUnary (tally a) a b 0 with ⟨uL, huL, hlp⟩
  have h0 : tally 0 = [] := rfl
  have hlen : 0 + (tally a).length * b = a * b := by simp
  rw [h0, hlen] at hlp
  have h := evalTo_loopBits (evalTo_var 0 [tally a, tally b]) (evalTo_const [] [tally a, tally b]) hlp
  refine ⟨_, ?_, by simpa [progMulUnary] using h⟩
  simp only [tally_length, Nat.zero_add] at huL
  omega

/-- `WProg` raising a unary length to a fixed exponent `d`: `tally m ↦ tally (m ^ d)`. -/
def progPowUnary : Nat → WProg
  | 0 => .const [true]
  | d + 1 => call2 progMulUnary (.var 0) (progPowUnary d)

/-- Evaluation of `progPowUnary d` on `tally m`: outputs `tally (m ^ d)` in `poly(m)` steps. -/
theorem evalTo_progPowUnary (d : Nat) :
    ∃ C : Nat, ∀ m : Nat, ∃ u ≤ C * (m + 1) ^ (d + 2),
      EvalTo (progPowUnary d) [tally m] (tally (m ^ d)) u := by
  induction d with
  | zero =>
    refine ⟨3, fun m => ⟨2, ?_, ?_⟩⟩
    · simp only [Nat.zero_add]
      have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    · have h1 : [true] = tally (m ^ 0) := rfl
      rw [← h1]
      simpa [progPowUnary] using evalTo_const [true] [tally m]
  | succ d ih =>
    rcases ih with ⟨C, hC⟩
    refine ⟨C + 40, fun m => ?_⟩
    rcases hC m with ⟨ud, hud, hed⟩
    rcases evalTo_progMulUnary m (m ^ d) with ⟨um, hum, hmul⟩
    have hcall := evalTo_call2 (evalTo_var 0 [tally m]) hed hmul
    have hpow : m * m ^ d = m ^ (d + 1) := by rw [pow_succ, mul_comm]
    rw [hpow] at hcall
    refine ⟨_, ?_, by simpa [progPowUnary] using hcall⟩
    have hm1 : m ≤ m + 1 := by omega
    have hmd : m ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left hm1 d
    have hmd1 : (m + 1) ^ d ≤ (m + 1) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmd2 : (m + 1) ^ (d + 2) ≤ (m + 1) ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul_b : m * ((m + 1) * m ^ d + 5) ≤ 6 * (m + 1) ^ (d + 3) := by
      have h1 : (m + 1) * m ^ d ≤ (m + 1) ^ (d + 1) := by
        calc (m + 1) * m ^ d ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_left _ hmd
          _ = (m + 1) ^ (d + 1) := by rw [pow_succ, mul_comm]
      have h2 : m * ((m + 1) * m ^ d) ≤ (m + 1) ^ (d + 2) := by
        calc m * ((m + 1) * m ^ d) ≤ (m + 1) * (m + 1) ^ (d + 1) := Nat.mul_le_mul hm1 h1
          _ = (m + 1) ^ (d + 2) := by rw [pow_succ (m + 1) (d + 1), mul_comm]
      have h3 : m ≤ (m + 1) ^ (d + 3) := le_trans hm1 (Nat.le_self_pow (by omega) _)
      rw [Nat.mul_add]; omega
    have h1 : 1 ≤ (m + 1) ^ (d + 3) := Nat.one_le_pow _ _ (by omega)
    have hm3 : m ≤ (m + 1) ^ (d + 3) := le_trans hm1 (Nat.le_self_pow (by omega) _)
    have hmd3 : m ^ d ≤ (m + 1) ^ (d + 3) := le_trans hmd (le_trans hmd1 hmd2)
    have hud3 : ud ≤ C * (m + 1) ^ (d + 3) := le_trans hud (Nat.mul_le_mul_left C hmd2)
    have hexp : d + 1 + 2 = d + 3 := by omega
    rw [hexp]
    have hdist : (C + 40) * (m + 1) ^ (d + 3) = C * (m + 1) ^ (d + 3) + 40 * (m + 1) ^ (d + 3) := by
      ring
    omega

/-- `WProg` computing `tally (c * (n + 1) ^ d)` on input `tally n`. -/
def progPolyUnary (c d : Nat) : WProg :=
  call2 progMulUnary (.const (tally c)) (call1 (progPowUnary d) (.unary (.consBit true) (.var 0)))

/-- Evaluation of `progPolyUnary c d` on `tally n`: outputs `tally (c * (n + 1) ^ d)` in
polynomial time. -/
theorem evalTo_progPolyUnary (c d : Nat) :
    ∃ C : Nat, ∀ n : Nat, ∃ u ≤ C * (n + 1) ^ (d + 3),
      EvalTo (progPolyUnary c d) [tally n] (tally (c * (n + 1) ^ d)) u := by
  rcases evalTo_progPowUnary d with ⟨Cp, hCp⟩
  refine ⟨Cp * 2 ^ (d + 2) + 20 * (c + 1) ^ 2 + 50, fun n => ?_⟩
  have hcons : EvalTo (.unary (.consBit true) (.var 0)) [tally n] (tally (n + 1)) (1 + 1) := by
    have htl : true :: tally n = tally (n + 1) := rfl
    simpa [evalWUnOp, wUnOpCost, htl] using
      evalTo_unary (op := .consBit true) (evalTo_var 0 [tally n])
  rcases hCp (n + 1) with ⟨up, hup, hep⟩
  have hpow := evalTo_call1 hcons hep
  rcases evalTo_progMulUnary c ((n + 1) ^ d) with ⟨um, hum, hmul⟩
  have hcall := evalTo_call2 (evalTo_const (tally c) [tally n]) hpow hmul
  refine ⟨_, ?_, by simpa [progPolyUnary] using hcall⟩
  have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
  have hup' : up ≤ Cp * 2 ^ (d + 2) * (n + 1) ^ (d + 2) := by
    calc up ≤ Cp * (n + 1 + 1) ^ (d + 2) := hup
      _ ≤ Cp * (2 * (n + 1)) ^ (d + 2) := Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hn2 _)
      _ = Cp * (2 ^ (d + 2) * (n + 1) ^ (d + 2)) := by rw [Nat.mul_pow]
      _ = Cp * 2 ^ (d + 2) * (n + 1) ^ (d + 2) := by ring
  have hd0 : (n + 1) ^ d ≤ (n + 1) ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hd2 : (n + 1) ^ (d + 2) ≤ (n + 1) ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hup3 : up ≤ Cp * 2 ^ (d + 2) * (n + 1) ^ (d + 3) :=
    le_trans hup' (Nat.mul_le_mul_left _ hd2)
  have h1 : 1 ≤ (n + 1) ^ (d + 3) := Nat.one_le_pow _ _ (by omega)
  have hc2 : c * (c + 1) ≤ (c + 1) ^ 2 := mul_succ_le_sq c
  have hc1 : c ≤ (c + 1) ^ 2 := le_trans (Nat.le_mul_of_pos_right c (Nat.succ_pos c)) hc2
  have hc1_p : (c + 1) ^ 2 ≤ (c + 1) ^ 2 * (n + 1) ^ (d + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have hmul_b : c * (c + 1) * (n + 1) ^ d ≤ (c + 1) ^ 2 * (n + 1) ^ (d + 3) :=
    Nat.mul_le_mul hc2 hd0
  have hum' : um ≤ (c + 1) ^ 2 * (n + 1) ^ (d + 3) + 5 * (c + 1) ^ 2 + 5 := by
    have hmul1 : c * ((c + 1) * (n + 1) ^ d + 5) = c * (c + 1) * (n + 1) ^ d + 5 * c := by ring
    omega
  have hdist : (Cp * 2 ^ (d + 2) + 20 * (c + 1) ^ 2 + 50) * (n + 1) ^ (d + 3) =
      Cp * 2 ^ (d + 2) * (n + 1) ^ (d + 3) + 20 * ((c + 1) ^ 2 * (n + 1) ^ (d + 3)) +
        50 * (n + 1) ^ (d + 3) := by ring
  omega

/-- `WProg` computing `tally (2 ^ (x.length + 1))` on any word `x` by bit-doubling from `[true, true]`. -/
def progPow2Succ : WProg :=
  .loopBits (.var 0) (.const [true, true]) (.binary .appendW (.var 1) (.var 1))

/-- Loop invariant for `progPow2Succ`: doubling `tally a` for `bs.length` iterations produces
`tally (a * 2 ^ bs.length)` in `≤ 8 * a * 2 ^ bs.length` steps. -/
theorem evalLoop_doubleTally (bs : Word) (env : List Word) (a : Nat) (ha : 1 ≤ a) :
    ∃ u ≤ 8 * a * 2 ^ bs.length - 8 * a,
      EvalLoopTo bs (.binary .appendW (.var 1) (.var 1)) env (tally a)
        (tally (a * 2 ^ bs.length)) u := by
  induction bs generalizing a with
  | nil => exact ⟨0, by simp, by simpa using evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    have happ : tally a ++ tally a = tally (2 * a) := by simp [tally, two_mul]
    have hstep : EvalTo (.binary .appendW (.var 1) (.var 1)) ([b] :: tally a :: env)
        (tally (2 * a)) (1 + 1 + (a + a + 1)) := by
      simpa [evalWBinOp, wBinOpCost, happ] using
        evalTo_binary (op := .appendW)
          (evalTo_var 1 ([b] :: tally a :: env)) (evalTo_var 1 ([b] :: tally a :: env))
    rcases ih (2 * a) (by omega) with ⟨u₂, hu₂, hrest⟩
    have heq : a * 2 ^ (b :: bs).length = 2 * a * 2 ^ bs.length := by
      simp only [List.length_cons, pow_succ]; ring
    rw [heq]
    refine ⟨_, ?_, evalLoopTo_cons hstep hrest⟩
    have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
    have hge : 8 * (2 * a) ≤ 8 * (2 * a) * 2 ^ bs.length := Nat.le_mul_of_pos_right _ (by omega)
    have htel : 8 * a * 2 ^ (b :: bs).length = 8 * (2 * a) * 2 ^ bs.length := by
      simp only [List.length_cons, pow_succ]; ring
    omega

/-- Evaluation of `progPow2Succ` on `x`: outputs `tally (2 ^ (x.length + 1))` in
`O(2 ^ (x.length + 1))` steps. -/
theorem evalTo_progPow2Succ (x : Word) :
    ∃ u ≤ 8 * 2 ^ (x.length + 1) + 10,
      EvalTo progPow2Succ [x] (tally (2 ^ (x.length + 1))) u := by
  rcases evalLoop_doubleTally x [x] 2 (by omega) with ⟨uL, huL, hlp⟩
  have hinit : EvalTo (.const [true, true]) [x] (tally 2) 3 := by
    have h2 : [true, true] = tally 2 := rfl
    rw [← h2]; exact evalTo_const [true, true] [x]
  have h := evalTo_loopBits (evalTo_var 0 [x]) hinit hlp
  have heq : 2 * 2 ^ x.length = 2 ^ (x.length + 1) := by rw [pow_succ]; ring
  rw [heq] at h
  have huL' : uL ≤ 8 * 2 ^ (x.length + 1) := by rw [← heq]; omega
  refine ⟨_, ?_, by simpa [progPow2Succ] using h⟩
  omega

/-- Loop body for unary Cantor unpairing `dec2`: maps `pairWord (tally a) (tally b)` to
`pairWord (tally (dec2Step (a, b)).1) (tally (dec2Step (a, b)).2)`. -/
def progDec2Step : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .sndW (.var 2))
      (.ite (.unary .isNil (.var 1))
        (.binary .pairW (.unary (.consBit true) (.var 0)) (.const []))
        (.binary .pairW (.unary .tailW (.var 1)) (.unary (.consBit true) (.var 0)))))

/-- `WProg` computing unary Cantor unpairing `tally m ↦ pairWord (tally (dec2 m).1) (tally (dec2 m).2)`. -/
def progDec2 : WProg :=
  .loopBits (.var 0) (.binary .pairW (.const []) (.const [])) progDec2Step

/-- Single-step evaluation of `progDec2Step`. -/
theorem evalTo_progDec2Step (b : Bool) (p : Nat × Nat) (env : List Word) :
    ∃ u ≤ 10 * (p.1 + p.2) + 25,
      EvalTo progDec2Step ([b] :: pairWord (tally p.1) (tally p.2) :: env)
        (pairWord (tally (dec2Step p).1) (tally (dec2Step p).2)) u := by
  rcases p with ⟨a, k⟩
  set acc := pairWord (tally a) (tally k)
  have hacc : acc.length = 2 * a + k + 1 := by simp [acc, pairWord_length]
  have hfst : EvalTo (.unary .fstW (.var 1)) ([b] :: acc :: env) (tally a) (1 + (acc.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: acc :: env))
  have hsnd : EvalTo (.unary .sndW (.var 2)) (tally a :: [b] :: acc :: env) (tally k)
      (1 + (acc.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, acc] using
      evalTo_unary (op := .sndW) (evalTo_var 2 (tally a :: [b] :: acc :: env))
  set env2 := tally k :: tally a :: [b] :: acc :: env
  have hconsK : EvalTo (.unary (.consBit true) (.var 0)) env2 (tally (k + 1)) (1 + 1) := by
    have htl : true :: tally k = tally (k + 1) := rfl
    simpa [evalWUnOp, wUnOpCost, env2, htl] using
      evalTo_unary (op := .consBit true) (evalTo_var 0 env2)
  cases a with
  | zero =>
    have hisNil : EvalTo (.unary .isNil (.var 1)) env2 [true] 2 := by
      simpa [evalWUnOp, wUnOpCost, env2, tally] using
        evalTo_unary (op := .isNil) (evalTo_var 1 env2)
    have hpair : EvalTo (.binary .pairW (.unary (.consBit true) (.var 0)) (.const [])) env2
        (pairWord (tally (k + 1)) []) ((1 + 1) + 1 + (2 * (k + 1) + 0 + 2)) := by
      simpa [evalWBinOp, wBinOpCost, tally_length] using
        evalTo_binary (op := .pairW) hconsK (evalTo_const [] env2)
    have hite := evalTo_ite_true
      (f := .binary .pairW (.unary .tailW (.var 1)) (.unary (.consBit true) (.var 0)))
      hisNil rfl hpair
    have hstep := evalTo_letE hfst (evalTo_letE hsnd hite)
    refine ⟨_, ?_, by simpa [progDec2Step, dec2Step, acc, tally] using hstep⟩
    omega
  | succ a =>
    have hisNil : EvalTo (.unary .isNil (.var 1)) env2 [false] 2 := by
      simpa [evalWUnOp, wUnOpCost, env2, tally] using
        evalTo_unary (op := .isNil) (evalTo_var 1 env2)
    have htailA : EvalTo (.unary .tailW (.var 1)) env2 (tally a) (1 + 1) := by
      simpa [evalWUnOp, wUnOpCost, env2, tally] using
        evalTo_unary (op := .tailW) (evalTo_var 1 env2)
    have hpair : EvalTo (.binary .pairW (.unary .tailW (.var 1)) (.unary (.consBit true) (.var 0)))
        env2 (pairWord (tally a) (tally (k + 1))) ((1 + 1) + (1 + 1) + (2 * a + (k + 1) + 2)) := by
      simpa [evalWBinOp, wBinOpCost, tally_length] using
        evalTo_binary (op := .pairW) htailA hconsK
    have hite := evalTo_ite_false
      (t := .binary .pairW (.unary (.consBit true) (.var 0)) (.const []))
      hisNil rfl hpair
    have hstep := evalTo_letE hfst (evalTo_letE hsnd hite)
    refine ⟨_, ?_, by simpa [progDec2Step, dec2Step, acc] using hstep⟩
    omega

/-- Evaluation of `progDec2` on any word `w` of length `m`: outputs
`pairWord (tally (dec2 m).1) (tally (dec2 m).2)` in `O(m^2)` steps. -/
theorem evalTo_progDec2 (w : Word) :
    ∃ u ≤ 20 * (w.length + 1) ^ 2 + 20,
      EvalTo progDec2 [w] (pairWord (tally (dec2 w.length).1) (tally (dec2 w.length).2)) u := by
  have hloop : ∀ (bs : Word) (m : Nat),
      ∃ u ≤ bs.length * (20 * (m + bs.length) + 30),
        EvalLoopTo bs progDec2Step [w]
          (pairWord (tally (dec2 m).1) (tally (dec2 m).2))
          (pairWord (tally (dec2 (m + bs.length)).1) (tally (dec2 (m + bs.length)).2)) u := by
    intro bs
    induction bs with
    | nil => intro m; exact ⟨0, by simp, by simpa using evalLoopTo_nil _ _ _⟩
    | cons b bs ih =>
      intro m
      rcases evalTo_progDec2Step b (dec2 m) [w] with ⟨u₁, hu₁, hstep⟩
      rcases ih (m + 1) with ⟨u₂, hu₂, hrest⟩
      have hf := dec2_fst_le m
      have hs := dec2_snd_le m
      have hadd : m + (b :: bs).length = m + 1 + bs.length := by simp; omega
      rw [hadd]
      refine ⟨_, ?_, evalLoopTo_cons (by simpa [dec2] using hstep) hrest⟩
      simp only [List.length_cons]
      have hdist : (bs.length + 1) * (20 * (m + 1 + bs.length) + 30) =
          bs.length * (20 * (m + 1 + bs.length) + 30) + (20 * (m + 1 + bs.length) + 30) := by ring
      rw [hdist]; omega
  rcases hloop w 0 with ⟨uL, huL, hlp⟩
  have hinit : EvalTo (.binary .pairW (.const []) (.const [])) [w] (pairWord (tally 0) (tally 0))
      (1 + 1 + (0 + 0 + 2)) := by
    have h0 : [] = tally 0 := rfl
    rw [← h0]
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_const [] [w]) (evalTo_const [] [w])
  have hdec0 : dec2 0 = (0, 0) := rfl
  have h0add : 0 + w.length = w.length := Nat.zero_add _
  rw [hdec0, h0add] at hlp
  have h := evalTo_loopBits (evalTo_var 0 [w]) hinit hlp
  refine ⟨_, ?_, by simpa [progDec2] using h⟩
  have hmul : w.length * (20 * w.length + 30) = 20 * (w.length * w.length) + 30 * w.length := by ring
  have hsq : (w.length + 1) ^ 2 = w.length * w.length + 2 * w.length + 1 := by ring
  simp only [Nat.zero_add] at huL; omega

/-- Loop body for triangular sum `1 + 2 + … + s = s * (s + 1) / 2` in unary. -/
def progTriStep : WProg :=
  .letE (.unary (.consBit true) (.unary .fstW (.var 1)))
    (.binary .pairW (.var 0) (.binary .appendW (.unary .sndW (.var 2)) (.var 0)))

/-- `WProg` computing unary Cantor pairing `pairWord (tally a) (tally b) ↦ tally (enc2 a b)`. -/
def progEnc2 : WProg :=
  .binary .appendW
    (.unary .sndW
      (.loopBits (.binary .appendW (.unary .fstW (.var 0)) (.unary .sndW (.var 0)))
        (.binary .pairW (.const []) (.const []))
        progTriStep))
    (.unary .sndW (.var 0))

/-- Evaluation of `progEnc2` on `pairWord (tally a) (tally b)`: outputs `tally (enc2 a b)` in
`O((a + b + 1)^3)` steps. -/
theorem evalTo_progEnc2 (a b : Nat) :
    ∃ u ≤ 30 * (a + b + 1) ^ 3 + 30,
      EvalTo progEnc2 [pairWord (tally a) (tally b)] (tally (enc2 a b)) u := by
  set inp := pairWord (tally a) (tally b)
  have hloop : ∀ (bs : Word) (k : Nat),
      ∃ u ≤ bs.length * (10 * (k + bs.length + 1) ^ 2 + 25),
        EvalLoopTo bs progTriStep [inp]
          (pairWord (tally k) (tally (k * (k + 1) / 2)))
          (pairWord (tally (k + bs.length))
            (tally ((k + bs.length) * (k + bs.length + 1) / 2))) u := by
    intro bs
    induction bs with
    | nil => intro k; exact ⟨0, by simp, by simpa using evalLoopTo_nil _ _ _⟩
    | cons bit bs ih =>
      intro k
      set t := k * (k + 1) / 2
      set acc := pairWord (tally k) (tally t)
      have hacc : acc.length = 2 * k + t + 1 := by simp [acc, pairWord_length]
      have hfst : EvalTo (.unary .fstW (.var 1)) ([bit] :: acc :: [inp]) (tally k)
          (1 + (acc.length + 1)) := by
        simpa [acc] using evalTo_fstVar 1 ([bit] :: acc :: [inp]) acc rfl
      have hk1 : EvalTo (.unary (.consBit true) (.unary .fstW (.var 1))) ([bit] :: acc :: [inp])
          (tally (k + 1)) (1 + (acc.length + 1) + 1) := by
        have htl : true :: tally k = tally (k + 1) := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) hfst
      set env1 := tally (k + 1) :: [bit] :: acc :: [inp]
      have hsnd : EvalTo (.unary .sndW (.var 2)) env1 (tally t) (1 + (acc.length + 1)) := by
        simpa [acc] using evalTo_sndVar 2 env1 acc rfl
      have htri : t + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
        rw [h]; simp only [t]; omega
      have happ : tally t ++ tally (k + 1) = tally ((k + 1) * (k + 2) / 2) := by
        rw [← htri]; simp [tally]
      have hsum : EvalTo (.binary .appendW (.unary .sndW (.var 2)) (.var 0)) env1
          (tally ((k + 1) * (k + 2) / 2)) ((1 + (acc.length + 1)) + 1 + (t + (k + 1) + 1)) := by
        simpa [evalWBinOp, wBinOpCost, env1, happ] using
          evalTo_binary (op := .appendW) hsnd (evalTo_var 0 env1)
      have hpair : EvalTo (.binary .pairW (.var 0) (.binary .appendW (.unary .sndW (.var 2)) (.var 0)))
          env1 (pairWord (tally (k + 1)) (tally ((k + 1) * (k + 2) / 2)))
          (1 + ((1 + (acc.length + 1)) + 1 + (t + (k + 1) + 1)) +
            (2 * (k + 1) + (k + 1) * (k + 2) / 2 + 2)) := by
        simpa [evalWBinOp, wBinOpCost, env1] using
          evalTo_binary (op := .pairW) (evalTo_var 0 env1) hsum
      have hstep := evalTo_letE hk1 hpair
      rcases ih (k + 1) with ⟨u₂, hu₂, hrest⟩
      have hadd : k + (bit :: bs).length = k + 1 + bs.length := by simp; omega
      rw [hadd]
      refine ⟨_, ?_, evalLoopTo_cons (by simpa [progTriStep, acc, t] using hstep) hrest⟩
      have ht_le : t ≤ k * (k + 1) := Nat.div_le_self _ _
      have ht1_le : (k + 1) * (k + 2) / 2 ≤ (k + 1) * (k + 2) := Nat.div_le_self _ _
      have hsq : (k + 1) * (k + 2) ≤ 2 * (k + 1 + bs.length + 1) ^ 2 :=
        le_trans (succ_mul_succ2_le k) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
      have htk_le : k * (k + 1) ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hk_le : k + 1 ≤ (k + 1 + bs.length + 1) ^ 2 :=
        le_trans (by omega) (Nat.le_self_pow (by omega) (k + 1 + bs.length + 1))
      simp only [List.length_cons] at hu₂ ⊢
      have hdist : (bs.length + 1) * (10 * (k + 1 + bs.length + 1) ^ 2 + 25) =
          bs.length * (10 * (k + 1 + bs.length + 1) ^ 2 + 25) +
            10 * (k + 1 + bs.length + 1) ^ 2 + 25 := by
        rw [Nat.succ_mul]; omega
      have hcomm : k + (bs.length + 1) + 1 = k + 1 + bs.length + 1 := by omega
      have ht0 : k * (k + 1) / 2 ≤ 2 * (k + 1 + bs.length + 1) ^ 2 := by omega
      have ht1 : (k + 1) * (k + 2) / 2 ≤ 2 * (k + 1 + bs.length + 1) ^ 2 := by omega
      have hu2' : u₂ ≤ bs.length * (10 * (k + 1 + bs.length + 1) ^ 2 + 25) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu₂
      omega
  have hfst : EvalTo (.unary .fstW (.var 0)) [inp] (tally a) (1 + (inp.length + 1)) := by
    simpa [inp] using evalTo_fstVar 0 [inp] inp rfl
  have hsnd : EvalTo (.unary .sndW (.var 0)) [inp] (tally b) (1 + (inp.length + 1)) := by
    simpa [inp] using evalTo_sndVar 0 [inp] inp rfl
  have hsumAB : EvalTo (.binary .appendW (.unary .fstW (.var 0)) (.unary .sndW (.var 0))) [inp]
      (tally (a + b)) ((1 + (inp.length + 1)) + (1 + (inp.length + 1)) + (a + b + 1)) := by
    have happ : tally a ++ tally b = tally (a + b) := by simp [tally]
    simpa [evalWBinOp, wBinOpCost, happ] using evalTo_binary (op := .appendW) hfst hsnd
  have hinit : EvalTo (.binary .pairW (.const []) (.const [])) [inp] (pairWord (tally 0) (tally 0))
      (1 + 1 + (0 + 0 + 2)) := by
    have h0 : [] = tally 0 := rfl
    rw [← h0]
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_const [] [inp]) (evalTo_const [] [inp])
  rcases hloop (tally (a + b)) 0 with ⟨uL, huL, hlp⟩
  have h0mul : 0 * (0 + 1) / 2 = 0 := rfl
  have h0len : 0 + (tally (a + b)).length = a + b := by simp
  rw [h0mul, h0len] at hlp
  have hlp' := evalTo_loopBits hsumAB hinit hlp
  have htriOut := evalTo_unary (op := .sndW) hlp'
  have hfin := evalTo_binary (op := .appendW) htriOut hsnd
  have happFin : tally ((a + b) * (a + b + 1) / 2) ++ tally b = tally (enc2 a b) := by
    simp [enc2, tally]
  refine ⟨_, ?_, by simpa [progEnc2, evalWUnOp, wUnOpCost, evalWBinOp, wBinOpCost, happFin] using hfin⟩
  simp only [inp, pairWord_length, tally_length] at huL ⊢
  have hdiv : (a + b) * (a + b + 1) / 2 ≤ (a + b + 1) ^ 2 :=
    le_trans (Nat.div_le_self _ 2) (mul_succ_le_sq (a + b))
  by_cases hab : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp only [Nat.add_zero, Nat.zero_add] at huL; omega
  · have h1 : 1 ≤ (a + b + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : (a + b + 1) ^ 2 ≤ (a + b + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 4 * (a + b + 1) ≤ (a + b + 1) ^ 3 := by
      have h2_le : 2 ≤ a + b + 1 := by omega
      have hsq : 4 ≤ (a + b + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul h2_le h2_le
      calc 4 * (a + b + 1) ≤ (a + b + 1) ^ 2 * (a + b + 1) := Nat.mul_le_mul_right _ hsq
        _ = (a + b + 1) ^ 3 := by ring
    have huL' : uL ≤ 10 * (a + b + 1) ^ 3 + 25 * (a + b + 1) := by
      simp only [Nat.zero_add] at huL
      calc uL ≤ (a + b + 1) * (10 * (a + b + 1) ^ 2 + 25) :=
            le_trans huL (Nat.mul_le_mul_right _ (Nat.le_succ _))
        _ = 10 * (a + b + 1) ^ 3 + 25 * (a + b + 1) := by ring
    omega

/-- `WProg` computing unary 4-tuple decoding
`tally m ↦ pairWord (pairWord (tally n) (tally c)) (pairWord (tally i) (tally j))`
where `((n, c), (i, j)) = dec4 m`. -/
def progDec4 : WProg :=
  .letE progDec2
    (.binary .pairW
      (call1 progDec2 (.unary .fstW (.var 0)))
      (call1 progDec2 (.unary .sndW (.var 0))))

/-- Evaluation of `progDec4` on `w` of length `m` in `O(m^2)` steps. -/
theorem evalTo_progDec4 (w : Word) :
    ∃ u ≤ 80 * (w.length + 1) ^ 2 + 100,
      EvalTo progDec4 [w]
        (pairWord
          (pairWord (tally (dec4 w.length).1.1) (tally (dec4 w.length).1.2))
          (pairWord (tally (dec4 w.length).2.1) (tally (dec4 w.length).2.2))) u := by
  set p := dec2 w.length
  rcases evalTo_progDec2 w with ⟨u0, hu0, he0⟩
  set mid := pairWord (tally p.1) (tally p.2)
  have hfst : EvalTo (.unary .fstW (.var 0)) [mid, w] (tally p.1) (1 + (mid.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, mid] using evalTo_unary (op := .fstW) (evalTo_var 0 [mid, w])
  have hsnd : EvalTo (.unary .sndW (.var 0)) [mid, w] (tally p.2) (1 + (mid.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, mid] using evalTo_unary (op := .sndW) (evalTo_var 0 [mid, w])
  rcases evalTo_progDec2 (tally p.1) with ⟨u1, hu1, he1⟩
  rcases evalTo_progDec2 (tally p.2) with ⟨u2, hu2, he2⟩
  have hpair := evalTo_binary (op := .pairW) (evalTo_call1 hfst he1) (evalTo_call1 hsnd he2)
  have hlet := evalTo_letE he0 hpair
  refine ⟨_, ?_, by simpa [progDec4, dec4, p, evalWBinOp, wBinOpCost] using hlet⟩
  have hp1 : p.1 ≤ w.length := dec2_fst_le w.length
  have hp2 : p.2 ≤ w.length := dec2_snd_le w.length
  have hq11 : (dec2 p.1).1 ≤ w.length := le_trans (dec2_fst_le p.1) hp1
  have hq12 : (dec2 p.1).2 ≤ w.length := le_trans (dec2_snd_le p.1) hp1
  have hq21 : (dec2 p.2).1 ≤ w.length := le_trans (dec2_fst_le p.2) hp2
  have hq22 : (dec2 p.2).2 ≤ w.length := le_trans (dec2_snd_le p.2) hp2
  simp only [mid, pairWord_length, tally_length] at hu1 hu2 ⊢
  have hsq1 : (p.1 + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (p.2 + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hw_sq : w.length + 1 ≤ (w.length + 1) ^ 2 := Nat.le_self_pow (by omega) _
  simp only [p] at *
  omega

/-- `WProg` computing unary 4-tuple encoding
`pairWord (pairWord (tally n) (tally c)) (pairWord (tally i) (tally j)) ↦ tally (enc4 n c i j)`. -/
def progEnc4 : WProg :=
  call1 progEnc2
    (.binary .pairW
      (call1 progEnc2 (.unary .fstW (.var 0)))
      (call1 progEnc2 (.unary .sndW (.var 0))))

/-- Evaluation of `progEnc4` in `O((n + c + i + j + 1)^6)` steps. -/
theorem evalTo_progEnc4 (n c i j : Nat) :
    ∃ u ≤ 300 * (n + c + i + j + 2) ^ 6 + 200,
      EvalTo progEnc4 [pairWord (pairWord (tally n) (tally c)) (pairWord (tally i) (tally j))]
        (tally (enc4 n c i j)) u := by
  set p1 := pairWord (tally n) (tally c)
  set p2 := pairWord (tally i) (tally j)
  set inp := pairWord p1 p2
  have hfst : EvalTo (.unary .fstW (.var 0)) [inp] p1 (1 + (inp.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, inp] using evalTo_unary (op := .fstW) (evalTo_var 0 [inp])
  have hsnd : EvalTo (.unary .sndW (.var 0)) [inp] p2 (1 + (inp.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, inp] using evalTo_unary (op := .sndW) (evalTo_var 0 [inp])
  rcases evalTo_progEnc2 n c with ⟨u1, hu1, he1⟩
  rcases evalTo_progEnc2 i j with ⟨u2, hu2, he2⟩
  rcases evalTo_progEnc2 (enc2 n c) (enc2 i j) with ⟨u3, hu3, he3⟩
  have hpair := evalTo_binary (op := .pairW) (evalTo_call1 hfst he1) (evalTo_call1 hsnd he2)
  have hfin := evalTo_call1 hpair he3
  refine ⟨_, ?_, by simpa [progEnc4, enc4, evalWBinOp, wBinOpCost] using hfin⟩
  set M := n + c + i + j + 2
  have he1_le : enc2 n c ≤ (n + c + 1) ^ 2 := enc2_le n c
  have he2_le : enc2 i j ≤ (i + j + 1) ^ 2 := enc2_le i j
  have hsum_le : enc2 n c + enc2 i j + 1 ≤ M ^ 2 := by
    have h2 : (n + c + 1) ^ 2 + (i + j + 1) ^ 2 + 1 ≤ M ^ 2 := by
      have hM : (n + c + 1) + (i + j + 1) = M := by omega
      rw [← hM]; exact sum_sq_add_one_le_sq_sum (by omega) (by omega)
    omega
  have hcub : (enc2 n c + enc2 i j + 1) ^ 3 ≤ M ^ 6 := by
    calc (enc2 n c + enc2 i j + 1) ^ 3 ≤ (M ^ 2) ^ 3 := Nat.pow_le_pow_left hsum_le 3
      _ = M ^ 6 := by rw [← Nat.pow_mul]
  have h1 : (n + c + 1) ^ 3 ≤ M ^ 6 := by
    have : n + c + 1 ≤ M := by omega
    calc (n + c + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left this 3
      _ ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (i + j + 1) ^ 3 ≤ M ^ 6 := by
    have : i + j + 1 ≤ M := by omega
    calc (i + j + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left this 3
      _ ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM2 : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM1 : M ≤ M ^ 6 := Nat.le_self_pow (by omega) M
  simp only [inp, p1, p2, pairWord_length, tally_length]
  have h1m : 1 ≤ M ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hlin : n + c + i + j ≤ M := by omega
  omega

/-! ## Section 2: Exact Binary ↔ Tally Padding Translations -/

/-- Exact tally encoding of a binary language: `toTally L (1^m) = L (invDyadic m)`. -/
def toTally (L : Lang) : Lang := fun w => isTallyWord w && L (invDyadic w.length)

/-- Exact binary decoding of a tally language: `fromTally T x = T (1^{dyadic x})`. -/
def fromTally (T : Lang) : Lang := fun x => T (tally (dyadic x))

/-- `toTally L` is always a tally language. -/
theorem isTally_toTally (L : Lang) : IsTally (toTally L) := by
  intro w hw
  simp only [toTally, Bool.and_eq_true] at hw
  exact hw.1

/-- `fromTally (toTally L) = L`. -/
@[simp] theorem fromTally_toTally (L : Lang) : fromTally (toTally L) = L := by
  funext x
  simp [fromTally, toTally]

/-- `toTally (fromTally T) = T` for every tally language `T`. -/
theorem toTally_fromTally {T : Lang} (hT : IsTally T) : toTally (fromTally T) = T := by
  funext w
  cases hw : isTallyWord w with
  | true =>
    have heq := eq_tally_of_isTallyWord hw
    simp [toTally, fromTally, hw, ← heq]
  | false =>
    simp only [toTally, hw, Bool.false_and]
    cases hTw : T w with
    | false => rfl
    | true =>
      have := hT w hTw
      rw [hw] at this; cases this

/-- `WProg` computing `invDyadic w.length` by iterating `nextLex` over the bits of `w`. -/
def progInvDyadic : WProg :=
  .loopBits (.var 0) (.const []) (.unary .nextLex (.var 1))

/-- Loop invariant for `progInvDyadic`. -/
theorem evalLoop_progInvDyadic (bs : Word) (env : List Word) (m : Nat) :
    ∃ u ≤ bs.length * (m + bs.length + 5),
      EvalLoopTo bs (.unary .nextLex (.var 1)) env (invDyadic m) (invDyadic (m + bs.length)) u := by
  induction bs generalizing m with
  | nil => exact ⟨0, by simp, by simpa using evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    have hstep : EvalTo (.unary .nextLex (.var 1)) ([b] :: invDyadic m :: env) (invDyadic (m + 1))
        (1 + ((invDyadic m).length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using
        evalTo_unary (op := .nextLex) (evalTo_var 1 ([b] :: invDyadic m :: env))
    rcases ih (m + 1) with ⟨u₂, hu₂, hrest⟩
    have hlen : (invDyadic m).length ≤ m := invDyadic_length_le m
    have hadd : m + (b :: bs).length = m + 1 + bs.length := by simp; omega
    rw [hadd]
    refine ⟨(1 + ((invDyadic m).length + 1)) + u₂ + 1, ?_, evalLoopTo_cons hstep hrest⟩
    simp only [List.length_cons]
    have hdist : (bs.length + 1) * (m + 1 + bs.length + 5) =
        bs.length * (m + 1 + bs.length + 5) + (m + 1 + bs.length + 5) := by ring
    omega

/-- Evaluation of `progInvDyadic` on `w`: outputs `invDyadic w.length` in `O(|w|^2)` steps. -/
theorem evalTo_progInvDyadic (w : Word) :
    ∃ u ≤ (w.length + 1) * (w.length + 6) + 5,
      EvalTo progInvDyadic [w] (invDyadic w.length) u := by
  rcases evalLoop_progInvDyadic w [w] 0 with ⟨uL, huL, hlp⟩
  have h0 : invDyadic 0 = [] := by
    unfold invDyadic
    rw [natToBin_of_ne_zero (by omega)]
    simp
  have h0a : 0 + w.length = w.length := Nat.zero_add _
  rw [h0, h0a] at hlp
  have h1 := evalTo_loopBits (evalTo_var 0 [w]) (evalTo_const [] [w]) hlp
  refine ⟨_, ?_, by simpa [progInvDyadic] using h1⟩
  have hmul : (w.length + 1) * (w.length + 6) = w.length * (w.length + 5) + 2 * w.length + 6 := by ring
  simp only [Nat.zero_add] at huL; omega

/-- Loop body for `progDyadicTally`. -/
def progDyadicTallyStep : WProg :=
  .ite (.var 0)
    (.binary .appendW (.binary .appendW (.var 1) (.var 1)) (.const [true]))
    (.binary .appendW (.var 1) (.var 1))

/-- `WProg` computing `tally (dyadic x)` in `O(2^{|x|})` steps via bit-doubling and `tailW`. -/
def progDyadicTally : WProg :=
  .unary .tailW (.loopBits (.var 0) (.const [true]) progDyadicTallyStep)

/-- Loop invariant for `progDyadicTallyStep`. -/
theorem evalLoop_progDyadicTallyStep (bs : Word) (env : List Word) (a : Nat) (ha : 1 ≤ a) :
    ∃ u ≤ 16 * (a + 1) * 2 ^ bs.length - 16 * (a + 1),
      EvalLoopTo bs progDyadicTallyStep env (tally a)
        (tally (a * 2 ^ bs.length + valMSB bs)) u := by
  induction bs generalizing a with
  | nil => exact ⟨0, by simp, by simpa using evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    have hcond := evalTo_var 0 ([b] :: tally a :: env)
    have hdbl : EvalTo (.binary .appendW (.var 1) (.var 1)) ([b] :: tally a :: env)
        (tally (2 * a)) (1 + 1 + (a + a + 1)) := by
      have h := evalTo_binary (op := .appendW)
        (evalTo_var 1 ([b] :: tally a :: env)) (evalTo_var 1 ([b] :: tally a :: env))
      have happ : tally a ++ tally a = tally (2 * a) := by
        simp [tally, two_mul]
      simpa [evalWBinOp, wBinOpCost, happ] using h
    have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
    have hpow2 : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
      simp only [List.length_cons, pow_succ]; ring
    cases b with
    | true =>
      have happ1 : EvalTo (.binary .appendW (.binary .appendW (.var 1) (.var 1)) (.const [true]))
          ([true] :: tally a :: env) (tally (2 * a + 1))
          ((1 + 1 + (a + a + 1)) + 2 + (2 * a + 1 + 1)) := by
        have h := evalTo_binary (op := .appendW) hdbl (evalTo_const [true] ([true] :: tally a :: env))
        have happ : tally (2 * a) ++ [true] = tally (2 * a + 1) := by
          simp [tally, List.replicate_succ']
        simpa [evalWBinOp, wBinOpCost, happ] using h
      have hstep := evalTo_ite_true (f := .binary .appendW (.var 1) (.var 1)) hcond rfl happ1
      rcases ih (2 * a + 1) (by omega) with ⟨u₂, hu₂, hrest⟩
      have heq : a * 2 ^ (true :: bs).length + valMSB (true :: bs) =
          (2 * a + 1) * 2 ^ bs.length + valMSB bs := by
        simp only [List.length_cons, valMSB_cons, ↓reduceIte, Nat.one_mul, pow_succ]; ring
      rw [heq]
      refine ⟨_, ?_, evalLoopTo_cons (by simpa [progDyadicTallyStep] using hstep) hrest⟩
      have htel : 16 * (2 * a + 1 + 1) * 2 ^ bs.length = 16 * (a + 1) * 2 ^ (true :: bs).length := by
        rw [hpow2]; ring
      have hge1 : 16 * (2 * a + 1 + 1) ≤ 16 * (2 * a + 1 + 1) * 2 ^ bs.length :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    | false =>
      have hstep := evalTo_ite_false
        (t := .binary .appendW (.binary .appendW (.var 1) (.var 1)) (.const [true]))
        hcond rfl hdbl
      rcases ih (2 * a) (by omega) with ⟨u₂, hu₂, hrest⟩
      have heq : a * 2 ^ (false :: bs).length + valMSB (false :: bs) =
          (2 * a) * 2 ^ bs.length + valMSB bs := by
        simp only [List.length_cons, valMSB_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul,
          Nat.zero_add, pow_succ]; ring
      rw [heq]
      refine ⟨_, ?_, evalLoopTo_cons (by simpa [progDyadicTallyStep] using hstep) hrest⟩
      have hle_sub : 16 * (2 * a + 1) * 2 ^ bs.length - 16 * (2 * a + 1) ≤
          16 * (2 * a + 2) * 2 ^ bs.length - 16 * (2 * a + 2) := by
        have h16 : 16 ≤ 16 * 2 ^ bs.length := Nat.le_mul_of_pos_right 16 hpow
        have hdiff : 16 * (2 * a + 1) * 2 ^ bs.length + 16 * (2 * a + 2) ≤
            16 * (2 * a + 2) * 2 ^ bs.length + 16 * (2 * a + 1) := by
          have hr1 : 16 * (2 * a + 2) * 2 ^ bs.length = 16 * (2 * a + 1) * 2 ^ bs.length + 16 * 2 ^ bs.length := by ring
          omega
        have hg1 : 16 * (2 * a + 1) ≤ 16 * (2 * a + 1) * 2 ^ bs.length :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hg2 : 16 * (2 * a + 2) ≤ 16 * (2 * a + 2) * 2 ^ bs.length :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have htel : 16 * (2 * a + 2) * 2 ^ bs.length = 16 * (a + 1) * 2 ^ (false :: bs).length := by
        rw [hpow2]; ring
      have hge2 : 16 * (2 * a + 2) ≤ 16 * (2 * a + 2) * 2 ^ bs.length :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- Evaluation of `progDyadicTally` on `x`: outputs `tally (dyadic x)` in `O(2^{|x|})` steps. -/
theorem evalTo_progDyadicTally (x : Word) :
    ∃ u ≤ 32 * 2 ^ x.length + 10, EvalTo progDyadicTally [x] (tally (dyadic x)) u := by
  rcases evalLoop_progDyadicTallyStep x [x] 1 le_rfl with ⟨uL, huL, hlp⟩
  have h1t : [true] = tally 1 := rfl
  have hinit : EvalTo (.const [true]) [x] (tally 1) 2 := by
    rw [← h1t]; exact evalTo_const [true] [x]
  have h1 := evalTo_loopBits (evalTo_var 0 [x]) hinit hlp
  have h2 := evalTo_unary (op := .tailW) h1
  have htail : (tally (2 ^ x.length + valMSB x)).tail = tally (dyadic x) := by
    have heq : 2 ^ x.length + valMSB x = dyadic x + 1 := by simp [dyadic_add_one]
    rw [heq]; rfl
  refine ⟨_, ?_, by simpa [progDyadicTally, evalWUnOp, wUnOpCost, htail] using h2⟩
  omega

/-- Exponential-to-polynomial bound: `2 ^ (c * (Nat.log 2 (m + 1) + 1)) ≤ (2 * (m + 1)) ^ c`. -/
theorem two_pow_log_le_poly (c m : Nat) :
    2 ^ (c * (Nat.log 2 (m + 1) + 1)) ≤ (2 * (m + 1)) ^ c := by
  have h1 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 * (m + 1) := by rw [pow_succ]; omega
  calc 2 ^ (c * (Nat.log 2 (m + 1) + 1))
      = (2 ^ (Nat.log 2 (m + 1) + 1)) ^ c := by rw [mul_comm, Nat.pow_mul]
    _ ≤ (2 * (m + 1)) ^ c := Nat.pow_le_pow_left h2 c

/-- Exact padding equivalence for deterministic linear-exponential time:
`L ∈ E ↔ toTally L ∈ P`. -/
theorem inE_iff_toTally_inP (L : Lang) : InE L ↔ InP (toTally L) := by
  constructor
  · rintro ⟨c, p, hp⟩
    refine ⟨2 ^ c + 30, c + 3,
      .ite (.unary .isTally (.var 0)) (call1 p progInvDyadic) (.const [false]), fun w => ?_⟩
    have hisT : EvalTo (.unary .isTally (.var 0)) [w] [isTallyWord w] (1 + (w.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [w])
    cases htw : isTallyWord w with
    | false =>
      have hite := evalTo_ite_false (t := call1 p progInvDyadic) hisT (by simp [htw])
        (evalTo_const [false] [w])
      refine ⟨_, ?_, by simpa [toTally, htw] using hite⟩
      have h1 : w.length + 1 ≤ (w.length + 1) ^ (c + 3) := Nat.le_self_pow (by omega) _
      have h2 : 1 ≤ (w.length + 1) ^ (c + 3) := Nat.one_le_pow _ _ (by omega)
      have hdist : 30 * (w.length + 1) ^ (c + 3) ≤ (2 ^ c + 30) * (w.length + 1) ^ (c + 3) :=
        Nat.mul_le_mul_right _ (by have := Nat.one_le_two_pow (n := c); omega)
      dsimp only; omega
    | true =>
      rcases evalTo_progInvDyadic w with ⟨uinv, huinv, heinv⟩
      rcases hp (invDyadic w.length) with ⟨up, hup, hep⟩
      have hcall := evalTo_call1 heinv hep
      have hite := evalTo_ite_true (f := .const [false]) hisT (by simp [htw]) hcall
      refine ⟨_, ?_, by simpa [toTally, htw] using hite⟩
      have hup_poly : up ≤ 2 ^ c * (w.length + 1) ^ c := by
        calc up ≤ 2 ^ (c * ((invDyadic w.length).length + 1)) := hup
          _ = 2 ^ (c * (Nat.log 2 (w.length + 1) + 1)) := by rw [invDyadic_length]
          _ ≤ (2 * (w.length + 1)) ^ c := two_pow_log_le_poly c w.length
          _ = 2 ^ c * (w.length + 1) ^ c := Nat.mul_pow _ _ _
      have hp1 : (w.length + 1) ^ c ≤ (w.length + 1) ^ (c + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hup3 : up ≤ 2 ^ c * (w.length + 1) ^ (c + 3) :=
        le_trans hup_poly (Nat.mul_le_mul_left _ hp1)
      have hp2 : (w.length + 1) ^ 2 ≤ (w.length + 1) ^ (c + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp3 : w.length + 1 ≤ (w.length + 1) ^ (c + 3) := Nat.le_self_pow (by omega) _
      have h1 : 1 ≤ (w.length + 1) ^ (c + 3) := Nat.one_le_pow _ _ (by omega)
      have hmul : (w.length + 1) * (w.length + 6) ≤ 6 * (w.length + 1) ^ 2 := mul_add_six_le_six_sq w.length
      have hdist : (2 ^ c + 30) * (w.length + 1) ^ (c + 3) =
          2 ^ c * (w.length + 1) ^ (c + 3) + 30 * (w.length + 1) ^ (c + 3) := by ring
      dsimp only; omega
  · rintro ⟨c, d, p, hp⟩
    refine ⟨c + d + 10, call1 p progDyadicTally, fun x => ?_⟩
    rcases evalTo_progDyadicTally x with ⟨ud, hud, hed⟩
    rcases hp (tally (dyadic x)) with ⟨up, hup, hep⟩
    have hcall := evalTo_call1 hed hep
    have hval : toTally L (tally (dyadic x)) = L x := by simp [toTally]
    dsimp only at hcall
    rw [hval] at hcall
    refine ⟨_, ?_, hcall⟩
    have hdyad : dyadic x + 1 ≤ 2 ^ (x.length + 1) := (dyadic_bounds x).2.le
    have hup' : up ≤ c * 2 ^ (d * (x.length + 1)) := by
      calc up ≤ c * ((tally (dyadic x)).length + 1) ^ d := hup
        _ = c * (dyadic x + 1) ^ d := by rw [tally_length]
        _ ≤ c * (2 ^ (x.length + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hdyad d)
        _ = c * 2 ^ (d * (x.length + 1)) := by rw [← Nat.pow_mul, mul_comm (x.length + 1) d]
    have hc : c ≤ 2 ^ (c * (x.length + 1)) :=
      le_trans Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega)))
    have h1 : c * 2 ^ (d * (x.length + 1)) ≤ 2 ^ ((c + d) * (x.length + 1)) := by
      calc c * 2 ^ (d * (x.length + 1))
          ≤ 2 ^ (c * (x.length + 1)) * 2 ^ (d * (x.length + 1)) := Nat.mul_le_mul_right _ hc
        _ = 2 ^ (c * (x.length + 1) + d * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ ((c + d) * (x.length + 1)) := by ring_nf
    have h2 : 2 ^ ((c + d) * (x.length + 1)) ≤ 2 ^ ((c + d + 9) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    have h3 : 32 * 2 ^ x.length + 12 ≤ 2 ^ ((c + d + 9) * (x.length + 1)) := by
      have h32 : 32 * 2 ^ x.length + 12 ≤ 64 * 2 ^ x.length := by
        have := Nat.one_le_two_pow (n := x.length); omega
      have h64 : 64 * 2 ^ x.length = 2 ^ (x.length + 6) := by
        have h6 : (64 : Nat) = 2 ^ 6 := by decide
        rw [h6, ← Nat.pow_add, add_comm]
      have hexp : x.length + 6 ≤ (c + d + 9) * (x.length + 1) := by
        have := Nat.mul_le_mul_right (x.length + 1) (show 9 ≤ c + d + 9 by omega); omega
      calc 32 * 2 ^ x.length + 12 ≤ 64 * 2 ^ x.length := h32
        _ = 2 ^ (x.length + 6) := h64
        _ ≤ 2 ^ ((c + d + 9) * (x.length + 1)) := Nat.pow_le_pow_right (by omega) hexp
    have hsum : 2 ^ ((c + d + 9) * (x.length + 1)) + 2 ^ ((c + d + 9) * (x.length + 1)) ≤
        2 ^ ((c + d + 10) * (x.length + 1)) := by
      have hdbl : 2 ^ ((c + d + 9) * (x.length + 1)) + 2 ^ ((c + d + 9) * (x.length + 1)) =
          2 ^ ((c + d + 9) * (x.length + 1) + 1) := by rw [pow_succ]; omega
      rw [hdbl]
      exact Nat.pow_le_pow_right (by omega)
        (by have hd : (c + d + 10) * (x.length + 1) = (c + d + 9) * (x.length + 1) + (x.length + 1) := by ring
            omega)
    dsimp only; omega

/-- Helper: bound `A * (m + 1) ^ d ≤ 2 ^ ((A + d + 2) * (n + 1))` when `m + 1 ≤ 2 ^ (n + 1)`. -/
theorem poly_of_exp_le_exp {A d m n : Nat} (hm : m + 1 ≤ 2 ^ (n + 1)) :
    A * (m + 1) ^ d ≤ 2 ^ ((A + d) * (n + 1)) := by
  have h1 : (m + 1) ^ d ≤ 2 ^ (d * (n + 1)) := by
    calc (m + 1) ^ d ≤ (2 ^ (n + 1)) ^ d := Nat.pow_le_pow_left hm d
      _ = 2 ^ ((n + 1) * d) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (d * (n + 1)) := by ring_nf
  have hA : A ≤ 2 ^ (A * (n + 1)) :=
    le_trans Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right A (by omega)))
  calc A * (m + 1) ^ d ≤ 2 ^ (A * (n + 1)) * 2 ^ (d * (n + 1)) := Nat.mul_le_mul hA h1
    _ = 2 ^ (A * (n + 1) + d * (n + 1)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ ((A + d) * (n + 1)) := by ring_nf

/-- Forward nondeterministic padding: `L ∈ NE → toTally L ∈ NP`. -/
theorem inNE_implies_toTally_inNP {L : Lang} (hNE : InNE L) : InNP (toTally L) := by
  rcases hNE with ⟨cw, c, p, htot, hiff⟩
  rcases evalTo_progPowUnary cw with ⟨Cp, hCp⟩
  let capProg : WProg := call1 (progPowUnary cw) (call1 progPow2Succ (.var 0))
  let bodyProg : WProg :=
    .letE (call1 progInvDyadic (.var 0))
      (.ite (call2 progLenLe (.var 2) capProg)
        (call2 p (.var 0) (.var 2))
        (.const [false]))
  let vProg : WProg := .ite (.unary .isTally (.var 0)) bodyProg (.const [false])
  set Ctot := Cp * 3 ^ (cw + 2) + 2 ^ c + 30 * 2 ^ cw + 200
  set Dtot := max c cw + 4
  have hrun : ∀ (y w : Word), w.length ≤ 2 ^ cw * (y.length + 1) ^ cw →
      ∃ (b : Bool) (u : Nat), u ≤ Ctot * (y.length + 1) ^ Dtot ∧
        EvalTo vProg [y, w] [b] u ∧
        (b = true ↔ isTallyWord y = true ∧
          w.length ≤ 2 ^ (cw * ((invDyadic y.length).length + 1)) ∧
          ∃ up ≤ 2 ^ (c * ((invDyadic y.length).length + 1)),
            EvalTo p [invDyadic y.length, w] [true] up) := by
    intro y w hw
    set M := (y.length + 1) ^ Dtot
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hM_lin : y.length + 1 ≤ M := Nat.le_self_pow (by omega) _
    have hM_sq : (y.length + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_cw : (y.length + 1) ^ cw ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_cw2 : (y.length + 1) ^ (cw + 2) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_c : (y.length + 1) ^ c ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hdist : Ctot * M = Cp * 3 ^ (cw + 2) * M + 2 ^ c * M + 30 * (2 ^ cw * M) + 200 * M := by
      simp only [Ctot]; ring
    have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
    cases hty : isTallyWord y with
    | false =>
      have hite := evalTo_ite_false (t := bodyProg) hisT (by simp [hty]) (evalTo_const [false] [y, w])
      refine ⟨false, _, ?_, hite, by simp⟩
      simp only [List.length_singleton]; omega
    | true =>
      set x := invDyadic y.length
      set cap := 2 ^ (cw * (x.length + 1))
      rcases evalTo_progInvDyadic y with ⟨uinv, huinv, heinv⟩
      have hinvC := evalTo_call1 (evalTo_var 0 [y, w]) heinv
      rcases evalTo_progPow2Succ x with ⟨up2, hup2, hep2⟩
      rcases hCp (2 ^ (x.length + 1)) with ⟨upw, hupw, hepw⟩
      have hpow_eq : (2 ^ (x.length + 1)) ^ cw = cap := by
        rw [← Nat.pow_mul, mul_comm (x.length + 1) cw]
      rw [hpow_eq] at hepw
      have hcapE : EvalTo capProg [x, y, w] (tally cap) ((1 + up2 + 1) + upw + 1) :=
        evalTo_call1 (evalTo_call1 (evalTo_var 0 [x, y, w]) hep2) hepw
      have hlenE := evalTo_call2 (evalTo_var 2 [x, y, w]) hcapE (evalTo_progLenLe_exact w (tally cap))
      have h2x : 2 ^ (x.length + 1) ≤ 2 * (y.length + 1) := by
        have : 2 ^ x.length ≤ y.length + 1 := by
          rw [invDyadic_length]; exact Nat.pow_log_le_self 2 (by omega)
        rw [pow_succ]; omega
      have hcap_le : cap ≤ 2 ^ cw * M := by
        have h0 : cap ≤ 2 ^ cw * (y.length + 1) ^ cw := by
          calc cap = 2 ^ (cw * (Nat.log 2 (y.length + 1) + 1)) := by simp [cap, x, invDyadic_length]
            _ ≤ (2 * (y.length + 1)) ^ cw := two_pow_log_le_poly cw y.length
            _ = 2 ^ cw * (y.length + 1) ^ cw := Nat.mul_pow _ _ _
        exact le_trans h0 (Nat.mul_le_mul_left _ hM_cw)
      have hw_le : w.length ≤ 2 ^ cw * M := le_trans hw (Nat.mul_le_mul_left _ hM_cw)
      have hupw_le : upw ≤ Cp * 3 ^ (cw + 2) * M := by
        have h3 : 2 ^ (x.length + 1) + 1 ≤ 3 * (y.length + 1) := by omega
        calc upw ≤ Cp * (2 ^ (x.length + 1) + 1) ^ (cw + 2) := hupw
          _ ≤ Cp * (3 * (y.length + 1)) ^ (cw + 2) :=
            Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left h3 _)
          _ = Cp * 3 ^ (cw + 2) * (y.length + 1) ^ (cw + 2) := by rw [Nat.mul_pow]; ring
          _ ≤ Cp * 3 ^ (cw + 2) * M := Nat.mul_le_mul_left _ hM_cw2
      have hx_le : x.length ≤ y.length := invDyadic_length_le y.length
      have hinv_b : uinv ≤ 6 * M + 5 := by
        have := mul_add_six_le_six_sq y.length; omega
      have hup2_b : up2 ≤ 16 * M + 10 := by omega
      by_cases hwc : w.length ≤ cap
      · rcases htot x w hwc with ⟨b, up, hup, hep⟩
        have hcallP := evalTo_call2 (evalTo_var 0 [x, y, w]) (evalTo_var 2 [x, y, w]) hep
        have hite_in := evalTo_ite_true (f := .const [false]) hlenE (by simp [hwc]) hcallP
        have hlet := evalTo_letE hinvC hite_in
        have hite_out := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
        have hup_le : up ≤ 2 ^ c * M := by
          have h0 : up ≤ 2 ^ c * (y.length + 1) ^ c := by
            calc up ≤ 2 ^ (c * (x.length + 1)) := hup
              _ = 2 ^ (c * (Nat.log 2 (y.length + 1) + 1)) := by rw [invDyadic_length]
              _ ≤ (2 * (y.length + 1)) ^ c := two_pow_log_le_poly c y.length
              _ = 2 ^ c * (y.length + 1) ^ c := Nat.mul_pow _ _ _
          exact le_trans h0 (Nat.mul_le_mul_left _ hM_c)
        refine ⟨b, _, ?_, hite_out, ?_⟩
        · simp only [tally_length, List.getD_cons_zero, List.getD_cons_succ]
          omega
        · constructor
          · intro hb; subst hb
            exact ⟨rfl, hwc, up, hup, hep⟩
          · rintro ⟨_, _, up', _, hep'⟩
            have ⟨hval, _⟩ := evalW_deterministic (hep up le_rfl) (hep' up' le_rfl)
            injection hval
      · have hite_in := evalTo_ite_false (t := call2 p (.var 0) (.var 2)) hlenE
          (by simp [hwc]) (evalTo_const [false] [x, y, w])
        have hlet := evalTo_letE hinvC hite_in
        have hite_out := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
        refine ⟨false, _, ?_, hite_out, by simp [hwc]⟩
        simp only [tally_length, List.getD_cons_zero, List.getD_cons_succ, List.length_singleton]
        omega
  refine ⟨2 ^ cw, cw, Ctot, Dtot, vProg, ?_, ?_⟩
  · intro y w hw
    rcases hrun y w hw with ⟨b, u, hu, he, _⟩
    exact ⟨b, u, hu, he⟩
  · intro y
    constructor
    · intro hTy
      simp only [toTally, Bool.and_eq_true] at hTy
      rcases hTy with ⟨hty, hLx⟩
      rcases (hiff (invDyadic y.length)).mp hLx with ⟨w, hwc, up, hup, hep⟩
      have hwy : w.length ≤ 2 ^ cw * (y.length + 1) ^ cw := by
        have h0 : 2 ^ (cw * ((invDyadic y.length).length + 1)) ≤ 2 ^ cw * (y.length + 1) ^ cw := by
          calc 2 ^ (cw * ((invDyadic y.length).length + 1))
              = 2 ^ (cw * (Nat.log 2 (y.length + 1) + 1)) := by rw [invDyadic_length]
            _ ≤ (2 * (y.length + 1)) ^ cw := two_pow_log_le_poly cw y.length
            _ = 2 ^ cw * (y.length + 1) ^ cw := Nat.mul_pow _ _ _
        exact le_trans hwc h0
      rcases hrun y w hwy with ⟨b, u, hu, he, hcorr⟩
      have hb : b = true := hcorr.mpr ⟨hty, hwc, up, hup, hep⟩
      subst hb
      exact ⟨w, hwy, u, hu, he⟩
    · rintro ⟨w, hwy, u, _, hev⟩
      rcases hrun y w hwy with ⟨b, u', _, he', hcorr⟩
      have ⟨hval, _⟩ := evalW_deterministic (hev u le_rfl) (he' u' le_rfl)
      injection hval with hb
      have ⟨hty, hwc, up, hup, hep⟩ := hcorr.mp hb.symm
      simp only [toTally, hty, Bool.true_and]
      exact (hiff (invDyadic y.length)).mpr ⟨w, hwc, up, hup, hep⟩

/-- Reverse nondeterministic padding: `toTally L ∈ NP → L ∈ NE`. -/
theorem toTally_inNP_implies_inNE {L : Lang} (hNP : InNP (toTally L)) : InNE L := by
  rcases hNP with ⟨cw, dw, c, d, p, htot, hiff⟩
  rcases evalTo_progPolyUnary cw dw with ⟨Cp, hCp⟩
  let vProg : WProg :=
    .letE (call1 progDyadicTally (.var 0))
      (.ite (call2 progLenLe (.var 2) (call1 (progPolyUnary cw dw) (.var 0)))
        (call2 p (.var 0) (.var 2))
        (.const [false]))
  set E_w := cw + dw
  set E_t := Cp + cw + dw + c + d + 20
  have hrun : ∀ (x w : Word), w.length ≤ 2 ^ (E_w * (x.length + 1)) →
      ∃ (b : Bool) (u : Nat), u ≤ 2 ^ (E_t * (x.length + 1)) ∧
        EvalTo vProg [x, w] [b] u ∧
        (b = true ↔ w.length ≤ cw * (dyadic x + 1) ^ dw ∧
          ∃ up ≤ c * (dyadic x + 1) ^ d, EvalTo p [tally (dyadic x), w] [true] up) := by
    intro x w hw
    set y := tally (dyadic x)
    set cap := cw * (dyadic x + 1) ^ dw
    set B := 2 ^ ((Cp + cw + dw + c + d + 12) * (x.length + 1))
    have hdyad : dyadic x + 1 ≤ 2 ^ (x.length + 1) := (dyadic_bounds x).2.le
    have hbase_le : 2 ^ (x.length + 1) ≤ B :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h12 : 128 * B ≤ 2 ^ (E_t * (x.length + 1)) := by
      have h128 : (128 : Nat) = 2 ^ 7 := by decide
      have hdist : (Cp + cw + dw + c + d + 20) * (x.length + 1) =
          (Cp + cw + dw + c + d + 12) * (x.length + 1) + 8 * (x.length + 1) := by ring
      calc 128 * B = 2 ^ 7 * B := by rw [h128]
        _ = 2 ^ (7 + (Cp + cw + dw + c + d + 12) * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (E_t * (x.length + 1)) := Nat.pow_le_pow_right (by omega) (by simp only [E_t]; omega)
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    rcases evalTo_progDyadicTally x with ⟨ud, hud, hed⟩
    have hedC := evalTo_call1 (evalTo_var 0 [x, w]) hed
    rcases hCp (dyadic x) with ⟨uc, huc, hec⟩
    have hcapE := evalTo_call1 (evalTo_var 0 [y, x, w]) hec
    have hlenE := evalTo_call2 (evalTo_var 2 [y, x, w]) hcapE (evalTo_progLenLe_exact w (tally cap))
    have huc_b : uc ≤ B :=
      le_trans (le_trans huc (poly_of_exp_le_exp hdyad))
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
    have hcap_b : cap ≤ B :=
      le_trans (poly_of_exp_le_exp hdyad)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
    have hw_b : w.length ≤ B :=
      le_trans hw (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by simp only [E_w]; omega)))
    have hud_b : ud ≤ 42 * B := by
      have h1 : 2 ^ x.length ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    by_cases hwc : w.length ≤ cap
    · have hwy : w.length ≤ cw * (y.length + 1) ^ dw := by simpa only [y, tally_length] using hwc
      rcases htot y w hwy with ⟨b, up, hup, hep⟩
      have hcallP := evalTo_call2 (evalTo_var 0 [y, x, w]) (evalTo_var 2 [y, x, w]) hep
      have hite := evalTo_ite_true (f := .const [false]) hlenE (by simp [hwc]) hcallP
      have hlet := evalTo_letE hedC hite
      have hup_b : up ≤ B := by
        simp only [y, tally_length] at hup
        exact le_trans (le_trans hup (poly_of_exp_le_exp hdyad))
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
      refine ⟨b, _, ?_, hlet, ?_⟩
      · simp only [y, tally_length, List.getD_cons_zero, List.getD_cons_succ]
        omega
      · constructor
        · intro hb; subst hb
          exact ⟨hwc, up, by simpa only [y, tally_length] using hup, hep⟩
        · rintro ⟨_, up', _, hep'⟩
          have ⟨hval, _⟩ := evalW_deterministic (hep up le_rfl) (hep' up' le_rfl)
          injection hval
    · have hite := evalTo_ite_false (t := call2 p (.var 0) (.var 2)) hlenE
        (by simp [hwc]) (evalTo_const [false] [y, x, w])
      have hlet := evalTo_letE hedC hite
      refine ⟨false, _, ?_, hlet, by simp [hwc]⟩
      simp only [y, tally_length, List.getD_cons_zero, List.getD_cons_succ, List.length_singleton]
      omega
  refine ⟨E_w, E_t, vProg, ?_, ?_⟩
  · intro x w hw
    rcases hrun x w hw with ⟨b, u, hu, he, _⟩
    exact ⟨b, u, hu, he⟩
  · intro x
    have hdyad : dyadic x + 1 ≤ 2 ^ (x.length + 1) := (dyadic_bounds x).2.le
    constructor
    · intro hLx
      have hTy : toTally L (tally (dyadic x)) = true := by simp [toTally, hLx]
      rcases (hiff (tally (dyadic x))).mp hTy with ⟨w, hwy, up, hup, hep⟩
      simp only [tally_length] at hwy hup
      have hwx : w.length ≤ 2 ^ (E_w * (x.length + 1)) :=
        le_trans hwy (poly_of_exp_le_exp hdyad)
      rcases hrun x w hwx with ⟨b, u, hu, he, hcorr⟩
      have hb : b = true := hcorr.mpr ⟨hwy, up, hup, hep⟩
      subst hb
      exact ⟨w, hwx, u, hu, he⟩
    · rintro ⟨w, hwx, u, _, hev⟩
      rcases hrun x w hwx with ⟨b, u', _, he', hcorr⟩
      have ⟨hval, _⟩ := evalW_deterministic (hev u le_rfl) (he' u' le_rfl)
      injection hval with hb
      have ⟨hwc, up, hup, hep⟩ := hcorr.mp hb.symm
      have hTy : toTally L (tally (dyadic x)) = true :=
        (hiff (tally (dyadic x))).mpr ⟨w, by simpa using hwc, up, by simpa using hup, hep⟩
      simpa [toTally] using hTy

/-- Exact padding equivalence for nondeterministic linear-exponential time:
`L ∈ NE ↔ toTally L ∈ NP`. -/
theorem inNE_iff_toTally_inNP (L : Lang) : InNE L ↔ InNP (toTally L) :=
  ⟨inNE_implies_toTally_inNP, toTally_inNP_implies_inNE⟩

/-- `E = NE → TALLY ∩ NP ⊆ P`. -/
theorem e_eq_ne_implies_tallyNP_subset_P
    (hENE : ∀ L : Lang, InNE L → InE L) :
    ∀ T : Lang, IsTally T → InNP T → InP T := by
  intro T hT hNP
  have hNE : InNE (fromTally T) := by
    rw [inNE_iff_toTally_inNP, toTally_fromTally hT]
    exact hNP
  have hE : InE (fromTally T) := hENE (fromTally T) hNE
  rw [inE_iff_toTally_inP, toTally_fromTally hT] at hE
  exact hE

/-- `TALLY ∩ NP ⊆ P → E = NE`. -/
theorem tallyNP_subset_P_implies_e_eq_ne
    (hTally : ∀ T : Lang, IsTally T → InNP T → InP T) :
    ∀ L : Lang, InNE L → InE L := by
  intro L hNE
  rw [inE_iff_toTally_inP]
  exact hTally (toTally L) (isTally_toTally L) ((inNE_iff_toTally_inNP L).mp hNE)

/-- `SPARSE ∩ NP ⊆ P → E = NE`. -/
theorem sparseNP_subset_P_implies_e_eq_ne
    (hSp : ∀ S : Lang, IsSparse S → InNP S → InP S) :
    ∀ L : Lang, InNE L → InE L :=
  tallyNP_subset_P_implies_e_eq_ne (fun T hT => hSp T (isTally_implies_isSparse hT))

/-! ## Section 3: Hartmanis–Yesha Census and Bit-Extraction Tally Languages -/

/-- A list `L` is a valid strictly shortlex-sorted `c`-subset of the length-`n` slice `S^{=n}`. -/
def ValidSliceSubset (S : Lang) (n c : Nat) (L : List Word) : Prop :=
  L.length = c ∧ L.Pairwise shortlexLt ∧ ∀ w ∈ L, w.length = n ∧ S w = true

/-- All sublists of `xs` of exact length `k`, preserving order. -/
def sublistsOfLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (sublistsOfLen k as).map (a :: ·) ++ sublistsOfLen (k + 1) as

/-- Membership in `sublistsOfLen k xs` is exact: `L.length = k ∧ L.Sublist xs`. -/
theorem mem_sublistsOfLen {α : Type} (k : Nat) (xs L : List α) :
    L ∈ sublistsOfLen k xs ↔ L.length = k ∧ L.Sublist xs := by
  induction k generalizing xs L with
  | zero =>
    simp only [sublistsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.nil_sublist _⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ihk =>
    induction xs generalizing L with
    | nil =>
      simp only [sublistsOfLen, List.not_mem_nil, false_iff, not_and]
      intro hlen hsub
      have := List.eq_nil_of_sublist_nil hsub
      subst this; simp at hlen
    | cons a as ihas =>
      simp only [sublistsOfLen, List.mem_append, List.mem_map, ihk, ihas]
      constructor
      · rintro (⟨L', ⟨hL', hsub⟩, rfl⟩ | ⟨hL, hsub⟩)
        · exact ⟨by simp [hL'], List.Sublist.cons_cons a hsub⟩
        · exact ⟨hL, List.Sublist.cons a hsub⟩
      · rintro ⟨hL, hsub⟩
        cases hsub with
        | cons _ hsub' => exact Or.inr ⟨hL, hsub'⟩
        | cons_cons _ hsub' =>
          rename_i L'
          exact Or.inl ⟨L', ⟨by simpa using hL, hsub'⟩, rfl⟩

/-- Every strictly shortlex-sorted list whose elements all lie in a strictly shortlex-sorted list
`xs` is a sublist of `xs`. -/
theorem sublist_of_pairwise_shortlexLt {xs L : List Word}
    (hxs : xs.Pairwise shortlexLt) (hL : L.Pairwise shortlexLt)
    (hsub : ∀ w ∈ L, w ∈ xs) : L.Sublist xs := by
  induction xs generalizing L with
  | nil =>
    cases L with
    | nil => exact List.Sublist.slnil
    | cons w _ => exact absurd (hsub w (List.mem_cons.mpr (Or.inl rfl))) (by simp)
  | cons a as ih =>
    rw [List.pairwise_cons] at hxs
    cases L with
    | nil => exact List.nil_sublist _
    | cons w ws =>
      rw [List.pairwise_cons] at hL
      have hw := hsub w (List.mem_cons.mpr (Or.inl rfl))
      rcases List.mem_cons.mp hw with rfl | hwas
      · apply List.Sublist.cons_cons
        apply ih hxs.2 hL.2
        intro u hu
        have hu' := hsub u (List.mem_cons.mpr (Or.inr hu))
        rcases List.mem_cons.mp hu' with rfl | huas
        · exact absurd (hL.1 u hu) (Nat.lt_irrefl _)
        · exact huas
      · apply List.Sublist.cons
        apply ih hxs.2 (List.pairwise_cons.mpr hL)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | huws
        · exact hwas
        · have hu' := hsub u (List.mem_cons.mpr (Or.inr huws))
          rcases List.mem_cons.mp hu' with h_eq | huas
          · have h1 : dyadic a < dyadic w := hxs.1 w hwas
            have h2 : dyadic w < dyadic u := hL.1 u huws
            rw [h_eq] at h2
            omega
          · exact huas

/-- Exact computable characterization: `ValidSliceSubset S n c L ↔ L ∈ sublistsOfLen c (sliceEq S n)`. -/
theorem validSliceSubset_iff_mem_sublistsOfLen (S : Lang) (n c : Nat) (L : List Word) :
    ValidSliceSubset S n c L ↔ L ∈ sublistsOfLen c (sliceEq S n) := by
  rw [mem_sublistsOfLen]
  constructor
  · rintro ⟨hlen, hpw, hmem⟩
    refine ⟨hlen, sublist_of_pairwise_shortlexLt (sliceEq_pairwise_shortlexLt S n) hpw ?_⟩
    intro w hw
    exact (mem_sliceEq S n w).mpr (hmem w hw)
  · rintro ⟨hlen, hsub⟩
    refine ⟨hlen, (sliceEq_pairwise_shortlexLt S n).sublist hsub, ?_⟩
    intro w hw
    exact (mem_sliceEq S n w).mp (hsub.subset hw)

/-- **Hartmanis–Yesha Uniqueness Lemma:** At the exact census `c = censusEq S n`, the only valid
strictly sorted `c`-subset of `S^{=n}` is `sliceEq S n` itself. -/
theorem validSliceSubset_eq_sliceEq {S : Lang} {n : Nat} {L : List Word}
    (h : ValidSliceSubset S n (censusEq S n) L) : L = sliceEq S n := by
  have hsub := ((validSliceSubset_iff_mem_sublistsOfLen S n (censusEq S n) L).mp h)
  have hlen_sub := (mem_sublistsOfLen _ _ _).mp hsub
  exact List.Sublist.eq_of_length hlen_sub.2 hlen_sub.1

/-- Existence of a valid `c`-subset of `S^{=n}` holds iff `c ≤ censusEq S n`. -/
theorem exists_validSliceSubset_iff (S : Lang) (n c : Nat) :
    (∃ L : List Word, ValidSliceSubset S n c L) ↔ c ≤ censusEq S n := by
  constructor
  · rintro ⟨L, hL⟩
    have hsub := ((mem_sublistsOfLen c (sliceEq S n) L).mp
      ((validSliceSubset_iff_mem_sublistsOfLen S n c L).mp hL))
    calc c = L.length := hsub.1.symm
      _ ≤ (sliceEq S n).length := hsub.2.length_le
      _ = censusEq S n := rfl
  · intro hle
    refine ⟨(sliceEq S n).take c, ?_⟩
    rw [validSliceSubset_iff_mem_sublistsOfLen, mem_sublistsOfLen]
    exact ⟨by simp [censusEq] at hle ⊢; omega, List.take_sublist c (sliceEq S n)⟩

/-- Hartmanis–Yesha census tally language:
`tallyCountLang S (1^{enc2 n c}) = true ↔ c ≤ censusEq S n`. -/
def tallyCountLang (S : Lang) : Lang := fun w =>
  isTallyWord w && decide ((dec2 w.length).2 ≤ censusEq S (dec2 w.length).1)

/-- Hartmanis–Yesha computable bit-extraction tally language:
`tallyBitLang S (1^{enc4 n c i j}) = true ↔ ∃ L, ValidSliceSubset S n c L ∧ i < c ∧ j < n ∧
(L.getD i []).getD j false = true`. -/
def tallyBitLang (S : Lang) : Lang := fun w =>
  isTallyWord w &&
    let p := dec4 w.length
    (sublistsOfLen p.1.2 (sliceEq S p.1.1)).any (fun L =>
      decide (p.2.1 < p.1.2 ∧ p.2.2 < p.1.1 ∧ (L.getD p.2.1 []).getD p.2.2 false = true))

/-- `tallyCountLang S` is a tally language. -/
theorem isTally_tallyCountLang (S : Lang) : IsTally (tallyCountLang S) := by
  intro w hw; simp only [tallyCountLang, Bool.and_eq_true] at hw; exact hw.1

/-- `tallyBitLang S` is a tally language. -/
theorem isTally_tallyBitLang (S : Lang) : IsTally (tallyBitLang S) := by
  intro w hw; simp only [tallyBitLang, Bool.and_eq_true] at hw; exact hw.1

/-- Exact membership specification for `tallyCountLang S` on `tally (enc2 n c)`. -/
@[simp] theorem tallyCountLang_enc2 (S : Lang) (n c : Nat) :
    tallyCountLang S (tally (enc2 n c)) = decide (c ≤ censusEq S n) := by
  simp [tallyCountLang]

/-- Exact membership specification for `tallyBitLang S` on `tally (enc4 n c i j)`. -/
theorem tallyBitLang_enc4_iff (S : Lang) (n c i j : Nat) :
    tallyBitLang S (tally (enc4 n c i j)) = true ↔
      ∃ L : List Word, ValidSliceSubset S n c L ∧
        i < c ∧ j < n ∧ (L.getD i []).getD j false = true := by
  simp only [tallyBitLang, isTallyWord_tally, Bool.true_and, tally_length, dec4_enc4,
    List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨L, hmem, hi, hj, hbit⟩
    exact ⟨L, (validSliceSubset_iff_mem_sublistsOfLen S n c L).mpr hmem, hi, hj, hbit⟩
  · rintro ⟨L, hval, hi, hj, hbit⟩
    exact ⟨L, (validSliceSubset_iff_mem_sublistsOfLen S n c L).mp hval, hi, hj, hbit⟩

/-- **Exact Bit Recovery at True Census:** When `c = censusEq S n`, `tallyBitLang S` recovers the
exact `j`-th bit of the `i`-th sorted string of `S^{=n}`. -/
theorem tallyBitLang_exact_census (S : Lang) (n i j : Nat)
    (hi : i < censusEq S n) (hj : j < n) :
    tallyBitLang S (tally (enc4 n (censusEq S n) i j)) =
      ((sliceEq S n).getD i []).getD j false := by
  cases hbit : ((sliceEq S n).getD i []).getD j false with
  | true =>
    rw [tallyBitLang_enc4_iff]
    refine ⟨sliceEq S n, ?_, hi, hj, hbit⟩
    exact ⟨rfl, sliceEq_pairwise_shortlexLt S n, fun w hw => (mem_sliceEq S n w).mp hw⟩
  | false =>
    cases htb : tallyBitLang S (tally (enc4 n (censusEq S n) i j)) with
    | false => rfl
    | true =>
      exfalso
      rcases (tallyBitLang_enc4_iff S n (censusEq S n) i j).mp htb with ⟨L, hval, _, _, hLb⟩
      have hEq := validSliceSubset_eq_sliceEq hval
      rw [hEq, hbit] at hLb
      cases hLb

/-- Pure extraction of the first `k` payload words from a witness list `rem` of `(w, π)` pairs. -/
def extractWords : Nat → Word → List Word
  | 0, _ => []
  | k + 1, rem => fstWord (fstWord rem) :: extractWords k (sndWord rem)

/-- Iterating `sndWord` `i` times on an encoded list. -/
def dropEncoded : Nat → Word → Word
  | 0, rem => rem
  | i + 1, rem => dropEncoded i (sndWord rem)

/-- `extractWords k rem` has length `k`. -/
@[simp] theorem extractWords_length (k : Nat) (rem : Word) : (extractWords k rem).length = k := by
  induction k generalizing rem with
  | zero => rfl
  | succ k ih => simp [extractWords, ih]

/-- For `i < k`, the `i`-th entry of `extractWords k rem` equals `fstWord (fstWord (dropEncoded i rem))`. -/
theorem extractWords_getD {k i : Nat} (hi : i < k) (rem : Word) :
    (extractWords k rem).getD i [] = fstWord (fstWord (dropEncoded i rem)) := by
  induction i generalizing k rem with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [extractWords, dropEncoded]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [extractWords, dropEncoded, List.getD_cons_succ]
      exact ih (by omega) (sndWord rem)

/-- `dropEncoded i rem` has length at most `rem.length`. -/
theorem dropEncoded_length_le (i : Nat) (rem : Word) : (dropEncoded i rem).length ≤ rem.length := by
  induction i generalizing rem with
  | zero => exact le_rfl
  | succ i ih => exact le_trans (ih (sndWord rem)) (sndWord_length_le rem)

/-- `WProg` extracting bit `j` of the `i`-th entry word from `[witness, pairWord (tally i) (tally j)]`. -/
def progNthEntryBit : WProg :=
  .unary .headBit
    (.loopBits (.unary .sndW (.var 1))
      (.unary .fstW (.unary .fstW
        (.loopBits (.unary .fstW (.var 1)) (.var 0) (.unary .sndW (.var 1)))))
      (.unary .tailW (.var 1)))

/-- Loop invariant for advancing `rem` `bs.length` times via `sndW`. -/
theorem evalLoop_dropEncoded (bs : Word) (env : List Word) (rem : Word) :
    ∃ u ≤ bs.length * (rem.length + 5),
      EvalLoopTo bs (.unary .sndW (.var 1)) env rem (dropEncoded bs.length rem) u := by
  induction bs generalizing rem with
  | nil => exact ⟨0, by simp, by simpa [dropEncoded] using evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    have hstep : EvalTo (.unary .sndW (.var 1)) ([b] :: rem :: env) (sndWord rem)
        (1 + (rem.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .sndW) (evalTo_var 1 ([b] :: rem :: env))
    rcases ih (sndWord rem) with ⟨u₂, hu₂, hrest⟩
    have hsl := sndWord_length_le rem
    refine ⟨_, ?_, evalLoopTo_cons hstep (by simpa [dropEncoded] using hrest)⟩
    have hu2' : u₂ ≤ bs.length * (rem.length + 5) :=
      le_trans hu₂ (Nat.mul_le_mul_left _ (by omega))
    simp only [List.length_cons, Nat.succ_mul]; omega

/-- Evaluation of `progNthEntryBit` on `[witness, pairWord (tally i) (tally j)]`: when
`j < (fstWord (fstWord (dropEncoded i witness))).length`, returns `[bit j]`. -/
theorem evalTo_progNthEntryBit (witness : Word) (i j : Nat)
    (hj : j < (fstWord (fstWord (dropEncoded i witness))).length) :
    ∃ u ≤ (i + 2) * (witness.length + 10) + 5 * (i + j) + 30,
      EvalTo progNthEntryBit [witness, pairWord (tally i) (tally j)]
        [(fstWord (fstWord (dropEncoded i witness))).getD j false] u := by
  set p := pairWord (tally i) (tally j)
  set env := [witness, p]
  have hfstP : EvalTo (.unary .fstW (.var 1)) env (tally i) (1 + (p.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, env, p] using evalTo_unary (op := .fstW) (evalTo_var 1 env)
  have hsndP : EvalTo (.unary .sndW (.var 1)) env (tally j) (1 + (p.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, env, p] using evalTo_unary (op := .sndW) (evalTo_var 1 env)
  rcases evalLoop_dropEncoded (tally i) env witness with ⟨uD, huD, hlpD⟩
  have hdropW := evalTo_loopBits hfstP (evalTo_var 0 env) (by simpa [env, tally_length] using hlpD)
  set remI := dropEncoded i witness
  have hremI_le : remI.length ≤ witness.length := dropEncoded_length_le i witness
  have hfst1 := evalTo_unary (op := .fstW) hdropW
  have hfst2 := evalTo_unary (op := .fstW) hfst1
  set wi := fstWord (fstWord remI)
  have hwi_le : wi.length ≤ witness.length :=
    le_trans (fstWord_length_le _) (le_trans (fstWord_length_le _) hremI_le)
  have htailLoop := evalLoop_dropTail (tally j) env wi
  have hdropBits := evalTo_loopBits hsndP (by simpa [evalWUnOp, wi, remI] using hfst2)
    (by simpa [tally_length] using htailLoop)
  have hhead := evalTo_unary (op := .headBit) hdropBits
  have hhead_eq : evalWUnOp .headBit (wi.drop j) = [wi.getD j false] := by
    have hne : wi.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    cases hd : wi.drop j with
    | nil => exact absurd hd hne
    | cons b bs =>
      have hget : wi.getD j false = b := by
        have h0 : (wi.drop j)[0]? = some b := by rw [hd]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        rw [List.getD_eq_getElem?_getD, h0]
        rfl
      simp only [evalWUnOp, hget]
  refine ⟨_, ?_, by simpa [progNthEntryBit, hhead_eq, wUnOpCost, wi, remI] using hhead⟩
  have hremI_le' : (dropEncoded i witness).length ≤ witness.length := hremI_le
  have hf1_le' : (fstWord (dropEncoded i witness)).length ≤ witness.length :=
    le_trans (fstWord_length_le _) hremI_le
  simp only [tally_length] at huD
  have huD' : uD ≤ i * (witness.length + 10) :=
    le_trans huD (Nat.mul_le_mul_left i (by omega))
  simp only [p, pairWord_length, tally_length, Nat.add_mul] at huD' ⊢; omega

/-- Loop body of `progCheckSlice pS`: verifies one `(w, π)` entry from `rem` against length `tN`,
strict shortlex increase from `prev`, witness length cap `capW`, and `pS [w, π] = [true]`.
Environment layout inside loop: `var 0 = [b]`, `var 1 = acc`, `var 2 = capW`, `var 3 = tN`,
`var 4 = tC`, `var 5 = params`, `var 6 = witness`. -/
def progCheckSliceStep (pS : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .fstW (.unary .sndW (.var 2)))
      (.letE (.unary .fstW (.unary .sndW (.unary .sndW (.var 3))))
        (.letE (.unary .sndW (.unary .sndW (.unary .sndW (.var 4))))
          (.ite (.var 0)
            (.ite (.unary .isNil (.var 3))
              (.binary .pairW (.var 3) (.binary .pairW (.var 2) (.binary .pairW (.var 1) (.const [false]))))
              (.letE (.unary .fstW (.var 3))
                (.letE (.unary .sndW (.var 4))
                  (.letE (.unary .fstW (.var 1))
                    (.letE (.unary .sndW (.var 2))
                      (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 11))
                        (.ite (.ite (.var 5) (.binary .shortlexLt (.var 6) (.var 1)) (.const [true]))
                          (.ite (call2 progLenLe (.var 0) (.var 10))
                            (.ite (call2 pS (.var 1) (.var 0))
                              (.binary .pairW (.var 2)
                                (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                              (.binary .pairW (.var 2)
                                (.binary .pairW (.var 6) (.binary .pairW (.var 5) (.const [false])))))
                            (.binary .pairW (.var 2)
                              (.binary .pairW (.var 6) (.binary .pairW (.var 5) (.const [false])))))
                          (.binary .pairW (.var 2)
                            (.binary .pairW (.var 6) (.binary .pairW (.var 5) (.const [false])))))
                        (.binary .pairW (.var 2)
                          (.binary .pairW (.var 6) (.binary .pairW (.var 5) (.const [false]))))))))))
            (.var 5)))))

/-- 2-argument `WProg` checking that `witness` (`var 1`) encodes `c` strictly shortlex-sorted
length-`n` words accepted by `pS` with witness cap `cw * (n + 1)^dw`, given `var 0 = pairWord (tally n) (tally c)`. -/
def progCheckSlice (pS : WProg) (cw dw : Nat) : WProg :=
  .letE (.unary .sndW (.var 0))
    (.letE (.unary .fstW (.var 1))
      (.letE (call1 (progPolyUnary cw dw) (.var 0))
        (.unary .sndW (.unary .sndW (.unary .sndW
          (.loopBits (.var 2)
            (.binary .pairW (.var 4)
              (.binary .pairW (.const []) (.binary .pairW (.const [false]) (.const [true]))))
            (progCheckSliceStep pS)))))))

/-- Helper: pack the 4-tuple accumulator state of `progCheckSlice`. -/
def sliceAcc (rem prev : Word) (hasPrev ok : Bool) : Word :=
  pairWord rem (pairWord prev (pairWord [hasPrev] [ok]))

/-- Length of `sliceAcc rem prev hasPrev ok`. -/
theorem sliceAcc_length (rem prev : Word) (hasPrev ok : Bool) :
    (sliceAcc rem prev hasPrev ok).length = 2 * rem.length + 2 * prev.length + 6 := by
  simp [sliceAcc, pairWord_length]; omega

/-- Loop invariant for `progCheckSliceStep` verifying `k` entries against `pS`. -/
theorem evalLoop_progCheckSliceStep {S : Lang} {cw dw cs ds : Nat} {pS : WProg}
    (htot : ∀ x w : Word, w.length ≤ cw * (x.length + 1) ^ dw →
      ∃ (b : Bool) (u : Nat), u ≤ cs * (x.length + 1) ^ ds ∧ EvalTo pS [x, w] [b] u)
    (hiff : ∀ x : Word, S x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ dw ∧
        ∃ u ≤ cs * (x.length + 1) ^ ds, EvalTo pS [x, w] [true] u)
    (n c : Nat) (witness : Word)
    (k : Nat) (rem prev : Word) (hasPrev ok : Bool)
    (hrem_le : rem.length ≤ witness.length) (hprev_le : prev.length ≤ witness.length) :
    let capW := tally (cw * (n + 1) ^ dw)
    let env := [capW, tally n, tally c, pairWord (tally n) (tally c), witness]
    ∃ (rem' prev' : Word) (hasPrev' ok' : Bool) (u : Nat),
      u ≤ k * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) ∧
      EvalLoopTo (tally k) (progCheckSliceStep pS) env (sliceAcc rem prev hasPrev ok)
        (sliceAcc rem' prev' hasPrev' ok') u ∧
      rem'.length ≤ rem.length ∧ prev'.length ≤ max prev.length rem.length ∧
      (ok' = true →
        ok = true ∧
        (extractWords k rem).Pairwise shortlexLt ∧
        (∀ w ∈ extractWords k rem, w.length = n ∧ S w = true) ∧
        (hasPrev = true → ∀ w ∈ extractWords k rem, shortlexLt prev w)) ∧
      (ok = true →
        ∀ (L : List Word) (πs : List Word),
          L.length = k → πs.length = k →
          rem = encodeWordList (L.zipWith pairWord πs) →
          L.Pairwise shortlexLt →
          (∀ w ∈ L, w.length = n) →
          (hasPrev = true → ∀ w ∈ L, shortlexLt prev w) →
          (∀ r < k, (πs.getD r []).length ≤ cw * (n + 1) ^ dw ∧
            ∃ up ≤ cs * (n + 1) ^ ds, EvalTo pS [L.getD r [], πs.getD r []] [true] up) →
          ok' = true) := by
  intro capW env
  induction k generalizing rem prev hasPrev ok with
  | zero =>
    refine ⟨rem, prev, hasPrev, ok, 0, by simp,
      by simpa [tally] using evalLoopTo_nil _ _ _, le_rfl, le_max_left _ _, ?_, ?_⟩
    · intro hok; exact ⟨hok, by simp [extractWords], by simp [extractWords], by simp [extractWords]⟩
    · intro hok _ _ _ _ _ _ _ _ _; exact hok
  | succ k ih =>
    set acc := sliceAcc rem prev hasPrev ok
    have hacc_l : acc.length = 2 * rem.length + 2 * prev.length + 6 := sliceAcc_length _ _ _ _
    have hcap_l : capW.length = cw * (n + 1) ^ dw := tally_length _
    set e0 := [true] :: acc :: env
    have hget_rem : EvalTo (.unary .fstW (.var 1)) e0 rem (1 + (acc.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost, e0, acc, sliceAcc] using
        evalTo_unary (op := .fstW) (evalTo_var 1 e0)
    set e1 := rem :: e0
    set s1 := pairWord prev (pairWord [hasPrev] [ok])
    have hs1_l : s1.length = 2 * prev.length + 5 := by simp [s1, pairWord_length]
    have hget_prev : EvalTo (.unary .fstW (.unary .sndW (.var 2))) e1 prev
        (1 + (acc.length + 1) + (s1.length + 1)) := by
      have h1 := evalTo_unary (op := .sndW) (evalTo_var 2 e1)
      have h2 := evalTo_unary (op := .fstW) h1
      simpa [evalWUnOp, wUnOpCost, e1, e0, acc, sliceAcc, s1] using h2
    set e2 := prev :: e1
    set s2 := pairWord [hasPrev] [ok]
    have hs2_l : s2.length = 4 := by simp [s2, pairWord_length]
    have hget_hp : EvalTo (.unary .fstW (.unary .sndW (.unary .sndW (.var 3)))) e2 [hasPrev]
        (1 + (acc.length + 1) + (s1.length + 1) + (s2.length + 1)) := by
      have h1 := evalTo_unary (op := .sndW) (evalTo_var 3 e2)
      have h2 := evalTo_unary (op := .sndW) h1
      have h3 := evalTo_unary (op := .fstW) h2
      simpa [evalWUnOp, wUnOpCost, e2, e1, e0, acc, sliceAcc, s1, s2] using h3
    set e3 := [hasPrev] :: e2
    have hget_ok : EvalTo (.unary .sndW (.unary .sndW (.unary .sndW (.var 4)))) e3 [ok]
        (1 + (acc.length + 1) + (s1.length + 1) + (s2.length + 1)) := by
      have h1 := evalTo_unary (op := .sndW) (evalTo_var 4 e3)
      have h2 := evalTo_unary (op := .sndW) h1
      have h3 := evalTo_unary (op := .sndW) h2
      simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0, acc, sliceAcc, s1, s2] using h3
    set e4 := [ok] :: e3
    set failTail : WProg := .binary .pairW (.var 2)
      (.binary .pairW (.var 6) (.binary .pairW (.var 5) (.const [false])))
    set stepBranch : WProg :=
      .letE (.unary .fstW (.var 3))
        (.letE (.unary .sndW (.var 4))
          (.letE (.unary .fstW (.var 1))
            (.letE (.unary .sndW (.var 2))
              (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 11))
                (.ite (.ite (.var 5) (.binary .shortlexLt (.var 6) (.var 1)) (.const [true]))
                  (.ite (call2 progLenLe (.var 0) (.var 10))
                    (.ite (call2 pS (.var 1) (.var 0))
                      (.binary .pairW (.var 2)
                        (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                      failTail)
                    failTail)
                  failTail)
                failTail))))
    cases ok with
    | false =>
      have hite := evalTo_ite_false
        (t := .ite (.unary .isNil (.var 3))
          (.binary .pairW (.var 3) (.binary .pairW (.var 2) (.binary .pairW (.var 1) (.const [false]))))
          stepBranch)
        (evalTo_var 0 e4) rfl (evalTo_var 5 e4)
      have hstep := evalTo_letE hget_rem (evalTo_letE hget_prev (evalTo_letE hget_hp (evalTo_letE hget_ok hite)))
      rcases ih rem prev hasPrev false hrem_le hprev_le with ⟨r', p', hp', ok', u₂, hu₂, hrest, hr'l, hp'l, hsound, _⟩
      have htl : tally (k + 1) = true :: tally k := rfl
      rw [htl]
      refine ⟨r', p', hp', ok', _, ?_,
        evalLoopTo_cons
          (by simpa [progCheckSliceStep, stepBranch, failTail, e0, e4, e3, e2, e1, acc] using hstep) hrest,
        hr'l, hp'l, (fun hok' => by have := (hsound hok').1; cases this), (fun hf => by cases hf)⟩
      have hdist : (k + 1) * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) =
          k * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) +
          (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) := by
        rw [Nat.succ_mul]
      simp only [acc] at hacc_l
      omega
    | true =>
      cases hrem : rem with
      | nil =>
        have hisNil : EvalTo (.unary .isNil (.var 3)) e4 [true] 2 := by
          simpa [evalWUnOp, wUnOpCost, e4, e3, e2, e1, hrem] using
            evalTo_unary (op := .isNil) (evalTo_var 3 e4)
        have hpf1 := evalTo_pairW (evalTo_var 1 e4) (evalTo_const [false] e4)
        have hpf2 := evalTo_pairW (evalTo_var 2 e4) hpf1
        have hpf3 : EvalTo (.binary .pairW (.var 3)
            (.binary .pairW (.var 2) (.binary .pairW (.var 1) (.const [false])))) e4
            (sliceAcc [] prev hasPrev false)
            (1 + (1 + (1 + 2 + (2 * 1 + 1 + 2)) + (2 * prev.length + 4 + 2)) +
              (0 + (2 * prev.length + 5) + 2)) := by
          simpa [e4, e3, e2, e1, hrem, sliceAcc, pairWord_length] using evalTo_pairW (evalTo_var 3 e4) hpf2
        have hite_nil := evalTo_ite_true (f := stepBranch) hisNil rfl hpf3
        have hite_ok := evalTo_ite_true (f := .var 5) (evalTo_var 0 e4) rfl hite_nil
        have hstep := evalTo_letE hget_rem (evalTo_letE hget_prev (evalTo_letE hget_hp (evalTo_letE hget_ok hite_ok)))
        rcases ih [] prev hasPrev false (by simp) hprev_le
          with ⟨r', p', hp', ok', u₂, hu₂, hrest, hr'l, hp'l, hsound, _⟩
        have htl : tally (k + 1) = true :: tally k := rfl
        rw [htl]
        refine ⟨r', p', hp', ok', _, ?_,
          evalLoopTo_cons (by simpa [progCheckSliceStep, stepBranch, failTail, e0, acc, hrem] using hstep) hrest,
          by simpa [hrem] using hr'l, by simpa [hrem] using hp'l,
          (fun hok' => by have := (hsound hok').1; cases this), ?_⟩
        · have hdist : (k + 1) * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) =
              k * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) +
              (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) := by
            rw [Nat.succ_mul]
          simp only [acc, hrem, List.length_nil] at hacc_l
          omega
        · intro _ L πs hL hπs hrem_eq _ _ _ _
          cases L with
          | nil => simp at hL
          | cons w ws =>
            cases πs with
            | nil => simp at hπs
            | cons π πs' =>
              have := congrArg List.length hrem_eq
              simp [encodeWordList] at this
      | cons b0 bs0 =>
        have hisNil : EvalTo (.unary .isNil (.var 3)) e4 [false] 2 := by
          simpa [evalWUnOp, wUnOpCost, e4, e3, e2, e1, hrem] using
            evalTo_unary (op := .isNil) (evalTo_var 3 e4)
        set entry := fstWord rem
        set rem1 := sndWord rem
        set w0 := fstWord entry
        set pi0 := sndWord entry
        have hent_le : entry.length ≤ rem.length := fstWord_length_le rem
        have hrem1_le : rem1.length ≤ rem.length := sndWord_length_le rem
        have hw0_le : w0.length ≤ rem.length := le_trans (fstWord_length_le entry) hent_le
        have hpi0_le : pi0.length ≤ rem.length := le_trans (sndWord_length_le entry) hent_le
        have hrem1_b : rem1.length ≤ (b0 :: bs0).length := hrem ▸ hrem1_le
        have hw0_b : w0.length ≤ (b0 :: bs0).length := hrem ▸ hw0_le
        have hget_ent := evalTo_fstVar 3 e4 rem (by simp [e4, e3, e2, e1])
        set e5 := entry :: e4
        have hget_rem1 := evalTo_sndVar 4 e5 rem (by simp [e5, e4, e3, e2, e1])
        set e6 := rem1 :: e5
        have hget_w0 := evalTo_fstVar 1 e6 entry (by simp [e6, e5])
        set e7 := w0 :: e6
        have hget_pi0 := evalTo_sndVar 2 e7 entry (by simp [e7, e6, e5])
        set e8 := pi0 :: e7
        set failExpr : WProg :=
          .binary .pairW (.var 2) (.binary .pairW (.var 6) (.binary .pairW (.var 5) (.const [false])))
        have hfailE : EvalTo failExpr e8 (sliceAcc rem1 prev hasPrev false)
            (1 + (1 + (1 + 2 + 5) + (2 * prev.length + 6)) +
              (2 * rem1.length + (2 * prev.length + 5) + 2)) := by
          have hf1 := evalTo_pairW (evalTo_var 5 e8) (evalTo_const [false] e8)
          have hf2 := evalTo_pairW (evalTo_var 6 e8) hf1
          simpa [failExpr, e8, e7, e6, e5, e4, e3, e2, sliceAcc, pairWord_length] using
            evalTo_pairW (evalTo_var 2 e8) hf2
        have htoU : EvalTo (.unary .toUnaryLen (.var 1)) e8 (tally w0.length) (1 + (w0.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e8, e7] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 e8)
        have hchk1 : EvalTo (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 11)) e8
            [tally w0.length == tally n] ((1 + (w0.length + 1)) + 1 + (max w0.length n + 1)) := by
          simpa [evalWBinOp, wBinOpCost, e8, e7, e6, e5, e4, e3, e2, e1, e0, env, tally_length] using
            evalTo_binary (op := .eqWord) htoU (evalTo_var 11 e8)
        have hchk1_iff : (tally w0.length == tally n) = decide (w0.length = n) := by
          by_cases h : w0.length = n
          · simp [h]
          · have hne : tally w0.length ≠ tally n := fun heq => h (tally_injective heq)
            simp [h, beq_false_of_ne hne]
        have wrapStep : ∀ (body : WProg) (res : Word) (ub : Nat),
            body = .ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 11))
              (.ite (.ite (.var 5) (.binary .shortlexLt (.var 6) (.var 1)) (.const [true]))
                (.ite (call2 progLenLe (.var 0) (.var 10))
                  (.ite (call2 pS (.var 1) (.var 0))
                    (.binary .pairW (.var 2)
                      (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                    failExpr)
                  failExpr)
                failExpr)
              failExpr →
            EvalTo body e8 res ub →
            EvalTo (progCheckSliceStep pS) e0 res
              ((1 + (acc.length + 1)) +
                ((1 + (acc.length + 1) + (s1.length + 1)) +
                  ((1 + (acc.length + 1) + (s1.length + 1) + (s2.length + 1)) +
                    ((1 + (acc.length + 1) + (s1.length + 1) + (s2.length + 1)) +
                      (1 + (2 + ((1 + (rem.length + 1)) + ((1 + (rem.length + 1)) +
                        ((1 + (entry.length + 1)) + ((1 + (entry.length + 1)) + ub + 1) + 1) + 1) + 1) +
                        1) + 1) + 1) + 1) + 1) + 1) := by
          intro body res ub hbody hres
          subst hbody
          have h4 := evalTo_letE hget_ent (evalTo_letE hget_rem1 (evalTo_letE hget_w0 (evalTo_letE hget_pi0 hres)))
          have hnil := evalTo_ite_false
            (t := .binary .pairW (.var 3) (.binary .pairW (.var 2) (.binary .pairW (.var 1) (.const [false]))))
            hisNil rfl h4
          have hokI := evalTo_ite_true (f := .var 5) (evalTo_var 0 e4) rfl hnil
          have hall := evalTo_letE hget_rem (evalTo_letE hget_prev (evalTo_letE hget_hp (evalTo_letE hget_ok hokI)))
          simpa [progCheckSliceStep, failExpr] using hall
        have hdist : (k + 1) * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) =
            k * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) +
            (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) := by
          rw [Nat.succ_mul]
        have htl : tally (k + 1) = true :: tally k := rfl
        have finishFail : ∀ {uStep : Nat},
            EvalTo (progCheckSliceStep pS) e0 (sliceAcc rem1 prev hasPrev false) uStep →
            uStep ≤ 80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 190 →
            (∀ (wL : Word) (wsL : List Word) (πL : Word) (πsL : List Word),
              entry = pairWord wL πL → rem1 = encodeWordList (wsL.zipWith pairWord πsL) →
              (wL :: wsL).Pairwise shortlexLt → (∀ w ∈ wL :: wsL, w.length = n) →
              (hasPrev = true → ∀ w ∈ wL :: wsL, shortlexLt prev w) →
              (∀ r < k + 1, ((πL :: πsL).getD r []).length ≤ cw * (n + 1) ^ dw ∧
                ∃ up ≤ cs * (n + 1) ^ ds, EvalTo pS [(wL :: wsL).getD r [], (πL :: πsL).getD r []] [true] up) →
              False) →
            ∃ (rem' prev' : Word) (hasPrev' ok' : Bool) (u : Nat),
              u ≤ (k + 1) * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) ∧
              EvalLoopTo (tally (k + 1)) (progCheckSliceStep pS) env acc
                (sliceAcc rem' prev' hasPrev' ok') u ∧
              rem'.length ≤ (b0 :: bs0).length ∧ prev'.length ≤ max prev.length (b0 :: bs0).length ∧
              (ok' = true →
                true = true ∧ (extractWords (k + 1) (b0 :: bs0)).Pairwise shortlexLt ∧
                (∀ w ∈ extractWords (k + 1) (b0 :: bs0), w.length = n ∧ S w = true) ∧
                (hasPrev = true → ∀ w ∈ extractWords (k + 1) (b0 :: bs0), shortlexLt prev w)) ∧
              (true = true → ∀ (L πs : List Word), L.length = k + 1 → πs.length = k + 1 →
                b0 :: bs0 = encodeWordList (L.zipWith pairWord πs) → L.Pairwise shortlexLt →
                (∀ w ∈ L, w.length = n) → (hasPrev = true → ∀ w ∈ L, shortlexLt prev w) →
                (∀ r < k + 1, (πs.getD r []).length ≤ cw * (n + 1) ^ dw ∧
                  ∃ up ≤ cs * (n + 1) ^ ds, EvalTo pS [L.getD r [], πs.getD r []] [true] up) →
                ok' = true) := by
          intro uStep hstep huStep hbot
          rcases ih rem1 prev hasPrev false (le_trans hrem1_le hrem_le) hprev_le
            with ⟨r', p', hp', ok', u_rest, hu_rest, hrest, hr'l, hp'l, hsound, _⟩
          rw [htl]
          refine ⟨r', p', hp', ok', uStep + u_rest + 1, by omega,
            evalLoopTo_cons (by simpa [e0] using hstep) hrest,
            le_trans hr'l hrem1_b,
            le_trans hp'l (max_le (le_max_left _ _) (le_trans hrem1_b (le_max_right _ _))),
            (fun hok' => by have := (hsound hok').1; cases this), ?_⟩
          intro _ L πs hL hπs hrem_eq hpwL hlenL hordL hverL
          exfalso
          cases L with
          | nil => simp at hL
          | cons wL wsL =>
            cases πs with
            | nil => simp at hπs
            | cons πL πsL =>
              exact hbot wL wsL πL πsL (by simp [entry, hrem, hrem_eq, encodeWordList])
                (by simp [rem1, hrem, hrem_eq, encodeWordList]) hpwL hlenL hordL hverL
        by_cases hlen0 : w0.length = n
        · have hchk2 : ∃ u2 ≤ max prev.length w0.length + 10,
              EvalTo (.ite (.var 5) (.binary .shortlexLt (.var 6) (.var 1)) (.const [true])) e8
                [if hasPrev then shortlexLtBool prev w0 else true] u2 := by
            cases hasPrev with
            | false =>
              have h := evalTo_ite_false (t := .binary .shortlexLt (.var 6) (.var 1))
                (evalTo_var 5 e8) rfl (evalTo_const [true] e8)
              exact ⟨1 + 2 + 1, by omega, by simpa [e8, e7, e6, e5, e4, e3] using h⟩
            | true =>
              have hlt : EvalTo (.binary .shortlexLt (.var 6) (.var 1)) e8 [shortlexLtBool prev w0]
                  (1 + 1 + (max prev.length w0.length + 1)) := by
                simpa [evalWBinOp, wBinOpCost, e8, e7, e6, e5, e4, e3, e2] using
                  evalTo_binary (op := .shortlexLt) (evalTo_var 6 e8) (evalTo_var 1 e8)
              have h := evalTo_ite_true (f := .const [true]) (evalTo_var 5 e8) rfl hlt
              exact ⟨1 + (1 + 1 + (max prev.length w0.length + 1)) + 1, by omega,
                by simpa [e8, e7, e6, e5, e4, e3] using h⟩
          rcases hchk2 with ⟨u2, hu2, he2⟩
          have hmax1 : max w0.length n ≤ witness.length + n := by omega
          have hmax2 : max prev.length w0.length ≤ witness.length := by omega
          by_cases hord0 : (if hasPrev then shortlexLtBool prev w0 else true) = true
          · have hchk3 := evalTo_call2 (evalTo_var 0 e8) (evalTo_var 10 e8)
              (evalTo_progLenLe_exact pi0 capW)
            by_cases hpiLen : pi0.length ≤ cw * (n + 1) ^ dw
            · have hpi_w0 : pi0.length ≤ cw * (w0.length + 1) ^ dw := by rwa [hlen0]
              rcases htot w0 pi0 hpi_w0 with ⟨bS, uS, huS, heS⟩
              have huS_n : uS ≤ cs * (n + 1) ^ ds := by rwa [hlen0] at huS
              have hcallS := evalTo_call2 (evalTo_var 1 e8) (evalTo_var 0 e8) heS
              cases bS with
              | true =>
                have hokP1 := evalTo_pairW (evalTo_const [true] e8) (evalTo_const [true] e8)
                have hokP2 := evalTo_pairW (evalTo_var 1 e8) hokP1
                have hokP3 : EvalTo (.binary .pairW (.var 2)
                    (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true])))) e8
                    (sliceAcc rem1 w0 true true)
                    (1 + (1 + (2 + 2 + 5) + (2 * w0.length + 6)) + (2 * rem1.length + (2 * w0.length + 5) + 2)) := by
                  simpa [e8, e7, e6, sliceAcc, pairWord_length] using evalTo_pairW (evalTo_var 2 e8) hokP2
                have hi4 := evalTo_ite_true (f := failExpr) hcallS rfl hokP3
                have hi3 := evalTo_ite_true (f := failExpr)
                  (by simpa [e8, e7, e6, e5, e4, e3, e2, e1, e0, env] using hchk3)
                  (by simp [hcap_l, hpiLen]) hi4
                have hi2 := evalTo_ite_true (f := failExpr) he2 (by simp [hord0]) hi3
                have hi1 := evalTo_ite_true (f := failExpr) hchk1 (by simp [hlen0]) hi2
                have hstep := wrapStep _ _ _ rfl hi1
                rcases ih rem1 w0 true true (le_trans hrem1_le hrem_le) (le_trans hw0_le hrem_le)
                  with ⟨r', p', hp', ok', u_rest, hu_rest, hrest, hr'l, hp'l, hsound, hcomp⟩
                rw [htl]
                refine ⟨r', p', hp', ok', _, ?_, evalLoopTo_cons hstep hrest,
                  le_trans hr'l hrem1_b,
                  le_trans hp'l (max_le (le_trans hw0_b (le_max_right _ _))
                    (le_trans hrem1_b (le_max_right _ _))), ?_, ?_⟩
                · have he8_0 : e8.getD 0 [] = pi0 := rfl
                  have he8_1 : e8.getD 1 [] = w0 := rfl
                  simp only [hcap_l, he8_0, he8_1]
                  omega
                · intro hok'
                  rcases hsound hok' with ⟨_, hpw_tl, hmem_tl, hlt_tl⟩
                  have hSw0 : S w0 = true := (hiff w0).mpr ⟨pi0, hpi_w0, uS, huS, heS⟩
                  have hrem1_eq : sndWord (b0 :: bs0) = rem1 := by simp [rem1, hrem]
                  have hw0_eq_b : fstWord (fstWord (b0 :: bs0)) = w0 := by simp [w0, entry, hrem]
                  refine ⟨rfl, ?_, ?_, ?_⟩
                  · simp only [extractWords, hrem1_eq, hw0_eq_b, List.pairwise_cons]
                    exact ⟨fun u hu => hlt_tl rfl u hu, hpw_tl⟩
                  · intro u hu
                    simp only [extractWords, hrem1_eq, hw0_eq_b, List.mem_cons] at hu
                    rcases hu with rfl | hu'
                    · exact ⟨hlen0, hSw0⟩
                    · exact hmem_tl u hu'
                  · intro hhp u hu
                    have hprev_lt_w0 : shortlexLt prev w0 := by simpa [hhp] using hord0
                    simp only [extractWords, hrem1_eq, hw0_eq_b, List.mem_cons] at hu
                    rcases hu with rfl | hu'
                    · exact hprev_lt_w0
                    · exact Nat.lt_trans hprev_lt_w0 (hlt_tl rfl u hu')
                · intro _ L πs hL hπs hrem_eq hpwL hlenL hordL hverL
                  cases L with
                  | nil => simp at hL
                  | cons wL wsL =>
                    cases πs with
                    | nil => simp at hπs
                    | cons πL πsL =>
                      have heq_ent : entry = pairWord wL πL := by
                        simp [entry, hrem, hrem_eq, encodeWordList]
                      have heq_rem1 : rem1 = encodeWordList (wsL.zipWith pairWord πsL) := by
                        simp [rem1, hrem, hrem_eq, encodeWordList]
                      have hw0_eq : w0 = wL := by simp [w0, heq_ent]
                      rw [List.pairwise_cons] at hpwL
                      apply hcomp rfl wsL πsL (by simpa using hL) (by simpa using hπs) heq_rem1
                        hpwL.2 (fun u hu => hlenL u (List.mem_cons.mpr (Or.inr hu)))
                        (fun _ u hu => hw0_eq ▸ hpwL.1 u hu)
                      intro r hr
                      simpa using hverL (r + 1) (by omega)
              | false =>
                have hi4 := evalTo_ite_false
                  (t := .binary .pairW (.var 2)
                    (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                  hcallS rfl hfailE
                have hi3 := evalTo_ite_true (f := failExpr)
                  (by simpa [e8, e7, e6, e5, e4, e3, e2, e1, e0, env] using hchk3)
                  (by simp [hcap_l, hpiLen]) hi4
                have hi2 := evalTo_ite_true (f := failExpr) he2 (by simp [hord0]) hi3
                have hi1 := evalTo_ite_true (f := failExpr) hchk1 (by simp [hlen0]) hi2
                have hstep := wrapStep _ _ _ rfl hi1
                refine finishFail hstep (by
                  have he8_0 : e8.getD 0 [] = pi0 := rfl
                  have he8_1 : e8.getD 1 [] = w0 := rfl
                  simp only [hcap_l, he8_0, he8_1]; omega) (fun wL _ πL _ heq_ent _ _ _ _ hverL => by
                  have hw0_eq : w0 = wL := by simp [w0, heq_ent]
                  have hpi0_eq : pi0 = πL := by simp [pi0, heq_ent]
                  rcases (hverL 0 (by omega)).2 with ⟨up, _, heT⟩
                  simp only [List.getD_cons_zero] at heT
                  rw [← hw0_eq, ← hpi0_eq] at heT
                  have ⟨hval, _⟩ := evalW_deterministic (heS uS le_rfl) (heT up le_rfl)
                  cases hval)
            · have hi3 := evalTo_ite_false
                (t := .ite (call2 pS (.var 1) (.var 0))
                  (.binary .pairW (.var 2)
                    (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                  failExpr)
                (by simpa [e8, e7, e6, e5, e4, e3, e2, e1, e0, env] using hchk3)
                (by simp [hcap_l, hpiLen]) hfailE
              have hi2 := evalTo_ite_true (f := failExpr) he2 (by simp [hord0]) hi3
              have hi1 := evalTo_ite_true (f := failExpr) hchk1 (by simp [hlen0]) hi2
              have hstep := wrapStep _ _ _ rfl hi1
              refine finishFail hstep (by simp only [hcap_l]; omega) (fun wL _ πL _ heq_ent _ _ _ _ hverL => by
                have hpi0_eq : pi0 = πL := by simp [pi0, heq_ent]
                have hlen_ok := (hverL 0 (by omega)).1
                simp only [List.getD_cons_zero] at hlen_ok
                exact hpiLen (hpi0_eq ▸ hlen_ok))
          · have hi2 := evalTo_ite_false
              (t := .ite (call2 progLenLe (.var 0) (.var 10))
                (.ite (call2 pS (.var 1) (.var 0))
                  (.binary .pairW (.var 2)
                    (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                  failExpr)
                failExpr)
              he2 (by cases h : (if hasPrev then shortlexLtBool prev w0 else true) <;> simp [h] at hord0 ⊢)
              hfailE
            have hi1 := evalTo_ite_true (f := failExpr) hchk1 (by simp [hlen0]) hi2
            have hstep := wrapStep _ _ _ rfl hi1
            refine finishFail hstep (by omega) (fun wL _ πL _ heq_ent _ _ _ hordL _ => by
              have hw0_eq : w0 = wL := by simp [w0, heq_ent]
              cases hasPrev with
              | false => simp at hord0
              | true =>
                have hlt := hordL rfl wL (List.mem_cons.mpr (Or.inl rfl))
                rw [← hw0_eq] at hlt
                exact hord0 (by simpa using hlt))
        · have hi1 := evalTo_ite_false
            (t := .ite (.ite (.var 5) (.binary .shortlexLt (.var 6) (.var 1)) (.const [true]))
              (.ite (call2 progLenLe (.var 0) (.var 10))
                (.ite (call2 pS (.var 1) (.var 0))
                  (.binary .pairW (.var 2)
                    (.binary .pairW (.var 1) (.binary .pairW (.const [true]) (.const [true]))))
                  failExpr)
                failExpr)
              failExpr)
            hchk1 (by simp [hchk1_iff, hlen0]) hfailE
          have hstep := wrapStep _ _ _ rfl hi1
          have hmax1 : max w0.length n ≤ witness.length + n := by omega
          refine finishFail hstep (by omega) (fun wL _ πL _ heq_ent _ _ hlenL _ _ => by
            have hw0_eq : w0 = wL := by simp [w0, heq_ent]
            exact hlen0 (hw0_eq ▸ hlenL wL (List.mem_cons.mpr (Or.inl rfl))))

/-- Helper: extract a list of accepting witnesses `πs` matching every word in `L`. -/
theorem exists_witness_list {S : Lang} {cw dw cs ds : Nat} {pS : WProg}
    (hiff : ∀ x : Word, S x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ dw ∧
        ∃ u ≤ cs * (x.length + 1) ^ ds, EvalTo pS [x, w] [true] u)
    {n c : Nat} {L : List Word} (hL : ValidSliceSubset S n c L) :
    ∃ πs : List Word, πs.length = c ∧
      (∀ π ∈ πs, π.length ≤ cw * (n + 1) ^ dw) ∧
      (∀ r < c, (πs.getD r []).length ≤ cw * (n + 1) ^ dw ∧
        ∃ up ≤ cs * (n + 1) ^ ds, EvalTo pS [L.getD r [], πs.getD r []] [true] up) := by
  have aux : ∀ xs : List Word, (∀ w ∈ xs, w.length = n ∧ S w = true) →
      ∃ πs : List Word, πs.length = xs.length ∧
        (∀ π ∈ πs, π.length ≤ cw * (n + 1) ^ dw) ∧
        (∀ r < xs.length, (πs.getD r []).length ≤ cw * (n + 1) ^ dw ∧
          ∃ up ≤ cs * (n + 1) ^ ds, EvalTo pS [xs.getD r [], πs.getD r []] [true] up) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl, by simp, fun r hr => by simp at hr⟩
    | cons a as ih =>
      intro hmem
      have ⟨hlen_a, hSa⟩ := hmem a (List.mem_cons.mpr (Or.inl rfl))
      rcases (hiff a).mp hSa with ⟨π, hπl, up, hup, hep⟩
      rw [hlen_a] at hπl hup
      rcases ih (fun u hu => hmem u (List.mem_cons.mpr (Or.inr hu))) with ⟨πs, hlen, hall, hget⟩
      refine ⟨π :: πs, by simp [hlen], ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hπl
        · exact hall x hx'
      · intro r hr
        cases r with
        | zero => exact ⟨hπl, up, hup, hep⟩
        | succ r => simpa using hget r (by simp at hr; omega)
  rcases aux L hL.2.2 with ⟨πs, hlen, hall, hget⟩
  rw [hL.1] at hlen hget
  exact ⟨πs, hlen, hall, hget⟩

/-- Unified evaluation specification for `progCheckSlice pS cw dw` on
`[pairWord (tally n) (tally c), witness]`. -/
theorem evalTo_progCheckSlice {S : Lang} {cw dw cs ds : Nat} {pS : WProg}
    (htot : ∀ x w : Word, w.length ≤ cw * (x.length + 1) ^ dw →
      ∃ (b : Bool) (u : Nat), u ≤ cs * (x.length + 1) ^ ds ∧ EvalTo pS [x, w] [b] u)
    (hiff : ∀ x : Word, S x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ dw ∧
        ∃ u ≤ cs * (x.length + 1) ^ ds, EvalTo pS [x, w] [true] u) :
    ∃ Cp : Nat, ∀ (n c : Nat) (witness : Word),
      ∃ (ok' : Bool) (u : Nat),
        u ≤ Cp * (n + 1) ^ (dw + 3) +
            (c + 1) * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds +
              20 * n + 200) + 15 * witness.length + 20 * (n + c) + 80 ∧
        EvalTo (progCheckSlice pS cw dw) [pairWord (tally n) (tally c), witness] [ok'] u ∧
        (ok' = true → ValidSliceSubset S n c (extractWords c witness)) ∧
        (∀ (L πs : List Word), ValidSliceSubset S n c L → πs.length = c →
          witness = encodeWordList (L.zipWith pairWord πs) →
          (∀ r < c, (πs.getD r []).length ≤ cw * (n + 1) ^ dw ∧
            ∃ up ≤ cs * (n + 1) ^ ds, EvalTo pS [L.getD r [], πs.getD r []] [true] up) →
          ok' = true) := by
  rcases evalTo_progPolyUnary cw dw with ⟨Cp, hCp⟩
  refine ⟨Cp, fun n c witness => ?_⟩
  set params := pairWord (tally n) (tally c)
  have hparams_l : params.length = 2 * n + c + 1 := by simp [params, pairWord_length]
  have htC : EvalTo (.unary .sndW (.var 0)) [params, witness] (tally c) (1 + (params.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, params] using evalTo_unary (op := .sndW) (evalTo_var 0 [params, witness])
  have htN : EvalTo (.unary .fstW (.var 1)) [tally c, params, witness] (tally n)
      (1 + (params.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, params] using
      evalTo_unary (op := .fstW) (evalTo_var 1 [tally c, params, witness])
  rcases hCp n with ⟨uCp, huCp, heCp⟩
  have hcapE := evalTo_call1 (evalTo_var 0 [tally n, tally c, params, witness]) heCp
  set capW := tally (cw * (n + 1) ^ dw)
  set env := [capW, tally n, tally c, params, witness]
  have hinit1 : EvalTo (.binary .pairW (.const [false]) (.const [true])) env
      (pairWord [false] [true]) (2 + 2 + 5) := by
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_const [false] env) (evalTo_const [true] env)
  have hinit2 : EvalTo (.binary .pairW (.const []) (.binary .pairW (.const [false]) (.const [true]))) env
      (pairWord [] (pairWord [false] [true])) (1 + (2 + 2 + 5) + 6) := by
    simpa [evalWBinOp, wBinOpCost, pairWord_length] using
      evalTo_binary (op := .pairW) (evalTo_const [] env) hinit1
  have hinit3 : EvalTo (.binary .pairW (.var 4)
      (.binary .pairW (.const []) (.binary .pairW (.const [false]) (.const [true])))) env
      (sliceAcc witness [] false true)
      (1 + (1 + (2 + 2 + 5) + 6) + (2 * witness.length + 5 + 2)) := by
    simpa [evalWBinOp, wBinOpCost, env, sliceAcc, pairWord_length] using
      evalTo_binary (op := .pairW) (evalTo_var 4 env) hinit2
  rcases evalLoop_progCheckSliceStep htot hiff n c witness c witness [] false true le_rfl (by simp)
    with ⟨r', p', hp', ok', uL, huL, hlp, hr'l, hp'l, hsound, hcomp⟩
  have hloopE := evalTo_loopBits (evalTo_var 2 env) hinit3 (by simpa [env] using hlp)
  have hsnd1 := evalTo_unary (op := .sndW) hloopE
  have hsnd2 := evalTo_unary (op := .sndW) hsnd1
  have hsnd3 := evalTo_unary (op := .sndW) hsnd2
  have hfull := evalTo_letE htC (evalTo_letE htN (evalTo_letE hcapE hsnd3))
  have hr'w : r'.length ≤ witness.length := hr'l
  have hp'w : p'.length ≤ witness.length := by simpa using hp'l
  have hout_l1 : (sliceAcc r' p' hp' ok').length = 2 * r'.length + 2 * p'.length + 6 :=
    sliceAcc_length _ _ _ _
  have hout_l2 : (pairWord p' (pairWord [hp'] [ok'])).length = 2 * p'.length + 5 := by
    simp [pairWord_length]
  have hout_l3 : (pairWord [hp'] [ok']).length = 4 := by simp [pairWord_length]
  refine ⟨ok', _, ?_,
    by simpa [progCheckSlice, evalWUnOp, wUnOpCost, sliceAcc] using hfull,
    fun hok' => let ⟨_, hpw, hmem, _⟩ := hsound hok'; ⟨extractWords_length c witness, hpw, hmem⟩, ?_⟩
  · have hmul : (c + 1) * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) =
        c * (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) +
        (80 * witness.length + 15 * (cw * (n + 1) ^ dw) + cs * (n + 1) ^ ds + 20 * n + 200) := by ring
    omega
  · intro L πs hL hπlen hw_eq hπget
    exact hcomp rfl L πs hL.1 hπlen hw_eq hL.2.1 (fun u hu => (hL.2.2 u hu).1) (by simp) hπget

/-- Helper: length upper bound on the encoded witness list `encodeWordList (L.zipWith pairWord πs)`. -/
theorem witnessList_length_le {L πs : List Word} {n c W : Nat}
    (hL : L.length = c) (hπ : πs.length = c)
    (hLn : ∀ w ∈ L, w.length = n) (hπW : ∀ π ∈ πs, π.length ≤ W) :
    (encodeWordList (L.zipWith pairWord πs)).length ≤ c * (4 * n + 2 * W + 3) := by
  induction c generalizing L πs with
  | zero =>
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hL0; simp [encodeWordList]
  | succ c ih =>
    cases L with
    | nil => simp at hL
    | cons w ws =>
      cases πs with
      | nil => simp at hπ
      | cons π πs' =>
        simp only [List.zipWith_cons_cons, encodeWordList, pairWord_length]
        have hw : w.length = n := hLn w (List.mem_cons.mpr (Or.inl rfl))
        have hπl : π.length ≤ W := hπW π (List.mem_cons.mpr (Or.inl rfl))
        have hrest := ih (by simpa using hL) (by simpa using hπ)
          (fun u hu => hLn u (List.mem_cons.mpr (Or.inr hu)))
          (fun p hp => hπW p (List.mem_cons.mpr (Or.inr hp)))
        have hmul : (c + 1) * (4 * n + 2 * W + 3) = c * (4 * n + 2 * W + 3) + (4 * n + 2 * W + 3) := by ring
        omega

/-- Extracting `c` words from `encodeWordList (L.zipWith pairWord πs)` recovers `L` verbatim. -/
theorem extractWords_zipWith {L πs : List Word} {c : Nat} (hL : L.length = c) (hπ : πs.length = c) :
    extractWords c (encodeWordList (L.zipWith pairWord πs)) = L := by
  induction c generalizing L πs with
  | zero =>
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hL0; rfl
  | succ c ih =>
    cases L with
    | nil => simp at hL
    | cons w ws =>
      cases πs with
      | nil => simp at hπ
      | cons π πs' =>
        simp only [List.zipWith_cons_cons, encodeWordList, extractWords, fstWord_pairWord,
          sndWord_pairWord]
        congr 1
        exact ih (by simpa using hL) (by simpa using hπ)

/-- **Hartmanis–Yesha Census Tally Membership:** For EVERY `S ∈ InNP`, `tallyCountLang S ∈ InNP`. -/
theorem tallyCountLang_inNP {S : Lang} (hS : InNP S) : InNP (tallyCountLang S) := by
  rcases hS with ⟨cw, dw, cs, ds, pS, htot, hiff⟩
  rcases evalTo_progCheckSlice htot hiff with ⟨Cp, hChk⟩
  let vProg : WProg :=
    .ite (.unary .isTally (.var 0))
      (call2 (progCheckSlice pS cw dw) (call1 progDec2 (.var 0)) (.var 1))
      (.const [false])
  set Wc := 2 * cw + 10
  set Wd := dw + 2
  set Tc := Cp + 120 * Wc + 20 * cw + cs + 500
  set Td := max (dw + 3) (max ds (Wd + 1)) + 2
  have hrun : ∀ (y witness : Word), witness.length ≤ Wc * (y.length + 1) ^ Wd →
      ∃ (b : Bool) (u : Nat), u ≤ Tc * (y.length + 1) ^ Td ∧
        EvalTo vProg [y, witness] [b] u ∧
        (b = true → isTallyWord y = true ∧
          ValidSliceSubset S (dec2 y.length).1 (dec2 y.length).2
            (extractWords (dec2 y.length).2 witness)) ∧
        (isTallyWord y = true →
          ∀ (L πs : List Word),
            ValidSliceSubset S (dec2 y.length).1 (dec2 y.length).2 L →
            πs.length = (dec2 y.length).2 →
            witness = encodeWordList (L.zipWith pairWord πs) →
            (∀ r (hr : r < (dec2 y.length).2),
              (πs.getD r []).length ≤ cw * ((dec2 y.length).1 + 1) ^ dw ∧
              ∃ up ≤ cs * ((dec2 y.length).1 + 1) ^ ds,
                EvalTo pS [L.getD r [], πs.getD r []] [true] up) →
            b = true) := by
    intro y witness hw
    set M := (y.length + 1) ^ Td
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hM_lin : y.length + 1 ≤ M := Nat.le_self_pow (by omega) _
    have hM_sq : (y.length + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_dw3 : (y.length + 1) ^ (dw + 3) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_dw1 : (y.length + 1) ^ (dw + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_ds1 : (y.length + 1) ^ (ds + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_wd1 : (y.length + 1) ^ (Wd + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_wd : (y.length + 1) ^ Wd ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hdist : Tc * M = Cp * M + 120 * (Wc * M) + 20 * (cw * M) + cs * M + 500 * M := by
      simp only [Tc, Nat.add_mul, Nat.mul_assoc]
    have hisT : EvalTo (.unary .isTally (.var 0)) [y, witness] [isTallyWord y] (1 + (y.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, witness])
    cases hty : isTallyWord y with
    | false =>
      have hite := evalTo_ite_false
        (t := call2 (progCheckSlice pS cw dw) (call1 progDec2 (.var 0)) (.var 1))
        hisT (by simp [hty]) (evalTo_const [false] [y, witness])
      refine ⟨false, _, ?_, hite, by simp, by simp⟩
      simp only [List.length_singleton]; omega
    | true =>
      set n := (dec2 y.length).1
      set c := (dec2 y.length).2
      have hn_le : n ≤ y.length := dec2_fst_le y.length
      have hc_le : c ≤ y.length := dec2_snd_le y.length
      rcases evalTo_progDec2 y with ⟨uDec, huDec, heDec⟩
      have hdecC := evalTo_call1 (evalTo_var 0 [y, witness]) heDec
      rcases hChk n c witness with ⟨ok', uChk, huChk, heChk, hsound, hcomp⟩
      have hcall := evalTo_call2 hdecC (evalTo_var 1 [y, witness]) heChk
      have hite := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hcall
      refine ⟨ok', _, ?_, hite, fun hok' => ⟨rfl, hsound hok'⟩, fun _ => hcomp⟩
      have hnw : (n + 1) ^ (dw + 3) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM_dw3
      have hcp_b : Cp * (n + 1) ^ (dw + 3) ≤ Cp * M := Nat.mul_le_mul_left Cp hnw
      have hcw_b : (c + 1) * (cw * (n + 1) ^ dw) ≤ cw * M :=
        le_trans (mul_succ_pow_le c n (y.length + 1) cw dw (by omega) (by omega))
          (Nat.mul_le_mul_left cw hM_dw1)
      have hcs_b : (c + 1) * (cs * (n + 1) ^ ds) ≤ cs * M :=
        le_trans (mul_succ_pow_le c n (y.length + 1) cs ds (by omega) (by omega))
          (Nat.mul_le_mul_left cs hM_ds1)
      have hcw_w : (c + 1) * witness.length ≤ Wc * M :=
        le_trans (succ_mul_witness_le (by omega) hw) (Nat.mul_le_mul_left Wc hM_wd1)
      have hcn_b : (c + 1) * n ≤ M := by
        calc (c + 1) * n ≤ (y.length + 1) * (y.length + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (y.length + 1) ^ 2 := (Nat.pow_two _).symm
          _ ≤ M := hM_sq
      have hw_M : witness.length ≤ Wc * M := le_trans hw (Nat.mul_le_mul_left Wc hM_wd)
      have hmul_expand := checkSlice_step_mul_distrib c witness.length (cw * (n + 1) ^ dw) (cs * (n + 1) ^ ds) n
      simp only [pairWord_length, tally_length, List.getD_cons_zero, List.getD_cons_succ]
      omega
  refine ⟨Wc, Wd, Tc, Td, vProg, ?_, ?_⟩
  · intro y witness hw
    rcases hrun y witness hw with ⟨b, u, hu, he, _, _⟩
    exact ⟨b, u, hu, he⟩
  · intro y
    constructor
    · intro hTy
      simp only [tallyCountLang, Bool.and_eq_true, decide_eq_true_eq] at hTy
      rcases hTy with ⟨hty, hle⟩
      rcases (exists_validSliceSubset_iff S (dec2 y.length).1 (dec2 y.length).2).mpr hle with ⟨L, hL⟩
      rcases exists_witness_list hiff hL with ⟨πs, hπlen, hπall, hπget⟩
      set wList := encodeWordList (L.zipWith pairWord πs)
      have hw_le : wList.length ≤ Wc * (y.length + 1) ^ Wd :=
        le_trans (witnessList_length_le hL.1 hπlen (fun w hw => (hL.2.2 w hw).1) hπall)
          (witness_bound_le _ _ cw dw y.length (dec2_fst_le y.length) (dec2_snd_le y.length))
      rcases hrun y wList hw_le with ⟨b, u, hu, he, _, hcomp⟩
      have hb : b = true := hcomp hty L πs hL hπlen rfl hπget
      subst hb
      exact ⟨wList, hw_le, u, hu, he⟩
    · rintro ⟨witness, hw, u, _, hev⟩
      rcases hrun y witness hw with ⟨b, u', _, he', hsound, _⟩
      have ⟨hval, _⟩ := evalW_deterministic (hev u le_rfl) (he' u' le_rfl)
      injection hval with hb
      rcases hsound hb.symm with ⟨hty, hvalL⟩
      simp only [tallyCountLang, hty, Bool.true_and, decide_eq_true_eq]
      exact (exists_validSliceSubset_iff S (dec2 y.length).1 (dec2 y.length).2).mp ⟨_, hvalL⟩

/-- **Hartmanis–Yesha Bit-Extraction Tally Membership:** For EVERY `S ∈ InNP`,
`tallyBitLang S ∈ InNP`. -/
theorem tallyBitLang_inNP {S : Lang} (hS : InNP S) : InNP (tallyBitLang S) := by
  rcases hS with ⟨cw, dw, cs, ds, pS, htot, hiff⟩
  rcases evalTo_progCheckSlice htot hiff with ⟨Cp, hChk⟩
  let bodyProg : WProg :=
    .letE (call1 progDec4 (.var 0))
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .sndW (.var 1))
          (.ite (call2 progLenLe (.unary (.consBit true) (.unary .fstW (.var 0)))
                  (.unary .sndW (.var 1)))
            (.ite (call2 progLenLe (.unary (.consBit true) (.unary .sndW (.var 0)))
                    (.unary .fstW (.var 1)))
              (.ite (call2 (progCheckSlice pS cw dw) (.var 1) (.var 4))
                (call2 progNthEntryBit (.var 4) (.var 0))
                (.const [false]))
              (.const [false]))
            (.const [false]))))
  let vProg : WProg := .ite (.unary .isTally (.var 0)) bodyProg (.const [false])
  set Wc := 2 * cw + 10
  set Wd := dw + 2
  set Tc := Cp + 150 * Wc + 20 * cw + cs + 900
  set Td := max (dw + 3) (max ds (Wd + 1)) + 2
  have hrun : ∀ (y witness : Word), witness.length ≤ Wc * (y.length + 1) ^ Wd →
      let q := dec4 y.length
      ∃ (b : Bool) (u : Nat), u ≤ Tc * (y.length + 1) ^ Td ∧
        EvalTo vProg [y, witness] [b] u ∧
        (b = true → isTallyWord y = true ∧ q.2.1 < q.1.2 ∧ q.2.2 < q.1.1 ∧
          ValidSliceSubset S q.1.1 q.1.2 (extractWords q.1.2 witness) ∧
          ((extractWords q.1.2 witness).getD q.2.1 []).getD q.2.2 false = true) ∧
        (isTallyWord y = true → q.2.1 < q.1.2 → q.2.2 < q.1.1 →
          ∀ (L πs : List Word),
            ValidSliceSubset S q.1.1 q.1.2 L →
            πs.length = q.1.2 →
            witness = encodeWordList (L.zipWith pairWord πs) →
            (L.getD q.2.1 []).getD q.2.2 false = true →
            (∀ r (hr : r < q.1.2),
              (πs.getD r []).length ≤ cw * (q.1.1 + 1) ^ dw ∧
              ∃ up ≤ cs * (q.1.1 + 1) ^ ds,
                EvalTo pS [L.getD r [], πs.getD r []] [true] up) →
            b = true) := by
    intro y witness hw
    set q := dec4 y.length
    set n := q.1.1
    set c := q.1.2
    set i := q.2.1
    set j := q.2.2
    set M := (y.length + 1) ^ Td
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hM_lin : y.length + 1 ≤ M := Nat.le_self_pow (by omega) _
    have hM_sq : (y.length + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_dw3 : (y.length + 1) ^ (dw + 3) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_dw1 : (y.length + 1) ^ (dw + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_ds1 : (y.length + 1) ^ (ds + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_wd1 : (y.length + 1) ^ (Wd + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_wd : (y.length + 1) ^ Wd ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hdist : Tc * M = Cp * M + 150 * (Wc * M) + 20 * (cw * M) + cs * M + 900 * M := by
      simp only [Tc, Nat.add_mul, Nat.mul_assoc]
    have hn_le : n ≤ y.length := le_trans (dec2_fst_le _) (dec2_fst_le _)
    have hc_le : c ≤ y.length := le_trans (dec2_snd_le _) (dec2_fst_le _)
    have hi_le : i ≤ y.length := le_trans (dec2_fst_le _) (dec2_snd_le _)
    have hj_le : j ≤ y.length := le_trans (dec2_snd_le _) (dec2_snd_le _)
    have hisT : EvalTo (.unary .isTally (.var 0)) [y, witness] [isTallyWord y] (1 + (y.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, witness])
    cases hty : isTallyWord y with
    | false =>
      have hite := evalTo_ite_false (t := bodyProg) hisT (by simp [hty]) (evalTo_const [false] [y, witness])
      refine ⟨false, _, ?_, hite, by simp, by simp⟩
      simp only [List.length_singleton]; omega
    | true =>
      rcases evalTo_progDec4 y with ⟨uD4, huD4, heD4⟩
      have hdec4C := evalTo_call1 (evalTo_var 0 [y, witness]) heD4
      set p1 := pairWord (tally n) (tally c)
      set p2 := pairWord (tally i) (tally j)
      set pAll := pairWord p1 p2
      have hp1_l : p1.length = 2 * n + c + 1 := by simp [p1, pairWord_length]
      have hp2_l : p2.length = 2 * i + j + 1 := by simp [p2, pairWord_length]
      have hpAll_l : pAll.length = 2 * p1.length + p2.length + 1 := by simp [pAll, pairWord_length]
      have hget1 : EvalTo (.unary .fstW (.var 0)) [pAll, y, witness] p1 (1 + (pAll.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, pAll] using evalTo_unary (op := .fstW) (evalTo_var 0 [pAll, y, witness])
      have hget2 : EvalTo (.unary .sndW (.var 1)) [p1, pAll, y, witness] p2 (1 + (pAll.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, pAll] using evalTo_unary (op := .sndW) (evalTo_var 1 [p1, pAll, y, witness])
      set e3 := [p2, p1, pAll, y, witness]
      have hti1 : EvalTo (.unary (.consBit true) (.unary .fstW (.var 0))) e3 (tally (i + 1))
          (1 + (p2.length + 1) + 1) := by
        have h1 : EvalTo (.unary .fstW (.var 0)) e3 (tally i) (1 + (p2.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, p2] using evalTo_unary (op := .fstW) (evalTo_var 0 e3)
        have htl : true :: tally i = tally (i + 1) := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) h1
      have htc : EvalTo (.unary .sndW (.var 1)) e3 (tally c) (1 + (p1.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e3, p1] using evalTo_unary (op := .sndW) (evalTo_var 1 e3)
      have hchkI := evalTo_call2 hti1 htc (evalTo_progLenLe_exact (tally (i + 1)) (tally c))
      have htj1 : EvalTo (.unary (.consBit true) (.unary .sndW (.var 0))) e3 (tally (j + 1))
          (1 + (p2.length + 1) + 1) := by
        have h1 : EvalTo (.unary .sndW (.var 0)) e3 (tally j) (1 + (p2.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, p2] using evalTo_unary (op := .sndW) (evalTo_var 0 e3)
        have htl : true :: tally j = tally (j + 1) := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) h1
      have htn : EvalTo (.unary .fstW (.var 1)) e3 (tally n) (1 + (p1.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e3, p1] using evalTo_unary (op := .fstW) (evalTo_var 1 e3)
      have hchkJ := evalTo_call2 htj1 htn (evalTo_progLenLe_exact (tally (j + 1)) (tally n))
      have hw_M : witness.length ≤ Wc * M := le_trans hw (Nat.mul_le_mul_left Wc hM_wd)
      let wrapOut := fun {b : Bool} {ub : Nat}
          (hib : EvalTo (.ite (call2 progLenLe (.unary (.consBit true) (.unary .fstW (.var 0)))
                  (.unary .sndW (.var 1)))
                (.ite (call2 progLenLe (.unary (.consBit true) (.unary .sndW (.var 0)))
                        (.unary .fstW (.var 1)))
                  (.ite (call2 (progCheckSlice pS cw dw) (.var 1) (.var 4))
                    (call2 progNthEntryBit (.var 4) (.var 0)) (.const [false]))
                  (.const [false]))
                (.const [false])) e3 [b] ub) =>
        evalTo_ite_true (f := .const [false]) hisT (by simp [hty])
          (evalTo_letE hdec4C (evalTo_letE hget1 (evalTo_letE hget2 hib)))
      by_cases hic : i < c
      · by_cases hjn : j < n
        · rcases hChk n c witness with ⟨ok', uChk, huChk, heChk, hsound, hcomp⟩
          have hcallChk := evalTo_call2 (evalTo_var 1 e3) (evalTo_var 4 e3) heChk
          have hnw : (n + 1) ^ (dw + 3) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM_dw3
          have hcp_b : Cp * (n + 1) ^ (dw + 3) ≤ Cp * M := Nat.mul_le_mul_left Cp hnw
          have hcw_b : (c + 1) * (cw * (n + 1) ^ dw) ≤ cw * M :=
            le_trans (mul_succ_pow_le c n (y.length + 1) cw dw (by omega) (by omega))
              (Nat.mul_le_mul_left cw hM_dw1)
          have hcs_b : (c + 1) * (cs * (n + 1) ^ ds) ≤ cs * M :=
            le_trans (mul_succ_pow_le c n (y.length + 1) cs ds (by omega) (by omega))
              (Nat.mul_le_mul_left cs hM_ds1)
          have hcw_w : (c + 1) * witness.length ≤ Wc * M :=
            le_trans (succ_mul_witness_le (by omega) hw) (Nat.mul_le_mul_left Wc hM_wd1)
          have hiw_w : (i + 1) * witness.length ≤ Wc * M :=
            le_trans (succ_mul_witness_le (by omega) hw) (Nat.mul_le_mul_left Wc hM_wd1)
          have hcn_b : (c + 1) * n ≤ M := by
            calc (c + 1) * n ≤ (y.length + 1) * (y.length + 1) := Nat.mul_le_mul (by omega) (by omega)
              _ = (y.length + 1) ^ 2 := (Nat.pow_two _).symm
              _ ≤ M := hM_sq
          have hmul_expand := checkSlice_step_mul_distrib c witness.length (cw * (n + 1) ^ dw) (cs * (n + 1) ^ ds) n
          cases ok' with
          | true =>
            have hvalW : ValidSliceSubset S n c (extractWords c witness) := hsound rfl
            have hgetI : (extractWords c witness).getD i [] = fstWord (fstWord (dropEncoded i witness)) :=
              extractWords_getD hic witness
            have hwi_len : (fstWord (fstWord (dropEncoded i witness))).length = n := by
              rw [← hgetI]
              have hmemI : (extractWords c witness).getD i [] ∈ extractWords c witness := by
                have hiL : i < (extractWords c witness).length := by rw [extractWords_length]; exact hic
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
                simp [List.getElem_mem hiL]
              exact (hvalW.2.2 _ hmemI).1
            rcases evalTo_progNthEntryBit witness i j (by omega) with ⟨uBit, huBit, heBit⟩
            have hcallBit := evalTo_call2 (evalTo_var 4 e3) (evalTo_var 0 e3) heBit
            have hi3 := evalTo_ite_true (f := .const [false]) hcallChk rfl hcallBit
            have hi2 := evalTo_ite_true (f := .const [false])
              (by simpa [tally_length] using hchkJ) (by simp [show j + 1 ≤ n by omega]) hi3
            have hi1 := evalTo_ite_true (f := .const [false])
              (by simpa [tally_length] using hchkI) (by simp [show i + 1 ≤ c by omega]) hi2
            refine ⟨(fstWord (fstWord (dropEncoded i witness))).getD j false, _, ?_, wrapOut hi1, ?_, ?_⟩
            · have hi10 : (i + 2) * (witness.length + 10) =
                  (i + 1) * witness.length + witness.length + 10 * (i + 2) := by
                rw [Nat.mul_add, Nat.add_mul (i + 1) 1, Nat.one_mul, Nat.mul_comm (i + 2) 10]
              simp only [e3, pAll, p1, p2, pairWord_length, tally_length, List.getD_cons_zero,
                List.getD_cons_succ] at huBit ⊢
              omega
            · intro hbit; refine ⟨rfl, hic, hjn, hvalW, ?_⟩; rw [hgetI]; exact hbit
            · intro _ _ _ L πs hL hπlen hw_eq hLbit _
              rw [← hgetI, hw_eq, extractWords_zipWith hL.1 hπlen]; exact hLbit
          | false =>
            have hi3 := evalTo_ite_false (t := call2 progNthEntryBit (.var 4) (.var 0))
              hcallChk rfl (evalTo_const [false] e3)
            have hi2 := evalTo_ite_true (f := .const [false])
              (by simpa [tally_length] using hchkJ) (by simp [show j + 1 ≤ n by omega]) hi3
            have hi1 := evalTo_ite_true (f := .const [false])
              (by simpa [tally_length] using hchkI) (by simp [show i + 1 ≤ c by omega]) hi2
            refine ⟨false, _, ?_, wrapOut hi1, by simp, ?_⟩
            · simp only [e3, pAll, p1, p2, pairWord_length, tally_length, List.getD_cons_zero,
                List.getD_cons_succ, List.length_singleton]
              omega
            · intro _ _ _ L πs hL hπlen hw_eq _ hπget
              exact hcomp L πs hL hπlen hw_eq hπget
        · have hi2 := evalTo_ite_false
            (t := .ite (call2 (progCheckSlice pS cw dw) (.var 1) (.var 4))
              (call2 progNthEntryBit (.var 4) (.var 0)) (.const [false]))
            (by simpa [tally_length] using hchkJ) (by simp [show ¬ j + 1 ≤ n by omega])
            (evalTo_const [false] e3)
          have hi1 := evalTo_ite_true (f := .const [false])
            (by simpa [tally_length] using hchkI) (by simp [show i + 1 ≤ c by omega]) hi2
          refine ⟨false, _, ?_, wrapOut hi1, by simp, fun _ _ h => absurd h hjn⟩
          simp only [pAll, p1, p2, pairWord_length, tally_length, List.length_singleton]; omega
      · have hi1 := evalTo_ite_false
          (t := .ite (call2 progLenLe (.unary (.consBit true) (.unary .sndW (.var 0)))
                  (.unary .fstW (.var 1)))
            (.ite (call2 (progCheckSlice pS cw dw) (.var 1) (.var 4))
              (call2 progNthEntryBit (.var 4) (.var 0)) (.const [false]))
            (.const [false]))
          (by simpa [tally_length] using hchkI) (by simp [show ¬ i + 1 ≤ c by omega])
          (evalTo_const [false] e3)
        refine ⟨false, _, ?_, wrapOut hi1, by simp, fun _ h => absurd h hic⟩
        simp only [pAll, p1, p2, pairWord_length, tally_length, List.length_singleton]; omega
  refine ⟨Wc, Wd, Tc, Td, vProg, ?_, ?_⟩
  · intro y witness hw
    rcases hrun y witness hw with ⟨b, u, hu, he, _, _⟩
    exact ⟨b, u, hu, he⟩
  · intro y
    set q := dec4 y.length
    constructor
    · intro hTy
      simp only [tallyBitLang, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hTy
      rcases hTy with ⟨hty, L, hmem, hi, hj, hbit⟩
      have hL : ValidSliceSubset S q.1.1 q.1.2 L :=
        (validSliceSubset_iff_mem_sublistsOfLen S q.1.1 q.1.2 L).mpr hmem
      rcases exists_witness_list hiff hL with ⟨πs, hπlen, hπall, hπget⟩
      set wList := encodeWordList (L.zipWith pairWord πs)
      have hw_le : wList.length ≤ Wc * (y.length + 1) ^ Wd :=
        le_trans (witnessList_length_le hL.1 hπlen (fun w hw => (hL.2.2 w hw).1) hπall)
          (witness_bound_le _ _ cw dw y.length
            (le_trans (dec2_fst_le _) (dec2_fst_le _)) (le_trans (dec2_snd_le _) (dec2_fst_le _)))
      rcases hrun y wList hw_le with ⟨b, u, hu, he, _, hcomp⟩
      have hb : b = true := hcomp hty hi hj L πs hL hπlen rfl hbit hπget
      subst hb
      exact ⟨wList, hw_le, u, hu, he⟩
    · rintro ⟨witness, hw, u, _, hev⟩
      rcases hrun y witness hw with ⟨b, u', _, he', hsound, _⟩
      have ⟨hval, _⟩ := evalW_deterministic (hev u le_rfl) (he' u' le_rfl)
      injection hval with hb
      rcases hsound hb.symm with ⟨hty, hi, hj, hvalL, hbit⟩
      simp only [tallyBitLang, hty, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
      exact ⟨extractWords q.1.2 witness,
        (validSliceSubset_iff_mem_sublistsOfLen S q.1.1 q.1.2 _).mp hvalL, hi, hj, hbit⟩

/-! ## Section 4. Hartmanis–Yesha Reconstruction, Density-Graded Bounds, and Four-Way Collapse -/

/-- `encodeWordList` is a monoid homomorphism from list concatenation to word concatenation. -/
theorem encodeWordList_append (xs ys : List Word) :
    encodeWordList (xs ++ ys) = encodeWordList xs ++ encodeWordList ys := by
  induction xs with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [List.cons_append, encodeWordList, ih, pairWord, List.append_assoc]

/-- `allWordsLe n` equals the concatenation of `allWords k` for `k = 0, 1, …, n`. -/
theorem allWordsLe_eq_flatMap (n : Nat) :
    allWordsLe n = (List.range (n + 1)).flatMap allWords := by
  induction n with
  | zero => simp [allWordsLe]
  | succ n ih =>
    simp only [allWordsLe, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- `sliceLe S n` equals the concatenation of `sliceEq S k` for `k = 0, 1, …, n`. -/
theorem sliceLe_eq_flatMap (S : Lang) (n : Nat) :
    sliceLe S n = (List.range (n + 1)).flatMap (sliceEq S) := by
  simp only [sliceLe, allWordsLe_eq_flatMap, List.filter_flatMap]
  rfl

/-- Recovering a list by indexing its positions `0, …, xs.length - 1` via `getD` returns `xs`. -/
theorem list_range_map_getD {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- Executable Lean reference word reconstructor querying a bit oracle `bitOracle n c i j`
for `j = 0, …, n - 1`. -/
def reconstructWordExec (bitOracle : Nat → Nat → Nat → Nat → Bool) (n c i : Nat) : Word :=
  (List.range n).map (fun j => bitOracle n c i j)

/-- Executable Lean reference census search scanning `c = 1, …, cap` with `countOracle n c`. -/
def findCensusExec (countOracle : Nat → Nat → Bool) (cap n : Nat) : Nat :=
  (List.range cap).foldl (fun best k => if countOracle n (k + 1) then k + 1 else best) 0

/-- Executable Lean reference slice reconstructor: first finds the census `c*` up to `cap`, then
reconstructs each word `i = 0, …, c* - 1` bit-by-bit via `bitOracle`. -/
def reconstructSliceExec (countOracle : Nat → Nat → Bool)
    (bitOracle : Nat → Nat → Nat → Nat → Bool) (cap n : Nat) : List Word :=
  let c := findCensusExec countOracle cap n
  (List.range c).map (fun i => reconstructWordExec bitOracle n c i)

/-- `findCensusExec` applied to `tallyCountLang S` returns `min (censusEq S n) cap`. -/
theorem findCensusExec_tallyCountLang (S : Lang) (cap n : Nat) :
    findCensusExec (fun m c => tallyCountLang S (tally (enc2 m c))) cap n =
      min (censusEq S n) cap := by
  unfold findCensusExec
  induction cap with
  | zero => simp
  | succ cap ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [tallyCountLang_enc2]
    by_cases h : cap + 1 ≤ censusEq S n
    · simp only [h, decide_true, ↓reduceIte]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `reconstructSliceExec` applied to `tallyCountLang S` and `tallyBitLang S` with any upper bound
`cap ≥ censusEq S n` recovers `sliceEq S n` verbatim. -/
theorem reconstructSliceExec_eq_sliceEq (S : Lang) (cap n : Nat) (hcap : censusEq S n ≤ cap) :
    reconstructSliceExec (fun m c => tallyCountLang S (tally (enc2 m c)))
      (fun m c i j => tallyBitLang S (tally (enc4 m c i j))) cap n = sliceEq S n := by
  unfold reconstructSliceExec
  rw [findCensusExec_tallyCountLang, Nat.min_eq_left hcap]
  have hlen : (sliceEq S n).length = censusEq S n := rfl
  rw [← hlen]
  conv_rhs => rw [← list_range_map_getD [] (sliceEq S n)]
  apply List.map_congr_left
  intro i hi
  have hic : i < censusEq S n := by simpa [censusEq] using hi
  have hmemI : (sliceEq S n).getD i [] ∈ sliceEq S n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hic]
    exact List.getElem_mem hic
  have hlenI : ((sliceEq S n).getD i []).length = n := ((mem_sliceEq S n _).mp hmemI).1
  unfold reconstructWordExec
  conv_rhs => rw [← list_range_map_getD false ((sliceEq S n).getD i []), hlenI]
  apply List.map_congr_left
  intro j hj
  have hjn : j < n := by simpa using hj
  exact tallyBitLang_exact_census S n i j hic hjn

/-- Loop body for `progFindCensus pCnt`: tests `cur + 1` via `pCnt` and updates `(best, cur)`. -/
def progFindCensusStep (pCnt : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary (.consBit true) (.unary .sndW (.var 2)))
      (.ite (call1 pCnt (call1 progEnc2 (.binary .pairW (.var 4) (.var 0))))
        (.binary .pairW (.var 0) (.var 0))
        (.binary .pairW (.var 1) (.var 0))))

/-- `WProg` finding `tally (min (censusEq S n) cap)` on input `[tally n, tally cap]` given a
decider `pCnt` for `tallyCountLang S`. -/
def progFindCensus (pCnt : WProg) : WProg :=
  .unary .fstW
    (.loopBits (.var 1) (.binary .pairW (.const []) (.const [])) (progFindCensusStep pCnt))

/-- Evaluation of `progFindCensus pCnt` on `[tally n, tally cap]`. -/
theorem evalTo_progFindCensus {S : Lang} {c1 d1 : Nat} {pCnt : WProg}
    (hpCnt : ∀ w : Word, ∃ u ≤ c1 * (w.length + 1) ^ d1,
      EvalTo pCnt [w] [tallyCountLang S w] u)
    (n cap : Nat) :
    ∃ u ≤ (cap + 1) * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) + 20,
      EvalTo (progFindCensus pCnt) [tally n, tally cap]
        (tally (min (censusEq S n) cap)) u := by
  set env := [tally n, tally cap]
  have hloop : ∀ (k cur : Nat), k + cur ≤ cap →
      ∃ u ≤ k * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120),
        EvalLoopTo (tally k) (progFindCensusStep pCnt) env
          (pairWord (tally (min (censusEq S n) cur)) (tally cur))
          (pairWord (tally (min (censusEq S n) (cur + k))) (tally (cur + k))) u := by
    intro k
    induction k with
    | zero =>
      intro cur _
      refine ⟨0, by simp, ?_⟩
      have h0 : tally 0 = [] := rfl
      rw [h0, Nat.add_zero]
      exact evalLoopTo_nil _ _ _
    | succ k ih =>
      intro cur hle
      set best := min (censusEq S n) cur
      set acc := pairWord (tally best) (tally cur)
      have hacc_l : acc.length = 2 * best + cur + 1 := by simp [acc, pairWord_length]
      set e0 := [true] :: acc :: env
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 (tally best) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := tally best :: e0
      have hsnd : EvalTo (.unary .sndW (.var 2)) e1 (tally cur) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 2 e1)
      have hcur1 : EvalTo (.unary (.consBit true) (.unary .sndW (.var 2))) e1 (tally (cur + 1))
          (1 + (acc.length + 1) + 1) := by
        have htl : true :: tally cur = tally (cur + 1) := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) hsnd
      set e2 := tally (cur + 1) :: e1
      have hpairQ : EvalTo (.binary .pairW (.var 4) (.var 0)) e2
          (pairWord (tally n) (tally (cur + 1))) (1 + 1 + (2 * n + (cur + 1) + 2)) := by
        simpa [evalWBinOp, wBinOpCost, e2, e1, e0, env] using
          evalTo_binary (op := .pairW) (evalTo_var 4 e2) (evalTo_var 0 e2)
      rcases evalTo_progEnc2 n (cur + 1) with ⟨uE, huE, heE⟩
      have hcallE := evalTo_call1 hpairQ heE
      rcases hpCnt (tally (enc2 n (cur + 1))) with ⟨uC, huC, heC⟩
      have hcallC := evalTo_call1 hcallE heC
      have hcnt_eq : tallyCountLang S (tally (enc2 n (cur + 1))) =
          decide (cur + 1 ≤ censusEq S n) := tallyCountLang_enc2 S n (cur + 1)
      rw [hcnt_eq] at hcallC
      have henc_le : enc2 n (cur + 1) ≤ (n + cap + 1) ^ 2 :=
        le_trans (enc2_le n (cur + 1)) (Nat.pow_le_pow_left (by omega) 2)
      have huC_le : uC ≤ c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 := by
        simp only [tally_length] at huC
        exact le_trans huC (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left (by omega) d1))
      have huE_le : uE ≤ 30 * (n + cap + 1) ^ 3 + 30 :=
        le_trans huE (by
          have := Nat.pow_le_pow_left (show n + (cur + 1) + 1 ≤ n + cap + 1 by omega) 3; omega)
      have hcube : n + cap + 1 ≤ (n + cap + 1) ^ 3 := Nat.le_self_pow (by omega) _
      have hsq : (n + cap + 1) ^ 2 ≤ (n + cap + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have hbest_le : best ≤ cap := by omega
      have hpairT : EvalTo (.binary .pairW (.var 0) (.var 0)) e2
          (pairWord (tally (cur + 1)) (tally (cur + 1))) (1 + 1 + (2 * (cur + 1) + (cur + 1) + 2)) := by
        simpa [evalWBinOp, wBinOpCost, e2] using
          evalTo_binary (op := .pairW) (evalTo_var 0 e2) (evalTo_var 0 e2)
      have hpairF : EvalTo (.binary .pairW (.var 1) (.var 0)) e2
          (pairWord (tally best) (tally (cur + 1))) (1 + 1 + (2 * best + (cur + 1) + 2)) := by
        simpa [evalWBinOp, wBinOpCost, e2, e1] using
          evalTo_binary (op := .pairW) (evalTo_var 1 e2) (evalTo_var 0 e2)
      rcases ih (cur + 1) (by omega) with ⟨uR, huR, hrest⟩
      have hadd : cur + (k + 1) = cur + 1 + k := by omega
      have htl : tally (k + 1) = true :: tally k := rfl
      have hdist : (k + 1) * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) =
          k * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) +
            (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) := by ring
      by_cases hleC : cur + 1 ≤ censusEq S n
      · have hmin_eq : min (censusEq S n) (cur + 1) = cur + 1 := by omega
        have hite := evalTo_ite_true (f := .binary .pairW (.var 1) (.var 0))
          hcallC (by simp [hleC]) hpairT
        have hstep := evalTo_letE hfst (evalTo_letE hcur1 hite)
        rw [htl, hadd]
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progFindCensusStep, e0, acc, hmin_eq] using hstep)
          (by simpa [hmin_eq] using hrest)⟩
        omega
      · have hmin_eq : min (censusEq S n) (cur + 1) = best := by omega
        have hite := evalTo_ite_false (t := .binary .pairW (.var 0) (.var 0))
          hcallC (by simp [hleC]) hpairF
        have hstep := evalTo_letE hfst (evalTo_letE hcur1 hite)
        rw [htl, hadd]
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progFindCensusStep, e0, acc, hmin_eq] using hstep)
          (by simpa [hmin_eq] using hrest)⟩
        omega
  rcases hloop cap 0 (by omega) with ⟨uL, huL, hlp⟩
  have hinit : EvalTo (.binary .pairW (.const []) (.const [])) env
      (pairWord (tally 0) (tally 0)) (1 + 1 + 2) := by
    have h0 : tally 0 = [] := rfl
    rw [h0]
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_const [] env) (evalTo_const [] env)
  have hlp' := evalTo_loopBits (evalTo_var 1 env) hinit (by simpa [env] using hlp)
  have hout := evalTo_unary (op := .fstW) hlp'
  refine ⟨_, ?_, by simpa [progFindCensus, evalWUnOp, wUnOpCost] using hout⟩
  have hdist : (cap + 1) * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) =
      cap * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) +
        (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) := by rw [Nat.succ_mul]
  have hcube : n + cap + 1 ≤ (n + cap + 1) ^ 3 := Nat.le_self_pow (by omega) _
  omega

/-- Loop body for `progReconstructWord pBit`: prepends bit `r` (queried via `pBit`) to the
partially reconstructed word and decrements the remaining bit index `tally (r + 1) ↦ tally r`. -/
def progReconstructWordStep (pBit : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .tailW (.unary .sndW (.var 2)))
      (.letE (call1 pBit (call1 progEnc4 (.binary .pairW (.var 4) (.binary .pairW (.var 5) (.var 0)))))
        (.binary .pairW
          (.ite (.var 0) (.unary (.consBit true) (.var 2)) (.unary (.consBit false) (.var 2)))
          (.var 1))))

/-- `WProg` reconstructing the `i`-th word of `sliceEq S n` on input
`[pairWord (tally n) (tally c), tally i]` given a decider `pBit` for `tallyBitLang S`. -/
def progReconstructWord (pBit : WProg) : WProg :=
  .unary .fstW
    (.loopBits (.unary .fstW (.var 0))
      (.binary .pairW (.const []) (.unary .fstW (.var 0)))
      (progReconstructWordStep pBit))

/-- Evaluation of `progReconstructWord pBit` on `[pairWord (tally n) (tally c), tally i]`. -/
theorem evalTo_progReconstructWord {S : Lang} {c2 d2 : Nat} {pBit : WProg}
    (hpBit : ∀ w : Word, ∃ u ≤ c2 * (w.length + 1) ^ d2,
      EvalTo pBit [w] [tallyBitLang S w] u)
    (n c i : Nat) :
    ∃ u ≤ (n + 1) * (c2 * ((n + c + i + n + 2) ^ 4 + 1) ^ d2 +
        350 * (n + c + i + n + 2) ^ 6 + 300) + 10 * (n + c) + 40,
      EvalTo (progReconstructWord pBit) [pairWord (tally n) (tally c), tally i]
        ((List.range n).map (fun j => tallyBitLang S (tally (enc4 n c i j)))) u := by
  set params := pairWord (tally n) (tally c)
  set env := [params, tally i]
  set M := n + c + i + n + 2
  have hM1 : 1 ≤ M := by omega
  have hM_sq : M ≤ M ^ 6 := Nat.le_self_pow (by omega) M
  have hM4_6 : M ^ 4 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
  have hloop : ∀ (k : Nat) (suf : Word), k + suf.length = n →
      ∃ u ≤ k * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300),
        EvalLoopTo (tally k) (progReconstructWordStep pBit) env
          (pairWord suf (tally k))
          (pairWord ((List.range k).map (fun j => tallyBitLang S (tally (enc4 n c i j))) ++ suf) [])
          u := by
    intro k
    induction k with
    | zero =>
      intro suf _
      refine ⟨0, by simp, ?_⟩
      have h0 : tally 0 = [] := rfl
      rw [h0]; simpa using evalLoopTo_nil _ _ _
    | succ k ih =>
      intro suf hks
      set acc := pairWord suf (tally (k + 1))
      have hacc_l : acc.length = 2 * suf.length + (k + 1) + 1 := by simp [acc, pairWord_length]
      set e0 := [true] :: acc :: env
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 suf (1 + (acc.length + 1)) := by
        simpa [acc] using evalTo_fstVar 1 e0 acc rfl
      set e1 := suf :: e0
      have hsnd : EvalTo (.unary .sndW (.var 2)) e1 (tally (k + 1)) (1 + (acc.length + 1)) := by
        simpa [acc] using evalTo_sndVar 2 e1 acc rfl
      have htlK : EvalTo (.unary .tailW (.unary .sndW (.var 2))) e1 (tally k)
          (1 + (acc.length + 1) + 1) := by
        have htl : (tally (k + 1)).tail = tally k := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .tailW) hsnd
      set e2 := tally k :: e1
      have hp2 : EvalTo (.binary .pairW (.var 5) (.var 0)) e2 (pairWord (tally i) (tally k))
          (1 + 1 + (2 * i + k + 2)) := by
        simpa [e2, e1, e0, env] using evalTo_pairW (evalTo_var 5 e2) (evalTo_var 0 e2)
      have hpAll : EvalTo (.binary .pairW (.var 4) (.binary .pairW (.var 5) (.var 0))) e2
          (pairWord params (pairWord (tally i) (tally k)))
          (1 + (1 + 1 + (2 * i + k + 2)) + (2 * params.length + (2 * i + k + 1) + 2)) := by
        simpa [e2, e1, e0, env, pairWord_length] using evalTo_pairW (evalTo_var 4 e2) hp2
      rcases evalTo_progEnc4 n c i k with ⟨uE, huE, heE⟩
      have hcallE := evalTo_call1 hpAll heE
      set b := tallyBitLang S (tally (enc4 n c i k))
      rcases hpBit (tally (enc4 n c i k)) with ⟨uB, huB, heB⟩
      have hcallB := evalTo_call1 hcallE heB
      set e3 := [b] :: e2
      have hconsB : EvalTo (.ite (.var 0) (.unary (.consBit true) (.var 2))
          (.unary (.consBit false) (.var 2))) e3 (b :: suf) (1 + (1 + 1) + 1) := by
        cases hb : b with
        | true =>
          exact evalTo_ite_true (f := .unary (.consBit false) (.var 2))
            (by simpa [e3, hb] using evalTo_var 0 e3) rfl
            (by simpa [evalWUnOp, wUnOpCost, e3, e2, e1] using
              evalTo_unary (op := .consBit true) (evalTo_var 2 e3))
        | false =>
          exact evalTo_ite_false (t := .unary (.consBit true) (.var 2))
            (by simpa [e3, hb] using evalTo_var 0 e3) rfl
            (by simpa [evalWUnOp, wUnOpCost, e3, e2, e1] using
              evalTo_unary (op := .consBit false) (evalTo_var 2 e3))
      have hpairO : EvalTo (.binary .pairW
          (.ite (.var 0) (.unary (.consBit true) (.var 2)) (.unary (.consBit false) (.var 2)))
          (.var 1)) e3 (pairWord (b :: suf) (tally k))
          ((1 + (1 + 1) + 1) + 1 + (2 * (suf.length + 1) + k + 2)) := by
        simpa [e3, e2] using evalTo_pairW hconsB (evalTo_var 1 e3)
      have hstep := evalTo_letE hfst (evalTo_letE htlK (evalTo_letE hcallB hpairO))
      rcases ih (b :: suf) (by simp; omega) with ⟨uR, huR, hrest⟩
      have he4_le : enc4 n c i k ≤ M ^ 4 := by
        have h1 : enc2 n c ≤ (n + c + 1) ^ 2 := enc2_le n c
        have h2 : enc2 i k ≤ (i + k + 1) ^ 2 := enc2_le i k
        have hsum : enc2 n c + enc2 i k + 1 ≤ M ^ 2 := by
          have hs := sum_sq_add_one_le_sq_sum (a := n + c + 1) (b := i + n + 1) (by omega) (by omega)
          have hM_eq : n + c + 1 + (i + n + 1) = M := by simp only [M]; omega
          rw [hM_eq] at hs
          exact le_trans (Nat.add_le_add_right
            (Nat.add_le_add h1 (le_trans h2 (Nat.pow_le_pow_left (by omega) 2))) 1) hs
        calc enc4 n c i k ≤ (enc2 n c + enc2 i k + 1) ^ 2 := enc2_le _ _
          _ ≤ (M ^ 2) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = M ^ 4 := by rw [← pow_mul]
      have huB_le : uB ≤ c2 * (M ^ 4 + 1) ^ d2 := by
        simp only [tally_length] at huB
        exact le_trans huB (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (by omega) d2))
      have huE_le : uE ≤ 300 * M ^ 6 + 200 := by
        have := Nat.pow_le_pow_left (show n + c + i + k + 2 ≤ M by omega) 6
        omega
      have hlist_eq : (List.range (k + 1)).map (fun j => tallyBitLang S (tally (enc4 n c i j))) ++ suf =
          (List.range k).map (fun j => tallyBitLang S (tally (enc4 n c i j))) ++ (b :: suf) := by
        simp [List.range_succ, b]
      have htl : tally (k + 1) = true :: tally k := rfl
      rw [htl, hlist_eq]
      refine ⟨_, ?_, evalLoopTo_cons (by simpa [progReconstructWordStep, e0, acc] using hstep) hrest⟩
      have hdist : (k + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) =
          k * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
            (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) := by rw [Nat.succ_mul]
      simp only [params, pairWord_length, tally_length]
      omega
  have hfstP : EvalTo (.unary .fstW (.var 0)) env (tally n) (1 + (params.length + 1)) := by
    simpa [params] using evalTo_fstVar 0 env params rfl
  have hinit : EvalTo (.binary .pairW (.const []) (.unary .fstW (.var 0))) env
      (pairWord [] (tally n)) (1 + (1 + (params.length + 1)) + (0 + n + 2)) := by
    simpa using evalTo_pairW (evalTo_const [] env) hfstP
  rcases hloop n [] (by simp) with ⟨uL, huL, hlp⟩
  have hlp' := evalTo_loopBits hfstP hinit (by simpa using hlp)
  have hout := evalTo_unary (op := .fstW) hlp'
  refine ⟨_, ?_, by simpa [progReconstructWord, evalWUnOp, wUnOpCost] using hout⟩
  have hdist : (n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) =
      n * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
        (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) := by rw [Nat.succ_mul]
  simp only [params, pairWord_length, tally_length]
  omega

/-- Loop body for `progReconstructSlice pCnt pBit`: reconstructs word `r` and prepends it via
`pairW` onto the encoded slice suffix. -/
def progReconstructSliceStep (pBit : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .tailW (.unary .sndW (.var 2)))
      (.binary .pairW
        (.binary .pairW (call2 (progReconstructWord pBit) (.var 4) (.var 0)) (.var 1))
        (.var 0)))

/-- `WProg` computing `encodeWordList (sliceEq S n)` on `[tally n, tally cap]` whenever
`censusEq S n ≤ cap`, given deciders `pCnt` for `tallyCountLang S` and `pBit` for `tallyBitLang S`. -/
def progReconstructSlice (pCnt pBit : WProg) : WProg :=
  .letE (call2 (progFindCensus pCnt) (.var 0) (.var 1))
    (.letE (.binary .pairW (.var 1) (.var 0))
      (.unary .fstW
        (.loopBits (.var 1) (.binary .pairW (.const []) (.var 1))
          (progReconstructSliceStep pBit))))

/-- Evaluation of `progReconstructSlice pCnt pBit` on `[tally n, tally cap]` whenever
`censusEq S n ≤ cap`: outputs `encodeWordList (sliceEq S n)` in time polynomial in `n + cap`. -/
theorem evalTo_progReconstructSlice {S : Lang} {c1 d1 c2 d2 : Nat} {pCnt pBit : WProg}
    (hpCnt : ∀ w : Word, ∃ u ≤ c1 * (w.length + 1) ^ d1,
      EvalTo pCnt [w] [tallyCountLang S w] u)
    (hpBit : ∀ w : Word, ∃ u ≤ c2 * (w.length + 1) ^ d2,
      EvalTo pBit [w] [tallyBitLang S w] u)
    (n cap : Nat) (hcap : censusEq S n ≤ cap) :
    ∃ u ≤ (cap + 1) * (c1 * ((n + cap + 1) ^ 2 + 1) ^ d1 + 40 * (n + cap + 1) ^ 3 + 120) +
        (cap + 1) * ((n + 1) * (c2 * ((2 * n + 2 * cap + 2) ^ 4 + 1) ^ d2 +
          350 * (2 * n + 2 * cap + 2) ^ 6 + 300) + 100 * (n + cap + 1) ^ 2 + 200) + 200,
      EvalTo (progReconstructSlice pCnt pBit) [tally n, tally cap]
        (encodeWordList (sliceEq S n)) u := by
  set c := censusEq S n
  set M := 2 * n + 2 * cap + 2
  have hM1 : 1 ≤ M := by omega
  have hmin : min c cap = c := Nat.min_eq_left hcap
  rcases evalTo_progFindCensus hpCnt n cap with ⟨uF, huF, heF⟩
  rw [hmin] at heF
  have hcallF := evalTo_call2 (evalTo_var 0 [tally n, tally cap]) (evalTo_var 1 [tally n, tally cap]) heF
  set params := pairWord (tally n) (tally c)
  have hparams_l : params.length = 2 * n + c + 1 := by simp [params, pairWord_length]
  have hmkP : EvalTo (.binary .pairW (.var 1) (.var 0)) [tally c, tally n, tally cap] params
      (1 + 1 + (2 * n + c + 2)) := by
    simpa [evalWBinOp, wBinOpCost, params] using
      evalTo_binary (op := .pairW) (evalTo_var 1 [tally c, tally n, tally cap])
        (evalTo_var 0 [tally c, tally n, tally cap])
  set env := [params, tally c, tally n, tally cap]
  have hloop : ∀ (k : Nat) (suf : List Word), k + suf.length = c →
      (∀ w ∈ suf, w.length = n) →
      ∃ u ≤ k * ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
          100 * (n + cap + 1) ^ 2 + 200),
        EvalLoopTo (tally k) (progReconstructSliceStep pBit) env
          (pairWord (encodeWordList suf) (tally k))
          (pairWord (encodeWordList ((List.range k).map (fun i => (sliceEq S n).getD i []) ++ suf)) [])
          u := by
    intro k
    induction k with
    | zero =>
      intro suf _ _
      refine ⟨0, by simp, ?_⟩
      have h0 : tally 0 = [] := rfl
      rw [h0]; simpa using evalLoopTo_nil _ _ _
    | succ k ih =>
      intro suf hkc hsufLen
      set enc := encodeWordList suf
      have henc_le : enc.length ≤ suf.length * (2 * n + 1) :=
        encodeWordList_length_le (fun w hw => le_of_eq (hsufLen w hw))
      set acc := pairWord enc (tally (k + 1))
      have hacc_l : acc.length = 2 * enc.length + (k + 1) + 1 := by simp [acc, pairWord_length]
      set e0 := [true] :: acc :: env
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 enc (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := enc :: e0
      have hsnd : EvalTo (.unary .sndW (.var 2)) e1 (tally (k + 1)) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 2 e1)
      have htlK : EvalTo (.unary .tailW (.unary .sndW (.var 2))) e1 (tally k)
          (1 + (acc.length + 1) + 1) := by
        have htl : (tally (k + 1)).tail = tally k := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .tailW) hsnd
      set e2 := tally k :: e1
      rcases evalTo_progReconstructWord hpBit n c k with ⟨uW, huW, heW⟩
      have hkc_lt : k < c := by omega
      have hmemK : (sliceEq S n).getD k [] ∈ sliceEq S n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkc_lt]
        exact List.getElem_mem hkc_lt
      have hlenK : ((sliceEq S n).getD k []).length = n := ((mem_sliceEq S n _).mp hmemK).1
      have hword_eq : (List.range n).map (fun j => tallyBitLang S (tally (enc4 n c k j))) =
          (sliceEq S n).getD k [] := by
        conv_rhs => rw [← list_range_map_getD false ((sliceEq S n).getD k [])]
        rw [hlenK]
        apply List.map_congr_left
        intro j hj
        exact tallyBitLang_exact_census S n k j hkc_lt (by simpa using hj)
      rw [hword_eq] at heW
      set wk := (sliceEq S n).getD k []
      have hcallW := evalTo_call2 (evalTo_var 4 e2) (evalTo_var 0 e2) heW
      have hconsE := evalTo_binary (op := .pairW) hcallW (evalTo_var 1 e2)
      have hpairO := evalTo_binary (op := .pairW) hconsE (evalTo_var 0 e2)
      have hstep := evalTo_letE hfst (evalTo_letE htlK hpairO)
      rcases ih (wk :: suf) (by simp; omega) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'; exact hlenK; exact hsufLen u hu')
        with ⟨uR, huR, hrest⟩
      have hlist_eq : (List.range (k + 1)).map (fun i => (sliceEq S n).getD i []) ++ suf =
          (List.range k).map (fun i => (sliceEq S n).getD i []) ++ (wk :: suf) := by
        simp [List.range_succ, wk]
      have htl : tally (k + 1) = true :: tally k := rfl
      rw [htl, hlist_eq]
      refine ⟨_, ?_, evalLoopTo_cons
        (by simpa [progReconstructSliceStep, evalWBinOp, e2, e1, e0, env, acc, enc, encodeWordList, wk]
          using hstep) hrest⟩
      have hsubM : n + c + k + n + 2 ≤ M := by omega
      have huW_le : uW ≤ (n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) + 10 * (n + c) + 40 := by
        have h4 : ((n + c + k + n + 2) ^ 4 + 1) ^ d2 ≤ (M ^ 4 + 1) ^ d2 :=
          Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hsubM 4; omega) d2
        have h6 : (n + c + k + n + 2) ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left hsubM 6
        have hmul : (n + 1) * (c2 * ((n + c + k + n + 2) ^ 4 + 1) ^ d2 +
            350 * (n + c + k + n + 2) ^ 6 + 300) ≤
            (n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) := by
          apply Nat.mul_le_mul_left
          have := Nat.mul_le_mul_left c2 h4
          omega
        exact le_trans huW (Nat.add_le_add_right (Nat.add_le_add_right hmul _) _)
      have henc_sq : enc.length ≤ 3 * (n + cap + 1) ^ 2 := by
        have hmul : suf.length * (2 * n + 1) ≤ (n + cap + 1) * (2 * (n + cap + 1) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact le_trans henc_le (le_trans hmul (mul_two_succ_le_three_sq (by omega)))
      have hlin_sq : n + cap + 1 ≤ (n + cap + 1) ^ 2 := Nat.le_self_pow (by omega) _
      have hdist : (k + 1) * ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
            100 * (n + cap + 1) ^ 2 + 200) =
          k * ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
            100 * (n + cap + 1) ^ 2 + 200) +
          ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
            100 * (n + cap + 1) ^ 2 + 200) := by rw [Nat.succ_mul]
      have hs_eq : ((sliceEq S n)[k]?.getD []).length = n := by
        rw [← List.getD_eq_getElem?_getD]; exact hlenK
      have hr_eq : (encodeWordList suf).length = enc.length := rfl
      have hwk_l : wk.length = n := hlenK
      simp only [wBinOpCost, pairWord_length, tally_length]
      omega
  have hinit : EvalTo (.binary .pairW (.const []) (.var 1)) env (pairWord (encodeWordList []) (tally c))
      (1 + 1 + (0 + c + 2)) := by
    simpa [env, encodeWordList] using evalTo_pairW (evalTo_const [] env) (evalTo_var 1 env)
  rcases hloop c [] (by simp) (by simp) with ⟨uL, huL, hlp⟩
  have hslice_eq : (List.range c).map (fun i => (sliceEq S n).getD i []) ++ [] = sliceEq S n := by
    simp only [List.append_nil]
    exact list_range_map_getD [] (sliceEq S n)
  rw [hslice_eq] at hlp
  have hlp' := evalTo_loopBits (evalTo_var 1 env) hinit (by simpa [env] using hlp)
  have hout := evalTo_unary (op := .fstW) hlp'
  have hfull := evalTo_letE hcallF (evalTo_letE hmkP hout)
  refine ⟨_, ?_, by simpa [progReconstructSlice, evalWUnOp, wUnOpCost] using hfull⟩
  have henc_fin : (encodeWordList (sliceEq S n)).length ≤ 3 * (n + cap + 1) ^ 2 := by
    have h1 := encodeWordList_length_le (ws := sliceEq S n) (m := n)
      (fun w hw => le_of_eq ((mem_sliceEq S n w).mp hw).1)
    have h2 : c * (2 * n + 1) ≤ (n + cap + 1) * (2 * (n + cap + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (sliceEq S n).length = c := rfl
    rw [h3] at h1
    exact le_trans h1 (le_trans h2 (mul_two_succ_le_three_sq (by omega)))
  have hlin_sq : n + cap + 1 ≤ (n + cap + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have huL_cap : uL ≤ cap * ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
      100 * (n + cap + 1) ^ 2 + 200) :=
    le_trans huL (Nat.mul_le_mul_right _ hcap)
  have hdist : (cap + 1) * ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
        100 * (n + cap + 1) ^ 2 + 200) =
      cap * ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
        100 * (n + cap + 1) ^ 2 + 200) +
      ((n + 1) * (c2 * (M ^ 4 + 1) ^ d2 + 350 * M ^ 6 + 300) +
        100 * (n + cap + 1) ^ 2 + 200) := by rw [Nat.succ_mul]
  omega

/-- Loop body for `progReconstructLe pCnt pBit pCap`: reconstructs `sliceEq S r` using
`pCap (tally r)` as density cap and prepends it via `appendW` onto the cumulative encoding. -/
def progReconstructLeStep (pCnt pBit pCap : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .tailW (.unary .sndW (.var 2)))
      (.binary .pairW
        (.binary .appendW
          (call2 (progReconstructSlice pCnt pBit) (.var 0) (call1 pCap (.var 0)))
          (.var 1))
        (.var 0)))

/-- `WProg` printing `encodeWordList (sliceLe S n)` on input `[tally n]` given deciders `pCnt`,
`pBit` for `tallyCountLang S`, `tallyBitLang S` and a density-bound program `pCap`. -/
def progReconstructLe (pCnt pBit pCap : WProg) : WProg :=
  .unary .fstW
    (.loopBits (.unary (.consBit true) (.var 0))
      (.binary .pairW (.const []) (.unary (.consBit true) (.var 0)))
      (progReconstructLeStep pCnt pBit pCap))

private theorem reconstructSlice_poly_arith (c1 d1 c2 d2 k dk u : Nat)
    (hu : u ≤ (dk + 1) * (c1 * ((k + dk + 1) ^ 2 + 1) ^ d1 + 40 * (k + dk + 1) ^ 3 + 120) +
      (dk + 1) * ((k + 1) * (c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 +
        350 * (2 * k + 2 * dk + 2) ^ 6 + 300) + 100 * (k + dk + 1) ^ 2 + 200) + 200) :
    u ≤ (8 * (c1 + c2 + 1) * 4 ^ (4 * max d1 d2 + 6) + 2000) *
      (k + dk + 2) ^ (4 * max d1 d2 + 12) := by
  let B := k + dk + 2
  let E := 4 * max d1 d2 + 12
  let P := 4 ^ (4 * max d1 d2 + 6)
  have hB1 : 1 ≤ B := by omega
  have h2B : 2 * k + 2 * dk + 2 ≤ 2 * B := by omega
  have h1d : ((k + dk + 1) ^ 2 + 1) ^ d1 ≤ B ^ (E - 1) := by
    have h1 : (k + dk + 1) ^ 2 + 1 ≤ B ^ 2 := sq_succ_add_one_le (k + dk)
    calc ((k + dk + 1) ^ 2 + 1) ^ d1 ≤ (B ^ 2) ^ d1 := Nat.pow_le_pow_left h1 d1
      _ = B ^ (2 * d1) := by rw [← pow_mul]
      _ ≤ B ^ (E - 1) := Nat.pow_le_pow_right hB1 (by simp only [E]; omega)
  have h2_le : (2 * k + 2 * dk + 2) ^ 4 + 1 ≤ 4 ^ 3 * B ^ 4 := by
    have h2a := Nat.pow_le_pow_left h2B 4
    rw [Nat.mul_pow] at h2a
    have h2c : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hmul : 16 * B ^ 4 + B ^ 4 ≤ 64 * B ^ 4 := by
      have : 17 * B ^ 4 ≤ 64 * B ^ 4 := Nat.mul_le_mul_right _ (by decide)
      omega
    have h24 : (2 ^ 4 : Nat) = 16 := by decide
    have h43 : (4 ^ 3 : Nat) = 64 := by decide
    omega
  have h2d : c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 ≤ (c2 * P) * B ^ (E - 2) := by
    have h2p : ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 ≤ (4 ^ 3) ^ d2 * B ^ (4 * d2) := by
      calc ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 ≤ (4 ^ 3 * B ^ 4) ^ d2 := Nat.pow_le_pow_left h2_le d2
        _ = (4 ^ 3) ^ d2 * (B ^ 4) ^ d2 := Nat.mul_pow _ _ _
        _ = (4 ^ 3) ^ d2 * B ^ (4 * d2) := by rw [← pow_mul B 4 d2]
    have h4pow : (4 ^ 3) ^ d2 ≤ P := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2e : B ^ (4 * d2) ≤ B ^ (E - 2) := Nat.pow_le_pow_right hB1 (by simp only [E]; omega)
    calc c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2
        ≤ c2 * ((4 ^ 3) ^ d2 * B ^ (4 * d2)) := Nat.mul_le_mul_left c2 h2p
      _ = (c2 * (4 ^ 3) ^ d2) * B ^ (4 * d2) := by rw [← Nat.mul_assoc]
      _ ≤ (c2 * P) * B ^ (E - 2) := Nat.mul_le_mul (Nat.mul_le_mul_left c2 h4pow) h2e
  have h6e : (2 * k + 2 * dk + 2) ^ 6 ≤ 4 ^ 3 * B ^ (E - 2) := by
    have h6a := Nat.pow_le_pow_left h2B 6
    rw [Nat.mul_pow, show (2 ^ 6 : Nat) = 4 ^ 3 by decide] at h6a
    exact le_trans h6a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by simp only [E]; omega)))
  have h3e : (k + dk + 1) ^ 3 ≤ B ^ (E - 1) :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right hB1 (by simp only [E]; omega))
  have hsqe : (k + dk + 1) ^ 2 ≤ B ^ (E - 1) :=
    le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hB1 (by simp only [E]; omega))
  have h1e0 : 1 ≤ B ^ (E - 2) := Nat.one_le_pow _ _ (by omega)
  have h1e1 : 1 ≤ B ^ (E - 1) := Nat.one_le_pow _ _ (by omega)
  have h1e2 : 1 ≤ B ^ E := Nat.one_le_pow _ _ (by omega)
  have hB_e2 : B * B ^ (E - 2) = B ^ (E - 1) := by
    rw [mul_comm, ← pow_succ, show E - 2 + 1 = E - 1 by simp only [E]; omega]
  have hB_e1 : B * B ^ (E - 1) = B ^ E := by
    rw [mul_comm, ← pow_succ, show E - 1 + 1 = E by simp only [E]; omega]
  have hpart1 : c1 * ((k + dk + 1) ^ 2 + 1) ^ d1 + 40 * (k + dk + 1) ^ 3 + 120 ≤
      (c1 + 160) * B ^ (E - 1) := by
    have hc1 := Nat.mul_le_mul_left c1 h1d
    rw [Nat.add_mul]; omega
  have hpart2_inner : c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 +
      350 * (2 * k + 2 * dk + 2) ^ 6 + 300 ≤ (c2 * P + 350 * 4 ^ 3 + 300) * B ^ (E - 2) := by
    have hb : 350 * (2 * k + 2 * dk + 2) ^ 6 ≤ (350 * 4 ^ 3) * B ^ (E - 2) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 350 h6e
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hpart2 : (k + 1) * (c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 +
      350 * (2 * k + 2 * dk + 2) ^ 6 + 300) + 100 * (k + dk + 1) ^ 2 + 200 ≤
      (c2 * P + 350 * 4 ^ 3 + 600) * B ^ (E - 1) := by
    have ha : (k + 1) * (c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 +
          350 * (2 * k + 2 * dk + 2) ^ 6 + 300) ≤ (c2 * P + 350 * 4 ^ 3 + 300) * B ^ (E - 1) := by
      calc _ ≤ B * ((c2 * P + 350 * 4 ^ 3 + 300) * B ^ (E - 2)) := Nat.mul_le_mul (by omega) hpart2_inner
        _ = (c2 * P + 350 * 4 ^ 3 + 300) * (B * B ^ (E - 2)) := by rw [Nat.mul_left_comm]
        _ = (c2 * P + 350 * 4 ^ 3 + 300) * B ^ (E - 1) := by rw [hB_e2]
    have hd : (c2 * P + 350 * 4 ^ 3 + 600) * B ^ (E - 1) =
        (c2 * P + 350 * 4 ^ 3 + 300) * B ^ (E - 1) + 300 * B ^ (E - 1) := by
      rw [show c2 * P + 350 * 4 ^ 3 + 600 = (c2 * P + 350 * 4 ^ 3 + 300) + 300 by omega, Nat.add_mul]
    omega
  have htotal1 : (dk + 1) * (c1 * ((k + dk + 1) ^ 2 + 1) ^ d1 + 40 * (k + dk + 1) ^ 3 + 120) ≤
      (c1 + 160) * B ^ E := by
    calc _ ≤ B * ((c1 + 160) * B ^ (E - 1)) := Nat.mul_le_mul (by omega) hpart1
      _ = (c1 + 160) * (B * B ^ (E - 1)) := by rw [Nat.mul_left_comm]
      _ = (c1 + 160) * B ^ E := by rw [hB_e1]
  have htotal2 : (dk + 1) * ((k + 1) * (c2 * ((2 * k + 2 * dk + 2) ^ 4 + 1) ^ d2 +
        350 * (2 * k + 2 * dk + 2) ^ 6 + 300) + 100 * (k + dk + 1) ^ 2 + 200) ≤
      (c2 * P + 350 * 4 ^ 3 + 600) * B ^ E := by
    calc _ ≤ B * ((c2 * P + 350 * 4 ^ 3 + 600) * B ^ (E - 1)) := Nat.mul_le_mul (by omega) hpart2
      _ = (c2 * P + 350 * 4 ^ 3 + 600) * (B * B ^ (E - 1)) := by rw [Nat.mul_left_comm]
      _ = (c2 * P + 350 * 4 ^ 3 + 600) * B ^ E := by rw [hB_e1]
  have hP_ge : 4096 ≤ P := by
    have h46 : (4096 : Nat) = 4 ^ 6 := by decide
    rw [h46]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h43 : (4 ^ 3 : Nat) = 64 := by decide
  have hcoeff := poly_coeff_lin c1 c2 P hP_ge
  rw [← h43] at hcoeff
  have hsum_K : (c1 + 160) * B ^ E + (c2 * P + 350 * 4 ^ 3 + 600) * B ^ E + 200 * B ^ E ≤
      (8 * (c1 + c2 + 1) * P + 2000) * B ^ E := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hcoeff
  have h200 : 200 ≤ 200 * B ^ E := Nat.le_mul_of_pos_right 200 h1e2
  exact le_trans hu (le_trans (Nat.add_le_add (Nat.add_le_add htotal1 htotal2) h200) hsum_K)

/-- Clean polynomial-bound wrapper around `evalTo_progReconstructSlice` in terms of `k + d k + 2`. -/
theorem evalTo_progReconstructSlice_poly {S : Lang} {c1 d1 c2 d2 : Nat} {pCnt pBit : WProg}
    (hpCnt : ∀ w : Word, ∃ u ≤ c1 * (w.length + 1) ^ d1,
      EvalTo pCnt [w] [tallyCountLang S w] u)
    (hpBit : ∀ w : Word, ∃ u ≤ c2 * (w.length + 1) ^ d2,
      EvalTo pBit [w] [tallyBitLang S w] u)
    {d : Nat → Nat} (hDens : HasDensityBound S d) :
    ∃ K E : Nat, 12 ≤ E ∧ ∀ k : Nat, ∃ u ≤ K * (k + d k + 2) ^ E,
      EvalTo (progReconstructSlice pCnt pBit) [tally k, tally (d k)]
        (encodeWordList (sliceEq S k)) u := by
  refine ⟨8 * (c1 + c2 + 1) * 4 ^ (4 * max d1 d2 + 6) + 2000, 4 * max d1 d2 + 12, by omega,
    fun k => ?_⟩
  rcases evalTo_progReconstructSlice hpCnt hpBit k (d k) (hDens k) with ⟨u, hu, he⟩
  exact ⟨u, reconstructSlice_poly_arith c1 d1 c2 d2 k (d k) u hu, he⟩

/-- **Density-Graded Hartmanis–Yesha Reconstruction & Deterministic Decision Theorem:**
Assuming `TALLY ∩ NP ⊆ P` (equivalently `E = NE`), for ANY `S ∈ InNP` with a monotone density
bound `d : Nat → Nat` (`HasDensityBound S d`) computable in unary by a `WProg` `pCap` in
monotone time `Tcap`:
1. `progReconstructLe` prints `encodeWordList (sliceLe S n)` in deterministic time
   `O((n + 1) * (Tcap n + (n + d n + 2)^D))`;
2. `S` is decidable in deterministic time `InDTIME (fun n => C * (Tcap n + (n + d n + 2)^D)) S`
   (by printing just the length-`n` slice `sliceEq S n` and scanning membership with `progListMem`).

This formalizes the core thesis of Hartmanis & Yesha (1984): under `E = NE`, the deterministic
computation time of any `NP` set is polynomially controlled by its census density `d(n)`. -/
theorem hy84_density_graded_printable_and_inDTIME {S : Lang} {d Tcap : Nat → Nat} {pCap : WProg}
    (hTallyP : ∀ T : Lang, IsTally T → InNP T → InP T)
    (hS : InNP S)
    (hDens : HasDensityBound S d)
    (hd_mono : ∀ a b, a ≤ b → d a ≤ d b)
    (hT_mono : ∀ a b, a ≤ b → Tcap a ≤ Tcap b)
    (hpCap : ∀ k : Nat, ∃ u ≤ Tcap k, EvalTo pCap [tally k] (tally (d k)) u) :
    ∃ (pPrint : WProg) (C D : Nat),
      (∀ n : Nat, ∃ u ≤ (n + 1) * (Tcap n + C * (n + d n + 2) ^ D),
        EvalTo pPrint [tally n] (encodeWordList (sliceLe S n)) u) ∧
      InDTIME (fun n => C * (Tcap n + (n + d n + 2) ^ D)) S := by
  have hCntP : InP (tallyCountLang S) :=
    hTallyP _ (isTally_tallyCountLang S) (tallyCountLang_inNP hS)
  have hBitP : InP (tallyBitLang S) :=
    hTallyP _ (isTally_tallyBitLang S) (tallyBitLang_inNP hS)
  rcases hCntP with ⟨c1, d1, pCnt, hpCnt⟩
  rcases hBitP with ⟨c2, d2, pBit, hpBit⟩
  rcases evalTo_progReconstructSlice_poly hpCnt hpBit hDens with ⟨K, E, hE12, hSlicePoly⟩
  refine ⟨progReconstructLe pCnt pBit pCap, K + 500, E + 3, ?_, ?_⟩
  · intro n
    set B := n + d n + 2
    have hB1 : 1 ≤ B := by omega
    have hBE_1 : B ^ E ≤ B ^ (E + 3) := Nat.pow_le_pow_right hB1 (by omega)
    have hB3 : B ^ 3 ≤ B ^ (E + 3) := Nat.pow_le_pow_right hB1 (by omega)
    have hB1p : B ≤ B ^ (E + 3) := Nat.le_self_pow (by omega) B
    have h1p : 1 ≤ B ^ (E + 3) := Nat.one_le_pow _ _ (by omega)
    have hloop : ∀ (k : Nat) (suf : List Word), k ≤ n + 1 →
        (encodeWordList suf).length ≤ (n + 1 - k) * (d n * (2 * n + 1)) →
        ∃ u ≤ k * (Tcap n + (K + 400) * B ^ (E + 3)),
          EvalLoopTo (tally k) (progReconstructLeStep pCnt pBit pCap) [tally n]
            (pairWord (encodeWordList suf) (tally k))
            (pairWord (encodeWordList ((List.range k).flatMap (sliceEq S) ++ suf)) []) u := by
      intro k
      induction k with
      | zero =>
        intro suf _ _
        refine ⟨0, by simp, ?_⟩
        have h0 : tally 0 = [] := rfl
        rw [h0]; simpa using evalLoopTo_nil _ _ _
      | succ k ih =>
        intro suf hk_le hsuf_l
        set enc := encodeWordList suf
        set acc := pairWord enc (tally (k + 1))
        have hacc_l : acc.length = 2 * enc.length + (k + 1) + 1 := by simp [acc, pairWord_length]
        set e0 := [true] :: acc :: [tally n]
        have hfst : EvalTo (.unary .fstW (.var 1)) e0 enc (1 + (acc.length + 1)) := by
          simpa [acc] using evalTo_fstVar 1 e0 acc rfl
        set e1 := enc :: e0
        have hsnd : EvalTo (.unary .sndW (.var 2)) e1 (tally (k + 1)) (1 + (acc.length + 1)) := by
          simpa [acc] using evalTo_sndVar 2 e1 acc rfl
        have htlK : EvalTo (.unary .tailW (.unary .sndW (.var 2))) e1 (tally k)
            (1 + (acc.length + 1) + 1) := by
          have htl : (tally (k + 1)).tail = tally k := rfl
          simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .tailW) hsnd
        set e2 := tally k :: e1
        rcases hpCap k with ⟨uCap, huCap, heCap⟩
        have hcallCap := evalTo_call1 (evalTo_var 0 e2) heCap
        rcases hSlicePoly k with ⟨uSl, huSl, heSl⟩
        have hcallSl := evalTo_call2 (evalTo_var 0 e2) hcallCap heSl
        set slEnc := encodeWordList (sliceEq S k)
        have happE := evalTo_binary (op := .appendW) hcallSl (evalTo_var 1 e2)
        have hpairO := evalTo_binary (op := .pairW) happE (evalTo_var 0 e2)
        have hstep := evalTo_letE hfst (evalTo_letE htlK hpairO)
        have hsl_le : slEnc.length ≤ d n * (2 * n + 1) := by
          have h1 := encodeWordList_length_le (ws := sliceEq S k) (m := n)
            (fun w hw => by have := ((mem_sliceEq S k w).mp hw).1; omega)
          have h2 : (sliceEq S k).length ≤ d n := le_trans (hDens k) (hd_mono k n (by omega))
          exact le_trans h1 (Nat.mul_le_mul_right _ h2)
        have hsuf_next : (encodeWordList (sliceEq S k ++ suf)).length ≤
            (n + 1 - k) * (d n * (2 * n + 1)) := by
          rw [encodeWordList_append, List.length_append]
          have hsub : n + 1 - k = n + 1 - (k + 1) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          simp only [slEnc, enc] at hsl_le hsuf_l ⊢
          omega
        rcases ih (sliceEq S k ++ suf) (by omega) hsuf_next with ⟨uR, huR, hrest⟩
        have hlist_eq : (List.range (k + 1)).flatMap (sliceEq S) ++ suf =
            (List.range k).flatMap (sliceEq S) ++ (sliceEq S k ++ suf) := by
          simp [List.range_succ, List.flatMap_append, List.append_assoc]
        have htl : tally (k + 1) = true :: tally k := rfl
        rw [htl, hlist_eq]
        refine ⟨_, ?_, evalLoopTo_cons
          (by simpa [progReconstructLeStep, evalWBinOp, e2, e1, e0, acc, enc, encodeWordList_append]
            using hstep) hrest⟩
        have hdk_le : d k ≤ d n := hd_mono k n (by omega)
        have huCap_le : uCap ≤ Tcap n := le_trans huCap (hT_mono k n (by omega))
        have huSl_le : uSl ≤ K * B ^ (E + 3) := by
          have h1 : (k + d k + 2) ^ E ≤ B ^ E := Nat.pow_le_pow_left (by omega) E
          exact le_trans huSl (Nat.mul_le_mul_left K (le_trans h1 hBE_1))
        have henc_B3 : enc.length ≤ 3 * B ^ 3 := by
          have h1 : (n + 1 - (k + 1)) * (d n * (2 * n + 1)) ≤ B * (B * (2 * B)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
          have h2 : B * (B * (2 * B)) = 2 * B ^ 3 := mul_mul_two_mul_eq B
          omega
        have hsl_B3 : slEnc.length ≤ 3 * B ^ 3 := by
          have h1 : d n * (2 * n + 1) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : B * (2 * B) = 2 * B ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
          have h3 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by omega)
          omega
        have hdist1 : (k + 1) * (Tcap n + (K + 400) * B ^ (E + 3)) =
            k * (Tcap n + (K + 400) * B ^ (E + 3)) + (Tcap n + (K + 400) * B ^ (E + 3)) := by
          rw [Nat.succ_mul]
        have hdist2 : (K + 400) * B ^ (E + 3) = K * B ^ (E + 3) + 400 * B ^ (E + 3) := by
          rw [Nat.add_mul]
        simp only [evalWBinOp, wBinOpCost, e2, e1, e0, tally_length,
          List.length_append, List.getD_cons_zero, List.getD_cons_succ, slEnc, enc] at *
        omega
    have htN1 : EvalTo (.unary (.consBit true) (.var 0)) [tally n] (tally (n + 1)) (1 + 1) := by
      have htl : true :: tally n = tally (n + 1) := rfl
      simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) (evalTo_var 0 [tally n])
    have hinit : EvalTo (.binary .pairW (.const []) (.unary (.consBit true) (.var 0))) [tally n]
        (pairWord (encodeWordList []) (tally (n + 1))) (1 + (1 + 1) + (0 + (n + 1) + 2)) := by
      simpa [evalWBinOp, wBinOpCost, encodeWordList] using
        evalTo_binary (op := .pairW) (evalTo_const [] [tally n]) htN1
    rcases hloop (n + 1) [] le_rfl (by simp [encodeWordList]) with ⟨uL, huL, hlp⟩
    have hsl_eq : (List.range (n + 1)).flatMap (sliceEq S) ++ [] = sliceLe S n := by
      simp [sliceLe_eq_flatMap]
    rw [hsl_eq] at hlp
    have hlp' := evalTo_loopBits htN1 hinit hlp
    have hout := evalTo_unary (op := .fstW) hlp'
    refine ⟨_, ?_, by simpa [progReconstructLe, evalWUnOp, wUnOpCost] using hout⟩
    have hfin_len : (encodeWordList (sliceLe S n)).length ≤ 3 * B ^ 3 := by
      have hlen_le : ∀ m ≤ n + 1, ((List.range m).flatMap (sliceEq S)).length ≤ m * d n := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
          have h1 := ih (by omega)
          have h2 : (sliceEq S m).length ≤ d n := le_trans (hDens m) (hd_mono m n (by omega))
          have h3 : (m + 1) * d n = m * d n + d n := by rw [Nat.succ_mul]
          omega
      have h1 := encodeWordList_length_le (ws := sliceLe S n) (m := n)
        (fun w hw => ((mem_sliceLe S n w).mp hw).1)
      have h2 : (sliceLe S n).length ≤ (n + 1) * d n := by
        rw [sliceLe_eq_flatMap]; exact hlen_le (n + 1) le_rfl
      have h3 : (sliceLe S n).length * (2 * n + 1) ≤ ((n + 1) * d n) * (2 * n + 1) :=
        Nat.mul_le_mul_right _ h2
      have h4 : ((n + 1) * d n) * (2 * n + 1) ≤ (B * B) * (2 * B) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have h5 : (B * B) * (2 * B) = 2 * B ^ 3 := by rw [Nat.mul_assoc]; exact mul_mul_two_mul_eq B
      omega
    have hdist_fin : (n + 1) * (Tcap n + (K + 500) * B ^ (E + 3)) =
        (n + 1) * (Tcap n + (K + 400) * B ^ (E + 3)) + (n + 1) * (100 * B ^ (E + 3)) := by
      have hK : (K + 500) * B ^ (E + 3) = (K + 400) * B ^ (E + 3) + 100 * B ^ (E + 3) := by
        rw [show K + 500 = K + 400 + 100 by omega, Nat.add_mul]
      rw [hK, ← Nat.add_assoc, Nat.mul_add]
    have h100_le : 100 * B ^ (E + 3) ≤ (n + 1) * (100 * B ^ (E + 3)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · refine ⟨call2 progListMem
        (call2 (progReconstructSlice pCnt pBit) (.unary .toUnaryLen (.var 0))
          (call1 pCap (.unary .toUnaryLen (.var 0))))
        (.var 0), fun x => ?_⟩
    set n := x.length
    set B := n + d n + 2
    have hB1 : 1 ≤ B := by omega
    have htoU : EvalTo (.unary .toUnaryLen (.var 0)) [x] (tally n) (1 + (n + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 [x])
    rcases hpCap n with ⟨uCap, huCap, heCap⟩
    have hcallCap := evalTo_call1 htoU heCap
    rcases hSlicePoly n with ⟨uSl, huSl, heSl⟩
    have hcallSl := evalTo_call2 htoU hcallCap heSl
    rcases evalTo_progListMem (sliceEq S n) x with ⟨uMem, huMem, heMem⟩
    have hcallMem := evalTo_call2 hcallSl (evalTo_var 0 [x]) heMem
    have hdec : decide (x ∈ sliceEq S n) = S x := by
      cases hSx : S x <;> simp [mem_sliceEq, hSx, n]
    rw [hdec] at hcallMem
    refine ⟨_, ?_, hcallMem⟩
    set enc := encodeWordList (sliceEq S n)
    have henc_le : enc.length ≤ d n * (2 * n + 1) := by
      have h1 := encodeWordList_length_le (ws := sliceEq S n) (m := n)
        (fun w hw => le_of_eq ((mem_sliceEq S n w).mp hw).1)
      have h2 : (sliceEq S n).length ≤ d n := hDens n
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have henc_B2 : enc.length ≤ 2 * B ^ 2 := by
      have hm : d n * (2 * n + 1) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
      have h2B : B * (2 * B) = 2 * B ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      exact le_trans henc_le (h2B ▸ hm)
    have henc_sq : enc.length * enc.length ≤ 4 * B ^ 4 := by
      calc enc.length * enc.length ≤ (2 * B ^ 2) * (2 * B ^ 2) := Nat.mul_le_mul henc_B2 henc_B2
        _ = 4 * B ^ 4 := by rw [← Nat.pow_two, Nat.mul_pow, ← pow_mul]
    have henc_n : enc.length * n ≤ 2 * B ^ 3 := by
      calc enc.length * n ≤ (2 * B ^ 2) * B := Nat.mul_le_mul henc_B2 (by omega)
        _ = 2 * B ^ 3 := by rw [Nat.mul_assoc, ← pow_succ]
    have huMem_B4 : uMem ≤ 150 * B ^ 4 + 20 := by
      have h1 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
      have h3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
      have hmul : enc.length * (15 * enc.length + x.length + 30) =
          15 * (enc.length * enc.length) + enc.length * n + 30 * enc.length := by
        simp only [n]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm enc.length 15, Nat.mul_comm enc.length 30]
      omega
    have hBE : B ^ E ≤ B ^ (E + 3) := Nat.pow_le_pow_right hB1 (by omega)
    have hB4 : B ^ 4 ≤ B ^ (E + 3) := Nat.pow_le_pow_right hB1 (by omega)
    have hB2 : B ^ 2 ≤ B ^ (E + 3) := Nat.pow_le_pow_right hB1 (by omega)
    have hB1p : B ≤ B ^ (E + 3) := Nat.le_self_pow (by omega) B
    have h1p : 1 ≤ B ^ (E + 3) := Nat.one_le_pow _ _ (by omega)
    have hdist1 : (K + 500) * (Tcap n + B ^ (E + 3)) =
        (K + 500) * Tcap n + K * B ^ (E + 3) + 500 * B ^ (E + 3) := by
      rw [Nat.mul_add, Nat.add_mul K 500, Nat.add_mul K 500, ← Nat.add_assoc]
    have hT_le : Tcap n ≤ (K + 500) * Tcap n := Nat.le_mul_of_pos_left _ (by omega)
    have huSl_le : uSl ≤ K * B ^ (E + 3) := le_trans huSl (Nat.mul_le_mul_left K hBE)
    dsimp only
    simp only [tally_length, List.getD_cons_zero]
    have hB_def : n + d n + 2 = B := rfl
    rw [hB_def]
    omega

/-- **Hartmanis–Yesha Key Reduction (`TALLY ∩ NP ⊆ P → ∀ S ∈ SPARSE ∩ NP, IsPPrintable S`):**
Instantiating `hy84_density_graded_printable_and_inDTIME` with `progPolyUnary` shows that if every
tally language in `NP` is in `P`, then every sparse language in `NP` is `P`-printable. -/
theorem hy84_tallyNP_subset_P_implies_sparseNP_pPrintable
    (hTallyP : ∀ T : Lang, IsTally T → InNP T → InP T) :
    ∀ S : Lang, IsSparse S → InNP S → IsPPrintable S := by
  intro S hSp hNP
  rcases (isSparse_iff_censusEq S).mp hSp with ⟨cs, ds, hDens⟩
  rcases evalTo_progPolyUnary cs ds with ⟨Cp, hCp⟩
  have hd_mono : ∀ a b, a ≤ b → cs * (a + 1) ^ ds ≤ cs * (b + 1) ^ ds := fun a b hab =>
    Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
  have hT_mono : ∀ a b, a ≤ b → Cp * (a + 1) ^ (ds + 3) ≤ Cp * (b + 1) ^ (ds + 3) := fun a b hab =>
    Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (by omega) (ds + 3))
  rcases hy84_density_graded_printable_and_inDTIME hTallyP hNP hDens hd_mono hT_mono hCp
    with ⟨pPrint, C, D, hPrint, _⟩
  refine ⟨pPrint, Cp + C * (cs + 3) ^ D + 10, (ds + 3) + (ds + 1) * D + 2, fun n => ?_⟩
  rcases hPrint n with ⟨u, hu, he⟩
  refine ⟨u, ?_, he⟩
  set m := n + 1
  have hm1 : 1 ≤ m := by omega
  have hbase : n + cs * m ^ ds + 2 ≤ (cs + 3) * m ^ (ds + 1) := by
    have h1 : m ≤ m ^ (ds + 1) := Nat.le_self_pow (by omega) m
    have h2 : m ^ ds ≤ m ^ (ds + 1) := Nat.pow_le_pow_right hm1 (by omega)
    have h3 : cs * m ^ ds ≤ cs * m ^ (ds + 1) := Nat.mul_le_mul_left cs h2
    rw [Nat.add_mul]; omega
  have hpowD : (n + cs * m ^ ds + 2) ^ D ≤ (cs + 3) ^ D * m ^ ((ds + 1) * D) := by
    calc (n + cs * m ^ ds + 2) ^ D ≤ ((cs + 3) * m ^ (ds + 1)) ^ D := Nat.pow_le_pow_left hbase D
      _ = (cs + 3) ^ D * (m ^ (ds + 1)) ^ D := Nat.mul_pow _ _ _
      _ = (cs + 3) ^ D * m ^ ((ds + 1) * D) := by rw [← pow_mul]
  let E_tot := (ds + 3) + (ds + 1) * D + 2
  have he1 := Nat.pow_le_pow_right hm1 (show ds + 3 ≤ E_tot - 1 by simp only [E_tot]; omega)
  have he2 := Nat.pow_le_pow_right hm1 (show (ds + 1) * D ≤ E_tot - 1 by simp only [E_tot]; omega)
  have hinner : Cp * m ^ (ds + 3) + C * (n + cs * m ^ ds + 2) ^ D ≤
      (Cp + C * (cs + 3) ^ D + 10) * m ^ (E_tot - 1) := by
    have ha := Nat.mul_le_mul_left Cp he1
    have hb : C * (n + cs * m ^ ds + 2) ^ D ≤ (C * (cs + 3) ^ D) * m ^ (E_tot - 1) := by
      calc C * (n + cs * m ^ ds + 2) ^ D ≤ C * ((cs + 3) ^ D * m ^ ((ds + 1) * D)) :=
            Nat.mul_le_mul_left C hpowD
        _ = (C * (cs + 3) ^ D) * m ^ ((ds + 1) * D) := by rw [← Nat.mul_assoc]
        _ ≤ (C * (cs + 3) ^ D) * m ^ (E_tot - 1) := Nat.mul_le_mul_left _ he2
    simp only [Nat.add_mul]; omega
  have hmul : m * ((Cp + C * (cs + 3) ^ D + 10) * m ^ (E_tot - 1)) =
      (Cp + C * (cs + 3) ^ D + 10) * m ^ E_tot := by
    rw [Nat.mul_left_comm, mul_comm m, ← pow_succ, show E_tot - 1 + 1 = E_tot by simp only [E_tot]; omega]
  calc u ≤ m * (Cp * m ^ (ds + 3) + C * (n + cs * m ^ ds + 2) ^ D) := hu
    _ ≤ m * ((Cp + C * (cs + 3) ^ D + 10) * m ^ (E_tot - 1)) := Nat.mul_le_mul_left m hinner
    _ = (Cp + C * (cs + 3) ^ D + 10) * m ^ E_tot := hmul

/-- **Flagship Theorem 1 (Hartmanis–Yesha 1984 Four-Way Collapse Equivalence):**
Over the concrete clocked word machine `WProg`, the following four statements are equivalent:
1. `E = NE` (`∀ L, InNE L → InE L`),
2. Every tally language in `NP` is in `P` (`∀ T, IsTally T → InNP T → InP T`),
3. Every sparse language in `NP` is `P`-printable (`∀ S, IsSparse S → InNP S → IsPPrintable S`),
4. Every sparse language in `NP` is in `P` (`∀ S, IsSparse S → InNP S → InP S`). -/
theorem hy84_four_way_collapse :
    ((∀ L : Lang, InNE L → InE L) ↔ (∀ T : Lang, IsTally T → InNP T → InP T)) ∧
    ((∀ T : Lang, IsTally T → InNP T → InP T) ↔
      (∀ S : Lang, IsSparse S → InNP S → IsPPrintable S)) ∧
    ((∀ S : Lang, IsSparse S → InNP S → IsPPrintable S) ↔
      (∀ S : Lang, IsSparse S → InNP S → InP S)) ∧
    ((∀ S : Lang, IsSparse S → InNP S → InP S) ↔ (∀ L : Lang, InNE L → InE L)) := by
  have h12 : (∀ L : Lang, InNE L → InE L) → (∀ T : Lang, IsTally T → InNP T → InP T) :=
    e_eq_ne_implies_tallyNP_subset_P
  have h23 : (∀ T : Lang, IsTally T → InNP T → InP T) →
      (∀ S : Lang, IsSparse S → InNP S → IsPPrintable S) :=
    hy84_tallyNP_subset_P_implies_sparseNP_pPrintable
  have h34 : (∀ S : Lang, IsSparse S → InNP S → IsPPrintable S) →
      (∀ S : Lang, IsSparse S → InNP S → InP S) :=
    fun h S hSp hNP => isPPrintable_implies_inP (h S hSp hNP)
  have h41 : (∀ S : Lang, IsSparse S → InNP S → InP S) → (∀ L : Lang, InNE L → InE L) :=
    sparseNP_subset_P_implies_e_eq_ne
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
         ⟨h23, fun h => h12 (h41 (h34 h))⟩,
         ⟨h34, fun h => h23 (h12 (h41 h))⟩,
         ⟨h41, fun h => h34 (h23 (h12 h))⟩⟩

/-- Direct corollary of `hy84_four_way_collapse`: `P = NP` implies `E = NE`. -/
theorem hy84_P_eq_NP_implies_E_eq_NE (hPNP : ∀ L : Lang, InNP L → InP L) :
    ∀ L : Lang, InNE L → InE L :=
  tallyNP_subset_P_implies_e_eq_ne (fun T _ hNP => hPNP T hNP)

/-- Direct contrapositive corollary: there exists a sparse language in `NP \ P` if and only if
`E ≠ NE` (i.e., there exists a language in `NE \ E`). -/
theorem hy84_exists_sparse_in_NP_diff_P_iff_E_ne_NE :
    (∃ S : Lang, IsSparse S ∧ InNP S ∧ ¬ InP S) ↔ (∃ L : Lang, InNE L ∧ ¬ InE L) := by
  have h := hy84_four_way_collapse.2.2.2
  constructor
  · intro ⟨S, hSp, hNP, hnP⟩
    by_contra hno
    push Not at hno
    exact hnP (h.mpr hno S hSp hNP)
  · intro ⟨L, hNE, hnE⟩
    by_contra hno
    push Not at hno
    exact hnE (h.mp hno L hNE)

/-- Logarithmic-density specialization: under `E = NE`, every `IsLogSparse` language in `NP` is
both `P`-printable and in `P`. -/
theorem hy84_logSparse_NP_printable_of_E_eq_NE
    (hENE : ∀ L : Lang, InNE L → InE L) {S : Lang} (hLog : IsLogSparse S) (hNP : InNP S) :
    IsPPrintable S ∧ InP S := by
  have hPrint := hy84_four_way_collapse.2.1.mp (hy84_four_way_collapse.1.mp hENE)
    S (isLogSparse_implies_isSparse hLog) hNP
  exact ⟨hPrint, isPPrintable_implies_inP hPrint⟩

end PNP.HY84
