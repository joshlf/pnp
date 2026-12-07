/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesFixedDivisorCore

/-!
# Buss & Clote (1996) Fixed-Divisor Cutting Planes Equivalence (`CP_q ≡_p CP` for All `q ≥ 2`)

This module proves **Buss & Clote's (1996) Fixed-Divisor Equivalence Theorem**, resolving
Krajíček's open question on whether restricting Chvátal–Gomory division to a fixed integer divisor
`q ≥ 2` (in particular binary division `CP_2`) weakens Cutting Planes:

1. **Buss–Clote Binary-Approximation Rounding Lemma (`Section 1`):**
   - Given any valid Cutting Planes division step `∑ (d · a_i) x_i ≥ b ⊢ ∑ a_i x_i ≥ ⌈b / d⌉`
     (`d ≥ 2`) and any fixed integer modulus `q ≥ 2`, splits cleanly on `β := ⌈b / d⌉` versus
     the positive-coefficient sum `A_+ := ∑_{a_i > 0} a_i`:
     - **Immediate Contradiction Case (`A_+ < β`):** adding `|c_i|` multiples of `x_i ≥ 0`
       (for `c_i < 0`) and `-x_i ≥ -1` (for `c_i ≥ 0`) eliminates every variable and derives
       `0 ≥ b - d · A_+ ≥ 1` directly in `3 * n` steps with zero divisions (`directContraSteps`).
     - **Approximation Rounding Case (`β ≤ A_+`):** chooses `k := Nat.log q (d² · (A + 1)) + 1`
       where `A = ∑ |a_i|`, sets `M := ⌊q^k / d⌋` and `r := q^k mod d < d`, scales the premise by
       `M`, adjusts every coefficient `M · d · a_i` to `q^k · a_i` via `r · |a_i|` multiples of
       Boolean axioms `x_i ≥ 0` / `-x_i ≥ -1`, applies `k` steps of `CP_q` division by `q`
       (`cpFixedDiv_div_pow`), and weakens any excess RHS (`≤ |b|`) down to exact `β` via `0 ≥ -1`
       (`bussCloteDivSteps`).

2. **Full Proof Compiler `cp_to_cpFixedDiv` & Simultaneous Cost Accounting (`Section 2`):**
   - Handles `n = 0` directly via 1-step empty-clause refutation and `0 < n` via sequential trace
     compilation with early-contradiction exit (`compileCPSteps`).
   - Proves simultaneous explicit bounds on line count (`≤ 8 * (bitSize + n + 2)²`), binary
     bit-size (`≤ 200 * natBitLen q * (bitSize + n + 2)⁴`), and unary weight
     (`≤ 100 * q * (unarySize + n + 2)⁶`) of the compiled `CP_q` refutation
     (`cp_to_cpFixedDiv_spec`).

3. **Unconditional Polynomial Equivalence & All-Divisor Collapse (`Section 3`):**
   - **`cpFixedDivBit_p_simulates_cpBit` & `cp_p_equiv_cpFixedDiv_bit`:** for every `q ≥ 2`,
     `CP_q ≡_p CP` in binary bit-size (`cpFixedDivBitSystem q` and `bitCuttingPlanesSystem`).
   - **`cpFixedDivUnary_p_simulates_cpUnary` & `cp_p_equiv_cpFixedDiv_unary`:** for every `q ≥ 2`,
     `CP*_q ≡_p CP*` in unary weight (`cpFixedDivUnarySystem q` and `unaryCPWeightSystem`).
   - **`cp2_p_equiv_cp_bit` & `cp2_p_equiv_cp_unary`:** binary-division `CP_2 ≡_p CP` and
     `CP*_2 ≡_p CP*`.
   - **`cpFixedDiv_all_divisor_collapse`:** for all `q₁, q₂ ≥ 2`, `CP_{q₁} ≡_p CP_{q₂} ≡_p CP` in
     both binary bit-size and unary weight.

## References

- Samuel R. Buss and Peter Clote, *Cutting planes, connectivity, and threshold logic*,
  Archive for Mathematical Logic **35**(1):33–62, 1996 (`doi:10.1007/bf01845704`).
- Jan Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Cambridge University Press, 1995.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussCloteCPDivisorEquiv

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.StabbingPlanes
open PNP.DisjunctiveCuttingPlanes
open PNP.TC0Frege
open PNP.CuttingPlanesFixedDivisorCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Buss–Clote Approximation Arithmetic & Single-Division Gadgets -/

/-- Sum of `|f v|` over `v ∈ vs`. -/
def coeffAbsSum {n : Nat} (f : Fin n → Int) (vs : List (Fin n)) : Nat :=
  vs.foldl (fun acc v => acc + (f v).natAbs) 0

/-- Sum of `|f v|` over coordinates with `0 ≤ f v`. -/
def coeffPosSum {n : Nat} (f : Fin n → Int) (vs : List (Fin n)) : Nat :=
  vs.foldl (fun acc v => acc + if 0 ≤ f v then (f v).natAbs else 0) 0

/-- Sum of `|f v|` over coordinates with `f v < 0`. -/
def coeffNegSum {n : Nat} (f : Fin n → Int) (vs : List (Fin n)) : Nat :=
  vs.foldl (fun acc v => acc + if 0 ≤ f v then 0 else (f v).natAbs) 0

private theorem foldl_nat_shift {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (a b : Nat),
      xs.foldl (fun acc x => acc + g x) (a + b) = a + xs.foldl (fun acc x => acc + g x) b
  | [], _, _ => rfl
  | x :: xs, a, b => by
      simp only [List.foldl_cons, Nat.add_assoc]
      exact foldl_nat_shift g xs a (b + g x)

private theorem foldl_nat_add_split {α : Type} (g₁ g₂ : α → Nat) :
    ∀ (xs : List α) (i₁ i₂ : Nat),
      xs.foldl (fun acc x => acc + (g₁ x + g₂ x)) (i₁ + i₂) =
        xs.foldl (fun acc x => acc + g₁ x) i₁ + xs.foldl (fun acc x => acc + g₂ x) i₂
  | [], _, _ => rfl
  | x :: xs, i₁, i₂ => by
      simp only [List.foldl_cons]
      have h : i₁ + i₂ + (g₁ x + g₂ x) = (i₁ + g₁ x) + (i₂ + g₂ x) := by omega
      rw [h]
      exact foldl_nat_add_split g₁ g₂ xs (i₁ + g₁ x) (i₂ + g₂ x)

/-- Exact partition `coeffPosSum f vs + coeffNegSum f vs = coeffAbsSum f vs`. -/
theorem coeffPosSum_add_coeffNegSum {n : Nat} (f : Fin n → Int) (vs : List (Fin n)) :
    coeffPosSum f vs + coeffNegSum f vs = coeffAbsSum f vs := by
  dsimp only [coeffPosSum, coeffNegSum, coeffAbsSum]
  have h := foldl_nat_add_split
    (fun v : Fin n => if 0 ≤ f v then (f v).natAbs else 0)
    (fun v : Fin n => if 0 ≤ f v then 0 else (f v).natAbs) vs 0 0
  rw [Nat.add_zero] at h
  rw [← h]
  congr 1
  funext acc v
  split_ifs <;> omega

/-- `intSum vs (fun v => if 0 ≤ f v then 0 else ((r * (f v).natAbs : Nat) : Int))` equals
`(r : Int) * (coeffNegSum f vs : Int)`. -/
theorem intSum_negPart_eq {n : Nat} (f : Fin n → Int) (r : Nat) (vs : List (Fin n)) :
    intSum vs (fun v => if decide (0 ≤ f v) then (0 : Int) else ((r * (f v).natAbs : Nat) : Int)) =
      (r : Int) * (coeffNegSum f vs : Int) := by
  dsimp only [coeffNegSum]
  induction vs with
  | nil => simp [intSum_nil]
  | cons v vs ih =>
      rw [intSum_cons, ih]
      simp only [List.foldl_cons, Nat.zero_add]
      have hsh := foldl_nat_shift (fun w : Fin n => if 0 ≤ f w then 0 else (f w).natAbs)
        vs (if 0 ≤ f v then 0 else (f v).natAbs) 0
      rw [Nat.add_zero] at hsh
      rw [hsh, Int.natCast_add, Int.mul_add]
      by_cases h0 : 0 ≤ f v
      · simp only [h0, decide_true, ↓reduceIte, Nat.cast_zero, Int.mul_zero]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]

/-- `intSum vs (fun v => if decide (f v < 0) then 0 else ((f v).natAbs : Int))` equals
`(coeffPosSum f vs : Int)`. -/
theorem intSum_posPart_eq {n : Nat} (f : Fin n → Int) (vs : List (Fin n)) :
    intSum vs (fun v => if decide (f v < 0) then (0 : Int) else ((f v).natAbs : Int)) =
      (coeffPosSum f vs : Int) := by
  dsimp only [coeffPosSum]
  induction vs with
  | nil => simp [intSum_nil]
  | cons v vs ih =>
      rw [intSum_cons, ih]
      simp only [List.foldl_cons, Nat.zero_add]
      have hsh := foldl_nat_shift (fun w : Fin n => if 0 ≤ f w then (f w).natAbs else 0)
        vs (if 0 ≤ f v then (f v).natAbs else 0) 0
      rw [Nat.add_zero] at hsh
      rw [hsh, Int.natCast_add]
      by_cases hlt : f v < 0
      · have hnot : ¬ (0 ≤ f v) := by omega
        simp only [hlt, hnot, decide_true, ↓reduceIte, Nat.cast_zero]
      · have hge : 0 ≤ f v := by omega
        simp only [hlt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Scaling a coefficient function by `d > 0` scales `coeffPosSum` by `d`. -/
theorem coeffPosSum_mul_div {n : Nat} (l : CPLineq n) {d : Nat} (hd : 0 < d)
    (hdiv : ∀ v : Fin n, l.coeffs v % (d : Int) = 0) (vs : List (Fin n)) :
    coeffPosSum l.coeffs vs = d * coeffPosSum (fun v => l.coeffs v / (d : Int)) vs := by
  dsimp only [coeffPosSum]
  induction vs with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      have hsh1 := foldl_nat_shift (fun w : Fin n => if 0 ≤ l.coeffs w then (l.coeffs w).natAbs else 0)
        vs (if 0 ≤ l.coeffs v then (l.coeffs v).natAbs else 0) 0
      have hsh2 := foldl_nat_shift
        (fun w : Fin n => if 0 ≤ l.coeffs w / (d : Int) then (l.coeffs w / (d : Int)).natAbs else 0)
        vs (if 0 ≤ l.coeffs v / (d : Int) then (l.coeffs v / (d : Int)).natAbs else 0) 0
      rw [Nat.add_zero] at hsh1 hsh2
      rw [hsh1, hsh2, ih, Nat.mul_add]
      have hed := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
      rw [hdiv v, Int.add_zero] at hed
      set a := l.coeffs v / (d : Int)
      have hc : l.coeffs v = (d : Int) * a := hed.symm
      have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
      have hsign : (0 ≤ l.coeffs v) ↔ (0 ≤ a) := by
        rw [hc]
        exact ⟨fun h => Int.nonneg_of_mul_nonneg_right h hd0,
               fun h => Int.mul_nonneg (Int.le_of_lt hd0) h⟩
      have habs : (l.coeffs v).natAbs = d * a.natAbs := by
        rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
      by_cases ha : 0 ≤ a
      · have hl : 0 ≤ l.coeffs v := hsign.mpr ha
        simp only [ha, hl, ↓reduceIte, habs]
      · have hl : ¬ (0 ≤ l.coeffs v) := fun h => ha (hsign.mp h)
        simp only [ha, hl, ↓reduceIte, Nat.mul_zero]

/-- `coeffAbsSum l.coeffs (List.finRange n) + 1 ≤ cplineqUnaryWeight l`. -/
theorem coeffAbsSum_le_unaryWeight {n : Nat} (l : CPLineq n) :
    coeffAbsSum l.coeffs (List.finRange n) + 1 ≤ cplineqUnaryWeight l := by
  dsimp only [coeffAbsSum, cplineqUnaryWeight]
  have h := foldl_nat_shift (fun v : Fin n => (l.coeffs v).natAbs) (List.finRange n)
    (l.rhs.natAbs + 1) 0
  rw [Nat.add_zero] at h
  rw [h]; omega

/-- `natBitLen (coeffAbsSum l.coeffs (List.finRange n)) ≤ lineqBitSize l`. -/
theorem natBitLen_coeffAbsSum_le_bitSize {n : Nat} (l : CPLineq n) :
    natBitLen (coeffAbsSum l.coeffs (List.finRange n)) ≤ lineqBitSize l := by
  dsimp only [coeffAbsSum, lineqBitSize]
  suffices h : ∀ (vs : List (Fin n)) (s b : Nat),
      natBitLen s ≤ b →
      natBitLen (vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) s) ≤
        vs.foldl (fun acc v => acc + natBitLen (l.coeffs v).natAbs) b by
    exact h (List.finRange n) 0 (natBitLen l.rhs.natAbs)
      (by dsimp only [natBitLen]; simp only [↓reduceIte]; exact natBitLen_pos _)
  intro vs
  induction vs with
  | nil => intro s b hsb; exact hsb
  | cons v vs ih =>
      intro s b hsb
      simp only [List.foldl_cons]
      apply ih
      exact Nat.le_trans (natBitLen_add_le s (l.coeffs v).natAbs) (Nat.add_le_add_right hsb _)

/-- Every coordinate coefficient magnitude `(l.coeffs v).natAbs` is at most `coeffAbsSum l.coeffs`. -/
theorem natAbs_coeff_le_coeffAbsSum {n : Nat} (f : Fin n → Int) (v : Fin n) :
    (f v).natAbs ≤ coeffAbsSum f (List.finRange n) := by
  dsimp only [coeffAbsSum]
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  suffices h : ∀ (ws : List (Fin n)) (init : Nat), v ∈ ws →
      (f v).natAbs ≤ ws.foldl (fun acc w => acc + (f w).natAbs) init from h _ 0 hmem
  intro ws init hm
  induction ws generalizing init with
  | nil => cases hm
  | cons z zs ihz =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · have hge : ∀ (us : List (Fin n)) (j : Nat),
            j ≤ us.foldl (fun acc w => acc + (f w).natAbs) j := by
          intro us j
          induction us generalizing j with
          | nil => exact Nat.le_refl _
          | cons u us' ihu => exact Nat.le_trans (Nat.le_add_right _ _) (ihu _)
        exact Nat.le_trans (Nat.le_add_left _ _) (hge zs _)
      · exact ihz _ htl

/-- **Buss–Clote (1996) Core Approximation Inequality (`bussClote_approx_rhs_ge`):**
For `q ≥ 2`, `d ≥ 1`, `A_+ + A_- = A`, `β = ceilDiv b d ≤ A_+`, and
`k := Nat.log q (d * d * (A + 1)) + 1`, letting `M := q ^ k / d` and `r := q ^ k % d`,
the adjusted right-hand side `B' := M * b - r * A_-` satisfies:
`β ≤ ceilDiv B' (q ^ k)`, `(ceilDiv B' (q ^ k) - β).toNat ≤ b.natAbs`, and
`q ^ k ≤ q * (d * d * (A + 1))`. -/
theorem bussClote_approx_rhs_ge {q d Apos Aneg : Nat} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (b : Int) (hbeta_le : ceilDiv b d ≤ (Apos : Int)) :
    let A := Apos + Aneg
    let k := Nat.log q (d * d * (A + 1)) + 1
    let M := q ^ k / d
    let r := q ^ k % d
    let B' : Int := (M : Int) * b - (r : Int) * (Aneg : Int)
    ceilDiv b d ≤ ceilDiv B' (q ^ k) ∧
    (ceilDiv B' (q ^ k) - ceilDiv b d).toNat ≤ b.natAbs ∧
    q ^ k ≤ q * (d * d * (A + 1)) := by
  intro A k M r B'
  have hq1 : 1 < q := by omega
  have hq0 : 0 < q := by omega
  have hqk_pos : 0 < q ^ k := Nat.pow_pos hq0
  have hm_pos : 0 < d * d * (A + 1) := Nat.mul_pos (Nat.mul_pos hd hd) (Nat.succ_pos A)
  have hm_lt : d * d * (A + 1) < q ^ k := Nat.lt_pow_succ_log_self hq1 (d * d * (A + 1))
  have hqk_le : q ^ k ≤ q * (d * d * (A + 1)) := by
    dsimp only [k]
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q (Nat.ne_of_gt hm_pos))
  have hdiv_mod : M * d + r = q ^ k := by
    dsimp only [M, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod (q ^ k) d
  have hr_lt : r < d := Nat.mod_lt (q ^ k) hd
  have hM_ge : d * (A + 1) ≤ M := by
    dsimp only [M]
    rw [Nat.le_div_iff_mul_le hd]
    have heq : d * (A + 1) * d = d * d * (A + 1) := by rw [Nat.mul_right_comm]
    omega
  set β := ceilDiv b d
  have hge_beta : β ≤ ceilDiv B' (q ^ k) := by
    rw [le_ceilDiv_iff hqk_pos]
    have hb_gt : (d : Int) * (β - 1) < b := (le_ceilDiv_iff hd).mp (Int.le_refl β)
    have hb_ge : (d : Int) * (β - 1) + 1 ≤ b := by omega
    have hMb : (M : Int) * ((d : Int) * (β - 1) + 1) ≤ (M : Int) * b :=
      Int.mul_le_mul_of_nonneg_left hb_ge (Int.natCast_nonneg M)
    have hqk_cast : (q ^ k : Int) = (M : Int) * (d : Int) + (r : Int) := by
      exact_mod_cast hdiv_mod.symm
    have hM_gt_rA : (r : Int) * ((Aneg : Int) + β - 1) < (M : Int) := by
      have hsum_le : (Aneg : Int) + β - 1 ≤ (A : Int) := by dsimp only [A]; omega
      have hr_nn : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
      have hrA_le : (r : Int) * ((Aneg : Int) + β - 1) ≤ (r : Int) * (A : Int) :=
        Int.mul_le_mul_of_nonneg_left hsum_le hr_nn
      have hrA_lt : r * A < M := by
        have h1 : r * A ≤ d * A := Nat.mul_le_mul_right A (Nat.le_of_lt hr_lt)
        have h2 : d * A + d = d * (A + 1) := by
          have := Nat.mul_add d A 1; rw [Nat.mul_one] at this; exact this.symm
        omega
      have hrA_lt_int : (r : Int) * (A : Int) < (M : Int) := by exact_mod_cast hrA_lt
      omega
    have hexp1 : (M : Int) * ((d : Int) * (β - 1) + 1) =
        (M : Int) * (d : Int) * (β - 1) + (M : Int) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have hqk_eq : ((q ^ k : Nat) : Int) = (M : Int) * (d : Int) + (r : Int) := by
      exact_mod_cast hdiv_mod.symm
    have hexp2 : ((q ^ k : Nat) : Int) * (β - 1) =
        (M : Int) * (d : Int) * (β - 1) + (r : Int) * (β - 1) := by
      rw [hqk_eq, Int.add_mul]
    have hexp3 : (r : Int) * ((Aneg : Int) + β - 1) =
        (r : Int) * (Aneg : Int) + (r : Int) * (β - 1) := by
      have : (Aneg : Int) + β - 1 = (Aneg : Int) + (β - 1) := by omega
      rw [this, Int.mul_add]
    dsimp only [B']
    omega
  have hslack : (ceilDiv B' (q ^ k) - β).toNat ≤ b.natAbs := by
    have hb_le : b ≤ (d : Int) * β := (ceilDiv_le_iff hd).mp (Int.le_refl β)
    by_cases hβ : 0 ≤ β
    · have hB'_le : B' ≤ (q ^ k : Int) * β := by
        have h1 : (M : Int) * b ≤ (M : Int) * ((d : Int) * β) :=
          Int.mul_le_mul_of_nonneg_left hb_le (Int.natCast_nonneg M)
        have h2 : (M : Int) * ((d : Int) * β) = ((M * d : Nat) : Int) * β := by
          rw [Int.natCast_mul, Int.mul_assoc]
        have h3 : ((M * d : Nat) : Int) * β ≤ (q ^ k : Int) * β :=
          Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (show M * d ≤ q ^ k by omega)) hβ
        have hrA_nn : (0 : Int) ≤ (r : Int) * (Aneg : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg Aneg)
        dsimp only [B']; omega
      have hceil_le : ceilDiv B' (q ^ k) ≤ β := (ceilDiv_le_iff hqk_pos).mpr hB'_le
      omega
    · have hβ_neg : β ≤ 0 := by omega
      have hb_le0 : b ≤ 0 := by
        have h1 : (d : Int) * β ≤ (d : Int) * 0 :=
          Int.mul_le_mul_of_nonneg_left hβ_neg (Int.natCast_nonneg d)
        rw [Int.mul_zero] at h1; omega
      have hB'_le0 : B' ≤ 0 := by
        have h1 : (M : Int) * b ≤ (M : Int) * 0 :=
          Int.mul_le_mul_of_nonneg_left hb_le0 (Int.natCast_nonneg M)
        rw [Int.mul_zero] at h1
        have hrA_nn : (0 : Int) ≤ (r : Int) * (Aneg : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg Aneg)
        dsimp only [B']; omega
      have hceil_le0 : ceilDiv B' (q ^ k) ≤ 0 := by
        rw [ceilDiv_le_iff hqk_pos, Int.mul_zero]; exact hB'_le0
      have hβ_abs : β.natAbs ≤ b.natAbs := ceilDiv_natAbs_le b hd
      omega
  exact ⟨hge_beta, hslack, hqk_le⟩

/-! ### Bit-Size and Unary-Weight Bounds for Box Adjustments -/

/-- Clean bit-size upper bound for `boxDeltaIneq v isPos δ`: at most `n + 2 * natBitLen δMax`. -/
theorem lineqBitSize_boxDeltaIneq_le {n : Nat} (v : Fin n) (isPos : Bool) {δ δMax : Nat}
    (hδ : δ ≤ δMax) :
    lineqBitSize (boxDeltaIneq v isPos δ) ≤ n + 2 * natBitLen δMax := by
  have hsc : ∀ (w : Fin n),
      natBitLen ((boxDeltaIneq v isPos δ).coeffs w).natAbs ≤
        if w == v then natBitLen δMax else 1 := by
    intro w
    dsimp only [boxDeltaIneq, CPLineq.scale, spBoxNonneg, spBoxUpper]
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> cases h : (w == v) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_neg, Int.mul_one,
        Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_natCast]
    · decide
    · exact natBitLen_mono hδ
    · decide
    · exact natBitLen_mono hδ
  have hr_sc : natBitLen (boxDeltaIneq v isPos δ).rhs.natAbs ≤ natBitLen δMax := by
    dsimp only [boxDeltaIneq, CPLineq.scale, spBoxNonneg, spBoxUpper]
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_neg,
      Int.mul_one, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_natCast]
    · exact natBitLen_mono hδ
    · exact natBitLen_pos _
  have hfold_le : ∀ (ws : List (Fin n)) (init : Nat), ws.Nodup →
      ws.foldl (fun acc w => acc + natBitLen ((boxDeltaIneq v isPos δ).coeffs w).natAbs) init ≤
        init + ws.length + natBitLen δMax := by
    intro ws init hnd
    induction ws generalizing init with
    | nil => simp
    | cons z zs ihz =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, List.length_cons]
        by_cases hzv : z = v
        · subst hzv
          have hz := hsc z
          have hbt : (z == z) = true := decide_eq_true rfl
          rw [hbt] at hz; simp only [↓reduceIte] at hz
          have hrest : ∀ (us : List (Fin n)) (j : Nat), z ∉ us →
              us.foldl (fun acc w => acc + natBitLen ((boxDeltaIneq z isPos δ).coeffs w).natAbs) j ≤
                j + us.length := by
            intro us j hzu
            induction us generalizing j with
            | nil => simp
            | cons u us' ihu =>
                simp only [List.foldl_cons, List.length_cons]
                have hne : u ≠ z := fun h => hzu (h ▸ List.mem_cons_self)
                have hu := hsc u
                have hbf : (u == z) = false := decide_eq_false hne
                rw [hbf] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu
                have := ihu (j + natBitLen ((boxDeltaIneq z isPos δ).coeffs u).natAbs)
                  (fun h => hzu (List.mem_cons_of_mem _ h))
                omega
          have h2 := hrest zs (init + natBitLen ((boxDeltaIneq z isPos δ).coeffs z).natAbs) hnot
          omega
        · have hz := hsc z
          have hbf : (z == v) = false := decide_eq_false hzv
          rw [hbf] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
          have h2 := ihz (init + natBitLen ((boxDeltaIneq v isPos δ).coeffs z).natAbs) hnd'
          omega
  dsimp only [lineqBitSize]
  have h1 := hfold_le (List.finRange n)
    (natBitLen (boxDeltaIneq v isPos δ).rhs.natAbs) (List.nodup_finRange n)
  rw [List.length_finRange] at h1
  omega

/-- Clean unary-weight upper bound for `boxDeltaIneq v isPos δ`: at most `2 * δMax + 1`. -/
theorem cplineqUnaryWeight_boxDeltaIneq_le {n : Nat} (v : Fin n) (isPos : Bool) {δ δMax : Nat}
    (hδ : δ ≤ δMax) :
    cplineqUnaryWeight (boxDeltaIneq v isPos δ) ≤ 2 * δMax + 1 := by
  have hsc : ∀ (w : Fin n),
      ((boxDeltaIneq v isPos δ).coeffs w).natAbs ≤ if w == v then δMax else 0 := by
    intro w
    dsimp only [boxDeltaIneq, CPLineq.scale, spBoxNonneg, spBoxUpper]
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> cases h : (w == v) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_neg, Int.mul_one,
        Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_natCast]
    · exact Nat.le_refl 0
    · exact hδ
    · exact Nat.le_refl 0
    · exact hδ
  have hr_sc : (boxDeltaIneq v isPos δ).rhs.natAbs ≤ δMax := by
    dsimp only [boxDeltaIneq, CPLineq.scale, spBoxNonneg, spBoxUpper]
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_neg,
      Int.mul_one, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_natCast]
    · exact hδ
    · exact Nat.zero_le _
  have hfold_le : ∀ (ws : List (Fin n)) (init : Nat), ws.Nodup →
      ws.foldl (fun acc w => acc + ((boxDeltaIneq v isPos δ).coeffs w).natAbs) init ≤ init + δMax := by
    intro ws init hnd
    induction ws generalizing init with
    | nil => simp
    | cons z zs ihz =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons]
        by_cases hzv : z = v
        · subst hzv
          have hz := hsc z
          have hbt : (z == z) = true := decide_eq_true rfl
          rw [hbt] at hz; simp only [↓reduceIte] at hz
          have hrest : ∀ (us : List (Fin n)) (j : Nat), z ∉ us →
              us.foldl (fun acc w => acc + ((boxDeltaIneq z isPos δ).coeffs w).natAbs) j = j := by
            intro us j hzu
            induction us generalizing j with
            | nil => rfl
            | cons u us' ihu =>
                simp only [List.foldl_cons]
                have hne : u ≠ z := fun h => hzu (h ▸ List.mem_cons_self)
                have hu := hsc u
                have hbf : (u == z) = false := decide_eq_false hne
                rw [hbf] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu
                have h0 : ((boxDeltaIneq z isPos δ).coeffs u).natAbs = 0 := by omega
                rw [h0, Nat.add_zero]
                exact ihu j (fun h => hzu (List.mem_cons_of_mem _ h))
          rw [hrest zs _ hnot]; omega
        · have hz := hsc z
          have hbf : (z == v) = false := decide_eq_false hzv
          rw [hbf] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
          have h0 : ((boxDeltaIneq v isPos δ).coeffs z).natAbs = 0 := by omega
          rw [h0, Nat.add_zero]
          exact ihz init hnd'
  dsimp only [cplineqUnaryWeight]
  have h1 := hfold_le (List.finRange n) ((boxDeltaIneq v isPos δ).rhs.natAbs + 1) (List.nodup_finRange n)
  omega

/-- Bit-size and unary-weight bounds for `boxAdjustFold`. -/
theorem boxAdjustFold_size_bounds {n : Nat} (isPos : Fin n → Bool) (δ : Fin n → Nat)
    (δMax : Nat) (hδ : ∀ v : Fin n, δ v ≤ δMax) :
    ∀ (vs : List (Fin n)) (acc : CPLineq n),
      lineqBitSize (boxAdjustFold isPos δ acc vs) ≤
        lineqBitSize acc + vs.length * (n + 2 * natBitLen δMax) ∧
      cplineqUnaryWeight (boxAdjustFold isPos δ acc vs) ≤
        cplineqUnaryWeight acc + vs.length * (2 * δMax + 1) := by
  intro vs
  induction vs with
  | nil => intro acc; simp [boxAdjustFold]
  | cons v vs ih =>
      intro acc
      obtain ⟨hb, hu⟩ := ih (acc.add (boxDeltaIneq v (isPos v) (δ v)))
      have hdb := lineqBitSize_boxDeltaIneq_le v (isPos v) (hδ v)
      have hdu := cplineqUnaryWeight_boxDeltaIneq_le v (isPos v) (hδ v)
      have ha_b := lineqBitSize_add_le acc (boxDeltaIneq v (isPos v) (δ v))
      have ha_u := cplineqUnaryWeight_add_le acc (boxDeltaIneq v (isPos v) (δ v))
      dsimp only [boxAdjustFold]
      have hm1 : (v :: vs).length * (n + 2 * natBitLen δMax) =
          vs.length * (n + 2 * natBitLen δMax) + (n + 2 * natBitLen δMax) :=
        Nat.succ_mul vs.length _
      have hm2 : (v :: vs).length * (2 * δMax + 1) =
          vs.length * (2 * δMax + 1) + (2 * δMax + 1) :=
        Nat.succ_mul vs.length _
      rw [hm1, hm2]
      exact ⟨by omega, by omega⟩

/-- Single-variable box-adjustment cost bounds for `boxAdjustVarSteps`. -/
theorem boxAdjustVarSteps_cost_bounds {q n : Nat} (prev : List (CPLineq n)) {accIdx : Nat}
    (hacc : accIdx < prev.length) (v : Fin n) (isPos : Bool) {δ δMax : Nat} (hδ : δ ≤ δMax) :
    let l₀ := prev.getD accIdx (.zero n)
    let ss := boxAdjustVarSteps q n prev.length accIdx v isPos δ
    cpFixedDivStepsBitSizeAux q prev ss ≤
      2 * lineqBitSize l₀ + 6 * n + 10 * natBitLen δMax + 12 ∧
    cpFixedDivStepsUnarySizeAux q prev ss ≤
      2 * cplineqUnaryWeight l₀ + 7 * δMax + 12 := by
  intro l₀ ss
  have hbase_bit : lineqBitSize (if isPos then spBoxNonneg v else spBoxUpper v) ≤ n + 1 := by
    have h1 : ∀ w : Fin n,
        natBitLen ((if isPos then spBoxNonneg v else spBoxUpper v).coeffs w).natAbs = 1 := by
      intro w
      cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte, spBoxNonneg, spBoxUpper] <;>
        cases (w == v) <;> rfl
    have hr : natBitLen (if isPos then spBoxNonneg v else spBoxUpper v).rhs.natAbs = 1 := by
      cases isPos <;> rfl
    dsimp only [lineqBitSize]; rw [hr]
    have hfold : ∀ (ws : List (Fin n)) (init : Nat),
        ws.foldl (fun acc w => acc +
          natBitLen ((if isPos then spBoxNonneg v else spBoxUpper v).coeffs w).natAbs) init =
          init + ws.length := by
      intro ws init
      induction ws generalizing init with
      | nil => simp
      | cons z zs ihz => simp only [List.foldl_cons, h1 z, List.length_cons, ihz]; omega
    rw [hfold, List.length_finRange]; omega
  have hbase_un : cplineqUnaryWeight (if isPos then spBoxNonneg v else spBoxUpper v) ≤ 3 := by
    have h1 := cplineqUnaryWeight_boxDeltaIneq_le v isPos (δ := 1) (δMax := 1) (Nat.le_refl 1)
    have heq : boxDeltaIneq v isPos 1 = if isPos then spBoxNonneg v else spBoxUpper v := by
      dsimp only [boxDeltaIneq]
      cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · apply cplineq_ext
        · intro w; dsimp only [CPLineq.scale]; omega
        · dsimp only [CPLineq.scale]; omega
      · apply cplineq_ext
        · intro w; dsimp only [CPLineq.scale]; omega
        · dsimp only [CPLineq.scale]; omega
    rw [heq] at h1; exact h1
  have hdelta_bit := lineqBitSize_boxDeltaIneq_le v isPos hδ
  have hdelta_un := cplineqUnaryWeight_boxDeltaIneq_le v isPos hδ
  have hlog : Nat.log2 (δ + 1) ≤ natBitLen δMax := by
    have h1 := log2_le_natBitLen δ
    have h2 := natBitLen_mono hδ
    omega
  have hadd_bit : lineqBitSize (l₀.add (boxDeltaIneq v isPos δ)) ≤
      lineqBitSize l₀ + n + 2 * natBitLen δMax := by
    have h1 := lineqBitSize_add_le l₀ (boxDeltaIneq v isPos δ); omega
  have hadd_un : cplineqUnaryWeight (l₀.add (boxDeltaIneq v isPos δ)) ≤
      cplineqUnaryWeight l₀ + 2 * δMax + 1 := by
    have h1 := cplineqUnaryWeight_add_le l₀ (boxDeltaIneq v isPos δ); omega
  have hget_prev : ∀ (x y : CPLineq n), (prev ++ [x] ++ [y]).getD accIdx (.zero n) = l₀ := by
    intro x y
    have hlt1 : accIdx < (prev ++ [x]).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
    simp only [List.getElem?_append_left hacc]; rfl
  have hget_mid : ∀ (x : CPLineq n), (prev ++ [x]).getD prev.length (.zero n) = x := by
    intro x
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hget_last : ∀ (x y : CPLineq n), (prev ++ [x] ++ [y]).getD (prev.length + 1) (.zero n) = y := by
    intro x y
    have hl : prev.length + 1 = (prev ++ [x]).length := by simp
    rw [hl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, boxDeltaIneq] at hbase_bit hbase_un hdelta_bit hdelta_un hadd_bit hadd_un
    dsimp only [ss, boxAdjustVarSteps, cpFixedDivStepsBitSizeAux, cpFixedDivStepsUnarySizeAux,
      cpFixedDivStepBitSize, cpFixedDivStepUnarySize, CPFixedDivStep.ineq, Bool.false_eq_true,
      ↓reduceIte]
    change (1 + lineqBitSize (spBoxUpper v) +
        (1 + Nat.log2 (δ + 1) + 1 + lineqBitSize ((prev ++ [spBoxUpper v]).getD prev.length (.zero n)) +
          lineqBitSize (((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ) +
        (1 + lineqBitSize ((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)) +
          lineqBitSize ((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD (prev.length + 1) (.zero n)) +
          lineqBitSize (((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)).add
            ((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD
                (prev.length + 1) (.zero n))) + 0))) ≤ _ ∧
      (1 + cplineqUnaryWeight (spBoxUpper v) +
        (1 + δ + cplineqUnaryWeight ((prev ++ [spBoxUpper v]).getD prev.length (.zero n)) +
          cplineqUnaryWeight (((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ) +
        (1 + cplineqUnaryWeight ((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)) +
          cplineqUnaryWeight ((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD (prev.length + 1) (.zero n)) +
          cplineqUnaryWeight (((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)).add
            ((prev ++ [spBoxUpper v] ++
              [((prev ++ [spBoxUpper v]).getD prev.length (.zero n)).scale δ]).getD
                (prev.length + 1) (.zero n))) + 0))) ≤ _
    rw [hget_prev, hget_last, hget_mid]
    exact ⟨by omega, by omega⟩
  · simp only [↓reduceIte, boxDeltaIneq] at hbase_bit hbase_un hdelta_bit hdelta_un hadd_bit hadd_un
    dsimp only [ss, boxAdjustVarSteps, cpFixedDivStepsBitSizeAux, cpFixedDivStepsUnarySizeAux,
      cpFixedDivStepBitSize, cpFixedDivStepUnarySize, CPFixedDivStep.ineq, ↓reduceIte]
    change (1 + lineqBitSize (spBoxNonneg v) +
        (1 + Nat.log2 (δ + 1) + 1 + lineqBitSize ((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)) +
          lineqBitSize (((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ) +
        (1 + lineqBitSize ((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)) +
          lineqBitSize ((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD (prev.length + 1) (.zero n)) +
          lineqBitSize (((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)).add
            ((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD
                (prev.length + 1) (.zero n))) + 0))) ≤ _ ∧
      (1 + cplineqUnaryWeight (spBoxNonneg v) +
        (1 + δ + cplineqUnaryWeight ((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)) +
          cplineqUnaryWeight (((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ) +
        (1 + cplineqUnaryWeight ((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)) +
          cplineqUnaryWeight ((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD (prev.length + 1) (.zero n)) +
          cplineqUnaryWeight (((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD accIdx (.zero n)).add
            ((prev ++ [spBoxNonneg v] ++
              [((prev ++ [spBoxNonneg v]).getD prev.length (.zero n)).scale δ]).getD
                (prev.length + 1) (.zero n))) + 0))) ≤ _
    rw [hget_prev, hget_last, hget_mid]
    exact ⟨by omega, by omega⟩

/-- Clean bit-size and unary-weight upper bounds for `boxAdjustListSteps` over any `vs`. -/
theorem boxAdjustList_cost_bounds {q n : Nat} (isPos : Fin n → Bool) (δ : Fin n → Nat)
    (δMax : Nat) (hδ : ∀ v : Fin n, δ v ≤ δMax) :
    ∀ (vs : List (Fin n)) (prev : List (CPLineq n)) (accIdx : Nat),
      accIdx < prev.length →
      let l₀ := prev.getD accIdx (.zero n)
      let ss := boxAdjustListSteps q n isPos δ prev.length accIdx vs
      cpFixedDivStepsBitSizeAux q prev ss ≤
        vs.length * (2 * lineqBitSize l₀ + 2 * vs.length * (n + 2 * natBitLen δMax) +
          6 * n + 10 * natBitLen δMax + 12) ∧
      cpFixedDivStepsUnarySizeAux q prev ss ≤
        vs.length * (2 * cplineqUnaryWeight l₀ + 2 * vs.length * (2 * δMax + 1) +
          7 * δMax + 12) := by
  intro vs
  induction vs with
  | nil =>
      intro prev accIdx _
      simp [boxAdjustListSteps, cpFixedDivStepsBitSizeAux, cpFixedDivStepsUnarySizeAux]
  | cons v vs ih =>
      intro prev accIdx hacc
      set l₀ := prev.getD accIdx (.zero n)
      set ss1 := boxAdjustVarSteps q n prev.length accIdx v (isPos v) (δ v)
      set run1 := cpFixedDivRun q prev ss1
      have hrun1_len : run1.length = prev.length + 3 := by
        dsimp only [run1, ss1]; rw [cpFixedDivRun_length]; rfl
      have hacc1 : prev.length + 2 < run1.length := by omega
      have hlast1 : run1.getD (prev.length + 2) (.zero n) =
          l₀.add (boxDeltaIneq v (isPos v) (δ v)) :=
        (cpFixedDiv_boxAdjustVar (q := q) [] prev hacc v (isPos v) (δ v)).2.2
      obtain ⟨hb1, hu1⟩ := boxAdjustVarSteps_cost_bounds (q := q) prev hacc v (isPos v) (hδ v)
      obtain ⟨hb2, hu2⟩ := ih run1 (prev.length + 2) hacc1
      rw [hrun1_len, hlast1] at hb2 hu2
      have hdb := lineqBitSize_boxDeltaIneq_le v (isPos v) (hδ v)
      have hdu := cplineqUnaryWeight_boxDeltaIneq_le v (isPos v) (hδ v)
      have hl1_b : lineqBitSize (l₀.add (boxDeltaIneq v (isPos v) (δ v))) ≤
          lineqBitSize l₀ + (n + 2 * natBitLen δMax) :=
        Nat.le_trans (lineqBitSize_add_le _ _) (Nat.add_le_add_left hdb _)
      have hl1_u : cplineqUnaryWeight (l₀.add (boxDeltaIneq v (isPos v) (δ v))) ≤
          cplineqUnaryWeight l₀ + (2 * δMax + 1) :=
        Nat.le_trans (cplineqUnaryWeight_add_le _ _) (Nat.add_le_add_left hdu _)
      dsimp only [boxAdjustListSteps]
      rw [cpFixedDivStepsBitSizeAux_append, cpFixedDivStepsUnarySizeAux_append]
      have hrun_eq : cpFixedDivRun q prev ss1 = run1 := rfl
      rw [hrun_eq]
      refine ⟨?_, ?_⟩
      · set P := n + 2 * natBitLen δMax
        have hstep2 : vs.length * (2 * lineqBitSize (l₀.add (boxDeltaIneq v (isPos v) (δ v))) +
              2 * vs.length * P + 6 * n + 10 * natBitLen δMax + 12) ≤
            vs.length * (2 * lineqBitSize l₀ + 2 * (vs.length + 1) * P +
              6 * n + 10 * natBitLen δMax + 12) := by
          apply Nat.mul_le_mul_left
          have hm : 2 * (vs.length + 1) * P = 2 * vs.length * P + 2 * P := by
            rw [Nat.mul_add 2 vs.length 1, Nat.mul_one, Nat.add_mul]
          omega
        have hstep1 : 2 * lineqBitSize l₀ + 6 * n + 10 * natBitLen δMax + 12 ≤
            2 * lineqBitSize l₀ + 2 * (vs.length + 1) * P + 6 * n + 10 * natBitLen δMax + 12 := by
          omega
        have hsucc : (vs.length + 1) * (2 * lineqBitSize l₀ + 2 * (vs.length + 1) * P +
              6 * n + 10 * natBitLen δMax + 12) =
            vs.length * (2 * lineqBitSize l₀ + 2 * (vs.length + 1) * P +
              6 * n + 10 * natBitLen δMax + 12) +
            (2 * lineqBitSize l₀ + 2 * (vs.length + 1) * P +
              6 * n + 10 * natBitLen δMax + 12) :=
          Nat.succ_mul vs.length _
        simp only [List.length_cons]
        rw [hsucc, Nat.add_comm (vs.length * _)]
        exact Nat.add_le_add (Nat.le_trans hb1 hstep1) (Nat.le_trans hb2 hstep2)
      · set Q := 2 * δMax + 1
        have hstep2 : vs.length * (2 * cplineqUnaryWeight (l₀.add (boxDeltaIneq v (isPos v) (δ v))) +
              2 * vs.length * Q + 7 * δMax + 12) ≤
            vs.length * (2 * cplineqUnaryWeight l₀ + 2 * (vs.length + 1) * Q +
              7 * δMax + 12) := by
          apply Nat.mul_le_mul_left
          have hm : 2 * (vs.length + 1) * Q = 2 * vs.length * Q + 2 * Q := by
            rw [Nat.mul_add 2 vs.length 1, Nat.mul_one, Nat.add_mul]
          omega
        have hstep1 : 2 * cplineqUnaryWeight l₀ + 7 * δMax + 12 ≤
            2 * cplineqUnaryWeight l₀ + 2 * (vs.length + 1) * Q + 7 * δMax + 12 := by
          omega
        have hsucc : (vs.length + 1) * (2 * cplineqUnaryWeight l₀ + 2 * (vs.length + 1) * Q +
              7 * δMax + 12) =
            vs.length * (2 * cplineqUnaryWeight l₀ + 2 * (vs.length + 1) * Q +
              7 * δMax + 12) +
            (2 * cplineqUnaryWeight l₀ + 2 * (vs.length + 1) * Q +
              7 * δMax + 12) :=
          Nat.succ_mul vs.length _
        simp only [List.length_cons]
        rw [hsucc, Nat.add_comm (vs.length * _)]
        exact Nat.add_le_add (Nat.le_trans hu1 hstep1) (Nat.le_trans hu2 hstep2)

/-! ### Branch 1 (Direct Contradiction) & Branch 2 (Buss–Clote Division Gadget) -/

/-- Direct `3 * n`-step `CP_q` contradiction gadget when `coeffPosSum (l / d) < ceilDiv l.rhs d`:
eliminates every variable coefficient of `l` using Boolean box axioms to derive `0 ≥ rhs' ≥ 1`. -/
def directContraSteps (q n base lIdx : Nat) (l : CPLineq n) : List (CPFixedDivStep q n) :=
  boxAdjustListSteps q n (fun v => decide (l.coeffs v < 0)) (fun v => (l.coeffs v).natAbs)
    base lIdx (List.finRange n)

/-- Soundness, validity, and contradiction certification of `directContraSteps` (for `0 < n`). -/
theorem cpFixedDiv_directContra {q n : Nat} (hn : 0 < n) (cnf : CNF n)
    (prev : List (CPLineq n)) {lIdx : Nat} (hlIdx : lIdx < prev.length)
    {d : Nat} (hd : 1 ≤ d)
    (hdiv : ∀ v : Fin n, (prev.getD lIdx (.zero n)).coeffs v % (d : Int) = 0)
    (hgt : (coeffPosSum (fun v => (prev.getD lIdx (.zero n)).coeffs v / (d : Int))
      (List.finRange n) : Int) < ceilDiv (prev.getD lIdx (.zero n)).rhs d) :
    let l := prev.getD lIdx (.zero n)
    let ss := directContraSteps q n prev.length lIdx l
    ss.length = 3 * n ∧
    cpFixedDivStepsValid q cnf prev ss = true ∧
    ((cpFixedDivRun q prev ss).getD (prev.length + 3 * n - 1) (.zero n)).isContradiction = true := by
  intro l ss
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hlen : ss.length = 3 * n := by
    dsimp only [ss, directContraSteps]
    rw [boxAdjustListSteps_length, List.length_finRange]
  obtain ⟨hval, _, hlast⟩ := cpFixedDiv_boxAdjustList (q := q) cnf
    (fun v => decide (l.coeffs v < 0)) (fun v => (l.coeffs v).natAbs) (List.finRange n)
    prev lIdx hlIdx
  simp only [hne, ↓reduceIte, List.length_finRange] at hlast
  obtain ⟨hcoeffs, hrhs⟩ := boxAdjustFold_spec
    (fun v => decide (l.coeffs v < 0)) (fun v => (l.coeffs v).natAbs)
    (List.finRange n) (List.nodup_finRange n) l
  refine ⟨hlen, hval, ?_⟩
  dsimp only [ss, directContraSteps]
  rw [hlast]
  dsimp only [CPLineq.isContradiction]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun w _ => ?_, decide_eq_true ?_⟩
  · rw [beq_iff_eq, hcoeffs w]
    simp only [List.mem_finRange, ↓reduceIte]
    by_cases hw : l.coeffs w < 0
    · simp only [hw, decide_true, ↓reduceIte]; omega
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [hrhs, intSum_posPart_eq]
    rw [coeffPosSum_mul_div l hd hdiv]
    have h1 : (coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) : Int) + 1 ≤
        ceilDiv l.rhs d := Int.add_one_le_iff.mpr hgt
    have h2 : (d : Int) * (coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) : Int) <
        l.rhs := by
      have := (le_ceilDiv_iff hd).mp h1
      have hexp : (coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) : Int) + 1 - 1 =
          (coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) : Int) := by omega
      rwa [hexp] at this
    have hcast : ((d * coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) : Nat) : Int) =
        (d : Int) * (coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) : Int) :=
      Int.natCast_mul _ _
    rw [hcast]; omega

/-- Cost bounds for `directContraSteps` in terms of `lineqBitSize l` and `cplineqUnaryWeight l`. -/
theorem directContraSteps_cost_bounds {q n : Nat} (prev : List (CPLineq n)) {lIdx : Nat}
    (hlIdx : lIdx < prev.length) :
    let l := prev.getD lIdx (.zero n)
    let ss := directContraSteps q n prev.length lIdx l
    cpFixedDivStepsBitSizeAux q prev ss ≤ 32 * (lineqBitSize l + n + 2) ^ 3 ∧
    cpFixedDivStepsUnarySizeAux q prev ss ≤ 32 * (cplineqUnaryWeight l + n + 2) ^ 3 := by
  intro l ss
  set A := coeffAbsSum l.coeffs (List.finRange n)
  have hδ : ∀ v : Fin n, (l.coeffs v).natAbs ≤ A := natAbs_coeff_le_coeffAbsSum l.coeffs
  obtain ⟨hb, hu⟩ := boxAdjustList_cost_bounds (q := q)
    (fun v => decide (l.coeffs v < 0)) (fun v => (l.coeffs v).natAbs) A hδ
    (List.finRange n) prev lIdx hlIdx
  rw [List.length_finRange] at hb hu
  have hbitA : natBitLen A ≤ lineqBitSize l := natBitLen_coeffAbsSum_le_bitSize l
  have hunA : A ≤ cplineqUnaryWeight l := by
    have := coeffAbsSum_le_unaryWeight l; omega
  refine ⟨Nat.le_trans hb ?_, Nat.le_trans hu ?_⟩
  · set N := lineqBitSize l + n + 2
    have h1 : 2 * lineqBitSize l + 2 * n * (n + 2 * natBitLen A) + 6 * n + 10 * natBitLen A + 12 ≤
        32 * (N * N) := by
      have ha : n ≤ N := by dsimp only [N]; omega
      have hb1 : n + 2 * natBitLen A ≤ 3 * N := by dsimp only [N]; omega
      have hm : 2 * n * (n + 2 * natBitLen A) ≤ 6 * (N * N) := by
        calc 2 * n * (n + 2 * natBitLen A) ≤ 2 * N * (3 * N) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb1
          _ = 6 * (N * N) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm N 3 N, ← Nat.mul_assoc]
      have hlin : 2 * lineqBitSize l + 6 * n + 10 * natBitLen A + 12 ≤ 18 * N := by
        dsimp only [N]; omega
      have hN1 : 1 ≤ N := by dsimp only [N]; omega
      have hNle : N ≤ N * N := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * N := Nat.mul_le_mul_left N hN1
      omega
    have h2 : n * (32 * (N * N)) ≤ 32 * (N ^ 3) := by
      have ha : n ≤ N := by dsimp only [N]; omega
      calc n * (32 * (N * N)) ≤ N * (32 * (N * N)) := Nat.mul_le_mul_right _ ha
        _ = 32 * (N * (N * N)) := by rw [Nat.mul_left_comm]
        _ = 32 * (N ^ 3) := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (N * N) N]
    exact Nat.le_trans (Nat.mul_le_mul_left n h1) h2
  · set N := cplineqUnaryWeight l + n + 2
    have h1 : 2 * cplineqUnaryWeight l + 2 * n * (2 * A + 1) + 7 * A + 12 ≤ 32 * (N * N) := by
      have ha : n ≤ N := by dsimp only [N]; omega
      have hb1 : 2 * A + 1 ≤ 3 * N := by dsimp only [N]; omega
      have hm : 2 * n * (2 * A + 1) ≤ 6 * (N * N) := by
        calc 2 * n * (2 * A + 1) ≤ 2 * N * (3 * N) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb1
          _ = 6 * (N * N) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm N 3 N, ← Nat.mul_assoc]
      have hlin : 2 * cplineqUnaryWeight l + 7 * A + 12 ≤ 15 * N := by dsimp only [N]; omega
      have hN1 : 1 ≤ N := by dsimp only [N]; omega
      have hNle : N ≤ N * N := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * N := Nat.mul_le_mul_left N hN1
      omega
    have h2 : n * (32 * (N * N)) ≤ 32 * (N ^ 3) := by
      have ha : n ≤ N := by dsimp only [N]; omega
      calc n * (32 * (N * N)) ≤ N * (32 * (N * N)) := Nat.mul_le_mul_right _ ha
        _ = 32 * (N * (N * N)) := by rw [Nat.mul_left_comm]
        _ = 32 * (N ^ 3) := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (N * N) N]
    exact Nat.le_trans (Nat.mul_le_mul_left n h1) h2

/-- Buss–Clote `CP_q` division gadget simulating `l.div d` (`d ≥ 2`, `0 < n`, `β ≤ A_+`):
1. Scale `l` by `M = q^k / d` (`1` step);
2. Adjust all `n` variables by `r * |a_v|` (`3 * n` steps);
3. Divide by `q` exactly `k` times (`k` steps via `divPowSteps`);
4. Weaken any excess RHS down to exact `ceilDiv l.rhs d` (`2` steps via `weakenRhsSteps`). -/
def bussCloteDivSteps (q n base lIdx idxNeg1 d : Nat) (l : CPLineq n) :
    List (CPFixedDivStep q n) :=
  let a : Fin n → Int := fun v => l.coeffs v / (d : Int)
  let A := coeffAbsSum a (List.finRange n)
  let k := Nat.log q (d * d * (A + 1)) + 1
  let M := q ^ k / d
  let r := q ^ k % d
  let B' : Int := (M : Int) * l.rhs - (r : Int) * (coeffNegSum a (List.finRange n) : Int)
  let δWeak := (ceilDiv B' (q ^ k) - ceilDiv l.rhs d).toNat
  [.scale M lIdx] ++
  boxAdjustListSteps q n (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs)
    (base + 1) base (List.finRange n) ++
  divPowSteps q n (base + 1 + 3 * n) (base + 3 * n) k ++
  weakenRhsSteps q n (base + 1 + 3 * n + k) (base + 3 * n + k) idxNeg1 δWeak

/-- Exact length of `bussCloteDivSteps`: `3 * n + k + 3`. -/
theorem bussCloteDivSteps_length (q n base lIdx idxNeg1 d : Nat) (l : CPLineq n) :
    (bussCloteDivSteps q n base lIdx idxNeg1 d l).length =
      3 * n +
        (Nat.log q (d * d * (coeffAbsSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) + 1)) + 1) +
        3 := by
  dsimp only [bussCloteDivSteps]
  simp only [List.length_append, List.length_singleton, boxAdjustListSteps_length,
    List.length_finRange, divPowSteps_length, weakenRhsSteps, List.length_cons, List.length_nil]
  omega

/-- **Buss–Clote Single-Division Correctness Theorem (`cpFixedDiv_bussCloteDiv`):**
For any `q ≥ 2`, `0 < n`, valid prefix `prev` containing `l` at `lIdx` and `0 ≥ -1` at `idxNeg1`,
divisor `d ≥ 1` dividing all coefficients of `l`, and `ceilDiv l.rhs d ≤ A_+`,
`bussCloteDivSteps` is valid in `CP_q` and derives exact `l.div d` at its final line. -/
theorem cpFixedDiv_bussCloteDiv {q n : Nat} (hq : 2 ≤ q) (hn : 0 < n) (cnf : CNF n)
    (prev : List (CPLineq n)) {lIdx idxNeg1 d : Nat}
    (hlIdx : lIdx < prev.length) (hneg1 : idxNeg1 < prev.length)
    (hneg1_eq : prev.getD idxNeg1 (.zero n) = zeroGeNegOneIneq n)
    (hd : 1 ≤ d)
    (hdiv : ∀ v : Fin n, (prev.getD lIdx (.zero n)).coeffs v % (d : Int) = 0)
    (hbeta_le : ceilDiv (prev.getD lIdx (.zero n)).rhs d ≤
      (coeffPosSum (fun v => (prev.getD lIdx (.zero n)).coeffs v / (d : Int)) (List.finRange n) : Int)) :
    let l := prev.getD lIdx (.zero n)
    let ss := bussCloteDivSteps q n prev.length lIdx idxNeg1 d l
    cpFixedDivStepsValid q cnf prev ss = true ∧
    (cpFixedDivRun q prev ss).getD (prev.length + ss.length - 1) (.zero n) = l.div d := by
  intro l ss
  set a : Fin n → Int := fun v => l.coeffs v / (d : Int)
  set Apos := coeffPosSum a (List.finRange n)
  set Aneg := coeffNegSum a (List.finRange n)
  set A := coeffAbsSum a (List.finRange n)
  have hA_eq : Apos + Aneg = A := coeffPosSum_add_coeffNegSum a (List.finRange n)
  set k := Nat.log q (d * d * (A + 1)) + 1
  set M := q ^ k / d
  set r := q ^ k % d
  set B' : Int := (M : Int) * l.rhs - (r : Int) * (Aneg : Int)
  set δWeak := (ceilDiv B' (q ^ k) - ceilDiv l.rhs d).toNat
  have happrox := bussClote_approx_rhs_ge (q := q) (d := d) (Apos := Apos) (Aneg := Aneg) hq hd l.rhs hbeta_le
  rw [hA_eq] at happrox
  obtain ⟨hge_beta, _, _⟩ := happrox
  have hq0 : 0 < q := by omega
  have hqk_pos : 0 < q ^ k := Nat.pow_pos hq0
  have hdiv_mod : M * d + r = q ^ k := by
    dsimp only [M, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod (q ^ k) d
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  set s1 : List (CPFixedDivStep q n) := [.scale M lIdx]
  set r1 := cpFixedDivRun q prev s1
  have hr1_len : r1.length = prev.length + 1 := by simp [r1, s1, cpFixedDivRun]
  have hs1_val : cpFixedDivStepsValid q cnf prev s1 = true := by
    simp [s1, cpFixedDivStepsValid, CPFixedDivStep.isValid, hlIdx]
  have hr1_last : r1.getD prev.length (.zero n) = l.scale M := by
    dsimp only [r1, s1, cpFixedDivRun]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; rfl
  set s2 := boxAdjustListSteps q n (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs)
    (prev.length + 1) prev.length (List.finRange n)
  set r2 := cpFixedDivRun q r1 s2
  have hacc1 : prev.length < r1.length := by omega
  have hbox := cpFixedDiv_boxAdjustList (q := q) cnf
    (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs) (List.finRange n) r1 prev.length hacc1
  rw [hr1_len] at hbox
  obtain ⟨hs2_val, _, hr2_last_raw⟩ := hbox
  simp only [hne, ↓reduceIte, List.length_finRange] at hr2_last_raw
  have hr2_len : r2.length = prev.length + 1 + 3 * n := by
    dsimp only [r2, s2]; rw [cpFixedDivRun_length, hr1_len, boxAdjustListSteps_length, List.length_finRange]
  have hr2_idx_eq : prev.length + 1 + 3 * n - 1 = prev.length + 3 * n := by omega
  rw [hr2_idx_eq, hr1_last] at hr2_last_raw
  have hr2_ineq : r2.getD (prev.length + 3 * n) (.zero n) =
      ⟨fun v => ((q ^ k : Nat) : Int) * a v, B'⟩ := by
    rw [hr2_last_raw]
    obtain ⟨hfc, hfr⟩ := boxAdjustFold_spec
      (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs)
      (List.finRange n) (List.nodup_finRange n) (l.scale M)
    apply cplineq_ext
    · intro v
      rw [hfc v]
      simp only [List.mem_finRange, ↓reduceIte, CPLineq.scale]
      have hed := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
      rw [hdiv v, Int.add_zero] at hed
      have hlv : l.coeffs v = (d : Int) * a v := hed.symm
      rw [hlv]
      have hqk_cast : ((q ^ k : Nat) : Int) = (M : Int) * (d : Int) + (r : Int) := by
        exact_mod_cast hdiv_mod.symm
      by_cases hav : 0 ≤ a v
      · simp only [hav, decide_true, ↓reduceIte, Int.natCast_mul]
        have ha_abs : ((a v).natAbs : Int) = a v := Int.natAbs_of_nonneg hav
        rw [ha_abs, hqk_cast, Int.add_mul, Int.mul_assoc]
      · simp only [hav, decide_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
        have ha_abs : ((a v).natAbs : Int) = -a v := by omega
        rw [ha_abs, hqk_cast, Int.add_mul, Int.mul_assoc]
        have hneg : -((r : Int) * (-a v)) = (r : Int) * a v := by rw [Int.mul_neg, Int.neg_neg]
        rw [hneg]
    · rw [hfr, intSum_negPart_eq]; rfl
  set s3 := divPowSteps q n (prev.length + 1 + 3 * n) (prev.length + 3 * n) k
  set r3 := cpFixedDivRun q r2 s3
  have hr2_idx_lt : prev.length + 3 * n < r2.length := by omega
  have hdiv_r2 : ∀ v : Fin n,
      (r2.getD (prev.length + 3 * n) (.zero n)).coeffs v % ((q ^ k : Nat) : Int) = 0 := by
    intro v; rw [hr2_ineq]; exact Int.mul_emod_right _ _
  have hdp := cpFixedDiv_div_pow hq cnf r2 hr2_idx_lt k (Nat.succ_pos _) hdiv_r2
  rw [hr2_len] at hdp
  obtain ⟨hs3_val, hr3_last_raw, _, _⟩ := hdp
  have hr3_len : r3.length = prev.length + 1 + 3 * n + k := by
    dsimp only [r3, s3]; rw [cpFixedDivRun_length, hr2_len, divPowSteps_length]
  have hr3_idx_eq : prev.length + 1 + 3 * n + k - 1 = prev.length + 3 * n + k := by omega
  rw [hr3_idx_eq] at hr3_last_raw
  have hr3_ineq : r3.getD (prev.length + 3 * n + k) (.zero n) = ⟨a, ceilDiv B' (q ^ k)⟩ := by
    rw [hr3_last_raw, hr2_ineq]
    apply cplineq_ext
    · intro v
      dsimp only [CPLineq.div]
      exact Int.mul_ediv_cancel_left (a v) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hqk_pos))
    · rfl
  set s4 := weakenRhsSteps q n (prev.length + 1 + 3 * n + k) (prev.length + 3 * n + k) idxNeg1 δWeak
  have hr3_idx_lt : prev.length + 3 * n + k < r3.length := by omega
  have hneg1_r3 : idxNeg1 < r3.length := by omega
  have hneg1_r3_eq : r3.getD idxNeg1 (.zero n) = zeroGeNegOneIneq n := by
    have heq : r3 = cpFixedDivRun q prev (s1 ++ s2 ++ s3) := by
      rw [cpFixedDivRun_append, cpFixedDivRun_append]
    rw [heq, cpFixedDivRun_prefix_getD q prev _ hneg1, hneg1_eq]
  have hwk := cpFixedDiv_weakenRhs (q := q) cnf r3 hr3_idx_lt hneg1_r3 hneg1_r3_eq δWeak
  rw [hr3_len] at hwk
  obtain ⟨_, hs4_val, hr4_last_raw⟩ := hwk
  have hss_eq : ss = ((s1 ++ s2) ++ s3) ++ s4 := rfl
  refine ⟨?_, ?_⟩
  · rw [hss_eq, cpFixedDivStepsValid_append, cpFixedDivStepsValid_append,
      cpFixedDivStepsValid_append]
    have h1 : cpFixedDivRun q prev s1 = r1 := rfl
    have h2 : cpFixedDivRun q prev (s1 ++ s2) = r2 := by rw [cpFixedDivRun_append]
    have h3 : cpFixedDivRun q prev (s1 ++ s2 ++ s3) = r3 := by
      rw [cpFixedDivRun_append, h2]
    rw [h1, h2, h3, hs1_val, hs2_val, hs3_val, hs4_val]; rfl
  · have hlen_ss : ss.length = 3 * n + k + 3 :=
      bussCloteDivSteps_length q n prev.length lIdx idxNeg1 d l
    have hidx_final : prev.length + ss.length - 1 = prev.length + 1 + 3 * n + k + 1 := by omega
    rw [hidx_final, hss_eq, cpFixedDivRun_append, cpFixedDivRun_append, cpFixedDivRun_append]
    change (cpFixedDivRun q r3 s4).getD (prev.length + 1 + 3 * n + k + 1) (.zero n) = l.div d
    rw [hr4_last_raw, hr3_ineq]
    apply cplineq_ext
    · intro v; rfl
    · dsimp only [CPLineq.div, δWeak]
      have hge' : ceilDiv l.rhs d ≤ ceilDiv B' (q ^ k) := hge_beta
      omega

private theorem npow_add_bc {N c₁ c₂ a b k : Nat} (hN : 1 ≤ N) (ha : a ≤ k) (hb : b ≤ k)
    {x y : Nat} (hx : x ≤ c₁ * N ^ a) (hy : y ≤ c₂ * N ^ b) :
    x + y ≤ (c₁ + c₂) * N ^ k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans hx (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hN ha)))
    (Nat.le_trans hy (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hN hb)))

private theorem npow_mul_bc {N c₁ c₂ a b : Nat} {x y : Nat}
    (hx : x ≤ c₁ * N ^ a) (hy : y ≤ c₂ * N ^ b) :
    x * y ≤ (c₁ * c₂) * N ^ (a + b) := by
  have hm := Nat.mul_le_mul hx hy
  have heq : (c₁ * N ^ a) * (c₂ * N ^ b) = (c₁ * c₂) * (N ^ a * N ^ b) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [heq, ← Nat.pow_add] at hm
  exact hm

/-- Simultaneous line-count, binary bit-size, and unary-weight cost bounds for
`bussCloteDivSteps`. -/
theorem bussCloteDivSteps_cost_bounds {q n : Nat} (hq : 2 ≤ q) (hn : 0 < n)
    (prev : List (CPLineq n)) {lIdx idxNeg1 d : Nat}
    (hlIdx : lIdx < prev.length) (hneg1 : idxNeg1 < prev.length)
    (hneg1_eq : prev.getD idxNeg1 (.zero n) = zeroGeNegOneIneq n)
    (hd : 1 ≤ d)
    (hdiv : ∀ v : Fin n, (prev.getD lIdx (.zero n)).coeffs v % (d : Int) = 0)
    (hbeta_le : ceilDiv (prev.getD lIdx (.zero n)).rhs d ≤
      (coeffPosSum (fun v => (prev.getD lIdx (.zero n)).coeffs v / (d : Int)) (List.finRange n) : Int)) :
    let l := prev.getD lIdx (.zero n)
    let ss := bussCloteDivSteps q n prev.length lIdx idxNeg1 d l
    let B := cpStepBitSize prev (.div d lIdx)
    let U := cpStepUnarySize prev (.div d lIdx)
    ss.length ≤ 8 * (B + n + 2) ∧
    cpFixedDivStepsBitSizeAux q prev ss ≤ 320 * natBitLen q * (B + n + 2) ^ 3 ∧
    cpFixedDivStepsUnarySizeAux q prev ss ≤ 320 * q * (U + n + 2) ^ 5 := by
  intro l ss B U
  set a : Fin n → Int := fun v => l.coeffs v / (d : Int)
  set Apos := coeffPosSum a (List.finRange n)
  set Aneg := coeffNegSum a (List.finRange n)
  set A := coeffAbsSum a (List.finRange n)
  have hA_eq : Apos + Aneg = A := coeffPosSum_add_coeffNegSum a (List.finRange n)
  set k := Nat.log q (d * d * (A + 1)) + 1
  set M := q ^ k / d
  set r := q ^ k % d
  set B' : Int := (M : Int) * l.rhs - (r : Int) * (Aneg : Int)
  set δWeak := (ceilDiv B' (q ^ k) - ceilDiv l.rhs d).toNat
  have happrox := bussClote_approx_rhs_ge (q := q) (d := d) (Apos := Apos) (Aneg := Aneg) hq hd l.rhs hbeta_le
  rw [hA_eq] at happrox
  obtain ⟨_, hδWeak_le, hqk_le⟩ := happrox
  have hq0 : 0 < q := by omega
  have hqk_pos : 0 < q ^ k := Nat.pow_pos hq0
  have hM_le_qk : M ≤ q ^ k := Nat.div_le_self _ _
  have hr_lt : r < d := Nat.mod_lt (q ^ k) hd
  have hdiv_mod : M * d + r = q ^ k := by
    dsimp only [M, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod (q ^ k) d
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hqB_pos : 1 ≤ natBitLen q := natBitLen_pos q
  set NB := B + n + 2
  set NU := U + n + 2
  have hNB1 : 1 ≤ NB := by dsimp only [NB]; omega
  have hNU1 : 1 ≤ NU := by dsimp only [NU]; omega
  have hBl : lineqBitSize l ≤ B := by
    dsimp only [B, cpStepBitSize, l]; omega
  have hBld : lineqBitSize (l.div d) ≤ B := by dsimp only [B, cpStepBitSize, l]; omega
  have hBd : natBitLen d ≤ B + 1 := by
    have hlog : Nat.log2 (d + 1) + 1 ≤ B := by dsimp only [B, cpStepBitSize]; omega
    dsimp only [natBitLen]
    have hd0 : d ≠ 0 := by omega
    simp only [hd0, ↓reduceIte]
    have : Nat.log 2 d ≤ Nat.log2 (d + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  have hBA : natBitLen A ≤ B := Nat.le_trans (natBitLen_coeffAbsSum_le_bitSize (l.div d)) hBld
  have hBA1 : natBitLen (A + 1) ≤ B + 1 :=
    Nat.le_trans (natBitLen_add_le A 1) (by have : natBitLen 1 = 1 := rfl; omega)
  have hk_le_B : k ≤ 3 * B + 4 := by
    have hlog_q_le_2 : Nat.log q (d * d * (A + 1)) ≤ Nat.log 2 (d * d * (A + 1)) :=
      Nat.log_anti_left (by decide : 1 < 2) hq
    have hm_pos : d * d * (A + 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hd hd) (Nat.succ_pos A))
    have hbit_m : Nat.log 2 (d * d * (A + 1)) + 1 = natBitLen (d * d * (A + 1)) := by
      dsimp only [natBitLen]; simp only [hm_pos, ↓reduceIte]
    have hbit_le : natBitLen (d * d * (A + 1)) ≤ natBitLen d + natBitLen d + natBitLen (A + 1) :=
      Nat.le_trans (natBitLen_mul_le (d * d) (A + 1))
        (Nat.add_le_add_right (natBitLen_mul_le d d) _)
    omega
  have hbit_M : natBitLen M ≤ 4 * (natBitLen q * NB) := by
    have h1 := Nat.le_trans (natBitLen_mono hM_le_qk) (natBitLen_pow_le q k)
    have h2 : k * natBitLen q + 1 ≤ (3 * B + 4) * natBitLen q + natBitLen q := by
      have := Nat.mul_le_mul_right (natBitLen q) hk_le_B; omega
    have h3 : (3 * B + 4) * natBitLen q + natBitLen q = (3 * B + 5) * natBitLen q := by
      have := Nat.add_mul (3 * B + 4) 1 (natBitLen q); rw [Nat.one_mul] at this; exact this.symm
    have h4 : 3 * B + 5 ≤ 4 * NB := by dsimp only [NB]; omega
    calc natBitLen M ≤ (3 * B + 5) * natBitLen q := by omega
      _ ≤ (4 * NB) * natBitLen q := Nat.mul_le_mul_right _ h4
      _ = 4 * (natBitLen q * NB) := by rw [Nat.mul_assoc, Nat.mul_comm NB (natBitLen q)]
  have hUl : cplineqUnaryWeight l ≤ U := by dsimp only [U, cpStepUnarySize, l]; omega
  have hUld : cplineqUnaryWeight (l.div d) ≤ U := by dsimp only [U, cpStepUnarySize, l]; omega
  have hUd : d ≤ U := by dsimp only [U, cpStepUnarySize]; omega
  have hUA : A + 1 ≤ U := Nat.le_trans (coeffAbsSum_le_unaryWeight (l.div d)) hUld
  have hqk_U : q ^ k ≤ q * NU ^ 3 := by
    have h1 : d * d * (A + 1) ≤ NU * NU * NU :=
      Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [NU]; omega) (by dsimp only [NU]; omega))
        (by dsimp only [NU]; omega)
    have h2 : NU * NU * NU = NU ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.le_trans hqk_le (Nat.mul_le_mul_left q (h2 ▸ h1))
  have hk_le_U : k ≤ 4 * NU := by
    have h1 : natBitLen d ≤ U + 1 := Nat.le_trans (natBitLen_le_succ d) (by omega)
    have h2 : natBitLen (A + 1) ≤ U + 1 := Nat.le_trans (natBitLen_le_succ (A + 1)) (by omega)
    have hlog_q_le_2 : Nat.log q (d * d * (A + 1)) ≤ Nat.log 2 (d * d * (A + 1)) :=
      Nat.log_anti_left (by decide : 1 < 2) hq
    have hm_pos : d * d * (A + 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hd hd) (Nat.succ_pos A))
    have hbit_m : Nat.log 2 (d * d * (A + 1)) + 1 = natBitLen (d * d * (A + 1)) := by
      dsimp only [natBitLen]; simp only [hm_pos, ↓reduceIte]
    have hbit_le : natBitLen (d * d * (A + 1)) ≤ natBitLen d + natBitLen d + natBitLen (A + 1) :=
      Nat.le_trans (natBitLen_mul_le (d * d) (A + 1))
        (Nat.add_le_add_right (natBitLen_mul_le d d) _)
    dsimp only [NU]; omega
  -- 4 stages
  set s1 : List (CPFixedDivStep q n) := [.scale M lIdx]
  set r1 := cpFixedDivRun q prev s1
  set s2 := boxAdjustListSteps q n (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs)
    (prev.length + 1) prev.length (List.finRange n)
  set r2 := cpFixedDivRun q r1 s2
  set s3 := divPowSteps q n (prev.length + 1 + 3 * n) (prev.length + 3 * n) k
  set r3 := cpFixedDivRun q r2 s3
  set s4 := weakenRhsSteps q n (prev.length + 1 + 3 * n + k) (prev.length + 3 * n + k) idxNeg1 δWeak
  have hr1_len : r1.length = prev.length + 1 := by simp [r1, s1, cpFixedDivRun]
  have hr1_last : r1.getD prev.length (.zero n) = l.scale M := by
    dsimp only [r1, s1, cpFixedDivRun]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; rfl
  have hr2_len : r2.length = prev.length + 1 + 3 * n := by
    dsimp only [r2, s2]; rw [cpFixedDivRun_length, hr1_len, boxAdjustListSteps_length, List.length_finRange]
  have hr3_len : r3.length = prev.length + 1 + 3 * n + k := by
    dsimp only [r3, s3]; rw [cpFixedDivRun_length, hr2_len, divPowSteps_length]
  have hr2_last_fold : r2.getD (prev.length + 3 * n) (.zero n) =
      boxAdjustFold (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs)
        (l.scale M) (List.finRange n) := by
    have hbox := (cpFixedDiv_boxAdjustList (q := q) []
      (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs) (List.finRange n)
      r1 prev.length (by omega)).2.2
    rw [hr1_len] at hbox
    simp only [hne, ↓reduceIte, List.length_finRange] at hbox
    have hidx : prev.length + 1 + 3 * n - 1 = prev.length + 3 * n := by omega
    rw [hidx, hr1_last] at hbox
    exact hbox
  have hr2_div : ∀ v : Fin n,
      (r2.getD (prev.length + 3 * n) (.zero n)).coeffs v % ((q ^ k : Nat) : Int) = 0 := by
    intro v
    rw [hr2_last_fold]
    have hfc := (boxAdjustFold_spec (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs)
      (List.finRange n) (List.nodup_finRange n) (l.scale M)).1 v
    rw [hfc]; simp only [List.mem_finRange, ↓reduceIte, CPLineq.scale]
    have hed := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
    rw [hdiv v, Int.add_zero] at hed
    have hlv : l.coeffs v = (d : Int) * a v := hed.symm
    rw [hlv]
    have hqk_cast : ((q ^ k : Nat) : Int) = (M : Int) * (d : Int) + (r : Int) := by
      exact_mod_cast hdiv_mod.symm
    have hgoal : (M : Int) * ((d : Int) * a v) +
        (if decide (0 ≤ a v) then ((r * (a v).natAbs : Nat) : Int)
          else -((r * (a v).natAbs : Nat) : Int)) = ((q ^ k : Nat) : Int) * a v := by
      by_cases hav : 0 ≤ a v
      · simp only [hav, decide_true, ↓reduceIte, Int.natCast_mul]
        have ha_abs : ((a v).natAbs : Int) = a v := Int.natAbs_of_nonneg hav
        rw [ha_abs, hqk_cast, Int.add_mul, Int.mul_assoc]
      · simp only [hav, decide_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
        have ha_abs : ((a v).natAbs : Int) = -a v := by omega
        rw [ha_abs, hqk_cast, Int.add_mul, Int.mul_assoc]
        have hneg : -((r : Int) * (-a v)) = (r : Int) * a v := by rw [Int.mul_neg, Int.neg_neg]
        rw [hneg]
    rw [hgoal]; exact Int.mul_emod_right _ _
  have hdp := cpFixedDiv_div_pow hq [] r2 (by omega) k (Nat.succ_pos _) hr2_div
  rw [hr2_len] at hdp
  obtain ⟨_, hr3_last_raw, hs3_bit, hs3_un⟩ := hdp
  have hr3_idx_eq : prev.length + 1 + 3 * n + k - 1 = prev.length + 3 * n + k := by omega
  rw [hr3_idx_eq] at hr3_last_raw
  have hneg1_r3_eq : r3.getD idxNeg1 (.zero n) = zeroGeNegOneIneq n := by
    have heq : r3 = cpFixedDivRun q prev (s1 ++ s2 ++ s3) := by
      rw [cpFixedDivRun_append, cpFixedDivRun_append]
    rw [heq, cpFixedDivRun_prefix_getD q prev _ hneg1, hneg1_eq]
  have hδ_le : ∀ v : Fin n, r * (a v).natAbs ≤ d * A := fun v =>
    Nat.mul_le_mul (Nat.le_of_lt hr_lt) (natAbs_coeff_le_coeffAbsSum a v)
  have hbit_dA : natBitLen (d * A) ≤ 2 * NB := by
    have := natBitLen_mul_le d A; dsimp only [NB]; omega
  have hdA_U : d * A ≤ NU ^ 2 := by
    have h1 : d * A ≤ NU * NU :=
      Nat.mul_le_mul (by dsimp only [NU]; omega) (by dsimp only [NU]; omega)
    rwa [← Nat.pow_two] at h1
  -- Named monomials so `omega` handles all linear combinations effortlessly
  set WB2 := natBitLen q * NB ^ 2
  set WB3 := natBitLen q * NB ^ 3
  set WU4 := q * NU ^ 4
  set WU5 := q * NU ^ 5
  have hWB2_pos : 1 ≤ WB2 := Nat.mul_pos hqB_pos (Nat.pow_pos hNB1)
  have hWB3_pos : 1 ≤ WB3 := Nat.mul_pos hqB_pos (Nat.pow_pos hNB1)
  have hWU4_pos : 1 ≤ WU4 := Nat.mul_pos hq0 (Nat.pow_pos hNU1)
  have hWU5_pos : 1 ≤ WU5 := Nat.mul_pos hq0 (Nat.pow_pos hNU1)
  have hNB_le_pow : ∀ a b : Nat, a ≤ b → NB ^ a ≤ NB ^ b := fun _ _ h => Nat.pow_le_pow_right hNB1 h
  have hNU_le_pow : ∀ a b : Nat, a ≤ b → NU ^ a ≤ NU ^ b := fun _ _ h => Nat.pow_le_pow_right hNU1 h
  have hWB2_le_WB3 : WB2 ≤ WB3 := Nat.mul_le_mul_left _ (hNB_le_pow 2 3 (by decide))
  have hNB_le_WB2 : NB ≤ WB2 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using hNB_le_pow 1 2 (by decide))
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NB ^ 2) hqB_pos)
  have hNB2_le_WB2 : NB ^ 2 ≤ WB2 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NB ^ 2) hqB_pos
  have hqB_le_WB2 : natBitLen q ≤ WB2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hNB1)
  have hqBNB_le_WB2 : natBitLen q * NB ≤ WB2 :=
    Nat.mul_le_mul_left _ (by simpa only [Nat.pow_one] using hNB_le_pow 1 2 (by decide))
  have hWU4_le_WU5 : WU4 ≤ WU5 := Nat.mul_le_mul_left _ (hNU_le_pow 4 5 (by decide))
  have hqNU3_le_WU4 : q * NU ^ 3 ≤ WU4 := Nat.mul_le_mul_left _ (hNU_le_pow 3 4 (by decide))
  have hNU_le_WU4 : NU ≤ WU4 :=
    Nat.le_trans (by simpa only [Nat.pow_one] using hNU_le_pow 1 4 (by decide))
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NU ^ 4) (show 1 ≤ q by omega))
  have hNU2_le_WU4 : NU ^ 2 ≤ WU4 :=
    Nat.le_trans (hNU_le_pow 2 4 (by decide))
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NU ^ 4) (show 1 ≤ q by omega))
  have hNU3_le_WU4 : NU ^ 3 ≤ WU4 :=
    Nat.le_trans (hNU_le_pow 3 4 (by decide))
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NU ^ 4) (show 1 ≤ q by omega))
  have hq_le_WU4 : q ≤ WU4 := Nat.le_mul_of_pos_right q (Nat.pow_pos hNU1)
  -- Bounding l.scale M
  have hsc_bit : lineqBitSize (l.scale M) ≤ 5 * WB2 := by
    have h1 := lineqBitSize_scale_le M l
    have h2 : (n + 1) * natBitLen M ≤ 4 * WB2 := by
      have ha : n + 1 ≤ NB := by dsimp only [NB]; omega
      calc (n + 1) * natBitLen M ≤ NB * (4 * (natBitLen q * NB)) := Nat.mul_le_mul ha hbit_M
        _ = 4 * (natBitLen q * (NB * NB)) := by
            rw [Nat.mul_left_comm NB 4, Nat.mul_left_comm NB (natBitLen q)]
        _ = 4 * WB2 := by rw [← Nat.pow_two]
    have h3 : lineqBitSize l ≤ WB2 := Nat.le_trans (by dsimp only [NB]; omega) hNB_le_WB2
    omega
  have hsc_un : cplineqUnaryWeight (l.scale M) ≤ 2 * WU4 := by
    have h1 := cplineqUnaryWeight_scale_le M l
    have hM1 : M + 1 ≤ 2 * (q * NU ^ 3) := by
      have h1' : 1 ≤ q * NU ^ 3 := Nat.mul_pos hq0 (Nat.pow_pos hNU1)
      have h2' : M ≤ q * NU ^ 3 := Nat.le_trans hM_le_qk hqk_U
      omega
    have hU_le : cplineqUnaryWeight l ≤ NU := by dsimp only [NU]; omega
    calc cplineqUnaryWeight (l.scale M) ≤ (M + 1) * cplineqUnaryWeight l := h1
      _ ≤ (2 * (q * NU ^ 3)) * NU := Nat.mul_le_mul hM1 hU_le
      _ = 2 * (q * (NU ^ 3 * NU)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = 2 * WU4 := by rw [← Nat.pow_succ]
  -- Bounding r2_last
  obtain ⟨hr2_fold_bit, hr2_fold_un⟩ := boxAdjustFold_size_bounds
    (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs) (d * A) hδ_le
    (List.finRange n) (l.scale M)
  rw [List.length_finRange] at hr2_fold_bit hr2_fold_un
  have hr2_bit : lineqBitSize (r2.getD (prev.length + 3 * n) (.zero n)) ≤ 10 * WB2 := by
    rw [hr2_last_fold]
    have hterm : n * (n + 2 * natBitLen (d * A)) ≤ 5 * WB2 := by
      have h1 : n + 2 * natBitLen (d * A) ≤ 5 * NB := by dsimp only [NB]; omega
      have h2 : n * (n + 2 * natBitLen (d * A)) ≤ 5 * NB ^ 2 := by
        calc n * (n + 2 * natBitLen (d * A)) ≤ NB * (5 * NB) :=
              Nat.mul_le_mul (by dsimp only [NB]; omega) h1
          _ = 5 * (NB * NB) := by rw [Nat.mul_left_comm]
          _ = 5 * NB ^ 2 := by rw [Nat.pow_two]
      omega
    omega
  have hr2_un : cplineqUnaryWeight (r2.getD (prev.length + 3 * n) (.zero n)) ≤ 5 * WU4 := by
    rw [hr2_last_fold]
    have hterm : n * (2 * (d * A) + 1) ≤ 3 * WU4 := by
      have h1 : 2 * (d * A) + 1 ≤ 3 * NU ^ 2 := by
        have : 1 ≤ NU ^ 2 := Nat.pow_pos hNU1; omega
      have h2 : n * (2 * (d * A) + 1) ≤ 3 * NU ^ 3 := by
        calc n * (2 * (d * A) + 1) ≤ NU * (3 * NU ^ 2) :=
              Nat.mul_le_mul (by dsimp only [NU]; omega) h1
          _ = 3 * (NU * NU ^ 2) := by rw [Nat.mul_left_comm]
          _ = 3 * NU ^ 3 := by rw [← Nat.pow_succ']
      omega
    omega
  -- Box adjustment stage 2 cost
  have hbox_cost := boxAdjustList_cost_bounds (q := q)
    (fun v => decide (0 ≤ a v)) (fun v => r * (a v).natAbs) (d * A) hδ_le
    (List.finRange n) r1 prev.length (by omega)
  rw [hr1_len, hr1_last, List.length_finRange] at hbox_cost
  obtain ⟨hs2_bit_raw, hs2_un_raw⟩ := hbox_cost
  -- Stage 4 helper bounds
  have hzero_bit : lineqBitSize (zeroGeNegOneIneq n) = n + 1 := by
    dsimp only [lineqBitSize, zeroGeNegOneIneq]
    have h1 : natBitLen (-1 : Int).natAbs = 1 := rfl
    rw [h1]
    have hfold : ∀ (ws : List (Fin n)) (init : Nat),
        ws.foldl (fun acc _ => acc + natBitLen (0 : Int).natAbs) init = init + ws.length := by
      intro ws init
      induction ws generalizing init with
      | nil => simp
      | cons _ us ihu =>
          have h0 : natBitLen (0 : Int).natAbs = 1 := rfl
          rw [List.foldl_cons, ihu, List.length_cons, h0]; omega
    rw [hfold, List.length_finRange]; omega
  have hzero_un : cplineqUnaryWeight (zeroGeNegOneIneq n) = 2 := by
    dsimp only [cplineqUnaryWeight, zeroGeNegOneIneq]
    have h1 : (-1 : Int).natAbs + 1 = 2 := rfl
    rw [h1]
    suffices h : ∀ (ws : List (Fin n)) (init : Nat),
        ws.foldl (fun acc _ => acc + (0 : Int).natAbs) init = init from h _ 2
    intro ws init
    induction ws generalizing init with
    | nil => rfl
    | cons _ us ihu => simp only [List.foldl_cons, Int.natAbs_zero, Nat.add_zero]; exact ihu init
  have hδWeak_le' : δWeak ≤ l.rhs.natAbs := hδWeak_le
  have hδWeak_bit : natBitLen δWeak ≤ NB := by
    have hrhs_b : natBitLen l.rhs.natAbs ≤ lineqBitSize l := by
      dsimp only [lineqBitSize]
      suffices h : ∀ (ws : List (Fin n)) (j : Nat),
          j ≤ ws.foldl (fun acc w => acc + natBitLen (l.coeffs w).natAbs) j from h _ _
      intro ws j
      induction ws generalizing j with
      | nil => exact Nat.le_refl _
      | cons _ us ihu => exact Nat.le_trans (Nat.le_add_right _ _) (ihu _)
    have hdm := natBitLen_mono hδWeak_le'
    have hNB_def : NB = B + n + 2 := rfl
    omega
  have hδWeak_un : δWeak ≤ NU := by
    have hrhs_u : l.rhs.natAbs ≤ cplineqUnaryWeight l := by
      dsimp only [cplineqUnaryWeight]
      suffices h : ∀ (ws : List (Fin n)) (j : Nat),
          j ≤ ws.foldl (fun acc w => acc + (l.coeffs w).natAbs) j by
        have := h (List.finRange n) (l.rhs.natAbs + 1); omega
      intro ws j
      induction ws generalizing j with
      | nil => exact Nat.le_refl _
      | cons _ us ihu => exact Nat.le_trans (Nat.le_add_right _ _) (ihu _)
    have hNU_def : NU = U + n + 2 := rfl
    omega
  have hss_eq : ss = ((s1 ++ s2) ++ s3) ++ s4 := rfl
  have hlen_ss : ss.length ≤ 8 * NB := by
    rw [bussCloteDivSteps_length]
    have hk_eq :
        Nat.log q (d * d * (coeffAbsSum (fun v => l.coeffs v / (d : Int)) (List.finRange n) + 1)) + 1 = k := rfl
    rw [hk_eq]
    have hNB_def : NB = B + n + 2 := rfl
    omega
  refine ⟨hlen_ss, ?_, ?_⟩
  · -- Total binary bit-size bound (`≤ 320 * WB3`)
    rw [Nat.mul_assoc 320 (natBitLen q) (NB ^ 3)]
    change cpFixedDivStepsBitSizeAux q prev ss ≤ 320 * WB3
    rw [hss_eq, cpFixedDivStepsBitSizeAux_append, cpFixedDivStepsBitSizeAux_append,
      cpFixedDivStepsBitSizeAux_append]
    have hrun1 : cpFixedDivRun q prev s1 = r1 := rfl
    have hrun2 : cpFixedDivRun q prev (s1 ++ s2) = r2 := by rw [cpFixedDivRun_append]
    have hrun3 : cpFixedDivRun q prev (s1 ++ s2 ++ s3) = r3 := by rw [cpFixedDivRun_append, hrun2]
    rw [hrun1, hrun2, hrun3]
    have hs1_b : cpFixedDivStepsBitSizeAux q prev s1 ≤ 20 * WB3 := by
      simp only [s1, cpFixedDivStepsBitSizeAux, cpFixedDivStepBitSize, Nat.add_zero]
      have hlogM : Nat.log2 (M + 1) ≤ natBitLen M := by have := log2_le_natBitLen M; omega
      have hBl_W : lineqBitSize l ≤ WB2 := Nat.le_trans (by dsimp only [NB]; omega) hNB_le_WB2
      change 1 + Nat.log2 (M + 1) + 1 + lineqBitSize l + lineqBitSize (l.scale M) ≤ 20 * WB3
      omega
    have hs2_b : cpFixedDivStepsBitSizeAux q r1 s2 ≤ 60 * WB3 := by
      have hinner : 2 * lineqBitSize (l.scale M) + 2 * n * (n + 2 * natBitLen (d * A)) +
          6 * n + 10 * natBitLen (d * A) + 12 ≤ 60 * WB2 := by
        have hterm2 : 2 * n * (n + 2 * natBitLen (d * A)) ≤ 10 * NB ^ 2 := by
          have h1 : n + 2 * natBitLen (d * A) ≤ 5 * NB := by dsimp only [NB]; omega
          calc 2 * n * (n + 2 * natBitLen (d * A)) ≤ 2 * NB * (5 * NB) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by dsimp only [NB]; omega)) h1
            _ = 10 * (NB * NB) := by rw [Nat.mul_assoc, Nat.mul_left_comm NB 5 NB, ← Nat.mul_assoc]
            _ = 10 * NB ^ 2 := by rw [Nat.pow_two]
        have hlin : 6 * n + 10 * natBitLen (d * A) + 12 ≤ 32 * NB := by dsimp only [NB]; omega
        omega
      have hmul : n * (60 * WB2) ≤ 60 * WB3 := by
        calc n * (60 * WB2) ≤ NB * (60 * WB2) := Nat.mul_le_mul_right _ (by dsimp only [NB]; omega)
          _ = 60 * (natBitLen q * (NB * NB ^ 2)) := by
              rw [Nat.mul_left_comm NB 60, Nat.mul_left_comm NB (natBitLen q)]
          _ = 60 * WB3 := by rw [← Nat.pow_succ']
      exact Nat.le_trans hs2_bit_raw (Nat.le_trans (Nat.mul_le_mul_left n hinner) hmul)
    have hs3_b : cpFixedDivStepsBitSizeAux q r2 s3 ≤ 120 * WB3 := by
      have hk4 : k ≤ 4 * NB := by dsimp only [NB]; omega
      have hlogq : Nat.log2 (q + 1) ≤ natBitLen q := by have := log2_le_natBitLen q; omega
      have hinner : Nat.log2 (q + 1) + 2 + 2 * lineqBitSize (r2.getD (prev.length + 3 * n) (.zero n)) ≤
          23 * WB2 := by omega
      have hmul : k * (23 * WB2) ≤ 92 * WB3 := by
        calc k * (23 * WB2) ≤ (4 * NB) * (23 * WB2) := Nat.mul_le_mul_right _ hk4
          _ = 92 * (natBitLen q * (NB * NB ^ 2)) := by
              rw [Nat.mul_assoc 4 NB, Nat.mul_left_comm NB 23, ← Nat.mul_assoc 4 23,
                Nat.mul_left_comm NB (natBitLen q)]
          _ = 92 * WB3 := by rw [← Nat.pow_succ']
      exact Nat.le_trans hs3_bit (Nat.le_trans (Nat.mul_le_mul_left k hinner) (by omega))
    have hs4_b : cpFixedDivStepsBitSizeAux q r3 s4 ≤ 120 * WB3 := by
      simp only [s4, weakenRhsSteps, cpFixedDivStepsBitSizeAux, cpFixedDivStepBitSize,
        CPFixedDivStep.ineq, Nat.add_zero]
      set scZ := (r3.getD idxNeg1 (.zero n)).scale δWeak
      have hscZ_eq : scZ = (zeroGeNegOneIneq n).scale δWeak := by dsimp only [scZ]; rw [hneg1_r3_eq]
      have hget_last : (r3 ++ [scZ]).getD (prev.length + 1 + 3 * n + k) (.zero n) = scZ := by
        have hl : prev.length + 1 + 3 * n + k = r3.length := hr3_len.symm
        rw [hl]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hget_r3 : (r3 ++ [scZ]).getD (prev.length + 3 * n + k) (.zero n) =
          r3.getD (prev.length + 3 * n + k) (.zero n) := by
        have hlt : prev.length + 3 * n + k < r3.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget_r3, hget_last, hneg1_r3_eq]
      have hscZ_b : lineqBitSize scZ ≤ 2 * NB ^ 2 := by
        rw [hscZ_eq]
        have h1 := lineqBitSize_scale_le δWeak (zeroGeNegOneIneq n)
        rw [hzero_bit] at h1
        have h2 : (n + 1) * natBitLen δWeak ≤ NB ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by dsimp only [NB]; omega) hδWeak_bit
        have h3 : n + 1 ≤ NB ^ 2 :=
          Nat.le_trans (show n + 1 ≤ NB by dsimp only [NB]; omega)
            (by simpa only [Nat.pow_one] using hNB_le_pow 1 2 (by decide))
        omega
      have hr3_b : lineqBitSize (r3.getD (prev.length + 3 * n + k) (.zero n)) ≤ 10 * WB2 := by
        rw [hr3_last_raw]; exact Nat.le_trans (lineqBitSize_div_le hqk_pos _) hr2_bit
      have hadd_b : lineqBitSize ((r3.getD (prev.length + 3 * n + k) (.zero n)).add scZ) ≤ 12 * WB2 := by
        have h1 := lineqBitSize_add_le (r3.getD (prev.length + 3 * n + k) (.zero n)) scZ; omega
      have hlogδ : Nat.log2 (δWeak + 1) ≤ NB := by have := log2_le_natBitLen δWeak; omega
      rw [hzero_bit]; omega
    omega
  · -- Total unary-weight bound (`≤ 320 * WU5`)
    rw [Nat.mul_assoc 320 q (NU ^ 5)]
    change cpFixedDivStepsUnarySizeAux q prev ss ≤ 320 * WU5
    rw [hss_eq, cpFixedDivStepsUnarySizeAux_append, cpFixedDivStepsUnarySizeAux_append,
      cpFixedDivStepsUnarySizeAux_append]
    have hrun1 : cpFixedDivRun q prev s1 = r1 := rfl
    have hrun2 : cpFixedDivRun q prev (s1 ++ s2) = r2 := by rw [cpFixedDivRun_append]
    have hrun3 : cpFixedDivRun q prev (s1 ++ s2 ++ s3) = r3 := by rw [cpFixedDivRun_append, hrun2]
    rw [hrun1, hrun2, hrun3]
    have hs1_u : cpFixedDivStepsUnarySizeAux q prev s1 ≤ 20 * WU5 := by
      simp only [s1, cpFixedDivStepsUnarySizeAux, cpFixedDivStepUnarySize, Nat.add_zero]
      have hM_le : M ≤ q * NU ^ 3 := Nat.le_trans hM_le_qk hqk_U
      have hUl_le : cplineqUnaryWeight l ≤ NU := by dsimp only [NU]; omega
      change 1 + M + cplineqUnaryWeight l + cplineqUnaryWeight (l.scale M) ≤ 20 * WU5
      omega
    have hs2_u : cpFixedDivStepsUnarySizeAux q r1 s2 ≤ 80 * WU5 := by
      have hinner : 2 * cplineqUnaryWeight (l.scale M) + 2 * n * (2 * (d * A) + 1) +
          7 * (d * A) + 12 ≤ 80 * WU4 := by
        have hterm2 : 2 * n * (2 * (d * A) + 1) ≤ 6 * NU ^ 3 := by
          have h1 : 2 * (d * A) + 1 ≤ 3 * NU ^ 2 := by have : 1 ≤ NU ^ 2 := Nat.pow_pos hNU1; omega
          calc 2 * n * (2 * (d * A) + 1) ≤ 2 * NU * (3 * NU ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by dsimp only [NU]; omega)) h1
            _ = 6 * (NU * NU ^ 2) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm NU 3 (NU ^ 2), ← Nat.mul_assoc]
            _ = 6 * NU ^ 3 := by rw [← Nat.pow_succ']
        omega
      have hmul : n * (80 * WU4) ≤ 80 * WU5 := by
        calc n * (80 * WU4) ≤ NU * (80 * WU4) := Nat.mul_le_mul_right _ (by dsimp only [NU]; omega)
          _ = 80 * (q * (NU * NU ^ 4)) := by
              rw [Nat.mul_left_comm NU 80, Nat.mul_left_comm NU q]
          _ = 80 * WU5 := by rw [← Nat.pow_succ']
      exact Nat.le_trans hs2_un_raw (Nat.le_trans (Nat.mul_le_mul_left n hinner) hmul)
    have hs3_u : cpFixedDivStepsUnarySizeAux q r2 s3 ≤ 100 * WU5 := by
      have hinner : 1 + q + 2 * cplineqUnaryWeight (r2.getD (prev.length + 3 * n) (.zero n)) ≤
          12 * WU4 := by omega
      have hmul : k * (12 * WU4) ≤ 48 * WU5 := by
        calc k * (12 * WU4) ≤ (4 * NU) * (12 * WU4) := Nat.mul_le_mul_right _ hk_le_U
          _ = 48 * (q * (NU * NU ^ 4)) := by
              rw [Nat.mul_assoc 4 NU, Nat.mul_left_comm NU 12, ← Nat.mul_assoc 4 12,
                Nat.mul_left_comm NU q]
          _ = 48 * WU5 := by rw [← Nat.pow_succ']
      exact Nat.le_trans hs3_un (Nat.le_trans (Nat.mul_le_mul_left k hinner) (by omega))
    have hs4_u : cpFixedDivStepsUnarySizeAux q r3 s4 ≤ 120 * WU5 := by
      simp only [s4, weakenRhsSteps, cpFixedDivStepsUnarySizeAux, cpFixedDivStepUnarySize,
        CPFixedDivStep.ineq, Nat.add_zero]
      set scZ := (r3.getD idxNeg1 (.zero n)).scale δWeak
      have hscZ_eq : scZ = (zeroGeNegOneIneq n).scale δWeak := by dsimp only [scZ]; rw [hneg1_r3_eq]
      have hget_last : (r3 ++ [scZ]).getD (prev.length + 1 + 3 * n + k) (.zero n) = scZ := by
        have hl : prev.length + 1 + 3 * n + k = r3.length := hr3_len.symm
        rw [hl]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hget_r3 : (r3 ++ [scZ]).getD (prev.length + 3 * n + k) (.zero n) =
          r3.getD (prev.length + 3 * n + k) (.zero n) := by
        have hlt : prev.length + 3 * n + k < r3.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget_r3, hget_last, hneg1_r3_eq, hzero_un]
      have hscZ_u : cplineqUnaryWeight scZ ≤ 4 * NU := by
        rw [hscZ_eq]
        have h1 := cplineqUnaryWeight_scale_le δWeak (zeroGeNegOneIneq n)
        rw [hzero_un] at h1; omega
      have hr3_u : cplineqUnaryWeight (r3.getD (prev.length + 3 * n + k) (.zero n)) ≤ 5 * WU4 := by
        rw [hr3_last_raw]; exact Nat.le_trans (cplineqUnaryWeight_div_le hqk_pos _) hr2_un
      have hadd_u : cplineqUnaryWeight ((r3.getD (prev.length + 3 * n + k) (.zero n)).add scZ) ≤
          9 * WU4 := by
        have h1 := cplineqUnaryWeight_add_le (r3.getD (prev.length + 3 * n + k) (.zero n)) scZ; omega
      omega
    omega

/-! ## Section 2: Full Proof Compiler `cp_to_cpFixedDiv` & Simultaneous Cost Accounting -/

/-- Compilation state tracking the accumulated `CP_q` steps, derived trace, line-index map
`idxMap : List Nat` from original `CP` lines to `CP_q` lines, and an early-exit `done` flag
indicating that the last emitted line is already a syntactic contradiction. -/
structure CompileState (q n : Nat) where
  steps : List (CPFixedDivStep q n)
  trace : List (CPLineq n)
  idxMap : List Nat
  done : Bool

/-- Compile a single `CPStep n` against the original `CP` trace `origPrev` into `CP_q` steps,
updating `CompileState q n`. -/
def compileOneCPStep (q : Nat) {n : Nat} (origPrev : List (CPLineq n))
    (st : CompileState q n) (s : CPStep n) : CompileState q n :=
  if st.done then
    { st with idxMap := st.idxMap ++ [st.trace.length - 1] }
  else
    let base := st.trace.length
    match s with
    | .axiomNonneg v =>
        let step : CPFixedDivStep q n := .axiomNonneg v
        { steps := st.steps ++ [step]
          trace := st.trace ++ [step.ineq st.trace]
          idxMap := st.idxMap ++ [base]
          done := false }
    | .axiomUpper v =>
        let step : CPFixedDivStep q n := .axiomUpper v
        { steps := st.steps ++ [step]
          trace := st.trace ++ [step.ineq st.trace]
          idxMap := st.idxMap ++ [base]
          done := false }
    | .axiomClause c =>
        let step : CPFixedDivStep q n := .axiomClause c
        { steps := st.steps ++ [step]
          trace := st.trace ++ [step.ineq st.trace]
          idxMap := st.idxMap ++ [base]
          done := false }
    | .add i j =>
        let step : CPFixedDivStep q n := .add (st.idxMap.getD i 0) (st.idxMap.getD j 0)
        { steps := st.steps ++ [step]
          trace := st.trace ++ [step.ineq st.trace]
          idxMap := st.idxMap ++ [base]
          done := false }
    | .scale k i =>
        let step : CPFixedDivStep q n := .scale k (st.idxMap.getD i 0)
        { steps := st.steps ++ [step]
          trace := st.trace ++ [step.ineq st.trace]
          idxMap := st.idxMap ++ [base]
          done := false }
    | .div d i =>
        let lIdx := st.idxMap.getD i 0
        if d ≤ 1 then
          { st with idxMap := st.idxMap ++ [lIdx] }
        else
          let l := origPrev.getD i (.zero n)
          let apos := coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n)
          if decide ((apos : Int) < ceilDiv l.rhs d) then
            let addSs := directContraSteps q n base lIdx l
            let newTrace := cpFixedDivRun q st.trace addSs
            { steps := st.steps ++ addSs
              trace := newTrace
              idxMap := st.idxMap ++ [newTrace.length - 1]
              done := true }
          else
            let addSs := bussCloteDivSteps q n base lIdx 2 d l
            let newTrace := cpFixedDivRun q st.trace addSs
            { steps := st.steps ++ addSs
              trace := newTrace
              idxMap := st.idxMap ++ [newTrace.length - 1]
              done := false }

/-- Compile a sequence of `CPStep n` into a `CompileState q n`. -/
def compileCPSteps (q : Nat) {n : Nat} :
    List (CPLineq n) → CompileState q n → List (CPStep n) → CompileState q n
  | _, st, [] => st
  | origPrev, st, s :: ss =>
      compileCPSteps q (origPrev ++ [s.ineq origPrev]) (compileOneCPStep q origPrev st s) ss

/-- Semantic and structural invariant preserved by `compileOneCPStep` and `compileCPSteps`. -/
def CompileInv (q : Nat) {n : Nat} (cnf : CNF n) (origPrev : List (CPLineq n))
    (st : CompileState q n) : Prop :=
  st.trace = cpFixedDivRun q [] st.steps ∧
  cpFixedDivStepsValid q cnf [] st.steps = true ∧
  3 ≤ st.trace.length ∧
  st.trace.getD 2 (.zero n) = zeroGeNegOneIneq n ∧
  st.idxMap.length = origPrev.length ∧
  (st.done = true → (st.trace.getD (st.trace.length - 1) (.zero n)).isContradiction = true) ∧
  (st.done = false → ∀ i < origPrev.length,
    st.idxMap.getD i 0 < st.trace.length ∧
    st.trace.getD (st.idxMap.getD i 0) (.zero n) = origPrev.getD i (.zero n))

private theorem compileOneCPStep_preserves {q n : Nat} (hq : 2 ≤ q) (hn : 0 < n) (cnf : CNF n)
    (origPrev : List (CPLineq n)) (st : CompileState q n) (s : CPStep n)
    (hinv : CompileInv q cnf origPrev st) (hv : s.isValid cnf origPrev = true) :
    let st' := compileOneCPStep q origPrev st s
    CompileInv q cnf (origPrev ++ [s.ineq origPrev]) st' ∧
    st'.steps.length ≤ st.steps.length + 8 * (cpStepBitSize origPrev s + n + 2) ∧
    cpFixedDivStepsBitSizeAux q [] st'.steps ≤
      cpFixedDivStepsBitSizeAux q [] st.steps +
        320 * natBitLen q * (cpStepBitSize origPrev s + n + 2) ^ 3 ∧
    cpFixedDivStepsUnarySizeAux q [] st'.steps ≤
      cpFixedDivStepsUnarySizeAux q [] st.steps +
        320 * q * (cpStepUnarySize origPrev s + n + 2) ^ 5 := by
  obtain ⟨htrace, hvalid, hlen3, hneg1, hmaplen, hdoneT, hdoneF⟩ := hinv
  have htr_len : st.trace.length = st.steps.length := by
    rw [htrace, cpFixedDivRun_length, List.length_nil, Nat.zero_add]
  have hqB : 1 ≤ natBitLen q := natBitLen_pos q
  have hq1 : 1 ≤ q := by omega
  cases hdFlag : st.done with
  | true =>
      dsimp only [compileOneCPStep]
      simp only [hdFlag, ↓reduceIte]
      refine ⟨⟨htrace, hvalid, hlen3, hneg1, by simp [hmaplen], fun _ => hdoneT hdFlag,
        fun h => by cases h⟩, by omega, by omega, by omega⟩
  | false =>
      have hmap := hdoneF hdFlag
      have hget_append_old : ∀ (xs : List Nat) (x i : Nat), i < xs.length →
          (xs ++ [x]).getD i 0 = xs.getD i 0 := by
        intro xs x i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hget_append_new : ∀ {α : Type} (xs : List α) (x d : α),
          (xs ++ [x]).getD xs.length d = x := by
        intro α xs x d
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hstep_single : ∀ (step : CPFixedDivStep q n),
          step.isValid cnf st.trace = true →
          step.ineq st.trace = s.ineq origPrev →
          cpFixedDivStepBitSize st.trace step ≤ cpStepBitSize origPrev s →
          cpFixedDivStepUnarySize st.trace step ≤ cpStepUnarySize origPrev s →
          let st' : CompileState q n :=
            { steps := st.steps ++ [step]
              trace := st.trace ++ [step.ineq st.trace]
              idxMap := st.idxMap ++ [st.trace.length]
              done := false }
          CompileInv q cnf (origPrev ++ [s.ineq origPrev]) st' ∧
          st'.steps.length ≤ st.steps.length + 8 * (cpStepBitSize origPrev s + n + 2) ∧
          cpFixedDivStepsBitSizeAux q [] st'.steps ≤
            cpFixedDivStepsBitSizeAux q [] st.steps +
              320 * natBitLen q * (cpStepBitSize origPrev s + n + 2) ^ 3 ∧
          cpFixedDivStepsUnarySizeAux q [] st'.steps ≤
            cpFixedDivStepsUnarySizeAux q [] st.steps +
              320 * q * (cpStepUnarySize origPrev s + n + 2) ^ 5 := by
        intro step hsv hineq hsb hsu
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun h => Bool.noConfusion h, fun _ i hi => ?_⟩, ?_, ?_, ?_⟩
        · rw [cpFixedDivRun_append, ← htrace]; rfl
        · rw [cpFixedDivStepsValid_append, hvalid, Bool.true_and, ← htrace]
          simp only [cpFixedDivStepsValid, hsv, Bool.and_true]
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 2 < st.trace.length by omega)]
          exact hneg1
        · simp only [List.length_append, List.length_singleton, hmaplen]
        · rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < origPrev.length
          · rw [hget_append_old _ _ _ (hmaplen ▸ hlt)]
            obtain ⟨hmi, hmeq⟩ := hmap i hlt
            refine ⟨by dsimp only; rw [List.length_append, List.length_singleton]; omega, ?_⟩
            dsimp only
            rw [List.getD_eq_getElem?_getD (l := st.trace ++ _),
              List.getD_eq_getElem?_getD (l := origPrev ++ _),
              List.getElem?_append_left hmi, List.getElem?_append_left hlt]
            simpa only [List.getD_eq_getElem?_getD] using hmeq
          · have heq : i = origPrev.length := by omega
            subst heq
            rw [← hmaplen, hget_append_new, hmaplen, hget_append_new, hget_append_new]
            exact ⟨by simp, hineq⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [cpFixedDivStepsBitSizeAux_append, ← htrace]
          simp only [cpFixedDivStepsBitSizeAux, Nat.add_zero]
          set NB := cpStepBitSize origPrev s + n + 2
          have hNB1 : 1 ≤ NB := by dsimp only [NB]; omega
          have hle : cpStepBitSize origPrev s ≤ 320 * natBitLen q * NB ^ 3 := by
            have h0 : cpStepBitSize origPrev s ≤ NB := by dsimp only [NB]; omega
            have h1 : NB ≤ NB ^ 3 := by
              calc NB = NB ^ 1 := (Nat.pow_one NB).symm
                _ ≤ NB ^ 3 := Nat.pow_le_pow_right hNB1 (by decide)
            have h2 : NB ^ 3 ≤ 320 * natBitLen q * NB ^ 3 := by
              have : 1 ≤ 320 * natBitLen q := by omega
              simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NB ^ 3) this
            exact Nat.le_trans h0 (Nat.le_trans h1 h2)
          omega
        · rw [cpFixedDivStepsUnarySizeAux_append, ← htrace]
          simp only [cpFixedDivStepsUnarySizeAux, Nat.add_zero]
          set NU := cpStepUnarySize origPrev s + n + 2
          have hNU1 : 1 ≤ NU := by dsimp only [NU]; omega
          have hle : cpStepUnarySize origPrev s ≤ 320 * q * NU ^ 5 := by
            have h0 : cpStepUnarySize origPrev s ≤ NU := by dsimp only [NU]; omega
            have h1 : NU ≤ NU ^ 5 := by
              calc NU = NU ^ 1 := (Nat.pow_one NU).symm
                _ ≤ NU ^ 5 := Nat.pow_le_pow_right hNU1 (by decide)
            have h2 : NU ^ 5 ≤ 320 * q * NU ^ 5 := by
              have : 1 ≤ 320 * q := by omega
              simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NU ^ 5) this
            exact Nat.le_trans h0 (Nat.le_trans h1 h2)
          omega
      cases s with
      | axiomNonneg v =>
          dsimp only [compileOneCPStep]; simp only [hdFlag, Bool.false_eq_true, ↓reduceIte]
          exact hstep_single (.axiomNonneg v) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
      | axiomUpper v =>
          dsimp only [compileOneCPStep]; simp only [hdFlag, Bool.false_eq_true, ↓reduceIte]
          exact hstep_single (.axiomUpper v) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
      | axiomClause c =>
          dsimp only [compileOneCPStep]; simp only [hdFlag, Bool.false_eq_true, ↓reduceIte]
          exact hstep_single (.axiomClause c) hv rfl (Nat.le_refl _) (Nat.le_refl _)
      | add i j =>
          simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨hmi, hmeqi⟩ := hmap i hv.1
          obtain ⟨hmj, hmeqj⟩ := hmap j hv.2
          dsimp only [compileOneCPStep]; simp only [hdFlag, Bool.false_eq_true, ↓reduceIte]
          apply hstep_single (.add (st.idxMap.getD i 0) (st.idxMap.getD j 0))
          · simp only [CPFixedDivStep.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hmi, hmj⟩
          · dsimp only [CPFixedDivStep.ineq, CPStep.ineq]; rw [hmeqi, hmeqj]
          · dsimp only [cpFixedDivStepBitSize, cpStepBitSize]; rw [hmeqi, hmeqj]
          · dsimp only [cpFixedDivStepUnarySize, cpStepUnarySize]; rw [hmeqi, hmeqj]
      | scale k i =>
          have hi : i < origPrev.length := of_decide_eq_true hv
          obtain ⟨hmi, hmeqi⟩ := hmap i hi
          dsimp only [compileOneCPStep]; simp only [hdFlag, Bool.false_eq_true, ↓reduceIte]
          apply hstep_single (.scale k (st.idxMap.getD i 0))
          · simp only [CPFixedDivStep.isValid, decide_eq_true_eq]; exact hmi
          · dsimp only [CPFixedDivStep.ineq, CPStep.ineq]; rw [hmeqi]
          · dsimp only [cpFixedDivStepBitSize, cpStepBitSize]; rw [hmeqi]
          · dsimp only [cpFixedDivStepUnarySize, cpStepUnarySize]; rw [hmeqi]
      | div d i =>
          simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            beq_iff_eq] at hv
          obtain ⟨⟨hi, hd_pos⟩, hdiv_raw⟩ := hv
          obtain ⟨hmi, hmeqi⟩ := hmap i hi
          have hdiv_all : ∀ v : Fin n, (origPrev.getD i (.zero n)).coeffs v % (d : Int) = 0 :=
            fun v => hdiv_raw v (List.mem_finRange v)
          have hdiv_tr : ∀ v : Fin n,
              (st.trace.getD (st.idxMap.getD i 0) (.zero n)).coeffs v % (d : Int) = 0 := by
            intro v; rw [hmeqi]; exact hdiv_all v
          dsimp only [compileOneCPStep]; simp only [hdFlag, Bool.false_eq_true, ↓reduceIte]
          by_cases hd1 : d ≤ 1
          · have hdeq : d = 1 := by omega
            simp only [hd1, ↓reduceIte]
            refine ⟨⟨htrace, hvalid, hlen3, hneg1, by simp [hmaplen], fun h => Bool.noConfusion h,
              fun _ j hj => ?_⟩, by omega, by omega, by omega⟩
            rw [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < origPrev.length
            · rw [hget_append_old _ _ _ (hmaplen ▸ hlt)]
              obtain ⟨hmj, hmeqj⟩ := hmap j hlt
              refine ⟨hmj, ?_⟩
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; exact hmeqj
            · have heq : j = origPrev.length := by omega
              subst heq
              rw [← hmaplen, hget_append_new, hmaplen, hget_append_new]
              refine ⟨hmi, ?_⟩
              dsimp only [CPStep.ineq]
              rw [hdeq, cplineq_div_one, hmeqi]
          · simp only [hd1, ↓reduceIte]
            set l := origPrev.getD i (.zero n)
            set lIdx := st.idxMap.getD i 0
            set apos := coeffPosSum (fun v => l.coeffs v / (d : Int)) (List.finRange n)
            by_cases hgt : (apos : Int) < ceilDiv l.rhs d
            · simp only [hgt, decide_true, ↓reduceIte]
              have hdc := cpFixedDiv_directContra (q := q) hn cnf st.trace hmi hd_pos hdiv_tr
                (by rw [hmeqi]; exact hgt)
              rw [hmeqi] at hdc
              obtain ⟨hlen_dc, hval_dc, hcontra_dc⟩ := hdc
              have hcost_dc := directContraSteps_cost_bounds (q := q) st.trace hmi
              rw [hmeqi] at hcost_dc
              obtain ⟨hb_dc, hu_dc⟩ := hcost_dc
              set addSs := directContraSteps q n st.trace.length lIdx l
              have hnewlen : (cpFixedDivRun q st.trace addSs).length = st.trace.length + 3 * n := by
                rw [cpFixedDivRun_length, hlen_dc]
              refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => Bool.noConfusion h⟩, ?_, ?_, ?_⟩
              · rw [cpFixedDivRun_append, ← htrace]
              · rw [cpFixedDivStepsValid_append, hvalid, Bool.true_and, ← htrace]; exact hval_dc
              · rw [hnewlen]; omega
              · rw [cpFixedDivRun_prefix_getD q st.trace addSs (by omega)]; exact hneg1
              · simp only [List.length_append, List.length_singleton, hmaplen]
              · rw [hnewlen]; exact hcontra_dc
              · rw [List.length_append, hlen_dc]; omega
              · rw [cpFixedDivStepsBitSizeAux_append, ← htrace]
                have hBl : lineqBitSize l ≤ cpStepBitSize origPrev (.div d i) := by
                  dsimp only [cpStepBitSize, l]; omega
                have hpow : (lineqBitSize l + n + 2) ^ 3 ≤ (cpStepBitSize origPrev (.div d i) + n + 2) ^ 3 :=
                  Nat.pow_le_pow_left (by omega) 3
                have h32 : 32 * (lineqBitSize l + n + 2) ^ 3 ≤
                    320 * natBitLen q * (cpStepBitSize origPrev (.div d i) + n + 2) ^ 3 := by
                  have h32q : 32 ≤ 320 * natBitLen q := by omega
                  exact Nat.mul_le_mul h32q hpow
                omega
              · rw [cpFixedDivStepsUnarySizeAux_append, ← htrace]
                have hUl : cplineqUnaryWeight l ≤ cpStepUnarySize origPrev (.div d i) := by
                  dsimp only [cpStepUnarySize, l]; omega
                have hpow1 : (cplineqUnaryWeight l + n + 2) ^ 3 ≤
                    (cpStepUnarySize origPrev (.div d i) + n + 2) ^ 3 :=
                  Nat.pow_le_pow_left (by omega) 3
                have hpow2 : (cpStepUnarySize origPrev (.div d i) + n + 2) ^ 3 ≤
                    (cpStepUnarySize origPrev (.div d i) + n + 2) ^ 5 :=
                  Nat.pow_le_pow_right (by omega) (by decide)
                have h32q : 32 ≤ 320 * q := by omega
                have htot := Nat.mul_le_mul h32q (Nat.le_trans hpow1 hpow2)
                omega
            · have hbeta_le : ceilDiv l.rhs d ≤ (apos : Int) := by omega
              simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hbc := cpFixedDiv_bussCloteDiv (q := q) hq hn cnf st.trace hmi (by omega)
                hneg1 hd_pos hdiv_tr (by rw [hmeqi]; exact hbeta_le)
              rw [hmeqi] at hbc
              obtain ⟨hval_bc, hlast_bc⟩ := hbc
              have hcost_bc := bussCloteDivSteps_cost_bounds (q := q) hq hn st.trace hmi (by omega)
                hneg1 hd_pos hdiv_tr (by rw [hmeqi]; exact hbeta_le)
              have hB_eq : cpStepBitSize st.trace (.div d lIdx) = cpStepBitSize origPrev (.div d i) := by
                dsimp only [cpStepBitSize]; rw [hmeqi]
              have hU_eq : cpStepUnarySize st.trace (.div d lIdx) = cpStepUnarySize origPrev (.div d i) := by
                dsimp only [cpStepUnarySize]; rw [hmeqi]
              rw [hmeqi, hB_eq, hU_eq] at hcost_bc
              obtain ⟨hlen_bc, hb_bc, hu_bc⟩ := hcost_bc
              set addSs := bussCloteDivSteps q n st.trace.length lIdx 2 d l
              have hadd_pos : 1 ≤ addSs.length := by
                dsimp only [addSs]; rw [bussCloteDivSteps_length]; omega
              have hnewlen : (cpFixedDivRun q st.trace addSs).length = st.trace.length + addSs.length :=
                cpFixedDivRun_length q st.trace addSs
              refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun h => Bool.noConfusion h, fun _ j hj => ?_⟩, ?_, ?_, ?_⟩
              · rw [cpFixedDivRun_append, ← htrace]
              · rw [cpFixedDivStepsValid_append, hvalid, Bool.true_and, ← htrace]; exact hval_bc
              · rw [hnewlen]; omega
              · rw [cpFixedDivRun_prefix_getD q st.trace addSs (by omega)]; exact hneg1
              · simp only [List.length_append, List.length_singleton, hmaplen]
              · rw [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < origPrev.length
                · rw [hget_append_old _ _ _ (hmaplen ▸ hlt)]
                  obtain ⟨hmj, hmeqj⟩ := hmap j hlt
                  refine ⟨by dsimp only; omega, ?_⟩
                  rw [cpFixedDivRun_prefix_getD q st.trace addSs hmj]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                  exact hmeqj
                · have heq : j = origPrev.length := by omega
                  subst heq
                  rw [← hmaplen, hget_append_new, hmaplen, hget_append_new]
                  refine ⟨by dsimp only; omega, ?_⟩
                  rw [hnewlen]; exact hlast_bc
              · rw [List.length_append]; omega
              · rw [cpFixedDivStepsBitSizeAux_append, ← htrace]; omega
              · rw [cpFixedDivStepsUnarySizeAux_append, ← htrace]; omega

private theorem compileCPSteps_preserves {q n : Nat} (hq : 2 ≤ q) (hn : 0 < n) (cnf : CNF n) :
    ∀ (ss : List (CPStep n)) (origPrev : List (CPLineq n)) (st : CompileState q n),
      CompileInv q cnf origPrev st →
      cpStepsValid cnf origPrev ss = true →
      let st' := compileCPSteps q origPrev st ss
      CompileInv q cnf (cpRun origPrev ss) st' ∧
      st'.steps.length ≤ st.steps.length +
        8 * ss.length * (cpStepsBitSizeAux origPrev ss + n + 2) ∧
      cpFixedDivStepsBitSizeAux q [] st'.steps ≤
        cpFixedDivStepsBitSizeAux q [] st.steps +
          320 * natBitLen q * ss.length * (cpStepsBitSizeAux origPrev ss + n + 2) ^ 3 ∧
      cpFixedDivStepsUnarySizeAux q [] st'.steps ≤
        cpFixedDivStepsUnarySizeAux q [] st.steps +
          320 * q * ss.length * (cpStepsUnarySizeAux origPrev ss + n + 2) ^ 5 := by
  intro ss
  induction ss with
  | nil =>
      intro origPrev st hinv _
      simp [compileCPSteps, cpRun]
      exact hinv
  | cons s ss ih =>
      intro origPrev st hinv hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hinv1, hlen1, hb1, hu1⟩ := compileOneCPStep_preserves hq hn cnf origPrev st s hinv hval.1
      set st1 := compileOneCPStep q origPrev st s
      obtain ⟨hinv2, hlen2, hb2, hu2⟩ := ih (origPrev ++ [s.ineq origPrev]) st1 hinv1 hval.2
      dsimp only [compileCPSteps, cpRun]
      have hB_tot : cpStepsBitSizeAux origPrev (s :: ss) =
          cpStepBitSize origPrev s + cpStepsBitSizeAux (origPrev ++ [s.ineq origPrev]) ss := rfl
      have hU_tot : cpStepsUnarySizeAux origPrev (s :: ss) =
          cpStepUnarySize origPrev s + cpStepsUnarySizeAux (origPrev ++ [s.ineq origPrev]) ss := rfl
      refine ⟨hinv2, ?_, ?_, ?_⟩
      · have hle1 : cpStepBitSize origPrev s + n + 2 ≤ cpStepsBitSizeAux origPrev (s :: ss) + n + 2 := by
          rw [hB_tot]; omega
        have hle2 : cpStepsBitSizeAux (origPrev ++ [s.ineq origPrev]) ss + n + 2 ≤
            cpStepsBitSizeAux origPrev (s :: ss) + n + 2 := by rw [hB_tot]; omega
        have h1 : 8 * (cpStepBitSize origPrev s + n + 2) ≤
            8 * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) := Nat.mul_le_mul_left 8 hle1
        have h2 : 8 * ss.length * (cpStepsBitSizeAux (origPrev ++ [s.ineq origPrev]) ss + n + 2) ≤
            8 * ss.length * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) :=
          Nat.mul_le_mul_left _ hle2
        have hsucc : 8 * (s :: ss).length * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) =
            8 * ss.length * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) +
            8 * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) := by
          rw [List.length_cons, Nat.mul_add 8 ss.length 1, Nat.mul_one, Nat.add_mul]
        change (compileCPSteps q (origPrev ++ [s.ineq origPrev]) st1 ss).steps.length ≤ _
        omega
      · have hle1 : (cpStepBitSize origPrev s + n + 2) ^ 3 ≤
            (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) ^ 3 :=
          Nat.pow_le_pow_left (by rw [hB_tot]; omega) 3
        have hle2 : (cpStepsBitSizeAux (origPrev ++ [s.ineq origPrev]) ss + n + 2) ^ 3 ≤
            (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) ^ 3 :=
          Nat.pow_le_pow_left (by rw [hB_tot]; omega) 3
        have h1 := Nat.mul_le_mul_left (320 * natBitLen q) hle1
        have h2 := Nat.mul_le_mul_left (320 * natBitLen q * ss.length) hle2
        have hsucc : 320 * natBitLen q * (s :: ss).length * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) ^ 3 =
            320 * natBitLen q * ss.length * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) ^ 3 +
            320 * natBitLen q * (cpStepsBitSizeAux origPrev (s :: ss) + n + 2) ^ 3 := by
          rw [List.length_cons, Nat.mul_add (320 * natBitLen q) ss.length 1, Nat.mul_one, Nat.add_mul]
        change cpFixedDivStepsBitSizeAux q [] (compileCPSteps q (origPrev ++ [s.ineq origPrev]) st1 ss).steps ≤ _
        omega
      · have hle1 : (cpStepUnarySize origPrev s + n + 2) ^ 5 ≤
            (cpStepsUnarySizeAux origPrev (s :: ss) + n + 2) ^ 5 :=
          Nat.pow_le_pow_left (by rw [hU_tot]; omega) 5
        have hle2 : (cpStepsUnarySizeAux (origPrev ++ [s.ineq origPrev]) ss + n + 2) ^ 5 ≤
            (cpStepsUnarySizeAux origPrev (s :: ss) + n + 2) ^ 5 :=
          Nat.pow_le_pow_left (by rw [hU_tot]; omega) 5
        have h1 := Nat.mul_le_mul_left (320 * q) hle1
        have h2 := Nat.mul_le_mul_left (320 * q * ss.length) hle2
        have hsucc : 320 * q * (s :: ss).length * (cpStepsUnarySizeAux origPrev (s :: ss) + n + 2) ^ 5 =
            320 * q * ss.length * (cpStepsUnarySizeAux origPrev (s :: ss) + n + 2) ^ 5 +
            320 * q * (cpStepsUnarySizeAux origPrev (s :: ss) + n + 2) ^ 5 := by
          rw [List.length_cons, Nat.mul_add (320 * q) ss.length 1, Nat.mul_one, Nat.add_mul]
        change cpFixedDivStepsUnarySizeAux q [] (compileCPSteps q (origPrev ++ [s.ineq origPrev]) st1 ss).steps ≤ _
        omega

private theorem nil_mem_of_unsat_zero_vars {cnf : CNF 0} (hunsat : cnf.Unsatisfiable) :
    ([] : Clause 0) ∈ cnf := by
  by_contra hnot
  have hsat : cnf.eval (fun v => Fin.elim0 v) = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    cases c with
    | nil => exact absurd hc hnot
    | cons l _ => exact Fin.elim0 l.var
  have hf := hunsat (fun v => Fin.elim0 v)
  rw [hsat] at hf; cases hf

private theorem cplineq_scale_one {n : Nat} (l : CPLineq n) : l.scale 1 = l := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.scale]; omega
  · dsimp only [CPLineq.scale]; omega

/-- **Buss–Clote Constructive Compiler (`cp_to_cpFixedDiv`):**
Translates any Cutting Planes refutation `π : CPProof cnf` into a Fixed-Divisor Cutting Planes
refutation `π' : CPFixedDivProof q cnf` for any fixed integer `q ≥ 2`, with simultaneous
explicit polynomial bounds on line count, binary bit-size, and unary weight. -/
theorem cp_to_cpFixedDiv {q n : Nat} (hq : 2 ≤ q) {cnf : CNF n} (π : CPProof cnf) :
    ∃ π' : CPFixedDivProof q cnf,
      π'.size ≤ 16 * (cpProofBitSize π + n + 2) ^ 2 ∧
      cpFixedDivBitSize π' ≤ 400 * natBitLen q * (cpProofBitSize π + n + 2) ^ 4 ∧
      cpFixedDivUnarySize π' ≤ 400 * q * (cpProofUnaryWeightSize π + n + 2) ^ 6 := by
  have hqB : 1 ≤ natBitLen q := natBitLen_pos q
  have hq1 : 1 ≤ q := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : ([] : Clause 0) ∈ cnf := nil_mem_of_unsat_zero_vars (cuttingPlanes_sound π)
    have hcontra0 :
        ((cpFixedDivRun q [] [.axiomClause ([] : Clause 0)]).getD
          (([CPFixedDivStep.axiomClause (q := q) ([] : Clause 0)]).length - 1) (.zero 0)).isContradiction =
          true := by
      simp [cpFixedDivRun, CPFixedDivStep.ineq, clauseToCPLineq, CPLineq.isContradiction]
    let π0 : CPFixedDivProof q cnf :=
      ⟨hq, [.axiomClause []], by simp [cpFixedDivStepsValid, CPFixedDivStep.isValid, hnil],
        List.cons_ne_nil _ _, hcontra0⟩
    refine ⟨π0, ?_, ?_, ?_⟩
    · dsimp only [π0, CPFixedDivProof.size, List.length_singleton]
      have h2 : 4 ≤ (cpProofBitSize π + 0 + 2) ^ 2 :=
        Nat.pow_le_pow_left (show 2 ≤ cpProofBitSize π + 0 + 2 by omega) 2
      omega
    · have hbit1 : cpFixedDivBitSize π0 = 2 := by
        dsimp only [π0, cpFixedDivBitSize, cpFixedDivStepsBitSizeAux, cpFixedDivStepBitSize,
          lineqBitSize, clauseToCPLineq]
        rfl
      rw [hbit1]
      have h4 : 16 ≤ (cpProofBitSize π + 0 + 2) ^ 4 :=
        Nat.pow_le_pow_left (show 2 ≤ cpProofBitSize π + 0 + 2 by omega) 4
      have h400 : 400 ≤ 400 * natBitLen q := Nat.le_mul_of_pos_right 400 hqB
      have hmul : 400 * 16 ≤ 400 * natBitLen q * (cpProofBitSize π + 0 + 2) ^ 4 :=
        Nat.mul_le_mul h400 h4
      omega
    · have hun1 : cpFixedDivUnarySize π0 = 3 := by
        dsimp only [π0, cpFixedDivUnarySize, cpFixedDivStepsUnarySizeAux, cpFixedDivStepUnarySize,
          cplineqUnaryWeight, clauseToCPLineq]
        rfl
      rw [hun1]
      have h6 : 64 ≤ (cpProofUnaryWeightSize π + 0 + 2) ^ 6 :=
        Nat.pow_le_pow_left (show 2 ≤ cpProofUnaryWeightSize π + 0 + 2 by omega) 6
      have h400 : 400 ≤ 400 * q := Nat.le_mul_of_pos_right 400 hq1
      have hmul : 400 * 64 ≤ 400 * q * (cpProofUnaryWeightSize π + 0 + 2) ^ 6 :=
        Nat.mul_le_mul h400 h6
      omega
  · -- Case `0 < n`: initialize with `0 ≥ -1` (3 steps) and compile all steps of `π`
    let v₀ : Fin n := ⟨0, hn⟩
    let initSs := zeroGeNegOneSteps q n 0 v₀
    let initTr := cpFixedDivRun q [] initSs
    obtain ⟨hinit_len_raw, hinit_val_raw, hinit_neg1_raw⟩ :=
      cpFixedDiv_zeroGeNegOne (q := q) cnf [] v₀
    have hinit_len : initSs.length = 3 := hinit_len_raw
    have hinit_val : cpFixedDivStepsValid q cnf [] initSs = true := hinit_val_raw
    have hinit_neg1 : initTr.getD 2 (.zero n) = zeroGeNegOneIneq n := hinit_neg1_raw
    have hinit_tr_len : initTr.length = 3 := by
      dsimp only [initTr]; rw [cpFixedDivRun_length, hinit_len]; rfl
    let st0 : CompileState q n :=
      { steps := initSs, trace := initTr, idxMap := [], done := false }
    have hinv0 : CompileInv q cnf [] st0 :=
      ⟨rfl, hinit_val, Nat.le_of_eq hinit_tr_len.symm, hinit_neg1, rfl,
        fun h => Bool.noConfusion h, fun _ _ hi => nomatch hi⟩
    obtain ⟨hinvF, hlenF, hbF, huF⟩ := compileCPSteps_preserves hq hn cnf π.steps [] st0 hinv0 π.valid
    set stF := compileCPSteps q [] st0 π.steps
    obtain ⟨htraceF, hvalidF, hlen3F, _, hmaplenF, hdoneTF, hdoneFF⟩ := hinvF
    have hlen_bit : π.steps.length ≤ cpProofBitSize π := by
      dsimp only [cpProofBitSize]
      suffices h : ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
          ss.length ≤ cpStepsBitSizeAux prev ss from h [] π.steps
      intro prev ss
      induction ss generalizing prev with
      | nil => exact Nat.le_refl 0
      | cons s ss ih =>
          simp only [List.length_cons, cpStepsBitSizeAux]
          have hp : 1 ≤ cpStepBitSize prev s := by cases s <;> dsimp only [cpStepBitSize] <;> omega
          have := ih (prev ++ [s.ineq prev]); omega
    have hlen_un : π.steps.length ≤ cpProofUnaryWeightSize π := by
      dsimp only [cpProofUnaryWeightSize]
      suffices h : ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
          ss.length ≤ cpStepsUnarySizeAux prev ss from h [] π.steps
      intro prev ss
      induction ss generalizing prev with
      | nil => exact Nat.le_refl 0
      | cons s ss ih =>
          simp only [List.length_cons, cpStepsUnarySizeAux]
          have hp : 1 ≤ cpStepUnarySize prev s := by cases s <;> dsimp only [cpStepUnarySize] <;> omega
          have := ih (prev ++ [s.ineq prev]); omega
    have hinit_bit : cpFixedDivStepsBitSizeAux q [] initSs ≤ 6 * n + 15 := by
      have hbox0 : lineqBitSize (spBoxNonneg v₀) ≤ n + 2 := by
        have h1 := lineqBitSize_boxDeltaIneq_le v₀ true (δ := 1) (δMax := 1) (Nat.le_refl 1)
        have heq : boxDeltaIneq v₀ true 1 = spBoxNonneg v₀ := by
          dsimp only [boxDeltaIneq]; exact cplineq_scale_one _
        rw [heq] at h1; have : natBitLen 1 = 1 := rfl; omega
      have hbox1 : lineqBitSize (spBoxUpper v₀) ≤ n + 2 := by
        have h1 := lineqBitSize_boxDeltaIneq_le v₀ false (δ := 1) (δMax := 1) (Nat.le_refl 1)
        have heq : boxDeltaIneq v₀ false 1 = spBoxUpper v₀ := by
          dsimp only [boxDeltaIneq]; exact cplineq_scale_one _
        rw [heq] at h1; have : natBitLen 1 = 1 := rfl; omega
      have hadd_b : lineqBitSize ((spBoxNonneg v₀).add (spBoxUpper v₀)) ≤ 2 * n + 4 :=
        Nat.le_trans (lineqBitSize_add_le _ _) (by omega)
      dsimp only [initSs, zeroGeNegOneSteps, cpFixedDivStepsBitSizeAux, cpFixedDivStepBitSize,
        CPFixedDivStep.ineq]
      change 1 + lineqBitSize (spBoxNonneg v₀) +
        (1 + lineqBitSize (spBoxUpper v₀) +
        (1 + lineqBitSize (([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 0 (.zero n)) +
          lineqBitSize (([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 1 (.zero n)) +
          lineqBitSize ((([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 0 (.zero n)).add
            (([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 1 (.zero n))) + 0)) ≤ _
      simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      omega
    have hinit_un : cpFixedDivStepsUnarySizeAux q [] initSs ≤ 24 := by
      have hbox0 : cplineqUnaryWeight (spBoxNonneg v₀) ≤ 3 := by
        have h1 := cplineqUnaryWeight_boxDeltaIneq_le v₀ true (δ := 1) (δMax := 1) (Nat.le_refl 1)
        have heq : boxDeltaIneq v₀ true 1 = spBoxNonneg v₀ := by
          dsimp only [boxDeltaIneq]; exact cplineq_scale_one _
        rw [heq] at h1; exact h1
      have hbox1 : cplineqUnaryWeight (spBoxUpper v₀) ≤ 3 := by
        have h1 := cplineqUnaryWeight_boxDeltaIneq_le v₀ false (δ := 1) (δMax := 1) (Nat.le_refl 1)
        have heq : boxDeltaIneq v₀ false 1 = spBoxUpper v₀ := by
          dsimp only [boxDeltaIneq]; exact cplineq_scale_one _
        rw [heq] at h1; exact h1
      have hadd_u : cplineqUnaryWeight ((spBoxNonneg v₀).add (spBoxUpper v₀)) ≤ 6 :=
        Nat.le_trans (cplineqUnaryWeight_add_le _ _) (by omega)
      dsimp only [initSs, zeroGeNegOneSteps, cpFixedDivStepsUnarySizeAux, cpFixedDivStepUnarySize,
        CPFixedDivStep.ineq]
      change 1 + cplineqUnaryWeight (spBoxNonneg v₀) +
        (1 + cplineqUnaryWeight (spBoxUpper v₀) +
        (1 + cplineqUnaryWeight (([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 0 (.zero n)) +
          cplineqUnaryWeight (([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 1 (.zero n)) +
          cplineqUnaryWeight ((([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 0 (.zero n)).add
            (([spBoxNonneg v₀] ++ [spBoxUpper v₀]).getD 1 (.zero n))) + 0)) ≤ _
      simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      omega
    set NB := cpProofBitSize π + n + 2
    set NU := cpProofUnaryWeightSize π + n + 2
    set WB4 := natBitLen q * NB ^ 4
    set WU6 := q * NU ^ 6
    have hNB_def : NB = cpProofBitSize π + n + 2 := rfl
    have hNU_def : NU = cpProofUnaryWeightSize π + n + 2 := rfl
    have hNB1 : 1 ≤ NB := by omega
    have hNU1 : 1 ≤ NU := by omega
    have hNB_le_WB4 : NB ≤ WB4 :=
      Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hNB1 (show 1 ≤ 4 by decide))
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NB ^ 4) hqB)
    have hNU_le_WU6 : NU ≤ WU6 :=
      Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hNU1 (show 1 ≤ 6 by decide))
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (NU ^ 6) hq1)
    have hWB4_pos : 1 ≤ WB4 := Nat.mul_pos hqB (Nat.pow_pos hNB1)
    have hWU6_pos : 1 ≤ WU6 := Nat.mul_pos hq1 (Nat.pow_pos hNU1)
    have hlenF_clean : stF.steps.length ≤ 3 + 8 * π.steps.length * NB := by
      have h0 : stF.steps.length ≤ initSs.length + 8 * π.steps.length * NB := hlenF
      omega
    have hbF_clean : cpFixedDivStepsBitSizeAux q [] stF.steps ≤
        (6 * n + 15) + 320 * (natBitLen q * π.steps.length * NB ^ 3) := by
      have h0 : cpFixedDivStepsBitSizeAux q [] stF.steps ≤
          cpFixedDivStepsBitSizeAux q [] initSs + 320 * natBitLen q * π.steps.length * NB ^ 3 :=
        hbF
      have hassoc : 320 * natBitLen q * π.steps.length * NB ^ 3 =
          320 * (natBitLen q * π.steps.length * NB ^ 3) := by
        rw [Nat.mul_assoc 320, Nat.mul_assoc 320]
      omega
    have huF_clean : cpFixedDivStepsUnarySizeAux q [] stF.steps ≤
        24 + 320 * (q * π.steps.length * NU ^ 5) := by
      have h0 : cpFixedDivStepsUnarySizeAux q [] stF.steps ≤
          cpFixedDivStepsUnarySizeAux q [] initSs + 320 * q * π.steps.length * NU ^ 5 :=
        huF
      have hassoc : 320 * q * π.steps.length * NU ^ 5 = 320 * (q * π.steps.length * NU ^ 5) := by
        rw [Nat.mul_assoc 320, Nat.mul_assoc 320]
      omega
    have hlen_quad : 8 * π.steps.length * NB ≤ 8 * NB ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right NB (by omega))
    have hB_mon : natBitLen q * π.steps.length * NB ^ 3 ≤ WB4 := by
      calc natBitLen q * π.steps.length * NB ^ 3
          ≤ natBitLen q * NB * NB ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = natBitLen q * (NB * NB ^ 3) := by rw [Nat.mul_assoc]
        _ = WB4 := by rw [← Nat.pow_succ']
    have hU_mon : q * π.steps.length * NU ^ 5 ≤ WU6 := by
      calc q * π.steps.length * NU ^ 5
          ≤ q * NU * NU ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = q * (NU * NU ^ 5) := by rw [Nat.mul_assoc]
        _ = WU6 := by rw [← Nat.pow_succ']
    have hstF_len_eq : stF.trace.length = stF.steps.length := by
      rw [htraceF, cpFixedDivRun_length, List.length_nil, Nat.zero_add]
    have hNB2_ge4 : 4 ≤ NB ^ 2 := Nat.pow_le_pow_left (show 2 ≤ NB by omega) 2
    have h6n_le : 6 * n + 15 ≤ 8 * NB := by omega
    cases hdFinal : stF.done with
    | true =>
        have hcontra := hdoneTF hdFinal
        have hne_stF : stF.steps ≠ [] := by
          intro h; rw [h, List.length_nil] at hstF_len_eq; omega
        refine ⟨⟨hq, stF.steps, hvalidF, hne_stF, ?_⟩, ?_, ?_, ?_⟩
        · rw [← htraceF, ← hstF_len_eq]; exact hcontra
        · change stF.steps.length ≤ 16 * NB ^ 2; omega
        · dsimp only [cpFixedDivBitSize]
          rw [Nat.mul_assoc 400 (natBitLen q) (NB ^ 4)]
          change cpFixedDivStepsBitSizeAux q [] stF.steps ≤ 400 * WB4
          omega
        · dsimp only [cpFixedDivUnarySize]
          rw [Nat.mul_assoc 400 q (NU ^ 6)]
          change cpFixedDivStepsUnarySizeAux q [] stF.steps ≤ 400 * WU6
          omega
    | false =>
        have hpos_pi : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
        have hlast_lt : π.steps.length - 1 < (cpRun [] π.steps).length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]; omega
        obtain ⟨hidx_lt, hidx_eq⟩ := hdoneFF hdFinal (π.steps.length - 1) hlast_lt
        let finalIdx := stF.idxMap.getD (π.steps.length - 1) 0
        let finalStep : CPFixedDivStep q n := .scale 1 finalIdx
        let finalSteps := stF.steps ++ [finalStep]
        have hval_final : cpFixedDivStepsValid q cnf [] finalSteps = true := by
          dsimp only [finalSteps]
          rw [cpFixedDivStepsValid_append, hvalidF, Bool.true_and, ← htraceF]
          simp only [cpFixedDivStepsValid, finalStep, CPFixedDivStep.isValid, Bool.and_true,
            decide_eq_true_eq]
          exact hidx_lt
        have hcontra_final :
            ((cpFixedDivRun q [] finalSteps).getD (finalSteps.length - 1) (.zero n)).isContradiction =
              true := by
          dsimp only [finalSteps]
          rw [cpFixedDivRun_append, ← htraceF, List.length_append, List.length_singleton,
            Nat.add_sub_cancel, ← hstF_len_eq]
          dsimp only [cpFixedDivRun]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          dsimp only [finalStep, CPFixedDivStep.ineq]
          rw [cplineq_scale_one, hidx_eq]
          exact π.last_contra
        have hlast_bit_le : lineqBitSize (stF.trace.getD finalIdx (.zero n)) ≤ NB := by
          rw [hidx_eq]
          have hmem_le : ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (k : Nat),
              (∀ j < prev.length, lineqBitSize (prev.getD j (.zero n)) ≤ NB) →
              cpStepsBitSizeAux prev ss ≤ cpProofBitSize π →
              k < (cpRun prev ss).length →
              lineqBitSize ((cpRun prev ss).getD k (.zero n)) ≤ NB := by
            intro prev ss
            induction ss generalizing prev with
            | nil => intro k hprev _ hk; exact hprev k hk
            | cons s ss ih =>
                intro k hprev htot hk
                simp only [cpStepsBitSizeAux] at htot
                apply ih (prev ++ [s.ineq prev]) k _ (by omega) hk
                intro j hj
                rw [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < prev.length
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                  exact hprev j hlt
                · have heq : j = prev.length := by omega
                  subst heq
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  have hs_le : lineqBitSize (s.ineq prev) ≤ cpStepBitSize prev s := by
                    cases s <;> dsimp only [CPStep.ineq, cpStepBitSize]
                    · change lineqBitSize (spBoxNonneg _) ≤ _; omega
                    · change lineqBitSize (spBoxUpper _) ≤ _; omega
                    · omega
                    · omega
                    · omega
                    · omega
                  omega
          exact hmem_le [] π.steps (π.steps.length - 1) (fun _ h => nomatch h) (Nat.le_refl _) hlast_lt
        have hlast_un_le : cplineqUnaryWeight (stF.trace.getD finalIdx (.zero n)) ≤ NU := by
          rw [hidx_eq]
          have hmem_le : ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (k : Nat),
              (∀ j < prev.length, cplineqUnaryWeight (prev.getD j (.zero n)) ≤ NU) →
              cpStepsUnarySizeAux prev ss ≤ cpProofUnaryWeightSize π →
              k < (cpRun prev ss).length →
              cplineqUnaryWeight ((cpRun prev ss).getD k (.zero n)) ≤ NU := by
            intro prev ss
            induction ss generalizing prev with
            | nil => intro k hprev _ hk; exact hprev k hk
            | cons s ss ih =>
                intro k hprev htot hk
                simp only [cpStepsUnarySizeAux] at htot
                apply ih (prev ++ [s.ineq prev]) k _ (by omega) hk
                intro j hj
                rw [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < prev.length
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                  exact hprev j hlt
                · have heq : j = prev.length := by omega
                  subst heq
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  have hs_le : cplineqUnaryWeight (s.ineq prev) ≤ cpStepUnarySize prev s := by
                    cases s <;> dsimp only [CPStep.ineq, cpStepUnarySize]
                    · change cplineqUnaryWeight (spBoxNonneg _) ≤ _; omega
                    · change cplineqUnaryWeight (spBoxUpper _) ≤ _; omega
                    · omega
                    · omega
                    · omega
                    · omega
                  omega
          exact hmem_le [] π.steps (π.steps.length - 1) (fun _ h => nomatch h) (Nat.le_refl _) hlast_lt
        refine ⟨⟨hq, finalSteps, hval_final, by simp [finalSteps], hcontra_final⟩, ?_, ?_, ?_⟩
        · change finalSteps.length ≤ 16 * NB ^ 2
          dsimp only [finalSteps]
          rw [List.length_append, List.length_singleton]
          omega
        · dsimp only [cpFixedDivBitSize, finalSteps]
          rw [Nat.mul_assoc 400 (natBitLen q) (NB ^ 4)]
          change cpFixedDivStepsBitSizeAux q [] (stF.steps ++ [finalStep]) ≤ 400 * WB4
          rw [cpFixedDivStepsBitSizeAux_append, ← htraceF]
          simp only [cpFixedDivStepsBitSizeAux, cpFixedDivStepBitSize, finalStep, cplineq_scale_one,
            Nat.add_zero]
          have hlog2 : Nat.log2 2 = 1 := rfl
          rw [hlog2]; omega
        · dsimp only [cpFixedDivUnarySize, finalSteps]
          rw [Nat.mul_assoc 400 q (NU ^ 6)]
          change cpFixedDivStepsUnarySizeAux q [] (stF.steps ++ [finalStep]) ≤ 400 * WU6
          rw [cpFixedDivStepsUnarySizeAux_append, ← htraceF]
          simp only [cpFixedDivStepsUnarySizeAux, cpFixedDivStepUnarySize, finalStep,
            cplineq_scale_one, Nat.add_zero]
          omega

/-! ## Section 3: Buss & Clote (1996) Landmark Fixed-Divisor Equivalence & All-Divisor Collapse -/

/-- **Buss & Clote (1996) Binary Bit-Size Simulation (`cpFixedDivBit_p_simulates_cpBit`):**
For every fixed integer `q ≥ 2`, `CP_q` polynomially simulates full arbitrary-divisor `CP`
in binary bit-size (`≤ 400 * natBitLen q * (bitSize + cnfSize + n + 2) ^ 4`). -/
theorem cpFixedDivBit_p_simulates_cpBit {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivBitSystem q) bitCuttingPlanesSystem := by
  refine ⟨400 * natBitLen q, 4, fun {n cnf} (π : CPProof cnf) => ?_⟩
  obtain ⟨π', _, hbit, _⟩ := cp_to_cpFixedDiv hq π
  refine ⟨π', Nat.le_trans hbit ?_⟩
  dsimp only [bitCuttingPlanesSystem]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)

/-- **Buss & Clote (1996) Unary-Weight Simulation (`cpFixedDivUnary_p_simulates_cpUnary`):**
For every fixed integer `q ≥ 2`, unary-weight `CP*_q` polynomially simulates full arbitrary-divisor
unary-weight `CP*` (`≤ 400 * q * (unarySize + cnfSize + n + 2) ^ 6`). -/
theorem cpFixedDivUnary_p_simulates_cpUnary {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivUnarySystem q) unaryCPWeightSystem := by
  refine ⟨400 * q, 6, fun {n cnf} (π : CPProof cnf) => ?_⟩
  obtain ⟨π', _, _, hun⟩ := cp_to_cpFixedDiv hq π
  refine ⟨π', Nat.le_trans hun ?_⟩
  dsimp only [unaryCPWeightSystem]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)

/-- **Buss & Clote (1996) Landmark Fixed-Divisor Equivalence — Bit-Size (`cp_p_equiv_cpFixedDiv_bit`):**
For every fixed integer `q ≥ 2`, `CP_q ≡_p CP` in binary bit-size. -/
theorem cp_p_equiv_cpFixedDiv_bit {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivBitSystem q) bitCuttingPlanesSystem ∧
    PSimulates bitCuttingPlanesSystem (cpFixedDivBitSystem q) :=
  ⟨cpFixedDivBit_p_simulates_cpBit hq, cpBit_p_simulates_cpFixedDivBit q⟩

/-- **Buss & Clote (1996) Landmark Fixed-Divisor Equivalence — Unary Weight (`cp_p_equiv_cpFixedDiv_unary`):**
For every fixed integer `q ≥ 2`, `CP*_q ≡_p CP*` in unary weight. -/
theorem cp_p_equiv_cpFixedDiv_unary {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivUnarySystem q) unaryCPWeightSystem ∧
    PSimulates unaryCPWeightSystem (cpFixedDivUnarySystem q) :=
  ⟨cpFixedDivUnary_p_simulates_cpUnary hq, cpUnary_p_simulates_cpFixedDivUnary q⟩

/-- **Binary-Division Equivalence `CP_2 ≡_p CP` (Bit-Size):**
Cutting Planes restricted solely to dividing by `2` is `p`-equivalent to full Cutting Planes. -/
theorem cp2_p_equiv_cp_bit :
    PSimulates cp2BitSystem bitCuttingPlanesSystem ∧
    PSimulates bitCuttingPlanesSystem cp2BitSystem :=
  cp_p_equiv_cpFixedDiv_bit (Nat.le_refl 2)

/-- **Binary-Division Equivalence `CP*_2 ≡_p CP*` (Unary Weight):**
Unary-weight Cutting Planes restricted solely to dividing by `2` is `p`-equivalent to `CP*`. -/
theorem cp2_p_equiv_cp_unary :
    PSimulates cp2UnarySystem unaryCPWeightSystem ∧
    PSimulates unaryCPWeightSystem cp2UnarySystem :=
  cp_p_equiv_cpFixedDiv_unary (Nat.le_refl 2)

/-- **All-Divisor Collapse (`cpFixedDiv_all_divisor_collapse`):**
For any two fixed integer divisors `q₁ ≥ 2` and `q₂ ≥ 2`, `CP_{q₁} ≡_p CP_{q₂} ≡_p CP`
simultaneously in binary bit-size and in unary weight. -/
theorem cpFixedDiv_all_divisor_collapse {q₁ q₂ : Nat} (h₁ : 2 ≤ q₁) (h₂ : 2 ≤ q₂) :
    (PSimulates (cpFixedDivBitSystem q₁) (cpFixedDivBitSystem q₂) ∧
     PSimulates (cpFixedDivBitSystem q₂) (cpFixedDivBitSystem q₁)) ∧
    (PSimulates (cpFixedDivUnarySystem q₁) (cpFixedDivUnarySystem q₂) ∧
     PSimulates (cpFixedDivUnarySystem q₂) (cpFixedDivUnarySystem q₁)) :=
  ⟨⟨PSimulates.trans (cpFixedDivBit_p_simulates_cpBit h₁) (cpBit_p_simulates_cpFixedDivBit q₂),
    PSimulates.trans (cpFixedDivBit_p_simulates_cpBit h₂) (cpBit_p_simulates_cpFixedDivBit q₁)⟩,
   ⟨PSimulates.trans (cpFixedDivUnary_p_simulates_cpUnary h₁) (cpUnary_p_simulates_cpFixedDivUnary q₂),
    PSimulates.trans (cpFixedDivUnary_p_simulates_cpUnary h₂) (cpUnary_p_simulates_cpFixedDivUnary q₁)⟩⟩

/-- **`CP_q` Line-Count Simulation of Bit-Size `CP`:**
Any `CPProof cnf` translates into a `CPFixedDivProof q cnf` of line count at most
`16 * (cpProofBitSize π + cnfSize cnf + n + 2) ^ 2`. -/
theorem cpFixedDivLine_p_simulates_cpBit {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivLineSystem q) bitCuttingPlanesSystem := by
  refine ⟨16, 2, fun {n cnf} (π : CPProof cnf) => ?_⟩
  obtain ⟨π', hsz, _, _⟩ := cp_to_cpFixedDiv hq π
  refine ⟨π', Nat.le_trans hsz ?_⟩
  dsimp only [bitCuttingPlanesSystem]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)

end PNP.BussCloteCPDivisorEquiv
