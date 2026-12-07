/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundaryExpanderKCNFCore
import PNP.AlgebraicProofCore

/-!
# Boundary-Expander Coset `R`-Operator & Cyclotomic `𝔽₃` Algebra Core

Unified group-algebra reduction operator infrastructure underlying the Buss–Grigoriev–Impagliazzo–Pitassi
(*JCSS* 2001) and Alekhnovich–Razborov (*FOCS* 2001) Polynomial Calculus (`PC` / `PCR`) degree lower
bounds on `(r, 2)`-unique-neighbor boundary expanders:

1. **Finite Group Algebra `ZModGroupAlg K q n` & Support Weight (`Section 1`):**
   - Convolution algebra over `(Fin n → ZMod q) → K` with basis `basis u`, scalar embedding
     `ofScalar : K →+* ZModGroupAlg K q n`, and support-weight filtration `algSupportWtLe D`.
2. **`ZMod q` Unique-Neighbor Expansion & Canonical Coset `R`-Operator (`Section 2`):**
   - Proves `boundary_expander_zmodWt_lb`: for any `(r, c)`-boundary expander `M` and `lam` of
     Hamming weight `zmodWt lam ≤ r`, `c * zmodWt lam ≤ zmodWt (zmodMatT M lam)`.
   - Constructs the exact coset neighborhood `localCoset M K u`, base-`q` rank key `zmodRankKey`,
     unique canonical representative `canonRep M K u`, unique offset `canonLam M K u`, and linear
     coset reduction operator `cosetROp`, proving `cosetROp_one`, the row-shift eigen-law
     `cosetROp_row_shift`, generator multiplication invariance `cosetROp_mul_gen`, and the
     general `PCProof` degree-lower-bound engine `pc_deg_lb_of_groupAlg_R`.
3. **Cyclotomic Ring Extension `OmegaExt F` (`1 + ω + ω² = 0`) & `ZMod 3` Idempotents (`Section 3`):**
   - Adjoins a formal cube root of unity `ω` (`ω² = -1 - ω`) to any field `F` with `(3 : F) ≠ 0`,
     proves invertibility of `ω^a - ω^b` for `a ≠ b : ZMod 3`, and constructs the three orthogonal
     Fourier idempotents `mod3Idemp F j t` (`t ∈ ZMod 3`) satisfying `Z^{δ_j} * P(j, t) = ω^t • P(j, t)`,
     `P(j, 0) + P(j, 1) + P(j, 2) = 1`, `P(j, t)² = P(j, t)`, and `P(j, t₁) * P(j, t₂) = 0` (`t₁ ≠ t₂`).

## References & Attribution

- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *"Linear gaps between
  degrees for the polynomial calculus modulo distinct primes"*, J. Comput. Syst. Sci. 62(2):267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *"Lower bounds for polynomial calculus:
  non-binomial case"*, *FOCS* 2001, 290–299.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/PolynomialCalculus/Resolution.lean` and `TseitinExpander`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ExpanderCosetROperatorCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.AlgebraicProofCore

/-! ## Section 1: `ZMod q` Hamming Weight, Boundary Expansion, & Finite Group Algebra -/

/-- Hamming weight `|{i | v i ≠ 0}|` of a `ZMod q`-vector `v : Fin k → ZMod q`. -/
def zmodWt {q k : Nat} (v : Fin k → ZMod q) : Nat :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- `zmodWt 0 = 0`. -/
@[simp] theorem zmodWt_zero {q k : Nat} : zmodWt (0 : Fin k → ZMod q) = 0 := by
  simp [zmodWt]

/-- `zmodWt v = 0 ↔ v = 0`. -/
theorem zmodWt_eq_zero_iff {q k : Nat} {v : Fin k → ZMod q} :
    zmodWt v = 0 ↔ v = 0 := by
  dsimp only [zmodWt]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hnz; exact h (Finset.mem_univ i) hnz
  · intro hv i _; rw [hv]; exact not_not.mpr rfl

/-- Negation preserves `zmodWt`. -/
@[simp] theorem zmodWt_neg {q k : Nat} (v : Fin k → ZMod q) :
    zmodWt (-v) = zmodWt v := by
  dsimp only [zmodWt]
  congr 1; ext i; simp

/-- Subadditivity `zmodWt (u + v) ≤ zmodWt u + zmodWt v`. -/
theorem zmodWt_add_le {q k : Nat} (u v : Fin k → ZMod q) :
    zmodWt (u + v) ≤ zmodWt u + zmodWt v := by
  dsimp only [zmodWt]
  have hsub : (Finset.univ.filter fun i => (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => v i ≠ 0) := by
    intro i hi
    have hnz := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hu : u i = 0
    · right; refine ⟨Finset.mem_univ i, fun hv => hnz ?_⟩; simp [hu, hv]
    · left; exact ⟨Finset.mem_univ i, hu⟩
  exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Subtraction triangle inequality `zmodWt (u - v) ≤ zmodWt u + zmodWt v`. -/
theorem zmodWt_sub_le {q k : Nat} (u v : Fin k → ZMod q) :
    zmodWt (u - v) ≤ zmodWt u + zmodWt v := by
  rw [sub_eq_add_neg, ← zmodWt_neg v]
  exact zmodWt_add_le u (-v)

/-- Coordinate unit vector `t • e_j` in `Fin k → ZMod q`. -/
def zmodUnitVec {q k : Nat} (j : Fin k) (t : ZMod q) : Fin k → ZMod q :=
  fun j' => if j' = j then t else 0

/-- Hamming weight of `zmodUnitVec j t` is at most `1`. -/
theorem zmodWt_unitVec_le {q k : Nat} (j : Fin k) (t : ZMod q) :
    zmodWt (zmodUnitVec j t) ≤ 1 := by
  dsimp only [zmodWt, zmodUnitVec]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  by_cases haj : a = j
  · by_cases hbj : b = j
    · exact haj.trans hbj.symm
    · simp [hbj] at hb'
  · simp [haj] at ha'

/-- Scaled row vector `s • row_i(M)` in `Fin n → ZMod q`. -/
def rowZModVec {q m n : Nat} (M : F2Matrix m n) (i : Fin m) (s : ZMod q) : Fin n → ZMod q :=
  fun j => if M i j then s else 0

/-- Hamming weight of `rowZModVec M i s` is bounded by `(rowSupport M i).length`. -/
theorem zmodWt_rowZModVec_le {q m n : Nat} (M : F2Matrix m n) (i : Fin m) (s : ZMod q) :
    zmodWt (rowZModVec M i s) ≤ (rowSupport M i).length := by
  dsimp only [zmodWt, rowZModVec]
  have hsub : (Finset.univ.filter fun j => (if M i j then s else 0) ≠ 0) ⊆
      (rowSupport M i).toFinset := by
    intro j hj
    have hnz := (Finset.mem_filter.mp hj).2
    rw [List.mem_toFinset, mem_rowSupport_iff]
    cases hM : M i j
    · simp [hM] at hnz
    · rfl
  exact Nat.le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)

/-- Transpose matrix-vector product `Mᵀ · lam` over `ZMod q`. -/
def zmodMatT {q m n : Nat} (M : F2Matrix m n) (lam : Fin m → ZMod q) : Fin n → ZMod q :=
  fun j => ∑ i : Fin m, if M i j then lam i else 0

/-- `zmodMatT M 0 = 0`. -/
@[simp] theorem zmodMatT_zero {q m n : Nat} (M : F2Matrix m n) :
    zmodMatT M (0 : Fin m → ZMod q) = 0 := by
  funext j; simp [zmodMatT]

/-- `zmodMatT M` preserves addition. -/
theorem zmodMatT_add {q m n : Nat} (M : F2Matrix m n) (lam₁ lam₂ : Fin m → ZMod q) :
    zmodMatT M (lam₁ + lam₂) = zmodMatT M lam₁ + zmodMatT M lam₂ := by
  funext j
  dsimp only [zmodMatT, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases M i j <;> simp

/-- `zmodMatT M` commutes with negation. -/
theorem zmodMatT_neg {q m n : Nat} (M : F2Matrix m n) (lam : Fin m → ZMod q) :
    zmodMatT M (-lam) = -zmodMatT M lam := by
  funext j
  dsimp only [zmodMatT, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases M i j <;> simp

/-- `zmodMatT M` preserves subtraction. -/
theorem zmodMatT_sub {q m n : Nat} (M : F2Matrix m n) (lam₁ lam₂ : Fin m → ZMod q) :
    zmodMatT M (lam₁ - lam₂) = zmodMatT M lam₁ - zmodMatT M lam₂ := by
  rw [sub_eq_add_neg, zmodMatT_add, zmodMatT_neg, sub_eq_add_neg]

/-- `zmodMatT M` maps `zmodUnitVec i s` to `rowZModVec M i s`. -/
theorem zmodMatT_unitVec {q m n : Nat} (M : F2Matrix m n) (i : Fin m) (s : ZMod q) :
    zmodMatT M (zmodUnitVec i s) = rowZModVec M i s := by
  funext j
  dsimp only [zmodMatT, zmodUnitVec, rowZModVec]
  have hrew : (∑ k : Fin m, if M k j then (if k = i then s else 0) else 0) =
      ∑ k : Fin m, if k = i then (if M i j then s else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k i with rfl | hki
    · cases M k j <;> simp
    · simp [hki]
  rw [hrew, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- **`ZMod q` Unique-Neighbor Boundary Expansion (`boundary_expander_zmodWt_lb`):**
if `M` is an `(r, c)`-boundary expander and `zmodWt lam ≤ r`, then
`c * zmodWt lam ≤ zmodWt (zmodMatT M lam)`. -/
theorem boundary_expander_zmodWt_lb {q m n r c : Nat} (M : F2Matrix m n)
    (hexp : IsBoundaryExpander M r c) {lam : Fin m → ZMod q} (hwt : zmodWt lam ≤ r) :
    c * zmodWt lam ≤ zmodWt (zmodMatT M lam) := by
  let I := (List.finRange m).filter (fun i => decide (lam i ≠ 0))
  have hI_nd : I.Nodup := (List.nodup_finRange m).filter _
  have hI_eq_wt : I.length = zmodWt lam := by
    rw [← List.toFinset_card_of_nodup hI_nd]
    dsimp only [zmodWt, I]
    congr 1; ext i
    simp [List.mem_filter, List.mem_finRange]
  have hbd := hexp I hI_nd (by omega)
  have hU_nd := uniqueNeighbors_nodup M I
  have hsub : (uniqueNeighbors M I).toFinset ⊆
      Finset.univ.filter (fun j => zmodMatT M lam j ≠ 0) := by
    intro j hj
    rw [List.mem_toFinset] at hj
    obtain ⟨i₀, hi₀I, hMi₀, hother, _⟩ := uniqueNeighbor_unique_row M hj
    have hlam_i₀ : lam i₀ ≠ 0 := of_decide_eq_true (List.mem_filter.mp hi₀I).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    have hval : zmodMatT M lam j = lam i₀ := by
      dsimp only [zmodMatT]
      rw [Finset.sum_eq_single i₀]
      · simp [hMi₀]
      · intro i _ hne
        by_cases hli : lam i = 0
        · simp [hli]
        · have hiI : i ∈ I :=
            List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hli⟩
          simp [hother i hiI hne]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    rw [hval]; exact hlam_i₀
  calc c * zmodWt lam = c * I.length := by rw [hI_eq_wt]
    _ ≤ (uniqueNeighbors M I).length := hbd
    _ = (uniqueNeighbors M I).toFinset.card := (List.toFinset_card_of_nodup hU_nd).symm
    _ ≤ zmodWt (zmodMatT M lam) := Finset.card_le_card hsub

/-- Finite convolution group algebra `(Fin n → ZMod q) → K`. -/
@[ext]
structure ZModGroupAlg (K : Type) (q n : Nat) where
  -- Coefficient of group element `u : Fin n → ZMod q`.
  coeff : (Fin n → ZMod q) → K

namespace ZModGroupAlg

section RingStructure

variable {K : Type} [CommRing K] {q n : Nat} [NeZero q]

/-- Zero element of `ZModGroupAlg K q n`. -/
def zero : ZModGroupAlg K q n := ⟨fun _ => 0⟩

/-- Multiplicative identity `1 = Z^0` of `ZModGroupAlg K q n`. -/
def one : ZModGroupAlg K q n := ⟨fun w => if w = 0 then 1 else 0⟩

/-- Pointwise addition in `ZModGroupAlg K q n`. -/
def add (a b : ZModGroupAlg K q n) : ZModGroupAlg K q n :=
  ⟨fun w => a.coeff w + b.coeff w⟩

/-- Pointwise negation in `ZModGroupAlg K q n`. -/
def neg (a : ZModGroupAlg K q n) : ZModGroupAlg K q n :=
  ⟨fun w => -a.coeff w⟩

/-- Pointwise subtraction in `ZModGroupAlg K q n`. -/
def sub (a b : ZModGroupAlg K q n) : ZModGroupAlg K q n :=
  ⟨fun w => a.coeff w - b.coeff w⟩

/-- Group convolution `(a * b)_w = ∑_u a_u b_{w - u}`. -/
noncomputable def mul (a b : ZModGroupAlg K q n) : ZModGroupAlg K q n :=
  ⟨fun w => ∑ u : Fin n → ZMod q, a.coeff u * b.coeff (w - u)⟩

/-- Scalar multiplication `(c • a)_w = c * a_w`. -/
def smulK (c : K) (a : ZModGroupAlg K q n) : ZModGroupAlg K q n :=
  ⟨fun w => c * a.coeff w⟩

-- Commutative ring structure on `ZModGroupAlg K q n`.
noncomputable instance instCommRing : CommRing (ZModGroupAlg K q n) where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  nsmul k a := ⟨fun w => k • a.coeff w⟩
  zsmul k a := ⟨fun w => k • a.coeff w⟩
  natCast k := ⟨fun w => if w = 0 then (k : K) else 0⟩
  intCast k := ⟨fun w => if w = 0 then (k : K) else 0⟩
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  nsmul_zero a := by ext w; exact zero_nsmul _
  nsmul_succ k a := by ext w; exact succ_nsmul _ _
  zsmul_zero' a := by ext w; exact zero_zsmul _
  zsmul_succ' k a := by ext w; exact SubNegMonoid.zsmul_succ' k (a.coeff w)
  zsmul_neg' k a := by ext w; exact SubNegMonoid.zsmul_neg' k (a.coeff w)
  sub_eq_add_neg a b := by ext w; exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext w; exact neg_add_cancel _
  add_comm a b := by ext w; exact add_comm _ _
  left_distrib a b c := by
    ext w
    change (∑ u, a.coeff u * (b.coeff (w - u) + c.coeff (w - u))) =
      (∑ u, a.coeff u * b.coeff (w - u)) + ∑ u, a.coeff u * c.coeff (w - u)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => mul_add _ _ _
  right_distrib a b c := by
    ext w
    change (∑ u, (a.coeff u + b.coeff u) * c.coeff (w - u)) =
      (∑ u, a.coeff u * c.coeff (w - u)) + ∑ u, b.coeff u * c.coeff (w - u)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => add_mul _ _ _
  zero_mul a := by
    ext w; change (∑ u, 0 * a.coeff (w - u)) = 0; simp
  mul_zero a := by
    ext w; change (∑ u, a.coeff u * 0) = 0; simp
  one_mul a := by
    ext w
    change (∑ u, (if u = 0 then (1 : K) else 0) * a.coeff (w - u)) = a.coeff w
    simp [ite_mul, sub_zero]
  mul_one a := by
    ext w
    change (∑ u, a.coeff u * (if w - u = 0 then (1 : K) else 0)) = a.coeff w
    have hrew : (∑ u : Fin n → ZMod q, a.coeff u * (if w - u = 0 then (1 : K) else 0)) =
        ∑ u : Fin n → ZMod q, if u = w then a.coeff u else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = w
      · subst hu; simp
      · have hne : w - u ≠ 0 := fun h => hu (sub_eq_zero.mp h).symm
        simp [hu, hne]
    rw [hrew, Finset.sum_ite_eq' Finset.univ w]; simp
  mul_comm a b := by
    ext w
    change (∑ u, a.coeff u * b.coeff (w - u)) = ∑ v, b.coeff v * a.coeff (w - v)
    rw [← Equiv.sum_comp (Equiv.subLeft w)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change a.coeff (w - v) * b.coeff (w - (w - v)) = b.coeff v * a.coeff (w - v)
    rw [sub_sub_cancel, mul_comm]
  mul_assoc a b c := by
    ext w
    change (∑ v, (∑ u, a.coeff u * b.coeff (v - u)) * c.coeff (w - v)) =
      ∑ u, a.coeff u * ∑ v', b.coeff v' * c.coeff ((w - u) - v')
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight u)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    change a.coeff u * b.coeff (v' + u - u) * c.coeff (w - (v' + u)) =
      a.coeff u * (b.coeff v' * c.coeff (w - u - v'))
    rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap, mul_assoc]
  natCast_zero := by
    ext w
    change (if w = 0 then ((0 : Nat) : K) else 0) = 0
    simp
  natCast_succ k := by
    ext w; change (if w = 0 then ((k + 1 : Nat) : K) else 0) =
      (if w = 0 then (k : K) else 0) + (if w = 0 then 1 else 0)
    split_ifs <;> simp
  intCast_ofNat k := by
    ext w
    change (if w = 0 then ((Int.ofNat k : Int) : K) else 0) =
      if w = 0 then (k : K) else 0
    split_ifs
    · exact Ring.intCast_ofNat k
    · rfl
  intCast_negSucc k := by
    ext w
    change (if w = 0 then (Int.negSucc k : K) else 0) = -(if w = 0 then ((k + 1 : Nat) : K) else 0)
    split_ifs
    · exact Int.cast_negSucc k
    · simp

/-- `K`-module scalar multiplication on `ZModGroupAlg K q n`. -/
instance instSMul : SMul K (ZModGroupAlg K q n) where
  smul := smulK

/-- Coefficient of `0` is `0`. -/
@[simp] theorem coeff_zero (w : Fin n → ZMod q) : (0 : ZModGroupAlg K q n).coeff w = 0 := rfl

/-- Coefficient of `1` is `[w = 0]`. -/
@[simp] theorem coeff_one (w : Fin n → ZMod q) :
    (1 : ZModGroupAlg K q n).coeff w = if w = 0 then 1 else 0 := rfl

/-- Coefficient of `a + b`. -/
@[simp] theorem coeff_add (a b : ZModGroupAlg K q n) (w : Fin n → ZMod q) :
    (a + b).coeff w = a.coeff w + b.coeff w := rfl

/-- Coefficient of `-a`. -/
@[simp] theorem coeff_neg (a : ZModGroupAlg K q n) (w : Fin n → ZMod q) :
    (-a).coeff w = -a.coeff w := rfl

/-- Coefficient of `a - b`. -/
@[simp] theorem coeff_sub (a b : ZModGroupAlg K q n) (w : Fin n → ZMod q) :
    (a - b).coeff w = a.coeff w - b.coeff w := rfl

/-- Coefficient of `c • a`. -/
@[simp] theorem coeff_smul (c : K) (a : ZModGroupAlg K q n) (w : Fin n → ZMod q) :
    (c • a).coeff w = c * a.coeff w := rfl

/-- Convolution formula for `(a * b).coeff w`. -/
theorem coeff_mul (a b : ZModGroupAlg K q n) (w : Fin n → ZMod q) :
    (a * b).coeff w = ∑ u : Fin n → ZMod q, a.coeff u * b.coeff (w - u) := rfl

/-- Linearity of `.coeff w` across finite sums. -/
theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → ZModGroupAlg K q n) (w : Fin n → ZMod q) :
    (∑ x ∈ s, f x).coeff w = ∑ x ∈ s, (f x).coeff w := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]

/-- `K`-module structure on `ZModGroupAlg K q n`. -/
instance instModule : Module K (ZModGroupAlg K q n) where
  one_smul a := by ext w; exact one_mul _
  mul_smul c₁ c₂ a := by ext w; exact mul_assoc _ _ _
  smul_zero c := by ext w; exact mul_zero _
  smul_add c a b := by ext w; exact mul_add _ _ _
  add_smul c₁ c₂ a := by ext w; exact add_mul _ _ _
  zero_smul a := by ext w; exact zero_mul _

/-- Left scalar associativity `(c • a) * b = c • (a * b)`. -/
theorem smul_mul_assoc_alg (c : K) (a b : ZModGroupAlg K q n) :
    (c • a) * b = c • (a * b) := by
  ext w
  rw [coeff_mul, coeff_smul, coeff_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [coeff_smul, mul_assoc]

/-- Right scalar commutativity `a * (c • b) = c • (a * b)`. -/
theorem mul_smul_comm_alg (c : K) (a b : ZModGroupAlg K q n) :
    a * (c • b) = c • (a * b) := by
  rw [mul_comm, smul_mul_assoc_alg, mul_comm]

/-- Basis element `Z^u` in `ZModGroupAlg K q n`. -/
def basis (u : Fin n → ZMod q) : ZModGroupAlg K q n :=
  ⟨fun w => if w = u then 1 else 0⟩

/-- `basis 0 = 1`. -/
@[simp] theorem basis_zero : (basis 0 : ZModGroupAlg K q n) = 1 := rfl

/-- Coefficient of `basis u` at `w`. -/
@[simp] theorem coeff_basis (u w : Fin n → ZMod q) :
    (basis u : ZModGroupAlg K q n).coeff w = if w = u then 1 else 0 := rfl

/-- Multiplication of group basis elements: `Z^u * Z^v = Z^{u + v}`. -/
@[simp] theorem basis_mul_basis (u v : Fin n → ZMod q) :
    (basis u : ZModGroupAlg K q n) * basis v = basis (u + v) := by
  ext w
  rw [coeff_mul, coeff_basis]
  simp only [coeff_basis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases h : w - u = v
  · have hw : w = u + v := by rw [← h]; abel
    simp [h, hw]
  · have hw : w ≠ u + v := fun e => h (by rw [e]; abel)
    simp [h, hw]

/-- Basis expansion `g = ∑_u g_u • Z^u`. -/
theorem as_sum_basis (g : ZModGroupAlg K q n) :
    g = ∑ u : Fin n → ZMod q, g.coeff u • basis u := by
  ext w
  rw [coeff_sum]
  simp [coeff_smul, coeff_basis]

/-- Scalar ring homomorphism `K →+* ZModGroupAlg K q n` (`c ↦ c • 1`). -/
noncomputable def ofScalar (K : Type) [CommRing K] (q n : Nat) [NeZero q] :
    K →+* ZModGroupAlg K q n where
  toFun c := c • 1
  map_one' := one_smul K 1
  map_zero' := zero_smul K 1
  map_add' a b := add_smul a b 1
  map_mul' a b := by
    rw [mul_smul_comm_alg, smul_mul_assoc_alg, one_mul, smul_smul, mul_comm]

/-- Multiplying by `ofScalar K q n c` equals scalar multiplication `c • g`. -/
theorem ofScalar_mul_eq_smul (c : K) (g : ZModGroupAlg K q n) :
    ofScalar K q n c * g = c • g := by
  change (c • (1 : ZModGroupAlg K q n)) * g = c • g
  rw [smul_mul_assoc_alg, one_mul]

/-- Support-weight bound `zmodWt w ≤ D` for all `w` with `g.coeff w ≠ 0`. -/
def algSupportWtLe (D : Nat) (g : ZModGroupAlg K q n) : Prop :=
  ∀ w : Fin n → ZMod q, g.coeff w ≠ 0 → zmodWt w ≤ D

/-- Monotonicity of `algSupportWtLe` in the weight bound `D`. -/
theorem algSupportWtLe_mono {D₁ D₂ : Nat} (h : D₁ ≤ D₂) {g : ZModGroupAlg K q n}
    (hg : algSupportWtLe D₁ g) : algSupportWtLe D₂ g :=
  fun w hw => Nat.le_trans (hg w hw) h

/-- `0` satisfies `algSupportWtLe D` for every `D`. -/
theorem algSupportWtLe_zero (D : Nat) : algSupportWtLe D (0 : ZModGroupAlg K q n) :=
  fun _ hw => absurd rfl hw

/-- `1` satisfies `algSupportWtLe D` for every `D`. -/
theorem algSupportWtLe_one (D : Nat) : algSupportWtLe D (1 : ZModGroupAlg K q n) := by
  intro w hw
  rw [coeff_one] at hw
  by_cases h0 : w = 0
  · subst h0; simp
  · simp [h0] at hw

/-- `ofScalar K q n c` satisfies `algSupportWtLe D` for every `D`. -/
theorem algSupportWtLe_ofScalar (D : Nat) (c : K) :
    algSupportWtLe D (ofScalar K q n c) := by
  intro w hw
  change (c • (1 : ZModGroupAlg K q n)).coeff w ≠ 0 at hw
  rw [coeff_smul, coeff_one] at hw
  by_cases h0 : w = 0
  · subst h0; simp
  · simp [h0] at hw

/-- `basis u` satisfies `algSupportWtLe D` whenever `zmodWt u ≤ D`. -/
theorem algSupportWtLe_basis {D : Nat} {u : Fin n → ZMod q} (hu : zmodWt u ≤ D) :
    algSupportWtLe D (basis u : ZModGroupAlg K q n) := by
  intro w hw
  rw [coeff_basis] at hw
  by_cases hwu : w = u
  · subst hwu; exact hu
  · simp [hwu] at hw

/-- `algSupportWtLe D` is closed under addition. -/
theorem algSupportWtLe_add {D : Nat} {a b : ZModGroupAlg K q n}
    (ha : algSupportWtLe D a) (hb : algSupportWtLe D b) :
    algSupportWtLe D (a + b) := by
  intro w hw
  rw [coeff_add] at hw
  by_cases ha0 : a.coeff w = 0
  · rw [ha0, zero_add] at hw; exact hb w hw
  · exact ha w ha0

/-- `algSupportWtLe D` is closed under negation. -/
theorem algSupportWtLe_neg {D : Nat} {a : ZModGroupAlg K q n}
    (ha : algSupportWtLe D a) : algSupportWtLe D (-a) :=
  fun w hw => ha w (by simpa using hw)

/-- `algSupportWtLe D` is closed under subtraction. -/
theorem algSupportWtLe_sub {D : Nat} {a b : ZModGroupAlg K q n}
    (ha : algSupportWtLe D a) (hb : algSupportWtLe D b) :
    algSupportWtLe D (a - b) := by
  rw [sub_eq_add_neg]; exact algSupportWtLe_add ha (algSupportWtLe_neg hb)

/-- `algSupportWtLe D` is closed under scalar multiplication. -/
theorem algSupportWtLe_smul {D : Nat} (c : K) {a : ZModGroupAlg K q n}
    (ha : algSupportWtLe D a) : algSupportWtLe D (c • a) :=
  fun w hw => ha w (fun h0 => hw (by simp [h0]))

/-- Convolution adds support-weight bounds (`D₁ + D₂`). -/
theorem algSupportWtLe_mul {D₁ D₂ : Nat} {a b : ZModGroupAlg K q n}
    (ha : algSupportWtLe D₁ a) (hb : algSupportWtLe D₂ b) :
    algSupportWtLe (D₁ + D₂) (a * b) := by
  intro w hw
  rw [coeff_mul] at hw
  obtain ⟨u, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hau : a.coeff u ≠ 0 := left_ne_zero_of_mul hnz
  have hbv : b.coeff (w - u) ≠ 0 := right_ne_zero_of_mul hnz
  have hw_eq : w = u + (w - u) := by abel
  rw [hw_eq]
  exact Nat.le_trans (zmodWt_add_le u (w - u)) (Nat.add_le_add (ha u hau) (hb (w - u) hbv))

/-- `k`-th power multiplies support-weight bound by `k`. -/
theorem algSupportWtLe_pow {D : Nat} {a : ZModGroupAlg K q n}
    (ha : algSupportWtLe D a) (k : Nat) :
    algSupportWtLe (k * D) (a ^ k) := by
  induction k with
  | zero => rw [Nat.zero_mul, pow_zero]; exact algSupportWtLe_one 0
  | succ k ih =>
      rw [pow_succ', Nat.succ_mul, Nat.add_comm]
      exact algSupportWtLe_mul ha ih

/-- Any polynomial `p` of `polyDeg p ≤ D` evaluates under `eval₂Hom (ofScalar ...) gen`
(when every `gen i` has `algSupportWtLe 1`) into `algSupportWtLe D`. -/
theorem algSupportWtLe_eval₂ {N : Nat} {F : Type} [CommRing F]
    (embF : F →+* K) (gen : Fin N → ZModGroupAlg K q n)
    (hgen : ∀ i : Fin N, algSupportWtLe 1 (gen i))
    (p : MvPolynomial (Fin N) F) {D : Nat} (hp : polyDeg p ≤ D) :
    algSupportWtLe D (MvPolynomial.eval₂Hom ((ofScalar K q n).comp embF) gen p) := by
  let Φ := MvPolynomial.eval₂Hom ((ofScalar K q n).comp embF) gen
  have hsum : Φ p = ∑ μ ∈ p.support, Φ (MvPolynomial.monomial μ (p.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [hsum]
  have hfin_sum : ∀ (s : Finset (Fin N →₀ Nat)),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ D) →
      algSupportWtLe D (∑ μ ∈ s, Φ (MvPolynomial.monomial μ (p.coeff μ))) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => intro _; rw [Finset.sum_empty]; exact algSupportWtLe_zero D
    | @insert μ t hμ ih =>
        intro hbd
        rw [Finset.sum_insert hμ]
        refine algSupportWtLe_add ?_ (ih fun ν hν => hbd ν (Finset.mem_insert_of_mem hν))
        have hμD : μ.sum (fun _ e => e) ≤ D := hbd μ (Finset.mem_insert_self μ t)
        dsimp only [Φ]
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          ofScalar_mul_eq_smul, Finsupp.prod, map_prod]
        refine algSupportWtLe_smul (embF (p.coeff μ)) (algSupportWtLe_mono hμD ?_)
        change algSupportWtLe (∑ i ∈ μ.support, μ i)
          (∏ i ∈ μ.support, MvPolynomial.eval₂Hom ((ofScalar K q n).comp embF) gen
            (MvPolynomial.X i ^ μ i))
        have hprod : ∀ (u : Finset (Fin N)),
            algSupportWtLe (∑ i ∈ u, μ i)
              (∏ i ∈ u, (gen i) ^ μ i) := by
          intro u
          induction u using Finset.induction with
          | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact algSupportWtLe_one 0
          | @insert i u' hi ihu =>
              rw [Finset.sum_insert hi, Finset.prod_insert hi]
              have hi_wt : algSupportWtLe (μ i) (gen i ^ μ i) := by
                simpa using algSupportWtLe_pow (hgen i) (μ i)
              exact algSupportWtLe_mul hi_wt ihu
        simpa only [map_pow, MvPolynomial.eval₂Hom_X'] using hprod μ.support
  refine hfin_sum p.support fun μ hμ => ?_
  exact Nat.le_trans (Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hμ) hp

end RingStructure

end ZModGroupAlg

/-! ## Section 2: Base-`q` Rank Key, Local Coset Invariance, & Coset `R`-Operator -/

/-- Base-`q` integer encoding of `Fin k → ZMod q`. -/
def finVecToNat {q : Nat} : {k : Nat} → (Fin k → ZMod q) → Nat
  | 0, _ => 0
  | _ + 1, e => (e 0).val + q * finVecToNat (fun j => e j.succ)

@[simp] private theorem finVecToNat_zero {q k : Nat} :
    finVecToNat (0 : Fin k → ZMod q) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [finVecToNat]
      have htail : (fun j : Fin k => (0 : Fin (k + 1) → ZMod q) j.succ) = 0 := rfl
      rw [htail, ih]; simp

private theorem finVecToNat_lt {q : Nat} [NeZero q] :
    ∀ {k : Nat} (e : Fin k → ZMod q), finVecToNat e < q ^ k
  | 0, _ => by simp [finVecToNat]
  | k + 1, e => by
      dsimp only [finVecToNat]
      have h0 : (e 0).val < q := ZMod.val_lt (e 0)
      have htl := finVecToNat_lt (fun j => e j.succ)
      have hmul : q * (finVecToNat (fun j => e j.succ) + 1) ≤ q * q ^ k :=
        Nat.mul_le_mul_left q (Nat.succ_le_of_lt htl)
      have hpow : q * q ^ k = q ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [Nat.mul_add, Nat.mul_one, hpow] at hmul
      omega

private theorem finVecToNat_injective {q : Nat} [NeZero q] :
    ∀ {k : Nat}, Function.Injective (@finVecToNat q k)
  | 0, e₁, e₂, _ => funext fun j => Fin.elim0 j
  | k + 1, e₁, e₂, heq => by
      dsimp only [finVecToNat] at heq
      have hlt₁ : (e₁ 0).val < q := ZMod.val_lt (e₁ 0)
      have hlt₂ : (e₂ 0).val < q := ZMod.val_lt (e₂ 0)
      have hmod : ((e₁ 0).val + q * finVecToNat (fun j => e₁ j.succ)) % q =
          ((e₂ 0).val + q * finVecToNat (fun j => e₂ j.succ)) % q := congrArg (· % q) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      have h0_eq : e₁ 0 = e₂ 0 := ZMod.val_injective q hmod
      have hqp : 0 < q := NeZero.pos q
      have htl_eq : finVecToNat (fun j => e₁ j.succ) = finVecToNat (fun j => e₂ j.succ) := by
        rw [hmod] at heq
        exact Nat.eq_of_mul_eq_mul_left hqp (Nat.add_left_cancel heq)
      have hfn := finVecToNat_injective htl_eq
      funext i
      cases i using Fin.cases with
      | zero => exact h0_eq
      | succ j => exact congrFun hfn j

/-- Weight-first injective `Nat` rank key `zmodWt e * q^n + finVecToNat e`. -/
def zmodRankKey {q n : Nat} (e : Fin n → ZMod q) : Nat :=
  zmodWt e * q ^ n + finVecToNat e

/-- `zmodRankKey 0 = 0`. -/
@[simp] theorem zmodRankKey_zero {q n : Nat} :
    zmodRankKey (0 : Fin n → ZMod q) = 0 := by
  simp [zmodRankKey]

/-- `zmodRankKey` is injective on `Fin n → ZMod q`. -/
theorem zmodRankKey_injective {q n : Nat} [NeZero q] :
    Function.Injective (@zmodRankKey q n) := by
  intro e₁ e₂ heq
  dsimp only [zmodRankKey] at heq
  have hlt₁ := finVecToNat_lt e₁
  have hlt₂ := finVecToNat_lt e₂
  have hmod : (finVecToNat e₁ + q ^ n * zmodWt e₁) % (q ^ n) =
      (finVecToNat e₂ + q ^ n * zmodWt e₂) % (q ^ n) := by
    have hcomm : finVecToNat e₁ + q ^ n * zmodWt e₁ = finVecToNat e₂ + q ^ n * zmodWt e₂ := by
      calc finVecToNat e₁ + q ^ n * zmodWt e₁ = zmodWt e₁ * q ^ n + finVecToNat e₁ := by ring
        _ = zmodWt e₂ * q ^ n + finVecToNat e₂ := heq
        _ = finVecToNat e₂ + q ^ n * zmodWt e₂ := by ring
    exact congrArg (· % (q ^ n)) hcomm
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact finVecToNat_injective hmod

/-- `zmodRankKey` dominates `zmodWt`: `zmodRankKey e₁ ≤ zmodRankKey e₂ → zmodWt e₁ ≤ zmodWt e₂`. -/
theorem zmodWt_le_of_zmodRankKey_le {q n : Nat} [NeZero q] {e₁ e₂ : Fin n → ZMod q}
    (hle : zmodRankKey e₁ ≤ zmodRankKey e₂) :
    zmodWt e₁ ≤ zmodWt e₂ := by
  dsimp only [zmodRankKey] at hle
  have hlt₂ := finVecToNat_lt e₂
  by_contra hgt
  have hge1 : zmodWt e₂ + 1 ≤ zmodWt e₁ := by omega
  have hmul : (zmodWt e₂ + 1) * q ^ n ≤ zmodWt e₁ * q ^ n := Nat.mul_le_mul_right _ hge1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Local coset neighborhood `{f | zmodWt f < K ∧ ∃ lam, zmodWt lam ≤ K ∧ f = u - Mᵀ lam}`. -/
noncomputable def localCoset {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (K : Nat) (u : Fin n → ZMod q) : Finset (Fin n → ZMod q) :=
  Finset.univ.filter fun f =>
    zmodWt f < K ∧ ∃ lam : Fin m → ZMod q, zmodWt lam ≤ K ∧ f = u - zmodMatT M lam

/-- `u ∈ localCoset M K u` whenever `zmodWt u < K`. -/
theorem mem_localCoset_self {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) {K : Nat} {u : Fin n → ZMod q} (hu : zmodWt u < K) :
    u ∈ localCoset M K u := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, 0, by simp, ?_⟩
  simp

/-- **Exact Local Coset Invariance (`localCoset_eq_of_shift`):**
when `M` is an `(r, 2)`-boundary expander with `1 ≤ K` and `2 * K ≤ r`, any two vectors
`u, u'` of weight `< K` differing by `zmodMatT M δ` (`zmodWt δ ≤ K`) have identical `localCoset`. -/
theorem localCoset_eq_of_shift {q m n r K : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (_hK1 : 1 ≤ K) (h2K : 2 * K ≤ r)
    {u u' : Fin n → ZMod q} {δ : Fin m → ZMod q}
    (hu : zmodWt u < K) (hu' : zmodWt u' < K) (hδ : zmodWt δ ≤ K)
    (hshift : u' = u - zmodMatT M δ) :
    localCoset M K u = localCoset M K u' := by
  have hsub_dir : ∀ {a b : Fin n → ZMod q} {d : Fin m → ZMod q},
      zmodWt a < K → zmodWt b < K → zmodWt d ≤ K → b = a - zmodMatT M d →
      localCoset M K a ⊆ localCoset M K b := by
    intro a b d ha hb hd hab f hf
    obtain ⟨_, hf_wt, lam, hlam_wt, rfl⟩ := Finset.mem_filter.mp hf
    let lam' := lam - d
    have heq_f : a - zmodMatT M lam = b - zmodMatT M lam' := by
      dsimp only [lam']; rw [hab, zmodMatT_sub]; abel
    have hlam'_r : zmodWt lam' ≤ r :=
      Nat.le_trans (zmodWt_sub_le lam d) (by omega)
    have hexp_lb := boundary_expander_zmodWt_lb M hexp hlam'_r
    have hmat_eq : zmodMatT M lam' = b - (a - zmodMatT M lam) := by
      rw [heq_f]; abel
    have hmat_wt : zmodWt (zmodMatT M lam') ≤ zmodWt b + zmodWt (a - zmodMatT M lam) := by
      rw [hmat_eq]; exact zmodWt_sub_le _ _
    have hlam'_K : zmodWt lam' ≤ K := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_wt, lam', hlam'_K, heq_f⟩
  refine Finset.Subset.antisymm (hsub_dir hu hu' hδ hshift) ?_
  have hshift_rev : u = u' - zmodMatT M (-δ) := by
    rw [hshift, zmodMatT_neg]; abel
  exact hsub_dir hu' hu (by rw [zmodWt_neg]; exact hδ) hshift_rev

/-- Canonical coset representative of `u`: unique `zmodRankKey`-minimizer in `localCoset M K u`
(or `u` itself when `zmodWt u ≥ K`). -/
noncomputable def canonRep {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (K : Nat) (u : Fin n → ZMod q) : Fin n → ZMod q :=
  if hu : zmodWt u < K then
    let keys := (localCoset M K u).image zmodRankKey
    have hne : keys.Nonempty := ⟨zmodRankKey u, Finset.mem_image_of_mem _ (mem_localCoset_self M hu)⟩
    let minK := keys.min' hne
    have hex : ∃ f ∈ localCoset M K u, zmodRankKey f = minK :=
      Finset.mem_image.mp (Finset.min'_mem keys hne)
    Classical.choose hex
  else u

/-- `canonRep M K u` belongs to `localCoset M K u` and minimizes `zmodRankKey`. -/
theorem canonRep_mem_and_min {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) {K : Nat} {u : Fin n → ZMod q} (hu : zmodWt u < K) :
    canonRep M K u ∈ localCoset M K u ∧
    ∀ g ∈ localCoset M K u, zmodRankKey (canonRep M K u) ≤ zmodRankKey g := by
  dsimp only [canonRep]
  simp only [hu, ↓reduceDIte]
  let keys := (localCoset M K u).image zmodRankKey
  have hne : keys.Nonempty := ⟨zmodRankKey u, Finset.mem_image_of_mem _ (mem_localCoset_self M hu)⟩
  have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem keys hne))
  refine ⟨hspec.1, fun g hg => ?_⟩
  rw [hspec.2]
  exact Finset.min'_le keys (zmodRankKey g) (Finset.mem_image_of_mem _ hg)

/-- Canonical representative never increases Hamming weight: `zmodWt (canonRep M K u) ≤ zmodWt u`. -/
theorem canonRep_wt_le {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (K : Nat) (u : Fin n → ZMod q) :
    zmodWt (canonRep M K u) ≤ zmodWt u := by
  by_cases hu : zmodWt u < K
  · have hle := (canonRep_mem_and_min M hu).2 u (mem_localCoset_self M hu)
    exact zmodWt_le_of_zmodRankKey_le hle
  · simp [canonRep, hu]

/-- `canonRep M K 0 = 0` when `1 ≤ K`. -/
@[simp] theorem canonRep_zero {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) {K : Nat} (hK : 1 ≤ K) :
    canonRep M K (0 : Fin n → ZMod q) = 0 := by
  have h0_lt : zmodWt (0 : Fin n → ZMod q) < K := by rw [zmodWt_zero]; omega
  have hle := (canonRep_mem_and_min M h0_lt).2 0 (mem_localCoset_self M h0_lt)
  rw [zmodRankKey_zero] at hle
  exact zmodRankKey_injective (Nat.eq_zero_of_le_zero hle |>.trans zmodRankKey_zero.symm)

/-- Equal `localCoset`s imply equal `canonRep`s. -/
theorem canonRep_eq_of_localCoset_eq {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) {K : Nat} {u u' : Fin n → ZMod q}
    (hu : zmodWt u < K) (hu' : zmodWt u' < K)
    (hcos : localCoset M K u = localCoset M K u') :
    canonRep M K u = canonRep M K u' := by
  obtain ⟨hm1, hmin1⟩ := canonRep_mem_and_min M hu
  obtain ⟨hm2, hmin2⟩ := canonRep_mem_and_min M hu'
  have h12 : zmodRankKey (canonRep M K u) ≤ zmodRankKey (canonRep M K u') :=
    hmin1 _ (hcos ▸ hm2)
  have h21 : zmodRankKey (canonRep M K u') ≤ zmodRankKey (canonRep M K u) :=
    hmin2 _ (hcos.symm ▸ hm1)
  exact zmodRankKey_injective (Nat.le_antisymm h12 h21)

/-- Canonical row-combination offset `lam` (`zmodWt lam ≤ K`) satisfying
`canonRep M K u = u - zmodMatT M lam` (or `0` when `zmodWt u ≥ K`). -/
noncomputable def canonLam {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (K : Nat) (u : Fin n → ZMod q) : Fin m → ZMod q :=
  if hu : zmodWt u < K then
    Classical.choose (Finset.mem_filter.mp (canonRep_mem_and_min M hu).1).2.2
  else 0

/-- Defining weight bound and coset identity of `canonLam M K u`. -/
theorem canonLam_spec {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) {K : Nat} {u : Fin n → ZMod q} (hu : zmodWt u < K) :
    zmodWt (canonLam M K u) ≤ K ∧
    canonRep M K u = u - zmodMatT M (canonLam M K u) := by
  dsimp only [canonLam]
  simp only [hu, ↓reduceDIte]
  exact Classical.choose_spec (Finset.mem_filter.mp (canonRep_mem_and_min M hu).1).2.2

/-- Uniqueness of low-weight row combinations: if `M` is an `(r, 2)`-boundary expander and
`zmodWt lam₁ + zmodWt lam₂ ≤ r`, then `zmodMatT M lam₁ = zmodMatT M lam₂ → lam₁ = lam₂`. -/
theorem zmodMatT_eq_imp_eq {q m n r : Nat} (M : F2Matrix m n)
    (hexp : IsBoundaryExpander M r 2) {lam₁ lam₂ : Fin m → ZMod q}
    (hwt : zmodWt lam₁ + zmodWt lam₂ ≤ r)
    (heq : zmodMatT M lam₁ = zmodMatT M lam₂) : lam₁ = lam₂ := by
  have hdiff_wt : zmodWt (lam₁ - lam₂) ≤ r := Nat.le_trans (zmodWt_sub_le _ _) hwt
  have hlb := boundary_expander_zmodWt_lb M hexp hdiff_wt
  have hz : zmodMatT M (lam₁ - lam₂) = 0 := by rw [zmodMatT_sub, heq, sub_self]
  rw [hz, zmodWt_zero] at hlb
  exact sub_eq_zero.mp (zmodWt_eq_zero_iff.mp (by omega))

/-- `canonLam M K 0 = 0` when `M` is an `(r, 2)`-boundary expander with `1 ≤ K` and `2 * K ≤ r`. -/
@[simp] theorem canonLam_zero {q m n r : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2) {K : Nat}
    (hK1 : 1 ≤ K) (h2K : 2 * K ≤ r) :
    canonLam M K (0 : Fin n → ZMod q) = 0 := by
  have h0_lt : zmodWt (0 : Fin n → ZMod q) < K := by rw [zmodWt_zero]; omega
  obtain ⟨hwt, heq⟩ := canonLam_spec M h0_lt
  rw [canonRep_zero M hK1] at heq
  have hmat0 : zmodMatT M (canonLam M K 0) = zmodMatT M (0 : Fin m → ZMod q) := by
    rw [zmodMatT_zero]
    exact neg_eq_zero.mp (by simpa using heq.symm)
  exact zmodMatT_eq_imp_eq M hexp (by rw [zmodWt_zero]; omega) hmat0

/-- Inner product linearity `zmodInner (u + v) b = zmodInner u b + zmodInner v b`. -/
theorem zmodInner_add_left {q m : Nat} (u v b : Fin m → ZMod q) :
    zmodInner (u + v) b = zmodInner u b + zmodInner v b := by
  dsimp only [zmodInner]
  suffices h : ∀ l : List (Fin m),
      (l.map fun i => (u i + v i) * b i).sum =
        (l.map fun i => u i * b i).sum + (l.map fun i => v i * b i).sum from
    h (List.finRange m)
  intro l
  induction l with
  | nil => simp
  | cons i is ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih, add_mul]
      abel

/-- `zmodInner 0 b = 0`. -/
@[simp] theorem zmodInner_zero_left {q m : Nat} (b : Fin m → ZMod q) :
    zmodInner (0 : Fin m → ZMod q) b = 0 := by
  dsimp only [zmodInner]
  rw [List.sum_eq_zero]
  intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; simp

/-- `zmodInner (zmodUnitVec i s) b = s * b i`. -/
theorem zmodInner_unitVec_left {q m : Nat} (i : Fin m) (s : ZMod q) (b : Fin m → ZMod q) :
    zmodInner (zmodUnitVec i s) b = s * b i := by
  dsimp only [zmodInner, zmodUnitVec]
  have hgen : ∀ (l : List (Fin m)), l.Nodup → i ∈ l →
      (l.map fun k => (if k = i then s else 0) * b k).sum = s * b i := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
        intro hnd hmem
        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · simp only [↓reduceIte]
          have hz : (xs.map fun k => (if k = i then s else 0) * b k).sum = 0 := by
            rw [List.sum_eq_zero]
            intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
            have hne : k ≠ i := fun e => hx_nin (e ▸ hk)
            simp [hne]
          rw [hz, add_zero]
        · have hne : x ≠ i := fun e => hx_nin (e ▸ htl)
          simp only [hne, ↓reduceIte, zero_mul, zero_add]
          exact ih hxs_nd htl
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)

/-- **Boundary-Expander Coset `R`-Operator (`cosetROp`):**
maps each group basis element `Z^u` to `ζPow (⟨canonLam M K u, b⟩) • Z^{canonRep M K u}`. -/
noncomputable def cosetROp {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg) (K : Nat)
    (g : ZModGroupAlg K_alg q n) : ZModGroupAlg K_alg q n :=
  ∑ u : Fin n → ZMod q,
    g.coeff u • (ζPow (zmodInner (canonLam M K u) b) • ZModGroupAlg.basis (canonRep M K u))

/-- `cosetROp` maps `0` to `0`. -/
theorem cosetROp_zero {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg) (K : Nat) :
    cosetROp M b ζPow K (0 : ZModGroupAlg K_alg q n) = 0 := by
  simp [cosetROp]

/-- `cosetROp` preserves addition. -/
theorem cosetROp_add {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg) (K : Nat)
    (g₁ g₂ : ZModGroupAlg K_alg q n) :
    cosetROp M b ζPow K (g₁ + g₂) = cosetROp M b ζPow K g₁ + cosetROp M b ζPow K g₂ := by
  dsimp only [cosetROp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => add_smul _ _ _

/-- `cosetROp` preserves subtraction. -/
theorem cosetROp_sub {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg) (K : Nat)
    (g₁ g₂ : ZModGroupAlg K_alg q n) :
    cosetROp M b ζPow K (g₁ - g₂) = cosetROp M b ζPow K g₁ - cosetROp M b ζPow K g₂ := by
  dsimp only [cosetROp]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => sub_smul _ _ _

/-- `cosetROp` is `K_alg`-linear under scalar multiplication. -/
theorem cosetROp_smul {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg) (K : Nat)
    (c : K_alg) (g : ZModGroupAlg K_alg q n) :
    cosetROp M b ζPow K (c • g) = c • cosetROp M b ζPow K g := by
  dsimp only [cosetROp]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_smul c (g.coeff u) _

/-- Action of `cosetROp` on a group basis element `basis u`. -/
theorem cosetROp_basis {K_alg : Type} [CommRing K_alg] {q m n : Nat} [NeZero q]
    (M : F2Matrix m n) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg) (K : Nat)
    (u : Fin n → ZMod q) :
    cosetROp M b ζPow K (ZModGroupAlg.basis u) =
      ζPow (zmodInner (canonLam M K u) b) • ZModGroupAlg.basis (canonRep M K u) := by
  dsimp only [cosetROp]
  simp [ZModGroupAlg.coeff_basis]

/-- Normalization `R(1) = 1` when `M` is an `(r, 2)`-boundary expander with `1 ≤ K`, `2 * K ≤ r`,
and `ζPow 0 = 1`. -/
theorem cosetROp_one {K_alg : Type} [CommRing K_alg] {q m n r K : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg} (hζ0 : ζPow 0 = 1)
    (hK1 : 1 ≤ K) (h2K : 2 * K ≤ r) :
    cosetROp M b ζPow K (1 : ZModGroupAlg K_alg q n) = 1 := by
  rw [← ZModGroupAlg.basis_zero, cosetROp_basis, canonLam_zero M hexp hK1 h2K,
    canonRep_zero M hK1, zmodInner_zero_left, hζ0, one_smul, ZModGroupAlg.basis_zero]

/-- **Row-Shift Eigen-Law (`cosetROp_row_shift`):**
for `zmodWt u ≤ D_Z` with `D_Z + W < K` and `3 * K ≤ r`,
`R(Z^{u + s • row_i}) = ζPow (s * b_i) • R(Z^u)`, and hence on any `g` with
`algSupportWtLe D_Z g`, `R(Z^{s • row_i} * g) = ζPow (s * b_i) • R(g)`. -/
theorem cosetROp_row_shift {K_alg : Type} [CommRing K_alg] {q m n r W K D_Z : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2) (hwt : HasBoundedRowWeight M W)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hDW : D_Z + W < K)
    (i : Fin m) (s : ZMod q) {g : ZModGroupAlg K_alg q n}
    (hg : ZModGroupAlg.algSupportWtLe D_Z g) :
    cosetROp M b ζPow K (ZModGroupAlg.basis (rowZModVec M i s) * g) =
      ζPow (s * b i) • cosetROp M b ζPow K g := by
  have hbasis_shift : ∀ u : Fin n → ZMod q, zmodWt u ≤ D_Z →
      cosetROp M b ζPow K (ZModGroupAlg.basis (rowZModVec M i s + u)) =
        ζPow (s * b i) • cosetROp M b ζPow K (ZModGroupAlg.basis u) := by
    intro u hu
    let u' := rowZModVec M i s + u
    have hu_lt : zmodWt u < K := by omega
    have hu'_lt : zmodWt u' < K := by
      have h1 := zmodWt_add_le (rowZModVec M i s) u
      have h2 := Nat.le_trans (zmodWt_rowZModVec_le M i s) (hwt i)
      dsimp only [u']; omega
    have hshift : u' = u - zmodMatT M (zmodUnitVec i (-s)) := by
      dsimp only [u', rowZModVec]
      rw [zmodMatT_unitVec]
      funext j; dsimp only [rowZModVec, Pi.add_apply, Pi.sub_apply]
      cases M i j
      · simp
      · simp [add_comm]
    have hδ_wt : zmodWt (zmodUnitVec i (-s)) ≤ K :=
      Nat.le_trans (zmodWt_unitVec_le i (-s)) hK1
    have hcos := localCoset_eq_of_shift M hexp hK1 (by omega) hu_lt hu'_lt hδ_wt hshift
    have hrep_eq := canonRep_eq_of_localCoset_eq M hu_lt hu'_lt hcos
    obtain ⟨hlam_wt, hlam_eq⟩ := canonLam_spec M hu_lt
    obtain ⟨hlam'_wt, hlam'_eq⟩ := canonLam_spec M hu'_lt
    have hmat_eq : zmodMatT M (canonLam M K u') =
        zmodMatT M (canonLam M K u + zmodUnitVec i s) := by
      have h1 : u' - zmodMatT M (canonLam M K u') = u - zmodMatT M (canonLam M K u) :=
        hlam'_eq.symm.trans (hrep_eq.symm.trans hlam_eq)
      rw [zmodMatT_add, zmodMatT_unitVec]
      have h2 : zmodMatT M (canonLam M K u') = rowZModVec M i s + zmodMatT M (canonLam M K u) := by
        funext j
        have hj := congrFun h1 j
        dsimp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
        have hd : zmodMatT M (canonLam M K u') j -
            (rowZModVec M i s j + zmodMatT M (canonLam M K u) j) =
            (u j - zmodMatT M (canonLam M K u) j) -
              (u' j - zmodMatT M (canonLam M K u') j) := by
          dsimp only [u', Pi.add_apply]
          ring
        exact sub_eq_zero.mp (by rw [hd, hj, sub_self])
      rw [h2, add_comm]
    have hwt_sum : zmodWt (canonLam M K u') + zmodWt (canonLam M K u + zmodUnitVec i s) ≤ r := by
      have hadd := zmodWt_add_le (canonLam M K u) (zmodUnitVec i s)
      have hu1 := zmodWt_unitVec_le i s
      omega
    have hlam_sum : canonLam M K u' = canonLam M K u + zmodUnitVec i s :=
      zmodMatT_eq_imp_eq M hexp hwt_sum hmat_eq
    rw [cosetROp_basis, cosetROp_basis, ← hrep_eq, hlam_sum, zmodInner_add_left,
      zmodInner_unitVec_left, add_comm, hζ_add, mul_smul]
  conv_lhs => rw [ZModGroupAlg.as_sum_basis g, Finset.mul_sum]
  conv_rhs => rw [ZModGroupAlg.as_sum_basis g]
  have hlin_sum : ∀ (s_set : Finset (Fin n → ZMod q))
      (f : (Fin n → ZMod q) → ZModGroupAlg K_alg q n),
      cosetROp M b ζPow K (∑ u ∈ s_set, f u) = ∑ u ∈ s_set, cosetROp M b ζPow K (f u) := by
    intro s_set f
    classical
    induction s_set using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, cosetROp_zero]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cosetROp_add, ih]
  rw [hlin_sum, hlin_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hgu : g.coeff u = 0
  · simp [hgu, cosetROp_zero]
  · rw [ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.basis_mul_basis, cosetROp_smul, cosetROp_smul,
      hbasis_shift u (hg u hgu), smul_comm]

/-- **Generator Multiplication Invariance (`cosetROp_mul_gen`):**
for any `g` with `algSupportWtLe D_Z g`, `D_Z + 1 < K`, and `3 * K ≤ r`,
`R(Z^{t • e_j} * R(g)) = R(Z^{t • e_j} * g)`. -/
theorem cosetROp_mul_gen {K_alg : Type} [CommRing K_alg] {q m n r K D_Z : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hD1 : D_Z + 1 < K)
    (j : Fin n) (t : ZMod q) {g : ZModGroupAlg K_alg q n}
    (hg : ZModGroupAlg.algSupportWtLe D_Z g) :
    cosetROp M b ζPow K (ZModGroupAlg.basis (zmodUnitVec j t) * cosetROp M b ζPow K g) =
      cosetROp M b ζPow K (ZModGroupAlg.basis (zmodUnitVec j t) * g) := by
  have hbasis_mul : ∀ u : Fin n → ZMod q, zmodWt u ≤ D_Z →
      cosetROp M b ζPow K
        (ZModGroupAlg.basis (zmodUnitVec j t) * cosetROp M b ζPow K (ZModGroupAlg.basis u)) =
      cosetROp M b ζPow K (ZModGroupAlg.basis (zmodUnitVec j t + u)) := by
    intro u hu
    have hu_lt : zmodWt u < K := by omega
    let u₁ := zmodUnitVec j t + u
    let u₂ := zmodUnitVec j t + canonRep M K u
    have hu₁_lt : zmodWt u₁ < K := by
      have h1 := zmodWt_add_le (zmodUnitVec j t) u
      have h2 := zmodWt_unitVec_le j t
      dsimp only [u₁]; omega
    have hu₂_lt : zmodWt u₂ < K := by
      have h1 := zmodWt_add_le (zmodUnitVec j t) (canonRep M K u)
      have h2 := zmodWt_unitVec_le j t
      have h3 := canonRep_wt_le M K u
      dsimp only [u₂]; omega
    obtain ⟨hlam₀_wt, hlam₀_eq⟩ := canonLam_spec M hu_lt
    have hshift : u₂ = u₁ - zmodMatT M (canonLam M K u) := by
      dsimp only [u₁, u₂]; rw [hlam₀_eq]; abel
    have hcos := localCoset_eq_of_shift M hexp hK1 (by omega) hu₁_lt hu₂_lt hlam₀_wt hshift
    have hrep_eq := canonRep_eq_of_localCoset_eq M hu₁_lt hu₂_lt hcos
    obtain ⟨hlam₁_wt, hlam₁_eq⟩ := canonLam_spec M hu₁_lt
    obtain ⟨hlam₂_wt, hlam₂_eq⟩ := canonLam_spec M hu₂_lt
    have hmat_eq : zmodMatT M (canonLam M K u₁) =
        zmodMatT M (canonLam M K u + canonLam M K u₂) := by
      have h1 : u₁ - zmodMatT M (canonLam M K u₁) = u₂ - zmodMatT M (canonLam M K u₂) :=
        hlam₁_eq.symm.trans (hrep_eq.trans hlam₂_eq)
      rw [zmodMatT_add]
      funext k
      have hk := congrFun h1 k
      have hs := congrFun hshift k
      dsimp only [Pi.sub_apply, Pi.add_apply] at hk hs ⊢
      have hd : zmodMatT M (canonLam M K u₁) k -
          (zmodMatT M (canonLam M K u) k + zmodMatT M (canonLam M K u₂) k) =
          (u₂ k - zmodMatT M (canonLam M K u₂) k) -
            (u₁ k - zmodMatT M (canonLam M K u₁) k) -
            (u₂ k - (u₁ k - zmodMatT M (canonLam M K u) k)) := by
        ring
      rw [← hk, hs] at hd
      exact sub_eq_zero.mp (by simpa using hd)
    have hwt_sum : zmodWt (canonLam M K u₁) + zmodWt (canonLam M K u + canonLam M K u₂) ≤ r := by
      have hadd := zmodWt_add_le (canonLam M K u) (canonLam M K u₂)
      omega
    have hlam_sum : canonLam M K u₁ = canonLam M K u + canonLam M K u₂ :=
      zmodMatT_eq_imp_eq M hexp hwt_sum hmat_eq
    rw [cosetROp_basis M b ζPow K u, ZModGroupAlg.mul_smul_comm_alg,
      ZModGroupAlg.basis_mul_basis, cosetROp_smul, cosetROp_basis M b ζPow K u₂,
      cosetROp_basis M b ζPow K u₁, ← hrep_eq, hlam_sum, zmodInner_add_left, hζ_add, mul_smul]
  have hlin_sum : ∀ (s_set : Finset (Fin n → ZMod q))
      (f : (Fin n → ZMod q) → ZModGroupAlg K_alg q n),
      cosetROp M b ζPow K (∑ u ∈ s_set, f u) = ∑ u ∈ s_set, cosetROp M b ζPow K (f u) := by
    intro s_set f
    classical
    induction s_set using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, cosetROp_zero]
    | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cosetROp_add, ih]
  conv_lhs => rw [ZModGroupAlg.as_sum_basis g]
  conv_rhs => rw [ZModGroupAlg.as_sum_basis g, Finset.mul_sum]
  rw [hlin_sum, Finset.mul_sum, hlin_sum, hlin_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hgu : g.coeff u = 0
  · simp [hgu, cosetROp_zero]
  · rw [cosetROp_smul, ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.mul_smul_comm_alg,
      ZModGroupAlg.basis_mul_basis, cosetROp_smul, cosetROp_smul, hbasis_mul u (hg u hgu)]

/-- **Master Group-Algebra `R`-Operator `PC` Degree Lower-Bound Engine (`pc_deg_lb_of_groupAlg_R`):**
if `M` is an `(r, 2)`-boundary expander, `1 ≤ K`, `3 * K ≤ r`, `D_Z + 1 < K`, and a generator map
`gen : Fin N → ZModGroupAlg K_alg q n` (`Nontrivial K_alg`) satisfies:
1. each `gen v` is idempotent (`gen v ^ 2 = gen v`), has `algSupportWtLe 1`, and is a `K_alg`-linear
   combination of `{Z^{t • e_{colOf v}} | t : ZMod q}`, and
2. `cosetROp` annihilates `eval₂Hom ... gen ax` for every `ax ∈ axioms`,
then **every `π : PCProof F axioms` has `D_Z < π.deg`**. -/
theorem pc_deg_lb_of_groupAlg_R {F K_alg : Type} [CommRing F] [CommRing K_alg] [Nontrivial K_alg]
    {q m n N r K D_Z : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ0 : ζPow 0 = 1) (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hD1 : D_Z + 1 < K)
    (embF : F →+* K_alg)
    (gen : Fin N → ZModGroupAlg K_alg q n)
    (colOf : Fin N → Fin n)
    (genCoeffs : Fin N → ZMod q → K_alg)
    (hgen_decomp : ∀ v : Fin N,
      gen v = ∑ t : ZMod q, genCoeffs v t • ZModGroupAlg.basis (zmodUnitVec (colOf v) t))
    (hgen_idemp : ∀ v : Fin N, gen v ^ 2 = gen v)
    {axioms : List (MvPolynomial (Fin N) F)}
    (hax_zero : ∀ ax ∈ axioms,
      cosetROp M b ζPow K
        (MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen ax) = 0)
    (π : PCProof F axioms) :
    D_Z < π.deg := by
  by_contra hle_not
  have hdeg_le : π.deg ≤ D_Z := Nat.le_of_not_gt hle_not
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
  have hgen_wt : ∀ v : Fin N, ZModGroupAlg.algSupportWtLe 1 (gen v) := by
    intro v
    rw [hgen_decomp v]
    have hsum_wt : ∀ S_set : Finset (ZMod q),
        ZModGroupAlg.algSupportWtLe 1
          (∑ x ∈ S_set, genCoeffs v x •
            (ZModGroupAlg.basis (zmodUnitVec (colOf v) x) : ZModGroupAlg K_alg q n)) := by
      intro S_set
      classical
      induction S_set using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 1
      | @insert x S' hx ih =>
          rw [Finset.sum_insert hx]
          exact ZModGroupAlg.algSupportWtLe_add
            (ZModGroupAlg.algSupportWtLe_smul _
              (ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le (colOf v) x))) ih
    exact hsum_wt Finset.univ
  have hmul_gen_zero : ∀ (v : Fin N) (g : ZModGroupAlg K_alg q n),
      ZModGroupAlg.algSupportWtLe D_Z g →
      cosetROp M b ζPow K g = 0 →
      cosetROp M b ζPow K (gen v * g) = 0 := by
    intro v g hg_wt hRg0
    rw [hgen_decomp v, Finset.sum_mul]
    have hlin_s : ∀ S_set : Finset (ZMod q),
        cosetROp M b ζPow K
          (∑ x ∈ S_set,
            (genCoeffs v x • ZModGroupAlg.basis (zmodUnitVec (colOf v) x)) * g) = 0 := by
      intro S_set
      classical
      induction S_set using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact cosetROp_zero M b ζPow K
      | @insert x S' hx ih =>
          rw [Finset.sum_insert hx, cosetROp_add, ih, add_zero, ZModGroupAlg.smul_mul_assoc_alg,
            cosetROp_smul, ← cosetROp_mul_gen M hexp b hζ_add hK1 h3K hD1 (colOf v) x hg_wt,
            hRg0, mul_zero, cosetROp_zero, smul_zero]
    exact hlin_s Finset.univ
  have hall_lines_deg : ∀ p ∈ pcLines axioms π.steps, polyDeg p ≤ D_Z := by
    intro p hp
    have hm : polyDeg p ∈ (pcLines axioms π.steps).map polyDeg := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hle_fold : ∀ (xs : List Nat) (a : Nat), polyDeg p ∈ xs → polyDeg p ≤ xs.foldl max a := by
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x rest ih =>
          intro a hx
          rcases List.mem_cons.mp hx with rfl | htl
          · have hge : ∀ (ys : List Nat) (b : Nat), b ≤ ys.foldl max b := by
              intro ys; induction ys with
              | nil => intro b; exact le_refl b
              | cons y ys' ihy => intro b; exact le_trans (le_max_left b y) (ihy (max b y))
            exact le_trans (le_max_right a (polyDeg p)) (hge rest _)
          · exact ih (max a x) htl
    exact Nat.le_trans (hle_fold _ 0 hm) hdeg_le
  have hall_zero : ∀ (ss : List (PCStep F N)) (acc : List (MvPolynomial (Fin N) F)),
      (∀ p ∈ acc, polyDeg p ≤ D_Z ∧ cosetROp M b ζPow K (Φ p) = 0) →
      (∀ p ∈ pcLinesAux axioms acc ss, polyDeg p ≤ D_Z) →
      ∀ p ∈ pcLinesAux axioms acc ss, cosetROp M b ζPow K (Φ p) = 0 := by
    intro ss
    induction ss with
    | nil => intro acc hacc _ p hp; exact (hacc p hp).2
    | cons s rest ih =>
        intro acc hacc hall_d p hp
        let p_new := pcEvalStep axioms acc s
        have hp_mem : p_new ∈ pcLinesAux axioms acc (s :: rest) :=
          pcLinesAux_prefix_mem axioms (acc ++ [p_new]) rest p_new (by simp)
        have hp_deg : polyDeg p_new ≤ D_Z := hall_d p_new hp_mem
        have hp_R0 : cosetROp M b ζPow K (Φ p_new) = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [p_new, pcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact hax_zero axioms[j] (List.getElem_mem hj)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero]
                exact cosetROp_zero M b ζPow K
          | boolStep v =>
              dsimp only [p_new, pcEvalStep]
              have hΦ0 : Φ (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = 0 := by
                dsimp only [Φ]
                rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', hgen_idemp v, sub_self]
              rw [hΦ0]; exact cosetROp_zero M b ζPow K
          | lincomb a₁ i₁ a₂ i₂ =>
              dsimp only [p_new, pcEvalStep]
              have hsmul : ∀ (a : F) (idx : Nat),
                  cosetROp M b ζPow K (Φ (a • acc.getD idx 0)) = 0 := by
                intro a idx
                rw [MvPolynomial.smul_eq_C_mul, map_mul, show Φ (MvPolynomial.C a) =
                  ZModGroupAlg.ofScalar K_alg q n (embF a) by simp [Φ],
                  ZModGroupAlg.ofScalar_mul_eq_smul, cosetROp_smul]
                by_cases hlt : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
                    (hacc acc[idx] (List.getElem_mem hlt)).2, smul_zero]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                    Option.getD_none, map_zero, cosetROp_zero, smul_zero]
              rw [map_add, cosetROp_add, hsmul a₁ i₁, hsmul a₂ i₂, add_zero]
          | mulVar idx v =>
              dsimp only [p_new, pcEvalStep]
              by_cases hlt : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                obtain ⟨hd_idx, hR_idx⟩ := hacc acc[idx] (List.getElem_mem hlt)
                have hwt_idx : ZModGroupAlg.algSupportWtLe D_Z (Φ acc[idx]) :=
                  ZModGroupAlg.algSupportWtLe_eval₂ embF gen hgen_wt acc[idx] hd_idx
                dsimp only [Φ] at hwt_idx hR_idx ⊢
                rw [map_mul, MvPolynomial.eval₂Hom_X']
                exact hmul_gen_zero v _ hwt_idx hR_idx
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                  Option.getD_none, mul_zero, map_zero]
                exact cosetROp_zero M b ζPow K
        refine ih (acc ++ [p_new]) (fun q hq => ?_) hall_d p hp
        rcases List.mem_append.mp hq with hq0 | hq1
        · exact hacc q hq0
        · rw [List.mem_singleton.mp hq1]; exact ⟨hp_deg, hp_R0⟩
  have h1_mem : (1 : MvPolynomial (Fin N) F) ∈ pcLines axioms π.steps := by
    have hgl := π.last_one
    cases hls : pcLines axioms π.steps with
    | nil => rw [hls] at hgl; simp at hgl
    | cons x xs =>
        have hlast_mem : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ x :: xs :=
          List.getLast_mem (List.cons_ne_nil x xs)
        rw [hls, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hgl
        rw [Option.some.inj hgl] at hlast_mem
        exact hlast_mem
  have hR1_zero : cosetROp M b ζPow K (Φ 1) = 0 :=
    hall_zero π.steps [] (fun _ h => nomatch h) hall_lines_deg 1 h1_mem
  have hΦ1 : Φ 1 = 1 := map_one Φ
  rw [hΦ1, cosetROp_one M hexp b hζ0 hK1 (by omega)] at hR1_zero
  have h1_ne_0 : (1 : ZModGroupAlg K_alg q n) ≠ 0 := by
    intro heq
    have hc := congrArg (fun x => x.coeff 0) heq
    simp at hc
  exact h1_ne_0 hR1_zero

/-! ## Section 3: Cyclotomic Ring Extension `OmegaExt F` (`1 + ω + ω² = 0`) & `ZMod 3` Idempotents -/

/-- Formal quadratic cyclotomic ring extension `F[ω] / (1 + ω + ω²)` (`re + im · ω`). -/
@[ext]
structure OmegaExt (F : Type) where
  -- Constant (`1`) coordinate.
  re : F
  -- `ω` coordinate (`ω² = -1 - ω`).
  im : F

namespace OmegaExt

section CommRing

variable {F : Type} [CommRing F]

/-- Zero element `⟨0, 0⟩` of `OmegaExt F`. -/
def zero : OmegaExt F := ⟨0, 0⟩

/-- Multiplicative identity `⟨1, 0⟩` of `OmegaExt F`. -/
def one : OmegaExt F := ⟨1, 0⟩

/-- Addition in `OmegaExt F`. -/
def add (a b : OmegaExt F) : OmegaExt F := ⟨a.re + b.re, a.im + b.im⟩

/-- Negation in `OmegaExt F`. -/
def neg (a : OmegaExt F) : OmegaExt F := ⟨-a.re, -a.im⟩

/-- Subtraction in `OmegaExt F`. -/
def sub (a b : OmegaExt F) : OmegaExt F := ⟨a.re - b.re, a.im - b.im⟩

/-- Multiplication `(a.re + a.im ω)(b.re + b.im ω)` with `ω² = -1 - ω`. -/
def mul (a b : OmegaExt F) : OmegaExt F :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩

/-- Commutative ring structure on `OmegaExt F` with `ω² = -1 - ω`. -/
instance instCommRing : CommRing (OmegaExt F) where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  nsmul k a := ⟨k • a.re, k • a.im⟩
  zsmul k a := ⟨k • a.re, k • a.im⟩
  natCast k := ⟨(k : F), 0⟩
  intCast k := ⟨(k : F), 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ k a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' k a := by
    ext
    · exact SubNegMonoid.zsmul_succ' k a.re
    · exact SubNegMonoid.zsmul_succ' k a.im
  zsmul_neg' k a := by
    ext
    · exact SubNegMonoid.zsmul_neg' k a.re
    · exact SubNegMonoid.zsmul_neg' k a.im
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c); ext <;> dsimp [mul, add] <;> ring
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c); ext <;> dsimp [mul, add] <;> ring
  zero_mul a := by
    change mul zero a = zero; ext <;> dsimp [mul, zero] <;> ring
  mul_zero a := by
    change mul a zero = zero; ext <;> dsimp [mul, zero] <;> ring
  one_mul a := by
    change mul one a = a; ext <;> dsimp [mul, one] <;> ring
  mul_one a := by
    change mul a one = a; ext <;> dsimp [mul, one] <;> ring
  mul_comm a b := by
    change mul a b = mul b a; ext <;> dsimp [mul] <;> ring
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c); ext <;> dsimp [mul] <;> ring
  natCast_zero := by
    ext
    · exact AddMonoidWithOne.natCast_zero
    · rfl
  natCast_succ k := by
    ext
    · exact AddMonoidWithOne.natCast_succ k
    · change (0 : F) = 0 + 0; ring
  intCast_ofNat k := by
    ext
    · exact Ring.intCast_ofNat k
    · rfl
  intCast_negSucc k := by
    ext
    · exact Ring.intCast_negSucc k
    · change (0 : F) = -0; ring

/-- `.re` coordinate of `0`. -/
@[simp] theorem zero_re : (0 : OmegaExt F).re = 0 := rfl

/-- `.im` coordinate of `0`. -/
@[simp] theorem zero_im : (0 : OmegaExt F).im = 0 := rfl

/-- `.re` coordinate of `1`. -/
@[simp] theorem one_re : (1 : OmegaExt F).re = 1 := rfl

/-- `.im` coordinate of `1`. -/
@[simp] theorem one_im : (1 : OmegaExt F).im = 0 := rfl

/-- `.re` coordinate of `a + b`. -/
@[simp] theorem add_re (a b : OmegaExt F) : (a + b).re = a.re + b.re := rfl

/-- `.im` coordinate of `a + b`. -/
@[simp] theorem add_im (a b : OmegaExt F) : (a + b).im = a.im + b.im := rfl

/-- `.re` coordinate of `-a`. -/
@[simp] theorem neg_re (a : OmegaExt F) : (-a).re = -a.re := rfl

/-- `.im` coordinate of `-a`. -/
@[simp] theorem neg_im (a : OmegaExt F) : (-a).im = -a.im := rfl

/-- `.re` coordinate of `a - b`. -/
@[simp] theorem sub_re (a b : OmegaExt F) : (a - b).re = a.re - b.re := rfl

/-- `.im` coordinate of `a - b`. -/
@[simp] theorem sub_im (a b : OmegaExt F) : (a - b).im = a.im - b.im := rfl

/-- `.re` coordinate of `a * b`. -/
@[simp] theorem mul_re (a b : OmegaExt F) : (a * b).re = a.re * b.re - a.im * b.im := rfl

/-- `.im` coordinate of `a * b`. -/
@[simp] theorem mul_im (a b : OmegaExt F) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl

/-- `OmegaExt F` is nontrivial whenever `F` is nontrivial. -/
instance instNontrivial [Nontrivial F] : Nontrivial (OmegaExt F) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrArg OmegaExt.re h)⟩⟩

/-- Canonical ring embedding `F →+* OmegaExt F` (`c ↦ ⟨c, 0⟩`). -/
def ofF (F : Type) [CommRing F] : F →+* OmegaExt F where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

/-- `.re` coordinate of `ofF F c`. -/
@[simp] theorem ofF_re (c : F) : (ofF F c).re = c := rfl

/-- `.im` coordinate of `ofF F c`. -/
@[simp] theorem ofF_im (c : F) : (ofF F c).im = 0 := rfl

/-- Formal primitive third root of unity `ω = ⟨0, 1⟩` in `OmegaExt F`. -/
def omega (F : Type) [CommRing F] : OmegaExt F := ⟨0, 1⟩

/-- Defining quadratic identity `ω² = -1 - ω` (`⟨-1, -1⟩`). -/
theorem omega_sq (F : Type) [CommRing F] :
    (omega F) ^ 2 = ⟨-1, -1⟩ := by
  rw [sq]
  ext <;> simp [omega]

/-- Cyclotomic relation `1 + ω + ω² = 0` in `OmegaExt F`. -/
theorem omega_quad (F : Type) [CommRing F] :
    1 + omega F + (omega F) ^ 2 = 0 := by
  rw [omega_sq]
  ext <;> simp [omega]

/-- Cube relation `ω³ = 1` in `OmegaExt F`. -/
theorem omega_cube (F : Type) [CommRing F] :
    (omega F) ^ 3 = 1 := by
  rw [show (3 : Nat) = 2 + 1 from rfl, pow_add, pow_one, omega_sq]
  ext <;> simp [omega]

/-- Group homomorphism `(ZMod 3, +) → (OmegaExt F, *)` sending `t ↦ ω^(t.val)`. -/
def omegaZModPow (F : Type) [CommRing F] (t : ZMod 3) : OmegaExt F :=
  (omega F) ^ t.val

/-- `omegaZModPow F 0 = 1`. -/
@[simp] theorem omegaZModPow_zero (F : Type) [CommRing F] :
    omegaZModPow F 0 = 1 := rfl

/-- `omegaZModPow F 1 = ω`. -/
theorem omegaZModPow_one (F : Type) [CommRing F] :
    omegaZModPow F 1 = omega F := pow_one (omega F)

/-- `omegaZModPow F 2 = ω²`. -/
theorem omegaZModPow_two (F : Type) [CommRing F] :
    omegaZModPow F 2 = (omega F) ^ 2 := rfl

/-- Character law `omegaZModPow F (a + b) = omegaZModPow F a * omegaZModPow F b`. -/
theorem omegaZModPow_add (F : Type) [CommRing F] (a b : ZMod 3) :
    omegaZModPow F (a + b) = omegaZModPow F a * omegaZModPow F b := by
  dsimp only [omegaZModPow]
  rw [← pow_add, ZMod.val_add]
  have hdiv := (Nat.div_add_mod (a.val + b.val) 3).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_cube, one_pow, one_mul]

/-- Character sum `∑_{t : ZMod 3} ω^t = 0`. -/
theorem omegaZModPow_sum_univ (F : Type) [CommRing F] :
    (∑ t : ZMod 3, omegaZModPow F t) = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    omegaZModPow_zero, omegaZModPow_one, omegaZModPow_two, ← add_assoc]
  exact omega_quad F

/-- Over any field `F` with `(3 : F) ≠ 0`, `omegaZModPow F a - omegaZModPow F b` is invertible
whenever `a ≠ b` in `ZMod 3`. -/
theorem omegaZModPow_sub_isUnit {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {a b : ZMod 3} (hab : a ≠ b) :
    ∃ inv : OmegaExt F, (omegaZModPow F a - omegaZModPow F b) * inv = 1 := by
  have hd_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hd_cases : a - b = 1 ∨ a - b = 2 := by
    rcases hz3 (a - b) with h0 | h1 | h2
    · exact absurd h0 hd_ne
    · exact Or.inl h1
    · exact Or.inr h2
  have hd_inv : ∃ u : OmegaExt F, (omegaZModPow F (a - b) - 1) * u = 1 := by
    rcases hd_cases with hd1 | hd2
    · rw [hd1, omegaZModPow_one]
      refine ⟨⟨-(2 : F) * (3 : F)⁻¹, -(3 : F)⁻¹⟩, ?_⟩
      ext <;> simp [omega]
      · calc (2 : F) * (3 : F)⁻¹ + (3 : F)⁻¹ = 3 * (3 : F)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ h3
      · ring
    · rw [hd2, omegaZModPow_two, omega_sq]
      refine ⟨⟨-(3 : F)⁻¹, (3 : F)⁻¹⟩, ?_⟩
      ext <;> simp
      · calc -((-1 - 1 : F) * (3 : F)⁻¹) + (3 : F)⁻¹ = 3 * (3 : F)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ h3
      · ring
  obtain ⟨u, hu⟩ := hd_inv
  refine ⟨omegaZModPow F (-b) * u, ?_⟩
  have ha_eq : omegaZModPow F a = omegaZModPow F b * omegaZModPow F (a - b) := by
    rw [← omegaZModPow_add, add_sub_cancel]
  have hbn : omegaZModPow F b * omegaZModPow F (-b) = 1 := by
    rw [← omegaZModPow_add, add_neg_cancel, omegaZModPow_zero]
  calc (omegaZModPow F a - omegaZModPow F b) * (omegaZModPow F (-b) * u)
      = (omegaZModPow F b * omegaZModPow F (-b)) * ((omegaZModPow F (a - b) - 1) * u) := by
          rw [ha_eq]; ring
    _ = 1 * 1 := by rw [hbn, hu]
    _ = 1 := one_mul 1

end CommRing

end OmegaExt

/-! ### Orthogonal `ZMod 3` Group-Algebra Idempotents (`mod3Idemp`) -/

/-- `zmodUnitVec j s + zmodUnitVec j k = zmodUnitVec j (s + k)`. -/
theorem zmodUnitVec_add {q n : Nat} (j : Fin n) (s k : ZMod q) :
    zmodUnitVec j s + zmodUnitVec j k = zmodUnitVec j (s + k) := by
  funext j'
  dsimp only [zmodUnitVec, Pi.add_apply]
  split_ifs <;> simp

/-- `zmodUnitVec j 0 = 0`. -/
@[simp] theorem zmodUnitVec_zero {q n : Nat} (j : Fin n) :
    zmodUnitVec j (0 : ZMod q) = 0 := by
  funext j'; simp [zmodUnitVec]

/-- Coefficient `(3⁻¹) • ω^(-k * t)` of `Z^{k • e_j}` in the `ZMod 3` Fourier idempotent `P(j, t)`. -/
noncomputable def mod3IdempCoeff (F : Type) [Field F] (t k : ZMod 3) : OmegaExt F :=
  OmegaExt.ofF F (3 : F)⁻¹ * OmegaExt.omegaZModPow F (-(k * t))

/-- Orthogonal Fourier idempotent `P(j, t) = 3⁻¹ ∑_{k : ZMod 3} ω^{-k t} Z^{k e_j}` in
`ZModGroupAlg (OmegaExt F) 3 n`. -/
noncomputable def mod3Idemp (F : Type) [Field F] {n : Nat} (j : Fin n) (t : ZMod 3) :
    ZModGroupAlg (OmegaExt F) 3 n :=
  ∑ k : ZMod 3, mod3IdempCoeff F t k • ZModGroupAlg.basis (zmodUnitVec j k)

/-- Eigen-relation `Z^{s e_j} * P(j, t) = ω^{s t} • P(j, t)`. -/
theorem basis_unitVec_mul_mod3Idemp {F : Type} [Field F] {n : Nat}
    (j : Fin n) (s t : ZMod 3) :
    ZModGroupAlg.basis (zmodUnitVec j s) * mod3Idemp F j t =
      OmegaExt.omegaZModPow F (s * t) • mod3Idemp F j t := by
  dsimp only [mod3Idemp]
  rw [Finset.mul_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.subRight s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ZModGroupAlg.basis (zmodUnitVec j s) *
      (mod3IdempCoeff F t (k - s) • ZModGroupAlg.basis (zmodUnitVec j (k - s))) =
    OmegaExt.omegaZModPow F (s * t) •
      (mod3IdempCoeff F t k • ZModGroupAlg.basis (zmodUnitVec j k))
  dsimp only [mod3IdempCoeff]
  rw [ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.basis_mul_basis, zmodUnitVec_add,
    add_sub_cancel, smul_smul]
  congr 1
  have hexp : -((k - s) * t) = s * t + -(k * t) := by ring
  rw [hexp, OmegaExt.omegaZModPow_add]
  ring

private theorem sum_omegaZModPow_mul_eq {F : Type} [CommRing F] (d : ZMod 3) :
    (∑ k : ZMod 3, OmegaExt.omegaZModPow F (k * d)) =
      if d = 0 then OmegaExt.ofF F 3 else 0 := by
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rcases hz3 d with rfl | rfl | rfl
  · simp only [↓reduceIte, mul_zero, OmegaExt.omegaZModPow_zero]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext
    · simp; ring
    · simp
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, mul_one]
    exact OmegaExt.omegaZModPow_sum_univ F
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    simp only [h20, ↓reduceIte]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h02 : (0 : ZMod 3) * 2 = 0 := by decide
    have h12 : (1 : ZMod 3) * 2 = 2 := by decide
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rw [h02, h12, h22, OmegaExt.omegaZModPow_zero, OmegaExt.omegaZModPow_two,
      OmegaExt.omegaZModPow_one, OmegaExt.omega_sq]
    ext <;> simp [OmegaExt.omega]

/-- Orthogonality and idempotence of `mod3Idemp`: `P(j, t₁) * P(j, t₂) = δ_{t₁, t₂} P(j, t₂)`. -/
theorem mod3Idemp_mul {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {n : Nat}
    (j : Fin n) (t₁ t₂ : ZMod 3) :
    mod3Idemp F j t₁ * mod3Idemp F j t₂ = if t₁ = t₂ then mod3Idemp F j t₂ else 0 := by
  conv_lhs => rw [mod3Idemp, Finset.sum_mul]
  have hterm : ∀ k : ZMod 3,
      (mod3IdempCoeff F t₁ k • ZModGroupAlg.basis (zmodUnitVec j k)) * mod3Idemp F j t₂ =
        (OmegaExt.ofF F (3 : F)⁻¹ * OmegaExt.omegaZModPow F (k * (t₂ - t₁))) •
          mod3Idemp F j t₂ := by
    intro k
    rw [ZModGroupAlg.smul_mul_assoc_alg, basis_unitVec_mul_mod3Idemp, smul_smul]
    congr 1
    dsimp only [mod3IdempCoeff]
    rw [mul_assoc, ← OmegaExt.omegaZModPow_add]
    have hexp : -(k * t₁) + k * t₂ = k * (t₂ - t₁) := by ring
    rw [hexp]
  simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, sum_omegaZModPow_mul_eq]
  by_cases h : t₁ = t₂
  · subst h
    simp only [sub_self, ↓reduceIte]
    have hinv3 : OmegaExt.ofF F (3 : F)⁻¹ * OmegaExt.ofF F 3 = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h3, map_one]
    rw [hinv3, one_smul]
  · have hsub_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub_ne]

/-- Partition of unity `P(j, 0) + P(j, 1) + P(j, 2) = 1`. -/
theorem mod3Idemp_sum_eq_one {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {n : Nat} (j : Fin n) :
    mod3Idemp F j 0 + mod3Idemp F j 1 + mod3Idemp F j 2 = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have htot : (∑ t : ZMod 3, mod3Idemp F j t) =
      mod3Idemp F j 0 + mod3Idemp F j 1 + mod3Idemp F j 2 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  rw [← htot]
  dsimp only [mod3Idemp]
  rw [Finset.sum_comm]
  have hinner : ∀ k : ZMod 3,
      (∑ t : ZMod 3, mod3IdempCoeff F t k • ZModGroupAlg.basis (zmodUnitVec j k)) =
        if k = 0 then (1 : ZModGroupAlg (OmegaExt F) 3 n) else 0 := by
    intro k
    rw [← Finset.sum_smul]
    have hcoeff_sum : (∑ t : ZMod 3, mod3IdempCoeff F t k) =
        OmegaExt.ofF F (3 : F)⁻¹ * ∑ t : ZMod 3, OmegaExt.omegaZModPow F (t * (-k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [mod3IdempCoeff]
      have he : -(k * t) = t * (-k) := by ring
      rw [he]
    rw [hcoeff_sum, sum_omegaZModPow_mul_eq]
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero, ↓reduceIte]
      have hinv3 : OmegaExt.ofF F (3 : F)⁻¹ * OmegaExt.ofF F 3 = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h3, map_one]
      rw [hinv3, one_smul, zmodUnitVec_zero, ZModGroupAlg.basis_zero]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp [hk, hnk]
  simp_rw [hinner]
  simp

end PNP.ExpanderCosetROperatorCore
