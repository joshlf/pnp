/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Defs
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.NakamuraND24ZDDCore

/-!
# Nakamura–Nishino–Denzumi (`2024`) Order-Independent OBDD & ZDD Lower Bounds (`H_m`, `P_m`)

This module formalizes the two order-independent exponential OBDD/ZDD lower bounds used as target
families in Nakamura, Nishino, and Denzumi (ISAAC 2024):

1. **Hidden Weighted Bit Family `H_m` (`Theorem 4` of Nakamura et al. 2024, Sec. 2.3):**
   - `hwHalfFamily m : SetFamily m` (`{S ⊆ Fin m | S ≠ ∅ ∧ ⟨S.card - 1, _⟩ ∈ S}`) bridged
     exactly to Bryant's `hwb m` (`evalHW m`), plus `shiftedHWB (m + 1) (Fin.cons false y) = hwb m y`.
   - `nakamura24_theorem4_obdd` & `nakamura24_theorem4_zdd`: for every ordering `π : Equiv.Perm (Fin m)`,
     `2 ^ (m / 6) ≤ obddSize π (evalHW m)` and `2 ^ (m / 6) ≤ 1 + (m + 1) * zddSize π (evalHW m)`
     (and `2 ^ (m / 12) ≤ zddSize π (evalHW m)` for all `m ≥ 84`).
2. **Permutation Matrix Family `P_m` (`Theorem 6` of Nakamura et al. 2024, Sec. 2.3):**
   - `permMat m : SetFamily (m * m)` and computable indicator `evalPermMat m`, equivalent to
     `IsPermMatrix m`.
   - **Pure-`ℕ`/`ℤ` Integer Cauchy–Schwarz Chebyshev Variance Proof (`0-Real`, `0-Prob`, `0-BB`):**
     For any cell cut `L : Finset (Fin m × Fin m)` and random permutation `σ : Equiv.Perm (Fin m)`,
     exact `Equiv.swap` counting identities (`m * N₁ = m!`, `(m - 1) * N₂ = N₁`) yield the exact
     integer variance identity `(m - 1) * ∑ σ, (m * X(σ) - K)^2 ≤ m! * K * (m^2 - K)` via
     elementary integer Cauchy–Schwarz (`finset_sq_sum_le_card_mul_sum_sq`).
   - Combined with the `(Row_L(σ), Col_L(σ))` cofactor fooling invariant at `k = (m * m) / 2` and
     the `R₀! * (m - R₀)!` permutation-fiber bound, yields **`2 ^ (m / 3) ≤ G.size`** for every
     `m : Nat`, every variable ordering `π`, and every well-ordered OBDD `G` (`nakamura24_theorem6_obdd`),
     and **`2 ^ (m / 3) ≤ 1 + (m * m + 1) * zddSize π (evalPermMat m)`** (`nakamura24_theorem6_zdd`,
     yielding `2 ^ (m / 6) ≤ zddSize π (evalPermMat m)` for all `m ≥ 96`).
3. **Order Restriction, Projection Transfers & Exact Cardinality (`projZDD`, `projOBDD`, `exactCardNet`):**
   - `padZero`, `extendZero`, `restrictOrder`, `projZDD`, `projOBDD`, `condZDD_transfer_zddSize`,
     and `condFun_transfer_obdd` projecting ambient `Fin N` ZDDs/OBDDs onto embedded `Fin n` subsets.
   - `exactCardNet`, `exactCardNet_spec`, and `exactCardFamily` (`C_{N,c}` with `O(N * (c + 2))` ZDD size
     under any ordering `π`).
-/

namespace PNP.NakamuraND24PermChebyshevLB

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.NakamuraND24ZDDCore

/-! ## Section 1: Hidden Weighted Bit Family `H_m` (`Theorem 4`) -/

/-- Characteristic Boolean function of the Hidden Weighted Bit family `H_m` (`hwb m`). -/
def evalHW (m : Nat) : (Fin m → Bool) → Bool :=
  hwb m

/-- Hidden Weighted Bit set family `H_m = {S ⊆ {0, ..., m - 1} | S ≠ ∅ ∧ (|S| - 1) ∈ S}`. -/
def hwHalfFamily (m : Nat) : SetFamily m :=
  (Finset.univ : Finset (Fin m)).powerset.filter fun S =>
    if h : 0 < S.card then
      have hlt : S.card - 1 < m := by
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        omega
      ⟨S.card - 1, hlt⟩ ∈ S
    else false

private theorem hammingWeight_eq_supportSet_card {m : Nat} (x : Fin m → Bool) :
    hammingWeight x = (supportSet x).card := rfl

/-- Exact Boolean equivalence: `familyToBool (hwHalfFamily m) = evalHW m`. -/
theorem familyToBool_hwHalfFamily (m : Nat) :
    familyToBool (hwHalfFamily m) = evalHW m := by
  funext x
  apply Bool.eq_iff_iff.mpr
  unfold familyToBool hwHalfFamily evalHW hwb
  simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  by_cases h1 : 0 < (supportSet x).card
  · have h2 : 0 < hammingWeight x := h1
    simp only [h1, h2, ↓reduceDIte]
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · have h2 : ¬0 < hammingWeight x := h1
    simp only [h1, h2, ↓reduceDIte]

/-- `hwHalfFamily m = boolToFamily (evalHW m)`. -/
theorem hwHalfFamily_eq_boolToFamily (m : Nat) :
    hwHalfFamily m = boolToFamily (evalHW m) := by
  rw [← familyToBool_hwHalfFamily m, boolToFamily_familyToBool]

/-- Embedding `y : Fin m → Bool` into `Fin (m + 1) → Bool` with leading bit `false` evaluates
`shiftedHWB (m + 1)` to `hwb m y`. -/
theorem shiftedHWB_cons_false (m : Nat) (y : Fin m → Bool) :
    shiftedHWB (m + 1) (Fin.cons false y) = hwb m y := by
  unfold shiftedHWB hwb
  simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have h0 : ∀ h : 0 < m + 1, (Fin.cons (α := fun _ => Bool) false y) ⟨0, h⟩ = false :=
    fun _ => @Fin.cons_zero m (fun _ => Bool) false y
  have htail : tailWeight (Fin.cons false y) = hammingWeight y := by
    unfold tailWeight hammingWeight
    refine Finset.card_bij
      (fun i hi => ⟨i.val - 1, have := i.isLt; have := (Finset.mem_filter.mp hi).2.1; by omega⟩)
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hip : 0 < i.val := hi.1
      have hi_eq : i = (⟨i.val - 1, have := i.isLt; by omega⟩ : Fin m).succ := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      have hcons : (Fin.cons false y : Fin (m + 1) → Bool) i =
          y ⟨i.val - 1, have := i.isLt; by omega⟩ := by
        conv_lhs => rw [hi_eq, Fin.cons_succ]
      rw [← hcons]; exact hi.2
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 := hi₁.1; have h2 := hi₂.1
      have hval := congrArg Fin.val heq; dsimp only at hval
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.succ, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.cons_succ]
      exact ⟨Nat.succ_pos _, hj⟩
  have hidx_eq : (⟨(tailWeight (Fin.cons false y) +
      if (Fin.cons false y : Fin (m + 1) → Bool) ⟨0, Nat.zero_lt_succ m⟩ = true then (m + 1) / 2 else 0) % (m + 1),
      Nat.mod_lt _ (Nat.zero_lt_succ m)⟩ : Fin (m + 1)) =
      ⟨hammingWeight y % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩ := by
    apply Fin.ext; dsimp only; rw [htail, h0]; simp
  rw [hidx_eq]
  have hwle : hammingWeight y ≤ m := hammingWeight_le y
  have hmod : hammingWeight y % (m + 1) = hammingWeight y := Nat.mod_eq_of_lt (by omega)
  by_cases hw0 : 0 < hammingWeight y
  · simp only [hw0, ↓reduceDIte]
    have hidx : (⟨hammingWeight y % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩ : Fin (m + 1)) =
        (⟨hammingWeight y - 1, by omega⟩ : Fin m).succ := by
      apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [hidx, Fin.cons_succ]
  · have hzeq : hammingWeight y = 0 := by omega
    simp only [hw0, ↓reduceDIte]
    have hidx : (⟨hammingWeight y % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (by simp [hzeq])
    rw [hidx, Fin.cons_zero]

/-- **Theorem 4 (OBDD Half — Nakamura et al. 2024 / Bryant 1991):**
Under EVERY variable ordering `π : Equiv.Perm (Fin m)`, every well-ordered OBDD computing
`evalHW m` has size at least `2 ^ (m / 6)` (and `(m / 5 + 1) * G.size ≥ 2 ^ (m / 5)`). -/
theorem nakamura24_theorem4_obdd (m : Nat) (π : Equiv.Perm (Fin m)) (G : OBDD m)
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = evalHW m x) :
    2 ^ (m / 6) ≤ G.size ∧ 2 ^ (m / 5) ≤ (m / 5 + 1) * G.size :=
  ⟨bryant91_hwb_exp_lb m π G hwo heval, bryant91_hwb_div_lb m π G hwo heval⟩

private theorem pow2_ge_linear_12_shift : ∀ k : Nat, 12 * (7 + k) + 13 ≤ 2 ^ (7 + k)
  | 0 => by decide
  | k + 1 => by
    have ih := pow2_ge_linear_12_shift k
    calc 12 * (7 + (k + 1)) + 13 = (12 * (7 + k) + 13) + 12 := by omega
      _ ≤ (12 * (7 + k) + 13) + (12 * (7 + k) + 13) := by omega
      _ = 2 * (12 * (7 + k) + 13) := by omega
      _ ≤ 2 * 2 ^ (7 + k) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (7 + (k + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]

private theorem pow2_ge_linear_12 (a : Nat) (ha : 7 ≤ a) : 12 * a + 13 ≤ 2 ^ a := by
  have h := pow2_ge_linear_12_shift (a - 7)
  rwa [Nat.add_sub_of_le ha] at h

/-- **Theorem 4 (ZDD Half — Nakamura et al. 2024):**
Under EVERY variable ordering `π : Equiv.Perm (Fin m)`, the canonical ZDD of `H_m` (`evalHW m`)
satisfies `2 ^ (m / 6) ≤ 1 + (m + 1) * zddSize π (evalHW m)` (hence `2 ^ (m / 12) ≤ zddSize π (evalHW m)`
for all `m ≥ 84`). -/
theorem nakamura24_theorem4_zdd (m : Nat) (π : Equiv.Perm (Fin m)) :
    2 ^ (m / 6) ≤ 1 + (m + 1) * zddSize π (evalHW m) ∧
    2 ^ (m / 6) ≤ (m + 1) * (zddSize π (evalHW m) + 1) ∧
    (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (evalHW m)) := by
  have hc := canonicalOBDD_spec π (evalHW m)
  have hobdd := (nakamura24_theorem4_obdd m π (canonicalOBDD π (evalHW m)) hc.1.wellOrdered hc.2).1
  have hlem := nakamura24_lemma2_obdd_le_zdd π (evalHW m)
  refine ⟨Nat.le_trans hobdd hlem.1, Nat.le_trans hobdd hlem.2, fun hm => ?_⟩
  have ha7 : 7 ≤ m / 12 := by omega
  have ha2 : m / 12 + m / 12 ≤ m / 6 := by omega
  have hm_ub : m + 2 ≤ 12 * (m / 12) + 13 := by omega
  have hpow : m + 2 ≤ 2 ^ (m / 12) := Nat.le_trans hm_ub (pow2_ge_linear_12 (m / 12) ha7)
  have hle6 : 1 + (m + 1) * 2 ^ (m / 12) ≤ 2 ^ (m / 6) := by
    have h1 : 1 ≤ 2 ^ (m / 12) := Nat.one_le_pow _ _ (by decide)
    have hstep : (m + 2) * 2 ^ (m / 12) = (m + 1) * 2 ^ (m / 12) + 2 ^ (m / 12) := by
      simpa [Nat.add_assoc] using Nat.succ_mul (m + 1) (2 ^ (m / 12))
    have hmul : 1 + (m + 1) * 2 ^ (m / 12) ≤ 2 ^ (m / 12) * 2 ^ (m / 12) :=
      calc 1 + (m + 1) * 2 ^ (m / 12)
          ≤ 2 ^ (m / 12) + (m + 1) * 2 ^ (m / 12) := Nat.add_le_add_right h1 _
        _ = (m + 2) * 2 ^ (m / 12) := by rw [Nat.add_comm, hstep]
        _ ≤ 2 ^ (m / 12) * 2 ^ (m / 12) := Nat.mul_le_mul_right _ hpow
    calc 1 + (m + 1) * 2 ^ (m / 12)
        ≤ 2 ^ (m / 12) * 2 ^ (m / 12) := hmul
      _ = 2 ^ (m / 12 + m / 12) := (Nat.pow_add 2 (m / 12) (m / 12)).symm
      _ ≤ 2 ^ (m / 6) := Nat.pow_le_pow_right (by decide) ha2
  by_contra hlt
  have hlt' : zddSize π (evalHW m) < 2 ^ (m / 12) := Nat.lt_of_not_le hlt
  have h2 : 1 + (m + 1) * zddSize π (evalHW m) < 1 + (m + 1) * 2 ^ (m / 12) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt' (Nat.succ_pos m)) 1
  exact absurd (Nat.le_trans hobdd hlem.1) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h2 hle6))

/-! ## Section 2: Permutation Matrix Family `P_m` (`permMat m`) -/

/-- Explicit bijection `Fin m × Fin m ≃ Fin (m * m)` flattening row-major grid coordinates. -/
def gridEquiv (m : Nat) : Fin m × Fin m ≃ Fin (m * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    have h1 : p.1.val + 1 ≤ m := p.1.isLt
    have h2 : p.2.val < m := p.2.isLt
    calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * m := by rw [Nat.succ_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m h1⟩
  invFun idx :=
    have hm : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    (⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % m, Nat.mod_lt idx.val hm⟩)
  left_inv p := by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Predicate asserting that `x : Fin (m * m) → Bool` is the indicator of an `m × m` permutation
matrix. -/
def IsPermMatrix (m : Nat) (x : Fin (m * m) → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, x (gridEquiv m (i, j)) = decide (σ i = j)

/-- Boolean assignment `Fin (m * m) → Bool` corresponding to permutation `σ : Equiv.Perm (Fin m)`. -/
def permAssign (m : Nat) (σ : Equiv.Perm (Fin m)) : Fin (m * m) → Bool :=
  fun idx => let p := (gridEquiv m).symm idx; decide (σ p.1 = p.2)

/-- `permAssign m σ` evaluates to `true` at `(i, j)` iff `σ i = j`. -/
@[simp] theorem permAssign_grid (m : Nat) (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    permAssign m σ (gridEquiv m (i, j)) = decide (σ i = j) := by
  simp [permAssign]

/-- `permAssign m` is injective on `Equiv.Perm (Fin m)`. -/
theorem permAssign_injective (m : Nat) : Function.Injective (permAssign m) := by
  intro σ₁ σ₂ heq
  ext i
  have h := congrFun heq (gridEquiv m (i, σ₁ i))
  simp only [permAssign_grid, decide_true] at h
  exact congrArg Fin.val (decide_eq_true_eq.mp h.symm).symm

/-- Row `1`-entries of `x` in row `i`. -/
def rowOnes {m : Nat} (x : Fin (m * m) → Bool) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => x (gridEquiv m (i, j)) = true

/-- Column `1`-entries of `x` in column `j`. -/
def colOnes {m : Nat} (x : Fin (m * m) → Bool) (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => x (gridEquiv m (i, j)) = true

/-- Decidable Boolean predicate checking that `x` has exactly one `true` entry in every row and
every column (`P_m`). -/
def evalPermMat (m : Nat) (x : Fin (m * m) → Bool) : Bool :=
  decide ((∀ i : Fin m, (rowOnes x i).card = 1) ∧ (∀ j : Fin m, (colOnes x j).card = 1))

/-- Permutation matrix set family `P_m` over `m * m` Boolean variables. -/
def permMat (m : Nat) : SetFamily (m * m) :=
  boolToFamily (evalPermMat m)

/-- `evalPermMat m x = true` iff `IsPermMatrix m x`. -/
theorem evalPermMat_eq_true_iff (m : Nat) (x : Fin (m * m) → Bool) :
    evalPermMat m x = true ↔ IsPermMatrix m x := by
  unfold evalPermMat IsPermMatrix; rw [decide_eq_true_eq]; constructor
  · rintro ⟨hrow, hcol⟩
    have huniq_r : ∀ i : Fin m, ∃ j : Fin m, x (gridEquiv m (i, j)) = true ∧
        ∀ j', x (gridEquiv m (i, j')) = true → j' = j := fun i => by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hrow i)
      refine ⟨j, ?_, fun j' hj' => ?_⟩
      · have hm : j ∈ rowOnes x i := by rw [hj]; exact Finset.mem_singleton_self j
        exact (Finset.mem_filter.mp hm).2
      · have hm : j' ∈ rowOnes x i := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
        rw [hj, Finset.mem_singleton] at hm; exact hm
    have huniq_c : ∀ j : Fin m, ∃ i : Fin m, x (gridEquiv m (i, j)) = true ∧
        ∀ i', x (gridEquiv m (i', j)) = true → i' = i := fun j => by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hcol j)
      refine ⟨i, ?_, fun i' hi' => ?_⟩
      · have hm : i ∈ colOnes x j := by rw [hi]; exact Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp hm).2
      · have hm : i' ∈ colOnes x j := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩
        rw [hi, Finset.mem_singleton] at hm; exact hm
    choose f hf using huniq_r
    choose g hg using huniq_c
    let σ : Equiv.Perm (Fin m) :=
      { toFun := f, invFun := g
        left_inv := fun i => ((hg (f i)).2 i (hf i).1).symm
        right_inv := fun j => ((hf (g j)).2 j (hg j).1).symm }
    refine ⟨σ, fun i j => ?_⟩
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    exact ⟨fun hx => ((hf i).2 j hx).symm, fun heq => by subst heq; exact (hf i).1⟩
  · rintro ⟨σ, hσ⟩
    constructor
    · intro i
      have heq : rowOnes x i = {σ i} := by
        ext j; simp [rowOnes, hσ, eq_comm]
      rw [heq, Finset.card_singleton]
    · intro j
      have heq : colOnes x j = {σ.symm j} := by
        ext i; simp only [colOnes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hσ, decide_eq_true_eq]; exact σ.eq_symm_apply.symm
      rw [heq, Finset.card_singleton]

/-- Every permutation `σ : Equiv.Perm (Fin m)` satisfies `evalPermMat m (permAssign m σ) = true`. -/
@[simp] theorem evalPermMat_permAssign (m : Nat) (σ : Equiv.Perm (Fin m)) :
    evalPermMat m (permAssign m σ) = true :=
  (evalPermMat_eq_true_iff m (permAssign m σ)).mpr ⟨σ, fun i j => permAssign_grid m σ i j⟩

/-- `evalPermMat m` evaluates to `false` on the all-`false` assignment for `m ≥ 1`. -/
theorem evalPermMat_all_false {m : Nat} (hm : 0 < m) :
    evalPermMat m (fun _ => false) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  obtain ⟨σ, hσ⟩ := (evalPermMat_eq_true_iff m _).mp ht
  have h := hσ ⟨0, hm⟩ (σ ⟨0, hm⟩)
  simp at h

/-! ## Section 3: Pure-`ℕ`/`ℤ` `Equiv.Perm` Moments & Cauchy–Schwarz Chebyshev Inequality -/

/-- Integer `0`/`1` indicator of `(i, j) ∈ L`. -/
def cellInd {m : Nat} (L : Finset (Fin m × Fin m)) (i j : Fin m) : Int :=
  if (i, j) ∈ L then 1 else 0

/-- Number of permutation entries `(i, σ i)` lying in cell set `L`. -/
def hitCount {m : Nat} (L : Finset (Fin m × Fin m)) (σ : Equiv.Perm (Fin m)) : Nat :=
  (Finset.univ.filter fun i : Fin m => (i, σ i) ∈ L).card

/-- Row count of `L` in row `i` (as `Int`). -/
def rowSumL {m : Nat} (L : Finset (Fin m × Fin m)) (i : Fin m) : Int :=
  ∑ j : Fin m, cellInd L i j

/-- Column count of `L` in column `j` (as `Int`). -/
def colSumL {m : Nat} (L : Finset (Fin m × Fin m)) (j : Fin m) : Int :=
  ∑ i : Fin m, cellInd L i j

/-- Integer cast of `hitCount L σ` expressed as the sum of `cellInd L i (σ i)`. -/
@[simp] theorem hitCount_cast_eq_sum {m : Nat} (L : Finset (Fin m × Fin m)) (σ : Equiv.Perm (Fin m)) :
    (hitCount L σ : Int) = ∑ i : Fin m, cellInd L i (σ i) := by
  unfold hitCount cellInd
  rw [Finset.sum_boole]

/-- Total row sum across all rows of `L` equals `L.card`. -/
@[simp] theorem sum_rowSumL_eq_card {m : Nat} (L : Finset (Fin m × Fin m)) :
    ∑ i : Fin m, rowSumL L i = (L.card : Int) := by
  unfold rowSumL cellInd
  rw [← Finset.sum_product']
  simp only [Finset.univ_product_univ, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun p : Fin m × Fin m => p ∈ L) = L := by ext p; simp
  rw [hfilt]

/-- Total column sum across all columns of `L` equals `L.card`. -/
@[simp] theorem sum_colSumL_eq_card {m : Nat} (L : Finset (Fin m × Fin m)) :
    ∑ j : Fin m, colSumL L j = (L.card : Int) := by
  unfold colSumL
  rw [Finset.sum_comm]
  exact sum_rowSumL_eq_card L

/-- Number of permutations `σ : Equiv.Perm (Fin m)` fixing `σ i = j` (constant in `i, j`). -/
def permFixOneCard (m : Nat) (i j : Fin m) : Nat :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i = j).card

/-- Number of permutations `σ : Equiv.Perm (Fin m)` with `σ i₁ = j₁ ∧ σ i₂ = j₂`. -/
def permFixTwoCard (m : Nat) (i₁ i₂ j₁ j₂ : Fin m) : Nat :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁ ∧ σ i₂ = j₂).card

private theorem permFixOneCard_eq {m : Nat} (i j₁ j₂ : Fin m) :
    permFixOneCard m i j₁ = permFixOneCard m i j₂ := by
  unfold permFixOneCard
  refine Finset.card_bij (fun σ _ => Equiv.swap j₁ j₂ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
    rw [hσ, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel heq
  · intro σ' hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
    refine ⟨Equiv.swap j₁ j₂ * σ', ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    rw [hσ', Equiv.swap_apply_right]

private theorem permFixTwoCard_eq {m : Nat} {i₁ i₂ j₁ j₂ j₁' j₂' : Fin m}
    (hj : j₁ ≠ j₂) (hj' : j₁' ≠ j₂') :
    permFixTwoCard m i₁ i₂ j₁ j₂ = permFixTwoCard m i₁ i₂ j₁' j₂' := by
  let τ₁ := Equiv.swap j₁ j₁'
  let w := τ₁ j₂
  have hw : w ≠ j₁' := fun h => hj (τ₁.injective (h.trans (Equiv.swap_apply_left j₁ j₁').symm)).symm
  let τ := Equiv.swap w j₂' * τ₁
  have hτ1 : τ j₁ = j₁' := by
    simp only [τ, Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hw.symm hj'
  have hτ2 : τ j₂ = j₂' := by
    simp only [τ, Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left w j₂'
  unfold permFixTwoCard
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
    rw [hσ.1, hσ.2]; exact ⟨hτ1, hτ2⟩
  · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel heq
  · intro σ' hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
    refine ⟨τ⁻¹ * σ', ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    refine ⟨?_, ?_⟩
    · rw [hσ'.1, ← hτ1]; change (τ⁻¹ * τ) j₁ = j₁; rw [inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [hσ'.2, ← hτ2]; change (τ⁻¹ * τ) j₂ = j₂; rw [inv_mul_cancel, Equiv.Perm.one_apply]

private theorem mul_permFixOneCard_eq {m : Nat} (_hm : 0 < m) (i j₀ : Fin m) :
    m * permFixOneCard m i j₀ = Fintype.card (Equiv.Perm (Fin m)) := by
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))) =
      Finset.univ.biUnion fun j : Fin m => Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i = j := by
    ext σ; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      fun j : Fin m => Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i = j := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin m))).card =
      ∑ j : Fin m, permFixOneCard m i j := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  rw [Finset.card_univ] at hsum
  have hconst : ∑ j : Fin m, permFixOneCard m i j = m * permFixOneCard m i j₀ := by
    calc ∑ j : Fin m, permFixOneCard m i j
        = ∑ _j : Fin m, permFixOneCard m i j₀ :=
          Finset.sum_congr rfl fun j _ => permFixOneCard_eq i j j₀
      _ = m * permFixOneCard m i j₀ := by simp
  exact hconst.symm.trans hsum.symm

private theorem pred_mul_permFixTwoCard_eq {m : Nat} {i₁ i₂ j₁ j₂₀ : Fin m}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂₀) :
    (m - 1) * permFixTwoCard m i₁ i₂ j₁ j₂₀ = permFixOneCard m i₁ j₁ := by
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁) =
      (Finset.univ.erase j₁).biUnion
        fun j₂ => Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁ ∧ σ i₂ = j₂ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · intro h1; refine ⟨σ i₂, ⟨fun heq => hi (σ.injective (heq.trans h1.symm)).symm, trivial⟩, h1, rfl⟩
    · rintro ⟨_, _, h1, _⟩; exact h1
  have hdisj : Set.PairwiseDisjoint (Finset.univ.erase j₁ : Finset (Fin m))
      fun j₂ => Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁ ∧ σ i₂ = j₂ := by
    intro a _ b _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hne (ha.2.symm.trans hb.2)
  have hsum : permFixOneCard m i₁ j₁ =
      ∑ j₂ ∈ Finset.univ.erase j₁, permFixTwoCard m i₁ i₂ j₁ j₂ := by
    unfold permFixOneCard; rw [hpart]; exact Finset.card_biUnion hdisj
  rw [hsum]
  calc (m - 1) * permFixTwoCard m i₁ i₂ j₁ j₂₀
      = (Finset.univ.erase j₁).card * permFixTwoCard m i₁ i₂ j₁ j₂₀ := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
    _ = ∑ _j₂ ∈ Finset.univ.erase j₁, permFixTwoCard m i₁ i₂ j₁ j₂₀ := by simp
    _ = ∑ j₂ ∈ Finset.univ.erase j₁, permFixTwoCard m i₁ i₂ j₁ j₂ := by
        refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
        have hne : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
        exact permFixTwoCard_eq hj hne

/-- Elementary integer Cauchy–Schwarz inequality on a finite set:
`(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → Int) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : Int) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : Int) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : Int) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hterm : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) := by
      intro i j; simp only [sq]; rw [sub_mul, mul_sub, mul_sub, mul_comm (f j) (f i)]; omega
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    omega
  rw [hid] at hnonneg; omega

/-- First moment of `hitCount L σ` in `ℤ` for `m ≥ 1`:
`∑ σ, (hitCount L σ : ℤ) = N₁ * L.card` where `m * N₁ = m!`. -/
theorem sum_hitCount_eq {m : Nat} (hm : 0 < m) (L : Finset (Fin m × Fin m)) :
    let z0 : Fin m := ⟨0, hm⟩
    let N1 : Int := permFixOneCard m z0 z0
    ∑ σ : Equiv.Perm (Fin m), (hitCount L σ : Int) = N1 * (L.card : Int) := by
  intro z0 N1
  simp_rw [hitCount_cast_eq_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin m, ∑ σ : Equiv.Perm (Fin m), cellInd L i (σ i) = N1 * rowSumL L i := by
    intro i
    have hpart : ∀ j : Fin m, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i = j),
        cellInd L i (σ i) = (permFixOneCard m i j : Int) * cellInd L i j := by
      intro j
      calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i = j), cellInd L i (σ i)
          = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i = j), cellInd L i j :=
            Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
        _ = (permFixOneCard m i j : Int) * cellInd L i j := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have hfib : ∑ σ : Equiv.Perm (Fin m), cellInd L i (σ i) =
        ∑ j : Fin m, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i = j),
          cellInd L i (σ i) := by
      rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin m) => σ i)
        (fun σ => cellInd L i (σ i))]
    rw [hfib]
    simp_rw [hpart, permFixOneCard_eq i _ z0]
    have hN1 : ∀ i' : Fin m, permFixOneCard m i' z0 = permFixOneCard m z0 z0 := by
      intro i'
      have hm_pos : (0 : Nat) < m := hm
      have h1 := mul_permFixOneCard_eq hm_pos i' z0
      have h2 := mul_permFixOneCard_eq hm_pos z0 z0
      exact Nat.mul_left_cancel hm_pos (h1.trans h2.symm)
    simp_rw [hN1 i]
    unfold rowSumL
    rw [Finset.mul_sum]
  simp_rw [hrow, ← Finset.mul_sum, sum_rowSumL_eq_card]

private theorem offdiag_cell_sum {m : Nat} (L : Finset (Fin m × Fin m)) :
    ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁,
        cellInd L i₁ j₁ * cellInd L i₂ j₂ =
      (L.card : Int) ^ 2 - ∑ i : Fin m, rowSumL L i ^ 2 - ∑ j : Fin m, colSumL L j ^ 2 +
        (L.card : Int) := by
  have hcell_sq : ∀ i j : Fin m, cellInd L i j * cellInd L i j = cellInd L i j := fun i j => by
    unfold cellInd; split_ifs <;> simp
  have hinner : ∀ i₁ i₂ : Fin m,
      ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ =
        rowSumL L i₁ * rowSumL L i₂ - ∑ j : Fin m, cellInd L i₁ j * cellInd L i₂ j := by
    intro i₁ i₂
    have hj : ∀ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ =
        (∑ j₂ : Fin m, cellInd L i₁ j₁ * cellInd L i₂ j₂) - cellInd L i₁ j₁ * cellInd L i₂ j₁ := by
      intro j₁; exact Finset.sum_erase_eq_sub (Finset.mem_univ j₁)
    simp_rw [hj, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold rowSumL; rw [← Finset.sum_mul]
  simp_rw [hinner, Finset.sum_sub_distrib]
  have hpart1 : ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, rowSumL L i₁ * rowSumL L i₂ =
      (L.card : Int) ^ 2 - ∑ i : Fin m, rowSumL L i ^ 2 := by
    have hi : ∀ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, rowSumL L i₁ * rowSumL L i₂ =
        (∑ i₂ : Fin m, rowSumL L i₁ * rowSumL L i₂) - rowSumL L i₁ * rowSumL L i₁ :=
      fun i₁ => Finset.sum_erase_eq_sub (Finset.mem_univ i₁)
    simp_rw [hi, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_rowSumL_eq_card]
    simp_rw [← sq]
  have hpart2 : ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j : Fin m, cellInd L i₁ j * cellInd L i₂ j =
      ∑ j : Fin m, colSumL L j ^ 2 - (L.card : Int) := by
    have hswap1 : ∀ i₁ : Fin m,
        ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j : Fin m, cellInd L i₁ j * cellInd L i₂ j =
          ∑ j : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, cellInd L i₁ j * cellInd L i₂ j :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin m, ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, cellInd L i₁ j * cellInd L i₂ j =
        colSumL L j ^ 2 - colSumL L j := by
      intro j
      have hi : ∀ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, cellInd L i₁ j * cellInd L i₂ j =
          (∑ i₂ : Fin m, cellInd L i₁ j * cellInd L i₂ j) - cellInd L i₁ j * cellInd L i₁ j :=
        fun i₁ => Finset.sum_erase_eq_sub (Finset.mem_univ i₁)
      simp_rw [hi, hcell_sq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      unfold colSumL; rw [← sq]
    simp_rw [hj, Finset.sum_sub_distrib, sum_colSumL_eq_card]
  rw [hpart1, hpart2]; omega

/-- Second-moment integer identity for `hitCount L σ` when `2 ≤ m`. -/
theorem pred_mul_sum_hitCount_sq_eq {m : Nat} (hm : 2 ≤ m) (L : Finset (Fin m × Fin m)) :
    let z0 : Fin m := ⟨0, by omega⟩
    let N1 : Int := permFixOneCard m z0 z0
    ((m - 1 : Nat) : Int) * ∑ σ : Equiv.Perm (Fin m), (hitCount L σ : Int) ^ 2 =
      N1 * (((m - 1 : Nat) : Int) * (L.card : Int) +
        ((L.card : Int) ^ 2 - ∑ i : Fin m, rowSumL L i ^ 2 - ∑ j : Fin m, colSumL L j ^ 2 +
          (L.card : Int))) := by
  intro z0 N1
  let z1 : Fin m := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; simp [z0, z1] at this
  let N2 : Int := permFixTwoCard m z0 z1 z0 z1
  have hN2_rel : ((m - 1 : Nat) : Int) * N2 = N1 := by
    dsimp only [N1, N2]; exact_mod_cast pred_mul_permFixTwoCard_eq hz01 hz01
  have hN2_any : ∀ i₁ i₂ j₁ j₂ : Fin m, i₁ ≠ i₂ → j₁ ≠ j₂ →
      (permFixTwoCard m i₁ i₂ j₁ j₂ : Int) = N2 := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hmul1 := pred_mul_permFixTwoCard_eq (m := m) (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂₀ := j₂) hi hj
    have h1 : permFixOneCard m i₁ j₁ = permFixOneCard m z0 z0 := by
      have hm_pos : 0 < m := by omega
      exact Nat.mul_left_cancel hm_pos
        ((mul_permFixOneCard_eq hm_pos i₁ j₁).trans (mul_permFixOneCard_eq hm_pos z0 z0).symm)
    rw [h1] at hmul1
    have hm1 : 0 < m - 1 := by omega
    have hmul0 := pred_mul_permFixTwoCard_eq hz01 hz01
    dsimp only [N2]; exact_mod_cast Nat.mul_left_cancel hm1 (hmul1.trans hmul0.symm)
  have hsq_split : ∀ σ : Equiv.Perm (Fin m), (hitCount L σ : Int) ^ 2 =
      (hitCount L σ : Int) +
      ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) := by
    intro σ
    rw [hitCount_cast_eq_sum, sq]
    have hcell_sq : ∀ i : Fin m, cellInd L i (σ i) * cellInd L i (σ i) = cellInd L i (σ i) := by
      intro i; unfold cellInd; split_ifs <;> simp
    have hi : ∀ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁, cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) =
        (∑ i₂ : Fin m, cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂)) - cellInd L i₁ (σ i₁) := by
      intro i₁; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₁), hcell_sq]
    simp_rw [hi, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; omega
  simp_rw [hsq_split, Finset.sum_add_distrib]
  have hsum1 : ∑ σ : Equiv.Perm (Fin m), (hitCount L σ : Int) = N1 * (L.card : Int) :=
    sum_hitCount_eq (by omega) L
  have hsum2 : ∑ σ : Equiv.Perm (Fin m), ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
        cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) =
      N2 * ((L.card : Int) ^ 2 - ∑ i : Fin m, rowSumL L i ^ 2 -
        ∑ j : Fin m, colSumL L j ^ 2 + (L.card : Int)) := by
    rw [Finset.sum_comm]
    have hswap : ∀ i₁ : Fin m,
        ∑ σ : Equiv.Perm (Fin m), ∑ i₂ ∈ Finset.univ.erase i₁, cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) =
          ∑ i₂ ∈ Finset.univ.erase i₁, ∑ σ : Equiv.Perm (Fin m), cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hpair : ∀ i₁ : Fin m, ∀ i₂ ∈ Finset.univ.erase i₁,
        ∑ σ : Equiv.Perm (Fin m), cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) =
          N2 * ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ := by
      intro i₁ i₂ hi₂
      have hine : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
      rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin m) => (σ i₁, σ i₂))
        (fun σ => cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂))]
      let D : Finset (Fin m × Fin m) :=
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m => p.1 ≠ p.2
      have himg : D ⊆ (Finset.univ : Finset (Fin m × Fin m)) := Finset.subset_univ D
      have hzero : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin m)), p ∉ D →
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => (σ i₁, σ i₂) = p),
            cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) = 0 := by
        intro p _ hnot
        have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => (σ i₁, σ i₂) = p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _ h
          apply hnot
          simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
          rw [← h]
          exact σ.injective.ne hine
        rw [hemp, Finset.sum_empty]
      rw [← Finset.sum_subset himg hzero]
      have hinner_eq : ∀ p ∈ D,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => (σ i₁, σ i₂) = p),
            cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) = N2 * (cellInd L i₁ p.1 * cellInd L i₂ p.2) := by
        intro ⟨j₁, j₂⟩ hp
        simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp
        have hfilt_eq : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => (σ i₁, σ i₂) = (j₁, j₂)) =
            Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁ ∧ σ i₂ = j₂) := by
          ext σ; simp [Prod.ext_iff]
        rw [hfilt_eq]
        calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁ ∧ σ i₂ = j₂),
              cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂)
            = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i₁ = j₁ ∧ σ i₂ = j₂),
              cellInd L i₁ j₁ * cellInd L i₂ j₂ :=
              Finset.sum_congr rfl fun σ hσ => by
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2; rw [h1, h2]
          _ = (permFixTwoCard m i₁ i₂ j₁ j₂ : Int) * (cellInd L i₁ j₁ * cellInd L i₂ j₂) := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
          _ = N2 * (cellInd L i₁ j₁ * cellInd L i₂ j₂) := by rw [hN2_any i₁ i₂ j₁ j₂ hine hp]
      rw [Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum]
      congr 1
      simp only [D, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      have her : Finset.univ.filter (fun j₂ : Fin m => j₁ ≠ j₂) = Finset.univ.erase j₁ := by
        ext j₂; simp [ne_comm]
      rw [← Finset.sum_filter, her]
    have hcongr : ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ σ : Equiv.Perm (Fin m), cellInd L i₁ (σ i₁) * cellInd L i₂ (σ i₂) =
        ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
          N2 * ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ :=
      Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ hi₂ => hpair i₁ i₂ hi₂
    have hpull1 : ∀ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
        N2 * ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ =
        N2 * ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ :=
      fun _ => (Finset.mul_sum _ _ _).symm
    have hpull2 : ∑ i₁ : Fin m, N2 * ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ =
        N2 * ∑ i₁ : Fin m, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.erase j₁, cellInd L i₁ j₁ * cellInd L i₂ j₂ :=
      (Finset.mul_sum _ _ _).symm
    rw [hcongr]
    simp_rw [hpull1]
    rw [hpull2, offdiag_cell_sum L]
  rw [hsum1, hsum2, mul_add, ← mul_assoc ((m - 1 : Nat) : Int) N1,
    mul_comm ((m - 1 : Nat) : Int) N1, mul_assoc N1,
    ← mul_assoc ((m - 1 : Nat) : Int) N2, hN2_rel, ← mul_add]

/-- **Pure-`ℕ`/`ℤ` Integer Chebyshev Variance Bound (`0-Real`, `0-Prob`, `0-BB`):**
For any `2 ≤ m` and any cell set `L : Finset (Fin m × Fin m)` of cardinality `K = L.card`,
`(m - 1) * ∑ σ, (m * X(σ) - K)^2 ≤ m! * K * (m^2 - K)`. -/
theorem chebyshev_hitCount_bound {m : Nat} (hm : 2 ≤ m) (L : Finset (Fin m × Fin m)) :
    ((m - 1 : Nat) : Int) * ∑ σ : Equiv.Perm (Fin m), ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2 ≤
      (Fintype.card (Equiv.Perm (Fin m)) : Int) * (L.card : Int) * ((m : Int) ^ 2 - (L.card : Int)) := by
  let z0 : Fin m := ⟨0, by omega⟩
  let N1 : Int := permFixOneCard m z0 z0
  let P : Int := Fintype.card (Equiv.Perm (Fin m))
  have hP : (m : Int) * N1 = P := by
    dsimp only [N1, P]; exact_mod_cast mul_permFixOneCard_eq (by omega) z0 z0
  have hS1 : ∑ σ : Equiv.Perm (Fin m), (hitCount L σ : Int) = N1 * (L.card : Int) :=
    sum_hitCount_eq (by omega) L
  have hS2 := pred_mul_sum_hitCount_sq_eq hm L
  dsimp only at hS2
  have hexp : ∀ σ : Equiv.Perm (Fin m), ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2 =
      (m : Int) ^ 2 * (hitCount L σ : Int) ^ 2 - 2 * (m : Int) * (L.card : Int) * (hitCount L σ : Int) +
        (L.card : Int) ^ 2 := by
    intro σ
    simp only [sq]
    rw [sub_mul, mul_sub, mul_sub, mul_comm (L.card : Int) ((m : Int) * (hitCount L σ : Int)),
      two_mul, add_mul, add_mul, mul_assoc]
    simp only [mul_assoc, mul_left_comm]
    rw [mul_comm (hitCount L σ : Int) (L.card : Int)]
    omega
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_add, mul_sub]
  have hm_sq : ((m - 1 : Nat) : Int) * ((m : Int) ^ 2 * ∑ σ, (hitCount L σ : Int) ^ 2) =
      (m : Int) ^ 2 * (((m - 1 : Nat) : Int) * ∑ σ, (hitCount L σ : Int) ^ 2) := by
    rw [← mul_assoc, mul_comm ((m - 1 : Nat) : Int) ((m : Int) ^ 2), mul_assoc]
  rw [hm_sq, hS2, hS1]
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  have hcs_r : (L.card : Int) ^ 2 ≤ (m : Int) * ∑ i : Fin m, rowSumL L i ^ 2 := by
    have h := finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) (rowSumL L)
    rw [Finset.card_univ, Fintype.card_fin, sum_rowSumL_eq_card] at h; exact h
  have hcs_c : (L.card : Int) ^ 2 ≤ (m : Int) * ∑ j : Fin m, colSumL L j ^ 2 := by
    have h := finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) (colSumL L)
    rw [Finset.card_univ, Fintype.card_fin, sum_colSumL_eq_card] at h; exact h
  have hN1_nn : (0 : Int) ≤ N1 := Int.natCast_nonneg _
  have hm_nn : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg _
  have hbound : 2 * (L.card : Int) ^ 2 ≤
      (m : Int) * (∑ i : Fin m, rowSumL L i ^ 2 + ∑ j : Fin m, colSumL L j ^ 2) := by
    have hadd := add_le_add hcs_r hcs_c
    rw [mul_add]; omega
  set K : Int := (L.card : Int)
  set S : Int := ∑ i : Fin m, rowSumL L i ^ 2 + ∑ j : Fin m, colSumL L j ^ 2
  set M : Int := (m : Int)
  have hS_step : M * (M * S) ≥ M * (2 * K ^ 2) := Int.mul_le_mul_of_nonneg_left hbound hm_nn
  have hS_sq : 2 * (M * (K * K)) ≤ M * M * S := by
    have : M * (2 * K ^ 2) = 2 * (M * (K * K)) := by
      simp only [sq, mul_left_comm]
    have hms : M * (M * S) = M * M * S := (mul_assoc M M S).symm
    omega
  have hlhs_eq : M ^ 2 * (N1 * (((m - 1 : Nat) : Int) * K + (K ^ 2 - S + K))) -
      ((m - 1 : Nat) : Int) * (2 * M * K * (N1 * K)) +
      ((m - 1 : Nat) : Int) * (P * K ^ 2) =
      N1 * (M * M * M * K + M * (K * K) - M * M * S) := by
    have hm1' : ((m - 1 : Nat) : Int) = M - 1 := hm1
    have hP' : M * N1 = P := hP
    rw [hm1', ← hP']
    have hsub1 : (M - 1) * K + (K ^ 2 - S + K) = M * K + K ^ 2 - S := by
      rw [sub_mul, one_mul]; omega
    calc M ^ 2 * (N1 * ((M - 1) * K + (K ^ 2 - S + K))) -
          (M - 1) * (2 * M * K * (N1 * K)) +
          (M - 1) * ((M * N1) * K ^ 2)
        = N1 * (M ^ 2 * (M * K + K ^ 2 - S) - (M - 1) * (2 * M * K * K) + (M - 1) * (M * K ^ 2)) := by
            rw [hsub1]
            have ha1 : M ^ 2 * (N1 * (M * K + K ^ 2 - S)) = N1 * (M ^ 2 * (M * K + K ^ 2 - S)) :=
              mul_left_comm _ _ _
            have ha2 : (M - 1) * (2 * M * K * (N1 * K)) = N1 * ((M - 1) * (2 * M * K * K)) := by
              have : 2 * M * K * (N1 * K) = N1 * (2 * M * K * K) := by simp only [mul_assoc, mul_left_comm]
              rw [this, mul_left_comm]
            have ha3 : (M - 1) * ((M * N1) * K ^ 2) = N1 * ((M - 1) * (M * K ^ 2)) := by
              have : M * N1 * K ^ 2 = N1 * (M * K ^ 2) := by rw [mul_comm M N1, mul_assoc]
              rw [this, mul_left_comm]
            rw [ha1, ha2, ha3, ← mul_sub, ← mul_add]
      _ = N1 * (M * M * M * K + M * (K * K) - M * M * S) := by
            congr 1
            simp only [sq]
            rw [mul_sub, mul_add, sub_mul, one_mul, sub_mul, one_mul]
            simp only [mul_assoc]
            rw [mul_left_comm M 2 (M * (K * K))]
            omega
  have hrhs_le : N1 * (M * M * M * K + M * (K * K) - M * M * S) ≤
      P * K * (M ^ 2 - K) := by
    have hpoly : M * M * M * K + M * (K * K) - M * M * S ≤ M * K * (M ^ 2 - K) := by
      have : M * K * (M ^ 2 - K) = M * M * M * K - M * (K * K) := by
        simp only [sq]; rw [mul_sub]; simp only [mul_assoc, mul_left_comm]; rw [mul_comm K M]
      omega
    have h1 := Int.mul_le_mul_of_nonneg_left hpoly hN1_nn
    have h2 : N1 * (M * K * (M ^ 2 - K)) = P * K * (M ^ 2 - K) := by
      have hP' : M * N1 = P := hP
      rw [← hP']; simp only [mul_assoc, mul_left_comm]
    exact h2 ▸ h1
  have hs_split : (K ^ 2 - ∑ i : Fin m, rowSumL L i ^ 2 - ∑ j : Fin m, colSumL L j ^ 2 + K) =
      K ^ 2 - S + K := by dsimp [S]; omega
  rw [hs_split]
  exact hlhs_eq.symm ▸ hrhs_le

/-! ## Section 4: Fooling Set, Fiber Bound & `Theorem 6` (`2 ^ (m / 3) ≤ G.size`) -/

/-- Grid cell subset `L ⊆ Fin m × Fin m` corresponding to the first `k` variables under `π`. -/
def permCut {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m => gridEquiv m p ∈ leftVars π k

/-- Exact cardinality `(permCut π k).card = k` when `k ≤ m * m`. -/
theorem permCut_card {m : Nat} (π : Equiv.Perm (Fin (m * m))) {k : Nat} (hk : k ≤ m * m) :
    (permCut π k).card = k := by
  have hcard : (permCut π k).card = (leftVars π k).card := by
    unfold permCut
    refine Finset.card_bij (fun p _ => gridEquiv m p) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ heq; exact (gridEquiv m).injective heq
    · intro v hv
      refine ⟨(gridEquiv m).symm v, ?_, (gridEquiv m).apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (gridEquiv m).apply_symm_apply]
      exact hv
  rw [hcard, card_leftVars π hk]

/-- Row indices `i` whose permutation 1-entry `(i, σ i)` falls in `permCut π k`. -/
def permRowL {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => (i, σ i) ∈ permCut π k

/-- Column indices `j` whose permutation 1-entry `(σ⁻¹ j, j)` falls in `permCut π k`. -/
def permColL {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  (permRowL π k σ).image σ

/-- `(permRowL π k σ).card` equals `hitCount (permCut π k) σ`. -/
@[simp] theorem permRowL_card {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat)
    (σ : Equiv.Perm (Fin m)) :
    (permRowL π k σ).card = hitCount (permCut π k) σ := rfl

/-- `(permColL π k σ).card` equals `(permRowL π k σ).card`. -/
@[simp] theorem permColL_card {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat)
    (σ : Equiv.Perm (Fin m)) :
    (permColL π k σ).card = (permRowL π k σ).card :=
  Finset.card_image_of_injective _ σ.injective

/-- Prefix assignment `Fin k → Bool` agreeing with `permAssign m σ` on `leftVars π k`. -/
def permPref {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat) (hk : k ≤ m * m)
    (σ : Equiv.Perm (Fin m)) : Fin k → Bool :=
  fun idx => permAssign m σ (π ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hk⟩)

private theorem patchPrefix_permPref_self {m : Nat} (π : Equiv.Perm (Fin (m * m))) {k : Nat}
    (hk : k ≤ m * m) (σ : Equiv.Perm (Fin m)) :
    patchPrefix π k (permPref π k hk σ) (permAssign m σ) = permAssign m σ := by
  funext v
  unfold patchPrefix
  split_ifs with hv
  · unfold permPref
    have heq : (⟨(π.symm v).val, Nat.lt_of_lt_of_le hv hk⟩ : Fin (m * m)) = π.symm v :=
      Fin.ext rfl
    rw [heq, π.apply_symm_apply]
  · rfl

private theorem patchPrefix_permPref_mem {m : Nat} (π : Equiv.Perm (Fin (m * m))) {k : Nat}
    (hk : k ≤ m * m) (σ : Equiv.Perm (Fin m)) (x : Fin (m * m) → Bool)
    {v : Fin (m * m)} (hv : v ∈ leftVars π k) :
    patchPrefix π k (permPref π k hk σ) x v = permAssign m σ v := by
  have hlt : (π.symm v).val < k := by
    simpa [leftVars] using hv
  unfold patchPrefix
  simp only [hlt, ↓reduceDIte]
  unfold permPref
  have heq : (⟨(π.symm v).val, Nat.lt_of_lt_of_le hlt hk⟩ : Fin (m * m)) = π.symm v :=
    Fin.ext rfl
  rw [heq, π.apply_symm_apply]

private theorem patchPrefix_permPref_not_mem {m : Nat} (π : Equiv.Perm (Fin (m * m))) {k : Nat}
    (hk : k ≤ m * m) (σ : Equiv.Perm (Fin m)) (x : Fin (m * m) → Bool)
    {v : Fin (m * m)} (hv : v ∉ leftVars π k) :
    patchPrefix π k (permPref π k hk σ) x v = x v := by
  have hge : ¬ (π.symm v).val < k := by
    simpa [leftVars] using hv
  unfold patchPrefix
  simp only [hge, ↓reduceDIte]

private theorem cofactor_eq_witness {m k : Nat} {π : Equiv.Perm (Fin (m * m))}
    {G : OBDD (m * m)} (heval : ∀ x, evalOBDD G x = evalPermMat m x) (hk : k ≤ m * m)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (hcof : cofactor π (evalOBDD G) k (permPref π k hk σ₁) =
      cofactor π (evalOBDD G) k (permPref π k hk σ₂)) :
    ∃ τ : Equiv.Perm (Fin m),
      (∀ i ∈ permRowL π k σ₂, τ i = σ₂ i) ∧
      (∀ i, i ∉ permRowL π k σ₁ → τ i = σ₁ i) := by
  let y₁ := permAssign m σ₁
  let z₁ := patchPrefix π k (permPref π k hk σ₂) y₁
  have hz1 : evalPermMat m z₁ = true := by
    have h1 := congrFun hcof y₁
    unfold cofactor at h1
    rw [heval, heval] at h1
    change evalPermMat m (patchPrefix π k (permPref π k hk σ₁) (permAssign m σ₁)) =
      evalPermMat m z₁ at h1
    rw [patchPrefix_permPref_self, evalPermMat_permAssign] at h1
    exact h1.symm
  obtain ⟨τ, hτ⟩ := (evalPermMat_eq_true_iff m z₁).mp hz1
  refine ⟨τ, ?_, ?_⟩
  · intro i hi
    have hcut : gridEquiv m (i, σ₂ i) ∈ leftVars π k := by
      have hm := (Finset.mem_filter.mp hi).2
      exact (Finset.mem_filter.mp hm).2
    have hz_true : z₁ (gridEquiv m (i, σ₂ i)) = true := by
      dsimp [z₁]
      rw [patchPrefix_permPref_mem π hk σ₂ y₁ hcut, permAssign_grid]; simp
    rw [hτ i (σ₂ i), decide_eq_true_eq] at hz_true
    exact hz_true
  · intro i hi
    have hncut : gridEquiv m (i, σ₁ i) ∉ leftVars π k := by
      intro hmem
      apply hi
      simp only [permRowL, Finset.mem_filter, Finset.mem_univ, true_and, permCut]
      exact hmem
    have hz_true : z₁ (gridEquiv m (i, σ₁ i)) = true := by
      dsimp [z₁]
      rw [patchPrefix_permPref_not_mem π hk σ₂ y₁ hncut]
      dsimp [y₁]; rw [permAssign_grid]; simp
    rw [hτ i (σ₁ i), decide_eq_true_eq] at hz_true
    exact hz_true

private theorem cofactor_eq_implies_row_sub {m k : Nat} {π : Equiv.Perm (Fin (m * m))}
    {G : OBDD (m * m)} (heval : ∀ x, evalOBDD G x = evalPermMat m x) (hk : k ≤ m * m)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (hcof : cofactor π (evalOBDD G) k (permPref π k hk σ₁) =
      cofactor π (evalOBDD G) k (permPref π k hk σ₂)) :
    permRowL π k σ₂ ⊆ permRowL π k σ₁ := by
  obtain ⟨τ, hτ_in, hτ_out⟩ := cofactor_eq_witness heval hk hcof
  intro i hi2
  by_contra hi1
  have h1 := hτ_out i hi1
  have h2 := hτ_in i hi2
  have heq : σ₁ i = σ₂ i := h1.symm.trans h2
  have hm := (Finset.mem_filter.mp hi2).2
  apply hi1
  simp only [permRowL, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq]; exact hm

private theorem cofactor_eq_implies_col_sub {m k : Nat} {π : Equiv.Perm (Fin (m * m))}
    {G : OBDD (m * m)} (heval : ∀ x, evalOBDD G x = evalPermMat m x) (hk : k ≤ m * m)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (hcof : cofactor π (evalOBDD G) k (permPref π k hk σ₁) =
      cofactor π (evalOBDD G) k (permPref π k hk σ₂))
    (hrow : permRowL π k σ₁ = permRowL π k σ₂) :
    permColL π k σ₁ ⊆ permColL π k σ₂ := by
  obtain ⟨τ, hτ_in, hτ_out⟩ := cofactor_eq_witness heval hk hcof
  intro j hj1
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hj1
  by_contra hj2
  let i' := τ.symm (σ₁ i₀)
  have hτi' : τ i' = σ₁ i₀ := τ.apply_symm_apply (σ₁ i₀)
  by_cases hi' : i' ∈ permRowL π k σ₂
  · have h2 : τ i' = σ₂ i' := hτ_in i' hi'
    apply hj2
    exact Finset.mem_image.mpr ⟨i', hi', h2.symm.trans hτi'⟩
  · have hi'1 : i' ∉ permRowL π k σ₁ := by rwa [hrow]
    have h1 : τ i' = σ₁ i' := hτ_out i' hi'1
    have hi_eq : i' = i₀ := σ₁.injective (h1.symm.trans hτi')
    exact hi' (hrow ▸ (hi_eq ▸ hi₀))

/-- **Cofactor Fooling-Set Invariant (`Nakamura et al. 2024, Theorem 6`):**
If two permutations `σ₁, σ₂` yield the same `k`-prefix cofactor of `evalOBDD G = evalPermMat m`,
then their cut row sets AND cut column sets coincide: `permRowL σ₁ = permRowL σ₂` and
`permColL σ₁ = permColL σ₂`. -/
theorem cofactor_eq_implies_rowCol_eq {m k : Nat} {π : Equiv.Perm (Fin (m * m))}
    {G : OBDD (m * m)} (heval : ∀ x, evalOBDD G x = evalPermMat m x) (hk : k ≤ m * m)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (hcof : cofactor π (evalOBDD G) k (permPref π k hk σ₁) =
      cofactor π (evalOBDD G) k (permPref π k hk σ₂)) :
    permRowL π k σ₁ = permRowL π k σ₂ ∧
    permColL π k σ₁ = permColL π k σ₂ := by
  have hrow : permRowL π k σ₁ = permRowL π k σ₂ :=
    Finset.Subset.antisymm (cofactor_eq_implies_row_sub heval hk hcof.symm)
      (cofactor_eq_implies_row_sub heval hk hcof)
  have hcol12 := cofactor_eq_implies_col_sub heval hk hcof hrow
  have hcol21 := cofactor_eq_implies_col_sub heval hk hcof.symm hrow.symm
  exact ⟨hrow, Finset.Subset.antisymm hcol12 hcol21⟩

/-- Fiber cardinality upper bound: at most `R₀.card ! * (m - R₀.card)!` permutations have
`(permRowL π k σ, permColL π k σ) = (R₀, C₀)`. -/
theorem perm_fiber_card_le {m : Nat} (π : Equiv.Perm (Fin (m * m))) (k : Nat)
    (R₀ C₀ : Finset (Fin m)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
      permRowL π k σ = R₀ ∧ permColL π k σ = C₀).card ≤
      R₀.card.factorial * (m - R₀.card).factorial := by
  let F := Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    permRowL π k σ = R₀ ∧ permColL π k σ = C₀
  by_cases hne : F.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    obtain ⟨hR₀, hC₀⟩ := (Finset.mem_filter.mp hσ₀).2
    have hcard_eq : R₀.card = C₀.card := by
      rw [← hR₀, ← hC₀, permColL_card]
    let A := {i : Fin m // i ∈ R₀}
    let B := {j : Fin m // j ∈ C₀}
    let A' := {i : Fin m // i ∉ R₀}
    let B' := {j : Fin m // j ∉ C₀}
    have hcardA : Fintype.card A = R₀.card := Fintype.card_coe R₀
    have hcardB : Fintype.card B = C₀.card := Fintype.card_coe C₀
    have hcardA' : Fintype.card A' = m - R₀.card := by
      have h : Fintype.card A' = (Finset.univ \ R₀).card := by
        dsimp [A']
        rw [Fintype.card_subtype]
        congr 1; ext i; simp [Finset.mem_sdiff]
      rw [h, Finset.card_sdiff]
      simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hcardB' : Fintype.card B' = m - C₀.card := by
      have h : Fintype.card B' = (Finset.univ \ C₀).card := by
        dsimp [B']
        rw [Fintype.card_subtype]
        congr 1; ext j; simp [Finset.mem_sdiff]
      rw [h, Finset.card_sdiff]
      simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let eAB : A ≃ B := Fintype.equivOfCardEq (by rw [hcardA, hcardB, hcard_eq])
    let eA'B' : A' ≃ B' := Fintype.equivOfCardEq (by rw [hcardA', hcardB', hcard_eq])
    let mapFn : {σ : Equiv.Perm (Fin m) // permRowL π k σ = R₀ ∧ permColL π k σ = C₀} →
        (A ≃ B) × (A' ≃ B') := fun ⟨σ, hR, hC⟩ =>
      ({ toFun := fun ⟨i, hi⟩ => ⟨σ i, by
            rw [← hC]; exact Finset.mem_image_of_mem σ (hR ▸ hi)⟩
         invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
            rw [← hC] at hj
            obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
            rw [← hij, σ.symm_apply_apply]; exact hR ▸ hi⟩
         left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
         right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) },
       { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun hc => by
            rw [← hC] at hc
            obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hc
            exact hi (hR ▸ (σ.injective heq ▸ hi'))⟩
         invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, fun hr => by
            apply hj; rw [← hC]
            exact Finset.mem_image.mpr ⟨σ.symm j, hR ▸ hr, σ.apply_symm_apply j⟩⟩
         left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
         right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) })
    have hinj : Function.Injective mapFn := by
      intro ⟨σ₁, hR₁, hC₁⟩ ⟨σ₂, hR₂, hC₂⟩ heq
      have hpair := Prod.ext_iff.mp heq
      apply Subtype.ext; ext i
      by_cases hi : i ∈ R₀
      · have h1 := congrArg (fun e : A ≃ B => (e ⟨i, hi⟩).1) hpair.1
        exact congrArg Fin.val h1
      · have h2 := congrArg (fun e : A' ≃ B' => (e ⟨i, hi⟩).1) hpair.2
        exact congrArg Fin.val h2
    have hcard_sub : F.card =
        Fintype.card {σ : Equiv.Perm (Fin m) // permRowL π k σ = R₀ ∧ permColL π k σ = C₀} := by
      dsimp [F]; rw [Fintype.card_subtype]
    rw [hcard_sub]
    calc Fintype.card {σ : Equiv.Perm (Fin m) // permRowL π k σ = R₀ ∧ permColL π k σ = C₀}
        ≤ Fintype.card ((A ≃ B) × (A' ≃ B')) := Fintype.card_le_of_injective mapFn hinj
      _ = Fintype.card (A ≃ B) * Fintype.card (A' ≃ B') := Fintype.card_prod _ _
      _ = (Fintype.card A).factorial * (Fintype.card A').factorial := by
          rw [Fintype.card_equiv eAB, Fintype.card_equiv eA'B']
      _ = R₀.card.factorial * (m - R₀.card).factorial := by rw [hcardA, hcardA']
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change F.card ≤ _
    rw [hne]; exact Nat.zero_le _

private theorem choose_le_of_le_half_shift :
    ∀ d a t m : Nat, t = a + d → t ≤ m / 2 → m.choose a ≤ m.choose t
  | 0, a, t, m, ht, _ => by subst ht; exact le_rfl
  | d + 1, a, t, m, ht, hhalf => by
    have ih := choose_le_of_le_half_shift d a (a + d) m rfl (by omega)
    have hstep : m.choose (a + d) ≤ m.choose (a + d + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    have hEq : a + d + 1 = t := by omega
    exact hEq ▸ Nat.le_trans ih hstep

private theorem choose_ge_endpoint {a t m : Nat} (hat : a ≤ t) (htu : t ≤ m - a) :
    m.choose a ≤ m.choose t := by
  by_cases hhalf : t ≤ m / 2
  · exact choose_le_of_le_half_shift (t - a) a t m (by omega) hhalf
  · have hsym : m - t ≤ m / 2 := by omega
    have has : a ≤ m - t := by omega
    have hle := choose_le_of_le_half_shift (m - t - a) a (m - t) m (by omega) hsym
    rwa [Nat.choose_symm (by omega : t ≤ m)] at hle

private theorem four_pow_le_choose_4t : ∀ t : Nat, 4 ^ t ≤ (4 * t).choose t
  | 0 => by decide
  | t + 1 => by
    have ih := four_pow_le_choose_4t t
    have hpos : 0 < (t + 1).factorial * (3 * t + 3).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hL : (4 * (t + 1)).choose (t + 1) * ((t + 1).factorial * (3 * t + 3).factorial) =
        (4 * t + 4).factorial := by
      have heq1 : 4 * (t + 1) = 4 * t + 4 := by omega
      have heq2 : 4 * t + 4 - (t + 1) = 3 * t + 3 := by omega
      rw [heq1, ← mul_assoc, ← heq2]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hR : 4 ^ (t + 1) * ((t + 1).factorial * (3 * t + 3).factorial) ≤
        (4 * t + 4).factorial := by
      have hsub : (4 * t).choose t * (t.factorial * (3 * t).factorial) = (4 * t).factorial := by
        have h1 : 4 * t - t = 3 * t := by omega
        rw [← mul_assoc, ← h1]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      have hfac1 : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
      have hfac2 : (3 * t + 3).factorial =
          (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * (3 * t).factorial := by
        rw [Nat.factorial_succ (3 * t + 2), Nat.factorial_succ (3 * t + 1),
          Nat.factorial_succ (3 * t)]
        simp only [mul_assoc]
      have hfac4 : (4 * t + 4).factorial =
          (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) * (4 * t).factorial := by
        rw [Nat.factorial_succ (4 * t + 3), Nat.factorial_succ (4 * t + 2),
          Nat.factorial_succ (4 * t + 1), Nat.factorial_succ (4 * t)]
        simp only [mul_assoc]
      have hcoeff : 4 * (t + 1) * ((3 * t + 3) * (3 * t + 2) * (3 * t + 1)) ≤
          (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) := by
        have c1 : 4 * (t + 1) ≤ 4 * t + 4 := by omega
        have c2 : 3 * t + 3 ≤ 4 * t + 3 := by omega
        have c3 : 3 * t + 2 ≤ 4 * t + 2 := by omega
        have c4 : 3 * t + 1 ≤ 4 * t + 1 := by omega
        calc 4 * (t + 1) * ((3 * t + 3) * (3 * t + 2) * (3 * t + 1))
            = (4 * (t + 1)) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1) := by
                simp only [mul_assoc]
          _ ≤ (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c1 c2) c3) c4
      calc 4 ^ (t + 1) * ((t + 1).factorial * (3 * t + 3).factorial)
          = (4 * (t + 1)) * ((3 * t + 3) * (3 * t + 2) * (3 * t + 1)) *
              (4 ^ t * (t.factorial * (3 * t).factorial)) := by
              rw [Nat.pow_succ, mul_comm (4 ^ t) 4, hfac1, hfac2]
              simp only [mul_assoc, mul_left_comm]
        _ ≤ ((4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1)) *
              ((4 * t).choose t * (t.factorial * (3 * t).factorial)) :=
              Nat.mul_le_mul hcoeff (Nat.mul_le_mul_right _ ih)
        _ = (4 * t + 4).factorial := by rw [hsub, hfac4]
    rw [hL]; exact hR

private theorem four_pow_le_choose {t m : Nat} (ht : 4 * t ≤ m) :
    4 ^ t ≤ m.choose t :=
  Nat.le_trans (four_pow_le_choose_4t t) (Nat.choose_le_choose t ht)

private theorem sq_ge_of_abs_ge {a b : Int} (hb : 0 ≤ b) (h : b ≤ a ∨ b ≤ -a) :
    b ^ 2 ≤ a ^ 2 := by
  have hd : 0 ≤ a ^ 2 - b ^ 2 := by
    rcases h with h1 | h2
    · have hid : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by
        simp only [sq]; rw [sub_mul, mul_add, mul_add, mul_comm b a]; omega
      rw [hid]; exact Int.mul_nonneg (by omega) (by omega)
    · have hid : a ^ 2 - b ^ 2 = (-a - b) * (-a + b) := by
        simp only [sq, sub_mul, mul_add, neg_mul, mul_neg, mul_comm b a]
        omega
      rw [hid]; exact Int.mul_nonneg (by omega) (by omega)
  omega

private theorem prod_4_le_sq_sum {a b : Int} :
    4 * (a * b) ≤ (a + b) ^ 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have hid : (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 := by
    simp only [sq]
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, mul_comm b a,
      show (4 : Int) = 1 + 1 + 1 + 1 from rfl, add_mul, add_mul, add_mul, one_mul]
    omega
  omega

private theorem chebyshev_margin_ge {m : Nat} (hm : 6 ≤ m) :
    let t_lo := if m ≤ 8 then 1 else m / 4
    let B : Int := (m : Int) ^ 2 - 2 * (m : Int) * ((t_lo : Int) - 1) - 1
    4 * (m : Int) ^ 4 ≤ ((m : Int) - 1) * B ^ 2 := by
  intro t_lo B
  by_cases h16 : m ≤ 16
  · have hcases : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨
        m = 14 ∨ m = 15 ∨ m = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · have hm17 : 17 ≤ m := by omega
    have hno8 : ¬ m ≤ 8 := by omega
    have ht_eq : t_lo = m / 4 := by dsimp [t_lo]; simp [hno8]
    have h4t : 4 * (t_lo : Int) ≤ (m : Int) := by
      have : 4 * (m / 4) ≤ m := by omega
      exact_mod_cast (ht_eq ▸ this)
    have h2B : (m : Int) ^ 2 ≤ 2 * B := by
      have h4m : 4 * (m : Int) * (t_lo : Int) ≤ (m : Int) ^ 2 := by
        calc 4 * (m : Int) * (t_lo : Int) = (m : Int) * (4 * (t_lo : Int)) := by
              rw [mul_comm 4 (m : Int), mul_assoc]
          _ ≤ (m : Int) * (m : Int) := Int.mul_le_mul_of_nonneg_left h4t (Int.natCast_nonneg m)
          _ = (m : Int) ^ 2 := (sq _).symm
      dsimp [B]
      have h2t : 2 * (2 * (m : Int) * ((t_lo : Int) - 1)) =
          4 * (m : Int) * (t_lo : Int) - 4 * (m : Int) := by
        have h22 : 2 * (2 * (m : Int)) = 4 * (m : Int) := by omega
        rw [mul_sub, mul_one, mul_sub, ← mul_assoc, h22]
      rw [mul_sub, mul_sub, h2t]
      omega
    have hm_nn : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
    have hm2_nn : (0 : Int) ≤ (m : Int) ^ 2 := sq_nonneg _
    have hB_sq : (m : Int) ^ 4 ≤ 4 * B ^ 2 := by
      have h1 : ((m : Int) ^ 2) ^ 2 ≤ (2 * B) ^ 2 := by
        rw [sq ((m : Int) ^ 2), sq (2 * B)]
        exact mul_le_mul h2B h2B hm2_nn (by omega)
      have hpow : ((m : Int) ^ 2) ^ 2 = (m : Int) ^ 4 := by
        simp only [sq, mul_assoc]
        calc (m : Int) * ((m : Int) * ((m : Int) * (m : Int)))
            = (m : Int) * ((m : Int) * ((m : Int) * (m : Int))) := rfl
          _ = (m : Int) ^ 4 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      have h2B_sq : (2 * B) ^ 2 = 4 * B ^ 2 := by
        simp only [sq]; rw [mul_assoc, mul_left_comm B 2 B, ← mul_assoc]; omega
      omega
    have hm1_ge : (16 : Int) ≤ (m : Int) - 1 := by omega
    have hm4_nn : (0 : Int) ≤ (m : Int) ^ 4 := pow_nonneg hm_nn 4
    have hm1_nn : (0 : Int) ≤ (m : Int) - 1 := by omega
    have h16_4 : 4 * (4 * (m : Int) ^ 4) ≤ 4 * (((m : Int) - 1) * B ^ 2) :=
      calc 4 * (4 * (m : Int) ^ 4) = 16 * (m : Int) ^ 4 := by omega
        _ ≤ ((m : Int) - 1) * (m : Int) ^ 4 := Int.mul_le_mul_of_nonneg_right hm1_ge hm4_nn
        _ ≤ ((m : Int) - 1) * (4 * B ^ 2) := Int.mul_le_mul_of_nonneg_left hB_sq hm1_nn
        _ = 4 * (((m : Int) - 1) * B ^ 2) := by rw [mul_left_comm]
    omega

private theorem pow2_ge_quad_6_shift :
    ∀ a : Nat, 36 * (16 + a) ^ 2 + 60 * (16 + a) + 27 ≤ 2 ^ (16 + a)
  | 0 => by decide
  | a + 1 => by
    have ih := pow2_ge_quad_6_shift a
    have hstep : 36 * (16 + (a + 1)) ^ 2 + 60 * (16 + (a + 1)) + 27 ≤
        2 * (36 * (16 + a) ^ 2 + 60 * (16 + a) + 27) := by
      have ha16 : 16 ≤ 16 + a := by omega
      have hsq1 : (16 + (a + 1)) ^ 2 = (16 + a) ^ 2 + 2 * (16 + a) + 1 := by
        simp only [sq]
        have heq : 16 + (a + 1) = (16 + a) + 1 := by omega
        rw [heq, add_mul, mul_add, one_mul, mul_one]; omega
      have hquad : 72 * (16 + a) + 96 ≤ 36 * (16 + a) ^ 2 + 60 * (16 + a) + 27 := by
        have h1 : 16 * (16 + a) ≤ (16 + a) * (16 + a) := Nat.mul_le_mul_right _ ha16
        rw [sq]; omega
      rw [hsq1]; omega
    calc 36 * (16 + (a + 1)) ^ 2 + 60 * (16 + (a + 1)) + 27
        ≤ 2 * (36 * (16 + a) ^ 2 + 60 * (16 + a) + 27) := hstep
      _ ≤ 2 * 2 ^ (16 + a) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (16 + (a + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]

private theorem pow2_ge_quad_6 (a : Nat) (ha : 16 ≤ a) :
    36 * a ^ 2 + 60 * a + 27 ≤ 2 ^ a := by
  have h := pow2_ge_quad_6_shift (a - 16)
  rwa [Nat.add_sub_of_le ha] at h

/-- **Theorem 6 (OBDD Half — Nakamura et al. 2024, Sec. 2.3):**
Under EVERY variable ordering `π : Equiv.Perm (Fin (m * m))`, every well-ordered OBDD computing
`evalPermMat m` has size at least `2 ^ (m / 3)`. -/
theorem nakamura24_theorem6_obdd (m : Nat) (π : Equiv.Perm (Fin (m * m))) (G : OBDD (m * m))
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = evalPermMat m x) :
    2 ^ (m / 3) ≤ G.size := by
  by_cases hm3 : m < 3
  · have hdiv : m / 3 = 0 := by omega
    rw [hdiv, pow_zero]
    exact hwo.size_pos
  · by_cases hm6 : m < 6
    · have hdiv : m / 3 = 1 := by omega
      rw [hdiv, pow_one]
      let k := (m * m) / 2
      have hk : k ≤ m * m := by omega
      have hne : ∃ σ : Equiv.Perm (Fin m),
          cofactor π (evalOBDD G) k (permPref π k hk 1) ≠
            cofactor π (evalOBDD G) k (permPref π k hk σ) := by
        by_contra hall
        push Not at hall
        let R₁ := permRowL π k 1
        let C₁ := permColL π k 1
        have hconst : ∀ σ : Equiv.Perm (Fin m), permRowL π k σ = R₁ ∧ permColL π k σ = C₁ :=
          fun σ => (cofactor_eq_implies_rowCol_eq heval hk (hall σ)).symm.elim
            (fun h2 h1 => ⟨h1.symm, h2.symm⟩)
        have huniv : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
            permRowL π k σ = R₁ ∧ permColL π k σ = C₁) = Finset.univ := by
          ext σ; simp [hconst σ]
        have hfib := perm_fiber_card_le π k R₁ C₁
        rw [huniv, Finset.card_univ] at hfib
        have htle : R₁.card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ R₁
        have hch := Nat.choose_mul_factorial_mul_factorial htle
        have hm_pos : 0 < m := by omega
        by_cases ht0 : R₁.card = 0
        · have hsum : ∑ σ : Equiv.Perm (Fin m), (hitCount (permCut π k) σ : Int) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            have hr : (permRowL π k σ).card = 0 := by rw [(hconst σ).1, ht0]
            exact_mod_cast hr
          have hs := sum_hitCount_eq hm_pos (permCut π k)
          dsimp only at hs
          rw [permCut_card π hk] at hs
          let z0 : Fin m := ⟨0, hm_pos⟩
          have hP := mul_permFixOneCard_eq hm_pos z0 z0
          have hP_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := by
            rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.factorial_pos m
          have hN1_pos : 0 < permFixOneCard m z0 z0 := by
            by_contra h0
            have hz : permFixOneCard m z0 z0 = 0 := by omega
            rw [hz, mul_zero] at hP
            omega
          have hk_pos : 0 < k := by
            have : 9 ≤ m * m := Nat.mul_le_mul (show 3 ≤ m by omega) (show 3 ≤ m by omega)
            omega
          have hpos : (0 : Int) < (permFixOneCard m z0 z0 : Int) * (k : Int) :=
            Int.mul_pos (Int.natCast_pos.mpr hN1_pos) (Int.natCast_pos.mpr hk_pos)
          rw [hsum] at hs
          exact absurd hs.symm hpos.ne'
        · by_cases htm : R₁.card = m
          · have hsum : ∑ σ : Equiv.Perm (Fin m), (hitCount (permCut π k) σ : Int) =
                (Fintype.card (Equiv.Perm (Fin m)) : Int) * (m : Int) := by
              calc ∑ σ : Equiv.Perm (Fin m), (hitCount (permCut π k) σ : Int)
                  = ∑ _σ : Equiv.Perm (Fin m), (m : Int) := by
                      refine Finset.sum_congr rfl fun σ _ => ?_
                      have hr : (permRowL π k σ).card = m := by rw [(hconst σ).1, htm]
                      exact_mod_cast hr
                _ = (Fintype.card (Equiv.Perm (Fin m)) : Int) * (m : Int) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hs := sum_hitCount_eq hm_pos (permCut π k)
            dsimp only at hs
            rw [permCut_card π hk] at hs
            let z0 : Fin m := ⟨0, hm_pos⟩
            have hP := mul_permFixOneCard_eq hm_pos z0 z0
            have hN1_pos : 0 < permFixOneCard m z0 z0 := by
              have hP_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := by
                rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.factorial_pos m
              by_contra h0
              have hz : permFixOneCard m z0 z0 = 0 := by omega
              rw [hz, mul_zero] at hP
              omega
            have hP_eq : (Fintype.card (Equiv.Perm (Fin m)) : Int) = (m : Int) * permFixOneCard m z0 z0 := by
              exact_mod_cast hP.symm
            rw [hsum, hP_eq] at hs
            have hk_lt : (k : Int) < (m : Int) * (m : Int) := by
              have : k < m * m := by
                have : 9 ≤ m * m := Nat.mul_le_mul (show 3 ≤ m by omega) (show 3 ≤ m by omega)
                omega
              exact_mod_cast this
            have hlt : (permFixOneCard m z0 z0 : Int) * (k : Int) <
                (permFixOneCard m z0 z0 : Int) * ((m : Int) * (m : Int)) :=
              Int.mul_lt_mul_of_pos_left hk_lt (Int.natCast_pos.mpr hN1_pos)
            have hrhs : (m : Int) * (permFixOneCard m z0 z0 : Int) * (m : Int) =
                (permFixOneCard m z0 z0 : Int) * ((m : Int) * (m : Int)) := by
              rw [mul_comm (m : Int) (permFixOneCard m z0 z0 : Int), mul_assoc]
            rw [← hs, hrhs] at hlt
            exact lt_irrefl _ hlt
          · have hch_ge : 2 ≤ m.choose R₁.card := by
              have h1 : m.choose 1 ≤ m.choose R₁.card :=
                choose_ge_endpoint (by omega) (by omega)
              rw [Nat.choose_one_right] at h1
              omega
            have hfac_pos : 0 < R₁.card.factorial * (m - R₁.card).factorial :=
              Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            have hlt : R₁.card.factorial * (m - R₁.card).factorial <
                Fintype.card (Equiv.Perm (Fin m)) := by
              calc R₁.card.factorial * (m - R₁.card).factorial
                  < 2 * (R₁.card.factorial * (m - R₁.card).factorial) := by omega
                _ ≤ m.choose R₁.card * (R₁.card.factorial * (m - R₁.card).factorial) :=
                    Nat.mul_le_mul_right _ hch_ge
                _ = Fintype.card (Equiv.Perm (Fin m)) := by
                    rw [Fintype.card_perm, Fintype.card_fin, ← hch, mul_assoc]
            omega
      obtain ⟨σ, hσ⟩ := hne
      have hpref_ne : permPref π k hk 1 ≠ permPref π k hk σ := fun h => hσ (by rw [h])
      let S : Finset (Fin k → Bool) := {permPref π k hk 1, permPref π k hk σ}
      have hcardS : S.card = 2 := Finset.card_pair hpref_ne
      have hfool := obdd_size_ge_fooling_set hwo hk S (fun α hα β hβ hab => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα hβ
        rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
        · exact absurd rfl hab
        · exact hσ
        · exact hσ.symm
        · exact absurd rfl hab)
      omega
    · have hm6' : 6 ≤ m := by omega
      let k := (m * m) / 2
      have hk : k ≤ m * m := by omega
      let L := permCut π k
      have hL : L.card = k := permCut_card π hk
      let t_lo := if m ≤ 8 then 1 else m / 4
      let goodPerms : Finset (Equiv.Perm (Fin m)) :=
        Finset.univ.filter fun σ => t_lo ≤ hitCount L σ ∧ hitCount L σ ≤ m - t_lo
      let badPerms : Finset (Equiv.Perm (Fin m)) :=
        Finset.univ.filter fun σ => hitCount L σ < t_lo ∨ m - t_lo < hitCount L σ
      let P : Nat := Fintype.card (Equiv.Perm (Fin m))
      have hP_pos : 0 < P := by
        dsimp [P]; rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.factorial_pos m
      have hpart : goodPerms.card + badPerms.card = P := by
        have hdisj : Disjoint goodPerms badPerms := by
          rw [Finset.disjoint_left]
          intro σ hg hb
          simp only [goodPerms, badPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hg hb
          omega
        have hunion : goodPerms ∪ badPerms = Finset.univ := by
          ext σ
          simp only [goodPerms, badPerms, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      let B : Int := (m : Int) ^ 2 - 2 * (m : Int) * ((t_lo : Int) - 1) - 1
      have hB_pos : 0 < B := by
        have ht_le : 4 * t_lo ≤ m := by dsimp [t_lo]; split_ifs <;> omega
        have h4m : 4 * (m : Int) * (t_lo : Int) ≤ (m : Int) ^ 2 := by
          calc 4 * (m : Int) * (t_lo : Int) = (m : Int) * (4 * (t_lo : Int)) := by
                rw [mul_comm 4 (m : Int), mul_assoc]
            _ ≤ (m : Int) * (m : Int) := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast ht_le)
                (Int.natCast_nonneg m)
            _ = (m : Int) ^ 2 := (sq _).symm
        have h22 : 2 * (2 * (m : Int)) = 4 * (m : Int) := by omega
        have h2m : 2 * (2 * (m : Int) * (t_lo : Int)) = 4 * (m : Int) * (t_lo : Int) := by
          rw [← mul_assoc, h22]
        have hm2_nn : (0 : Int) ≤ (m : Int) ^ 2 := sq_nonneg _
        have ht_nn : (0 : Int) ≤ 2 * (m : Int) * (t_lo : Int) :=
          Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
        dsimp [B]
        rw [mul_sub, mul_one]
        omega
      have hbad_margin : ∀ σ ∈ badPerms,
          B ^ 2 ≤ 4 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2 := by
        intro σ hσ
        have hσ' : hitCount L σ < t_lo ∨ m - t_lo < hitCount L σ :=
          (Finset.mem_filter.mp hσ).2
        have h2k_ge : (m : Int) ^ 2 - 1 ≤ 2 * (L.card : Int) := by
          have : m * m ≤ 2 * k + 1 := by omega
          have hi : (m : Int) * (m : Int) ≤ 2 * (L.card : Int) + 1 := by
            rw [hL]; exact_mod_cast this
          rw [sq]; omega
        have h2k_le : 2 * (L.card : Int) ≤ (m : Int) ^ 2 := by
          have : 2 * k ≤ m * m := by omega
          rw [hL, sq]; exact_mod_cast this
        have hm_nn : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
        have hB_eq : B = (m : Int) ^ 2 - 2 * ((m : Int) * (t_lo : Int)) + 2 * (m : Int) - 1 := by
          dsimp [B]; rw [mul_sub, mul_one, mul_assoc]; omega
        have hlin : B ≤ 2 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ∨
            B ≤ -(2 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int))) := by
          rcases hσ' with hlt | hgt
          · right
            have hx : (hitCount L σ : Int) ≤ (t_lo : Int) - 1 := by omega
            have hmx := Int.mul_le_mul_of_nonneg_left hx hm_nn
            rw [mul_sub, mul_one] at hmx
            rw [hB_eq]
            omega
          · left
            have hx : (m : Int) - (t_lo : Int) + 1 ≤ (hitCount L σ : Int) := by
              have : m - t_lo + 1 ≤ hitCount L σ := hgt
              have ht_le : t_lo ≤ m := by dsimp [t_lo]; split_ifs <;> omega
              omega
            have hmx := Int.mul_le_mul_of_nonneg_left hx hm_nn
            have hexp : (m : Int) * ((m : Int) - (t_lo : Int) + 1) =
                (m : Int) ^ 2 - ((m : Int) * (t_lo : Int) - (m : Int)) := by
              rw [mul_add, mul_sub, mul_one, sq]; omega
            rw [hexp] at hmx
            rw [hB_eq]
            omega
        have hsq := sq_ge_of_abs_ge (by omega : 0 ≤ B) hlin
        have h4 : (2 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int))) ^ 2 =
            4 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2 := by
          simp only [sq]; rw [mul_assoc, mul_left_comm _ 2, ← mul_assoc]; omega
        exact h4 ▸ hsq
      have hm1_pos : (0 : Int) < ((m - 1 : Nat) : Int) := by omega
      have hbad_sum : (badPerms.card : Int) * (((m - 1 : Nat) : Int) * B ^ 2) ≤
          4 * (((m - 1 : Nat) : Int) * ∑ σ : Equiv.Perm (Fin m),
            ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) := by
        calc (badPerms.card : Int) * (((m - 1 : Nat) : Int) * B ^ 2)
            = ∑ _σ ∈ badPerms, ((m - 1 : Nat) : Int) * B ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ σ ∈ badPerms, ((m - 1 : Nat) : Int) *
                (4 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) :=
              Finset.sum_le_sum fun σ hσ =>
                Int.mul_le_mul_of_nonneg_left (hbad_margin σ hσ) (by omega)
          _ ≤ ∑ σ : Equiv.Perm (Fin m), ((m - 1 : Nat) : Int) *
                (4 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun σ =>
                Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (sq_nonneg _))
          _ = 4 * (((m - 1 : Nat) : Int) * ∑ σ : Equiv.Perm (Fin m),
                ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) := by
              have hswap : ∀ σ : Equiv.Perm (Fin m), ((m - 1 : Nat) : Int) *
                  (4 * ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) =
                  4 * (((m - 1 : Nat) : Int) *
                    ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) :=
                fun σ => mul_left_comm _ _ _
              simp_rw [hswap, ← Finset.mul_sum]
      have hcheb := chebyshev_hitCount_bound (by omega : 2 ≤ m) L
      have h4cheb : 4 * (((m - 1 : Nat) : Int) * ∑ σ : Equiv.Perm (Fin m),
            ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) ≤ (P : Int) * (m : Int) ^ 4 := by
        have h1 : 4 * (((m - 1 : Nat) : Int) * ∑ σ : Equiv.Perm (Fin m),
              ((m : Int) * (hitCount L σ : Int) - (L.card : Int)) ^ 2) ≤
            (P : Int) * (4 * ((L.card : Int) * ((m : Int) ^ 2 - (L.card : Int)))) := by
          have hmul := Int.mul_le_mul_of_nonneg_left hcheb (by omega : (0 : Int) ≤ 4)
          have hl : (P : Int) * (4 * ((L.card : Int) * ((m : Int) ^ 2 - (L.card : Int)))) =
              4 * ((P : Int) * (L.card : Int) * ((m : Int) ^ 2 - (L.card : Int))) := by
            simp only [mul_assoc, mul_left_comm]
          rw [hl]; exact hmul
        have h2 : 4 * ((L.card : Int) * ((m : Int) ^ 2 - (L.card : Int))) ≤ (m : Int) ^ 4 := by
          have hs := prod_4_le_sq_sum (a := (L.card : Int)) (b := (m : Int) ^ 2 - (L.card : Int))
          have hadd : (L.card : Int) + ((m : Int) ^ 2 - (L.card : Int)) = (m : Int) ^ 2 := by omega
          have hp4 : ((m : Int) ^ 2) ^ 2 = (m : Int) ^ 4 := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          rwa [hadd, hp4] at hs
        have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg P)
        exact le_trans h1 h3
      have hmarg := chebyshev_margin_ge hm6'
      dsimp only at hmarg
      have hm1_eq : (m : Int) - 1 = ((m - 1 : Nat) : Int) := by omega
      rw [hm1_eq] at hmarg
      have hbad_bnd : 4 * (badPerms.card : Int) ≤ (P : Int) := by
        have h1 : 4 * (badPerms.card : Int) * (((m - 1 : Nat) : Int) * B ^ 2) ≤
            (P : Int) * (((m - 1 : Nat) : Int) * B ^ 2) := by
          calc 4 * (badPerms.card : Int) * (((m - 1 : Nat) : Int) * B ^ 2)
              = 4 * ((badPerms.card : Int) * (((m - 1 : Nat) : Int) * B ^ 2)) := mul_assoc _ _ _
            _ ≤ 4 * ((P : Int) * (m : Int) ^ 4) :=
                Int.mul_le_mul_of_nonneg_left (le_trans hbad_sum h4cheb) (by omega)
            _ = (P : Int) * (4 * (m : Int) ^ 4) := mul_left_comm _ _ _
            _ ≤ (P : Int) * (((m - 1 : Nat) : Int) * B ^ 2) :=
                Int.mul_le_mul_of_nonneg_left hmarg (Int.natCast_nonneg P)
        have hpos_den : 0 < ((m - 1 : Nat) : Int) * B ^ 2 :=
          Int.mul_pos hm1_pos (sq_pos_of_pos hB_pos)
        exact Int.le_of_mul_le_mul_right h1 hpos_den
      have hbad_nat : 4 * badPerms.card ≤ P := by exact_mod_cast hbad_bnd
      have hgood_nat : 3 * P ≤ 4 * goodPerms.card := by omega
      let goodFibers := goodPerms.image fun σ => (permRowL π k σ, permColL π k σ)
      have hcov : goodPerms ⊆ goodFibers.biUnion fun p =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            permRowL π k σ = p.1 ∧ permColL π k σ = p.2 := by
        intro σ hσ
        refine Finset.mem_biUnion.mpr ⟨(permRowL π k σ, permColL π k σ), ?_, ?_⟩
        · exact Finset.mem_image_of_mem _ hσ
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgood_fib : m.choose t_lo * goodPerms.card ≤ goodFibers.card * P := by
        have hsum_le : goodPerms.card ≤ ∑ p ∈ goodFibers,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              permRowL π k σ = p.1 ∧ permColL π k σ = p.2).card :=
          le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
        calc m.choose t_lo * goodPerms.card
            ≤ m.choose t_lo * ∑ p ∈ goodFibers,
                (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  permRowL π k σ = p.1 ∧ permColL π k σ = p.2).card :=
                Nat.mul_le_mul_left _ hsum_le
          _ = ∑ p ∈ goodFibers, m.choose t_lo *
                (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  permRowL π k σ = p.1 ∧ permColL π k σ = p.2).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ goodFibers, P := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨σp, hσp, heq⟩ := Finset.mem_image.mp hp
              have hcard_p : p.1.card = hitCount L σp := by
                have hp1 : permRowL π k σp = p.1 := (Prod.ext_iff.mp heq).1
                rw [← hp1, permRowL_card]
              have hgp := (Finset.mem_filter.mp hσp).2
              have hlo : t_lo ≤ p.1.card := hcard_p ▸ hgp.1
              have hhi : p.1.card ≤ m - t_lo := hcard_p ▸ hgp.2
              have hch_le : m.choose t_lo ≤ m.choose p.1.card := choose_ge_endpoint hlo hhi
              have hfib_p := perm_fiber_card_le π k p.1 p.2
              have hp1_le : p.1.card ≤ m := by
                simpa [Fintype.card_fin] using Finset.card_le_univ p.1
              have hfac := Nat.choose_mul_factorial_mul_factorial hp1_le
              calc m.choose t_lo * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                      permRowL π k σ = p.1 ∧ permColL π k σ = p.2).card
                  ≤ m.choose p.1.card * (p.1.card.factorial * (m - p.1.card).factorial) :=
                    Nat.mul_le_mul hch_le hfib_p
                _ = P := by
                    dsimp [P]; rw [Fintype.card_perm, Fintype.card_fin, ← mul_assoc, hfac]
          _ = goodFibers.card * P := by simp
      have hfib_lb_mul : 3 * m.choose t_lo ≤ 4 * goodFibers.card := by
        have h1 : 3 * m.choose t_lo * P ≤ 4 * goodFibers.card * P :=
          calc 3 * m.choose t_lo * P = m.choose t_lo * (3 * P) := by
                rw [mul_comm 3 (m.choose t_lo), mul_assoc]
            _ ≤ m.choose t_lo * (4 * goodPerms.card) := Nat.mul_le_mul_left _ hgood_nat
            _ = 4 * (m.choose t_lo * goodPerms.card) := by
                rw [← mul_assoc, mul_comm (m.choose t_lo) 4, mul_assoc]
            _ ≤ 4 * (goodFibers.card * P) := Nat.mul_le_mul_left 4 hgood_fib
            _ = 4 * goodFibers.card * P := (mul_assoc _ _ _).symm
        exact Nat.le_of_mul_le_mul_right h1 hP_pos
      have hfib_pow : 2 ^ (m / 3) ≤ goodFibers.card := by
        by_cases h8 : m ≤ 8
        · have ht1 : t_lo = 1 := by dsimp [t_lo]; simp [h8]
          rw [ht1, Nat.choose_one_right] at hfib_lb_mul
          have hdiv : m / 3 = 2 := by omega
          rw [hdiv]
          omega
        · have hm9 : 9 ≤ m := by omega
          have ht4 : t_lo = m / 4 := by dsimp [t_lo]; simp [h8]
          have h4t : 4 * t_lo ≤ m := by rw [ht4]; omega
          have hch4 : 4 ^ t_lo ≤ m.choose t_lo := four_pow_le_choose h4t
          have hpow2 : 2 ^ (m / 3 + 1) ≤ 4 ^ t_lo := by
            have h4eq : 4 ^ t_lo = 2 ^ (2 * t_lo) := by
              rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
            rw [h4eq]
            apply Nat.pow_le_pow_right (by decide)
            rw [ht4]; omega
          have h42 : 4 * 2 ^ (m / 3) ≤ 3 * m.choose t_lo := by
            have hstep : 2 ^ (m / 3 + 1) = 2 * 2 ^ (m / 3) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have h2m : 2 * 2 ^ (m / 3) ≤ m.choose t_lo := hstep ▸ le_trans hpow2 hch4
            omega
          omega
      let rep (p : Finset (Fin m) × Finset (Fin m)) : Equiv.Perm (Fin m) :=
        if h : ∃ σ : Equiv.Perm (Fin m), permRowL π k σ = p.1 ∧ permColL π k σ = p.2 then
          Classical.choose h
        else 1
      have hrep_spec : ∀ p ∈ goodFibers,
          permRowL π k (rep p) = p.1 ∧ permColL π k (rep p) = p.2 := by
        intro p hp
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hp
        have hex : ∃ σ : Equiv.Perm (Fin m), permRowL π k σ = p.1 ∧ permColL π k σ = p.2 :=
          ⟨σ, Prod.ext_iff.mp hσ⟩
        simpa [rep, hex] using Classical.choose_spec hex
      have hcof_inj : ∀ p₁ ∈ goodFibers, ∀ p₂ ∈ goodFibers,
          cofactor π (evalOBDD G) k (permPref π k hk (rep p₁)) =
            cofactor π (evalOBDD G) k (permPref π k hk (rep p₂)) →
          p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hcof
        have hrc := cofactor_eq_implies_rowCol_eq heval hk hcof
        have hs1 := hrep_spec p₁ hp₁
        have hs2 := hrep_spec p₂ hp₂
        exact Prod.ext (hs1.1.symm.trans (hrc.1.trans hs2.1))
          (hs1.2.symm.trans (hrc.2.trans hs2.2))
      let S : Finset (Fin k → Bool) := goodFibers.image fun p => permPref π k hk (rep p)
      have hinjS : Set.InjOn (fun p => permPref π k hk (rep p)) goodFibers := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        exact hcof_inj p₁ hp₁ p₂ hp₂ (congrArg (cofactor π (evalOBDD G) k) heq)
      have hcardS : S.card = goodFibers.card := Finset.card_image_of_injOn hinjS
      have hdist : ∀ α ∈ S, ∀ β ∈ S, α ≠ β →
          cofactor π (evalOBDD G) k α ≠ cofactor π (evalOBDD G) k β := by
        intro α hα β hβ hab hcof
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hβ
        have hp_eq := hcof_inj p₁ hp₁ p₂ hp₂ hcof
        subst hp_eq
        exact hab rfl
      have hfool := obdd_size_ge_fooling_set hwo hk S hdist
      exact le_trans hfib_pow (hcardS ▸ hfool)

/-- **Theorem 6 (ZDD Half — Nakamura et al. 2024, Sec. 2.3):**
Under EVERY variable ordering `π : Equiv.Perm (Fin (m * m))`, the canonical ZDD of `P_m`
(`evalPermMat m`) satisfies `2 ^ (m / 3) ≤ 1 + (m * m + 1) * zddSize π (evalPermMat m)` (and hence
`2 ^ (m / 6) ≤ zddSize π (evalPermMat m)` for all `m ≥ 96`). -/
theorem nakamura24_theorem6_zdd (m : Nat) (π : Equiv.Perm (Fin (m * m))) :
    2 ^ (m / 3) ≤ 1 + (m * m + 1) * zddSize π (evalPermMat m) ∧
    2 ^ (m / 3) ≤ (m * m + 1) * (zddSize π (evalPermMat m) + 1) ∧
    (96 ≤ m → 2 ^ (m / 6) ≤ zddSize π (evalPermMat m)) := by
  have hc := canonicalOBDD_spec π (evalPermMat m)
  have hobdd := nakamura24_theorem6_obdd m π (canonicalOBDD π (evalPermMat m)) hc.1.wellOrdered hc.2
  have hlem := nakamura24_lemma2_obdd_le_zdd π (evalPermMat m)
  refine ⟨Nat.le_trans hobdd hlem.1, Nat.le_trans hobdd hlem.2, fun hm => ?_⟩
  have ha16 : 16 ≤ m / 6 := by omega
  have ha2 : m / 6 + m / 6 ≤ m / 3 := by omega
  have hm_lt : m ≤ 6 * (m / 6) + 5 := by omega
  have hm_sq : m * m + 2 ≤ 36 * (m / 6) ^ 2 + 60 * (m / 6) + 27 := by
    have hmul := Nat.mul_le_mul hm_lt hm_lt
    have hexp : (6 * (m / 6) + 5) * (6 * (m / 6) + 5) + 2 =
        36 * (m / 6) ^ 2 + 60 * (m / 6) + 27 := by
      simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      simp only [Nat.mul_left_comm (m / 6) 6 (m / 6), ← Nat.mul_assoc]
      rw [show (6 : Nat) * 6 = 36 from rfl]
      omega
    omega
  have hpow : m * m + 2 ≤ 2 ^ (m / 6) :=
    le_trans hm_sq (pow2_ge_quad_6 (m / 6) ha16)
  have hle3 : 1 + (m * m + 1) * 2 ^ (m / 6) ≤ 2 ^ (m / 3) := by
    have h1 : 1 ≤ 2 ^ (m / 6) := Nat.one_le_pow _ _ (by decide)
    have hstep : (m * m + 2) * 2 ^ (m / 6) =
        (m * m + 1) * 2 ^ (m / 6) + 2 ^ (m / 6) := by
      simpa [Nat.add_assoc] using Nat.succ_mul (m * m + 1) (2 ^ (m / 6))
    calc 1 + (m * m + 1) * 2 ^ (m / 6)
        ≤ 2 ^ (m / 6) + (m * m + 1) * 2 ^ (m / 6) := Nat.add_le_add_right h1 _
      _ = (m * m + 2) * 2 ^ (m / 6) := by rw [Nat.add_comm, hstep]
      _ ≤ 2 ^ (m / 6) * 2 ^ (m / 6) := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (m / 6 + m / 6) := (Nat.pow_add 2 (m / 6) (m / 6)).symm
      _ ≤ 2 ^ (m / 3) := Nat.pow_le_pow_right (by decide) ha2
  by_contra hlt
  have hlt' : zddSize π (evalPermMat m) < 2 ^ (m / 6) := Nat.lt_of_not_le hlt
  have h2 : 1 + (m * m + 1) * zddSize π (evalPermMat m) <
      1 + (m * m + 1) * 2 ^ (m / 6) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt' (Nat.succ_pos _)) 1
  exact absurd (Nat.le_trans hobdd hlem.1) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h2 hle3))

/-- Concrete `decide` ground-truth sanity check for `m = 2`: `evalPermMat 2` accepts the `2 × 2`
identity and transposition matrices and rejects all-zero matrices, and `evalHW 2` agrees with
Hamming-weight indexing on `m = 2`. -/
theorem witness_m2_eval_decide :
    evalPermMat 2 (fun idx : Fin 4 => decide (idx.val = 0 ∨ idx.val = 3)) = true ∧
    evalPermMat 2 (fun idx : Fin 4 => decide (idx.val = 1 ∨ idx.val = 2)) = true ∧
    evalPermMat 2 (fun _ : Fin 4 => false) = false ∧
    evalHW 2 (fun i : Fin 2 => decide (i.val = 0)) = true ∧
    evalHW 2 (fun i : Fin 2 => decide (i.val = 1)) = false := by
  decide


/-! ## Section 5: Linear Network Model `Lemma 15` (`Sec 3.4`) -/

/-- Nakamura–Nishino–Denzumi (`2024`, Sec. 3.4) **Linear Network Model** under variable ordering
`π : Equiv.Perm (Fin n)` (`x_{π 0} < ... < x_{π (n - 1)}`). -/
structure LinearNetwork (n : Nat) (π : Equiv.Perm (Fin n)) where
  -- State capacity `cap k` entering module `k` (`k = 0..n`).
  cap : Fin (n + 1) → Nat
  -- Every layer has positive state capacity (`≥ 1`).
  cap_pos : ∀ k, 0 < cap k
  -- Initial state at layer `0`.
  init : Fin (cap 0)
  -- Transition function of module `k` consuming bit `x_{π k}`.
  step : (k : Fin n) → Fin (cap k.castSucc) → Bool → Fin (cap k.succ)
  -- Acceptance predicate on final states at layer `n`.
  accept : Fin (cap ⟨n, Nat.lt_succ_self n⟩) → Bool

/-- Executes a `LinearNetwork` starting at layer `k` and state `s` on input `x`. -/
def LinearNetwork.runFrom {n : Nat} {π : Equiv.Perm (Fin n)} (net : LinearNetwork n π) :
    (k : Nat) → (hk : k ≤ n) → Fin (net.cap ⟨k, Nat.lt_succ_of_le hk⟩) → (Fin n → Bool) → Bool
  | k, hk, s, x =>
    if hkn : k = n then net.accept (hkn ▸ s)
    else
      have hlt : k < n := Nat.lt_of_le_of_ne hk hkn
      let kf : Fin n := ⟨k, hlt⟩
      net.runFrom (k + 1) hlt (net.step kf s (x (π kf))) x
termination_by k => n - k

/-- Total Boolean function computed by a `LinearNetwork`. -/
def LinearNetwork.eval {n : Nat} {π : Equiv.Perm (Fin n)} (net : LinearNetwork n π)
    (x : Fin n → Bool) : Bool := net.runFrom 0 (Nat.zero_le n) net.init x

/-- Compiles layers `n` down to `k` of a `LinearNetwork` into an append-only ZDD node table and
state-to-node index map. -/
def compileNetAux {n : Nat} {π : Equiv.Perm (Fin n)} (net : LinearNetwork n π) :
    (k : Nat) → (hk : k ≤ n) →
      Σ' (_tbl : List (BDDNode n)), (Fin (net.cap ⟨k, Nat.lt_succ_of_le hk⟩) → Nat)
  | k, hk =>
    if hkn : k = n then ⟨[.sink false, .sink true], fun s => if net.accept (hkn ▸ s) then 1 else 0⟩
    else
      have hlt : k < n := Nat.lt_of_le_of_ne hk hkn
      let prev := compileNetAux net (k + 1) hlt; let kf : Fin n := ⟨k, hlt⟩
      let layer := (List.finRange (net.cap kf.castSucc)).map fun s =>
        BDDNode.branch (π kf) (prev.2 (net.step kf s false)) (prev.2 (net.step kf s true))
      ⟨prev.1 ++ layer, fun s => prev.1.length + s.val⟩
termination_by k => n - k

/-- Explicit ZDD constructed from a `LinearNetwork` (`Lemma 15` of Nakamura et al. 2024). -/
def linearNetworkToZDD {n : Nat} {π : Equiv.Perm (Fin n)} (net : LinearNetwork n π) : ZDD n :=
  let compiled := compileNetAux net 0 (Nat.zero_le n); ⟨compiled.1, compiled.2 net.init⟩

private theorem compileNetAux_base {n : Nat} {π : Equiv.Perm (Fin n)}
    (net : LinearNetwork n π) (k : Nat) (hk : k ≤ n) (hkn : k = n) :
    let res := compileNetAux net k hk
    WellOrderedNodes π res.1 ∧
    res.1.length = 2 + ∑ i ∈ (Finset.range n).filter (k ≤ ·),
      (if hi : i < n then net.cap ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩ else 0) ∧
    (∀ s, res.2 s < res.1.length) ∧ (∀ s, idxRank π res.1 (res.2 s) = k) ∧
    (∀ s x, evalZDDNodeAt π res.1 k (res.2 s) x = net.runFrom k hk s x) := by
  subst k; unfold compileNetAux LinearNetwork.runFrom; simp only [↓reduceDIte]
  have hflt : (Finset.range n).filter (n ≤ ·) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
  refine ⟨fun u hu _ _ _ hnd => ?_, by simp [hflt], fun s => by split_ifs <;> simp,
    fun s => by split_ifs <;> simp [idxRank, nodeRank], fun s x => ?_⟩
  · have hu2 : u < 2 := by simpa using hu
    match u with | 0 | 1 => simp at hnd | _ + 2 => omega
  · split_ifs with ha <;>
      · rw [evalZDDNodeAt_sink π [.sink false, .sink true] rfl x,
          zerosInRange_of_le π (Nat.le_refl n) x]; simp [ha]

/-- Exact node count and evaluation invariants of `compileNetAux`. -/
theorem compileNetAux_spec {n : Nat} {π : Equiv.Perm (Fin n)} (net : LinearNetwork n π) :
    ∀ (d k : Nat) (hk : k ≤ n) (_hd : n - k ≤ d),
      let res := compileNetAux net k hk
      WellOrderedNodes π res.1 ∧
      res.1.length = 2 + ∑ i ∈ (Finset.range n).filter (k ≤ ·),
        (if hi : i < n then net.cap ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩ else 0) ∧
      (∀ s, res.2 s < res.1.length) ∧ (∀ s, idxRank π res.1 (res.2 s) = k) ∧
      (∀ s x, evalZDDNodeAt π res.1 k (res.2 s) x = net.runFrom k hk s x)
  | 0, k, hk, hd => compileNetAux_base net k hk (by omega)
  | d + 1, k, hk, hd => by
    by_cases hkn : k = n
    · exact compileNetAux_base net k hk hkn
    · have hlt : k < n := Nat.lt_of_le_of_ne hk hkn; set kf : Fin n := ⟨k, hlt⟩
      obtain ⟨hwo_p, hlen_p, hlt_p, hrk_p, hev_p⟩ := compileNetAux_spec net d (k + 1) hlt (by omega)
      set prev := compileNetAux net (k + 1) hlt
      set layer := (List.finRange (net.cap kf.castSucc)).map fun s =>
        BDDNode.branch (π kf) (prev.2 (net.step kf s false)) (prev.2 (net.step kf s true))
      have hres_eq : compileNetAux net k hk = ⟨prev.1 ++ layer, fun s => prev.1.length + s.val⟩ := by
        conv_lhs => unfold compileNetAux; simp only [hkn, ↓reduceDIte]; rfl
      rw [hres_eq]; dsimp only
      have hlayer_len : layer.length = net.cap kf.castSucc := by simp [layer]
      have hwo' : WellOrderedNodes π (prev.1 ++ layer) := fun u hu w l r hnd => by
        by_cases hup : u < prev.1.length
        · rw [List.getElem_append_left hup] at hnd; have hc := hwo_p u hup w l r hnd
          rw [idxRank_append_of_lt π prev.1 layer hc.1, idxRank_append_of_lt π prev.1 layer hc.2.1]
          exact ⟨by simp; omega, by simp; omega, hc.2.2.1, hc.2.2.2⟩
        · have hu_sub : u - prev.1.length < net.cap kf.castSucc := by
            simp only [List.length_append, hlayer_len] at hu; omega
          rw [List.getElem_append_right (by omega)] at hnd
          simp only [layer, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
            BDDNode.branch.injEq] at hnd
          rcases hnd with ⟨rfl, rfl, rfl⟩; set s0 : Fin (net.cap kf.castSucc) := ⟨u - prev.1.length, hu_sub⟩
          have hl_lt := hlt_p (net.step kf s0 false); have hr_lt := hlt_p (net.step kf s0 true)
          rw [idxRank_append_of_lt π prev.1 layer hl_lt, idxRank_append_of_lt π prev.1 layer hr_lt,
            hrk_p _, hrk_p _]
          exact ⟨by simp; omega, by simp; omega, by simp [kf], by simp [kf]⟩
      have hlen' : (prev.1 ++ layer).length = 2 + ∑ i ∈ (Finset.range n).filter (k ≤ ·),
          (if hi : i < n then net.cap ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩ else 0) := by
        rw [List.length_append, hlayer_len, hlen_p]
        have hflt : (Finset.range n).filter (k ≤ ·) = insert k ((Finset.range n).filter (k + 1 ≤ ·)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
        rw [hflt, Finset.sum_insert (by simp)]; simp only [hlt, ↓reduceDIte]
        have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ : Fin (n + 1)) = kf.castSucc := rfl
        rw [hcast]; omega
      have hs_lt : ∀ s : Fin (net.cap kf.castSucc),
          prev.1.length + s.val < (prev.1 ++ layer).length := fun s => by
        rw [List.length_append, hlayer_len]; omega
      have hs_rk : ∀ s : Fin (net.cap kf.castSucc),
          idxRank π (prev.1 ++ layer) (prev.1.length + s.val) = k := fun s => by
        have hlt_app := hs_lt s
        have hget : (prev.1 ++ layer)[prev.1.length + s.val]'hlt_app =
            BDDNode.branch (π kf) (prev.2 (net.step kf s false)) (prev.2 (net.step kf s true)) := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp [layer]
        rw [idxRank_getElem π (prev.1 ++ layer) (prev.1.length + s.val) hlt_app, hget]; simp [nodeRank, kf]
      have hs_ev : ∀ s (x : Fin n → Bool),
          evalZDDNodeAt π (prev.1 ++ layer) k (prev.1.length + s.val) x = net.runFrom k hk s x :=
        fun s x => by
        have hget : (prev.1 ++ layer)[prev.1.length + s.val]? =
            some (.branch (π kf) (prev.2 (net.step kf s false)) (prev.2 (net.step kf s true))) := by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_map, List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact s.isLt)]
          simp
        unfold evalZDDNodeAt; rw [hs_rk s, zerosInRange_of_le π (Nat.le_refl k) x, Bool.true_and]
        rw [evalZDDLocal_branch hwo' hget x]
        have hrun : net.runFrom k hk s x = net.runFrom (k + 1) hlt (net.step kf s (x (π kf))) x := by
          conv_lhs => unfold LinearNetwork.runFrom; simp [hkn]; rfl
        rw [hrun]; simp only [Equiv.symm_apply_apply]
        cases hx : x (π kf) <;>
          [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
          rw [evalZDDNodeAt_append layer hwo_p (hlt_p _) x, hev_p]
      exact ⟨hwo', hlen', hs_lt, hs_rk, hs_ev⟩

/-- **Lemma 15 (Linear Network ZDD Size Bound, Nakamura et al. 2024 Sec. 3.4):**
Any Boolean function computed by a `LinearNetwork n π` has a well-ordered ZDD of size at most
`2 + ∑ k : Fin n, net.cap k.castSucc`. -/
theorem nakamura24_lemma15 {n : Nat} (π : Equiv.Perm (Fin n)) (net : LinearNetwork n π) :
    WellOrderedZDD π (linearNetworkToZDD net) ∧
    (∀ x, evalZDD π (linearNetworkToZDD net) x = net.eval x) ∧
    (linearNetworkToZDD net).size = 2 + ∑ k : Fin n, net.cap k.castSucc ∧
    zddSize π net.eval ≤ 2 + ∑ k : Fin n, net.cap k.castSucc := by
  obtain ⟨hwo, hlen, hlt, _, hev⟩ := compileNetAux_spec net n 0 (Nat.zero_le n) (Nat.le_refl n)
  have hflt : (Finset.range n).filter (0 ≤ ·) = Finset.range n := by ext i; simp
  have hsum : (∑ i ∈ (Finset.range n).filter (0 ≤ ·),
      (if hi : i < n then net.cap ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩ else 0)) =
      ∑ k : Fin n, net.cap k.castSucc := by
    rw [hflt]
    exact Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun k _ => ⟨k.val, Finset.mem_range.mpr k.isLt, Fin.ext rfl⟩)
      (fun i hi => by have hlt := Finset.mem_range.mp hi; simp [hlt])
  have hwoZ : WellOrderedZDD π (linearNetworkToZDD net) := ⟨hlt net.init, hwo⟩
  exact ⟨hwoZ, fun x => hev net.init x,
    by unfold linearNetworkToZDD ZDD.size; exact hlen.trans (congrArg (2 + ·) hsum),
    Nat.le_trans (zddSize_le_of_wellOrdered hwoZ fun x => hev net.init x)
      (Nat.le_of_eq (hlen.trans (congrArg (2 + ·) hsum)))⟩

/-! ## Section 6: Order-Independent Pair Lower Bound (`evalPair`) & Poly-Size `LinearNetwork` Gadgets -/

/-- Index of the first variable `x_i` (`2 * i`) in pair `i : Fin m`. -/
def pairX {m : Nat} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by omega⟩

/-- Index of the second complement variable `x'_i` (`2 * i + 1`) in pair `i : Fin m`. -/
def pairY {m : Nat} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩

/-- Injectivity of `pairX`. -/
theorem pairX_inj {m : Nat} : Function.Injective (@pairX m) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp [pairX] at this; omega

/-- Injectivity of `pairY`. -/
theorem pairY_inj {m : Nat} : Function.Injective (@pairY m) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp [pairY] at this; omega

/-- Disjointness of `pairX` and `pairY` indices (`2 * a ≠ 2 * b + 1`). -/
theorem pairX_ne_pairY {m : Nat} (a b : Fin m) : pairX a ≠ pairY b := by
  intro h; have := congrArg Fin.val h; simp [pairX, pairY] at this; omega

/-- Exhaustive partition of `Fin (2 * m)` into `pairX` and `pairY` coordinates. -/
theorem pair_cases {m : Nat} (j : Fin (2 * m)) :
    (∃ i : Fin m, pairX i = j) ∨ (∃ i : Fin m, pairY i = j) := by
  by_cases he : j.val % 2 = 0
  · refine Or.inl ⟨⟨j.val / 2, by omega⟩, Fin.ext ?_⟩; simp [pairX]; omega
  · refine Or.inr ⟨⟨j.val / 2, by omega⟩, Fin.ext ?_⟩; simp [pairY]; omega

/-- Paired complement + Hidden Weighted Bit Boolean function on `2 * m` variables: checks that
every pair `(x_i, x'_i)` satisfies `x_i = !x'_i` and `hwb m (fun i => x_i)` holds. -/
def evalPair (m : Nat) (z : Fin (2 * m) → Bool) : Bool :=
  decide (∀ i : Fin m, z (pairX i) = !(z (pairY i))) && hwb m (fun i => z (pairX i))

/-- Complementary-paired Hidden Weighted Bit set family `pairFamily m`. -/
def pairFamily (m : Nat) : SetFamily (2 * m) := boolToFamily (evalPair m)

/-- Characteristic Boolean function of `pairFamily m`. -/
theorem familyToBool_pairFamily (m : Nat) : familyToBool (pairFamily m) = evalPair m :=
  familyToBool_boolToFamily (evalPair m)

private theorem pow2_le_two_mul_choose : ∀ t : Nat, 2 ^ t ≤ (2 * t).choose t
  | 0 => by decide
  | t + 1 => by
    have ih := pow2_le_two_mul_choose t
    have hsucc : (2 * (t + 1)).choose (t + 1) =
        (2 * t + 1).choose t + (2 * t + 1).choose (t + 1) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have hsymm : (2 * t + 1).choose (t + 1) = (2 * t + 1).choose t := by
      have h1 := Nat.choose_symm (n := 2 * t + 1) (k := t + 1) (by omega)
      have hsub : 2 * t + 1 - (t + 1) = t := by omega
      rw [hsub] at h1
      exact h1.symm
    have hmono : (2 * t).choose t ≤ (2 * t + 1).choose t :=
      Nat.choose_le_choose t (Nat.le_succ (2 * t))
    calc 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * (2 * t).choose t := Nat.mul_le_mul_left 2 ih
      _ ≤ 2 * (2 * t + 1).choose t := Nat.mul_le_mul_left 2 hmono
      _ = (2 * (t + 1)).choose (t + 1) := by rw [hsucc, hsymm, Nat.two_mul]

-- Pair indices having at least one of `{pairX i, pairY i}` inside `leftVars π k`.
private def splitPairs {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (k : Nat) : Finset (Fin m) :=
  Finset.univ.filter fun i => pairX i ∈ leftVars π k ∨ pairY i ∈ leftVars π k

-- Pair indices having both `pairX i` and `pairY i` inside `rightVars π k`.
private def unsplitPairs {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (k : Nat) : Finset (Fin m) :=
  Finset.univ.filter fun i => pairX i ∈ rightVars π k ∧ pairY i ∈ rightVars π k

-- Extracts pair index `i : Fin m` from `j : Fin (2 * m)`.
private def pairIdx {m : Nat} (j : Fin (2 * m)) : Fin m := ⟨j.val / 2, by omega⟩

@[simp] private theorem pairIdx_pairX {m : Nat} (i : Fin m) : pairIdx (pairX i) = i :=
  Fin.ext (by simp [pairIdx, pairX])

@[simp] private theorem pairIdx_pairY {m : Nat} (i : Fin m) : pairIdx (pairY i) = i :=
  Fin.ext (by simp [pairIdx, pairY]; omega)

-- Prefix vector `Fin k → Bool` matching `pairX i := decide (i ∈ S)` and
-- `pairY i := !(decide (i ∈ S))` on `leftVars π k`.
private def pairPref {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (k : Nat) (hk : k ≤ 2 * m)
    (S : Finset (Fin m)) : Fin k → Bool :=
  fun r =>
    let j := π ⟨r.val, by omega⟩
    if j.val % 2 = 0 then decide (pairIdx j ∈ S) else !(decide (pairIdx j ∈ S))

private theorem pairPref_pairX {m : Nat} {π : Equiv.Perm (Fin (2 * m))} {k : Nat} (hk : k ≤ 2 * m)
    (S : Finset (Fin m)) (i : Fin m) (hr : (π.symm (pairX i)).val < k) :
    pairPref π k hk S ⟨(π.symm (pairX i)).val, hr⟩ = decide (i ∈ S) := by
  unfold pairPref
  have hπ : π ⟨(π.symm (pairX i)).val, by omega⟩ = pairX i := by
    have : (⟨(π.symm (pairX i)).val, by omega⟩ : Fin (2 * m)) = π.symm (pairX i) := Fin.ext rfl
    rw [this, π.apply_symm_apply]
  dsimp only; rw [hπ, pairIdx_pairX]; simp [pairX]

private theorem pairPref_pairY {m : Nat} {π : Equiv.Perm (Fin (2 * m))} {k : Nat} (hk : k ≤ 2 * m)
    (S : Finset (Fin m)) (i : Fin m) (hr : (π.symm (pairY i)).val < k) :
    pairPref π k hk S ⟨(π.symm (pairY i)).val, hr⟩ = !(decide (i ∈ S)) := by
  unfold pairPref
  have hπ : π ⟨(π.symm (pairY i)).val, by omega⟩ = pairY i := by
    have : (⟨(π.symm (pairY i)).val, by omega⟩ : Fin (2 * m)) = π.symm (pairY i) := Fin.ext rfl
    rw [this, π.apply_symm_apply]
  dsimp only; rw [hπ, pairIdx_pairY]; simp [pairY]

/-- Generalized order-independent OBDD exponential lower bound for `evalPair m`: holds for any
Boolean function agreeing with `evalPair m` on complement-pair assignments (`x_i = !x'_i`) and
returning `false` whenever some pair has `(true, true)` while not all bits are `true`. -/
theorem evalPairPartial_obdd_lb (m : Nat) (f : (Fin (2 * m) → Bool) → Bool)
    (hpair : ∀ z, (∀ i : Fin m, z (pairX i) = !(z (pairY i))) → f z = evalPair m z)
    (hbad : ∀ z, (∃ j, z j = false) → (∃ i : Fin m, z (pairX i) = true ∧ z (pairY i) = true) →
      f z = false)
    (π : Equiv.Perm (Fin (2 * m))) (G : OBDD (2 * m))
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = f z) :
    2 ^ (m / 72) ≤ G.size := by
  classical
  by_cases hm72 : m < 72
  · have h0 : m / 72 = 0 := by omega
    rw [h0, pow_zero]; exact hwo.size_pos
  · set t := m / 72
    have ht1 : 1 ≤ t := by omega
    set k := 2 * (m / 3)
    have hk : k ≤ 2 * m := by omega
    let sp := splitPairs π k
    let un := unsplitPairs π k
    have hdisj_su : Disjoint sp un := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [sp, un, splitPairs, unsplitPairs, Finset.mem_filter, leftVars, rightVars] at h1 h2
      rcases h1.2 with h1x | h1y
      · exact absurd h1x.2 (by have := h2.2.1.2; omega)
      · exact absurd h1y.2 (by have := h2.2.2.2; omega)
    have hunion_su : sp ∪ un = Finset.univ := by
      ext i
      simp only [sp, un, splitPairs, unsplitPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, leftVars, rightVars, iff_true]
      by_cases hx : (π.symm (pairX i)).val < k
      · exact Or.inl (Or.inl hx)
      · by_cases hy : (π.symm (pairY i)).val < k
        · exact Or.inl (Or.inr hy)
        · exact Or.inr ⟨by omega, by omega⟩
    have hsum_su : sp.card + un.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj_su, hunion_su, Finset.card_univ, Fintype.card_fin]
    have hleft_sub : leftVars π k ⊆ sp.image pairX ∪ sp.image pairY := by
      intro j hj
      rcases pair_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hj⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hj⟩, rfl⟩)
    have hL_ge : m / 3 ≤ sp.card := by
      have hcard_l := card_leftVars π hk
      have hle : (leftVars π k).card ≤ sp.card + sp.card := by
        calc (leftVars π k).card
            ≤ (sp.image pairX ∪ sp.image pairY).card := Finset.card_le_card hleft_sub
          _ ≤ (sp.image pairX).card + (sp.image pairY).card := Finset.card_union_le _ _
          _ ≤ sp.card + sp.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      rw [hcard_l] at hle; omega
    have hL_le : sp.card ≤ k := by
      let pick : Fin m → Fin (2 * m) := fun i =>
        if pairX i ∈ leftVars π k then pairX i else pairY i
      have hsub : sp.image pick ⊆ leftVars π k := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hmem := (Finset.mem_filter.mp hi).2
        dsimp [pick]
        split_ifs with hx
        · exact hx
        · exact hmem.resolve_left hx
      have hinj : Set.InjOn pick sp := by
        intro a _ b _ heq
        dsimp [pick] at heq
        split_ifs at heq with ha hb
        · exact pairX_inj heq
        · exact absurd heq (pairX_ne_pairY a b)
        · exact absurd heq.symm (pairX_ne_pairY b a)
        · exact pairY_inj heq
      rw [← Finset.card_image_of_injOn hinj, ← card_leftVars π hk]
      exact Finset.card_le_card hsub
    set L := sp.card
    set R := un.card
    have hL_range : 24 * t ≤ L ∧ L ≤ 2 * (m / 3) := ⟨by omega, by omega⟩
    have hR_ge : 24 * t ≤ R := by omega
    have hL_le_2R : L ≤ 2 * R := by omega
    let W₁ := sp.filter fun p : Fin m => t ≤ p.val + 1 ∧ p.val + 1 ≤ t + R
    let W₂ := sp.filter fun p : Fin m => L - t ≤ p.val + 1 ∧ p.val + 1 ≤ (L - t) + R
    let W₃ := sp.filter fun p : Fin m => t + R ≤ p.val + 1 ∧ p.val + 1 ≤ (t + R) + R
    let A_lo : Finset (Fin m) := Finset.univ.filter fun p => p.val + 1 < t
    let A_hi : Finset (Fin m) := Finset.univ.filter fun p => m - t < p.val + 1
    have hAlo_card : A_lo.card ≤ t := by
      have hsub : A_lo.image Fin.val ⊆ Finset.range t := by
        intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        simp only [A_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_range]; omega
      calc A_lo.card = (A_lo.image Fin.val).card := (Finset.card_image_of_injOn
            (fun _ _ _ _ h => Fin.ext h)).symm
        _ ≤ (Finset.range t).card := Finset.card_le_card hsub
        _ = t := Finset.card_range t
    have hAhi_card : A_hi.card ≤ t := by
      let mapfn : Fin m → Nat := fun p => p.val - (m - t)
      have hsub : A_hi.image mapfn ⊆ Finset.range t := by
        intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        simp only [A_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_range]; dsimp [mapfn]; have := p.isLt; omega
      have hinj : Set.InjOn mapfn A_hi := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, A_hi, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        apply Fin.ext; dsimp [mapfn] at heq; omega
      calc A_hi.card = (A_hi.image mapfn).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range t).card := Finset.card_le_card hsub
        _ = t := Finset.card_range t
    have hsp_sub_W : sp \ (A_lo ∪ A_hi) ⊆ W₁ ∪ W₂ ∪ W₃ := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have h1 : t ≤ p.val + 1 := by
        by_contra hlt
        exact hp.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      have h2 : p.val + 1 ≤ m - t := by
        by_contra hlt
        exact hp.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      by_cases hw1 : p.val + 1 ≤ t + R
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp.1, h1, hw1⟩))
      · by_cases hw2 : L - t ≤ p.val + 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp.1, hw2, by omega⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp.1, by omega, by omega⟩)
    have hW_sum : 18 * t ≤ W₁.card + W₂.card + W₃.card := by
      have hdiff_le : L - (A_lo.card + A_hi.card) ≤ (sp \ (A_lo ∪ A_hi)).card := by
        have h1 : (sp \ (A_lo ∪ A_hi)).card + (A_lo ∪ A_hi).card ≥ sp.card := by
          calc sp.card ≤ (sp \ (A_lo ∪ A_hi) ∪ (A_lo ∪ A_hi)).card :=
              Finset.card_le_card fun p hp => by
                by_cases hm : p ∈ A_lo ∪ A_hi
                · exact Finset.mem_union_right _ hm
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hm⟩)
            _ ≤ (sp \ (A_lo ∪ A_hi)).card + (A_lo ∪ A_hi).card := Finset.card_union_le _ _
        have h2 : (A_lo ∪ A_hi).card ≤ A_lo.card + A_hi.card := Finset.card_union_le _ _
        omega
      have h3 : (sp \ (A_lo ∪ A_hi)).card ≤ W₁.card + W₂.card + W₃.card := by
        calc (sp \ (A_lo ∪ A_hi)).card
            ≤ (W₁ ∪ W₂ ∪ W₃).card := Finset.card_le_card hsp_sub_W
          _ ≤ (W₁ ∪ W₂).card + W₃.card := Finset.card_union_le _ _
          _ ≤ W₁.card + W₂.card + W₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      omega
    have hwin_mode : ∀ (w₀ : Nat) (W : Finset (Fin m)) (mode : Fin 3) (W' : Finset (Fin m)),
        t ≤ w₀ → w₀ + t ≤ L → 2 * t ≤ W'.card → W' ⊆ W → W ⊆ sp →
        (∀ p ∈ W, w₀ ≤ p.val + 1 ∧ p.val + 1 ≤ w₀ + R) →
        (mode = 0 → ∀ i ∈ W', pairX i ∈ leftVars π k ∧ pairY i ∈ leftVars π k) →
        (mode = 1 → ∀ i ∈ W', pairX i ∈ leftVars π k ∧ pairY i ∉ leftVars π k) →
        (mode = 2 → ∀ i ∈ W', pairX i ∉ leftVars π k ∧ pairY i ∈ leftVars π k) →
        2 ^ t ≤ G.size := by
      intro w₀ W mode W' hw_lo hw_hi hW'_card hW'_W hW_sub hW_win hm0 hm1 hm2
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hW'_card
      have hT_W : T ⊆ W := hT_sub.trans hW'_W
      have hsp_T_card : (sp \ T).card = L - 2 * t := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hT_W.trans hW_sub), hT_card]
      have hB_avail : w₀ - t ≤ (sp \ T).card := by omega
      obtain ⟨B₀, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_avail
      let ℱ := (T.powersetCard t).image (· ∪ B₀)
      have hinj_F : Set.InjOn (· ∪ B₀) (T.powersetCard t) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have hS₁' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)
        have hS₂' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)
        ext p
        by_cases hpT : p ∈ T
        · have hpB : p ∉ B₀ := fun h => (Finset.mem_sdiff.mp (hB_sub h)).2 hpT
          simpa [hpB] using Finset.ext_iff.mp heq p
        · exact ⟨fun h => False.elim (hpT (hS₁'.1 h)), fun h => False.elim (hpT (hS₂'.1 h))⟩
      have hF_card : ℱ.card = (2 * t).choose t := by
        rw [Finset.card_image_of_injOn hinj_F, Finset.card_powersetCard, hT_card]
      have hF_prop : ∀ S ∈ ℱ, S ⊆ sp ∧ S.card = w₀ := by
        intro S hS
        obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp hS
        rw [Finset.mem_powersetCard] at hS₀
        have hdisj : Disjoint S₀ B₀ := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact (Finset.mem_sdiff.mp (hB_sub hp2)).2 (hS₀.1 hp1)
        refine ⟨Finset.union_subset (hS₀.1.trans (hT_W.trans hW_sub))
          (fun p hp => (Finset.mem_sdiff.mp (hB_sub hp)).1), ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hS₀.2, hB_card]; omega
      have hsep : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ≠ S₂ →
          pairPref π k hk S₁ ≠ pairPref π k hk S₂ ∧
          cofactor π (evalOBDD G) k (pairPref π k hk S₁) ≠
            cofactor π (evalOBDD G) k (pairPref π k hk S₂) := by
        intro S₁ hS₁ S₂ hS₂ hne
        have hdiff : ∃ p ∈ T, (p ∈ S₁) ≠ (p ∈ S₂) := by
          obtain ⟨S₁', hS₁', rfl⟩ := Finset.mem_image.mp hS₁
          obtain ⟨S₂', hS₂', rfl⟩ := Finset.mem_image.mp hS₂
          rw [Finset.mem_powersetCard] at hS₁' hS₂'
          by_contra hall
          push Not at hall
          apply hne; congr 1; ext p
          by_cases hpT : p ∈ T
          · have hpB : p ∉ B₀ := fun h => (Finset.mem_sdiff.mp (hB_sub h)).2 hpT
            have := hall p hpT
            simpa [hpB] using this
          · exact ⟨fun h => False.elim (hpT (hS₁'.1 h)), fun h => False.elim (hpT (hS₂'.1 h))⟩
        obtain ⟨p, hpT, hp_diff⟩ := hdiff
        have hpref_ne : pairPref π k hk S₁ ≠ pairPref π k hk S₂ := by
          intro heq_p
          have hpsp := hT_W.trans hW_sub hpT
          have hmem := (Finset.mem_filter.mp hpsp).2
          rcases hmem with hpx | hpy
          · have hr := (Finset.mem_filter.mp hpx).2
            have hv := congrFun heq_p ⟨(π.symm (pairX p)).val, hr⟩
            rw [pairPref_pairX hk S₁ p hr, pairPref_pairX hk S₂ p hr] at hv
            by_cases hp1 : p ∈ S₁ <;> by_cases hp2 : p ∈ S₂ <;> simp_all
          · have hr := (Finset.mem_filter.mp hpy).2
            have hv := congrFun heq_p ⟨(π.symm (pairY p)).val, hr⟩
            rw [pairPref_pairY hk S₁ p hr, pairPref_pairY hk S₂ p hr] at hv
            by_cases hp1 : p ∈ S₁ <;> by_cases hp2 : p ∈ S₂ <;> simp_all
        refine ⟨hpref_ne, ?_⟩
        -- Build witness `z` assuming without loss of generality `p ∈ Sa` and `p ∉ Sb`.
        have hsymm_cof : ∀ Sa Sb : Finset (Fin m), Sa ∈ ℱ → Sb ∈ ℱ →
            p ∈ Sa → p ∉ Sb →
            cofactor π (evalOBDD G) k (pairPref π k hk Sa) ≠
              cofactor π (evalOBDD G) k (pairPref π k hk Sb) := by
          intro Sa Sb hSa hSb hpSa hpSb hce
          have hSa_prop := hF_prop Sa hSa
          have hSb_prop := hF_prop Sb hSb
          have hp_win := hW_win p (hT_W hpT)
          have hU_avail : (p.val + 1) - w₀ ≤ un.card := by omega
          obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hU_avail
          let targetFun : Fin m → Bool := fun i =>
            if i ∈ sp then decide (i ∈ Sa) else decide (i ∈ U)
          let z : Fin (2 * m) → Bool := fun j =>
            if h : j.val % 2 = 0 then targetFun ⟨j.val / 2, by omega⟩
            else !(targetFun ⟨j.val / 2, by omega⟩)
          have hz_X : ∀ i : Fin m, z (pairX i) = targetFun i := fun i => by
            dsimp [z]; have hmod : (pairX i).val % 2 = 0 := by simp [pairX]
            simp only [hmod, ↓reduceDIte]
            have hfin : (⟨(pairX i).val / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp [pairX])
            rw [hfin]
          have hz_Y : ∀ i : Fin m, z (pairY i) = !(targetFun i) := fun i => by
            dsimp [z]; have hmod : (pairY i).val % 2 ≠ 0 := by simp [pairY]
            simp only [hmod, ↓reduceDIte]
            have hfin : (⟨(pairY i).val / 2, by omega⟩ : Fin m) = i :=
              Fin.ext (by simp [pairY]; omega)
            rw [hfin]
          have hpatch_a : patchPrefix π k (pairPref π k hk Sa) z = z := by
            funext j
            unfold patchPrefix
            by_cases hj : (π.symm j).val < k
            · simp only [hj, ↓reduceDIte]
              have hjL : j ∈ leftVars π k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
              rcases pair_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
              · have hisp : i ∈ sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hjL⟩
                rw [pairPref_pairX hk Sa i hj, hz_X]
                dsimp [targetFun]; simp [hisp]
              · have hisp : i ∈ sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hjL⟩
                rw [pairPref_pairY hk Sa i hj, hz_Y]
                dsimp [targetFun]; simp [hisp]
            · simp only [hj, ↓reduceDIte]
          have hwt_a : hammingWeight (fun i => z (pairX i)) = p.val + 1 := by
            have hset : Finset.univ.filter (fun i : Fin m => z (pairX i) = true) = Sa ∪ U := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hz_X]
              dsimp [targetFun]
              by_cases hisp : i ∈ sp
              · have hiU : i ∉ U := fun hm =>
                  Finset.disjoint_left.mp hdisj_su hisp (hU_sub hm)
                simp [hisp, hiU]
              · have hiSa : i ∉ Sa := fun hm => hisp (hSa_prop.1 hm)
                simp [hisp, hiSa]
            have hdisj_SU : Disjoint Sa U :=
              Finset.disjoint_left.mpr fun i hi1 hi2 =>
                Finset.disjoint_left.mp hdisj_su (hSa_prop.1 hi1) (hU_sub hi2)
            unfold hammingWeight
            rw [hset, Finset.card_union_of_disjoint hdisj_SU, hSa_prop.2, hU_card]; omega
          have hev_a : f (patchPrefix π k (pairPref π k hk Sa) z) = true := by
            rw [hpatch_a]
            have hcomp_z : ∀ i : Fin m, z (pairX i) = !(z (pairY i)) := fun i => by
              rw [hz_X, hz_Y, Bool.not_not]
            rw [hpair z hcomp_z]
            unfold evalPair hwb
            have hpos : 0 < hammingWeight (fun i => z (pairX i)) := by rw [hwt_a]; omega
            simp only [decide_eq_true hcomp_z, hpos, ↓reduceDIte, Bool.true_and]
            have hidx : (⟨hammingWeight (fun i => z (pairX i)) - 1, by omega⟩ : Fin m) = p := by
              apply Fin.ext; dsimp only; rw [hwt_a]; omega
            rw [hidx, hz_X]
            dsimp [targetFun]
            simp [hT_W.trans hW_sub hpT, hpSa]
          have hev_b : f (patchPrefix π k (pairPref π k hk Sb) z) = false := by
            let yb := patchPrefix π k (pairPref π k hk Sb) z
            by_cases hcomp : ∀ i : Fin m, yb (pairX i) = !(yb (pairY i))
            · have hyb_X : ∀ i : Fin m, yb (pairX i) =
                  if i ∈ sp then decide (i ∈ Sb) else decide (i ∈ U) := by
                intro i
                by_cases hisp : i ∈ sp
                · by_cases hx : (π.symm (pairX i)).val < k
                  · simp only [yb, patchPrefix, hx, ↓reduceDIte, pairPref_pairX hk Sb i hx,
                      hisp, ↓reduceIte]
                  · have hy : (π.symm (pairY i)).val < k := by
                      have hmem := (Finset.mem_filter.mp hisp).2
                      rcases hmem with h1 | h2
                      · exact absurd (Finset.mem_filter.mp h1).2 hx
                      · exact (Finset.mem_filter.mp h2).2
                    have hby : yb (pairY i) = !(decide (i ∈ Sb)) := by
                      simp only [yb, patchPrefix, hy, ↓reduceDIte, pairPref_pairY hk Sb i hy]
                    rw [hcomp i, hby, Bool.not_not]; simp [hisp]
                · have hx_ge : ¬ (π.symm (pairX i)).val < k := fun hm =>
                    hisp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
                  simp only [yb, patchPrefix, hx_ge, ↓reduceDIte, hz_X]
                  dsimp [targetFun]; simp [hisp]
              have hwt_b : hammingWeight (fun i => yb (pairX i)) = p.val + 1 := by
                have hset : Finset.univ.filter (fun i : Fin m => yb (pairX i) = true) = Sb ∪ U := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hyb_X]
                  by_cases hisp : i ∈ sp
                  · have hiU : i ∉ U := fun hm =>
                      Finset.disjoint_left.mp hdisj_su hisp (hU_sub hm)
                    simp [hisp, hiU]
                  · have hiSb : i ∉ Sb := fun hm => hisp (hSb_prop.1 hm)
                    simp [hisp, hiSb]
                have hdisj_SU : Disjoint Sb U :=
                  Finset.disjoint_left.mpr fun i hi1 hi2 =>
                    Finset.disjoint_left.mp hdisj_su (hSb_prop.1 hi1) (hU_sub hi2)
                unfold hammingWeight
                rw [hset, Finset.card_union_of_disjoint hdisj_SU, hSb_prop.2, hU_card]; omega
              change f yb = false
              rw [hpair yb hcomp]
              unfold evalPair hwb
              have hpos : 0 < hammingWeight (fun i => yb (pairX i)) := by rw [hwt_b]; omega
              simp only [decide_eq_true hcomp, hpos, ↓reduceDIte, Bool.true_and]
              have hidx : (⟨hammingWeight (fun i => yb (pairX i)) - 1, by omega⟩ : Fin m) = p := by
                apply Fin.ext; dsimp only; rw [hwt_b]; omega
              rw [hidx]
              change yb (pairX p) = false
              rw [hyb_X p]
              simp [hT_W.trans hW_sub hpT, hpSb]
            · have hq_ex : ∃ q ∈ T, q ∈ Sb ∧ q ∉ Sa := by
                by_contra hnone; push Not at hnone
                have hsub_ab : Sb ⊆ Sa := fun q hq => by
                  by_cases hqT : q ∈ T
                  · exact hnone q hqT hq
                  · have hqb : q ∈ B₀ := by
                      obtain ⟨Sb', hSb', rfl⟩ := Finset.mem_image.mp hSb
                      rw [Finset.mem_powersetCard] at hSb'
                      exact (Finset.mem_union.mp hq).resolve_left (fun hm => hqT (hSb'.1 hm))
                    obtain ⟨Sa', _, rfl⟩ := Finset.mem_image.mp hSa
                    exact Finset.mem_union_right _ hqb
                exact absurd (Finset.eq_of_subset_of_card_le hsub_ab (by rw [hSa_prop.2, hSb_prop.2]))
                  (fun heq => by subst heq; exact hpSb hpSa)
              obtain ⟨q, hqT, hqSb, hqSa⟩ := hq_ex
              match hmv : mode.val with
              | 0 =>
                exfalso; apply hcomp; intro i
                by_cases hisp : i ∈ sp
                · by_cases hiT : i ∈ T
                  · have hi_lr := hm0 (Fin.ext hmv) i (hT_sub hiT)
                    have hix : (π.symm (pairX i)).val < k := (Finset.mem_filter.mp hi_lr.1).2
                    have hiy : (π.symm (pairY i)).val < k := (Finset.mem_filter.mp hi_lr.2).2
                    simp only [yb, patchPrefix, hix, hiy, ↓reduceDIte, pairPref_pairX hk Sb i hix,
                      pairPref_pairY hk Sb i hiy, Bool.not_not]
                  · have hmem_eq : (i ∈ Sb) ↔ (i ∈ Sa) := by
                      obtain ⟨Sa', hSa', rfl⟩ := Finset.mem_image.mp hSa
                      obtain ⟨Sb', hSb', rfl⟩ := Finset.mem_image.mp hSb
                      rw [Finset.mem_powersetCard] at hSa' hSb'
                      simp only [Finset.mem_union]
                      exact ⟨fun h => h.elim (fun hm => absurd (hSb'.1 hm) hiT) Or.inr,
                        fun h => h.elim (fun hm => absurd (hSa'.1 hm) hiT) Or.inr⟩
                    have hmem_x : yb (pairX i) = decide (i ∈ Sa) := by
                      by_cases hix : (π.symm (pairX i)).val < k
                      · simp [yb, patchPrefix, hix, pairPref_pairX hk Sb i hix, hmem_eq]
                      · simp [yb, patchPrefix, hix, hz_X, targetFun, hisp]
                    have hmem_y : yb (pairY i) = !(decide (i ∈ Sa)) := by
                      by_cases hiy : (π.symm (pairY i)).val < k
                      · simp [yb, patchPrefix, hiy, pairPref_pairY hk Sb i hiy, hmem_eq]
                      · simp [yb, patchPrefix, hiy, hz_Y, targetFun, hisp]
                    rw [hmem_x, hmem_y, Bool.not_not]
                · have hix : ¬ (π.symm (pairX i)).val < k := fun hm =>
                    hisp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
                  have hiy : ¬ (π.symm (pairY i)).val < k := fun hm =>
                    hisp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
                  simp [yb, patchPrefix, hix, hiy, hz_X, hz_Y]
              | 1 =>
                have hql := hm1 (Fin.ext hmv) q (hT_sub hqT)
                have hpl := hm1 (Fin.ext hmv) p (hT_sub hpT)
                have hqx : (π.symm (pairX q)).val < k := (Finset.mem_filter.mp hql.1).2
                have hqy : ¬ (π.symm (pairY q)).val < k := fun hm =>
                  hql.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                have hpx : (π.symm (pairX p)).val < k := (Finset.mem_filter.mp hpl.1).2
                have hy_qx : yb (pairX q) = true := by
                  simp [yb, patchPrefix, hqx, pairPref_pairX hk Sb q hqx, hqSb]
                have hy_qy : yb (pairY q) = true := by
                  simp [yb, patchPrefix, hqy, hz_Y, targetFun, hT_W.trans hW_sub hqT, hqSa]
                have hy_px : yb (pairX p) = false := by
                  simp [yb, patchPrefix, hpx, pairPref_pairX hk Sb p hpx, hpSb]
                exact hbad yb ⟨pairX p, hy_px⟩ ⟨q, hy_qx, hy_qy⟩
              | 2 =>
                have hpl := hm2 (Fin.ext hmv) p (hT_sub hpT)
                have hql := hm2 (Fin.ext hmv) q (hT_sub hqT)
                have hpx : ¬ (π.symm (pairX p)).val < k := fun hm =>
                  hpl.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                have hpy : (π.symm (pairY p)).val < k := (Finset.mem_filter.mp hpl.2).2
                have hqx : ¬ (π.symm (pairX q)).val < k := fun hm =>
                  hql.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                have hy_px : yb (pairX p) = true := by
                  simp [yb, patchPrefix, hpx, hz_X, targetFun, hT_W.trans hW_sub hpT, hpSa]
                have hy_py : yb (pairY p) = true := by
                  simp [yb, patchPrefix, hpy, pairPref_pairY hk Sb p hpy, hpSb]
                have hy_qx : yb (pairX q) = false := by
                  simp [yb, patchPrefix, hqx, hz_X, targetFun, hT_W.trans hW_sub hqT, hqSa]
                exact hbad yb ⟨pairX q, hy_qx⟩ ⟨p, hy_px, hy_py⟩
              | _ + 3 => have := mode.isLt; omega
          have hval := congrFun hce z
          unfold cofactor at hval
          rw [heval, heval, hev_a, hev_b] at hval
          cases hval
        by_cases hp1 : p ∈ S₁
        · have hp2 : p ∉ S₂ := fun h => hp_diff (propext (iff_of_true hp1 h))
          exact hsymm_cof S₁ S₂ hS₁ hS₂ hp1 hp2
        · have hp2 : p ∈ S₂ := by
            by_contra h2; exact hp_diff (propext (iff_of_false hp1 h2))
          exact fun h => hsymm_cof S₂ S₁ hS₂ hS₁ hp2 hp1 h.symm
      have hinj_pref : Set.InjOn (pairPref π k hk) ℱ := fun S₁ hS₁ S₂ hS₂ heq => by
        by_contra hne
        exact (hsep S₁ hS₁ S₂ hS₂ hne).1 heq
      have hcard_pref : (ℱ.image (pairPref π k hk)).card = (2 * t).choose t := by
        rw [Finset.card_image_of_injOn hinj_pref, hF_card]
      calc 2 ^ t ≤ (2 * t).choose t := pow2_le_two_mul_choose t
        _ = (ℱ.image (pairPref π k hk)).card := hcard_pref.symm
        _ ≤ G.size := by
          apply obdd_size_ge_fooling_set hwo hk
          intro α hα β hβ hne
          obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hα
          obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hβ
          have hSne : S₁ ≠ S₂ := fun h => hne (by rw [h])
          exact (hsep S₁ hS₁ S₂ hS₂ hSne).2
    have hwin : ∀ (w₀ : Nat) (W : Finset (Fin m)),
        t ≤ w₀ → w₀ + t ≤ L → 6 * t ≤ W.card → W ⊆ sp →
        (∀ p ∈ W, w₀ ≤ p.val + 1 ∧ p.val + 1 ≤ w₀ + R) →
        2 ^ t ≤ G.size := by
      intro w₀ W hw_lo hw_hi hW_card hW_sub hW_win
      let W₀ := W.filter fun i => pairX i ∈ leftVars π k ∧ pairY i ∈ leftVars π k
      let W₁' := W.filter fun i => pairX i ∈ leftVars π k ∧ pairY i ∉ leftVars π k
      let W₂' := W.filter fun i => pairX i ∉ leftVars π k ∧ pairY i ∈ leftVars π k
      have hsub_mode : W ⊆ W₀ ∪ W₁' ∪ W₂' := fun i hi => by
        have hisp := hW_sub hi
        have hmem := (Finset.mem_filter.mp hisp).2
        by_cases hx : pairX i ∈ leftVars π k <;> by_cases hy : pairY i ∈ leftVars π k
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hx, hy⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hx, hy⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hx, hy⟩)
        · rcases hmem with h1 | h2 <;> exact absurd (by assumption) (by assumption)
      have hsum_mode : 6 * t ≤ W₀.card + W₁'.card + W₂'.card := by
        calc 6 * t ≤ W.card := hW_card
          _ ≤ (W₀ ∪ W₁' ∪ W₂').card := Finset.card_le_card hsub_mode
          _ ≤ (W₀ ∪ W₁').card + W₂'.card := Finset.card_union_le _ _
          _ ≤ W₀.card + W₁'.card + W₂'.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      rcases (by omega : 2 * t ≤ W₀.card ∨ 2 * t ≤ W₁'.card ∨ 2 * t ≤ W₂'.card) with
          hc0 | hc1 | hc2
      · exact hwin_mode w₀ W 0 W₀ hw_lo hw_hi hc0 (Finset.filter_subset _ _) hW_sub hW_win
          (fun _ i hi => (Finset.mem_filter.mp hi).2) (fun h => by cases h) (fun h => by cases h)
      · exact hwin_mode w₀ W 1 W₁' hw_lo hw_hi hc1 (Finset.filter_subset _ _) hW_sub hW_win
          (fun h => by cases h) (fun _ i hi => (Finset.mem_filter.mp hi).2) (fun h => by cases h)
      · exact hwin_mode w₀ W 2 W₂' hw_lo hw_hi hc2 (Finset.filter_subset _ _) hW_sub hW_win
          (fun h => by cases h) (fun h => by cases h) (fun _ i hi => (Finset.mem_filter.mp hi).2)
    by_cases hgap : L - t ≤ t + R
    · have hW12 : 18 * t ≤ W₁.card + W₂.card := by
        have hsub12 : sp \ (A_lo ∪ A_hi) ⊆ W₁ ∪ W₂ := fun p hp => by
          rw [Finset.mem_sdiff] at hp
          have h1 : t ≤ p.val + 1 := by
            by_contra hlt
            exact hp.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
          have h2 : p.val + 1 ≤ m - t := by
            by_contra hlt
            exact hp.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
          by_cases hw1 : p.val + 1 ≤ t + R
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, h1, hw1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, by omega, by omega⟩)
        have hdiff_le : L - (A_lo.card + A_hi.card) ≤ (sp \ (A_lo ∪ A_hi)).card := by
          have h1 : (sp \ (A_lo ∪ A_hi)).card + (A_lo ∪ A_hi).card ≥ sp.card := by
            calc sp.card ≤ (sp \ (A_lo ∪ A_hi) ∪ (A_lo ∪ A_hi)).card :=
                Finset.card_le_card fun p hp => by
                  by_cases hm : p ∈ A_lo ∪ A_hi
                  · exact Finset.mem_union_right _ hm
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hm⟩)
              _ ≤ (sp \ (A_lo ∪ A_hi)).card + (A_lo ∪ A_hi).card := Finset.card_union_le _ _
          have h2 : (A_lo ∪ A_hi).card ≤ A_lo.card + A_hi.card := Finset.card_union_le _ _
          omega
        have hle := (Finset.card_le_card hsub12).trans (Finset.card_union_le W₁ W₂)
        omega
      rcases (by omega : 6 * t ≤ W₁.card ∨ 6 * t ≤ W₂.card) with hw1 | hw2
      · exact hwin t W₁ le_rfl (by omega) hw1 (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2)
      · exact hwin (L - t) W₂ (by omega) (by omega) hw2 (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2)
    · rcases (by omega : 6 * t ≤ W₁.card ∨ 6 * t ≤ W₂.card ∨ 6 * t ≤ W₃.card) with
          hw1 | hw2 | hw3
      · exact hwin t W₁ le_rfl (by omega) hw1 (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2)
      · exact hwin (L - t) W₂ (by omega) (by omega) hw2 (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2)
      · exact hwin (t + R) W₃ (by omega) (by omega) hw3 (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2)

/-- Order-independent OBDD exponential lower bound for `evalPair m`: every well-ordered OBDD
under EVERY ordering `π` has size at least `2 ^ (m / 72)`. -/
theorem evalPair_obdd_lb (m : Nat) (π : Equiv.Perm (Fin (2 * m))) (G : OBDD (2 * m))
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = evalPair m z) :
    2 ^ (m / 72) ≤ G.size :=
  evalPairPartial_obdd_lb m (evalPair m) (fun _ _ => rfl) (fun z _ ⟨i, hix, hiy⟩ => by
    unfold evalPair
    have hf : decide (∀ j : Fin m, z (pairX j) = !(z (pairY j))) = false :=
      decide_eq_false fun hall => by have := hall i; rw [hix, hiy] at this; cases this
    rw [hf, Bool.false_and]) π G hwo heval

private theorem pow2_le_linear_pair_shift : ∀ k : Nat, 288 * (13 + k) + 289 ≤ 2 ^ (13 + k)
  | 0 => by decide
  | k + 1 => by
    have ih := pow2_le_linear_pair_shift k
    calc 288 * (13 + (k + 1)) + 289 = (288 * (13 + k) + 289) + 288 := by omega
      _ ≤ 2 * (288 * (13 + k) + 289) := by omega
      _ ≤ 2 * 2 ^ (13 + k) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (13 + (k + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]

/-- Generalized order-independent ZDD exponential lower bound for `evalPair m`. -/
theorem evalPairPartial_zdd_lb (m : Nat) (f : (Fin (2 * m) → Bool) → Bool)
    (hpair : ∀ z, (∀ i : Fin m, z (pairX i) = !(z (pairY i))) → f z = evalPair m z)
    (hbad : ∀ z, (∃ j, z j = false) → (∃ i : Fin m, z (pairX i) = true ∧ z (pairY i) = true) →
      f z = false)
    (π : Equiv.Perm (Fin (2 * m))) :
    2 ^ (m / 72) ≤ 1 + (2 * m + 1) * zddSize π f ∧
    (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π f) := by
  have hc := canonicalOBDD_spec π f
  have hobdd := evalPairPartial_obdd_lb m f hpair hbad π (canonicalOBDD π f) hc.1.wellOrdered hc.2
  have hlem := nakamura24_lemma2_obdd_le_zdd π f
  refine ⟨Nat.le_trans hobdd hlem.1, fun hm => ?_⟩
  set a := m / 144
  have ha13 : 13 ≤ a := by omega
  have hpow : 288 * a + 289 ≤ 2 ^ a := by
    have h := pow2_le_linear_pair_shift (a - 13)
    rwa [Nat.add_sub_of_le ha13] at h
  have hm_ub : 2 * m + 2 ≤ 288 * a + 289 := by omega
  have ha2 : a + a ≤ m / 72 := by omega
  have hpow2 : 2 ^ a * 2 ^ a ≤ 2 ^ (m / 72) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) ha2
  have hcomb := Nat.le_trans hobdd hlem.1
  by_contra hlt
  have hlt' : zddSize π f + 1 ≤ 2 ^ a := by omega
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
  have h1 : 1 + (2 * m + 1) * zddSize π f < (2 * m + 2) * 2 ^ a := by
    nlinarith
  have h2 : (2 * m + 2) * 2 ^ a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_right _ (Nat.le_trans hm_ub hpow)
  omega

/-- Order-independent ZDD exponential lower bound for `evalPair m`: every well-ordered ZDD
under EVERY ordering `π` satisfies `2 ^ (m / 144) ≤ zddSize π (evalPair m)` for `1872 ≤ m`. -/
theorem evalPair_zdd_lb (m : Nat) (π : Equiv.Perm (Fin (2 * m))) :
    2 ^ (m / 72) ≤ 1 + (2 * m + 1) * zddSize π (evalPair m) ∧
    (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (evalPair m)) :=
  evalPairPartial_zdd_lb m (evalPair m) (fun _ _ => rfl) (fun z _ ⟨i, hix, hiy⟩ => by
    unfold evalPair
    have hf : decide (∀ j : Fin m, z (pairX j) = !(z (pairY j))) = false :=
      decide_eq_false fun hall => by have := hall i; rw [hix, hiy] at this; cases this
    rw [hf, Bool.false_and]) π


/-! ## Section 5: Order Restriction & Projection Transfers (`projZDD`, `projOBDD`) -/

/-- Extends an assignment `x : Fin n → Bool` along `emb : Fin n → Fin N` with `false` on all
variables outside `Set.range emb`. -/
noncomputable def padZero {n N : Nat} (emb : Fin n → Fin N) (x : Fin n → Bool) : Fin N → Bool :=
  fun j => if h : ∃ i : Fin n, emb i = j then x (Classical.choose h) else false

/-- Evaluating `padZero emb x` at an embedded coordinate `emb i` recovers `x i`. -/
@[simp] theorem padZero_apply {n N : Nat} {emb : Fin n → Fin N} (hemb : Function.Injective emb)
    (x : Fin n → Bool) (i : Fin n) : padZero emb x (emb i) = x i := by
  unfold padZero
  have hex : ∃ i' : Fin n, emb i' = emb i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg x (hemb (Classical.choose_spec hex))

/-- Outside the range of `emb`, `padZero emb x` evaluates to `false`. -/
theorem padZero_not_mem {n N : Nat} {emb : Fin n → Fin N} (x : Fin n → Bool) {j : Fin N}
    (hj : ∀ i : Fin n, emb i ≠ j) : padZero emb x j = false := by
  unfold padZero
  have hex : ¬ ∃ i : Fin n, emb i = j := fun ⟨i, hi⟩ => hj i hi
  simp only [hex, ↓reduceDIte]

/-- Zero-padded Boolean function `extendZero emb f`: checks `f` on `emb`-coordinates and requires
all non-`emb` bits to be `false`. -/
def extendZero {n N : Nat} (emb : Fin n → Fin N) (f : (Fin n → Bool) → Bool) :
    (Fin N → Bool) → Bool :=
  fun y => f (fun i => y (emb i)) && decide (∀ j : Fin N, y j = true → ∃ i : Fin n, emb i = j)

/-- `extendZero emb f` evaluated at `padZero emb x` equals `f x`. -/
@[simp] theorem extendZero_padZero {n N : Nat} {emb : Fin n → Fin N}
    (hemb : Function.Injective emb) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    extendZero emb f (padZero emb x) = f x := by
  unfold extendZero
  have hfun : (fun i => padZero emb x (emb i)) = x := funext (padZero_apply hemb x)
  have hzero : ∀ j : Fin N, padZero emb x j = true → ∃ i : Fin n, emb i = j := by
    intro j hj
    by_contra hno
    push Not at hno
    rw [padZero_not_mem x hno] at hj
    cases hj
  have hd : decide (∀ j : Fin N, padZero emb x j = true → ∃ i : Fin n, emb i = j) = true :=
    decide_eq_true_eq.mpr hzero
  rw [hfun, hd, Bool.and_true]

/-- `supportSet (padZero emb x)` equals the image of `supportSet x` under `emb`. -/
theorem supportSet_padZero {n N : Nat} {emb : Fin n → Fin N} (hemb : Function.Injective emb)
    (x : Fin n → Bool) : supportSet (padZero emb x) = (supportSet x).image emb := by
  ext j
  simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hj
    by_cases hex : ∃ i : Fin n, emb i = j
    · obtain ⟨i, rfl⟩ := hex
      rw [padZero_apply hemb] at hj
      exact ⟨i, hj, rfl⟩
    · push Not at hex
      rw [padZero_not_mem x hex] at hj
      cases hj
  · rintro ⟨i, hi, rfl⟩
    rw [padZero_apply hemb]
    exact hi

/-- Conditioning characterization along zero-padded embeddings `padZero emb x`. -/
theorem condFun_familyToBool_padZero {n N : Nat} {emb : Fin n → Fin N}
    (hemb : Function.Injective emb) (Y Y' : Finset (Fin N)) (F : SetFamily N)
    (hrest : ∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin n, emb i ≠ j) (x : Fin n → Bool) :
    condFun Y Y' (familyToBool F) (padZero emb x) = true ↔
      (supportSet x).image emb ∪ Y ∈ F := by
  have heq : padZero emb x = famAssign (supportSet (padZero emb x)) :=
    (famAssign_supportSet (padZero emb x)).symm
  rw [heq, condFun_familyToBool_iff, supportSet_padZero hemb x]
  have hdisj : Disjoint ((supportSet x).image emb) (Y ∪ Y') := by
    rw [Finset.disjoint_left]
    intro j hj hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact (hrest (emb i)).mp (Finset.mem_union.mp hy) i rfl
  simp [hdisj]

/-- Ranks in `Fin N` occupied by `emb`-variables under ordering `πN`. -/
def embRankSet {n N : Nat} (emb : Fin n → Fin N) (πN : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.image fun i : Fin n => πN.symm (emb i)

/-- Cardinality of `embRankSet emb πN` equals `n` when `emb` is injective. -/
theorem embRankSet_card {n N : Nat} (emb : Fin n → Fin N) (hemb : Function.Injective emb)
    (πN : Equiv.Perm (Fin N)) : (embRankSet emb πN).card = n := by
  unfold embRankSet
  rw [Finset.card_image_of_injective Finset.univ (fun a b h => hemb (πN.symm.injective h)),
    Finset.card_univ, Fintype.card_fin]

/-- Equivalence `Fin n ≃ ↥(embRankSet emb πN)` sending `i` to `πN⁻¹ (emb i)`. -/
noncomputable def embVarPosEquiv {n N : Nat} (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) :
    Fin n ≃ ↥(embRankSet emb πN) where
  toFun i := ⟨πN.symm (emb i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  invFun r := Classical.choose (Finset.mem_image.mp r.2)
  left_inv i := by
    have hr : πN.symm (emb i) ∈ embRankSet emb πN :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact hemb (πN.symm.injective (Classical.choose_spec (Finset.mem_image.mp hr)).2)
  right_inv r := by
    apply Subtype.ext
    exact (Classical.choose_spec (Finset.mem_image.mp r.2)).2

/-- Restricted variable ordering `π : Equiv.Perm (Fin n)` induced by restricting `πN` to
`Set.range emb`. -/
noncomputable def restrictOrder {n N : Nat} (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) : Equiv.Perm (Fin n) :=
  ((embRankSet emb πN).orderIsoOfFin (embRankSet_card emb hemb πN)).toEquiv.trans
    (embVarPosEquiv emb hemb πN).symm

/-- `restrictOrder` preserves the relative order of variable positions in `πN`. -/
theorem restrictOrder_rank_lt_iff {n N : Nat} (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (i₁ i₂ : Fin n) :
    ((restrictOrder emb hemb πN).symm i₁).val < ((restrictOrder emb hemb πN).symm i₂).val ↔
      (πN.symm (emb i₁)).val < (πN.symm (emb i₂)).val := by
  let iso := (embRankSet emb πN).orderIsoOfFin (embRankSet_card emb hemb πN)
  have h1 : (restrictOrder emb hemb πN).symm i₁ < (restrictOrder emb hemb πN).symm i₂ ↔
      embVarPosEquiv emb hemb πN i₁ < embVarPosEquiv emb hemb πN i₂ := by
    change iso.symm (embVarPosEquiv emb hemb πN i₁) <
      iso.symm (embVarPosEquiv emb hemb πN i₂) ↔ _
    exact iso.symm.lt_iff_lt
  have h2 : embVarPosEquiv emb hemb πN i₁ < embVarPosEquiv emb hemb πN i₂ ↔
      (πN.symm (emb i₁)).val < (πN.symm (emb i₂)).val := Iff.rfl
  exact (Fin.lt_def.symm.trans h1).trans h2

/-- Action of `emb ∘ restrictOrder emb hemb πN` via the order isomorphism `Fin n ≃o embRankSet`. -/
theorem emb_restrictOrder_apply {n N : Nat} (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (k : Fin n) :
    emb (restrictOrder emb hemb πN k) =
      πN ((embRankSet emb πN).orderIsoOfFin (embRankSet_card emb hemb πN) k).1 := by
  let iso := (embRankSet emb πN).orderIsoOfFin (embRankSet_card emb hemb πN)
  have h1 : embVarPosEquiv emb hemb πN ((embVarPosEquiv emb hemb πN).symm (iso k)) = iso k :=
    (embVarPosEquiv emb hemb πN).apply_symm_apply (iso k)
  have h2 : (embVarPosEquiv emb hemb πN ((embVarPosEquiv emb hemb πN).symm (iso k))).1 =
      (iso k).1 := congrArg Subtype.val h1
  change πN.symm (emb (restrictOrder emb hemb πN k)) = (iso k).1 at h2
  rw [← h2, πN.apply_symm_apply]

/-- Preimage projection `Fin N → Fin n` returning `i` on `emb i` (total fallback `0` if `n > 0`). -/
noncomputable def projVar {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N) (v : Fin N) : Fin n :=
  if h : ∃ i : Fin n, emb i = v then Classical.choose h else ⟨0, hn⟩

/-- `projVar hn emb` inverts `emb` on all elements `i : Fin n`. -/
@[simp] theorem projVar_emb {n N : Nat} (hn : 0 < n) {emb : Fin n → Fin N}
    (hemb : Function.Injective emb) (i : Fin n) : projVar hn emb (emb i) = i := by
  unfold projVar
  have hex : ∃ i' : Fin n, emb i' = emb i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hemb (Classical.choose_spec hex)

/-- `emb` is a right inverse of `projVar` on `Set.range emb`. -/
theorem emb_projVar {n N : Nat} (hn : 0 < n) {emb : Fin n → Fin N} {v : Fin N}
    (hv : ∃ i : Fin n, emb i = v) : emb (projVar hn emb v) = v := by
  unfold projVar
  simp only [hv, ↓reduceDIte]
  exact Classical.choose_spec hv

/-- Maps a single `BDDNode N` to `BDDNode n` by projecting branch variables via `projVar`. -/
noncomputable def mapProjNode {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N) :
    BDDNode N → BDDNode n
  | .sink b => .sink b
  | .branch v lo hi => .branch (projVar hn emb v) lo hi

/-- Projects a `ZDD N` whose branch variables all lie in `Set.range emb` to a `ZDD n`. -/
noncomputable def projZDD {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N) (G : ZDD N) : ZDD n :=
  { nodes := G.nodes.map (mapProjNode hn emb)
    root := G.root }

/-- Projecting a well-ordered `ZDD N` whose variables lie in `Set.range emb` preserves well-ordering. -/
theorem projZDD_wellOrdered {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (G : ZDD N)
    (hwo : WellOrderedZDD πN G)
    (hvars : ∀ u (hu : u < G.nodes.length) v lo hi,
      G.nodes[u] = .branch v lo hi → ∃ i, emb i = v) :
    WellOrderedZDD (restrictOrder emb hemb πN) (projZDD hn emb G) := by
  let π := restrictOrder emb hemb πN
  have hnodes : ∀ (u : Nat) (hu : u < G.nodes.length) w l r, G.nodes[u] = .branch w l r →
      l < G.nodes.length ∧ r < G.nodes.length ∧
      (π.symm (projVar hn emb w)).val < idxRank π (projZDD hn emb G).nodes l ∧
      (π.symm (projVar hn emb w)).val < idxRank π (projZDD hn emb G).nodes r := by
    intro u hu w l r hnd
    have hc := hwo.nodes_wo u hu w l r hnd
    have hw := hvars u hu w l r hnd
    have hchild_lt : ∀ c (hc_lt : c < G.nodes.length), (πN.symm w).val < idxRank πN G.nodes c →
        (π.symm (projVar hn emb w)).val < idxRank π (projZDD hn emb G).nodes c := by
      intro c hc_lt hrk
      have hlen_p : c < (G.nodes.map (mapProjNode hn emb)).length := by simpa using hc_lt
      change (π.symm (projVar hn emb w)).val < idxRank π (G.nodes.map (mapProjNode hn emb)) c
      rw [idxRank_getElem π _ c hlen_p, List.getElem_map]
      cases hcnd : G.nodes[c] with
      | sink b =>
        simp only [mapProjNode, nodeRank]
        exact (π.symm (projVar hn emb w)).isLt
      | branch vc lc rc =>
        have hvc := hvars c hc_lt vc lc rc hcnd
        rw [idxRank_getElem πN G.nodes c hc_lt, hcnd] at hrk
        simp only [mapProjNode, nodeRank] at hrk ⊢
        rw [restrictOrder_rank_lt_iff emb hemb πN]
        rw [emb_projVar hn hw, emb_projVar hn hvc]
        exact hrk
    exact ⟨hc.1, hc.2.1, hchild_lt l hc.1 hc.2.2.1, hchild_lt r hc.2.1 hc.2.2.2⟩
  refine ⟨by simpa [projZDD] using hwo.root_lt, ?_⟩
  intro u hu w l r hnd
  have hu' : u < G.nodes.length := by simpa [projZDD] using hu
  have hu_map : u < (G.nodes.map (mapProjNode hn emb)).length := by simpa using hu'
  change (G.nodes.map (mapProjNode hn emb))[u]'hu_map = .branch w l r at hnd
  rw [List.getElem_map] at hnd
  cases horig : G.nodes[u] with
  | sink b => rw [horig] at hnd; simp [mapProjNode] at hnd
  | branch v lo hi =>
    rw [horig] at hnd
    simp only [mapProjNode, BDDNode.branch.injEq] at hnd
    rcases hnd with ⟨rfl, rfl, rfl⟩
    have hc := hnodes u hu' v lo hi horig
    exact ⟨by simpa [projZDD] using hc.1, by simpa [projZDD] using hc.2.1, hc.2.2.1, hc.2.2.2⟩

private theorem projZDD_rank_lt_iff {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (nodes : List (BDDNode N))
    (hvars : ∀ u (hu : u < nodes.length) v lo hi, nodes[u] = .branch v lo hi → ∃ i, emb i = v)
    (u : Nat) (hu : u < nodes.length) (i : Fin n) :
    ((restrictOrder emb hemb πN).symm i).val <
      idxRank (restrictOrder emb hemb πN) (projZDD hn emb ⟨nodes, 0⟩).nodes u ↔
      (πN.symm (emb i)).val < idxRank πN nodes u := by
  let π := restrictOrder emb hemb πN
  have hu' : u < (nodes.map (mapProjNode hn emb)).length := by simpa using hu
  change ((π.symm i).val < idxRank π (nodes.map (mapProjNode hn emb)) u) ↔ _
  rw [idxRank_getElem π _ u hu', idxRank_getElem πN nodes u hu, List.getElem_map]
  cases hnd : nodes[u] with
  | sink _ =>
    simp only [mapProjNode, nodeRank]
    exact ⟨fun _ => (πN.symm (emb i)).isLt, fun _ => (π.symm i).isLt⟩
  | branch v lo hi =>
    have hv := hvars u hu v lo hi hnd
    simp only [mapProjNode, nodeRank]
    rw [restrictOrder_rank_lt_iff emb hemb πN, emb_projVar hn hv]

private theorem zerosInRange_proj_top {n N : Nat} (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N))
    (nodes : List (BDDNode N))
    (hvars : ∀ u (hu : u < nodes.length) v lo hi, nodes[u] = .branch v lo hi → ∃ i, emb i = v)
    (hn : 0 < n) (u : Nat) (hu : u < nodes.length) (x : Fin n → Bool) :
    zerosInRange (restrictOrder emb hemb πN) 0
      (idxRank (restrictOrder emb hemb πN) (projZDD hn emb ⟨nodes, 0⟩).nodes u) x =
    zerosInRange πN 0 (idxRank πN nodes u) (padZero emb x) := by
  let π := restrictOrder emb hemb πN
  rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
  constructor
  · intro h j _ hj_hi
    by_cases hex : ∃ i : Fin n, emb i = j
    · obtain ⟨i, rfl⟩ := hex
      rw [padZero_apply hemb]
      exact h i (Nat.zero_le _) ((projZDD_rank_lt_iff hn emb hemb πN nodes hvars u hu i).mpr hj_hi)
    · push Not at hex
      exact padZero_not_mem x hex
  · intro h i _ hi_hi
    rw [← padZero_apply hemb x i]
    exact h (emb i) (Nat.zero_le _) ((projZDD_rank_lt_iff hn emb hemb πN nodes hvars u hu i).mp hi_hi)

private theorem zerosInRange_proj_succ {n N : Nat} (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N))
    (nodes : List (BDDNode N))
    (hvars : ∀ u (hu : u < nodes.length) v lo hi, nodes[u] = .branch v lo hi → ∃ i, emb i = v)
    (hn : 0 < n) (p u : Nat) (hp : p < nodes.length) (hu : u < nodes.length)
    (vp : Fin N) (lp rp : Nat) (hndp : nodes[p] = .branch vp lp rp)
    (x : Fin n → Bool) :
    zerosInRange (restrictOrder emb hemb πN)
      (((restrictOrder emb hemb πN).symm (projVar hn emb vp)).val + 1)
      (idxRank (restrictOrder emb hemb πN) (projZDD hn emb ⟨nodes, 0⟩).nodes u) x =
    zerosInRange πN ((πN.symm vp).val + 1) (idxRank πN nodes u) (padZero emb x) := by
  let π := restrictOrder emb hemb πN
  have hvp := hvars p hp vp lp rp hndp
  have hlo_iff : ∀ i : Fin n,
      (π.symm (projVar hn emb vp)).val + 1 ≤ (π.symm i).val ↔
        (πN.symm vp).val + 1 ≤ (πN.symm (emb i)).val := by
    intro i
    change (π.symm (projVar hn emb vp)).val < (π.symm i).val ↔
      (πN.symm vp).val < (πN.symm (emb i)).val
    rw [restrictOrder_rank_lt_iff emb hemb πN, emb_projVar hn hvp]
  rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
  constructor
  · intro h j hj_lo hj_hi
    by_cases hex : ∃ i : Fin n, emb i = j
    · obtain ⟨i, rfl⟩ := hex
      rw [padZero_apply hemb]
      exact h i ((hlo_iff i).mpr hj_lo)
        ((projZDD_rank_lt_iff hn emb hemb πN nodes hvars u hu i).mpr hj_hi)
    · push Not at hex
      exact padZero_not_mem x hex
  · intro h i hi_lo hi_hi
    rw [← padZero_apply hemb x i]
    exact h (emb i) ((hlo_iff i).mp hi_lo)
      ((projZDD_rank_lt_iff hn emb hemb πN nodes hvars u hu i).mp hi_hi)

private theorem projZDD_evalLocal_aux {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (nodes : List (BDDNode N))
    (hwo : WellOrderedNodes πN nodes)
    (hvars : ∀ u (hu : u < nodes.length) v lo hi, nodes[u] = .branch v lo hi → ∃ i, emb i = v)
    (hwo_p : WellOrderedNodes (restrictOrder emb hemb πN) (projZDD hn emb ⟨nodes, 0⟩).nodes) :
    ∀ (d u : Nat), u < nodes.length → N - idxRank πN nodes u ≤ d → ∀ (x : Fin n → Bool),
      evalZDDLocal (restrictOrder emb hemb πN) (projZDD hn emb ⟨nodes, 0⟩).nodes u x =
        evalZDDLocal πN nodes u (padZero emb x)
  | 0, u, hu, hd, x => by
    have hrk : idxRank πN nodes u = N := by have := idxRank_le πN nodes u; omega
    cases hnd : nodes[u] with
    | sink b =>
      have hget : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hget' : (projZDD hn emb ⟨nodes, 0⟩).nodes[u]? = some (.sink b) := by
        dsimp [projZDD]; rw [List.getElem?_map, hget]; rfl
      rw [evalZDDLocal_sink _ _ u b hget', evalZDDLocal_sink _ _ u b hget]
    | branch v lo hi =>
      rw [idxRank_getElem πN nodes u hu, hnd] at hrk
      have hlt := (πN.symm v).isLt; simp [nodeRank] at hrk; omega
  | d + 1, u, hu, hd, x => by
    cases hnd : nodes[u] with
    | sink b =>
      have hget : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hget' : (projZDD hn emb ⟨nodes, 0⟩).nodes[u]? = some (.sink b) := by
        dsimp [projZDD]; rw [List.getElem?_map, hget]; rfl
      rw [evalZDDLocal_sink _ _ u b hget', evalZDDLocal_sink _ _ u b hget]
    | branch v lo hi =>
      have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hget' : (projZDD hn emb ⟨nodes, 0⟩).nodes[u]? =
          some (.branch (projVar hn emb v) lo hi) := by
        dsimp [projZDD]; rw [List.getElem?_map, hget]; rfl
      have hc := hwo u hu v lo hi hnd
      have hv := hvars u hu v lo hi hnd
      have hev_v : padZero emb x v = x (projVar hn emb v) := by
        conv_lhs => rw [← emb_projVar hn hv]
        exact padZero_apply hemb x _
      rw [evalZDDLocal_branch hwo_p hget', evalZDDLocal_branch hwo hget, ← hev_v]
      rw [idxRank_getElem πN nodes u hu, hnd] at hd; simp only [nodeRank] at hd
      cases hx : padZero emb x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold evalZDDNodeAt
        rw [zerosInRange_proj_succ emb hemb πN nodes hvars hn u lo hu hc.1 v lo hi hnd x]
        rw [projZDD_evalLocal_aux hn emb hemb πN nodes hwo hvars hwo_p d lo hc.1 (by omega) x]
      · simp only [↓reduceIte]
        unfold evalZDDNodeAt
        rw [zerosInRange_proj_succ emb hemb πN nodes hvars hn u hi hu hc.2.1 v lo hi hnd x]
        rw [projZDD_evalLocal_aux hn emb hemb πN nodes hwo hvars hwo_p d hi hc.2.1 (by omega) x]

/-- Exact evaluation theorem for `projZDD` on `padZero emb x`. -/
theorem projZDD_eval {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (G : ZDD N)
    (hwo : WellOrderedZDD πN G)
    (hvars : ∀ u (hu : u < G.nodes.length) v lo hi, G.nodes[u] = .branch v lo hi → ∃ i, emb i = v)
    (x : Fin n → Bool) :
    evalZDD (restrictOrder emb hemb πN) (projZDD hn emb G) x = evalZDD πN G (padZero emb x) := by
  have hwo_p := projZDD_wellOrdered hn emb hemb πN G hwo hvars
  unfold evalZDD evalZDDNode evalZDDNodeAt
  change (zerosInRange (restrictOrder emb hemb πN) 0
      (idxRank (restrictOrder emb hemb πN) (projZDD hn emb ⟨G.nodes, 0⟩).nodes G.root) x &&
    evalZDDLocal (restrictOrder emb hemb πN) (projZDD hn emb ⟨G.nodes, 0⟩).nodes G.root x) = _
  rw [zerosInRange_proj_top emb hemb πN G.nodes hvars hn G.root hwo.root_lt x]
  exact congrArg (_ && ·)
    (projZDD_evalLocal_aux hn emb hemb πN G.nodes hwo.nodes_wo hvars hwo_p.nodes_wo
      N G.root hwo.root_lt (by omega) x)

/-- Conditioning + projection upper bound for ZDD sizes: conditioning `(Y, Y')` on `f` and
restricting to `emb`-variables shrinks `zddSize` to at most `zddSize πN f + 1`. -/
theorem condZDD_transfer_zddSize {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (Y Y' : Finset (Fin N))
    (hrest : ∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin n, emb i ≠ j)
    (πN : Equiv.Perm (Fin N)) (f : (Fin N → Bool) → Bool) :
    zddSize (restrictOrder emb hemb πN) (fun x => condFun Y Y' f (padZero emb x)) ≤
      zddSize πN f + 1 := by
  have hcan := canonicalZDD_spec πN f
  let Zc := condZDD πN Y Y' (canonicalZDD πN f)
  have hcs : IsReducedZDD πN Zc ∧
      (∀ x, evalZDD πN Zc x = condFun Y Y' (evalZDD πN (canonicalZDD πN f)) x) ∧
      Zc.size ≤ (canonicalZDD πN f).size + 1 :=
    condZDD_spec (Y := Y) (Y' := Y') hcan.1.wellOrdered
  have hvars : ∀ u (hu : u < Zc.nodes.length) v lo hi,
      Zc.nodes[u] = .branch v lo hi → ∃ i, emb i = v := by
    intro u hu v lo hi hnd
    have hnb := condZDD_no_branch_in hcan.1.wellOrdered u hu v lo hi hnd
    by_contra hnone
    have hmem := (hrest v).mpr (fun i hi => hnone ⟨i, hi⟩)
    rcases hmem with hy | hy'
    · exact hnb.1 hy
    · exact hnb.2 hy'
  let Zp := projZDD hn emb Zc
  have hwo_p := projZDD_wellOrdered hn emb hemb πN Zc hcs.1.wellOrdered hvars
  have hev_p : ∀ x, evalZDD (restrictOrder emb hemb πN) Zp x = condFun Y Y' f (padZero emb x) := by
    intro x
    rw [projZDD_eval hn emb hemb πN Zc hcs.1.wellOrdered hvars x]
    rw [hcs.2.1 (padZero emb x)]
    congr 1; funext y; exact hcan.2 y
  have hsz : zddSize (restrictOrder emb hemb πN) (fun x => condFun Y Y' f (padZero emb x)) ≤ Zp.size :=
    zddSize_le_of_wellOrdered hwo_p hev_p
  have hzp : Zp.size = Zc.size := by simp [Zp, projZDD, ZDD.size]
  have hc_le : Zc.size ≤ (canonicalZDD πN f).size + 1 := hcs.2.2
  have hcan_sz : (canonicalZDD πN f).size = zddSize πN f := rfl
  omega

/-- Variable-independence invariant along well-ordered OBDD evaluation (`evalNode`). -/
theorem evalNode_update_of_lt_idxRank {N : Nat} {πN : Equiv.Perm (Fin N)}
    {nodes : List (BDDNode N)} (hwo : WellOrderedNodes πN nodes) {u : Nat} (hu : u < nodes.length)
    {w : Fin N} (hw : (πN.symm w).val < idxRank πN nodes u) (x : Fin N → Bool) (val : Bool) :
    evalNode nodes u (Function.update x w val) = evalNode nodes u x := by
  refine evalNode_eq_of_agree_ge_rank hwo (N - idxRank πN nodes u) u hu _ x (le_rfl) ?_
  intro j hj
  have hne : j ≠ w := by intro h; subst h; omega
  simp [Function.update, hne]

/-- In a reduced OBDD, any branch variable `v` at a reachable node `u` is a genuine `DependsOn`
variable of `evalNode G.nodes r` for every ancestor `r` reaching `u`. -/
theorem reachable_branch_dependsOn {N : Nat} {πN : Equiv.Perm (Fin N)} {G : OBDD N}
    (hred : IsReduced πN G) {r u : Nat} (hr : r < G.nodes.length)
    (hru : Reachable G.nodes r u) (hu : u < G.nodes.length) {v : Fin N} {lo hi : Nat}
    (hnd : G.nodes[u] = .branch v lo hi) :
    DependsOn (evalNode G.nodes r) v := by
  induction hru using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact reduced_branch_dependsOn hred.wellOrdered.nodes_wo hred.noRedundant hred.noDuplicate hu hnd
  | @head a mid hstep hrest ih =>
    have ha := step_lt_and_rank hred.wellOrdered.nodes_wo hstep
    obtain ⟨x, hx⟩ := ih ha.2.1
    cases hstep with
    | lo hget =>
      rename_i w h'
      have ha_nd : G.nodes[a] = .branch w mid h' := by
        rw [List.getElem?_eq_getElem ha.1] at hget; exact Option.some.inj hget
      have hc := hred.wellOrdered.nodes_wo a ha.1 w mid h' ha_nd
      have hrk_mid := (reachable_lt_and_rank_le hred.wellOrdered.nodes_wo ha.2.1 hrest).2
      rw [idxRank_getElem πN G.nodes u hu, hnd] at hrk_mid
      simp only [nodeRank] at hrk_mid
      have hw_lt : (πN.symm w).val < (πN.symm v).val := lt_of_lt_of_le hc.2.2.1 hrk_mid
      have hne : w ≠ v := fun h => by subst h; exact lt_irrefl _ hw_lt
      let x' := Function.update x w false
      refine ⟨x', ?_⟩
      have hstep_f : evalNode G.nodes a (Function.update x' v false) =
          evalNode G.nodes mid (Function.update x v false) := by
        rw [evalNode_branch hred.wellOrdered.nodes_wo hget]
        have hxv : Function.update x' v false w = false := by simp [Function.update, x', hne]
        rw [hxv]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq1 : Function.update x' v false =
            Function.update (Function.update x v false) w false := by
          ext j; by_cases hjw : j = w <;> by_cases hjv : j = v <;>
            simp [Function.update, hjw, hjv, x', hne, hne.symm]
        rw [heq1]
        exact evalNode_update_of_lt_idxRank hred.wellOrdered.nodes_wo ha.2.1 hc.2.2.1 _ false
      have hstep_t : evalNode G.nodes a (Function.update x' v true) =
          evalNode G.nodes mid (Function.update x v true) := by
        rw [evalNode_branch hred.wellOrdered.nodes_wo hget]
        have hxv : Function.update x' v true w = false := by simp [Function.update, x', hne]
        rw [hxv]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq1 : Function.update x' v true =
            Function.update (Function.update x v true) w false := by
          ext j; by_cases hjw : j = w <;> by_cases hjv : j = v <;>
            simp [Function.update, hjw, hjv, x', hne, hne.symm]
        rw [heq1]
        exact evalNode_update_of_lt_idxRank hred.wellOrdered.nodes_wo ha.2.1 hc.2.2.1 _ false
      rw [hstep_f, hstep_t]
      exact hx
    | hi hget =>
      rename_i w l'
      have ha_nd : G.nodes[a] = .branch w l' mid := by
        rw [List.getElem?_eq_getElem ha.1] at hget; exact Option.some.inj hget
      have hc := hred.wellOrdered.nodes_wo a ha.1 w l' mid ha_nd
      have hrk_mid := (reachable_lt_and_rank_le hred.wellOrdered.nodes_wo ha.2.1 hrest).2
      rw [idxRank_getElem πN G.nodes u hu, hnd] at hrk_mid
      simp only [nodeRank] at hrk_mid
      have hw_lt : (πN.symm w).val < (πN.symm v).val := lt_of_lt_of_le hc.2.2.2 hrk_mid
      have hne : w ≠ v := fun h => by subst h; exact lt_irrefl _ hw_lt
      let x' := Function.update x w true
      refine ⟨x', ?_⟩
      have hstep_f : evalNode G.nodes a (Function.update x' v false) =
          evalNode G.nodes mid (Function.update x v false) := by
        rw [evalNode_branch hred.wellOrdered.nodes_wo hget]
        have hxv : Function.update x' v false w = true := by simp [Function.update, x', hne]
        rw [hxv]
        simp only [↓reduceIte]
        have heq1 : Function.update x' v false =
            Function.update (Function.update x v false) w true := by
          ext j; by_cases hjw : j = w <;> by_cases hjv : j = v <;>
            simp [Function.update, hjw, hjv, x', hne, hne.symm]
        rw [heq1]
        exact evalNode_update_of_lt_idxRank hred.wellOrdered.nodes_wo ha.2.1 hc.2.2.2 _ true
      have hstep_t : evalNode G.nodes a (Function.update x' v true) =
          evalNode G.nodes mid (Function.update x v true) := by
        rw [evalNode_branch hred.wellOrdered.nodes_wo hget]
        have hxv : Function.update x' v true w = true := by simp [Function.update, x', hne]
        rw [hxv]
        simp only [↓reduceIte]
        have heq1 : Function.update x' v true =
            Function.update (Function.update x v true) w true := by
          ext j; by_cases hjw : j = w <;> by_cases hjv : j = v <;>
            simp [Function.update, hjw, hjv, x', hne, hne.symm]
        rw [heq1]
        exact evalNode_update_of_lt_idxRank hred.wellOrdered.nodes_wo ha.2.1 hc.2.2.2 _ true
      rw [hstep_f, hstep_t]
      exact hx

/-- Folds `bddRestrict` over a list of `(var, val)` bindings (inner-to-outer). -/
def foldRestrictOBDD {N : Nat} : OBDD N → List (Fin N × Bool) → OBDD N
  | G, [] => G
  | G, (v, b) :: rest => bddRestrict (foldRestrictOBDD G rest) v b

/-- Folded `Function.update` assignment matching `foldRestrictOBDD`. -/
def foldUpdate {N : Nat} : (Fin N → Bool) → List (Fin N × Bool) → Fin N → Bool
  | x, [] => x
  | x, (v, b) :: rest => foldUpdate (Function.update x v b) rest

/-- Coordinates outside `L` are untouched by `foldUpdate x L`. -/
theorem foldUpdate_apply {N : Nat} (x : Fin N → Bool) :
    ∀ (L : List (Fin N × Bool)) (j : Fin N),
      (∀ b, (j, b) ∉ L) → foldUpdate x L j = x j
  | [], j, _ => rfl
  | (v, b) :: rest, j, hj => by
    have hne : j ≠ v := fun h => by subst h; exact hj b (by simp)
    rw [foldUpdate, foldUpdate_apply _ rest j (fun b' hb' => hj b' (by simp [hb']))]
    simp [Function.update, hne]

/-- On nodup coordinate lists `L`, `(v, b) ∈ L` implies `foldUpdate x L v = b`. -/
theorem foldUpdate_mem_eq {N : Nat} (x : Fin N → Bool) :
    ∀ (L : List (Fin N × Bool)) (v : Fin N) (b : Bool),
      (L.map Prod.fst).Nodup → (v, b) ∈ L → foldUpdate x L v = b
  | [], _, _, _, h => by cases h
  | (w, bw) :: rest, v, b, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hvw | hrest
    · rw [Prod.mk.injEq] at hvw
      rcases hvw with ⟨rfl, rfl⟩
      have hnotin : ∀ b', (v, b') ∉ rest := fun b' hb' =>
        hnd.1 (List.mem_map.mpr ⟨(v, b'), hb', rfl⟩)
      rw [foldUpdate, foldUpdate_apply _ rest v hnotin, Function.update_self]
    · exact foldUpdate_mem_eq _ rest v b hnd.2 hrest

/-- Sequential OBDD variable restriction `foldRestrictOBDD` preserves reduction and shrinks size. -/
theorem foldRestrictOBDD_spec {N : Nat} (πN : Equiv.Perm (Fin N)) :
    ∀ (L : List (Fin N × Bool)) (G : OBDD N), IsReduced πN G →
      IsReduced πN (foldRestrictOBDD G L) ∧
      (foldRestrictOBDD G L).size ≤ G.size ∧
      (∀ x, evalOBDD (foldRestrictOBDD G L) x = evalOBDD G (foldUpdate x L))
  | [], G, hred => ⟨hred, le_rfl, fun _ => rfl⟩
  | (v, b) :: rest, G, hred => by
    have ih := foldRestrictOBDD_spec πN rest G hred
    have hr := bddRestrict_isReduced ih.1.wellOrdered v b
    have hsz := (bddRestrict_linear_size ih.1.wellOrdered v b).1
    refine ⟨hr, le_trans hsz ih.2.1, fun x => ?_⟩
    rw [foldRestrictOBDD, bddRestrict_eval ih.1.wellOrdered v b, ih.2.2]
    rfl

/-- Projects a well-ordered `OBDD N` whose branch variables all lie in `Set.range emb` to an `OBDD n`. -/
noncomputable def projOBDD {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N) (G : OBDD N) : OBDD n :=
  { nodes := G.nodes.map (mapProjNode hn emb)
    root := G.root }

/-- Projecting a well-ordered `OBDD N` with variables in `Set.range emb` preserves order and size. -/
theorem projOBDD_spec {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (πN : Equiv.Perm (Fin N)) (G : OBDD N)
    (hwo : WellOrdered πN G)
    (hvars : ∀ u (hu : u < G.nodes.length) v lo hi, G.nodes[u] = .branch v lo hi → ∃ i, emb i = v) :
    WellOrdered (restrictOrder emb hemb πN) (projOBDD hn emb G) ∧
    (∀ x, evalOBDD (projOBDD hn emb G) x = evalOBDD G (padZero emb x)) ∧
    (projOBDD hn emb G).size = G.size := by
  let π := restrictOrder emb hemb πN
  have hwo_p : WellOrdered π (projOBDD hn emb G) := by
    refine ⟨by simpa [projOBDD] using hwo.root_lt, fun u hu w l r hnd => ?_⟩
    have hu' : u < G.nodes.length := by simpa [projOBDD] using hu
    have hu_map : u < (G.nodes.map (mapProjNode hn emb)).length := by simpa using hu'
    change (G.nodes.map (mapProjNode hn emb))[u]'hu_map = .branch w l r at hnd
    rw [List.getElem_map] at hnd
    cases horig : G.nodes[u] with
    | sink b => rw [horig] at hnd; simp [mapProjNode] at hnd
    | branch v lo hi =>
      rw [horig] at hnd; simp only [mapProjNode, BDDNode.branch.injEq] at hnd
      rcases hnd with ⟨rfl, rfl, rfl⟩
      have hc := hwo.nodes_wo u hu' v lo hi horig
      have hv := hvars u hu' v lo hi horig
      have hchild : ∀ c (hc_lt : c < G.nodes.length), (πN.symm v).val < idxRank πN G.nodes c →
          (π.symm (projVar hn emb v)).val < idxRank π (projOBDD hn emb G).nodes c := by
        intro c hc_lt hrk
        have hc' : c < (G.nodes.map (mapProjNode hn emb)).length := by simpa using hc_lt
        change (π.symm (projVar hn emb v)).val < idxRank π (G.nodes.map (mapProjNode hn emb)) c
        rw [idxRank_getElem π _ c hc', List.getElem_map]
        cases hcnd : G.nodes[c] with
        | sink _ => simp only [mapProjNode, nodeRank]; exact (π.symm (projVar hn emb v)).isLt
        | branch vc lc rc =>
          have hvc := hvars c hc_lt vc lc rc hcnd
          rw [idxRank_getElem πN G.nodes c hc_lt, hcnd] at hrk
          simp only [mapProjNode, nodeRank] at hrk ⊢
          rw [restrictOrder_rank_lt_iff emb hemb πN, emb_projVar hn hv, emb_projVar hn hvc]
          exact hrk
      exact ⟨by simpa [projOBDD] using hc.1, by simpa [projOBDD] using hc.2.1,
        hchild lo hc.1 hc.2.2.1, hchild hi hc.2.1 hc.2.2.2⟩
  have heval : ∀ (d u : Nat) (hu : u < G.nodes.length) (_hd : N - idxRank πN G.nodes u ≤ d)
      (x : Fin n → Bool),
      evalNode (projOBDD hn emb G).nodes u x = evalNode G.nodes u (padZero emb x) := by
    intro d
    induction d with
    | zero =>
      intro u hu hd x
      have hrk : idxRank πN G.nodes u = N := by have := idxRank_le πN G.nodes u; omega
      cases hnd : G.nodes[u] with
      | sink b =>
        have hget : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hget' : (projOBDD hn emb G).nodes[u]? = some (.sink b) := by
          dsimp [projOBDD]; rw [List.getElem?_map, hget]; rfl
        rw [evalNode_sink _ u b hget', evalNode_sink _ u b hget]
      | branch v lo hi =>
        rw [idxRank_getElem πN G.nodes u hu, hnd] at hrk
        have := (πN.symm v).isLt; simp [nodeRank] at hrk; omega
    | succ d ih =>
      intro u hu hd x
      cases hnd : G.nodes[u] with
      | sink b =>
        have hget : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hget' : (projOBDD hn emb G).nodes[u]? = some (.sink b) := by
          dsimp [projOBDD]; rw [List.getElem?_map, hget]; rfl
        rw [evalNode_sink _ u b hget', evalNode_sink _ u b hget]
      | branch v lo hi =>
        have hget : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hget' : (projOBDD hn emb G).nodes[u]? = some (.branch (projVar hn emb v) lo hi) := by
          dsimp [projOBDD]; rw [List.getElem?_map, hget]; rfl
        have hc := hwo.nodes_wo u hu v lo hi hnd
        have hv := hvars u hu v lo hi hnd
        have hev_v : padZero emb x v = x (projVar hn emb v) := by
          conv_lhs => rw [← emb_projVar hn hv]
          exact padZero_apply hemb x _
        rw [evalNode_branch hwo_p.nodes_wo hget', evalNode_branch hwo.nodes_wo hget, ← hev_v]
        rw [idxRank_getElem πN G.nodes u hu, hnd] at hd; simp only [nodeRank] at hd
        cases hx : padZero emb x v
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih lo hc.1 (by omega) x
        · simp only [↓reduceIte]; exact ih hi hc.2.1 (by omega) x
  exact ⟨hwo_p, fun x => heval N G.root hwo.root_lt (by omega) x, by simp [projOBDD, OBDD.size]⟩

/-- Conditioning + projection OBDD transfer: restricting an OBDD along `Y` (`true`) and `Y'`
(`false`) preserves well-ordering and decreases OBDD size `Gp.size ≤ G.size`. -/
theorem condFun_transfer_obdd {n N : Nat} (hn : 0 < n) (emb : Fin n → Fin N)
    (hemb : Function.Injective emb) (Y Y' : Finset (Fin N)) (_hdisj : Disjoint Y Y')
    (hrest : ∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin n, emb i ≠ j)
    (πN : Equiv.Perm (Fin N)) (F : SetFamily N) (G : OBDD N)
    (hwo : WellOrdered πN G) (heval : ∀ y, evalOBDD G y = familyToBool F y) :
    ∃ Gp : OBDD n, WellOrdered (restrictOrder emb hemb πN) Gp ∧
      (∀ x, evalOBDD Gp x = condFun Y Y' (familyToBool F) (padZero emb x)) ∧
      Gp.size ≤ G.size := by
  let restList : List (Fin N × Bool) :=
    (List.finRange N).filterMap fun j =>
      if ∀ i : Fin n, emb i ≠ j then some (j, decide (j ∈ Y)) else none
  have hmem_rest : ∀ j b, (j, b) ∈ restList ↔ (∀ i : Fin n, emb i ≠ j) ∧ b = decide (j ∈ Y) := by
    intro j b
    dsimp [restList]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨j', _, hif⟩
      split_ifs at hif with hcond
      · simp only [Option.some.injEq, Prod.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl⟩
        exact ⟨hcond, rfl⟩
    · rintro ⟨hcond, rfl⟩
      exact ⟨j, List.mem_finRange j, by simp [hcond]⟩
  have hnodup : (restList.map Prod.fst).Nodup := by
    have hsub : restList.map Prod.fst =
        (List.finRange N).filter fun j => decide (∀ i : Fin n, emb i ≠ j) := by
      dsimp [restList]
      induction List.finRange N with
      | nil => simp
      | cons hd tl ih =>
        by_cases hcond : ∀ i : Fin n, emb i ≠ hd
        · simp [hcond, ih]
        · simp [hcond, ih]
    rw [hsub]
    exact (List.nodup_finRange N).filter _
  let G₀ := reduceOBDD πN G
  have hred₀ : IsReduced πN G₀ := reduceOBDD_isReduced hwo
  have hsz₀ : G₀.size ≤ G.size := reduceOBDD_size_le hwo
  have hfold := foldRestrictOBDD_spec πN restList G₀ hred₀
  let G₁ := foldRestrictOBDD G₀ restList
  have hG₁_red : IsReduced πN G₁ := hfold.1
  have hG₁_sz : G₁.size ≤ G.size := le_trans hfold.2.1 hsz₀
  have hG₁_ev : ∀ y, evalOBDD G₁ y = evalOBDD G (foldUpdate y restList) := by
    intro y
    dsimp [G₁]
    rw [hfold.2.2, reduceOBDD_eval hwo]
  have hvars : ∀ u (hu : u < G₁.nodes.length) v lo hi, G₁.nodes[u] = .branch v lo hi →
      ∃ i : Fin n, emb i = v := by
    intro u hu v lo hi hnd
    by_contra hno
    push Not at hno
    have hdep := reachable_branch_dependsOn hG₁_red hG₁_red.wellOrdered.root_lt
      (hG₁_red.allReachable u hu) hu hnd
    obtain ⟨y, hy⟩ := hdep
    have heq_upd : foldUpdate (Function.update y v false) restList =
        foldUpdate (Function.update y v true) restList := by
      ext j
      by_cases hj : ∀ i : Fin n, emb i ≠ j
      · have hm : (j, decide (j ∈ Y)) ∈ restList :=
          (hmem_rest j (decide (j ∈ Y))).mpr ⟨hj, rfl⟩
        rw [foldUpdate_mem_eq _ _ j _ hnodup hm, foldUpdate_mem_eq _ _ j _ hnodup hm]
      · push Not at hj
        obtain ⟨i, rfl⟩ := hj
        have hne : emb i ≠ v := hno i
        have hnotin : ∀ b, (emb i, b) ∉ restList := fun b hb =>
          (hmem_rest (emb i) b).mp hb |>.1 i rfl
        rw [foldUpdate_apply _ _ _ hnotin, foldUpdate_apply _ _ _ hnotin]
        simp [Function.update, hne]
    apply hy
    change evalOBDD G₁ (Function.update y v false) = evalOBDD G₁ (Function.update y v true)
    rw [hG₁_ev, hG₁_ev, heq_upd]
  have hspec := projOBDD_spec hn emb hemb πN G₁ hG₁_red.wellOrdered hvars
  refine ⟨projOBDD hn emb G₁, hspec.1, fun x => ?_, le_trans (le_of_eq hspec.2.2) hG₁_sz⟩
  rw [hspec.2.1, hG₁_ev, heval]
  have hsupp : supportSet (foldUpdate (padZero emb x) restList) =
      (supportSet x).image emb ∪ Y := by
    ext j
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    by_cases hj : ∀ i : Fin n, emb i ≠ j
    · have hm : (j, decide (j ∈ Y)) ∈ restList :=
        (hmem_rest j (decide (j ∈ Y))).mpr ⟨hj, rfl⟩
      rw [foldUpdate_mem_eq _ _ j _ hnodup hm, decide_eq_true_eq]
      constructor
      · intro hy; exact Or.inr hy
      · rintro (⟨i, _, rfl⟩ | hy)
        · exact absurd rfl (hj i)
        · exact hy
    · push Not at hj
      obtain ⟨i, rfl⟩ := hj
      have hnotin : ∀ b, (emb i, b) ∉ restList := fun b hb =>
        (hmem_rest (emb i) b).mp hb |>.1 i rfl
      rw [foldUpdate_apply _ _ _ hnotin, padZero_apply hemb]
      constructor
      · intro hx; exact Or.inl ⟨i, hx, rfl⟩
      · rintro (⟨i', hi', heq⟩ | hy)
        · exact (hemb heq) ▸ hi'
        · exact absurd ((hrest (emb i)).mp (Or.inl hy) i rfl) False.elim
  apply Bool.eq_iff_iff.mpr
  rw [condFun_familyToBool_padZero hemb Y Y' F hrest x]
  unfold familyToBool
  rw [decide_eq_true_eq, hsupp]

/-! ## Section 6: Exact-Cardinality LinearNetwork (`C_{N, c}`) -/

/-- Exact-cardinality LinearNetwork `|S| = c` under ANY ordering `π : Equiv.Perm (Fin N)`. -/
def exactCardNet (N c : Nat) (π : Equiv.Perm (Fin N)) : LinearNetwork N π where
  cap _ := c + 2
  cap_pos _ := Nat.succ_pos _
  init := ⟨0, Nat.succ_pos _⟩
  step _ s b := if b then ⟨min (s.val + 1) (c + 1), by omega⟩ else s
  accept s := decide (s.val = c)

private def suffixWeight {N : Nat} (π : Equiv.Perm (Fin N)) (k : Nat) (x : Fin N → Bool) : Nat :=
  (Finset.univ.filter fun j : Fin N => k ≤ (π.symm j).val ∧ x j = true).card

private theorem suffixWeight_step {N : Nat} (π : Equiv.Perm (Fin N)) {k : Nat} (hk : k < N)
    (x : Fin N → Bool) :
    suffixWeight π k x =
      suffixWeight π (k + 1) x + (if x (π ⟨k, hk⟩) = true then 1 else 0) := by
  unfold suffixWeight
  let v := π ⟨k, hk⟩
  have hvrk : (π.symm v).val = k := by simp [v]
  by_cases hv : x v = true
  · have heq : (Finset.univ.filter fun j : Fin N => k ≤ (π.symm j).val ∧ x j = true) =
        insert v (Finset.univ.filter fun j : Fin N => k + 1 ≤ (π.symm j).val ∧ x j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hjk : (π.symm j).val = k
        · left; apply π.symm.injective; apply Fin.ext; rw [hvrk]; exact hjk
        · right; exact ⟨by omega, hj.2⟩
      · rintro (rfl | hj)
        · exact ⟨by omega, hv⟩
        · exact ⟨by omega, hj.2⟩
    have hnotin : v ∉ Finset.univ.filter (fun j : Fin N => k + 1 ≤ (π.symm j).val ∧ x j = true) := by
      simp [hvrk]
    rw [heq, Finset.card_insert_of_notMem hnotin]
    simp [v, hv]
  · have heq : (Finset.univ.filter fun j : Fin N => k ≤ (π.symm j).val ∧ x j = true) =
        Finset.univ.filter fun j : Fin N => k + 1 ≤ (π.symm j).val ∧ x j = true := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        have hne : (π.symm j).val ≠ k := fun heqk => by
          have hjv : j = v := π.symm.injective (Fin.ext (by rw [hvrk]; exact heqk))
          subst hjv; exact hv hj.2
        exact ⟨by omega, hj.2⟩
      · intro hj; exact ⟨by omega, hj.2⟩
    rw [heq]; simp [v, hv]

private theorem exactCardNet_accept (N c : Nat) (π : Equiv.Perm (Fin N)) (k : Fin (N + 1))
    (s : Fin ((exactCardNet N c π).cap k)) :
    (exactCardNet N c π).accept
        (⟨s.val, by exact s.isLt⟩ : Fin ((exactCardNet N c π).cap ⟨N, Nat.lt_succ_self N⟩)) =
      decide (s.val = c) := rfl

private theorem exactCardNet_step_val (N c : Nat) (π : Equiv.Perm (Fin N)) (kf : Fin N)
    (s : Fin ((exactCardNet N c π).cap kf.castSucc)) (b : Bool) :
    ((exactCardNet N c π).step kf s b).val =
      if b then min (s.val + 1) (c + 1) else s.val := by
  cases b <;> rfl

private theorem exactCardNet_base (N c : Nat) (π : Equiv.Perm (Fin N)) (k : Nat)
    (hk : k ≤ N) (hkn : k = N) (s : Fin ((exactCardNet N c π).cap ⟨k, Nat.lt_succ_of_le hk⟩))
    (x : Fin N → Bool) :
    (exactCardNet N c π).runFrom k hk s x = decide (min (s.val + suffixWeight π k x) (c + 1) = c) := by
  subst k
  have hsw : suffixWeight π N x = 0 := by
    unfold suffixWeight
    have hempty : (Finset.univ.filter fun j : Fin N => N ≤ (π.symm j).val ∧ x j = true) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; have := (π.symm j).isLt; omega
    rw [hempty, Finset.card_empty]
  conv_lhs => unfold LinearNetwork.runFrom; simp only [↓reduceDIte]
  have hslt : s.val ≤ c + 1 := by have := s.isLt; dsimp [exactCardNet] at this; omega
  rw [hsw, Nat.add_zero, Nat.min_eq_left hslt]
  rfl

private theorem exactCardNet_runFrom (N c : Nat) (π : Equiv.Perm (Fin N)) :
    ∀ (d k : Nat) (hk : k ≤ N) (_hd : N - k ≤ d)
      (s : Fin ((exactCardNet N c π).cap ⟨k, Nat.lt_succ_of_le hk⟩)) (x : Fin N → Bool),
      (exactCardNet N c π).runFrom k hk s x = decide (min (s.val + suffixWeight π k x) (c + 1) = c)
  | 0, k, hk, hd, s, x => exactCardNet_base N c π k hk (by omega) s x
  | d + 1, k, hk, hd, s, x => by
    by_cases hkn : k = N
    · exact exactCardNet_base N c π k hk hkn s x
    · have hlt : k < N := Nat.lt_of_le_of_ne hk hkn
      have hstep := exactCardNet_runFrom N c π d (k + 1) hlt (by omega)
        ((exactCardNet N c π).step ⟨k, hlt⟩ s (x (π ⟨k, hlt⟩))) x
      conv_lhs => unfold LinearNetwork.runFrom; simp only [hkn, ↓reduceDIte]
      rw [hstep, suffixWeight_step π hlt x, exactCardNet_step_val]
      cases hx : x (π ⟨k, hlt⟩)
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte]; exact congrArg (fun n => decide (n = c)) (by omega)

/-- Exact correctness and order-independent ZDD size bound `≤ 2 + N * (c + 2)` for `exactCardNet`. -/
theorem exactCardNet_spec (N c : Nat) (π : Equiv.Perm (Fin N)) :
    (∀ x, (exactCardNet N c π).eval x = decide ((supportSet x).card = c)) ∧
    zddSize π (fun x => decide ((supportSet x).card = c)) ≤ 2 + N * (c + 2) := by
  have hev : ∀ x, (exactCardNet N c π).eval x = decide ((supportSet x).card = c) := by
    intro x
    have hrun := exactCardNet_runFrom N c π N 0 (Nat.zero_le N) (le_rfl)
      (exactCardNet N c π).init x
    have hsw0 : suffixWeight π 0 x = (supportSet x).card := by
      unfold suffixWeight supportSet; simp
    have hinit : ((exactCardNet N c π).init).val = 0 := rfl
    change (exactCardNet N c π).runFrom 0 (Nat.zero_le N) (exactCardNet N c π).init x = _
    rw [hrun, hsw0, hinit, Nat.zero_add, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    omega
  have hlem := nakamura24_lemma15 π (exactCardNet N c π)
  have hfun : (exactCardNet N c π).eval = fun x => decide ((supportSet x).card = c) := funext hev
  rw [hfun] at hlem
  have hsum : 2 + ∑ k : Fin N, (exactCardNet N c π).cap k.castSucc = 2 + N * (c + 2) := by
    simp [exactCardNet]
  exact ⟨hev, hsum ▸ hlem.2.2.2⟩

/-- Exact cardinality family `C_{N, c} = { S ⊆ Fin N | S.card = c }`. -/
def exactCardFamily (N c : Nat) : SetFamily N :=
  (Finset.univ : Finset (Fin N)).powerset.filter fun S => S.card = c

/-- Characteristic Boolean function of `exactCardFamily N c`. -/
theorem familyToBool_exactCardFamily (N c : Nat) :
    familyToBool (exactCardFamily N c) = fun x => decide ((supportSet x).card = c) := by
  funext x; simp [familyToBool, exactCardFamily]

end PNP.NakamuraND24PermChebyshevLB
