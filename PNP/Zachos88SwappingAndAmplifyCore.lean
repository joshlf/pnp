/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Zachos88ProbQuantifierCore

/-!
# Zachos (1988) Core: Majority Amplification, Swapping Lemmas, and Arthur–Merlin Collapse

This module formalizes the two algebraic engines of Stathis Zachos,
*"Probabilistic quantifiers and games"*, *Journal of Computer and System Sciences* **36**(3):433–451
(June 1988, `doi:10.1016/0022-0000(88)90037-2`), together with their immediate structural
corollaries.

## Contents

1. **Product Coin Tuples and Exact Majority Tail Bounds (`Section 1`):**
   - Canonical bijection `tupleFinEquiv : Fin (2 ^ (t * r)) ≃ (Fin t → Fin (2 ^ r))` via
     contiguous block concatenation (`concatWords`) and extraction (`sliceChunk`).
   - Self-dual odd-majority vote `oddMajPred` (`2u + 1` trials, threshold `u + 1`) and exact
     exponential-moment bound `E[2^S] = (1 + p)^{2u+1}` over `Finset` / `ℚ`, proving
     `oddMaj_acceptFrac_le_eight_ninths` (`p ≤ 1/3 → Pr[Maj] ≤ (8/9)^u`) and exponential
     error amplification to `≤ 2^{-q}` in `12q + 1` repetitions.
   - Exact 3-repetition majority polynomial identity `acceptFrac_oddMaj_three`
     (`Pr[Maj₃] = 3p² - 2p³`), boosting `(5/8, 3/8)` directly to `(175/256 ≥ 2/3, 81/256 ≤ 1/3)`.
2. **Closure Under Polynomial Odd-Majority and Flagship Theorem 1 (`Section 2`):**
   - `ClosedUnderPolyOddMaj` proved concretely for `PClass` (via `CorePolyTimeFn` loop over
     chunks) and inductively preserved by `ComplOp`, `ExistsOp`, `ForallOp`, `SigmaK`, and `PiK`.
   - **Flagship Theorem 1 (`zachos_bp_amplification`):** `BPOp 𝒞 L ↔ OverwhelmingOp 𝒞 L`
     for every class `𝒞` closed under polynomial pullback and polynomial odd-majority
     (yielding `BPP = ∃⁺·P`, `AM = ∃⁺·NP`, and `co-AM = ∃⁺·co-NP`).
3. **Flagship Theorem 2 — Zachos's Swapping Lemmas & Idempotence (`Section 3`):**
   - **`zachos_exists_swap_overwhelming` (`∃·∃⁺·𝒞 ⊆ ∃⁺·∃·𝒞`):** Union bound over `2^m`
     witnesses after amplifying error to `2^{-(m+q)}` (plus explicit `2^{-(m+2)} → 1/4 ≤ 1/3`
     form `zachos_exists_swap_bp_explicit`).
   - **`zachos_forall_swap_overwhelming` (`∀·∃⁺·𝒞 ⊆ ∃⁺·∀·𝒞`):** Exact dual via De Morgan.
   - **`zachos_exists_exists` (`∃·∃·𝒞 ⊆ ∃·𝒞`)** and **`zachos_forall_forall` (`∀·∀·𝒞 ⊆ ∀·𝒞`)**.
   - **`zachos_overwhelming_collapse` (`∃⁺·∃⁺·𝒞 ⊆ ∃⁺·𝒞`)** and
     **`zachos_bp_idempotent` (`BP·BP·𝒞 = BP·𝒞`)**.
4. **Immediate Structural Corollaries (`Section 4`):**
   - **`zachos_ma_subset_am` (`MA ⊆ AM`):** 2-line algebraic derivation from swapping +
     amplification, completing the chain `P ⊆ BPP ⊆ MA ⊆ AM` and `NP ⊆ MA ⊆ AM`.
   - **`zachos_am_constant_round_collapse` (`AM[k] = AM[2] = AM` for all `k ≥ 2`):**
     Inductive collapse of every constant-round Arthur–Merlin game to two rounds `BP·NP`.
-/

set_option autoImplicit false

namespace PNP.Zachos88SwappingAndAmplifyCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
  core_pair core_append core_iteBool)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length core_loopN_bounded
  dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW)
open PNP.Zachos88ProbQuantifierCore

/-! ## Section 1: Product Coin Tuples and Exact Majority Tail Bounds over `ℚ` -/

/-- Concatenates `t` words given by `f : Fin t → Word` in index order `0, 1, ..., t - 1`. -/
def concatWords : ∀ (t : Nat), (Fin t → Word) → Word
  | 0, _ => []
  | t + 1, f => f 0 ++ concatWords t (fun j => f j.succ)

/-- Exact length of `concatWords t f` when every component has length `r`. -/
theorem concatWords_length : ∀ (t r : Nat) (f : Fin t → Word),
    (∀ j : Fin t, (f j).length = r) → (concatWords t f).length = t * r
  | 0, _, _, _ => by simp [concatWords]
  | t + 1, r, f, hf => by
      simp only [concatWords, List.length_append, hf 0,
        concatWords_length t r (fun j => f j.succ) (fun j => hf j.succ)]
      ring

/-- Extracting the `j`-th chunk of length `r` from `concatWords t f` recovers `f j`. -/
theorem sliceChunk_concatWords : ∀ (t r : Nat) (f : Fin t → Word),
    (∀ j : Fin t, (f j).length = r) → ∀ j : Fin t,
    sliceChunk (concatWords t f) r j.val = f j
  | 0, _, _, _, j => Fin.elim0 j
  | t + 1, r, f, hf, j => by
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, Nat.zero_mul, sliceChunk, List.drop_zero, concatWords]
        exact List.take_left' (hf 0)
      · intro k
        simp only [Fin.val_succ, sliceChunk, concatWords]
        have hmul : (k.val + 1) * r = (f 0).length + k.val * r := by
          rw [hf 0]; ring
        rw [hmul, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append]
        have hsub : (f 0).length + k.val * r - (f 0).length = k.val * r := by omega
        rw [hsub]
        exact sliceChunk_concatWords t r (fun i => f i.succ) (fun i => hf i.succ) k

/-- Splits a word `w` into `t` contiguous chunks of length `r`. -/
def tupleOfWord (r t : Nat) (w : Word) : Fin t → Word :=
  fun j => sliceChunk w r j.val

/-- Reconcatenating `tupleOfWord r t w` recovers `w` whenever `w.length = t * r`. -/
theorem concatWords_tupleOfWord : ∀ (t r : Nat) (w : Word),
    w.length = t * r → concatWords t (tupleOfWord r t w) = w
  | 0, _, w, hw => by
      simp only [Nat.zero_mul] at hw
      exact (List.eq_nil_of_length_eq_zero hw).symm
  | t + 1, r, w, hw => by
      simp only [concatWords, tupleOfWord, Fin.val_zero]
      have h0 : sliceChunk w r 0 = w.take r := by simp [sliceChunk]
      have hdrop_len : (w.drop r).length = t * r := by
        rw [List.length_drop, hw]; rw [Nat.add_mul, Nat.one_mul]; omega
      have htail :
          (fun j : Fin t => sliceChunk w r j.succ.val) = tupleOfWord r t (w.drop r) := by
        funext j
        simp only [tupleOfWord, sliceChunk, Fin.val_succ, List.drop_drop]
        congr 2
        ring
      rw [h0, htail, concatWords_tupleOfWord t r (w.drop r) hdrop_len, List.take_append_drop]

/-- Canonical equivalence between `Fin (2 ^ (t * r))` and `t`-tuples of `Fin (2 ^ r)`. -/
def tupleFinEquiv (r t : Nat) : Fin (2 ^ (t * r)) ≃ (Fin t → Fin (2 ^ r)) where
  toFun i := fun j =>
    finOfWord r (sliceChunk (wordOfFin (t * r) i) r j.val)
      (sliceChunk_length (by
        rw [wordOfFin_length]
        exact Nat.mul_le_mul_right r j.isLt))
  invFun f :=
    finOfWord (t * r) (concatWords t (fun j => wordOfFin r (f j)))
      (concatWords_length t r _ (fun j => wordOfFin_length r (f j)))
  left_inv i := by
    apply wordOfFin_injective (t * r)
    rw [wordOfFin_finOfWord]
    have hfun :
        (fun j : Fin t =>
          wordOfFin r (finOfWord r (sliceChunk (wordOfFin (t * r) i) r j.val)
            (sliceChunk_length (by
              rw [wordOfFin_length]
              exact Nat.mul_le_mul_right r j.isLt)))) =
        tupleOfWord r t (wordOfFin (t * r) i) := by
      funext j
      exact wordOfFin_finOfWord r _ _
    rw [hfun]
    exact concatWords_tupleOfWord t r (wordOfFin (t * r) i) (wordOfFin_length (t * r) i)
  right_inv f := by
    funext j
    apply wordOfFin_injective r
    rw [wordOfFin_finOfWord, wordOfFin_finOfWord]
    exact sliceChunk_concatWords t r (fun k => wordOfFin r (f k))
      (fun k => wordOfFin_length r (f k)) j

/-- `wordOfFin` on a component of `tupleFinEquiv` equals `sliceChunk` of the combined coin. -/
theorem wordOfFin_tupleFinEquiv (r t : Nat) (i : Fin (2 ^ (t * r))) (j : Fin t) :
    wordOfFin r (tupleFinEquiv r t i j) = sliceChunk (wordOfFin (t * r) i) r j.val := by
  simp only [tupleFinEquiv, Equiv.coe_fn_mk, wordOfFin_finOfWord]

/-- Odd-majority vote over `2 * u + 1` contiguous `r`-bit coin chunks (accepts iff `≥ u + 1`). -/
def oddMajPred (R : Word → Word → Bool) (r u : Nat) (x C : Word) : Bool :=
  decide (u + 1 ≤
    (Finset.univ.filter (fun j : Fin (2 * u + 1) => R x (sliceChunk C r j.val) = true)).card)

/-- Exact complement self-duality of odd-majority vote:
`oddMaj (!R) = !(oddMaj R)`. -/
theorem oddMajPred_not (R : Word → Word → Bool) (r u : Nat) (x C : Word) :
    oddMajPred (fun a b => !R a b) r u x C = !oddMajPred R r u x C := by
  unfold oddMajPred
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * u + 1) => R x (sliceChunk C r j.val) = true))
      (Finset.univ.filter (fun j : Fin (2 * u + 1) => (!R x (sliceChunk C r j.val)) = true)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h1] at h2
    cases h2
  have hunion :
      Finset.univ.filter (fun j : Fin (2 * u + 1) => R x (sliceChunk C r j.val) = true) ∪
      Finset.univ.filter (fun j : Fin (2 * u + 1) => (!R x (sliceChunk C r j.val)) = true) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases R x (sliceChunk C r j.val) <;> simp
  have hsum :
      (Finset.univ.filter (fun j : Fin (2 * u + 1) => R x (sliceChunk C r j.val) = true)).card +
      (Finset.univ.filter (fun j : Fin (2 * u + 1) => (!R x (sliceChunk C r j.val)) = true)).card =
      2 * u + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases h : u + 1 ≤
      (Finset.univ.filter (fun j : Fin (2 * u + 1) => R x (sliceChunk C r j.val) = true)).card
  · have hnot : ¬ (u + 1 ≤
        (Finset.univ.filter (fun j : Fin (2 * u + 1) =>
          (!R x (sliceChunk C r j.val)) = true)).card) := by omega
    rw [decide_eq_false hnot, decide_eq_true h]
    rfl
  · have hyes : u + 1 ≤
        (Finset.univ.filter (fun j : Fin (2 * u + 1) =>
          (!R x (sliceChunk C r j.val)) = true)).card := by omega
    rw [decide_eq_true hyes, decide_eq_false h]
    rfl

/-- Product-sum identity over tuples `Fin t → α` in `ℚ`:
`∑_{f : Fin t → α} ∏_{j : Fin t} g (f j) = (∑_{a : α} g a) ^ t`. -/
theorem sum_prod_fin_pow {α : Type} [Fintype α] (g : α → ℚ) :
    ∀ t : Nat, (∑ f : Fin t → α, ∏ j : Fin t, g (f j)) = (∑ a : α, g a) ^ t
  | 0 => by
      simp
  | t + 1 => by
      let e : (Fin (t + 1) → α) ≃ α × (Fin t → α) :=
        { toFun := fun f => (f 0, fun j => f j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by
            funext j; refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun p => by
            rcases p with ⟨a, f⟩; simp }
      rw [← Equiv.sum_comp e.symm]
      have hterm : ∀ p : α × (Fin t → α),
          (∏ j : Fin (t + 1), g (e.symm p j)) = g p.1 * ∏ j : Fin t, g (p.2 j) := by
        rintro ⟨a, f⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      simp only [hterm]
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_prod_fin_pow g t, pow_succ']

/-- Product of `(if P j then 2 else 1)` over `Fin t` equals `2 ^ |{j | P j}|`. -/
theorem prod_ite_two_one {t : Nat} (P : Fin t → Prop) [DecidablePred P] :
    (∏ j : Fin t, (if P j then (2 : ℚ) else 1)) = (2 : ℚ) ^ (Finset.univ.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Exact sum of `(if R x (wordOfFin r i) then 2 else 1)` over `Fin (2 ^ r)`. -/
theorem sum_two_one_eq_acceptFrac (R : Word → Word → Bool) (x : Word) (r : Nat) :
    (∑ i : Fin (2 ^ r), (if R x (wordOfFin r i) = true then (2 : ℚ) else 1)) =
      ((2 ^ r : Nat) : ℚ) * (1 + acceptFrac R x r) := by
  have hite : ∀ i : Fin (2 ^ r),
      (if R x (wordOfFin r i) = true then (2 : ℚ) else 1) =
        1 + (if R x (wordOfFin r i) = true then (1 : ℚ) else 0) := by
    intro i; split_ifs <;> norm_num
  have hsum1 :
      (∑ i : Fin (2 ^ r), (if R x (wordOfFin r i) = true then (1 : ℚ) else 0)) =
        (acceptCount R x r : ℚ) := by
    simp [acceptCount]
  rw [Finset.sum_congr rfl (fun i _ => hite i), Finset.sum_add_distrib, hsum1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpos : ((2 ^ r : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos r)
  unfold acceptFrac
  field_simp [hpos]

/-- Markov / exponential-moment bound for odd majority over `2 * u + 1` independent coin draws:
`2^(u+1) * Pr[oddMaj] ≤ (1 + p)^(2u + 1)`. -/
theorem oddMaj_mgf_bound (R : Word → Word → Bool) (x : Word) (r u : Nat) :
    (2 : ℚ) ^ (u + 1) * acceptFrac (oddMajPred R r u) x ((2 * u + 1) * r) ≤
      (1 + acceptFrac R x r) ^ (2 * u + 1) := by
  let t := 2 * u + 1
  let weight : Fin (2 ^ r) → ℚ := fun i => if R x (wordOfFin r i) = true then 2 else 1
  have hsum_eq :
      (∑ i : Fin (2 ^ (t * r)), ∏ j : Fin t, weight (tupleFinEquiv r t i j)) =
        (((2 ^ r : Nat) : ℚ) * (1 + acceptFrac R x r)) ^ t := by
    rw [Equiv.sum_comp (tupleFinEquiv r t) (fun f => ∏ j : Fin t, weight (f j))]
    rw [sum_prod_fin_pow weight t, sum_two_one_eq_acceptFrac]
  have hnonneg : ∀ i : Fin (2 ^ (t * r)), 0 ≤ ∏ j : Fin t, weight (tupleFinEquiv r t i j) := by
    intro i
    apply Finset.prod_nonneg
    intro j _
    dsimp only [weight]
    split_ifs <;> norm_num
  have hmarkov :
      (acceptCount (oddMajPred R r u) x (t * r) : ℚ) * (2 : ℚ) ^ (u + 1) ≤
        ∑ i : Fin (2 ^ (t * r)), ∏ j : Fin t, weight (tupleFinEquiv r t i j) := by
    let S := Finset.univ.filter (fun i : Fin (2 ^ (t * r)) =>
      oddMajPred R r u x (wordOfFin (t * r) i) = true)
    have hsub :
        (∑ i ∈ S, (2 : ℚ) ^ (u + 1)) ≤
          ∑ i ∈ S, ∏ j : Fin t, weight (tupleFinEquiv r t i j) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, oddMajPred,
        decide_eq_true_eq] at hi
      have hprod :
          (∏ j : Fin t, weight (tupleFinEquiv r t i j)) =
            (2 : ℚ) ^ (Finset.univ.filter (fun j : Fin t =>
              R x (sliceChunk (wordOfFin (t * r) i) r j.val) = true)).card := by
        dsimp only [weight]
        simp only [wordOfFin_tupleFinEquiv]
        exact prod_ite_two_one (fun j : Fin t =>
          R x (sliceChunk (wordOfFin (t * r) i) r j.val) = true)
      rw [hprod]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hi
    have hle_univ :
        (∑ i ∈ S, ∏ j : Fin t, weight (tupleFinEquiv r t i j)) ≤
          ∑ i : Fin (2 ^ (t * r)), ∏ j : Fin t, weight (tupleFinEquiv r t i j) :=
      Finset.sum_le_univ_sum_of_nonneg hnonneg
    have hS : (∑ _i ∈ S, (2 : ℚ) ^ (u + 1)) =
        (acceptCount (oddMajPred R r u) x (t * r) : ℚ) * (2 : ℚ) ^ (u + 1) := by
      simp [S, acceptCount]
    rw [← hS]
    exact le_trans hsub hle_univ
  rw [hsum_eq, mul_pow] at hmarkov
  have hpow_eq : (((2 ^ r : Nat) : ℚ) ^ t) = ((2 ^ (t * r) : Nat) : ℚ) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hpow_eq] at hmarkov
  have hpos : (0 : ℚ) < ((2 ^ (t * r) : Nat) : ℚ) := two_pow_rat_pos (t * r)
  change (2 : ℚ) ^ (u + 1) * ((acceptCount (oddMajPred R r u) x (t * r) : ℚ) /
      ((2 ^ (t * r) : Nat) : ℚ)) ≤ (1 + acceptFrac R x r) ^ t
  rw [mul_div_assoc', div_le_iff₀ hpos]
  rw [mul_comm ((2 : ℚ) ^ (u + 1)), mul_comm ((1 + acceptFrac R x r) ^ t)]
  exact hmarkov

/-- Exponential tail decay for odd majority when single-trial error is `≤ 1/3`:
`Pr[oddMaj (2u+1)] ≤ (8 / 9)^u`. -/
theorem oddMaj_acceptFrac_le_eight_ninths {R : Word → Word → Bool} {x : Word} {r : Nat}
    (u : Nat) (hp : acceptFrac R x r ≤ (1 : ℚ) / 3) :
    acceptFrac (oddMajPred R r u) x ((2 * u + 1) * r) ≤ ((8 : ℚ) / 9) ^ u := by
  have hmgf := oddMaj_mgf_bound R x r u
  have hbase : 1 + acceptFrac R x r ≤ (4 : ℚ) / 3 := by linarith
  have hnonneg : 0 ≤ 1 + acceptFrac R x r := by linarith [acceptFrac_nonneg R x r]
  have hpow : (1 + acceptFrac R x r) ^ (2 * u + 1) ≤ ((4 : ℚ) / 3) ^ (2 * u + 1) :=
    pow_le_pow_left₀ hnonneg hbase (2 * u + 1)
  have hle : (2 : ℚ) ^ (u + 1) * acceptFrac (oddMajPred R r u) x ((2 * u + 1) * r) ≤
      ((4 : ℚ) / 3) ^ (2 * u + 1) := le_trans hmgf hpow
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (u + 1) := by positivity
  have halg : ((4 : ℚ) / 3) ^ (2 * u + 1) / (2 : ℚ) ^ (u + 1) =
      (2 / 3 : ℚ) * ((8 : ℚ) / 9) ^ u := by
    rw [pow_succ, pow_succ, pow_mul]
    have h4sq : ((4 : ℚ) / 3) ^ 2 = (2 : ℚ) * ((8 : ℚ) / 9) := by norm_num
    rw [h4sq, mul_pow]
    have h2ne : (2 : ℚ) ^ u ≠ 0 := by positivity
    field_simp [h2ne]
    ring
  have hdiv : acceptFrac (oddMajPred R r u) x ((2 * u + 1) * r) ≤
      ((4 : ℚ) / 3) ^ (2 * u + 1) / (2 : ℚ) ^ (u + 1) :=
    (le_div_iff₀' h2pos).mpr hle
  rw [halg] at hdiv
  have h89nn : (0 : ℚ) ≤ ((8 : ℚ) / 9) ^ u := by positivity
  linarith

/-- Key numerical bound `(8 / 9)^6 ≤ 1 / 2`. -/
theorem eight_ninths_pow_six_le_half : ((8 : ℚ) / 9) ^ 6 ≤ (1 : ℚ) / 2 := by
  norm_num

/-- `12q + 1` repetitions amplify single-trial NO probability `≤ 1/3` to `≤ 2^{-q}`. -/
theorem oddMaj_amplify_no {R : Word → Word → Bool} {x : Word} {r : Nat}
    (q : Nat) (hp : acceptFrac R x r ≤ (1 : ℚ) / 3) :
    acceptFrac (oddMajPred R r (6 * q)) x ((12 * q + 1) * r) ≤
      (1 : ℚ) / ((2 ^ q : Nat) : ℚ) := by
  have h1 := oddMaj_acceptFrac_le_eight_ninths (6 * q) hp
  have h12 : 2 * (6 * q) + 1 = 12 * q + 1 := by omega
  rw [h12] at h1
  have hpow : ((8 : ℚ) / 9) ^ (6 * q) ≤ ((1 : ℚ) / 2) ^ q := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half q
  have hhalf : ((1 : ℚ) / 2) ^ q = (1 : ℚ) / ((2 ^ q : Nat) : ℚ) := by
    rw [one_div_pow]; push_cast; rfl
  exact le_trans h1 (hhalf ▸ hpow)

/-- `12q + 1` repetitions amplify single-trial YES probability `≥ 2/3` to `≥ 1 - 2^{-q}`. -/
theorem oddMaj_amplify_yes {R : Word → Word → Bool} {x : Word} {r : Nat}
    (q : Nat) (hp : (2 : ℚ) / 3 ≤ acceptFrac R x r) :
    1 - (1 : ℚ) / ((2 ^ q : Nat) : ℚ) ≤
      acceptFrac (oddMajPred R r (6 * q)) x ((12 * q + 1) * r) := by
  have hnot_le : acceptFrac (fun u c => !R u c) x r ≤ (1 : ℚ) / 3 := by
    rw [acceptFrac_not]; linarith
  have hamp := oddMaj_amplify_no q hnot_le
  have hcongr :
      acceptFrac (oddMajPred (fun u c => !R u c) r (6 * q)) x ((12 * q + 1) * r) =
      1 - acceptFrac (oddMajPred R r (6 * q)) x ((12 * q + 1) * r) := by
    rw [← acceptFrac_not]
    exact acceptFrac_congr fun c _ => oddMajPred_not R r (6 * q) x c
  rw [hcongr] at hamp
  linarith

/-- Exact polynomial identity for 3-repetition majority (`u = 1`, `t = 3`):
`acceptFrac (oddMajPred R r 1) x (3 * r) = 3 * p^2 - 2 * p^3` where `p = acceptFrac R x r`. -/
theorem acceptFrac_oddMaj_three (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac (oddMajPred R r 1) x (3 * r) =
      3 * (acceptFrac R x r) ^ 2 - 2 * (acceptFrac R x r) ^ 3 := by
  let S : Finset (Fin (2 ^ r)) :=
    Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)
  let N : Finset (Fin (2 ^ r)) :=
    Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = false)
  have hSN : S.card + N.card = 2 ^ r := by
    have hdisj : Disjoint S N := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
    have hunion : S ∪ N = Finset.univ := by
      ext i; simp only [S, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases R x (wordOfFin r i) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let f3 : (Fin 3 → Fin (2 ^ r)) ≃ Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun f => by
        funext j; fin_cases j <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  have hcard3 :
      acceptCount (oddMajPred R r 1) x (3 * r) =
        (Finset.univ.filter (fun p : Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) =>
          (R x (wordOfFin r p.1) && R x (wordOfFin r p.2.1)) ||
          (R x (wordOfFin r p.1) && R x (wordOfFin r p.2.2)) ||
          (R x (wordOfFin r p.2.1) && R x (wordOfFin r p.2.2)) = true)).card := by
    unfold acceptCount
    refine Finset.card_bij (fun i _ => f3 (tupleFinEquiv r 3 i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddMajPred,
        decide_eq_true_eq] at hi ⊢
      simp only [f3, Equiv.coe_fn_mk, wordOfFin_tupleFinEquiv]
      have hcnt :
          (Finset.univ.filter (fun j : Fin 3 =>
            R x (sliceChunk (wordOfFin (3 * r) i) r j.val) = true)).card =
          (if R x (sliceChunk (wordOfFin (3 * r) i) r 0) = true then 1 else 0) +
          (if R x (sliceChunk (wordOfFin (3 * r) i) r 1) = true then 1 else 0) +
          (if R x (sliceChunk (wordOfFin (3 * r) i) r 2) = true then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]
        rfl
      rw [hcnt] at hi
      cases hb0 : R x (sliceChunk (wordOfFin (3 * r) i) r 0) <;>
        cases hb1 : R x (sliceChunk (wordOfFin (3 * r) i) r 1) <;>
        cases hb2 : R x (sliceChunk (wordOfFin (3 * r) i) r 2) <;>
        simp [hb0, hb1, hb2] at hi ⊢
    · intro i₁ _ i₂ _ h
      exact (tupleFinEquiv r 3).injective (f3.injective h)
    · intro p hp
      refine ⟨(tupleFinEquiv r 3).symm (f3.symm p), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddMajPred,
        decide_eq_true_eq] at hp ⊢
      have h0 : sliceChunk (wordOfFin (3 * r) ((tupleFinEquiv r 3).symm (f3.symm p))) r 0 =
          wordOfFin r p.1 := by
        have := wordOfFin_tupleFinEquiv r 3 ((tupleFinEquiv r 3).symm (f3.symm p)) 0
        simpa [f3] using this.symm
      have h1 : sliceChunk (wordOfFin (3 * r) ((tupleFinEquiv r 3).symm (f3.symm p))) r 1 =
          wordOfFin r p.2.1 := by
        have := wordOfFin_tupleFinEquiv r 3 ((tupleFinEquiv r 3).symm (f3.symm p)) 1
        simpa [f3] using this.symm
      have h2 : sliceChunk (wordOfFin (3 * r) ((tupleFinEquiv r 3).symm (f3.symm p))) r 2 =
          wordOfFin r p.2.2 := by
        have := wordOfFin_tupleFinEquiv r 3 ((tupleFinEquiv r 3).symm (f3.symm p)) 2
        simpa [f3] using this.symm
      have hcnt :
          (Finset.univ.filter (fun j : Fin 3 =>
            R x (sliceChunk (wordOfFin (3 * r) ((tupleFinEquiv r 3).symm (f3.symm p))) r j.val) =
              true)).card =
          (if R x (wordOfFin r p.1) = true then 1 else 0) +
          (if R x (wordOfFin r p.2.1) = true then 1 else 0) +
          (if R x (wordOfFin r p.2.2) = true then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
      rw [hcnt]
      cases hR1 : R x (wordOfFin r p.1) <;> cases hR2 : R x (wordOfFin r p.2.1) <;>
        cases hR3 : R x (wordOfFin r p.2.2) <;> simp [hR1, hR2, hR3] at hp ⊢
  have hcount_formula :
      acceptCount (oddMajPred R r 1) x (3 * r) =
        S.card * S.card * S.card + 3 * (S.card * S.card * N.card) := by
    rw [hcard3]
    let A := S ×ˢ (S ×ˢ S)
    let B1 := S ×ˢ (S ×ˢ N)
    let B2 := S ×ˢ (N ×ˢ S)
    let B3 := N ×ˢ (S ×ˢ S)
    have heq :
        Finset.univ.filter (fun p : Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) =>
          (R x (wordOfFin r p.1) && R x (wordOfFin r p.2.1)) ||
          (R x (wordOfFin r p.1) && R x (wordOfFin r p.2.2)) ||
          (R x (wordOfFin r p.2.1) && R x (wordOfFin r p.2.2)) = true) =
        A ∪ B1 ∪ B2 ∪ B3 := by
      ext ⟨a, b, c⟩
      simp only [A, B1, B2, B3, S, N, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_product]
      cases R x (wordOfFin r a) <;> cases R x (wordOfFin r b) <;>
        cases R x (wordOfFin r c) <;> simp
    rw [heq]
    have hd_AB1 : Disjoint A B1 := by
      rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ hA hB
      simp only [A, B1, S, N, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hA hB
      rw [hA.2.2] at hB; cases hB.2.2
    have hd_AB2 : Disjoint (A ∪ B1) B2 := by
      rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ h1 h2
      simp only [A, B1, B2, S, N, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1 <;> (rw [h1.2.1] at h2; cases h2.2.1)
    have hd_AB3 : Disjoint (A ∪ B1 ∪ B2) B3 := by
      rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ h1 h2
      simp only [A, B1, B2, B3, S, N, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> (rw [h1.1] at h2; cases h2.1)
    rw [Finset.card_union_of_disjoint hd_AB3, Finset.card_union_of_disjoint hd_AB2,
      Finset.card_union_of_disjoint hd_AB1]
    simp only [A, B1, B2, B3, Finset.card_product]
    ring
  have hS_eq : (S.card : ℚ) = (acceptCount R x r : ℚ) := rfl
  have hN_eq : (N.card : ℚ) = ((2 ^ r : Nat) : ℚ) - (acceptCount R x r : ℚ) := by
    have hSNQ : (S.card : ℚ) + (N.card : ℚ) = ((2 ^ r : Nat) : ℚ) := by exact_mod_cast hSN
    linarith [hS_eq]
  have hpos : ((2 ^ r : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos r)
  have hpow3 : ((2 ^ (3 * r) : Nat) : ℚ) = ((2 ^ r : Nat) : ℚ) ^ 3 := by
    push_cast; rw [← pow_mul, mul_comm]
  have hcntQ : (acceptCount (oddMajPred R r 1) x (3 * r) : ℚ) =
      (acceptCount R x r : ℚ) ^ 3 +
      3 * ((acceptCount R x r : ℚ) ^ 2 * (((2 ^ r : Nat) : ℚ) - (acceptCount R x r : ℚ))) := by
    have h := congrArg (fun n : Nat => (n : ℚ)) hcount_formula
    push_cast at h
    rw [hS_eq, hN_eq] at h
    rw [h]
    ring
  unfold acceptFrac
  rw [hcntQ, hpow3]
  field_simp [hpos]
  ring

/-- Monotonicity of the 3-majority cubic `p ↦ 3p² - 2p³` on `[0, 1]`. -/
theorem cubic_maj3_mono {a b : ℚ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a ≤ b) :
    3 * a ^ 2 - 2 * a ^ 3 ≤ 3 * b ^ 2 - 2 * b ^ 3 := by
  have hfactor : (3 * b ^ 2 - 2 * b ^ 3) - (3 * a ^ 2 - 2 * a ^ 3) =
      (b - a) * (a * (3 - 2 * a - b) + b * (3 - 2 * b - a)) := by ring
  have h1 : 0 ≤ b - a := by linarith
  have h2 : 0 ≤ 3 - 2 * a - b := by linarith
  have h3 : 0 ≤ 3 - 2 * b - a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hprod : 0 ≤ (b - a) * (a * (3 - 2 * a - b) + b * (3 - 2 * b - a)) :=
    mul_nonneg h1 (add_nonneg (mul_nonneg ha0 h2) (mul_nonneg hb0 h3))
  linarith [hfactor, hprod]

/-- One 3-repetition majority boosts `(5/8, 3/8)` strictly past `(2/3, 1/3)`
(`175/256 ≥ 2/3` and `81/256 ≤ 1/3`). -/
theorem oddMaj_three_boost_five_eighths {R : Word → Word → Bool} {x : Word} {r : Nat} :
    ((5 : ℚ) / 8 ≤ acceptFrac R x r → (2 : ℚ) / 3 ≤ acceptFrac (oddMajPred R r 1) x (3 * r)) ∧
    (acceptFrac R x r ≤ (3 : ℚ) / 8 → acceptFrac (oddMajPred R r 1) x (3 * r) ≤ (1 : ℚ) / 3) := by
  constructor
  · intro hp
    rw [acceptFrac_oddMaj_three]
    have hm := cubic_maj3_mono (by norm_num : (0 : ℚ) ≤ 5 / 8) (acceptFrac_le_one R x r) hp
    linarith [hm, show (2 : ℚ) / 3 ≤ 3 * ((5 : ℚ) / 8) ^ 2 - 2 * ((5 : ℚ) / 8) ^ 3 by norm_num]
  · intro hp
    rw [acceptFrac_oddMaj_three]
    have hm := cubic_maj3_mono (acceptFrac_nonneg R x r) (by norm_num : (3 : ℚ) / 8 ≤ 1) hp
    linarith [hm, show 3 * ((3 : ℚ) / 8) ^ 2 - 2 * ((3 : ℚ) / 8) ^ 3 ≤ (1 : ℚ) / 3 by norm_num]

/-! ## Section 2: Closure Under Polynomial Odd-Majority and Flagship Theorem 1 (`BP·𝒞 = ∃⁺·𝒞`) -/

/-- The language formed by applying `(2 * u(|x|) + 1)`-fold odd majority over `r(|x|)`-bit coin
chunks to a base language `A` on paired inputs `w = pairWord x C`. -/
def oddMajLang (A : Lang) (r u : PolyExpr) : Lang :=
  fun w =>
    oddMajPred (fun x c => A (pairWord x c))
      (r.eval (fstWord w).length) (u.eval (fstWord w).length) (fstWord w) (sndWord w)

/-- A complexity class `𝒞` is closed under polynomial-width odd-majority voting. -/
def ClosedUnderPolyOddMaj (𝒞 : CompClass) : Prop :=
  ∀ {A : Lang} (r u : PolyExpr), 𝒞 A → 𝒞 (oddMajLang A r u)

private def majLoopStepGuarded (A : Lang) (r u : PolyExpr) (st w : Word) : Word :=
  let idx := fstWord st
  let cnt := sndWord st
  let x := fstWord w
  let bound := unaryWord (2 * u.eval x.length + 1)
  if unaryLeW bound idx then st
  else
    let chunk := sliceChunk (sndWord w) (r.eval x.length) idx.length
    let cnt' := if A (pairWord x chunk) = true then true :: cnt else cnt
    pairWord (true :: idx) cnt'

private theorem repeat_succ_left_aux {α : Type} (f : α → α) :
    ∀ (n : Nat) (a : α), Nat.repeat f (n + 1) a = Nat.repeat f n (f a)
  | 0, _ => rfl
  | n + 1, a => congrArg f (repeat_succ_left_aux f n a)

private theorem repeat_majLoopStepGuarded (A : Lang) (r u : PolyExpr) (w : Word) :
    ∀ (k : Nat) (idx cnt : Word),
      idx.length + k ≤ 2 * u.eval (fstWord w).length + 1 →
      Nat.repeat (fun st => majLoopStepGuarded A r u st w) k (pairWord idx cnt) =
        pairWord (List.replicate k true ++ idx)
          (List.replicate
            ((Finset.univ.filter (fun j : Fin k =>
              A (pairWord (fstWord w)
                (sliceChunk (sndWord w) (r.eval (fstWord w).length) (idx.length + j.val))) =
                true)).card) true ++ cnt)
  | 0, idx, cnt, _ => by simp [Nat.repeat]
  | k + 1, idx, cnt, hle => by
      rw [repeat_succ_left_aux]
      have hnotle : unaryLeW (unaryWord (2 * u.eval (fstWord w).length + 1)) idx = false := by
        rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
        omega
      have h1 : majLoopStepGuarded A r u (pairWord idx cnt) w =
          pairWord (true :: idx)
            (if A (pairWord (fstWord w)
                (sliceChunk (sndWord w) (r.eval (fstWord w).length) idx.length)) = true
             then true :: cnt else cnt) := by
        simp only [majLoopStepGuarded, fstWord_pairWord, sndWord_pairWord, hnotle,
          Bool.false_eq_true, ↓reduceIte]
      rw [h1, repeat_majLoopStepGuarded A r u w k (true :: idx) _ (by simp; omega)]
      have hidx : List.replicate k true ++ (true :: idx) = List.replicate (k + 1) true ++ idx := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
          List.replicate_succ, List.cons_append]
      have hcard :
          (Finset.univ.filter (fun j : Fin (k + 1) =>
            A (pairWord (fstWord w)
              (sliceChunk (sndWord w) (r.eval (fstWord w).length) (idx.length + j.val))) =
              true)).card =
          (Finset.univ.filter (fun j : Fin k =>
            A (pairWord (fstWord w)
              (sliceChunk (sndWord w) (r.eval (fstWord w).length) ((true :: idx).length + j.val))) =
              true)).card +
          (if A (pairWord (fstWord w)
              (sliceChunk (sndWord w) (r.eval (fstWord w).length) idx.length)) = true
           then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
        simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, List.length_cons]
        have hidx_add : ∀ j : Fin k, idx.length + (j.val + 1) = idx.length + 1 + j.val := by
          intro j; omega
        simp only [hidx_add]
        exact Nat.add_comm _ _
      congr 1
      · rw [hcard]
        split_ifs with hA
        · rw [List.replicate_succ', List.append_assoc]; rfl
        · simp

/-- Concrete `PClass` is closed under polynomial-width odd-majority voting (`CorePolyTimeFn` loop). -/
theorem pClass_closedUnderPolyOddMaj : ClosedUnderPolyOddMaj PClass := by
  intro A r u hA
  let boundFn : Word → Word := fun w => unaryWord (2 * u.eval (fstWord w).length + 1)
  have hbound : CorePolyTimeFn boundFn :=
    (core_comp (core_polyExpr_unary (.add (.mul (.const 2) u) (.const 1))) core_fst).of_eq fun w => by
      simp [boundFn, PolyExpr.eval]
  have hst := core_fst_of core_snd
  have hw := core_snd_of core_snd
  have hidx := core_fst_of hst
  have hcnt := core_snd_of hst
  have hx := core_fst_of hw
  have hC := core_snd_of hw
  have hbd_p : CorePolyTimeFn (fun p => boundFn (sndWord (sndWord p))) :=
    core_comp hbound hw
  have hguard := core_unaryLeW hbd_p hidx
  have hr_u : CorePolyTimeFn (fun p => unaryWord (r.eval (fstWord (sndWord (sndWord p))).length)) :=
    core_comp (core_polyExpr_unary r) hx
  have hchunk := core_sliceChunk hC hr_u hidx
  have heval : CorePolyTimeFn (fun p => [A (pairWord (fstWord (sndWord (sndWord p)))
      (sliceChunk (sndWord (sndWord (sndWord p))) (r.eval (fstWord (sndWord (sndWord p))).length)
        (fstWord (fstWord (sndWord p))).length))]) :=
    (core_comp hA (core_pair hx hchunk)).of_eq fun p => by
      simp only [unaryWord_length]
  have hcnt' := core_iteBool heval (core_consBit_of hcnt true) hcnt
  have hstep : CorePolyTimeFn (fun p =>
      majLoopStepGuarded A r u (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hguard hst (core_pair (core_consBit_of hidx true) hcnt')).of_eq fun p => by
      simp only [majLoopStepGuarded, boundFn]
  rcases hbound with ⟨wb⟩
  have hloop := @core_loopN_bounded boundFn (fun _ => pairWord [] []) (majLoopStepGuarded A r u)
    ⟨wb⟩ (core_const (pairWord [] [])) hstep
    (fun w st => ∃ idx cnt, st = pairWord idx cnt ∧
      idx.length ≤ (boundFn w).length ∧ cnt.length ≤ idx.length)
    (3 * wb.coeff + 2) wb.deg
    (fun _ => ⟨[], [], rfl, Nat.zero_le _, Nat.le_refl 0⟩)
    (fun w st hinv => by
      rcases hinv with ⟨idx, cnt, rfl, hidx_le, hcnt_le⟩
      have h1 : 1 ≤ (w.length + 1) ^ wb.deg := Nat.pow_pos (Nat.succ_pos w.length)
      have hb_le := wb.len_le w
      have hbd : (pairWord idx cnt).length ≤ (3 * wb.coeff + 2) * (w.length + 1) ^ wb.deg := by
        rw [pairWord_length]
        calc
          2 * idx.length + cnt.length + 1
              ≤ 3 * (wb.coeff * (w.length + 1) ^ wb.deg) + 1 := by omega
          _ ≤ 3 * wb.coeff * (w.length + 1) ^ wb.deg + 2 * (w.length + 1) ^ wb.deg := by
              rw [Nat.mul_assoc]; omega
          _ = (3 * wb.coeff + 2) * (w.length + 1) ^ wb.deg := by ring
      refine ⟨hbd, ?_⟩
      by_cases hge : (boundFn w).length ≤ idx.length
      · have hleT : unaryLeW (unaryWord (2 * u.eval (fstWord w).length + 1)) idx = true := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_true_eq]
          simpa [boundFn, unaryWord_length] using hge
        exact ⟨idx, cnt, by
          simp only [majLoopStepGuarded, fstWord_pairWord, hleT, ↓reduceIte], hidx_le, hcnt_le⟩
      · have hleF : unaryLeW (unaryWord (2 * u.eval (fstWord w).length + 1)) idx = false := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
          simpa [boundFn, unaryWord_length] using hge
        refine ⟨true :: idx,
          if A (pairWord (fstWord w)
              (sliceChunk (sndWord w) (r.eval (fstWord w).length) idx.length)) = true
          then true :: cnt else cnt,
          by simp only [majLoopStepGuarded, fstWord_pairWord, sndWord_pairWord, hleF,
            Bool.false_eq_true, ↓reduceIte],
          by simp; omega, ?_⟩
        split_ifs <;> (simp; omega))
  have hthresh : CorePolyTimeFn (fun w => unaryWord (u.eval (fstWord w).length + 1)) :=
    (core_comp (core_polyExpr_unary (.add u (.const 1))) core_fst).of_eq fun w => by
      simp [PolyExpr.eval]
  have hres := core_unaryLeW hthresh (core_snd_of hloop)
  exact hres.of_eq fun w => by
    have hrun := repeat_majLoopStepGuarded A r u w (2 * u.eval (fstWord w).length + 1) [] []
      (by simp)
    simp only [boundFn, unaryWord_length, List.length_nil, Nat.zero_add, List.append_nil] at hrun ⊢
    rw [hrun, sndWord_pairWord, unaryLeW_eq, unaryWord_length, List.length_replicate]
    rfl

/-- `ComplOp` preserves `ClosedUnderPolyOddMaj` (by exact odd-majority self-duality). -/
theorem complOp_closedUnderPolyOddMaj {𝒞 : CompClass} (hM : ClosedUnderPolyOddMaj 𝒞) :
    ClosedUnderPolyOddMaj (ComplOp 𝒞) := by
  intro A r u hA
  change 𝒞 (fun w => !oddMajLang A r u w)
  have heq : (fun w => !oddMajLang A r u w) = oddMajLang (fun z => !A z) r u := by
    funext w
    simp only [oddMajLang]
    exact (oddMajPred_not (fun x c => A (pairWord x c))
      (r.eval (fstWord w).length) (u.eval (fstWord w).length) (fstWord w) (sndWord w)).symm
  rw [heq]
  exact hM r u hA

private theorem pairWord_append_right (x y pad : Word) :
    pairWord x y ++ pad = pairWord x (y ++ pad) := by
  simp [pairWord, List.append_assoc]

private def padToLen (w : Word) (L : Nat) : Word :=
  w ++ List.replicate (L - w.length) false

private theorem padToLen_length {w : Word} {L : Nat} (h : w.length ≤ L) :
    (padToLen w L).length = L := by
  simp only [padToLen, List.length_append, List.length_replicate]; omega

/-- Constructs `List.replicate (f u).length false` in `CorePolyTimeFn`. -/
theorem core_replicateFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length false) := by
  rcases hf with ⟨wf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hout := core_snd_of hst
  let step : Word → Word := fun st =>
    if (fstWord st).isEmpty then st else pairWord (fstWord st).tail (false :: sndWord st)
  have hstep : CorePolyTimeFn (fun p => step (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq fun p => by
        rfl
  have hrep : ∀ (n : Nat) (rem out : Word), rem.length = n →
      Nat.repeat step n (pairWord rem out) = pairWord [] (List.replicate n false ++ out) := by
    intro n; induction n with
    | zero =>
        intro rem out h
        have hr0 : rem = [] := List.eq_nil_of_length_eq_zero h
        subst hr0; rfl
    | succ n ih =>
        intro rem out h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            rw [repeat_succ_left_aux]
            have h1 : step (pairWord (b :: rs) out) = pairWord rs (false :: out) := by
              simp [step, fstWord_pairWord, sndWord_pairWord]
            rw [h1, ih rs (false :: out) (Nat.succ.inj h)]
            congr 1
            rw [← List.singleton_append (x := false) (l := out), ← List.append_assoc,
              ← List.replicate_succ', List.replicate_succ, List.cons_append]
  have hloop := @core_loopN_bounded f (fun u => pairWord (f u) []) (fun st _ => step st)
    ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u st => ∃ rem out, st = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (2 * wf.coeff + 1) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, out, rfl, hlen⟩
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hf_le := wf.len_le u
      have hbd : (pairWord rem out).length ≤ (2 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by
        rw [pairWord_length]
        calc
          2 * rem.length + out.length + 1
              ≤ 2 * (wf.coeff * (u.length + 1) ^ wf.deg) + 1 := by omega
          _ ≤ 2 * wf.coeff * (u.length + 1) ^ wf.deg + (u.length + 1) ^ wf.deg := by
              rw [Nat.mul_assoc]; omega
          _ = (2 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step, fstWord_pairWord], hlen⟩
      | cons _ rs =>
          refine ⟨rs, false :: out, by simp [step, fstWord_pairWord, sndWord_pairWord], ?_⟩
          simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hrep (f u).length (f u) [] rfl, sndWord_pairWord, List.append_nil]

private def packChunkStep (r M P u : PolyExpr) (st p : Word) : Word :=
  let idx := fstWord st
  let acc := sndWord st
  let w := fstWord p
  let Y := sndWord p
  let x := fstWord w
  let C := sndWord w
  let bound := unaryWord (2 * u.eval x.length + 1)
  if unaryLeW bound idx then st
  else
    let c := sliceChunk C (r.eval x.length) idx.length
    let y := sliceChunk Y (M.eval x.length) idx.length
    let raw := pairWord c y
    let padded := raw ++ List.replicate (P.eval x.length - raw.length) false
    pairWord (true :: idx) (acc ++ padded)

private theorem repeat_packChunkStep (r M P u : PolyExpr) (p : Word) :
    ∀ (k : Nat) (idx acc : Word),
      idx.length + k ≤ 2 * u.eval (fstWord (fstWord p)).length + 1 →
      Nat.repeat (fun st => packChunkStep r M P u st p) k (pairWord idx acc) =
        pairWord (List.replicate k true ++ idx)
          (acc ++ concatWords k (fun j : Fin k =>
            let x := fstWord (fstWord p)
            let c := sliceChunk (sndWord (fstWord p)) (r.eval x.length) (idx.length + j.val)
            let y := sliceChunk (sndWord p) (M.eval x.length) (idx.length + j.val)
            padToLen (pairWord c y) (P.eval x.length)))
  | 0, idx, acc, _ => by simp [Nat.repeat, concatWords]
  | k + 1, idx, acc, hle => by
      rw [repeat_succ_left_aux]
      let x := fstWord (fstWord p)
      have hnotle : unaryLeW (unaryWord (2 * u.eval x.length + 1)) idx = false := by
        rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
        dsimp only [x]; omega
      let c0 := sliceChunk (sndWord (fstWord p)) (r.eval x.length) idx.length
      let y0 := sliceChunk (sndWord p) (M.eval x.length) idx.length
      let pad0 := padToLen (pairWord c0 y0) (P.eval x.length)
      have h1 : packChunkStep r M P u (pairWord idx acc) p =
          pairWord (true :: idx) (acc ++ pad0) := by
        simp only [packChunkStep, pad0, padToLen, c0, y0, x, fstWord_pairWord, sndWord_pairWord,
          hnotle, Bool.false_eq_true, ↓reduceIte]
      rw [h1, repeat_packChunkStep r M P u p k (true :: idx) (acc ++ pad0) (by simp; omega)]
      have hidx : List.replicate k true ++ (true :: idx) = List.replicate (k + 1) true ++ idx := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
          List.replicate_succ, List.cons_append]
      congr 1
      rw [List.append_assoc]
      congr 1
      simp only [concatWords, Fin.val_zero, Nat.add_zero, Fin.val_succ, List.length_cons]
      congr 1
      apply congrArg (concatWords k)
      funext j
      have hadd : idx.length + (j.val + 1) = idx.length + 1 + j.val := by omega
      simp only [hadd]

private def packChunks (r M P u : PolyExpr) (p : Word) : Word :=
  let t := 2 * u.eval (fstWord (fstWord p)).length + 1
  pairWord (fstWord (fstWord p))
    (sndWord (Nat.repeat (fun st => packChunkStep r M P u st p) t (pairWord [] [])))

private theorem packChunks_eval (r M P u : PolyExpr) (w Y : Word) :
    let x := fstWord w
    let C := sndWord w
    let tn := 2 * u.eval x.length + 1
    packChunks r M P u (pairWord w Y) =
      pairWord x (concatWords tn (fun j : Fin tn =>
        padToLen (pairWord (sliceChunk C (r.eval x.length) j.val)
          (sliceChunk Y (M.eval x.length) j.val)) (P.eval x.length))) := by
  intro x C tn
  have hrun := repeat_packChunkStep r M P u (pairWord w Y) tn [] []
    (by simp [tn, x, fstWord_pairWord])
  simp only [packChunks, fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.zero_add,
    List.nil_append] at hrun ⊢
  rw [hrun, sndWord_pairWord]

private theorem core_packChunks (r M P u : PolyExpr)
    (hPge : ∀ n : Nat, 2 * r.eval n + M.eval n + 1 ≤ P.eval n) :
    CorePolyTimeFn (packChunks r M P u) := by
  let tPoly : PolyExpr := .add (.mul (.const 2) u) (.const 1)
  let boundFn : Word → Word := fun p => unaryWord (tPoly.eval (fstWord (fstWord p)).length)
  have hff : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of core_fst
  have hbound : CorePolyTimeFn boundFn :=
    @core_comp (fun p => fstWord (fstWord p)) (fun x => unaryWord (tPoly.eval x.length))
      (core_polyExpr_unary tPoly) hff
  have hPFn : CorePolyTimeFn (fun p => unaryWord (P.eval (fstWord (fstWord p)).length)) :=
    @core_comp (fun p => fstWord (fstWord p)) (fun x => unaryWord (P.eval x.length))
      (core_polyExpr_unary P) hff
  have hstep : CorePolyTimeFn (fun q =>
      packChunkStep r M P u (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hst := core_fst_of core_snd
    have hp := core_snd_of core_snd
    have hidx := core_fst_of hst
    have hacc := core_snd_of hst
    have hw := core_fst_of hp
    have hY := core_snd_of hp
    have hx := core_fst_of hw
    have hC := core_snd_of hw
    have hbd_q := core_comp hbound hp
    have hguard := core_unaryLeW hbd_q hidx
    have hr_q := core_comp (core_polyExpr_unary r) hx
    have hM_q := core_comp (core_polyExpr_unary M) hx
    have hP_q := core_comp (core_polyExpr_unary P) hx
    have hc := core_sliceChunk hC hr_q hidx
    have hy := core_sliceChunk hY hM_q hidx
    have hraw := core_pair hc hy
    have hpadLen := core_dropUnaryW hraw hP_q
    have hpad := core_replicateFalse hpadLen
    have hpadded := core_append hraw hpad
    exact (core_iteBool hguard hst
      (core_pair (core_consBit_of hidx true) (core_append hacc hpadded))).of_eq fun q => by
        simp only [packChunkStep, boundFn, tPoly, PolyExpr.eval, dropUnaryW_eq, unaryWord_length,
          List.length_drop]
  rcases hbound with ⟨wb⟩
  rcases hPFn with ⟨wP⟩
  let cLoop := 2 * wb.coeff + wb.coeff * wP.coeff + 2
  let kLoop := wb.deg + wP.deg
  have hloop := @core_loopN_bounded boundFn (fun _ => pairWord [] []) (packChunkStep r M P u)
    ⟨wb⟩ (core_const (pairWord [] [])) hstep
    (fun p st => ∃ idx acc, st = pairWord idx acc ∧
      idx.length ≤ (boundFn p).length ∧
      acc.length ≤ idx.length * P.eval (fstWord (fstWord p)).length)
    cLoop kLoop
    (fun _ => ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _⟩)
    (fun p st hinv => by
      rcases hinv with ⟨idx, acc, rfl, hidx_le, hacc_le⟩
      have hpos : 1 ≤ p.length + 1 := Nat.succ_pos p.length
      have h1 : 1 ≤ (p.length + 1) ^ kLoop := Nat.pow_pos hpos
      have hb_le : (boundFn p).length ≤ wb.coeff * (p.length + 1) ^ wb.deg := wb.len_le p
      have hP_le : P.eval (fstWord (fstWord p)).length ≤ wP.coeff * (p.length + 1) ^ wP.deg := by
        simpa [unaryWord_length] using wP.len_le p
      have hb_le' : (boundFn p).length ≤ wb.coeff * (p.length + 1) ^ kLoop :=
        le_trans hb_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (Nat.le_add_right _ _)))
      have hprod_le : (boundFn p).length * P.eval (fstWord (fstWord p)).length ≤
          (wb.coeff * wP.coeff) * (p.length + 1) ^ kLoop := by
        calc
          (boundFn p).length * P.eval (fstWord (fstWord p)).length
              ≤ (wb.coeff * (p.length + 1) ^ wb.deg) * (wP.coeff * (p.length + 1) ^ wP.deg) :=
                Nat.mul_le_mul hb_le hP_le
          _ = (wb.coeff * wP.coeff) * (p.length + 1) ^ kLoop := by
              dsimp only [kLoop]; rw [Nat.pow_add]; ring
      have hbd : (pairWord idx acc).length ≤ cLoop * (p.length + 1) ^ kLoop := by
        rw [pairWord_length]
        have hacc' : acc.length ≤ (wb.coeff * wP.coeff) * (p.length + 1) ^ kLoop :=
          le_trans hacc_le (le_trans (Nat.mul_le_mul_right _ hidx_le) hprod_le)
        calc
          2 * idx.length + acc.length + 1
              ≤ 2 * (wb.coeff * (p.length + 1) ^ kLoop) +
                  (wb.coeff * wP.coeff) * (p.length + 1) ^ kLoop +
                  2 * (p.length + 1) ^ kLoop := by omega
          _ = cLoop * (p.length + 1) ^ kLoop := by dsimp only [cLoop]; ring
      refine ⟨hbd, ?_⟩
      by_cases hge : (boundFn p).length ≤ idx.length
      · have hleT : unaryLeW (unaryWord (2 * u.eval (fstWord (fstWord p)).length + 1)) idx = true := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_true_eq]
          simpa [boundFn, tPoly, PolyExpr.eval, unaryWord_length] using hge
        exact ⟨idx, acc, by
          simp only [packChunkStep, fstWord_pairWord, hleT, ↓reduceIte], hidx_le, hacc_le⟩
      · have hleF : unaryLeW (unaryWord (2 * u.eval (fstWord (fstWord p)).length + 1)) idx = false := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
          simpa [boundFn, tPoly, PolyExpr.eval, unaryWord_length] using hge
        let x := fstWord (fstWord p)
        let c := sliceChunk (sndWord (fstWord p)) (r.eval x.length) idx.length
        let y := sliceChunk (sndWord p) (M.eval x.length) idx.length
        have hc_le : c.length ≤ r.eval x.length := List.length_take_le _ _
        have hy_le : y.length ≤ M.eval x.length := List.length_take_le _ _
        have hraw_le : (pairWord c y).length ≤ P.eval x.length := by
          have hP' := hPge x.length
          rw [pairWord_length]; omega
        refine ⟨true :: idx, acc ++ padToLen (pairWord c y) (P.eval x.length),
          by simp only [packChunkStep, padToLen, x, c, y, fstWord_pairWord, sndWord_pairWord,
            hleF, Bool.false_eq_true, ↓reduceIte],
          by simp; omega, ?_⟩
        rw [List.length_append, padToLen_length hraw_le, List.length_cons, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right hacc_le _)
  exact (core_pair (core_fst_of core_fst) (core_snd_of hloop)).of_eq fun p => by
    simp [packChunks, boundFn, tPoly, PolyExpr.eval, unaryWord_length]

/-- `ExistsOp` preserves `ClosedUnderPolyOddMaj` whenever `𝒞` has `ClosedUnderPolyPullback`
and `ClosedUnderPolyOddMaj`. -/
theorem existsOp_closedUnderPolyOddMaj {𝒞 : CompClass}
    (hP : ClosedUnderPolyPullback 𝒞) (hM : ClosedUnderPolyOddMaj 𝒞) :
    ClosedUnderPolyOddMaj (ExistsOp 𝒞) := by
  intro A r u hA
  rcases hA with ⟨m, B, hB, hspec⟩
  let M : PolyExpr := m.comp (PolyExpr.pairLen r)
  let P : PolyExpr := .add (.add (.mul (.const 2) r) M) (.const 1)
  let tPoly : PolyExpr := .add (.mul (.const 2) u) (.const 1)
  let mY : PolyExpr := .mul tPoly M
  let unpackFn : Word → Word := fun q =>
    let x := fstWord q
    let z := sndWord q
    let c := fstWord z
    let y := takeUnaryW (unaryWord (m.eval (pairWord x c).length)) (sndWord z)
    pairWord (pairWord x c) y
  have hunpack : CorePolyTimeFn unpackFn :=
    core_pair (core_pair core_fst (core_fst_of core_snd))
      (core_takeUnaryW
        (core_comp (core_polyExpr_unary m) (core_pair core_fst (core_fst_of core_snd)))
        (core_snd_of core_snd))
  let B' : Lang := fun q => B (unpackFn q)
  have hMajB' : 𝒞 (oddMajLang B' P u) := hM P u (hP hB hunpack)
  have hpack : CorePolyTimeFn (packChunks r M P u) :=
    core_packChunks r M P u (fun n => by simp [P, PolyExpr.eval])
  refine ⟨mY, fun p => oddMajLang B' P u (packChunks r M P u p), hP hMajB' hpack, fun w => ?_⟩
  let x := fstWord w
  let C := sndWord w
  let tn := 2 * u.eval x.length + 1
  have hx_le : x.length ≤ w.length := fstWord_length_le w
  have hpad_take : ∀ (Y : Word), Y.length = mY.eval w.length → ∀ j : Fin tn,
      B' (pairWord x (sliceChunk (sndWord (packChunks r M P u (pairWord w Y))) (P.eval x.length) j.val)) =
        B (pairWord (pairWord x (sliceChunk C (r.eval x.length) j.val))
          ((sliceChunk Y (M.eval x.length) j.val).take
            (m.eval (pairWord x (sliceChunk C (r.eval x.length) j.val)).length))) := by
    intro Y hYlen j
    rw [packChunks_eval r M P u w Y, sndWord_pairWord]
    have hlen_each : ∀ k : Fin tn,
        (padToLen (pairWord (sliceChunk C (r.eval x.length) k.val)
          (sliceChunk Y (M.eval x.length) k.val)) (P.eval x.length)).length = P.eval x.length := by
      intro k
      apply padToLen_length
      have hc_le : (sliceChunk C (r.eval x.length) k.val).length ≤ r.eval x.length :=
        List.length_take_le _ _
      have hy_le : (sliceChunk Y (M.eval x.length) k.val).length ≤ M.eval x.length :=
        List.length_take_le _ _
      simp only [pairWord_length, P, PolyExpr.eval]; omega
    rw [sliceChunk_concatWords tn (P.eval x.length) _ hlen_each j]
    simp only [B', unpackFn, padToLen, pairWord_append_right, fstWord_pairWord, sndWord_pairWord,
      takeUnaryW_eq, unaryWord_length]
    have hy_len : (sliceChunk Y (M.eval x.length) j.val).length = M.eval x.length := by
      apply sliceChunk_length
      have h1 : (j.val + 1) * M.eval x.length ≤ tn * M.eval x.length :=
        Nat.mul_le_mul_right _ j.isLt
      have h2 : tn * M.eval x.length ≤ mY.eval w.length := by
        simp only [mY, tPoly, PolyExpr.eval, tn]
        exact Nat.mul_le_mul (by have := u.eval_mono hx_le; omega) (M.eval_mono hx_le)
      omega
    have hm_le : m.eval (pairWord x (sliceChunk C (r.eval x.length) j.val)).length ≤
        (sliceChunk Y (M.eval x.length) j.val).length := by
      rw [hy_len]
      simp only [M, PolyExpr.eval_comp, PolyExpr.eval_pairLen]
      apply m.eval_mono
      have hc_le : (sliceChunk C (r.eval x.length) j.val).length ≤ r.eval x.length :=
        List.length_take_le _ _
      rw [pairWord_length]; omega
    rw [List.take_append_of_le_length hm_le]
  constructor
  · intro hMaj
    simp only [oddMajLang, oddMajPred, decide_eq_true_eq] at hMaj
    have hex : ∀ j : Fin tn, ∃ y : Word, y.length = M.eval x.length ∧
        (A (pairWord x (sliceChunk C (r.eval x.length) j.val)) = true →
          B (pairWord (pairWord x (sliceChunk C (r.eval x.length) j.val))
            (y.take (m.eval (pairWord x (sliceChunk C (r.eval x.length) j.val)).length))) = true) := by
      intro j
      by_cases hAj : A (pairWord x (sliceChunk C (r.eval x.length) j.val)) = true
      · rcases (hspec _).mp hAj with ⟨y0, hy0len, hBy0⟩
        have hm_le : m.eval (pairWord x (sliceChunk C (r.eval x.length) j.val)).length ≤
            M.eval x.length := by
          simp only [M, PolyExpr.eval_comp, PolyExpr.eval_pairLen]
          apply m.eval_mono
          have hc_le : (sliceChunk C (r.eval x.length) j.val).length ≤ r.eval x.length :=
            List.length_take_le _ _
          rw [pairWord_length]; omega
        refine ⟨padToLen y0 (M.eval x.length), padToLen_length (hy0len ▸ hm_le), fun _ => ?_⟩
        simp only [padToLen]
        rw [List.take_left' hy0len]
        exact hBy0
      · exact ⟨List.replicate (M.eval x.length) false, List.length_replicate,
          fun h => absurd h hAj⟩
    choose fY hfYlen hfYgood using hex
    let Ycore := concatWords tn fY
    have hYcore_len : Ycore.length = tn * M.eval x.length :=
      concatWords_length tn (M.eval x.length) fY hfYlen
    have hYcore_le : Ycore.length ≤ mY.eval w.length := by
      rw [hYcore_len]
      simp only [mY, tPoly, PolyExpr.eval, tn]
      exact Nat.mul_le_mul (by have := u.eval_mono hx_le; omega) (M.eval_mono hx_le)
    let Y := padToLen Ycore (mY.eval w.length)
    have hYlen : Y.length = mY.eval w.length := padToLen_length hYcore_le
    refine ⟨Y, hYlen, ?_⟩
    simp only [oddMajLang, oddMajPred, decide_eq_true_eq]
    have hpf : fstWord (packChunks r M P u (pairWord w Y)) = x := by
      rw [packChunks_eval r M P u w Y, fstWord_pairWord]
    rw [hpf]
    have hsub :
        Finset.univ.filter (fun j : Fin tn =>
          A (pairWord x (sliceChunk C (r.eval x.length) j.val)) = true) ⊆
        Finset.univ.filter (fun j : Fin tn =>
          B' (pairWord x (sliceChunk (sndWord (packChunks r M P u (pairWord w Y)))
            (P.eval x.length) j.val)) = true) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hpad_take Y hYlen j]
      have hsliceY : sliceChunk Y (M.eval x.length) j.val = fY j := by
        have hdrop_take : sliceChunk (Ycore ++ List.replicate (mY.eval w.length - Ycore.length) false)
            (M.eval x.length) j.val = sliceChunk Ycore (M.eval x.length) j.val := by
          unfold sliceChunk
          have hle1 : j.val * M.eval x.length ≤ Ycore.length := by
            rw [hYcore_len]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt j.isLt)
          have hle2 : M.eval x.length ≤ (Ycore.drop (j.val * M.eval x.length)).length := by
            rw [List.length_drop, hYcore_len]
            have h1 : (j.val + 1) * M.eval x.length ≤ tn * M.eval x.length :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          rw [List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2]
        rw [show Y = Ycore ++ List.replicate (mY.eval w.length - Ycore.length) false from rfl,
          hdrop_take]
        exact sliceChunk_concatWords tn (M.eval x.length) fY hfYlen j
      rw [hsliceY]
      exact hfYgood j hj
    exact le_trans hMaj (Finset.card_le_card hsub)
  · rintro ⟨Y, hYlen, hMaj⟩
    simp only [oddMajLang, oddMajPred, decide_eq_true_eq] at hMaj ⊢
    have hpf : fstWord (packChunks r M P u (pairWord w Y)) = x := by
      rw [packChunks_eval r M P u w Y, fstWord_pairWord]
    rw [hpf] at hMaj
    have hsub :
        Finset.univ.filter (fun j : Fin tn =>
          B' (pairWord x (sliceChunk (sndWord (packChunks r M P u (pairWord w Y)))
            (P.eval x.length) j.val)) = true) ⊆
        Finset.univ.filter (fun j : Fin tn =>
          A (pairWord x (sliceChunk C (r.eval x.length) j.val)) = true) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hpad_take Y hYlen j] at hj
      rw [hspec]
      have hy_len : (sliceChunk Y (M.eval x.length) j.val).length = M.eval x.length := by
        apply sliceChunk_length
        have h1 : (j.val + 1) * M.eval x.length ≤ tn * M.eval x.length :=
          Nat.mul_le_mul_right _ j.isLt
        have h2 : tn * M.eval x.length ≤ mY.eval w.length := by
          simp only [mY, tPoly, PolyExpr.eval, tn]
          exact Nat.mul_le_mul (by have := u.eval_mono hx_le; omega) (M.eval_mono hx_le)
        omega
      have hm_le : m.eval (pairWord x (sliceChunk C (r.eval x.length) j.val)).length ≤
          M.eval x.length := by
        simp only [M, PolyExpr.eval_comp, PolyExpr.eval_pairLen]
        apply m.eval_mono
        have hc_le : (sliceChunk C (r.eval x.length) j.val).length ≤ r.eval x.length :=
          List.length_take_le _ _
        rw [pairWord_length]; omega
      exact ⟨(sliceChunk Y (M.eval x.length) j.val).take
          (m.eval (pairWord x (sliceChunk C (r.eval x.length) j.val)).length),
        by rw [List.length_take, hy_len, Nat.min_eq_left hm_le], hj⟩
    exact le_trans hMaj (Finset.card_le_card hsub)

/-- `ForallOp` preserves `ClosedUnderPolyOddMaj` whenever `𝒞` has `ClosedUnderPolyPullback`
and `ClosedUnderPolyOddMaj`. -/
theorem forallOp_closedUnderPolyOddMaj {𝒞 : CompClass}
    (hP : ClosedUnderPolyPullback 𝒞) (hM : ClosedUnderPolyOddMaj 𝒞) :
    ClosedUnderPolyOddMaj (ForallOp 𝒞) := by
  have heq : ForallOp 𝒞 = ComplOp (ExistsOp (ComplOp 𝒞)) := by
    funext L; apply propext
    calc
      ForallOp 𝒞 L ↔ ComplOp (ComplOp (ForallOp 𝒞)) L := (complOp_complOp_iff _ L).symm
      _ ↔ ComplOp (ExistsOp (ComplOp 𝒞)) L := by
        have h : ComplOp (ForallOp 𝒞) = ExistsOp (ComplOp 𝒞) :=
          funext fun A => propext (complOp_forallOp_iff 𝒞 A)
        rw [h]
  rw [heq]
  exact @complOp_closedUnderPolyOddMaj (ExistsOp (ComplOp 𝒞))
    (@existsOp_closedUnderPolyOddMaj (ComplOp 𝒞) (complOp_closedUnderPolyPullback hP)
      (complOp_closedUnderPolyOddMaj hM))

/-- Every level `Σ_k^P` and `Π_k^P` is closed under polynomial odd-majority voting. -/
theorem sigmaK_piK_closedUnderPolyOddMaj :
    ∀ k : Nat, ClosedUnderPolyOddMaj (SigmaK k) ∧ ClosedUnderPolyOddMaj (PiK k)
  | 0 => ⟨pClass_closedUnderPolyOddMaj, pClass_closedUnderPolyOddMaj⟩
  | k + 1 =>
      let ⟨hMS, hMP⟩ := sigmaK_piK_closedUnderPolyOddMaj k
      let ⟨hPS, hPP⟩ := sigmaK_piK_closedUnderPolyPullback k
      ⟨existsOp_closedUnderPolyOddMaj hPP hMP, forallOp_closedUnderPolyOddMaj hPS hMS⟩

/-- `NPClass` is closed under polynomial odd-majority voting. -/
theorem npClass_closedUnderPolyOddMaj : ClosedUnderPolyOddMaj NPClass :=
  (sigmaK_piK_closedUnderPolyOddMaj 1).1

/-- `CoNPClass` is closed under polynomial odd-majority voting. -/
theorem coNPClass_closedUnderPolyOddMaj : ClosedUnderPolyOddMaj CoNPClass :=
  complOp_closedUnderPolyOddMaj npClass_closedUnderPolyOddMaj

/-- **Flagship Theorem 1 (Zachos 1988 Majority Amplification: `BP·𝒞 = ∃⁺·𝒞`):**
For every complexity class `𝒞` closed under polynomial odd-majority voting, the bounded-error
probabilistic operator `BP·𝒞` (`≥ 2/3` vs `≤ 1/3`) coincides identically with the overwhelming
majority quantifier `∃⁺·𝒞` (error `≤ 2^{-q(|x|)}` for every polynomial `q`). -/
theorem zachos_bp_amplification {𝒞 : CompClass} (hM : ClosedUnderPolyOddMaj 𝒞) (L : Lang) :
    BPOp 𝒞 L ↔ OverwhelmingOp 𝒞 L := by
  constructor
  · rintro ⟨r, A, hA, hspec⟩ q hq
    rcases exists_polyExpr_ge_of_polyBound hq with ⟨qP, hqP⟩
    let uP : PolyExpr := .mul (.const 6) qP
    let R : PolyExpr := .mul (.add (.mul (.const 12) qP) (.const 1)) r
    refine ⟨R, oddMajLang A r uP, hM r uP hA, fun x => ?_⟩
    have hx := hspec x
    have hqle : q x.length ≤ qP.eval x.length := hqP x.length
    have hpow : ((2 ^ q x.length : Nat) : ℚ) ≤ ((2 ^ qP.eval x.length : Nat) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hqle
    have hinv : (1 : ℚ) / ((2 ^ qP.eval x.length : Nat) : ℚ) ≤
        (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
    have hcongr :
        acceptFrac (fun u c => oddMajLang A r uP (pairWord u c)) x (R.eval x.length) =
        acceptFrac (oddMajPred (fun u c => A (pairWord u c)) (r.eval x.length) (6 * qP.eval x.length))
          x ((12 * qP.eval x.length + 1) * r.eval x.length) := by
      apply acceptFrac_congr
      intro c _
      simp [oddMajLang, uP, PolyExpr.eval, fstWord_pairWord, sndWord_pairWord]
    rw [hcongr]
    constructor
    · intro hLt
      have hamp := oddMaj_amplify_yes (qP.eval x.length) (hx.1 hLt)
      linarith
    · intro hLf
      exact le_trans (oddMaj_amplify_no (qP.eval x.length) (hx.2 hLf)) hinv
  · exact overwhelmingOp_subset_bpOp

/-- Concrete `BPP = ∃⁺·P`. -/
theorem bpp_iff_overwhelming_p (L : Lang) : BPPClass L ↔ OverwhelmingOp PClass L :=
  zachos_bp_amplification pClass_closedUnderPolyOddMaj L

/-- Concrete `AM = ∃⁺·NP`. -/
theorem am_iff_overwhelming_np (L : Lang) : AMClass L ↔ OverwhelmingOp NPClass L :=
  zachos_bp_amplification npClass_closedUnderPolyOddMaj L

/-- Concrete `co-AM = ∃⁺·co-NP`. -/
theorem coAM_iff_overwhelming_coNP (L : Lang) : CoAMClass L ↔ OverwhelmingOp CoNPClass L :=
  (coAM_eq_bp_coNP L).trans (zachos_bp_amplification coNPClass_closedUnderPolyOddMaj L)

/-! ## Section 3: Flagship Theorem 2 — Zachos's Swapping Lemmas and Idempotence -/

/-- **Flagship Theorem 2a (Zachos Existential Swapping Lemma: `∃·∃⁺·𝒞 ⊆ ∃⁺·∃·𝒞`):**
Swaps an existential polynomial quantifier `∃` inside an overwhelming probabilistic quantifier `∃⁺`
via monotonicity on a fixed YES witness and the finite union bound over all `2^m` witnesses on NO
instances. -/
theorem zachos_exists_swap_overwhelming {𝒞 : CompClass} (hP : ClosedUnderPolyPullback 𝒞)
    {L : Lang} (hL : ExistsOp (OverwhelmingOp 𝒞) L) :
    OverwhelmingOp (ExistsOp 𝒞) L := by
  rcases hL with ⟨m, M, hM, hspec⟩
  intro q hq
  rcases exists_polyExpr_ge_of_polyBound hq with ⟨qP, hqP⟩
  let Q : PolyExpr := .add m qP
  rcases hM Q.eval Q.polyBound with ⟨rM, A, hA, hAspec⟩
  let r : PolyExpr := rM.comp (PolyExpr.pairLen m)
  let swapFn : Word → Word := fun p =>
    let xc := fstWord p
    let y := sndWord p
    pairWord (pairWord (fstWord xc) y) (sndWord xc)
  have hswap : CorePolyTimeFn swapFn :=
    core_pair (core_pair (core_fst_of core_fst) core_snd) (core_snd_of core_fst)
  let A' : Lang := fun p => A (swapFn p)
  have hA' : 𝒞 A' := hP hA hswap
  let mB : PolyExpr := m.comp .var
  -- Build the swapped language `B ∈ ExistsOp 𝒞` deciding `∃ y (|y| = m(|fst z|)), A (pairWord (fst z) y, snd z)`
  let B : Lang := fun z =>
    @decide (∃ y : Word, y.length = m.eval (fstWord z).length ∧
      A (pairWord (pairWord (fstWord z) y) (sndWord z)) = true) (Classical.propDecidable _)
  have hB_in : ExistsOp 𝒞 B := by
    let gY : Word → Word := fun p =>
      takeUnaryW (unaryWord (m.eval (fstWord (fstWord p)).length)) (sndWord p)
    have hgY : CorePolyTimeFn gY :=
      core_takeUnaryW (core_comp (core_polyExpr_unary m) (core_fst_of core_fst)) core_snd
    let pullFn : Word → Word := fun p =>
      pairWord (pairWord (fstWord (fstWord p)) (gY p)) (sndWord (fstWord p))
    have hpull : CorePolyTimeFn pullFn :=
      core_pair (core_pair (core_fst_of core_fst) hgY) (core_snd_of core_fst)
    refine ⟨m, fun p => A (pullFn p), hP hA hpull, fun z => ?_⟩
    simp only [B, decide_eq_true_eq]
    have hle : m.eval (fstWord z).length ≤ m.eval z.length :=
      m.eval_mono (fstWord_length_le z)
    constructor
    · rintro ⟨y, hylen, hAy⟩
      refine ⟨padToLen y (m.eval z.length), padToLen_length (hylen ▸ hle), ?_⟩
      simp only [pullFn, gY, padToLen, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq,
        unaryWord_length]
      rw [List.take_left' hylen]
      exact hAy
    · rintro ⟨y', hy'len, hAy'⟩
      refine ⟨y'.take (m.eval (fstWord z).length),
        by rw [List.length_take, hy'len, Nat.min_eq_left hle], ?_⟩
      simpa only [pullFn, gY, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq,
        unaryWord_length] using hAy'
  refine ⟨r, B, hB_in, fun x => ?_⟩
  have hlen_xy : ∀ y : Word, y.length = m.eval x.length →
      rM.eval (pairWord x y).length = r.eval x.length := by
    intro y hy
    simp only [r, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, hy]
  have hq_xy : ∀ y : Word, y.length = m.eval x.length →
      m.eval x.length + q x.length ≤ Q.eval (pairWord x y).length := by
    intro y _
    have hle : x.length ≤ (pairWord x y).length := by rw [pairWord_length]; omega
    simp only [Q, PolyExpr.eval]
    exact Nat.add_le_add (m.eval_mono hle) (le_trans (hqP x.length) (qP.eval_mono hle))
  constructor
  · intro hLt
    rcases (hspec x).mp hLt with ⟨yStar, hyStar_len, hMyStar⟩
    have hAyStar := (hAspec (pairWord x yStar)).1 hMyStar
    rw [hlen_xy yStar hyStar_len] at hAyStar
    have hAeq :
        acceptFrac (fun u c => A (pairWord (pairWord u yStar) c)) x (r.eval x.length) =
        acceptFrac (fun u c => A (pairWord u c)) (pairWord x yStar) (r.eval x.length) := rfl
    have hmono :
        acceptFrac (fun u c => A (pairWord (pairWord u yStar) c)) x (r.eval x.length) ≤
        acceptFrac (fun u c => B (pairWord u c)) x (r.eval x.length) := by
      apply acceptFrac_mono
      intro c _ hAc
      simp only [B, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord]
      exact ⟨yStar, hyStar_len, hAc⟩
    have hq_le : q x.length ≤ Q.eval (pairWord x yStar).length :=
      le_trans (Nat.le_add_left _ _) (hq_xy yStar hyStar_len)
    have hpow : ((2 ^ q x.length : Nat) : ℚ) ≤ ((2 ^ Q.eval (pairWord x yStar).length : Nat) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hq_le
    have hinv : (1 : ℚ) / ((2 ^ Q.eval (pairWord x yStar).length : Nat) : ℚ) ≤
        (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
    rw [← hAeq] at hAyStar
    exact le_trans (sub_le_sub_left hinv 1) (le_trans hAyStar hmono)
  · intro hLf
    have hno : ∀ y : Word, y.length = m.eval x.length → M (pairWord x y) = false := by
      intro y hy
      cases hMval : M (pairWord x y) with
      | false => rfl
      | true =>
          have htrue := (hspec x).mpr ⟨y, hy, hMval⟩
          rw [hLf] at htrue; cases htrue
    have hunion := acceptFrac_union_bound
      (ι := Fin (2 ^ m.eval x.length))
      (R := fun j u c => A (pairWord (pairWord u (wordOfFin (m.eval x.length) j)) c))
      (U := fun u c => B (pairWord u c)) x (r.eval x.length)
      (fun c _ hBc => by
        simp only [B, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hBc
        rcases hBc with ⟨y, hy, hAy⟩
        refine ⟨finOfWord (m.eval x.length) y hy, ?_⟩
        rw [wordOfFin_finOfWord]; exact hAy)
    have hterm_le : ∀ j : Fin (2 ^ m.eval x.length),
        acceptFrac (fun u c => A (pairWord (pairWord u (wordOfFin (m.eval x.length) j)) c))
          x (r.eval x.length) ≤
        (1 : ℚ) / ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ) := by
      intro j
      let y := wordOfFin (m.eval x.length) j
      have hy : y.length = m.eval x.length := wordOfFin_length _ j
      have hAj := (hAspec (pairWord x y)).2 (hno y hy)
      rw [hlen_xy y hy] at hAj
      have hpow : ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ) ≤
          ((2 ^ Q.eval (pairWord x y).length : Nat) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hq_xy y hy)
      exact le_trans hAj (one_div_le_one_div_of_le (two_pow_rat_pos _) hpow)
    have hsum_le :
        (∑ j : Fin (2 ^ m.eval x.length),
          acceptFrac (fun u c => A (pairWord (pairWord u (wordOfFin (m.eval x.length) j)) c))
            x (r.eval x.length)) ≤
        ((2 ^ m.eval x.length : Nat) : ℚ) *
          ((1 : ℚ) / ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ)) := by
      calc
        _ ≤ ∑ _j : Fin (2 ^ m.eval x.length),
              (1 : ℚ) / ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ) :=
          Finset.sum_le_sum fun j _ => hterm_le j
        _ = ((2 ^ m.eval x.length : Nat) : ℚ) *
              ((1 : ℚ) / ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ)) := by
          simp
    have hcancel :
        ((2 ^ m.eval x.length : Nat) : ℚ) *
          ((1 : ℚ) / ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ)) =
        (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) := by
      have hmpos : ((2 ^ m.eval x.length : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos _)
      have hqpos : ((2 ^ q x.length : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos _)
      have hadd : ((2 ^ (m.eval x.length + q x.length) : Nat) : ℚ) =
          ((2 ^ m.eval x.length : Nat) : ℚ) * ((2 ^ q x.length : Nat) : ℚ) := by
        rw [Nat.pow_add]; push_cast; rfl
      rw [hadd]
      field_simp [hmpos, hqpos]
    exact le_trans hunion (hcancel ▸ hsum_le)

/-- Explicit finite-union-bound swapping witness at error `2^{-(m+2)}`:
YES has acceptance `≥ 1 - 2^{-(m+2)} ≥ 2/3` and NO has acceptance `≤ 2^m · 2^{-(m+2)} = 1/4 ≤ 1/3`. -/
theorem zachos_exists_swap_bp_explicit (R : Word → Word → Word → Bool) (x : Word) (m r : Nat) :
    let U : Word → Word → Bool := fun u c =>
      @decide (∃ y : Word, y.length = m ∧ R u y c = true) (Classical.propDecidable _)
    ((∃ yStar : Word, yStar.length = m ∧
        1 - (1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ) ≤ acceptFrac (fun u c => R u yStar c) x r) →
      (2 : ℚ) / 3 ≤ acceptFrac U x r) ∧
    ((∀ y : Word, y.length = m →
        acceptFrac (fun u c => R u y c) x r ≤ (1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ)) →
      acceptFrac U x r ≤ (1 : ℚ) / 4 ∧ acceptFrac U x r ≤ (1 : ℚ) / 3) := by
  intro U
  constructor
  · rintro ⟨yStar, hyStar, hge⟩
    have hmono : acceptFrac (fun u c => R u yStar c) x r ≤ acceptFrac U x r :=
      acceptFrac_mono fun c _ h => by
        simp only [U, decide_eq_true_eq]
        exact ⟨yStar, hyStar, h⟩
    have h4 : (4 : ℚ) ≤ ((2 ^ (m + 2) : Nat) : ℚ) := by
      have hnat : 4 ≤ 2 ^ (m + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      exact_mod_cast hnat
    have hinv : (1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ) ≤ (1 : ℚ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · intro hno
    have hunion := acceptFrac_union_bound (ι := Fin (2 ^ m))
      (R := fun j u c => R u (wordOfFin m j) c) (U := U) x r
      (fun c _ hUc => by
        simp only [U, decide_eq_true_eq] at hUc
        rcases hUc with ⟨y, hy, hRy⟩
        refine ⟨finOfWord m y hy, ?_⟩
        rw [wordOfFin_finOfWord]; exact hRy)
    have hsum :
        (∑ j : Fin (2 ^ m), acceptFrac (fun u c => R u (wordOfFin m j) c) x r) ≤
        ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ)) := by
      calc
        _ ≤ ∑ _j : Fin (2 ^ m), (1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ) :=
          Finset.sum_le_sum fun j _ => hno (wordOfFin m j) (wordOfFin_length m j)
        _ = ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ)) := by simp
    have hq : ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 2) : Nat) : ℚ)) = (1 : ℚ) / 4 := by
      have hmpos : ((2 ^ m : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos m)
      have hadd : ((2 ^ (m + 2) : Nat) : ℚ) = ((2 ^ m : Nat) : ℚ) * 4 := by
        rw [Nat.pow_add]; push_cast; ring
      rw [hadd]; field_simp [hmpos]
    have hle4 : acceptFrac U x r ≤ (1 : ℚ) / 4 := le_trans hunion (hq ▸ hsum)
    exact ⟨hle4, by linarith⟩

/-- **Flagship Theorem 2b (Zachos Universal Swapping Lemma: `∀·∃⁺·𝒞 ⊆ ∃⁺·∀·𝒞`):**
Exact De Morgan dual of `zachos_exists_swap_overwhelming`. -/
theorem zachos_forall_swap_overwhelming {𝒞 : CompClass} (hP : ClosedUnderPolyPullback 𝒞)
    {L : Lang} (hL : ForallOp (OverwhelmingOp 𝒞) L) :
    OverwhelmingOp (ForallOp 𝒞) L := by
  have h1 : ComplOp (ForallOp (OverwhelmingOp 𝒞)) (fun x => !L x) := by
    change ForallOp (OverwhelmingOp 𝒞) (fun x => !(!L x))
    simpa only [Bool.not_not] using hL
  have h2 : ExistsOp (ComplOp (OverwhelmingOp 𝒞)) (fun x => !L x) :=
    (complOp_forallOp_iff (OverwhelmingOp 𝒞) _).mp h1
  have h3 : ExistsOp (OverwhelmingOp (ComplOp 𝒞)) (fun x => !L x) :=
    existsOp_mono (fun A hA => (complOp_overwhelmingOp_iff 𝒞 A).mp hA) h2
  have h4 : OverwhelmingOp (ExistsOp (ComplOp 𝒞)) (fun x => !L x) :=
    zachos_exists_swap_overwhelming (complOp_closedUnderPolyPullback hP) h3
  have h5 : OverwhelmingOp (ComplOp (ForallOp 𝒞)) (fun x => !L x) :=
    overwhelmingOp_mono (fun A hA => (complOp_forallOp_iff 𝒞 A).mpr hA) h4
  have h6 : ComplOp (OverwhelmingOp (ForallOp 𝒞)) (fun x => !L x) :=
    (complOp_overwhelmingOp_iff (ForallOp 𝒞) _).mpr h5
  change OverwhelmingOp (ForallOp 𝒞) (fun x => !(!L x)) at h6
  simpa only [Bool.not_not] using h6

/-- Swapping `∃·BP·𝒞 ⊆ BP·∃·𝒞` for any class `𝒞` closed under pullback and odd-majority. -/
theorem zachos_exists_swap_bp {𝒞 : CompClass}
    (hP : ClosedUnderPolyPullback 𝒞) (hM : ClosedUnderPolyOddMaj 𝒞)
    {L : Lang} (hL : ExistsOp (BPOp 𝒞) L) :
    BPOp (ExistsOp 𝒞) L :=
  overwhelmingOp_subset_bpOp
    (zachos_exists_swap_overwhelming hP
      (existsOp_mono (fun A hA => (zachos_bp_amplification hM A).mp hA) hL))

/-- Swapping `∀·BP·𝒞 ⊆ BP·∀·𝒞` for any class `𝒞` closed under pullback and odd-majority. -/
theorem zachos_forall_swap_bp {𝒞 : CompClass}
    (hP : ClosedUnderPolyPullback 𝒞) (hM : ClosedUnderPolyOddMaj 𝒞)
    {L : Lang} (hL : ForallOp (BPOp 𝒞) L) :
    BPOp (ForallOp 𝒞) L :=
  overwhelmingOp_subset_bpOp
    (zachos_forall_swap_overwhelming hP
      (forallOp_mono (fun A hA => (zachos_bp_amplification hM A).mp hA) hL))

/-- Collapsing adjacent existential quantifiers: `∃·∃·𝒞 ⊆ ∃·𝒞` for pullback-closed `𝒞`. -/
theorem zachos_exists_exists {𝒞 : CompClass} (hP : ClosedUnderPolyPullback 𝒞)
    {L : Lang} (hL : ExistsOp (ExistsOp 𝒞) L) :
    ExistsOp 𝒞 L := by
  rcases hL with ⟨m₁, M, ⟨m₂, A, hA, hMspec⟩, hLspec⟩
  let m₂Hat : PolyExpr := m₂.comp (PolyExpr.pairLen m₁)
  let mTot : PolyExpr := .add m₁ m₂Hat
  let unpackFn : Word → Word := fun p =>
    let x := fstWord p
    let y := sndWord p
    let y₁ := takeUnaryW (unaryWord (m₁.eval x.length)) y
    let y₂ := dropUnaryW (unaryWord (m₁.eval x.length)) y
    pairWord (pairWord x y₁) y₂
  have hunpack : CorePolyTimeFn unpackFn :=
    core_pair
      (core_pair core_fst (core_takeUnaryW (core_comp (core_polyExpr_unary m₁) core_fst) core_snd))
      (core_dropUnaryW (core_comp (core_polyExpr_unary m₁) core_fst) core_snd)
  refine ⟨mTot, fun p => A (unpackFn p), hP hA hunpack, fun x => ?_⟩
  rw [hLspec x]
  constructor
  · rintro ⟨y₁, hy₁, hMy₁⟩
    rcases (hMspec (pairWord x y₁)).mp hMy₁ with ⟨y₂, hy₂, hAy₂⟩
    have hy₂' : y₂.length = m₂Hat.eval x.length := by
      simpa only [m₂Hat, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, hy₁] using hy₂
    refine ⟨y₁ ++ y₂, by simp only [mTot, PolyExpr.eval, List.length_append, hy₁, hy₂'], ?_⟩
    simp only [unpackFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
      unaryWord_length, List.take_left' hy₁, List.drop_left' hy₁]
    exact hAy₂
  · rintro ⟨y, hylen, hAy⟩
    have hm1_le : m₁.eval x.length ≤ y.length := by
      rw [hylen]; simp only [mTot, PolyExpr.eval]; omega
    let y₁ := y.take (m₁.eval x.length)
    let y₂ := y.drop (m₁.eval x.length)
    have hy₁ : y₁.length = m₁.eval x.length := by
      simp only [y₁, List.length_take, Nat.min_eq_left hm1_le]
    have hy₂ : y₂.length = m₂.eval (pairWord x y₁).length := by
      simp only [y₂, List.length_drop, hylen, mTot, m₂Hat, PolyExpr.eval, PolyExpr.eval_comp,
        PolyExpr.eval_pairLen, pairWord_length, hy₁]
      omega
    refine ⟨y₁, hy₁, (hMspec (pairWord x y₁)).mpr ⟨y₂, hy₂, ?_⟩⟩
    simpa only [unpackFn, y₁, y₂, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq,
      dropUnaryW_eq, unaryWord_length] using hAy

/-- Collapsing adjacent universal quantifiers: `∀·∀·𝒞 ⊆ ∀·𝒞` for pullback-closed `𝒞`. -/
theorem zachos_forall_forall {𝒞 : CompClass} (hP : ClosedUnderPolyPullback 𝒞)
    {L : Lang} (hL : ForallOp (ForallOp 𝒞) L) :
    ForallOp 𝒞 L := by
  have h1 : ComplOp (ForallOp (ForallOp 𝒞)) (fun x => !L x) := by
    change ForallOp (ForallOp 𝒞) (fun x => !(!L x))
    simpa only [Bool.not_not] using hL
  have h2 : ExistsOp (ComplOp (ForallOp 𝒞)) (fun x => !L x) :=
    (complOp_forallOp_iff (ForallOp 𝒞) _).mp h1
  have h3 : ExistsOp (ExistsOp (ComplOp 𝒞)) (fun x => !L x) :=
    existsOp_mono (fun A hA => (complOp_forallOp_iff 𝒞 A).mp hA) h2
  have h4 : ExistsOp (ComplOp 𝒞) (fun x => !L x) :=
    zachos_exists_exists (complOp_closedUnderPolyPullback hP) h3
  have h5 : ComplOp (ForallOp 𝒞) (fun x => !L x) :=
    (complOp_forallOp_iff 𝒞 _).mpr h4
  change ForallOp 𝒞 (fun x => !(!L x)) at h5
  simpa only [Bool.not_not] using h5

/-- Nested overwhelming quantifiers collapse: `∃⁺·∃⁺·𝒞 ⊆ ∃⁺·𝒞` for pullback-closed `𝒞`. -/
theorem zachos_overwhelming_collapse {𝒞 : CompClass} (hP : ClosedUnderPolyPullback 𝒞)
    {L : Lang} (hL : OverwhelmingOp (OverwhelmingOp 𝒞) L) :
    OverwhelmingOp 𝒞 L := by
  intro q hq
  rcases exists_polyExpr_ge_of_polyBound hq with ⟨qP, hqP⟩
  let q1 : PolyExpr := .add qP (.const 1)
  rcases hL q1.eval q1.polyBound with ⟨r₁, M, hM, hMspec⟩
  rcases hM q1.eval q1.polyBound with ⟨r₂, A, hA, hAspec⟩
  let r₂Hat : PolyExpr := r₂.comp (PolyExpr.pairLen r₁)
  let R : PolyExpr := .add r₁ r₂Hat
  let unpackFn : Word → Word := fun p =>
    let x := fstWord p
    let c := sndWord p
    let c₁ := takeUnaryW (unaryWord (r₁.eval x.length)) c
    let c₂ := dropUnaryW (unaryWord (r₁.eval x.length)) c
    pairWord (pairWord x c₁) c₂
  have hunpack : CorePolyTimeFn unpackFn :=
    core_pair
      (core_pair core_fst (core_takeUnaryW (core_comp (core_polyExpr_unary r₁) core_fst) core_snd))
      (core_dropUnaryW (core_comp (core_polyExpr_unary r₁) core_fst) core_snd)
  refine ⟨R, fun p => A (unpackFn p), hP hA hunpack, fun x => ?_⟩
  have hfub :
      acceptFrac (fun u c => A (unpackFn (pairWord u c))) x (R.eval x.length) =
      (∑ i₁ : Fin (2 ^ r₁.eval x.length),
        acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
          x (r₂Hat.eval x.length)) /
        ((2 ^ r₁.eval x.length : Nat) : ℚ) := by
    have hcongr :
        acceptFrac (fun u c => A (unpackFn (pairWord u c))) x (R.eval x.length) =
        acceptFrac (fun u c => A (pairWord (pairWord u (c.take (r₁.eval x.length)))
          (c.drop (r₁.eval x.length)))) x (r₁.eval x.length + r₂Hat.eval x.length) := by
      apply acceptFrac_congr
      intro c _
      simp [unpackFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
        unaryWord_length]
    rw [hcongr]
    exact acceptFrac_fubini (fun u c₁ c₂ => A (pairWord (pairWord u c₁) c₂))
      x (r₁.eval x.length) (r₂Hat.eval x.length)
  have hlen_c1 : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
      r₂.eval (pairWord x (wordOfFin (r₁.eval x.length) i₁)).length = r₂Hat.eval x.length := by
    intro i₁
    simp only [r₂Hat, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, wordOfFin_length]
  have hq_c1 : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
      q x.length + 1 ≤ q1.eval (pairWord x (wordOfFin (r₁.eval x.length) i₁)).length := by
    intro i₁
    have hle : x.length ≤ (pairWord x (wordOfFin (r₁.eval x.length) i₁)).length := by
      rw [pairWord_length]; omega
    simp only [q1, PolyExpr.eval]
    exact Nat.add_le_add_right (le_trans (hqP x.length) (qP.eval_mono hle)) 1
  have hinv_c1 : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
      (1 : ℚ) / ((2 ^ q1.eval (pairWord x (wordOfFin (r₁.eval x.length) i₁)).length : Nat) : ℚ) ≤
      (1 : ℚ) / ((2 ^ (q x.length + 1) : Nat) : ℚ) := by
    intro i₁
    apply one_div_le_one_div_of_le (two_pow_rat_pos _)
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hq_c1 i₁)
  have hinv_x : (1 : ℚ) / ((2 ^ q1.eval x.length : Nat) : ℚ) ≤
      (1 : ℚ) / ((2 ^ (q x.length + 1) : Nat) : ℚ) := by
    apply one_div_le_one_div_of_le (two_pow_rat_pos _)
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2)
      (by simp only [q1, PolyExpr.eval]; exact Nat.add_le_add_right (hqP x.length) 1)
  have h2eps :
      (1 : ℚ) / ((2 ^ (q x.length + 1) : Nat) : ℚ) +
      (1 : ℚ) / ((2 ^ (q x.length + 1) : Nat) : ℚ) =
      (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) := by
    have hqpos : ((2 ^ q x.length : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos _)
    have hadd : ((2 ^ (q x.length + 1) : Nat) : ℚ) = ((2 ^ q x.length : Nat) : ℚ) * 2 := by
      rw [Nat.pow_succ]; push_cast; rfl
    rw [hadd]; field_simp [hqpos]; ring
  set ε : ℚ := (1 : ℚ) / ((2 ^ (q x.length + 1) : Nat) : ℚ)
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (two_pow_rat_pos _)]
    exact_mod_cast Nat.one_le_two_pow
  have hpos1 : (0 : ℚ) < ((2 ^ r₁.eval x.length : Nat) : ℚ) := two_pow_rat_pos _
  rw [hfub]
  constructor
  · intro hLt
    have houter := (hMspec x).1 hLt
    have hgood : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
        (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then 1 - ε else 0) ≤
        acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
          x (r₂Hat.eval x.length) := by
      intro i₁
      split_ifs with hMi
      · have hAi := (hAspec (pairWord x (wordOfFin (r₁.eval x.length) i₁))).1 hMi
        rw [hlen_c1 i₁] at hAi
        have hAeq :
            acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
              x (r₂Hat.eval x.length) =
            acceptFrac (fun u c => A (pairWord u c))
              (pairWord x (wordOfFin (r₁.eval x.length) i₁)) (r₂Hat.eval x.length) := rfl
        rw [hAeq]
        exact le_trans (sub_le_sub_left (hinv_c1 i₁) 1) hAi
      · exact acceptFrac_nonneg _ _ _
    have hsum_ge :
        (acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) * (1 - ε) ≤
        ∑ i₁ : Fin (2 ^ r₁.eval x.length),
          acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
            x (r₂Hat.eval x.length) := by
      calc
        _ = ∑ i₁ : Fin (2 ^ r₁.eval x.length),
              (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then 1 - ε else 0) := by
          simp [Finset.sum_ite, acceptCount]; ring
        _ ≤ _ := Finset.sum_le_sum fun i₁ _ => hgood i₁
    have hdiv :
        acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) * (1 - ε) ≤
        (∑ i₁ : Fin (2 ^ r₁.eval x.length),
          acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
            x (r₂Hat.eval x.length)) / ((2 ^ r₁.eval x.length : Nat) : ℚ) := by
      unfold acceptFrac
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum_ge (le_of_lt hpos1)
    have hmul : (1 - ε) * (1 - ε) ≤
        acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) * (1 - ε) := by
      nlinarith [houter, hinv_x, hε1]
    have hsq : 1 - 2 * ε ≤ (1 - ε) * (1 - ε) := by nlinarith
    linarith [h2eps, hdiv, hmul, hsq]
  · intro hLf
    have houter := (hMspec x).2 hLf
    have hbad : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
        acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
          x (r₂Hat.eval x.length) ≤
        (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then 1 else ε) := by
      intro i₁
      split_ifs with hMi
      · exact acceptFrac_le_one _ _ _
      · have hMfalse : M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = false := by
          cases h : M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) <;> simp_all
        have hAi := (hAspec (pairWord x (wordOfFin (r₁.eval x.length) i₁))).2 hMfalse
        rw [hlen_c1 i₁] at hAi
        exact le_trans hAi (hinv_c1 i₁)
    have hsum_le :
        (∑ i₁ : Fin (2 ^ r₁.eval x.length),
          acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
            x (r₂Hat.eval x.length)) ≤
        (acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) +
          ((2 ^ r₁.eval x.length : Nat) : ℚ) * ε := by
      have hstep : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
          (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else ε) ≤
          (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else 0) + ε := by
        intro i₁; split_ifs <;> linarith
      calc
        _ ≤ ∑ i₁ : Fin (2 ^ r₁.eval x.length),
              (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else ε) :=
          Finset.sum_le_sum fun i₁ _ => hbad i₁
        _ ≤ ∑ i₁ : Fin (2 ^ r₁.eval x.length),
              ((if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else 0) + ε) :=
          Finset.sum_le_sum fun i₁ _ => hstep i₁
        _ = (acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) +
              ((2 ^ r₁.eval x.length : Nat) : ℚ) * ε := by
          rw [Finset.sum_add_distrib]
          simp [acceptCount]
    have hdiv :
        (∑ i₁ : Fin (2 ^ r₁.eval x.length),
          acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
            x (r₂Hat.eval x.length)) / ((2 ^ r₁.eval x.length : Nat) : ℚ) ≤
        acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) + ε := by
      have hne : ((2 ^ r₁.eval x.length : Nat) : ℚ) ≠ 0 := ne_of_gt hpos1
      calc
        _ ≤ ((acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) +
              ((2 ^ r₁.eval x.length : Nat) : ℚ) * ε) / ((2 ^ r₁.eval x.length : Nat) : ℚ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hpos1)
        _ = acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) + ε := by
          unfold acceptFrac; field_simp [hne]
    linarith [h2eps, hdiv, houter, hinv_x]

/-- **Flagship Theorem 2c (Zachos `BP` Idempotence: `BP·BP·𝒞 = BP·𝒞`):**
For every class `𝒞` closed under polynomial pullback and polynomial odd-majority voting, nested
probabilistic quantifiers collapse to a single `BP·` operator via Fubini total-probability
averaging (`5/8` vs `3/8`) followed by one 3-repetition majority boost (`175/256 ≥ 2/3` vs
`81/256 ≤ 1/3`). -/
theorem zachos_bp_idempotent {𝒞 : CompClass}
    (hP : ClosedUnderPolyPullback 𝒞) (hM : ClosedUnderPolyOddMaj 𝒞) (L : Lang) :
    BPOp (BPOp 𝒞) L ↔ BPOp 𝒞 L := by
  constructor
  · rintro ⟨r₁, M, hMbp, hMspec⟩
    have hMov : OverwhelmingOp 𝒞 M := (zachos_bp_amplification hM M).mp hMbp
    rcases hMov (fun _ => 4) (polyBound_const 4) with ⟨r₂, A, hA, hAspec⟩
    let r₂Hat : PolyExpr := r₂.comp (PolyExpr.pairLen r₁)
    let R0 : PolyExpr := .add r₁ r₂Hat
    let unpackFn : Word → Word := fun p =>
      let x := fstWord p
      let c := sndWord p
      let c₁ := takeUnaryW (unaryWord (r₁.eval x.length)) c
      let c₂ := dropUnaryW (unaryWord (r₁.eval x.length)) c
      pairWord (pairWord x c₁) c₂
    have hunpack : CorePolyTimeFn unpackFn :=
      core_pair
        (core_pair core_fst (core_takeUnaryW (core_comp (core_polyExpr_unary r₁) core_fst) core_snd))
        (core_dropUnaryW (core_comp (core_polyExpr_unary r₁) core_fst) core_snd)
    let A' : Lang := fun p => A (unpackFn p)
    have hA' : 𝒞 A' := hP hA hunpack
    let A3 : Lang := oddMajLang A' R0 (.const 1)
    have hA3 : 𝒞 A3 := hM R0 (.const 1) hA'
    refine ⟨.mul (.const 3) R0, A3, hA3, fun x => ?_⟩
    have hfub :
        acceptFrac (fun u c => A' (pairWord u c)) x (R0.eval x.length) =
        (∑ i₁ : Fin (2 ^ r₁.eval x.length),
          acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
            x (r₂Hat.eval x.length)) /
          ((2 ^ r₁.eval x.length : Nat) : ℚ) := by
      have hcongr :
          acceptFrac (fun u c => A' (pairWord u c)) x (R0.eval x.length) =
          acceptFrac (fun u c => A (pairWord (pairWord u (c.take (r₁.eval x.length)))
            (c.drop (r₁.eval x.length)))) x (r₁.eval x.length + r₂Hat.eval x.length) := by
        apply acceptFrac_congr
        intro c _
        simp [A', unpackFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
          unaryWord_length]
      rw [hcongr]
      exact acceptFrac_fubini (fun u c₁ c₂ => A (pairWord (pairWord u c₁) c₂))
        x (r₁.eval x.length) (r₂Hat.eval x.length)
    have hlen_c1 : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
        r₂.eval (pairWord x (wordOfFin (r₁.eval x.length) i₁)).length = r₂Hat.eval x.length := by
      intro i₁
      simp only [r₂Hat, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, wordOfFin_length]
    have hpos1 : (0 : ℚ) < ((2 ^ r₁.eval x.length : Nat) : ℚ) := two_pow_rat_pos _
    have h3eq :
        acceptFrac (fun u c => A3 (pairWord u c)) x ((PolyExpr.mul (.const 3) R0).eval x.length) =
        acceptFrac (oddMajPred (fun u c => A' (pairWord u c)) (R0.eval x.length) 1)
          x (3 * R0.eval x.length) := by
      apply acceptFrac_congr
      intro c _
      simp [A3, oddMajLang, PolyExpr.eval, fstWord_pairWord, sndWord_pairWord]
    rw [h3eq]
    constructor
    · intro hLt
      have houter := (hMspec x).1 hLt
      have h58 : (5 : ℚ) / 8 ≤ acceptFrac (fun u c => A' (pairWord u c)) x (R0.eval x.length) := by
        rw [hfub]
        have hgood : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
            (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (15 : ℚ) / 16 else 0) ≤
            acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
              x (r₂Hat.eval x.length) := by
          intro i₁
          split_ifs with hMi
          · have hAi := (hAspec (pairWord x (wordOfFin (r₁.eval x.length) i₁))).1 hMi
            rw [hlen_c1 i₁] at hAi
            have hAeq :
                acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
                  x (r₂Hat.eval x.length) =
                acceptFrac (fun u c => A (pairWord u c))
                  (pairWord x (wordOfFin (r₁.eval x.length) i₁)) (r₂Hat.eval x.length) := rfl
            rw [hAeq]
            have h15 : (15 : ℚ) / 16 = 1 - (1 : ℚ) / ((2 ^ 4 : Nat) : ℚ) := by norm_num
            exact h15.symm ▸ hAi
          · exact acceptFrac_nonneg _ _ _
        have hsum_ge :
            (acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) * ((15 : ℚ) / 16) ≤
            ∑ i₁ : Fin (2 ^ r₁.eval x.length),
              acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
                x (r₂Hat.eval x.length) := by
          calc
            _ = ∑ i₁ : Fin (2 ^ r₁.eval x.length),
                  (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (15 : ℚ) / 16 else 0) := by
              simp [Finset.sum_ite, acceptCount]
            _ ≤ _ := Finset.sum_le_sum fun i₁ _ => hgood i₁
        have hdiv :
            acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) * ((15 : ℚ) / 16) ≤
            (∑ i₁ : Fin (2 ^ r₁.eval x.length),
              acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
                x (r₂Hat.eval x.length)) / ((2 ^ r₁.eval x.length : Nat) : ℚ) := by
          unfold acceptFrac; rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hsum_ge (le_of_lt hpos1)
        have h58' : (5 : ℚ) / 8 ≤
            acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) * ((15 : ℚ) / 16) := by
          have h1 : (5 : ℚ) / 8 = (2 : ℚ) / 3 * ((15 : ℚ) / 16) := by norm_num
          rw [h1]
          exact mul_le_mul_of_nonneg_right houter (by norm_num)
        exact le_trans h58' hdiv
      exact oddMaj_three_boost_five_eighths.1 h58
    · intro hLf
      have houter := (hMspec x).2 hLf
      have h38 : acceptFrac (fun u c => A' (pairWord u c)) x (R0.eval x.length) ≤ (3 : ℚ) / 8 := by
        rw [hfub]
        have hbad : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
            acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
              x (r₂Hat.eval x.length) ≤
            (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else 1 / 16) := by
          intro i₁
          split_ifs with hMi
          · exact acceptFrac_le_one _ _ _
          · have hMfalse : M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = false := by
              cases h : M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) <;> simp_all
            have hAi := (hAspec (pairWord x (wordOfFin (r₁.eval x.length) i₁))).2 hMfalse
            rw [hlen_c1 i₁] at hAi
            have hAeq :
                acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
                  x (r₂Hat.eval x.length) =
                acceptFrac (fun u c => A (pairWord u c))
                  (pairWord x (wordOfFin (r₁.eval x.length) i₁)) (r₂Hat.eval x.length) := rfl
            rw [hAeq]
            have h16 : (1 : ℚ) / ((2 ^ 4 : Nat) : ℚ) = (1 : ℚ) / 16 := by norm_num
            exact h16 ▸ hAi
        have hsum_le :
            (∑ i₁ : Fin (2 ^ r₁.eval x.length),
              acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
                x (r₂Hat.eval x.length)) ≤
            (acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) * ((15 : ℚ) / 16) +
              ((2 ^ r₁.eval x.length : Nat) : ℚ) * ((1 : ℚ) / 16) := by
          have hstep : ∀ i₁ : Fin (2 ^ r₁.eval x.length),
              (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else 1 / 16) =
              (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (15 : ℚ) / 16 else 0) +
                (1 : ℚ) / 16 := by
            intro i₁; split_ifs <;> norm_num
          calc
            _ ≤ ∑ i₁ : Fin (2 ^ r₁.eval x.length),
                  (if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (1 : ℚ) else 1 / 16) :=
              Finset.sum_le_sum fun i₁ _ => hbad i₁
            _ = ∑ i₁ : Fin (2 ^ r₁.eval x.length),
                  ((if M (pairWord x (wordOfFin (r₁.eval x.length) i₁)) = true then (15 : ℚ) / 16 else 0) +
                    (1 : ℚ) / 16) := by
              congr 1; funext i₁; exact hstep i₁
            _ = (acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) * ((15 : ℚ) / 16) +
                  ((2 ^ r₁.eval x.length : Nat) : ℚ) * ((1 : ℚ) / 16) := by
              rw [Finset.sum_add_distrib]
              simp [Finset.sum_ite, acceptCount]
        have hdiv :
            (∑ i₁ : Fin (2 ^ r₁.eval x.length),
              acceptFrac (fun u c₂ => A (pairWord (pairWord u (wordOfFin (r₁.eval x.length) i₁)) c₂))
                x (r₂Hat.eval x.length)) / ((2 ^ r₁.eval x.length : Nat) : ℚ) ≤
            acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) * ((15 : ℚ) / 16) +
              (1 : ℚ) / 16 := by
          have hne : ((2 ^ r₁.eval x.length : Nat) : ℚ) ≠ 0 := ne_of_gt hpos1
          calc
            _ ≤ ((acceptCount (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) : ℚ) * ((15 : ℚ) / 16) +
                  ((2 ^ r₁.eval x.length : Nat) : ℚ) * ((1 : ℚ) / 16)) /
                  ((2 ^ r₁.eval x.length : Nat) : ℚ) :=
              div_le_div_of_nonneg_right hsum_le (le_of_lt hpos1)
            _ = acceptFrac (fun u c₁ => M (pairWord u c₁)) x (r₁.eval x.length) * ((15 : ℚ) / 16) +
                  (1 : ℚ) / 16 := by
              unfold acceptFrac; field_simp [hne]
        linarith
      exact oddMaj_three_boost_five_eighths.2 h38
  · exact class_subset_bpOp (bpOp_closedUnderPolyPullback hP)

/-! ## Section 4: Immediate Structural Corollaries (`MA ⊆ AM`, `AM[k] = AM[2]`) -/

/-- **Corollary 1 (`MA ⊆ AM`):**
`MA = ∃·BP·P = ∃·∃⁺·P ⊆ ∃⁺·∃·P = ∃⁺·NP = BP·NP = AM` via Zachos's Swapping Lemma. -/
theorem zachos_ma_subset_am {L : Lang} (hL : MAClass L) : AMClass L :=
  zachos_exists_swap_bp pClass_closedUnderPolyPullback pClass_closedUnderPolyOddMaj hL

/-- Complete base inclusion chain: `P ⊆ BPP ⊆ MA ⊆ AM` and `NP ⊆ MA ⊆ AM`. -/
theorem zachos_p_bpp_ma_am_chain :
    (∀ L, PClass L → BPPClass L) ∧
    (∀ L, BPPClass L → MAClass L) ∧
    (∀ L, MAClass L → AMClass L) ∧
    (∀ L, NPClass L → MAClass L) ∧
    (∀ L, CoNPClass L → CoAMClass L) :=
  ⟨fun _ => pClass_subset_bpp,
   fun _ => bpp_subset_ma,
   fun _ => zachos_ma_subset_am,
   fun _ => np_subset_ma,
   fun _ => coNP_subset_coAM⟩

/-- `ExistsOp AMClass ⊆ AMClass` (`MAM ⊆ AM`): swapping `∃` past `BP` and merging `∃·∃ = ∃`. -/
theorem zachos_exists_am_subset_am {L : Lang} (hL : ExistsOp AMClass L) : AMClass L :=
  bpOp_mono (fun _ h => zachos_exists_exists pClass_closedUnderPolyPullback h)
    (zachos_exists_swap_bp npClass_closedUnderPolyPullback npClass_closedUnderPolyOddMaj hL)

/-- `BPOp AMClass ⊆ AMClass` (`BP·AM ⊆ AM`): immediate from `BP·BP·NP = BP·NP`. -/
theorem zachos_bp_am_subset_am {L : Lang} (hL : BPOp AMClass L) : AMClass L :=
  (zachos_bp_idempotent npClass_closedUnderPolyPullback npClass_closedUnderPolyOddMaj L).mp hL

/-- **Corollary 2 (Zachos–Babai Constant-Round Collapse: `AM[k] = AM[2] = AM` for all `k ≥ 2`):**
Every constant-round Arthur–Merlin hierarchy level `AMRound k` (`k ≥ 2`) collapses identically to
two rounds `AM = BP·NP` by inductively applying Swapping (`∃·BP ⊆ BP·∃`), `∃·∃ = ∃`, and
`BP·BP = BP`. -/
theorem zachos_am_constant_round_collapse :
    ∀ k : Nat, 2 ≤ k → ∀ L : Lang, AMRound k L ↔ AMClass L := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero =>
      intro L
      change BPOp NPClass L ↔ AMClass L
      rfl
  | succ j ih =>
      intro L
      have heq_prev : AMRound (2 + j) = AMClass := funext fun A => propext (ih A)
      have hstep : AMRound (2 + (j + 1)) L ↔
          if (j + 1) % 2 = 0 then BPOp (AMRound (2 + j)) L else ExistsOp (AMRound (2 + j)) L := by
        have hadd : 2 + (j + 1) = (j + 1) + 2 := by omega
        have hadd' : 2 + j = (j + 1) + 1 := by omega
        rw [hadd, AMRound, ← hadd']
        split_ifs <;> rfl
      rw [hstep, heq_prev]
      split_ifs
      · exact ⟨zachos_bp_am_subset_am, class_subset_bpOp amClass_closedUnderPolyPullback⟩
      · exact ⟨zachos_exists_am_subset_am, class_subset_existsOp amClass_closedUnderPolyPullback⟩

end PNP.Zachos88SwappingAndAmplifyCore

