/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AB23SpectralAdversaryAndPolyDegCore

/-!
# Tripartite Systems, Degree-9 Representing Cubic, & Pure-Real Gram Isometry (`AB '23` §§3–4.5)

This module formalizes Sections 3 and 4.1–4.5 of Andris Ambainis and Aleksandrs Belovs,
*"An Exponential Separation Between Quantum Query Complexity and the Polynomial Degree"*,
*38th Computational Complexity Conference (CCC 2023)*, LIPIcs Vol. 264, Art. 24, pp. 24:1–24:13
(`https://doi.org/10.4230/LIPIcs.CCC.2023.24`; journal version *Computational Complexity* 34,
2025, `https://doi.org/10.1007/s00037-025-00277-4`).

## Main Results

1. **Tripartite Systems & Proposition 5 (`Sections 1–2`):**
   - Tripartite linear systems `x_a + x_b + x_c = r_{a,b,c}` over `ZMod q` on `3n` variables
     partitioned into `A, B, C` of size `n`, and the partial decision problem `thresholdSatFn r`.
   - `exists_good_rhs_lt_four_mul_n` (**Proposition 5**): for every `n ≥ 1` and `q ≥ n^12`
     (prime-free, covering `q = 2^ℓ` as well as the vacuous `n = 1` case), there exists a choice
     `r` such that fewer than `4n` equations are simultaneously satisfiable on every input.
2. **Exact Degree-9 Representing Polynomial (`Section 3`, Theorem 6):**
   - `ab23Cubic z = z^3 / 4 - 3 z^2 / 2 + 9 z / 4`, certified to map `[0, 4]` into `[0, 1]` with
     `T(0) = 0` and `T(1) = 1` via the exact sum-of-squares factorizations
     `T(z) = z (z - 3)^2 / 4` and `1 - T(z) = (4 - z) (z - 1)^2 / 4`.
   - `thresholdSat_exactDeg_le_nine` (**Theorem 6**): for every good `r`, `thresholdSatFn r` has
     exact indicator polynomial degree at most `9` (`≤ 9ℓ` under binary encoding when `q = 2^ℓ`).
3. **Shifted Tripartite Matchings & Proxy Density (`Section 4`, Claim 9):**
   - `n^2` shifted tripartite matchings `μ_{s,t}`, the promise subproblem `tripartiteShiftFn r`,
     and proxy sets `Ñ`, `P̃^μ`, `P̃`.
   - `card_neg_ge_three_quarters`, `card_pos_mu_ge_three_quarters`, and `card_pos_ge_three_quarters`
     (**Claim 9**): for `q ≥ 4 n^3` and any `r`, `|N| ≥ (3/4) |Ñ|` and `|P| ≥ (3/4) |P̃|`.
4. **Pure-Real Orthogonal Projectors, Gram Isometry, & Adversary Matrix `G(α)` (`Section 5`):**
   - Real projectors `Π_0 = (1/q) J_q`, `Π_1 = I_q - Π_0`, and tensor projectors `Π_S`.
   - `psiTriple_gram_eq` (**Claim 10**) and `psiMu_gram_eq` (**Claim 11**): pure-real Gram-matrix
     isometry `(Ψ_S^μ)^T Ψ_{S'}^μ = δ_{S, S'} Π_S` requiring zero complex roots of unity and zero
     SVD.
   - `opNormQuad_matG_le` and `matG_delta_eq_partialAlpha` (**Claim 12**): Pythagorean spectral-norm
     bound `‖G(α)‖ ≤ ‖α‖` and coordinate-difference reduction `Δ_j ∘ G(α) = Δ_j ∘ G(∂_j α)`.
-/

set_option autoImplicit false

namespace PNP.AB23TripartiteShiftFourierIsometryCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal)
open PNP.AB23SpectralAdversaryAndPolyDegCore (PartialExactDegLe indBit IndDegLe indDegLe_indBit
  indDegLe_const AlphabetExactDegLe decodeAssign bitsEquivZMod partialExactDegLe_decodeAssign
  opNormQuad opNormQuad_nonneg opNormQuad_le_of_mulVec_sq opNormQuad_congr deltaMask)

/-! ## Section 1: Tripartite Systems over `ZMod q` -/

section TripartiteSystem

/-- Index of part-`A` variable `a : Fin n` inside `Fin (3 * n)`. -/
def varA {n : ℕ} (a : Fin n) : Fin (3 * n) :=
  ⟨a.val, by omega⟩

/-- Index of part-`B` variable `b : Fin n` inside `Fin (3 * n)`. -/
def varB {n : ℕ} (b : Fin n) : Fin (3 * n) :=
  ⟨n + b.val, by omega⟩

/-- Index of part-`C` variable `c : Fin n` inside `Fin (3 * n)`. -/
def varC {n : ℕ} (c : Fin n) : Fin (3 * n) :=
  ⟨2 * n + c.val, by omega⟩

/-- `varA` is injective. -/
theorem varA_injective {n : ℕ} : Function.Injective (@varA n) := fun a₁ a₂ h =>
  Fin.ext (by simpa [varA] using congrArg Fin.val h)

/-- `varB` is injective. -/
theorem varB_injective {n : ℕ} : Function.Injective (@varB n) := fun b₁ b₂ h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [varB] at this; omega)

/-- `varC` is injective. -/
theorem varC_injective {n : ℕ} : Function.Injective (@varC n) := fun c₁ c₂ h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [varC] at this; omega)

/-- Parts `A` and `B` are disjoint. -/
theorem varA_ne_varB {n : ℕ} (a b : Fin n) : varA a ≠ varB b := fun h => by
  have := congrArg Fin.val h; dsimp [varA, varB] at this; omega

/-- Parts `A` and `C` are disjoint. -/
theorem varA_ne_varC {n : ℕ} (a c : Fin n) : varA a ≠ varC c := fun h => by
  have := congrArg Fin.val h; dsimp [varA, varC] at this; omega

/-- Parts `B` and `C` are disjoint. -/
theorem varB_ne_varC {n : ℕ} (b c : Fin n) : varB b ≠ varC c := fun h => by
  have := congrArg Fin.val h; dsimp [varB, varC] at this; omega

/-- Right-hand side assignment `r_{a,b,c} ∈ ZMod q` for the `n^3` tripartite equations. -/
abbrev TriRHS (n q : ℕ) : Type := Fin n × Fin n × Fin n → ZMod q

/-- Equation `(a, b, c)` is satisfied by `x : Fin (3 * n) → ZMod q` when
`x_a + x_b + x_c = r_{a,b,c}`. -/
def eqSat {n q : ℕ} (r : TriRHS n q) (x : Fin (3 * n) → ZMod q)
    (t : Fin n × Fin n × Fin n) : Prop :=
  x (varA t.1) + x (varB t.2.1) + x (varC t.2.2) = r t

instance instDecidableEqSat {n q : ℕ} (r : TriRHS n q) (x : Fin (3 * n) → ZMod q)
    (t : Fin n × Fin n × Fin n) : Decidable (eqSat r x t) := by
  unfold eqSat; infer_instance

/-- Number `K(x)` of tripartite equations satisfied by `x : Fin (3 * n) → ZMod q`. -/
def satCount {n q : ℕ} (r : TriRHS n q) (x : Fin (3 * n) → ZMod q) : ℕ :=
  (Finset.univ.filter fun t => eqSat r x t).card

/-- A choice of right-hand sides `r` is *good* when every input `x` satisfies strictly fewer than
`4n` tripartite equations (`AB '23` Proposition 5). -/
def IsGoodRHS {n q : ℕ} (r : TriRHS n q) : Prop :=
  ∀ x : Fin (3 * n) → ZMod q, satCount r x < 4 * n

/-- **Threshold Satisfiability Problem (`AB '23` Definition 4):** distinguish `K(x) = 0` (`some false`)
from `K(x) = n` (`some true`). -/
def thresholdSatFn {n q : ℕ} (r : TriRHS n q) : (Fin (3 * n) → ZMod q) → Option Bool :=
  fun x =>
    if satCount r x = 0 then some false
    else if satCount r x = n then some true
    else none

end TripartiteSystem

/-! ## Section 2: Existence of Good Right-Hand Sides (`Proposition 5`) -/

section Proposition5

/-- Helper counting functions `f : ι → ZMod q` whose coordinate `i₀` is determined by the remaining
coordinates: there are exactly `q ^ (|ι| - 1)` such functions. -/
theorem card_filter_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (i₀ : ι) (g : ({i : ι // i ≠ i₀} → ZMod q) → ZMod q) :
    (Finset.univ.filter fun f : ι → ZMod q => f i₀ = g (fun i => f i.1)).card =
      q ^ (Fintype.card ι - 1) := by
  let e : {f : ι → ZMod q // f ∈ Finset.univ.filter fun f : ι → ZMod q =>
        f i₀ = g (fun i => f i.1)} ≃ ({i : ι // i ≠ i₀} → ZMod q) :=
    { toFun := fun f i => f.1 i.1
      invFun := fun h =>
        ⟨fun i => if hi : i = i₀ then g h else h ⟨i, hi⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
          congr 1
          funext ⟨i, hi⟩
          simp [hi]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        have hf := (Finset.mem_filter.mp f.2).2
        by_cases hi : i = i₀
        · subst hi; simp [hf]
        · simp [hi]
      right_inv := fun h => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl]
  have h1 : Fintype.card {x : ι // x = i₀} = 1 := Fintype.card_unique
  rw [h1]

/-- Helper counting RHS tables `r : TriRHS n q` matching a fixed input `x` on a prescribed
subset `S` of equations: there are exactly `q ^ (n^3 - |S|)` such tables. -/
private theorem card_badFor_eq {n q : ℕ} [NeZero q]
    (x : Fin (3 * n) → ZMod q) (S : Finset (Fin n × Fin n × Fin n)) :
    (Finset.univ.filter fun r : TriRHS n q => ∀ t ∈ S, eqSat r x t).card =
      q ^ (n ^ 3 - S.card) := by
  let e : {r : TriRHS n q // r ∈ Finset.univ.filter fun r : TriRHS n q =>
        ∀ t ∈ S, eqSat r x t} ≃ ({t : Fin n × Fin n × Fin n // t ∉ S} → ZMod q) :=
    { toFun := fun r t => r.1 t.1
      invFun := fun h =>
        ⟨fun t => if ht : t ∈ S then x (varA t.1) + x (varB t.2.1) + x (varC t.2.2)
          else h ⟨t, ht⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro t ht
          simp [eqSat, ht]⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext t
        have hr := (Finset.mem_filter.mp r.2).2
        by_cases ht : t ∈ S
        · simp [ht, (hr t ht).symm]
        · simp [ht]
      right_inv := fun h => by
        funext ⟨t, ht⟩
        simp [ht] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring_nf

/-- Elementary binomial upper bound `k! · C(M, k) ≤ M^k`. -/
private theorem factorial_mul_choose_le_pow (M k : ℕ) :
    k.factorial * M.choose k ≤ M ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow M k

/-- **Proposition 5 (`AB '23`):** for every `n ≥ 1` and `q ≥ n^12` (with no primality assumption on
`q`, covering powers of two `q = 2^ℓ` as well as the vacuous `n = 1` case), there exists a choice
of right-hand sides `r : TriRHS n q` such that strictly fewer than `4n` equations are satisfied
on every input `x ∈ (ZMod q)^{3n}`. -/
theorem exists_good_rhs_lt_four_mul_n {n q : ℕ} (hn : 1 ≤ n) (hq : n ^ 12 ≤ q) :
    ∃ r : TriRHS n q, IsGoodRHS r := by
  have hq_pos : 1 ≤ q := le_trans (by exact Nat.one_le_pow 12 n hn) hq
  have : NeZero q := ⟨by omega⟩
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨fun _ => 0, fun x => ?_⟩
    have hcard : satCount (fun _ : Fin 1 × Fin 1 × Fin 1 => (0 : ZMod q)) x ≤ 1 := by
      unfold satCount
      calc (Finset.univ.filter fun t : Fin 1 × Fin 1 × Fin 1 => eqSat (fun _ => 0) x t).card
          ≤ (Finset.univ : Finset (Fin 1 × Fin 1 × Fin 1)).card := Finset.card_le_univ _
        _ = 1 := by simp
    omega
  · have hn2 : 2 ≤ n := by omega
    have h4n_le : 4 * n ≤ n ^ 3 := by
      have hsq : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2
      calc 4 * n ≤ (n * n) * n := Nat.mul_le_mul_right n hsq
        _ = n ^ 3 := by ring
    let bad : Finset (TriRHS n q) :=
      Finset.univ.filter fun r => ∃ x : Fin (3 * n) → ZMod q, 4 * n ≤ satCount r x
    let idx : Finset ((Fin (3 * n) → ZMod q) × Finset (Fin n × Fin n × Fin n)) :=
      Finset.univ ×ˢ Finset.powersetCard (4 * n) Finset.univ
    have hsub : bad ⊆ idx.biUnion
        (fun p => Finset.univ.filter fun r : TriRHS n q => ∀ t ∈ p.2, eqSat r p.1 t) := by
      intro r hr
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hx
      refine Finset.mem_biUnion.mpr ⟨(x, S), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ x,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro t ht
        exact (Finset.mem_filter.mp (hSsub ht)).2
    have hbad_le : bad.card ≤
        q ^ (3 * n) * (n ^ 3).choose (4 * n) * q ^ (n ^ 3 - 4 * n) := by
      calc bad.card
          ≤ (idx.biUnion (fun p =>
              Finset.univ.filter fun r : TriRHS n q => ∀ t ∈ p.2, eqSat r p.1 t)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ idx, (Finset.univ.filter fun r : TriRHS n q => ∀ t ∈ p.2, eqSat r p.1 t).card :=
            Finset.card_biUnion_le
        _ = ∑ p ∈ idx, q ^ (n ^ 3 - 4 * n) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hcard : p.2.card = 4 * n :=
              (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
            rw [card_badFor_eq p.1 p.2, hcard]
        _ = idx.card * q ^ (n ^ 3 - 4 * n) := by simp
        _ = q ^ (3 * n) * (n ^ 3).choose (4 * n) * q ^ (n ^ 3 - 4 * n) := by
            dsimp only [idx]
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
              Fintype.card_fin, Finset.card_powersetCard, Finset.card_univ]
            have hcard3 : Fintype.card (Fin n × Fin n × Fin n) = n ^ 3 := by
              simp only [Fintype.card_prod, Fintype.card_fin]; ring
            rw [hcard3]
    have hchoose_lt : (n ^ 3).choose (4 * n) < q ^ n := by
      have hfac2 : 2 ≤ (4 * n).factorial := by
        have h1 : 4 * n ≤ (4 * n).factorial := Nat.self_le_factorial (4 * n)
        omega
      have hpow_le : (4 * n).factorial * (n ^ 3).choose (4 * n) ≤ q ^ n := by
        calc (4 * n).factorial * (n ^ 3).choose (4 * n)
            ≤ (n ^ 3) ^ (4 * n) := factorial_mul_choose_le_pow (n ^ 3) (4 * n)
          _ = (n ^ 12) ^ n := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ q ^ n := Nat.pow_le_pow_left hq n
      rcases Nat.eq_zero_or_pos ((n ^ 3).choose (4 * n)) with h0 | hpos
      · rw [h0]; exact Nat.pow_pos (by omega)
      · have hlt : (n ^ 3).choose (4 * n) < 2 * (n ^ 3).choose (4 * n) := by omega
        have hle : 2 * (n ^ 3).choose (4 * n) ≤ (4 * n).factorial * (n ^ 3).choose (4 * n) :=
          Nat.mul_le_mul_right _ hfac2
        exact lt_of_lt_of_le hlt (hle.trans hpow_le)
    have hbad_lt : bad.card < Fintype.card (TriRHS n q) := by
      have htot : Fintype.card (TriRHS n q) = q ^ (3 * n) * q ^ n * q ^ (n ^ 3 - 4 * n) := by
        rw [Fintype.card_fun, ZMod.card]
        have hcard3 : Fintype.card (Fin n × Fin n × Fin n) = n ^ 3 := by
          simp only [Fintype.card_prod, Fintype.card_fin]; ring
        rw [hcard3, ← pow_add, ← pow_add]
        congr 1
        omega
      rw [htot]
      have hpos1 : 0 < q ^ (3 * n) := Nat.pow_pos (by omega)
      have hpos2 : 0 < q ^ (n ^ 3 - 4 * n) := Nat.pow_pos (by omega)
      calc bad.card
          ≤ q ^ (3 * n) * (n ^ 3).choose (4 * n) * q ^ (n ^ 3 - 4 * n) := hbad_le
        _ < q ^ (3 * n) * q ^ n * q ^ (n ^ 3 - 4 * n) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hchoose_lt hpos1) hpos2
    have hex : ∃ r : TriRHS n q, r ∉ bad := by
      by_contra hall
      push Not at hall
      have heq : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ] at hbad_lt
      exact lt_irrefl _ hbad_lt
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, fun x => ?_⟩
    by_contra hge
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨x, not_lt.mp hge⟩⟩)

end Proposition5

/-! ## Section 3: Exact Degree-9 Representing Polynomial (`Theorem 6`) -/

section Theorem6

/-- The Ambainis–Belovs univariate cubic `T(z) = z^3 / 4 - 3 z^2 / 2 + 9 z / 4`. -/
noncomputable def ab23Cubic (z : ℝ) : ℝ :=
  z ^ 3 / 4 - 3 * z ^ 2 / 2 + 9 * z / 4

/-- Sum-of-squares nonnegativity identity: `T(z) = z (z - 3)^2 / 4`. -/
theorem ab23Cubic_eq_sos_nonneg (z : ℝ) : ab23Cubic z = z * (z - 3) ^ 2 / 4 := by
  unfold ab23Cubic; ring

/-- Sum-of-squares upper-bound identity: `1 - T(z) = (4 - z) (z - 1)^2 / 4`. -/
theorem one_sub_ab23Cubic_eq_sos (z : ℝ) : 1 - ab23Cubic z = (4 - z) * (z - 1) ^ 2 / 4 := by
  unfold ab23Cubic; ring

/-- `T(0) = 0`. -/
@[simp] theorem ab23Cubic_zero : ab23Cubic 0 = 0 := by
  unfold ab23Cubic; norm_num

/-- `T(1) = 1`. -/
@[simp] theorem ab23Cubic_one : ab23Cubic 1 = 1 := by
  unfold ab23Cubic; norm_num

/-- `0 ≤ T(z) ≤ 1` for every `z ∈ [0, 4]` (proved algebraically from the two SOS identities). -/
theorem ab23Cubic_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz4 : z ≤ 4) :
    0 ≤ ab23Cubic z ∧ ab23Cubic z ≤ 1 := by
  constructor
  · rw [ab23Cubic_eq_sos_nonneg]
    exact div_nonneg (mul_nonneg hz0 (sq_nonneg _)) (by norm_num)
  · have h : 0 ≤ 1 - ab23Cubic z := by
      rw [one_sub_ab23Cubic_eq_sos]
      exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
    linarith

/-- The number of satisfied tripartite equations `K(x)` has indicator degree at most `3`. -/
theorem satCount_indDegLe_three {n q : ℕ} [NeZero q] (r : TriRHS n q) :
    IndDegLe (fun x : Fin (3 * n) → ZMod q => (satCount r x : ℝ)) 3 := by
  have heq_term : ∀ (t : Fin n × Fin n × Fin n),
      IndDegLe (fun x : Fin (3 * n) → ZMod q => if eqSat r x t then (1 : ℝ) else 0) 3 := by
    intro t
    have hsum : IndDegLe (fun x : Fin (3 * n) → ZMod q =>
        ∑ s : ZMod q, ∑ u : ZMod q,
          indBit (varA t.1) s x * indBit (varB t.2.1) u x *
            indBit (varC t.2.2) (r t - s - u) x) 3 := by
      refine IndDegLe.sum Finset.univ fun s _ => IndDegLe.sum Finset.univ fun u _ => ?_
      have h12 := (indDegLe_indBit (varA t.1) s).mul (indDegLe_indBit (varB t.2.1) u)
      exact h12.mul (indDegLe_indBit (varC t.2.2) (r t - s - u))
    refine hsum.congr fun x => ?_
    rw [Finset.sum_eq_single (x (varA t.1))]
    · rw [Finset.sum_eq_single (x (varB t.2.1))]
      · unfold indBit eqSat
        simp only [↓reduceIte, one_mul]
        have hiff : x (varA t.1) + x (varB t.2.1) + x (varC t.2.2) = r t ↔
            x (varC t.2.2) = r t - x (varA t.1) - x (varB t.2.1) := by
          constructor <;> intro h
          · rw [← h]; ring
          · rw [h]; ring
        by_cases h : x (varA t.1) + x (varB t.2.1) + x (varC t.2.2) = r t
        · simp [hiff.mp h]
        · have h' : x (varC t.2.2) ≠ r t - x (varA t.1) - x (varB t.2.1) := fun hc => h (hiff.mpr hc)
          simp [h, h']
      · intro u _ hu
        simp [indBit, Ne.symm hu]
      · simp
    · intro s _ hs
      exact Finset.sum_eq_zero fun u _ => by simp [indBit, Ne.symm hs]
    · simp
  refine (IndDegLe.sum Finset.univ fun t _ => heq_term t).congr fun x => ?_
  unfold satCount
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

/-- **Theorem 6 (`AB '23`):** for every `n ≥ 1` and good choice of right-hand sides `r`, the
threshold satisfiability function `thresholdSatFn r` has exact indicator polynomial degree at
most `9`. -/
theorem thresholdSat_exactDeg_le_nine {n q : ℕ} [NeZero q] (hn : 1 ≤ n)
    {r : TriRHS n q} (hgood : IsGoodRHS r) :
    AlphabetExactDegLe (thresholdSatFn r) 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let z : (Fin (3 * n) → ZMod q) → ℝ := fun x => (1 / (n : ℝ)) * (satCount r x : ℝ)
  have hz_deg : IndDegLe z 3 := (satCount_indDegLe_three r).const_mul (1 / (n : ℝ))
  have hT_deg : IndDegLe (fun x => ab23Cubic (z x)) 9 := by
    have hcomp := hz_deg.comp_cubic (1 / 4) (-3 / 2) (9 / 4) 0
    refine hcomp.congr fun x => ?_
    unfold ab23Cubic
    ring
  refine ⟨fun x => ab23Cubic (z x), hT_deg, fun x b hfb => ?_, fun x => ?_⟩
  · unfold thresholdSatFn at hfb
    by_cases h0 : satCount r x = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hfb
      subst hfb
      have hz0 : z x = 0 := by simp [z, h0]
      dsimp only
      rw [hz0, ab23Cubic_zero]; rfl
    · simp only [h0, ↓reduceIte] at hfb
      by_cases hn_eq : satCount r x = n
      · simp only [hn_eq, ↓reduceIte, Option.some.injEq] at hfb
        subst hfb
        have hz1 : z x = 1 := by
          dsimp only [z]
          rw [hn_eq, one_div, inv_mul_cancel₀ hn_pos.ne']
        dsimp only
        rw [hz1, ab23Cubic_one]; rfl
      · simp [hn_eq] at hfb
  · have hlt : (satCount r x : ℝ) < 4 * (n : ℝ) := by exact_mod_cast hgood x
    have hz0 : 0 ≤ z x := mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have hz4 : z x ≤ 4 := by
      dsimp only [z]
      rw [one_div, inv_mul_le_iff₀ hn_pos]
      linarith
    exact ab23Cubic_mem_Icc hz0 hz4

/-- Binary-encoded Theorem 6: for `q = 2^ℓ` and good `r`, the Boolean-encoded threshold
satisfiability function has exact Boolean polynomial degree at most `9 * ℓ`. -/
theorem thresholdSat_bool_exactDeg_le_nine_mul {n ℓ : ℕ} (hn : 1 ≤ n)
    {r : TriRHS n (2 ^ ℓ)} (hgood : IsGoodRHS r) :
    PartialExactDegLe
      (fun x : Assignment (3 * n * ℓ) => thresholdSatFn r (decodeAssign (bitsEquivZMod ℓ) x))
      (9 * ℓ) := by
  have : NeZero (2 ^ ℓ) := ⟨by positivity⟩
  exact partialExactDegLe_decodeAssign (bitsEquivZMod ℓ) (thresholdSat_exactDeg_le_nine hn hgood)

end Theorem6

/-! ## Section 4: Shifted Tripartite Matchings and Proxy Density (`Claim 9`) -/

section ShiftedMatchings

/-- Modular shift addition `(j + s) mod n` on `Fin n`. -/
def shiftAdd {n : ℕ} (j s : Fin n) : Fin n :=
  ⟨(j.val + s.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- Modular shift subtraction `(b - s) mod n` on `Fin n`. -/
def shiftSub {n : ℕ} (b s : Fin n) : Fin n :=
  ⟨(b.val + (n - s.val)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩

/-- `shiftSub (shiftAdd j s) s = j`. -/
@[simp] theorem shiftSub_shiftAdd {n : ℕ} (j s : Fin n) :
    shiftSub (shiftAdd j s) s = j := by
  apply Fin.ext
  dsimp only [shiftSub, shiftAdd]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le s.isLt.le, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-- `shiftAdd (shiftSub b s) s = b`. -/
@[simp] theorem shiftAdd_shiftSub {n : ℕ} (b s : Fin n) :
    shiftAdd (shiftSub b s) s = b := by
  apply Fin.ext
  dsimp only [shiftSub, shiftAdd]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel s.isLt.le, Nat.add_mod_right,
    Nat.mod_eq_of_lt b.isLt]

/-- `shiftAdd` is commutative. -/
theorem shiftAdd_comm {n : ℕ} (j s : Fin n) : shiftAdd j s = shiftAdd s j := by
  apply Fin.ext; dsimp only [shiftAdd]; rw [Nat.add_comm]

/-- `shiftAdd j s = b ↔ j = shiftSub b s`. -/
theorem shiftAdd_eq_iff {n : ℕ} (j s b : Fin n) :
    shiftAdd j s = b ↔ j = shiftSub b s :=
  ⟨fun h => by rw [← h, shiftSub_shiftAdd], fun h => by rw [h, shiftAdd_shiftSub]⟩

/-- `shiftAdd j s = b ↔ s = shiftSub b j`. -/
theorem shiftAdd_eq_iff_right {n : ℕ} (j s b : Fin n) :
    shiftAdd j s = b ↔ s = shiftSub b j := by
  rw [shiftAdd_comm, shiftAdd_eq_iff]

/-- The `j`-th triple `(j, j + s mod n, j + t mod n)` of shifted tripartite matching `μ = (s, t)`. -/
def matchingTriple {n : ℕ} (μ : Fin n × Fin n) (j : Fin n) : Fin n × Fin n × Fin n :=
  (j, shiftAdd j μ.1, shiftAdd j μ.2)

/-- Decomposition equivalence `Fin (3 * n) ≃ Fin n × Fin 3` aligned with matching `μ = (s, t)`:
each variable `v` maps to `(j, k)` where `j` is its unique triple index in `μ` and `k ∈ {0, 1, 2}`
indicates part `A`, `B`, or `C`. -/
def matchingVarEquiv {n : ℕ} (μ : Fin n × Fin n) : Fin (3 * n) ≃ Fin n × Fin 3 where
  toFun := fun v =>
    if h1 : v.val < n then (⟨v.val, h1⟩, 0)
    else if h2 : v.val < 2 * n then (shiftSub ⟨v.val - n, by omega⟩ μ.1, 1)
    else (shiftSub ⟨v.val - 2 * n, by omega⟩ μ.2, 2)
  invFun := fun p =>
    match p.2 with
    | ⟨0, _⟩ => varA p.1
    | ⟨1, _⟩ => varB (shiftAdd p.1 μ.1)
    | ⟨2, _⟩ => varC (shiftAdd p.1 μ.2)
  left_inv := fun v => by
    dsimp only
    by_cases h1 : v.val < n
    · simp [h1, varA]
    · by_cases h2 : v.val < 2 * n
      · simp only [h1, h2, ↓reduceDIte, shiftAdd_shiftSub]
        apply Fin.ext; dsimp only [varB]; omega
      · simp only [h1, h2, ↓reduceDIte, shiftAdd_shiftSub]
        apply Fin.ext; dsimp only [varC]; omega
  right_inv := fun ⟨j, k⟩ => by
    fin_cases k
    · simp [varA]
    · have h1 : ¬ (varB (shiftAdd j μ.1)).val < n := by dsimp [varB]; omega
      have h2 : (varB (shiftAdd j μ.1)).val < 2 * n := by dsimp [varB]; omega
      simp only [h1, h2, ↓reduceDIte]
      refine Prod.ext ?_ rfl
      have hsub : (⟨(varB (shiftAdd j μ.1)).val - n, by omega⟩ : Fin n) = shiftAdd j μ.1 := by
        apply Fin.ext; dsimp [varB]; omega
      rw [hsub, shiftSub_shiftAdd]
    · have h1 : ¬ (varC (shiftAdd j μ.2)).val < n := by dsimp [varC]; omega
      have h2 : ¬ (varC (shiftAdd j μ.2)).val < 2 * n := by dsimp [varC]; omega
      simp only [h1, h2, ↓reduceDIte]
      refine Prod.ext ?_ rfl
      have hsub : (⟨(varC (shiftAdd j μ.2)).val - 2 * n, by omega⟩ : Fin n) = shiftAdd j μ.2 := by
        apply Fin.ext; dsimp [varC]; omega
      rw [hsub, shiftSub_shiftAdd]

/-- The triple index `j : Fin n` containing variable `v` in matching `μ`. -/
def tripleOfVar {n : ℕ} (μ : Fin n × Fin n) (v : Fin (3 * n)) : Fin n :=
  (matchingVarEquiv μ v).1

/-- `matchingVarEquiv μ (varA a) = (a, 0)`. -/
@[simp] theorem matchingVarEquiv_varA {n : ℕ} (μ : Fin n × Fin n) (a : Fin n) :
    matchingVarEquiv μ (varA a) = (a, 0) := by
  have := (matchingVarEquiv μ).right_inv (a, 0)
  simpa [matchingVarEquiv] using this

/-- `matchingVarEquiv μ (varB b) = (shiftSub b μ.1, 1)`. -/
@[simp] theorem matchingVarEquiv_varB {n : ℕ} (μ : Fin n × Fin n) (b : Fin n) :
    matchingVarEquiv μ (varB b) = (shiftSub b μ.1, 1) := by
  have := (matchingVarEquiv μ).right_inv (shiftSub b μ.1, 1)
  simpa [matchingVarEquiv] using this

/-- `matchingVarEquiv μ (varC c) = (shiftSub c μ.2, 2)`. -/
@[simp] theorem matchingVarEquiv_varC {n : ℕ} (μ : Fin n × Fin n) (c : Fin n) :
    matchingVarEquiv μ (varC c) = (shiftSub c μ.2, 2) := by
  have := (matchingVarEquiv μ).right_inv (shiftSub c μ.2, 2)
  simpa [matchingVarEquiv] using this

/-- Negative inputs `N`: inputs satisfying zero tripartite equations. -/
def negFinset {n q : ℕ} [NeZero q] (r : TriRHS n q) : Finset (Fin (3 * n) → ZMod q) :=
  Finset.univ.filter fun x => satCount r x = 0

/-- Proxy positive inputs `P̃^μ` for matching `μ`: inputs satisfying all `n` equations of `μ`. -/
def ptildeMuFinset {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n) :
    Finset (Fin (3 * n) → ZMod q) :=
  Finset.univ.filter fun x => ∀ j : Fin n, eqSat r x (matchingTriple μ j)

/-- Exact positive inputs `P^μ` for matching `μ`: inputs satisfying the equations of `μ` and no
others (`∀ t, eqSat r x t ↔ t = matchingTriple μ t.1`). -/
def posMuFinset {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n) :
    Finset (Fin (3 * n) → ZMod q) :=
  Finset.univ.filter fun x => ∀ t : Fin n × Fin n × Fin n, eqSat r x t ↔ t = matchingTriple μ t.1

/-- Total positive inputs `P = ⋃_μ P^μ` of the tripartite shift problem. -/
def posFinset {n q : ℕ} [NeZero q] (r : TriRHS n q) : Finset (Fin (3 * n) → ZMod q) :=
  Finset.univ.filter fun x => ∃ μ : Fin n × Fin n, x ∈ posMuFinset r μ

/-- **Tripartite Shift Problem (`AB '23` Definition 7):** distinguish `x ∈ N` (`some false`) from
`x ∈ P` (`some true`). -/
def tripartiteShiftFn {n q : ℕ} [NeZero q] (r : TriRHS n q) :
    (Fin (3 * n) → ZMod q) → Option Bool :=
  fun x =>
    if x ∈ negFinset r then some false
    else if x ∈ posFinset r then some true
    else none

/-- Every `x ∈ posMuFinset r μ` belongs to `ptildeMuFinset r μ`. -/
theorem posMuFinset_subset_ptildeMu {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n) :
    posMuFinset r μ ⊆ ptildeMuFinset r μ := by
  intro x hx
  have hiff := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun j => (hiff (matchingTriple μ j)).mpr rfl⟩

/-- Every `x ∈ posMuFinset r μ` satisfies exactly `n` tripartite equations (`satCount r x = n`). -/
theorem satCount_eq_n_of_mem_posMu {n q : ℕ} [NeZero q] {r : TriRHS n q} {μ : Fin n × Fin n}
    {x : Fin (3 * n) → ZMod q} (hx : x ∈ posMuFinset r μ) : satCount r x = n := by
  have hiff := (Finset.mem_filter.mp hx).2
  unfold satCount
  have hfilt : Finset.univ.filter (fun t => eqSat r x t) =
      Finset.univ.image (matchingTriple μ) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hiff]
    constructor
    · intro ht; exact ⟨t.1, ht.symm⟩
    · rintro ⟨j, rfl⟩; rfl
  rw [hfilt, Finset.card_image_of_injective _ (fun j₁ j₂ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

/-- The tripartite shift problem is a subpromise of threshold satisfiability (`n ≥ 1`). -/
theorem tripartiteShiftFn_subpromise {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (r : TriRHS n q) :
    ∀ x b, tripartiteShiftFn r x = some b → thresholdSatFn r x = some b := by
  intro x b h
  unfold tripartiteShiftFn at h
  unfold thresholdSatFn
  by_cases hneg : x ∈ negFinset r
  · have h0 : satCount r x = 0 := (Finset.mem_filter.mp hneg).2
    simp only [hneg, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    exact h
  · have hne0 : satCount r x ≠ 0 := fun h0 =>
      hneg (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
    simp only [hneg, ↓reduceIte] at h
    by_cases hpos : x ∈ posFinset r
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨μ, hμ⟩ := (Finset.mem_filter.mp hpos).2
      have hcnt : satCount r x = n := satCount_eq_n_of_mem_posMu hμ
      have hn0 : n ≠ 0 := by omega
      simp only [hcnt, hn0, ↓reduceIte]
      exact h
    · simp [hpos] at h

/-- Positive input classes `P^μ` for distinct matchings `μ₁ ≠ μ₂` are disjoint (`n ≥ 1`). -/
theorem posMuFinset_disjoint {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (r : TriRHS n q)
    {μ₁ μ₂ : Fin n × Fin n} (hne : μ₁ ≠ μ₂) :
    Disjoint (posMuFinset r μ₁) (posMuFinset r μ₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (Finset.mem_filter.mp hx₁).2
  have h2 := (Finset.mem_filter.mp hx₂).2
  let j0 : Fin n := ⟨0, hn⟩
  have hsat : eqSat r x (matchingTriple μ₁ j0) := (h1 _).mpr rfl
  have heq : matchingTriple μ₁ j0 = matchingTriple μ₂ j0 := (h2 _).mp hsat
  have hs : shiftAdd j0 μ₁.1 = shiftAdd j0 μ₂.1 := congrArg (fun p => p.2.1) heq
  have ht : shiftAdd j0 μ₁.2 = shiftAdd j0 μ₂.2 := congrArg (fun p => p.2.2) heq
  have hμ1 : μ₁.1 = μ₂.1 := by
    rw [shiftAdd_eq_iff_right] at hs
    simpa [shiftSub_shiftAdd, shiftAdd_comm] using hs
  have hμ2 : μ₁.2 = μ₂.2 := by
    rw [shiftAdd_eq_iff_right] at ht
    simpa [shiftSub_shiftAdd, shiftAdd_comm] using ht
  exact hne (Prod.ext hμ1 hμ2)

/-- Explicit bijection `P̃^μ ≃ (Fin n × Bool → ZMod q)` via the `2n` free coordinates in `A` and
`B` (`(j, false) ↦ x_A(j)` and `(j, true) ↦ x_B(j + s)`). -/
def ptildeMuEquiv {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n) :
    {x : Fin (3 * n) → ZMod q // x ∈ ptildeMuFinset r μ} ≃ (Fin n × Bool → ZMod q) where
  toFun := fun x p =>
    if p.2 then x.1 (varB (shiftAdd p.1 μ.1)) else x.1 (varA p.1)
  invFun := fun f =>
    ⟨fun v =>
      match matchingVarEquiv μ v with
      | (j, ⟨0, _⟩) => f (j, false)
      | (j, ⟨1, _⟩) => f (j, true)
      | (j, ⟨2, _⟩) => r (matchingTriple μ j) - f (j, false) - f (j, true), by
      simp only [ptildeMuFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      unfold eqSat matchingTriple
      simp only [matchingVarEquiv_varA, matchingVarEquiv_varB, matchingVarEquiv_varC,
        shiftSub_shiftAdd]
      ring⟩
  left_inv := fun x => by
    apply Subtype.ext
    funext v
    have hx := (Finset.mem_filter.mp x.2).2
    dsimp only
    rcases hp : matchingVarEquiv μ v with ⟨j, k⟩
    have hv : v = (matchingVarEquiv μ).symm (j, k) := by rw [← hp, Equiv.symm_apply_apply]
    fin_cases k
    · have hva : v = varA j := by simpa [matchingVarEquiv] using hv
      simp only [Bool.false_eq_true, ↓reduceIte, hva]
    · have hvb : v = varB (shiftAdd j μ.1) := by simpa [matchingVarEquiv] using hv
      simp only [↓reduceIte, hvb]
    · have hvc : v = varC (shiftAdd j μ.2) := by simpa [matchingVarEquiv] using hv
      have hsat := hx j
      unfold eqSat matchingTriple at hsat
      simp only [Bool.false_eq_true, ↓reduceIte, hvc, matchingTriple]
      rw [← hsat]
      ring
  right_inv := fun f => by
    funext ⟨j, b⟩
    cases b
    · simp
    · simp

/-- `|P̃^μ| = q ^ (2 * n)` for every matching `μ`. -/
theorem card_ptildeMu {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n) :
    (ptildeMuFinset r μ).card = q ^ (2 * n) := by
  rw [← Fintype.card_coe, Fintype.card_congr (ptildeMuEquiv r μ), Fintype.card_fun, ZMod.card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

/-- **Claim 9, Part 1 (`AB '23`):** for `n ≥ 1`, `q ≥ 4 n^3`, and any `r`, at least `3/4` of all
inputs satisfy zero tripartite equations (`3 q^{3n} ≤ 4 |N|`). -/
theorem card_neg_ge_three_quarters {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (hq : 4 * n ^ 3 ≤ q)
    (r : TriRHS n q) :
    3 * q ^ (3 * n) ≤ 4 * (negFinset r).card := by
  let compl : Finset (Fin (3 * n) → ZMod q) :=
    Finset.univ.filter fun x => ∃ t : Fin n × Fin n × Fin n, eqSat r x t
  have hsum_card : (negFinset r).card + compl.card = q ^ (3 * n) := by
    have hdisj : Disjoint (negFinset r) compl := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h0 : satCount r x = 0 := (Finset.mem_filter.mp hx1).2
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx2).2
      have hpos : 0 < satCount r x :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
      omega
    have hunion : negFinset r ∪ compl = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, negFinset, compl, Finset.mem_filter,
        true_and]
      by_cases h0 : satCount r x = 0
      · exact Or.inl h0
      · right
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        exact ⟨t, (Finset.mem_filter.mp ht).2⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hcompl_le : compl.card ≤ n ^ 3 * q ^ (3 * n - 1) := by
    have hsub : compl ⊆ Finset.univ.biUnion
        (fun t : Fin n × Fin n × Fin n => Finset.univ.filter fun x => eqSat r x t) := by
      intro x hx
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, ht⟩⟩
    calc compl.card
        ≤ (Finset.univ.biUnion (fun t : Fin n × Fin n × Fin n =>
            Finset.univ.filter fun x => eqSat r x t)).card := Finset.card_le_card hsub
      _ ≤ ∑ t : Fin n × Fin n × Fin n, (Finset.univ.filter fun x => eqSat r x t).card :=
          Finset.card_biUnion_le
      _ = ∑ _t : Fin n × Fin n × Fin n, q ^ (3 * n - 1) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hfilt : (Finset.univ.filter fun x : Fin (3 * n) → ZMod q => eqSat r x t) =
              Finset.univ.filter fun x : Fin (3 * n) → ZMod q =>
                x (varC t.2.2) = r t - x (varA t.1) - x (varB t.2.1) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            unfold eqSat
            constructor <;> intro h
            · rw [← h]; ring
            · rw [h]; ring
          rw [hfilt]
          have h := card_filter_coord_eq (q := q) (varC t.2.2)
            (fun f => r t - f ⟨varA t.1, varA_ne_varC t.1 t.2.2⟩ -
              f ⟨varB t.2.1, varB_ne_varC t.2.1 t.2.2⟩)
          simpa [Fintype.card_fin] using h
      _ = n ^ 3 * q ^ (3 * n - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          congr 1; ring
  have h4c : 4 * compl.card ≤ q ^ (3 * n) := by
    calc 4 * compl.card ≤ 4 * (n ^ 3 * q ^ (3 * n - 1)) := Nat.mul_le_mul_left 4 hcompl_le
      _ = (4 * n ^ 3) * q ^ (3 * n - 1) := by ring
      _ ≤ q * q ^ (3 * n - 1) := Nat.mul_le_mul_right _ hq
      _ = q ^ (3 * n) := by
          rw [← pow_succ']
          congr 1; omega
  omega

/-- For any fixed matching `μ` and any triple `t` outside `μ`, exactly `q ^ (2n - 1)` inputs in
`P̃^μ` satisfy equation `t`. -/
private theorem card_ptildeMu_filter_eqSat_outside {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (μ : Fin n × Fin n) {t : Fin n × Fin n × Fin n} (ht : t ≠ matchingTriple μ t.1) :
    ((ptildeMuFinset r μ).filter fun x => eqSat r x t).card = q ^ (2 * n - 1) := by
  let e := ptildeMuEquiv r μ
  let jb : Fin n := shiftSub t.2.1 μ.1
  let jc : Fin n := shiftSub t.2.2 μ.2
  have hpred : ∀ x : {x // x ∈ ptildeMuFinset r μ},
      eqSat r x.1 t ↔
        e x (t.1, false) + e x (jb, true) +
          (r (matchingTriple μ jc) - e x (jc, false) - e x (jc, true)) = r t := by
    intro x
    have hx := (Finset.mem_filter.mp x.2).2 jc
    unfold eqSat matchingTriple at hx ⊢
    have hb : shiftAdd jb μ.1 = t.2.1 := shiftAdd_shiftSub t.2.1 μ.1
    have hc : shiftAdd jc μ.2 = t.2.2 := shiftAdd_shiftSub t.2.2 μ.2
    have hxc : x.1 (varC t.2.2) =
        r (matchingTriple μ jc) - x.1 (varA jc) - x.1 (varB (shiftAdd jc μ.1)) := by
      rw [← hc]
      unfold matchingTriple
      rw [← hx]; ring
    rw [hxc]
    simp only [e, ptildeMuEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, hb,
      matchingTriple]
  have hbij : ((ptildeMuFinset r μ).filter fun x => eqSat r x t).card =
      (Finset.univ.filter fun f : Fin n × Bool → ZMod q =>
        f (t.1, false) + f (jb, true) +
          (r (matchingTriple μ jc) - f (jc, false) - f (jc, true)) = r t).card := by
    have h1 : ((ptildeMuFinset r μ).filter fun x => eqSat r x t).card =
        (Finset.univ.filter fun x : {x // x ∈ ptildeMuFinset r μ} => eqSat r x.1 t).card := by
      let g : {x // x ∈ (ptildeMuFinset r μ).filter fun x => eqSat r x t} ≃
          {x : {x // x ∈ ptildeMuFinset r μ} //
            x ∈ Finset.univ.filter fun x : {x // x ∈ ptildeMuFinset r μ} => eqSat r x.1 t} :=
        { toFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
          invFun := fun x => ⟨x.1.1,
            Finset.mem_filter.mpr ⟨x.1.2, (Finset.mem_filter.mp x.2).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr g, Fintype.card_coe]
    rw [h1]
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpred x).mp (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro f hf
      refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
      rw [hpred, e.apply_symm_apply]
      exact (Finset.mem_filter.mp hf).2
  rw [hbij]
  have hcard_dom : Fintype.card (Fin n × Bool) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  by_cases hac : t.1 ≠ jc
  · have hfilt : (Finset.univ.filter fun f : Fin n × Bool → ZMod q =>
        f (t.1, false) + f (jb, true) +
          (r (matchingTriple μ jc) - f (jc, false) - f (jc, true)) = r t) =
      Finset.univ.filter fun f : Fin n × Bool → ZMod q =>
        f (t.1, false) = r t - f (jb, true) - r (matchingTriple μ jc) +
          f (jc, false) + f (jc, true) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h
      · rw [← h]; ring
      · rw [h]; ring
    rw [hfilt]
    have hne1 : (jb, true) ≠ (t.1, false) := by simp
    have hne2 : (jc, false) ≠ (t.1, false) := fun h => hac (congrArg Prod.fst h).symm
    have hne3 : (jc, true) ≠ (t.1, false) := by simp
    have h := card_filter_coord_eq (q := q) (t.1, false)
      (fun g => r t - g ⟨(jb, true), hne1⟩ - r (matchingTriple μ jc) +
        g ⟨(jc, false), hne2⟩ + g ⟨(jc, true), hne3⟩)
    simpa [hcard_dom] using h
  · push Not at hac
    have hbc : jb ≠ jc := by
      intro heq
      apply ht
      unfold matchingTriple
      have hb' : t.2.1 = shiftAdd t.1 μ.1 := by
        rw [hac, ← heq]; exact (shiftAdd_shiftSub t.2.1 μ.1).symm
      have hc' : t.2.2 = shiftAdd t.1 μ.2 := by
        rw [hac]; exact (shiftAdd_shiftSub t.2.2 μ.2).symm
      exact Prod.ext rfl (Prod.ext hb' hc')
    have hfilt : (Finset.univ.filter fun f : Fin n × Bool → ZMod q =>
        f (t.1, false) + f (jb, true) +
          (r (matchingTriple μ jc) - f (jc, false) - f (jc, true)) = r t) =
      Finset.univ.filter fun f : Fin n × Bool → ZMod q =>
        f (jb, true) = r t - r (matchingTriple μ jc) + f (jc, true) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hac]
      constructor <;> intro h
      · rw [← h]; ring
      · rw [h]; ring
    rw [hfilt]
    have hne1 : (jc, true) ≠ (jb, true) := fun h => hbc (congrArg Prod.fst h).symm
    have h := card_filter_coord_eq (q := q) (jb, true)
      (fun g => r t - r (matchingTriple μ jc) + g ⟨(jc, true), hne1⟩)
    simpa [hcard_dom] using h

/-- **Claim 9, Part 2 (`AB '23`):** for `n ≥ 1`, `q ≥ 4 n^3`, any `r`, and any matching `μ`, at
least `3/4` of `P̃^μ` lies in `P^μ` (`3 q^{2n} ≤ 4 |P^μ|`). -/
theorem card_pos_mu_ge_three_quarters {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (hq : 4 * n ^ 3 ≤ q)
    (r : TriRHS n q) (μ : Fin n × Fin n) :
    3 * q ^ (2 * n) ≤ 4 * (posMuFinset r μ).card := by
  let compl : Finset (Fin (3 * n) → ZMod q) :=
    (ptildeMuFinset r μ).filter fun x =>
      ∃ t : Fin n × Fin n × Fin n, t ≠ matchingTriple μ t.1 ∧ eqSat r x t
  have hsum : (posMuFinset r μ).card + compl.card = q ^ (2 * n) := by
    have hdisj : Disjoint (posMuFinset r μ) compl := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hiff := (Finset.mem_filter.mp hx1).2
      obtain ⟨t, hne, hsat⟩ := (Finset.mem_filter.mp hx2).2
      exact hne ((hiff t).mp hsat)
    have hunion : posMuFinset r μ ∪ compl = ptildeMuFinset r μ := by
      ext x
      simp only [Finset.mem_union, posMuFinset, compl, ptildeMuFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact fun j => (h (matchingTriple μ j)).mpr rfl
        · exact h
      · intro hx
        by_cases hex : ∃ t : Fin n × Fin n × Fin n, t ≠ matchingTriple μ t.1 ∧ eqSat r x t
        · exact Or.inr ⟨hx, hex⟩
        · left
          intro t
          constructor
          · intro hsat
            by_contra hne
            exact hex ⟨t, hne, hsat⟩
          · intro heq; rw [heq]; exact hx t.1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_ptildeMu]
  have hcompl_le : compl.card ≤ n ^ 3 * q ^ (2 * n - 1) := by
    let outSet : Finset (Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun t => t ≠ matchingTriple μ t.1
    have hsub : compl ⊆ outSet.biUnion
        (fun t => (ptildeMuFinset r μ).filter fun x => eqSat r x t) := by
      intro x hx
      have ⟨hpt, t, hne, hsat⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩,
        Finset.mem_filter.mpr ⟨hpt, hsat⟩⟩
    calc compl.card
        ≤ (outSet.biUnion (fun t => (ptildeMuFinset r μ).filter fun x => eqSat r x t)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t ∈ outSet, ((ptildeMuFinset r μ).filter fun x => eqSat r x t).card :=
          Finset.card_biUnion_le
      _ = ∑ _t ∈ outSet, q ^ (2 * n - 1) :=
          Finset.sum_congr rfl fun t ht =>
            card_ptildeMu_filter_eqSat_outside r μ (Finset.mem_filter.mp ht).2
      _ = outSet.card * q ^ (2 * n - 1) := by simp
      _ ≤ n ^ 3 * q ^ (2 * n - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          calc outSet.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card :=
                Finset.card_le_univ _
            _ = n ^ 3 := by simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have h4c : 4 * compl.card ≤ q ^ (2 * n) := by
    calc 4 * compl.card ≤ 4 * (n ^ 3 * q ^ (2 * n - 1)) := Nat.mul_le_mul_left 4 hcompl_le
      _ = (4 * n ^ 3) * q ^ (2 * n - 1) := by ring
      _ ≤ q * q ^ (2 * n - 1) := Nat.mul_le_mul_right _ hq
      _ = q ^ (2 * n) := by
          rw [← pow_succ']
          congr 1; omega
  omega

/-- Exact decomposition `|P| = ∑_μ |P^μ|` for `n ≥ 1`. -/
theorem card_pos_eq_sum_posMu {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (r : TriRHS n q) :
    (posFinset r).card = ∑ μ : Fin n × Fin n, (posMuFinset r μ).card := by
  have heq : posFinset r = Finset.univ.biUnion (fun μ : Fin n × Fin n => posMuFinset r μ) := by
    ext x; simp [posFinset]
  rw [heq, Finset.card_biUnion]
  intro μ₁ _ μ₂ _ hne
  exact posMuFinset_disjoint hn r hne

/-- **Claim 9, Part 3 (`AB '23`):** `3 · |P̃| ≤ 4 · |P|` (`3 n^2 q^{2n} ≤ 4 |P|`). -/
theorem card_pos_ge_three_quarters {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (hq : 4 * n ^ 3 ≤ q)
    (r : TriRHS n q) :
    3 * (n ^ 2 * q ^ (2 * n)) ≤ 4 * (posFinset r).card := by
  rw [card_pos_eq_sum_posMu hn r, Finset.mul_sum]
  calc 3 * (n ^ 2 * q ^ (2 * n))
      = ∑ _μ : Fin n × Fin n, 3 * q ^ (2 * n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        ring
    _ ≤ ∑ μ : Fin n × Fin n, 4 * (posMuFinset r μ).card :=
        Finset.sum_le_sum fun μ _ => card_pos_mu_ge_three_quarters hn hq r μ

end ShiftedMatchings

/-! ## Section 5: Pure-Real Projectors, Gram-Matrix Isometry (`Claims 10–11`), & `G(α)` (`Claim 12`) -/

section RealGramIsometry

/-- Constant rank-1 projector `Π_0 = (1/q) J_q` on `ℝ^{ZMod q}`. -/
noncomputable def pi0 (q : ℕ) (_a _b : ZMod q) : ℝ :=
  1 / (q : ℝ)

/-- Orthogonal complement projector `Π_1 = I_q - Π_0` on `ℝ^{ZMod q}`. -/
noncomputable def pi1 (q : ℕ) (a b : ZMod q) : ℝ :=
  (if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)

/-- `Π_0 + Π_1 = I_q`. -/
theorem pi0_add_pi1 (q : ℕ) (a b : ZMod q) :
    pi0 q a b + pi1 q a b = if a = b then 1 else 0 := by
  unfold pi0 pi1; ring

/-- `Δ`-reduction identity (`AB '23` Eq. 10): when `a ≠ b`, `Π_1(a, b) = -Π_0(a, b)`. -/
theorem pi1_eq_neg_pi0_of_ne {q : ℕ} {a b : ZMod q} (h : a ≠ b) :
    pi1 q a b = -pi0 q a b := by
  unfold pi0 pi1; simp [h]

/-- Row sum of `Π_1` vanishes: `∑_z Π_1(z, b) = 0`. -/
theorem sum_pi1_left {q : ℕ} [NeZero q] (b : ZMod q) :
    ∑ z : ZMod q, pi1 q z b = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold pi1
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hq]
  ring

/-- `Π_0` is idempotent: `∑_z Π_0(a, z) Π_0(z, b) = Π_0(a, b)`. -/
theorem sum_pi0_mul_pi0 {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ z : ZMod q, pi0 q a z * pi0 q z b = pi0 q a b := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold pi0
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hq]

/-- `Π_0` and `Π_1` are orthogonal: `∑_z Π_0(a, z) Π_1(z, b) = 0`. -/
theorem sum_pi0_mul_pi1 {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ z : ZMod q, pi0 q a z * pi1 q z b = 0 := by
  unfold pi0
  rw [← Finset.mul_sum, sum_pi1_left, mul_zero]

/-- `Π_1` is symmetric: `Π_1(a, b) = Π_1(b, a)`. -/
theorem pi1_symm (q : ℕ) (a b : ZMod q) : pi1 q a b = pi1 q b a := by
  unfold pi1; by_cases h : a = b <;> simp [h, eq_comm]

/-- `Π_1` and `Π_0` are orthogonal: `∑_z Π_1(a, z) Π_0(z, b) = 0`. -/
theorem sum_pi1_mul_pi0 {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ z : ZMod q, pi1 q a z * pi0 q z b = 0 := by
  have h : ∀ z, pi1 q a z * pi0 q z b = pi0 q b z * pi1 q z a := fun z => by
    rw [pi1_symm]; unfold pi0; ring
  simp_rw [h]
  exact sum_pi0_mul_pi1 b a

/-- `Π_1` is idempotent: `∑_z Π_1(z, a) Π_1(z, b) = Π_1(a, b)`. -/
theorem sum_pi1_mul_pi1 {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ z : ZMod q, pi1 q z a * pi1 q z b = pi1 q a b := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsplit : ∀ z : ZMod q,
      pi1 q z a * pi1 q z b =
        (if z = a then pi1 q z b else 0) - (1 / (q : ℝ)) * pi1 q z b := fun z => by
    unfold pi1; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pi1_left, mul_zero, sub_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro z _ hz; simp [hz]
  · simp

/-- Three-coordinate real tensor projector `Π_S^{a,b,c}` for `S ⊆ Fin 3`. -/
noncomputable def piTriple (q : ℕ) (S : Finset (Fin 3)) (u v : Fin 3 → ZMod q) : ℝ :=
  ∏ k : Fin 3, if k ∈ S then pi1 q (u k) (v k) else pi0 q (u k) (v k)

/-- Solution set `P̃^{a,b,c} = {u : Fin 3 → ZMod q | u 0 + u 1 + u 2 = r₀}` of one equation. -/
abbrev TripleSol (q : ℕ) (r₀ : ZMod q) : Type :=
  {u : Fin 3 → ZMod q // u 0 + u 1 + u 2 = r₀}

/-- Single-triple building block `Ψ_S^{a,b,c} = √q · Π_S^{a,b,c}[[P̃^{a,b,c}, [q]^3]]`. -/
noncomputable def psiTriple (q : ℕ) (r₀ : ZMod q) (S : Finset (Fin 3))
    (x : TripleSol q r₀) (y : Fin 3 → ZMod q) : ℝ :=
  Real.sqrt (q : ℝ) * piTriple q S x.1 y

/-- Any two distinct coordinates `k₁ ≠ k₂` in `Fin 3` parameterize `TripleSol q r₀` bijectively. -/
private def tripleSolPairEquiv {q : ℕ} (r₀ : ZMod q) {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂) :
    TripleSol q r₀ ≃ ZMod q × ZMod q where
  toFun := fun x => (x.1 k₁, x.1 k₂)
  invFun := fun p =>
    ⟨fun k => if k = k₁ then p.1 else if k = k₂ then p.2 else r₀ - p.1 - p.2, by
      fin_cases k₁ <;> fin_cases k₂ <;>
        first
        | exact absurd rfl hne
        | (simp; try ring)⟩
  left_inv := fun ⟨u, hx⟩ => by
    apply Subtype.ext
    funext k
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k <;>
      first
      | exact absurd rfl hne
      | (simp; done)
      | (simp; rw [← hx]; ring)
  right_inv := fun p => by
    refine Prod.ext ?_ ?_
    · simp
    · simp [hne.symm]

/-- Any coordinate `k : Fin 3` has a distinct partner coordinate `k' ≠ k`. -/
private def otherCoord (k : Fin 3) : Fin 3 :=
  if k = 0 then 1 else 0

/-- `k ≠ otherCoord k` for every `k : Fin 3`. -/
private theorem ne_otherCoord (k : Fin 3) : k ≠ otherCoord k := by
  fin_cases k <;> decide

/-- Explicit cardinality of `TripleSol q r₀` is `q ^ 2`. -/
private theorem card_tripleSol {q : ℕ} [NeZero q] (r₀ : ZMod q) :
    Fintype.card (TripleSol q r₀) = q ^ 2 := by
  rw [Fintype.card_congr (tripleSolPairEquiv r₀ (by decide : (0 : Fin 3) ≠ 1)),
    Fintype.card_prod, ZMod.card]
  ring

/-- Helper evaluating `piTriple q {k} u y` as `(1 / q)^2 * pi1 q (u k) (y k)`. -/
private theorem piTriple_singleton (q : ℕ) (k : Fin 3) (u y : Fin 3 → ZMod q) :
    piTriple q {k} u y = (1 / (q : ℝ)) ^ 2 * pi1 q (u k) (y k) := by
  unfold piTriple pi0
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Finset.mem_singleton, ↓reduceIte]
  have hrest :
      ∏ i ∈ Finset.univ.erase k, (if i = k then pi1 q (u i) (y i) else 1 / (q : ℝ)) =
        (1 / (q : ℝ)) ^ 2 := by
    calc ∏ i ∈ Finset.univ.erase k, (if i = k then pi1 q (u i) (y i) else 1 / (q : ℝ))
        = ∏ _i ∈ Finset.univ.erase k, (1 / (q : ℝ)) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      _ = (1 / (q : ℝ)) ^ 2 := by simp
  rw [hrest]
  ring

/-- Helper evaluating `piTriple q ∅ u y` as `(1 / q)^3`. -/
private theorem piTriple_empty (q : ℕ) (u y : Fin 3 → ZMod q) :
    piTriple q ∅ u y = (1 / (q : ℝ)) ^ 3 := by
  unfold piTriple pi0
  simp

/-- **Claim 10 (`AB '23`, Pure-Real Gram-Matrix Isometry):** for all `S, S' ⊆ Fin 3` of size `≤ 1`
and all `y, y' : Fin 3 → ZMod q`,
`(Ψ_S^{a,b,c})^T Ψ_{S'}^{a,b,c} = δ_{S, S'} · Π_S^{a,b,c}` over `ℝ` (`0` complex roots of unity). -/
theorem psiTriple_gram_eq {q : ℕ} [NeZero q] (r₀ : ZMod q)
    {S S' : Finset (Fin 3)} (hS : S.card ≤ 1) (hS' : S'.card ≤ 1)
    (y y' : Fin 3 → ZMod q) :
    ∑ x : TripleSol q r₀, psiTriple q r₀ S x y * psiTriple q r₀ S' x y' =
      if S = S' then piTriple q S y y' else 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hfactor : ∀ x : TripleSol q r₀,
      psiTriple q r₀ S x y * psiTriple q r₀ S' x y' =
        (q : ℝ) * (piTriple q S x.1 y * piTriple q S' x.1 y') := fun x => by
    unfold psiTriple
    have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    calc Real.sqrt (q : ℝ) * piTriple q S x.1 y * (Real.sqrt (q : ℝ) * piTriple q S' x.1 y')
        = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * (piTriple q S x.1 y * piTriple q S' x.1 y') :=
          by ring
      _ = (q : ℝ) * (piTriple q S x.1 y * piTriple q S' x.1 y') := by rw [hsq]
  simp_rw [hfactor, ← Finset.mul_sum]
  rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨k₁, hk₁⟩
  rcases Finset.card_le_one_iff_subset_singleton.mp hS' with ⟨k₂, hk₂⟩
  have hS_cases : S = ∅ ∨ S = {k₁} := Finset.subset_singleton_iff.mp hk₁
  have hS'_cases : S' = ∅ ∨ S' = {k₂} := Finset.subset_singleton_iff.mp hk₂
  rcases hS_cases with rfl | rfl <;> rcases hS'_cases with rfl | rfl
  · -- Case `(∅, ∅)`
    simp only [↓reduceIte, piTriple_empty, Finset.sum_const, Finset.card_univ, card_tripleSol,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hq]
  · -- Case `(∅, {k₂})`
    have hne : (∅ : Finset (Fin 3)) ≠ {k₂} := (Finset.singleton_ne_empty k₂).symm
    simp only [hne, ↓reduceIte, piTriple_empty, piTriple_singleton]
    let he := tripleSolPairEquiv r₀ (ne_otherCoord k₂)
    rw [← Equiv.sum_comp he.symm, Fintype.sum_prod_type]
    have hrew : ∀ (a b : ZMod q),
        (1 / (q : ℝ)) ^ 3 * ((1 / (q : ℝ)) ^ 2 * pi1 q ((he.symm (a, b)).1 k₂) (y' k₂)) =
          (1 / (q : ℝ)) ^ 5 * pi1 q a (y' k₂) := fun a b => by
      have hk : (he.symm (a, b)).1 k₂ = a := congrArg Prod.fst (he.apply_symm_apply (a, b))
      rw [hk]; ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_pi1_left, mul_zero, mul_zero, mul_zero]
  · -- Case `({k₁}, ∅)`
    have hne : ({k₁} : Finset (Fin 3)) ≠ ∅ := Finset.singleton_ne_empty k₁
    simp only [hne, ↓reduceIte, piTriple_empty, piTriple_singleton]
    let he := tripleSolPairEquiv r₀ (ne_otherCoord k₁)
    rw [← Equiv.sum_comp he.symm, Fintype.sum_prod_type]
    have hrew : ∀ (a b : ZMod q),
        (1 / (q : ℝ)) ^ 2 * pi1 q ((he.symm (a, b)).1 k₁) (y k₁) * (1 / (q : ℝ)) ^ 3 =
          (1 / (q : ℝ)) ^ 5 * pi1 q a (y k₁) := fun a b => by
      have hk : (he.symm (a, b)).1 k₁ = a := congrArg Prod.fst (he.apply_symm_apply (a, b))
      rw [hk]; ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_pi1_left, mul_zero, mul_zero, mul_zero]
  · -- Case `({k₁}, {k₂})`
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, piTriple_singleton]
      let he := tripleSolPairEquiv r₀ (ne_otherCoord k₁)
      rw [← Equiv.sum_comp he.symm, Fintype.sum_prod_type]
      have hrew : ∀ (a b : ZMod q),
          (1 / (q : ℝ)) ^ 2 * pi1 q ((he.symm (a, b)).1 k₁) (y k₁) *
            ((1 / (q : ℝ)) ^ 2 * pi1 q ((he.symm (a, b)).1 k₁) (y' k₁)) =
          (1 / (q : ℝ)) ^ 4 * (pi1 q a (y k₁) * pi1 q a (y' k₁)) := fun a b => by
        have hkeq : (he.symm (a, b)).1 k₁ = a := congrArg Prod.fst (he.apply_symm_apply (a, b))
        rw [hkeq]; ring
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hpull : ∑ a : ZMod q, pi1 q a (y k₁) * ((q : ℝ) * pi1 q a (y' k₁)) =
          (q : ℝ) * ∑ a : ZMod q, pi1 q a (y k₁) * pi1 q a (y' k₁) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hpull, sum_pi1_mul_pi1]
      field_simp [hq]
    · have hne : ({k₁} : Finset (Fin 3)) ≠ {k₂} := fun h =>
        hk (Finset.singleton_injective h)
      simp only [hne, ↓reduceIte, piTriple_singleton]
      let he := tripleSolPairEquiv r₀ hk
      rw [← Equiv.sum_comp he.symm, Fintype.sum_prod_type]
      have hrew : ∀ (a b : ZMod q),
          (1 / (q : ℝ)) ^ 2 * pi1 q ((he.symm (a, b)).1 k₁) (y k₁) *
            ((1 / (q : ℝ)) ^ 2 * pi1 q ((he.symm (a, b)).1 k₂) (y' k₂)) =
          (1 / (q : ℝ)) ^ 4 * (pi1 q a (y k₁) * pi1 q b (y' k₂)) := fun a b => by
        have h1 : (he.symm (a, b)).1 k₁ = a := congrArg Prod.fst (he.apply_symm_apply (a, b))
        have h2 : (he.symm (a, b)).1 k₂ = b := congrArg Prod.snd (he.apply_symm_apply (a, b))
        rw [h1, h2]; ring
      simp_rw [hrew, ← Finset.mul_sum, sum_pi1_left, mul_zero, Finset.sum_const_zero, mul_zero]

/-! ### Full-Space Tensor Projectors `Π_S`, `Ψ^μ_S` (`Claim 11`), and Matrix `G(α)` (`Claim 12`) -/

/-- The slice of `S ⊆ Fin (3 * n)` inside the `j`-th triple of matching `μ`. -/
def sliceSet {n : ℕ} (μ : Fin n × Fin n) (S : Finset (Fin (3 * n))) (j : Fin n) :
    Finset (Fin 3) :=
  Finset.univ.filter fun k : Fin 3 => (matchingVarEquiv μ).symm (j, k) ∈ S

/-- A subset `S ⊆ Fin (3 * n)` is *good for matching `μ`* (`AB '23` Eq. 6) when every triple of `μ`
meets `S` in at most one coordinate. -/
def IsGoodFor {n : ℕ} (μ : Fin n × Fin n) (S : Finset (Fin (3 * n))) : Prop :=
  ∀ j : Fin n, (sliceSet μ S j).card ≤ 1

instance instDecidableIsGoodFor {n : ℕ} (μ : Fin n × Fin n) (S : Finset (Fin (3 * n))) :
    Decidable (IsGoodFor μ S) := by
  unfold IsGoodFor; infer_instance

/-- The empty subset is good for every matching `μ`. -/
theorem isGoodFor_empty {n : ℕ} (μ : Fin n × Fin n) : IsGoodFor μ ∅ := by
  intro j; simp [sliceSet]

/-- Subsets of `μ`-good sets remain `μ`-good. -/
theorem isGoodFor_subset {n : ℕ} {μ : Fin n × Fin n} {S T : Finset (Fin (3 * n))}
    (hT : IsGoodFor μ T) (hST : S ⊆ T) : IsGoodFor μ S := by
  intro j
  refine le_trans (Finset.card_le_card ?_) (hT j)
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hST (Finset.mem_filter.mp hk).2⟩

/-- Full-space real tensor projector `Π_S^{[3n]} = ⨂_v Π_{1_{v ∈ S}}` on `ℝ^{(ZMod q)^{3n}}`. -/
noncomputable def piSet {n : ℕ} (q : ℕ) (S : Finset (Fin (3 * n)))
    (x y : Fin (3 * n) → ZMod q) : ℝ :=
  ∏ v : Fin (3 * n), if v ∈ S then pi1 q (x v) (y v) else pi0 q (x v) (y v)

/-- `Π_S` is symmetric in `(x, y)`. -/
theorem piSet_symm {n : ℕ} (q : ℕ) (S : Finset (Fin (3 * n)))
    (x y : Fin (3 * n) → ZMod q) : piSet q S x y = piSet q S y x := by
  unfold piSet
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · exact pi1_symm q (x v) (y v)
  · rfl

/-- `Π_S` is idempotent and pairwise orthogonal across `S ≠ S'`. -/
theorem sum_piSet_mul_piSet {n q : ℕ} [NeZero q] (S S' : Finset (Fin (3 * n)))
    (x z : Fin (3 * n) → ZMod q) :
    ∑ y : Fin (3 * n) → ZMod q, piSet q S x y * piSet q S' y z =
      if S = S' then piSet q S x z else 0 := by
  have hprod : ∀ y : Fin (3 * n) → ZMod q,
      piSet q S x y * piSet q S' y z =
        ∏ v : Fin (3 * n),
          (if v ∈ S then pi1 q (x v) (y v) else pi0 q (x v) (y v)) *
          (if v ∈ S' then pi1 q (y v) (z v) else pi0 q (y v) (z v)) := fun y => by
    unfold piSet; rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun v u =>
    (if v ∈ S then pi1 q (x v) u else pi0 q (x v) u) *
    (if v ∈ S' then pi1 q u (z v) else pi0 q u (z v)))]
  by_cases hSS' : S = S'
  · subst hSS'
    rw [ite_eq_left rfl]
    unfold piSet
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]
      have hsym : ∀ u : ZMod q, pi1 q (x v) u * pi1 q u (z v) = pi1 q u (x v) * pi1 q u (z v) :=
        fun u => by rw [pi1_symm]
      simp_rw [hsym]
      exact sum_pi1_mul_pi1 (x v) (z v)
    · simp only [hv, ↓reduceIte]
      exact sum_pi0_mul_pi0 (x v) (z v)
  · rw [ite_eq_right hSS']
    have hex : ∃ v : Fin (3 * n), (v ∈ S ∧ v ∉ S') ∨ (v ∉ S ∧ v ∈ S') := by
      by_contra hall
      push Not at hall
      apply hSS'
      ext v
      have ⟨h1, h2⟩ := hall v
      exact ⟨fun hv => h1 hv, fun hv' => by by_contra hv; exact h2 hv hv'⟩
    obtain ⟨v₀, ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩⟩ := hex
    · refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp only [hv1, hv2, ↓reduceIte]
      exact sum_pi1_mul_pi0 (x v₀) (z v₀)
    · refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp only [hv1, hv2, ↓reduceIte]
      exact sum_pi0_mul_pi1 (x v₀) (z v₀)

/-- Completeness of the real projector family: `∑_S Π_S(x, y) = δ_{x, y}`. -/
theorem sum_piSet_eq_delta {n q : ℕ} (x y : Fin (3 * n) → ZMod q) :
    ∑ S : Finset (Fin (3 * n)), piSet q S x y = if x = y then 1 else 0 := by
  have hexp : ∏ v : Fin (3 * n), (pi1 q (x v) (y v) + pi0 q (x v) (y v)) =
      ∑ S ∈ (Finset.univ : Finset (Fin (3 * n))).powerset,
        (∏ v ∈ S, pi1 q (x v) (y v)) * (∏ v ∈ Finset.univ \ S, pi0 q (x v) (y v)) :=
    Finset.prod_add (fun v => pi1 q (x v) (y v)) (fun v => pi0 q (x v) (y v)) Finset.univ
  have hlhs : ∏ v : Fin (3 * n), (pi1 q (x v) (y v) + pi0 q (x v) (y v)) =
      if x = y then 1 else 0 := by
    have h1 : ∀ v : Fin (3 * n), pi1 q (x v) (y v) + pi0 q (x v) (y v) =
        if x v = y v then 1 else 0 := fun v => by rw [add_comm, pi0_add_pi1]
    simp_rw [h1]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right hxy]
      obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
        by_contra h; push Not at h; exact hxy (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  rw [← hlhs, hexp]
  have hpow : (Finset.univ : Finset (Fin (3 * n))).powerset = Finset.univ := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold piSet
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ S)]
  congr 1
  · have h1 : Finset.univ.filter (fun v : Fin (3 * n) => v ∈ S) = S := by ext v; simp
    rw [h1]
    exact Finset.prod_congr rfl fun v hv => by simp [hv]
  · have h2 : Finset.univ.filter (fun v : Fin (3 * n) => v ∉ S) = Finset.univ \ S := by
      ext v; simp
    rw [h2]
    exact Finset.prod_congr rfl fun v hv => by
      have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [hv']

/-- Parseval identity for the orthogonal real projectors `Π_S`: every `w : (ZMod q)^{3n} → ℝ`
satisfies `0 ≤ wᵀ Π_S w` and `∑_S wᵀ Π_S w = ‖w‖₂²`. -/
theorem piSet_quad_nonneg_and_parseval {n q : ℕ} [NeZero q] (w : (Fin (3 * n) → ZMod q) → ℝ) :
    (∀ S : Finset (Fin (3 * n)), 0 ≤ ∑ y, ∑ y', w y * piSet q S y y' * w y') ∧
    (∑ S : Finset (Fin (3 * n)), ∑ y, ∑ y', w y * piSet q S y y' * w y') = ∑ y, w y ^ 2 := by
  constructor
  · intro S
    have hsq : ∑ y, ∑ y', w y * piSet q S y y' * w y' =
        ∑ z : Fin (3 * n) → ZMod q, (∑ y, piSet q S z y * w y) ^ 2 := by
      have h1 : ∀ z, (∑ y, piSet q S z y * w y) ^ 2 =
          ∑ y, ∑ y', w y * (piSet q S y z * piSet q S z y') * w y' := fun z => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [piSet_symm q S y z]; ring
      symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      have hidem := sum_piSet_mul_piSet S S y y'
      simp only [↓reduceIte] at hidem
      rw [← hidem, Finset.mul_sum, Finset.sum_mul]
    rw [hsq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [Finset.sum_comm]
    have h1 : ∀ y, ∑ S : Finset (Fin (3 * n)), ∑ y', w y * piSet q S y y' * w y' = w y ^ 2 := by
      intro y
      rw [Finset.sum_comm]
      have h2 : ∀ y', ∑ S : Finset (Fin (3 * n)), w y * piSet q S y y' * w y' =
          if y = y' then w y ^ 2 else 0 := fun y' => by
        have hpull : ∑ S : Finset (Fin (3 * n)), w y * piSet q S y y' * w y' =
            w y * w y' * ∑ S : Finset (Fin (3 * n)), piSet q S y y' := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
        rw [hpull, sum_piSet_eq_delta]
        split_ifs with h
        · rw [h]; ring
        · ring
      simp_rw [h2]
      simp
    exact Finset.sum_congr rfl fun y _ => h1 y

/-- The `μ`-block operator `Ψ_S^μ = q^{n/2} Π_S[[P̃^μ, Ñ]]` (`AB '23` Eq. 18). -/
noncomputable def psiMu {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n)
    (S : Finset (Fin (3 * n))) (x : {x // x ∈ ptildeMuFinset r μ})
    (y : Fin (3 * n) → ZMod q) : ℝ :=
  (Real.sqrt (q : ℝ)) ^ n * piSet q S x.1 y

/-- Factorization equivalence decomposing `P̃^μ` as the product of the `n` disjoint triple solution
spaces `P̃^{a,b,c}` for `(a, b, c) ∈ μ`. -/
private def ptildeMuTripleEquiv {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n) :
    {x : Fin (3 * n) → ZMod q // x ∈ ptildeMuFinset r μ} ≃
      ((j : Fin n) → TripleSol q (r (matchingTriple μ j))) where
  toFun := fun x j =>
    ⟨fun k => x.1 ((matchingVarEquiv μ).symm (j, k)), by
      have hx := (Finset.mem_filter.mp x.2).2 j
      simpa [eqSat, matchingTriple, matchingVarEquiv] using hx⟩
  invFun := fun f =>
    ⟨fun v => (f (matchingVarEquiv μ v).1).1 (matchingVarEquiv μ v).2, by
      simp only [ptildeMuFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      unfold eqSat
      dsimp only [matchingTriple]
      rw [matchingVarEquiv_varA, matchingVarEquiv_varB, matchingVarEquiv_varC,
        shiftSub_shiftAdd, shiftSub_shiftAdd]
      exact (f j).2⟩
  left_inv := fun x => by
    apply Subtype.ext
    funext v
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv := fun f => by
    funext j
    apply Subtype.ext
    funext k
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- Tensor factorization of `piSet` across the `n` triples of matching `μ`. -/
private theorem piSet_eq_prod_piTriple {n q : ℕ} (μ : Fin n × Fin n)
    (S : Finset (Fin (3 * n))) (x y : Fin (3 * n) → ZMod q) :
    piSet q S x y =
      ∏ j : Fin n, piTriple q (sliceSet μ S j)
        (fun k => x ((matchingVarEquiv μ).symm (j, k)))
        (fun k => y ((matchingVarEquiv μ).symm (j, k))) := by
  unfold piSet piTriple sliceSet
  rw [← Equiv.prod_comp (matchingVarEquiv μ).symm, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
  simp

/-- Tensor factorization of `psiMu` across the `n` triples of matching `μ` (`AB '23` Eq. 18). -/
private theorem psiMu_eq_prod_psiTriple {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n)
    (S : Finset (Fin (3 * n))) (x : {x // x ∈ ptildeMuFinset r μ})
    (y : Fin (3 * n) → ZMod q) :
    psiMu r μ S x y =
      ∏ j : Fin n, psiTriple q (r (matchingTriple μ j)) (sliceSet μ S j)
        (ptildeMuTripleEquiv r μ x j) (fun k => y ((matchingVarEquiv μ).symm (j, k))) := by
  unfold psiMu psiTriple
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    piSet_eq_prod_piTriple μ S x.1 y]
  rfl

/-- **Claim 11 (`AB '23`, Pure-Real Orthogonal Isometry):** for every matching `μ` and all
`μ`-good subsets `S, S' ⊆ Fin (3 * n)`,
`(Ψ_S^μ)^T Ψ_{S'}^μ = δ_{S, S'} · Π_S^{[3n]}`. -/
theorem psiMu_gram_eq {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n)
    {S S' : Finset (Fin (3 * n))} (hS : IsGoodFor μ S) (hS' : IsGoodFor μ S')
    (y y' : Fin (3 * n) → ZMod q) :
    ∑ x : {x // x ∈ ptildeMuFinset r μ}, psiMu r μ S x y * psiMu r μ S' x y' =
      if S = S' then piSet q S y y' else 0 := by
  let e := ptildeMuTripleEquiv r μ
  have h1 : ∀ x : {x // x ∈ ptildeMuFinset r μ},
      psiMu r μ S x y * psiMu r μ S' x y' =
        ∏ j : Fin n,
          psiTriple q (r (matchingTriple μ j)) (sliceSet μ S j) (e x j)
            (fun k => y ((matchingVarEquiv μ).symm (j, k))) *
          psiTriple q (r (matchingTriple μ j)) (sliceSet μ S' j) (e x j)
            (fun k => y' ((matchingVarEquiv μ).symm (j, k))) := fun x => by
    rw [psiMu_eq_prod_psiTriple, psiMu_eq_prod_psiTriple, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Equiv.sum_comp e.symm]
  have h2 : ∀ f : (j : Fin n) → TripleSol q (r (matchingTriple μ j)),
      (∏ j : Fin n,
        psiTriple q (r (matchingTriple μ j)) (sliceSet μ S j) (e (e.symm f) j)
          (fun k => y ((matchingVarEquiv μ).symm (j, k))) *
        psiTriple q (r (matchingTriple μ j)) (sliceSet μ S' j) (e (e.symm f) j)
          (fun k => y' ((matchingVarEquiv μ).symm (j, k)))) =
      ∏ j : Fin n,
        psiTriple q (r (matchingTriple μ j)) (sliceSet μ S j) (f j)
          (fun k => y ((matchingVarEquiv μ).symm (j, k))) *
        psiTriple q (r (matchingTriple μ j)) (sliceSet μ S' j) (f j)
          (fun k => y' ((matchingVarEquiv μ).symm (j, k))) := fun f => by
    rw [e.apply_symm_apply]
  simp_rw [h2]
  rw [← Fintype.prod_sum (fun j u =>
    psiTriple q (r (matchingTriple μ j)) (sliceSet μ S j) u
      (fun k => y ((matchingVarEquiv μ).symm (j, k))) *
    psiTriple q (r (matchingTriple μ j)) (sliceSet μ S' j) u
      (fun k => y' ((matchingVarEquiv μ).symm (j, k))))]
  have hterm : ∀ j : Fin n,
      (∑ u : TripleSol q (r (matchingTriple μ j)),
        psiTriple q (r (matchingTriple μ j)) (sliceSet μ S j) u
          (fun k => y ((matchingVarEquiv μ).symm (j, k))) *
        psiTriple q (r (matchingTriple μ j)) (sliceSet μ S' j) u
          (fun k => y' ((matchingVarEquiv μ).symm (j, k)))) =
      if sliceSet μ S j = sliceSet μ S' j then
        piTriple q (sliceSet μ S j)
          (fun k => y ((matchingVarEquiv μ).symm (j, k)))
          (fun k => y' ((matchingVarEquiv μ).symm (j, k)))
      else 0 := fun j => psiTriple_gram_eq (r (matchingTriple μ j)) (hS j) (hS' j) _ _
  simp_rw [hterm]
  by_cases hSS' : S = S'
  · subst hSS'
    simp only [↓reduceIte]
    exact (piSet_eq_prod_piTriple μ S y y').symm
  · rw [ite_eq_right hSS']
    have hex : ∃ j : Fin n, sliceSet μ S j ≠ sliceSet μ S' j := by
      by_contra hall
      push Not at hall
      apply hSS'
      ext v
      have hjk := hall (matchingVarEquiv μ v).1
      have hmem := Finset.ext_iff.mp hjk (matchingVarEquiv μ v).2
      simpa [sliceSet] using hmem
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Column-sum orthogonality: for every nonempty `μ`-good subset `S ≠ ∅`,
`∑_{x ∈ P̃^μ} Ψ_S^μ(x, y) = 0`. -/
theorem sum_psiMu_eq_zero_of_ne_empty {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n)
    {S : Finset (Fin (3 * n))} (hS : IsGoodFor μ S) (hne : S ≠ ∅) (y : Fin (3 * n) → ZMod q) :
    ∑ x : {x // x ∈ ptildeMuFinset r μ}, psiMu r μ S x y = 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hconst : ∀ x : {x // x ∈ ptildeMuFinset r μ},
      psiMu r μ ∅ x y = (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n) := fun x => by
    unfold psiMu piSet pi0
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hc_ne : (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n) ≠ 0 := by positivity
  have hgram := psiMu_gram_eq r μ hS (isGoodFor_empty μ) y y
  rw [ite_eq_right hne] at hgram
  simp_rw [hconst, ← Finset.sum_mul] at hgram
  exact (mul_eq_zero.mp hgram).resolve_right hc_ne

/-- `Δ_j`-reduction for `Ψ_S^μ` (`AB '23` Eq. 19): when `x j ≠ y j` and `j ∈ S`,
`Ψ_S^μ(x, y) = -Ψ_{S \ {j}}^μ(x, y)`. -/
theorem psiMu_eq_neg_erase_of_ne {n q : ℕ} [NeZero q] (r : TriRHS n q) (μ : Fin n × Fin n)
    {S : Finset (Fin (3 * n))} {j : Fin (3 * n)} (hj : j ∈ S)
    {x : {x // x ∈ ptildeMuFinset r μ}} {y : Fin (3 * n) → ZMod q} (hne : x.1 j ≠ y j) :
    psiMu r μ S x y = -psiMu r μ (S.erase j) x y := by
  unfold psiMu piSet
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun v => if v ∈ S.erase j then pi1 q (x.1 v) (y v)
      else pi0 q (x.1 v) (y v)) (Finset.mem_univ j)]
  have hrest :
      ∏ v ∈ Finset.univ.erase j, (if v ∈ S then pi1 q (x.1 v) (y v) else pi0 q (x.1 v) (y v)) =
      ∏ v ∈ Finset.univ.erase j,
        (if v ∈ S.erase j then pi1 q (x.1 v) (y v) else pi0 q (x.1 v) (y v)) :=
    Finset.prod_congr rfl fun v hv => by
      have hvne : v ≠ j := (Finset.mem_erase.mp hv).1
      simp [Finset.mem_erase, hvne]
  rw [hrest]
  simp only [hj, ↓reduceIte, Finset.notMem_erase, pi1_eq_neg_pi0_of_ne hne]
  ring

/-- Disjoint-union index type `P̃ = ⨆_μ P̃^μ` (`AB '23` §4.1). -/
abbrev Ptilde {n q : ℕ} [NeZero q] (r : TriRHS n q) : Type :=
  Σ μ : Fin n × Fin n, {x : Fin (3 * n) → ZMod q // x ∈ ptildeMuFinset r μ}

/-- Coefficient mask enforcing `α(μ, S) = 0` whenever `S` is not `μ`-good. -/
def goodCoeff {n : ℕ} (α : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ)
    (μ : Fin n × Fin n) (S : Finset (Fin (3 * n))) : ℝ :=
  if IsGoodFor μ S then α μ S else 0

/-- The proxy adversary matrix `G(α) : P̃ → Ñ → ℝ` (`AB '23` Eq. 20), vertically stacking
`G^μ(α) = ∑_S α(μ, S) Ψ_S^μ` over all `n^2` shifted matchings `μ`. -/
noncomputable def matG {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (α : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ)
    (p : Ptilde r) (y : Fin (3 * n) → ZMod q) : ℝ :=
  ∑ S : Finset (Fin (3 * n)), goodCoeff α p.1 S * psiMu r p.1 S p.2 y

/-- Linearity of `G(α)` in `α`. -/
theorem matG_add {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (α β : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ)
    (p : Ptilde r) (y : Fin (3 * n) → ZMod q) :
    matG r (fun μ S => α μ S + β μ S) p y = matG r α p y + matG r β p y := by
  unfold matG goodCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- Coordinate finite difference `∂_j α` (`AB '23` §4.2):
`∂_j α(μ, S) = α(μ, S) - α(μ, S ∪ {j})` if `j ∉ S`, and `0` if `j ∈ S` (respecting `goodCoeff`). -/
def partialAlpha {n : ℕ} (α : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ)
    (j : Fin (3 * n)) (μ : Fin n × Fin n) (S : Finset (Fin (3 * n))) : ℝ :=
  if j ∈ S then 0 else goodCoeff α μ S - goodCoeff α μ (insert j S)

/-- **Claim 12, Part 1 (`AB '23`, Pythagorean Spectral-Norm Bound):**
if `∑_μ (goodCoeff α μ S)^2 ≤ C^2` for every `S ⊆ Fin (3 * n)` (with `0 ≤ C`), then
`opNormQuad (matG r α) ≤ C`. -/
theorem opNormQuad_matG_le {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (α : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hα : ∀ S : Finset (Fin (3 * n)), ∑ μ : Fin n × Fin n, goodCoeff α μ S ^ 2 ≤ C ^ 2) :
    opNormQuad (matG r α) ≤ C := by
  refine opNormQuad_le_of_mulVec_sq hC fun w => ?_
  have hnorm_eq : ∑ p : Ptilde r, (∑ y, matG r α p y * w y) ^ 2 =
      ∑ S : Finset (Fin (3 * n)),
        (∑ μ : Fin n × Fin n, goodCoeff α μ S ^ 2) *
          (∑ y, ∑ y', w y * piSet q S y y' * w y') := by
    rw [Fintype.sum_sigma]
    have hmu : ∀ μ : Fin n × Fin n,
        ∑ x : {x // x ∈ ptildeMuFinset r μ}, (∑ y, matG r α ⟨μ, x⟩ y * w y) ^ 2 =
          ∑ S : Finset (Fin (3 * n)),
            goodCoeff α μ S ^ 2 * (∑ y, ∑ y', w y * piSet q S y y' * w y') := by
      intro μ
      have hexp : ∀ x : {x // x ∈ ptildeMuFinset r μ},
          (∑ y, matG r α ⟨μ, x⟩ y * w y) ^ 2 =
            ∑ S : Finset (Fin (3 * n)), ∑ S' : Finset (Fin (3 * n)),
              goodCoeff α μ S * goodCoeff α μ S' *
                ∑ y, ∑ y', w y * (psiMu r μ S x y * psiMu r μ S' x y') * w y' := fun x => by
        have hlin : ∑ y, matG r α ⟨μ, x⟩ y * w y =
            ∑ S : Finset (Fin (3 * n)), goodCoeff α μ S * ∑ y, psiMu r μ S x y * w y := by
          unfold matG
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hlin, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
        have hmul : (∑ y, psiMu r μ S x y * w y) * (∑ y', psiMu r μ S' x y' * w y') =
            ∑ y, ∑ y', w y * (psiMu r μ S x y * psiMu r μ S' x y') * w y' := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
        rw [← hmul]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ S' : Finset (Fin (3 * n)),
          ∑ x : {x // x ∈ ptildeMuFinset r μ},
              goodCoeff α μ S * goodCoeff α μ S' *
                ∑ y, ∑ y', w y * (psiMu r μ S x y * psiMu r μ S' x y') * w y' =
            if S = S' then
              goodCoeff α μ S ^ 2 * ∑ y, ∑ y', w y * piSet q S y y' * w y'
            else 0 := by
        intro S'
        rw [← Finset.mul_sum]
        by_cases hgood : IsGoodFor μ S ∧ IsGoodFor μ S'
        · have hswap : ∑ x : {x // x ∈ ptildeMuFinset r μ},
              ∑ y, ∑ y', w y * (psiMu r μ S x y * psiMu r μ S' x y') * w y' =
              ∑ y, ∑ y', w y *
                (∑ x : {x // x ∈ ptildeMuFinset r μ}, psiMu r μ S x y * psiMu r μ S' x y') *
                  w y' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hswap]
          simp_rw [psiMu_gram_eq r μ hgood.1 hgood.2]
          by_cases hSS' : S = S'
          · subst hSS'; simp [sq]
          · simp [hSS']
        · have hzero : goodCoeff α μ S * goodCoeff α μ S' = 0 := by
            unfold goodCoeff
            by_cases h1 : IsGoodFor μ S
            · have h2 : ¬ IsGoodFor μ S' := fun h => hgood ⟨h1, h⟩
              simp [h1, h2]
            · simp [h1]
          rw [hzero, zero_mul]
          by_cases hSS' : S = S'
          · subst hSS'
            have h1 : ¬ IsGoodFor μ S := fun h => hgood ⟨h, h⟩
            simp [goodCoeff, h1]
          · simp [hSS']
      simp_rw [hinner]
      simp
    simp_rw [hmu]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by rw [← Finset.sum_mul]
  rw [hnorm_eq]
  have ⟨hquad_nn, hparseval⟩ := piSet_quad_nonneg_and_parseval (n := n) (q := q) w
  calc ∑ S : Finset (Fin (3 * n)),
          (∑ μ : Fin n × Fin n, goodCoeff α μ S ^ 2) *
            (∑ y, ∑ y', w y * piSet q S y y' * w y')
      ≤ ∑ S : Finset (Fin (3 * n)),
          C ^ 2 * (∑ y, ∑ y', w y * piSet q S y y' * w y') :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hα S) (hquad_nn S)
    _ = C ^ 2 * ∑ S : Finset (Fin (3 * n)), ∑ y, ∑ y', w y * piSet q S y y' * w y' := by
        rw [← Finset.mul_sum]
    _ = C ^ 2 * ∑ y, w y ^ 2 := by rw [hparseval]

/-- **Claim 12, Part 2 (`AB '23`, `Δ_j`-Reduction):** whenever `p.2.1 j ≠ y j`,
`G(α)(p, y) = G(∂_j α)(p, y)`. -/
theorem matG_delta_eq_partialAlpha {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (α : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ) (j : Fin (3 * n))
    (p : Ptilde r) (y : Fin (3 * n) → ZMod q) (hne : p.2.1 j ≠ y j) :
    matG r α p y = matG r (partialAlpha α j) p y := by
  let S0 : Finset (Finset (Fin (3 * n))) := Finset.univ.filter fun S => j ∉ S
  let S1 : Finset (Finset (Fin (3 * n))) := Finset.univ.filter fun S => j ∈ S
  have hsplit : ∀ f : Finset (Fin (3 * n)) → ℝ,
      ∑ S : Finset (Fin (3 * n)), f S = (∑ S ∈ S0, f S) + (∑ S ∈ S1, f S) := fun f => by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => j ∈ S) f).symm
  have hbij : ∑ S ∈ S1, goodCoeff α p.1 S * psiMu r p.1 S p.2 y =
      ∑ S ∈ S0, -(goodCoeff α p.1 (insert j S) * psiMu r p.1 S p.2 y) := by
    refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro S hS
      have hj : j ∉ S := (Finset.mem_filter.mp hS).2
      exact ⟨insert j S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j S⟩,
        Finset.erase_insert hj⟩
    · intro S hS
      have hj : j ∈ S := (Finset.mem_filter.mp hS).2
      rw [psiMu_eq_neg_erase_of_ne r p.1 hj hne, Finset.insert_erase hj]
      ring
  unfold matG
  rw [hsplit (fun S => goodCoeff α p.1 S * psiMu r p.1 S p.2 y),
    hsplit (fun S => goodCoeff (partialAlpha α j) p.1 S * psiMu r p.1 S p.2 y), hbij]
  have hzero1 : ∑ S ∈ S1, goodCoeff (partialAlpha α j) p.1 S * psiMu r p.1 S p.2 y = 0 :=
    Finset.sum_eq_zero fun S hS => by
      have hj : j ∈ S := (Finset.mem_filter.mp hS).2
      simp [goodCoeff, partialAlpha, hj]
  rw [hzero1, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hj : j ∉ S := (Finset.mem_filter.mp hS).2
  unfold goodCoeff partialAlpha
  by_cases hg : IsGoodFor p.1 S
  · simp only [hj, ↓reduceIte, hg, goodCoeff]
    ring
  · have hg' : ¬ IsGoodFor p.1 (insert j S) := fun h =>
      hg (isGoodFor_subset h (Finset.subset_insert j S))
    simp [hg, hg']

end RealGramIsometry

end PNP.AB23TripartiteShiftFourierIsometryCore
