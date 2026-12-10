/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.COSS24ExpanderCodeEasyDeepFlipCore
import PNP.COSS24DeterministicDecodeCore
import PNP.COSS24RandDecodeAndVerifierCore
import PNP.BMRS02BipartiteExpanderStorageCore

/-!
# COSS '24 Sharp Threshold Impossibility (`δ d0 ≤ 1`, `Proposition 4 / 8 / 29`) & `∃ G ∀ C₀` Refutation

This module formalizes `Section 5` (`Proposition 4`, `Proposition 8`, and `Proposition 29`) of
Kuan Cheng, Minghui Ouyang, Chong Shangguan, and Yuanting Shen, *When Can an Expander Code Correct
`Ω(n)` Errors in `O(n)` Time?*, *APPROX/RANDOM 2024*, LIPIcs Vol. 317, pp. 61:1–61:23
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.61`; full version `arXiv:2312.16087v2`,
`https://doi.org/10.48550/arXiv.2312.16087`; *IEEE Trans. Inf. Theory*, Oct 2025,
`https://doi.org/10.1109/tit.2025.3586842`), with zero external black-box axioms:

1. **Inline `Proposition 8` (`Section 1` — `exists_simple_3_4_expander` & `c₁ = 12` specialization):**
   - Proves elementary finite AM–GM in `ℕ` (`k^k * ∏ a_i ≤ (∑ a_i)^k`), exact permutation
     subset-image counting (`|{σ ∈ S_N | σ(S) ⊆ B}| = |B|^{\underline{|S|}} (N - |S|)!`), and
     the hypergeometric-to-power inequality `b^{\underline{s}} N^s ≤ b^s N^{\underline{s}}`.
   - Builds the simple `c₁`-layer uniform `d`-block partition graph `layerPartitionGraph` (every
     configuration `π : Fin c₁ → Perm (Fin (d * M₁))` is deterministically simple with zero parallel
     edges and exact degree `c₁` on singletons!) and combines our AM–GM + hypergeometric bounds
     with `PNP.BMRS02BipartiteExpanderStorageCore.choose_mul_pow_le_three_pow` to prove that for
     every `c₁ ≥ 12`, `d ≥ 2`, `M₁ ≥ 1`, there exists a simple
     `(c₁, d, 1 / (3 ^ (c₁ + 1) * d ^ 2), 3 / 4)`-bipartite expander!
2. **Repaired `Proposition 4` / `Proposition 29` (`Section 2`):**
   - Constructs the port-permuted three-block glued graph `sharpExpanderGraph` (`R₁ ⊔ R₂ ⊔ R₃`),
     aligning the `L₂` ports of `R₂` to `supp(w*)` of a minimum-weight codeword `w* ∈ C₀` and
     handling **both** `d > d0` and `d = d0` cleanly (`[COSS24-E4, E5]`).
   - Proves `coSS24_prop4_prop29_repaired` (`∀ C₀ ∃ G`, universal for all `d ≥ d0 ≥ 2` at
     `c = 12 * d`), `coSS24_prop4_prop29_c13` (exact `c = 13` specialization whenever `d ∣ 13 * d0`),
     and `coSS24_prop4_c13_divisibility_obstruction` (showing why `c = 13` fails arithmetic
     existence at `d = 4, d0 = 2, n ≡ 2 (mod 4)`).
3. **Standalone `exists_G_forall_C0_refutation` (`Section 3`):**
   - Refutes `COSS '24` Section 5's WLOG claim (`∃ G ∀ C₀`) at `d = 4, d0 = 2`: for Section 5's
     fixed last-2-port `R₂` single-block expander `G`, the valid `[4, 1, 2]` binary linear inner
     code `C₀ = {0000, 1100}` satisfies `∀ y ∈ T(G, C₀), y ≠ 0 → 3 ≤ hammingWeight y`
     (`d(T(G, C₀)) ≥ 3 > 2 = d0`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.COSS24ThresholdSharpnessTheorem

open scoped BigOperators
open Finset
open PNP.COSS24ExpanderCodeEasyDeepFlipCore
open PNP.COSS24DeterministicDecodeCore
open PNP.COSS24RandDecodeAndVerifierCore

/-! ## Section 1: Pure-`ℕ` AM–GM, Permutation Counting, & Inline `Proposition 8` (`0` Black-Boxes) -/

section InlineProposition8

/-- Elementary 2-variable AM–GM in `ℕ`: `4 * x * y ≤ (x + y) ^ 2`. -/
private theorem four_mul_le_add_sq (x y : Nat) : 4 * x * y ≤ (x + y) ^ 2 := by
  have h : (4 : Int) * (x : Int) * (y : Int) ≤ ((x : Int) + (y : Int)) ^ 2 := by
    nlinarith [sq_nonneg ((x : Int) - (y : Int))]
  exact_mod_cast h

/-- Power-of-two case of finite AM–GM in `ℕ`:
`(2 ^ p) ^ (2 ^ p) * ∏ i, a i ≤ (∑ i, a i) ^ (2 ^ p)`. -/
private theorem amgm_two_pow :
    ∀ (p : Nat) (a : Fin (2 ^ p) → Nat),
      (2 ^ p) ^ (2 ^ p) * ∏ i : Fin (2 ^ p), a i ≤ (∑ i : Fin (2 ^ p), a i) ^ (2 ^ p)
  | 0, a => by simp
  | p + 1, a => by
      have hpow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ, Nat.mul_two]
      let e : Fin (2 ^ p + 2 ^ p) ≃ Fin (2 ^ (p + 1)) := finCongr hpow.symm
      let a1 : Fin (2 ^ p) → Nat := fun i => a (e (Fin.castAdd (2 ^ p) i))
      let a2 : Fin (2 ^ p) → Nat := fun i => a (e (Fin.natAdd (2 ^ p) i))
      have hsum : ∑ i : Fin (2 ^ (p + 1)), a i =
          (∑ i : Fin (2 ^ p), a1 i) + (∑ i : Fin (2 ^ p), a2 i) := by
        rw [← Equiv.sum_comp e a, Fin.sum_univ_add]
      have hprod : ∏ i : Fin (2 ^ (p + 1)), a i =
          (∏ i : Fin (2 ^ p), a1 i) * (∏ i : Fin (2 ^ p), a2 i) := by
        rw [← Equiv.prod_comp e a, Fin.prod_univ_add]
      rw [hsum, hprod]
      set S1 := ∑ i : Fin (2 ^ p), a1 i
      set S2 := ∑ i : Fin (2 ^ p), a2 i
      set P1 := ∏ i : Fin (2 ^ p), a1 i
      set P2 := ∏ i : Fin (2 ^ p), a2 i
      have ih1 := amgm_two_pow p a1
      have ih2 := amgm_two_pow p a2
      have h2 := four_mul_le_add_sq S1 S2
      have h2pow : (4 * S1 * S2) ^ (2 ^ p) ≤ ((S1 + S2) ^ 2) ^ (2 ^ p) :=
        Nat.pow_le_pow_left h2 (2 ^ p)
      have hmul_ih :
          ((2 ^ p) ^ (2 ^ p) * P1) * ((2 ^ p) ^ (2 ^ p) * P2) ≤ S1 ^ (2 ^ p) * S2 ^ (2 ^ p) :=
        Nat.mul_le_mul ih1 ih2
      have hstep := Nat.mul_le_mul_left (4 ^ (2 ^ p)) hmul_ih
      have hlhs :
          4 ^ (2 ^ p) * (((2 ^ p) ^ (2 ^ p) * P1) * ((2 ^ p) ^ (2 ^ p) * P2)) =
            (2 ^ (p + 1)) ^ (2 ^ (p + 1)) * (P1 * P2) := by
        have h4 : 4 ^ (2 ^ p) = 2 ^ (2 ^ (p + 1)) := by
          have : (4 : Nat) = 2 ^ 2 := by decide
          rw [this, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
        have hbase : (2 ^ (p + 1)) ^ (2 ^ (p + 1)) =
            2 ^ (2 ^ (p + 1)) * ((2 ^ p) ^ (2 ^ p) * (2 ^ p) ^ (2 ^ p)) := by
          have h1 : (2 ^ (p + 1)) ^ (2 ^ (p + 1)) = (2 ^ p * 2) ^ (2 ^ (p + 1)) := by rw [Nat.pow_succ]
          rw [h1, Nat.mul_pow, ← Nat.pow_add, ← hpow, Nat.mul_comm]
        rw [h4, hbase]
        ring
      have hmid :
          4 ^ (2 ^ p) * (S1 ^ (2 ^ p) * S2 ^ (2 ^ p)) = (4 * S1 * S2) ^ (2 ^ p) := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]
      have hrhs : ((S1 + S2) ^ 2) ^ (2 ^ p) = (S1 + S2) ^ (2 ^ (p + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hlhs, hmid] at hstep
      rw [hrhs] at h2pow
      exact le_trans hstep h2pow

/-- Cauchy backward induction step for finite AM–GM in `ℕ`: `(k + 1)` implies `k` (`k ≥ 1`). -/
private theorem amgm_pred {k : Nat} (hk : 1 ≤ k)
    (hnext : ∀ b : Fin (k + 1) → Nat,
      (k + 1) ^ (k + 1) * ∏ j : Fin (k + 1), b j ≤ (∑ j : Fin (k + 1), b j) ^ (k + 1)) :
    ∀ a : Fin k → Nat, k ^ k * ∏ i : Fin k, a i ≤ (∑ i : Fin k, a i) ^ k := by
  intro a
  set S := ∑ i : Fin k, a i
  by_cases hS : S = 0
  · have ha0 : a ⟨0, hk⟩ = 0 := by
      have hle : a ⟨0, hk⟩ ≤ ∑ i : Fin k, a i :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hp0 : ∏ i : Fin k, a i = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) ha0
    rw [hp0, Nat.mul_zero]
    exact Nat.zero_le _
  · have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
    let b : Fin (k + 1) → Nat := Fin.snoc (fun i : Fin k => k * a i) S
    have hb_sum : ∑ j : Fin (k + 1), b j = (k + 1) * S := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin k, b i.castSucc = k * a i := fun i => Fin.snoc_castSucc _ _ i
      have hlast : b (Fin.last k) = S := Fin.snoc_last _ _
      simp only [hcast, hlast, ← Finset.mul_sum]
      ring
    have hb_prod : ∏ j : Fin (k + 1), b j = k ^ k * (∏ i : Fin k, a i) * S := by
      rw [Fin.prod_univ_castSucc]
      have hcast : ∀ i : Fin k, b i.castSucc = k * a i := fun i => Fin.snoc_castSucc _ _ i
      have hlast : b (Fin.last k) = S := Fin.snoc_last _ _
      simp only [hcast, hlast, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hbound := hnext b
    rw [hb_sum, hb_prod] at hbound
    have hrhs : ((k + 1) * S) ^ (k + 1) = (k + 1) ^ (k + 1) * S * S ^ k := by
      rw [Nat.mul_pow, Nat.pow_succ]
      ring
    have hlhs : (k + 1) ^ (k + 1) * (k ^ k * (∏ i : Fin k, a i) * S) =
        (k + 1) ^ (k + 1) * S * (k ^ k * ∏ i : Fin k, a i) := by ring
    rw [hlhs, hrhs] at hbound
    have hpos : 0 < (k + 1) ^ (k + 1) * S := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos k)) hS_pos
    exact Nat.le_of_mul_le_mul_left hbound hpos

/-- **Finite AM–GM Inequality in `ℕ` (`pow_mul_prod_le_sum_pow`):**
For every `k ≥ 1` and `a : Fin k → Nat`, `k ^ k * ∏ i, a i ≤ (∑ i, a i) ^ k`. -/
theorem pow_mul_prod_le_sum_pow {k : Nat} (hk : 1 ≤ k) (a : Fin k → Nat) :
    k ^ k * ∏ i : Fin k, a i ≤ (∑ i : Fin k, a i) ^ k := by
  have hdesc : ∀ (d p m : Nat), 1 ≤ m → m + d = 2 ^ p →
      ∀ f : Fin m → Nat, m ^ m * ∏ i : Fin m, f i ≤ (∑ i : Fin m, f i) ^ m := by
    intro d
    induction d with
    | zero =>
        intro p m _ hm
        have heq : m = 2 ^ p := by omega
        subst heq
        exact amgm_two_pow p
    | succ d ih =>
        intro p m hm hsum
        exact amgm_pred hm (ih p (m + 1) (by omega) (by omega))
  have hlt : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self (n := k))
  exact hdesc (2 ^ k - k) k k hk (Nat.add_sub_of_le hlt) a

/-- Exact count of permutations in `S_N` agreeing with a given injection `f : ↥S ↪ Fin N` on `S`:
`|{σ : Perm (Fin N) | ∀ x ∈ S, σ x = f x}| = (N - |S|)!`. -/
theorem card_perm_extend {N : Nat} (S : Finset (Fin N)) :
    ∀ (f : ↥S ↪ Fin N),
      ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ => ∀ x : ↥S, σ x.1 = f x)).card =
        (N - S.card).factorial := by
  induction S using Finset.induction_on with
  | empty =>
      intro f
      have hall : (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
          (fun σ => ∀ x : ↥(∅ : Finset (Fin N)), σ x.1 = f x) = Finset.univ := by
        ext σ; simp
      rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_empty, Nat.sub_zero]
  | @insert a S ha ih =>
      intro f
      let fS : ↥S ↪ Fin N :=
        ⟨fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
         fun x₁ x₂ h => Subtype.ext (congrArg (Subtype.val : ↥(insert a S) → Fin N) (f.injective h))⟩
      let imgS : Finset (Fin N) := S.attach.image fS
      have himg_card : imgS.card = S.card := by
        dsimp only [imgS]
        rw [Finset.card_image_of_injective _ fS.injective, Finset.card_attach]
      let R : Finset (Fin N) := Finset.univ \ imgS
      have hR_card : R.card = N - S.card := by
        dsimp only [R]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
      let F : Fin N → Finset (Equiv.Perm (Fin N)) := fun b =>
        Finset.univ.filter (fun σ => (∀ x : ↥S, σ x.1 = fS x) ∧ σ a = b)
      have hfa_mem : f ⟨a, Finset.mem_insert_self a S⟩ ∈ R := by
        simp only [R, imgS, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_attach,
          true_and, not_exists]
        intro x hx
        have hsub := f.injective hx
        have : x.1 = a := congrArg Subtype.val hsub
        exact ha (this ▸ x.2)
      have hF_eq_const : ∀ b ∈ R, (F b).card = (F (f ⟨a, Finset.mem_insert_self a S⟩)).card := by
        intro b hb
        set b0 := f ⟨a, Finset.mem_insert_self a S⟩
        have hb_not : b ∉ imgS := (Finset.mem_sdiff.mp hb).2
        have hb0_not : b0 ∉ imgS := (Finset.mem_sdiff.mp hfa_mem).2
        refine Finset.card_bij (fun σ _ => Equiv.swap b b0 * σ) ?_ ?_ ?_
        · intro σ hσ
          rcases (Finset.mem_filter.mp hσ).2 with ⟨hS, ha_eq⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro x
            change Equiv.swap b b0 (σ x.1) = fS x
            rw [hS x]
            have hne1 : fS x ≠ b := fun heq =>
              hb_not (heq ▸ Finset.mem_image_of_mem fS (Finset.mem_attach S x))
            have hne2 : fS x ≠ b0 := fun heq =>
              hb0_not (heq ▸ Finset.mem_image_of_mem fS (Finset.mem_attach S x))
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · change Equiv.swap b b0 (σ a) = b0
            rw [ha_eq, Equiv.swap_apply_left]
        · intro σ₁ _ σ₂ _ heq
          exact mul_left_cancel heq
        · intro τ hτ
          rcases (Finset.mem_filter.mp hτ).2 with ⟨hS, ha_eq⟩
          refine ⟨Equiv.swap b b0 * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro x
            change Equiv.swap b b0 (τ x.1) = fS x
            rw [hS x]
            have hne1 : fS x ≠ b := fun heq =>
              hb_not (heq ▸ Finset.mem_image_of_mem fS (Finset.mem_attach S x))
            have hne2 : fS x ≠ b0 := fun heq =>
              hb0_not (heq ▸ Finset.mem_image_of_mem fS (Finset.mem_attach S x))
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · change Equiv.swap b b0 (τ a) = b
            rw [ha_eq, Equiv.swap_apply_right]
          · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hunion :
          (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ => ∀ x : ↥S, σ x.1 = fS x) =
            R.biUnion F := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, F]
        constructor
        · intro hS
          refine ⟨σ a, ?_, hS, rfl⟩
          simp only [R, imgS, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
            Finset.mem_attach, true_and, not_exists]
          intro x hx
          have h1 : σ x.1 = σ a := (hS x).trans hx
          exact ha ((σ.injective h1) ▸ x.2)
        · rintro ⟨_, _, hS, _⟩
          exact hS
      have hdisj : (R : Set (Fin N)).PairwiseDisjoint F := by
        intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
      have hsum_eq :
          (N - S.card).factorial = (N - S.card) * (F (f ⟨a, Finset.mem_insert_self a S⟩)).card := by
        rw [← ih fS, hunion, Finset.card_biUnion hdisj]
        calc
          ∑ b ∈ R, (F b).card
            = ∑ _b ∈ R, (F (f ⟨a, Finset.mem_insert_self a S⟩)).card :=
                Finset.sum_congr rfl hF_eq_const
          _ = R.card * (F (f ⟨a, Finset.mem_insert_self a S⟩)).card := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = (N - S.card) * (F (f ⟨a, Finset.mem_insert_self a S⟩)).card := by rw [hR_card]
      have hS_lt_N : S.card < N := by
        have h1 : (insert a S).card ≤ N := by
          calc (insert a S).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
            _ = N := by simp
        rw [Finset.card_insert_of_notMem ha] at h1
        omega
      have hfact_step : (N - S.card).factorial = (N - S.card) * (N - (insert a S).card).factorial := by
        rw [Finset.card_insert_of_notMem ha]
        have hsub : N - S.card = (N - (S.card + 1)) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      have hF_eq_target :
          (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ => ∀ x : ↥(insert a S), σ x.1 = f x) =
            F (f ⟨a, Finset.mem_insert_self a S⟩) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, fS]
        constructor
        · intro hall
          exact ⟨fun x => hall ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
            hall ⟨a, Finset.mem_insert_self a S⟩⟩
        · rintro ⟨hS, ha_eq⟩ ⟨v, hv⟩
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact ha_eq
          · exact hS ⟨v, hvS⟩
      rw [hF_eq_target]
      rw [hfact_step] at hsum_eq
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < N - S.card) hsum_eq).symm

/-- Exact count of permutations `σ ∈ S_N` mapping `S` into `B`:
`|{σ : Perm (Fin N) | S.image (⇑σ) ⊆ B}| = |B|^{\underline{|S|}} * (N - |S|)!`. -/
theorem card_perm_maps_subset_into {N : Nat} (S B : Finset (Fin N)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
      (fun σ : Equiv.Perm (Fin N) => S.image (fun x => σ x) ⊆ B)).card =
      B.card.descFactorial S.card * (N - S.card).factorial := by
  let fiber : (↥S ↪ ↥B) → Finset (Equiv.Perm (Fin N)) := fun e =>
    Finset.univ.filter (fun σ => ∀ x : ↥S, σ x.1 = (e x).1)
  have hunion :
      (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ : Equiv.Perm (Fin N) => S.image (fun x => σ x) ⊆ B) =
        (Finset.univ : Finset (↥S ↪ ↥B)).biUnion fiber := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    constructor
    · intro hsub
      let e : ↥S ↪ ↥B :=
        ⟨fun x => ⟨σ x.1, hsub (Finset.mem_image_of_mem σ x.2)⟩,
         fun x₁ x₂ h => Subtype.ext (σ.injective (congrArg Subtype.val h))⟩
      exact ⟨e, fun _ => rfl⟩
    · rintro ⟨e, he⟩ y hy
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rw [he ⟨v, hv⟩]
      exact (e ⟨v, hv⟩).2
  have hdisj : ((Finset.univ : Finset (↥S ↪ ↥B)) : Set (↥S ↪ ↥B)).PairwiseDisjoint fiber := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    apply hne
    apply DFunLike.ext; intro x; apply Subtype.ext
    exact ((Finset.mem_filter.mp h1).2 x).symm.trans ((Finset.mem_filter.mp h2).2 x)
  rw [hunion, Finset.card_biUnion hdisj]
  have hcard_each : ∀ e : ↥S ↪ ↥B, (fiber e).card = (N - S.card).factorial := by
    intro e
    exact card_perm_extend S (e.trans (Function.Embedding.subtype _))
  calc
    ∑ e ∈ (Finset.univ : Finset (↥S ↪ ↥B)), (fiber e).card
      = ∑ _e ∈ (Finset.univ : Finset (↥S ↪ ↥B)), (N - S.card).factorial :=
          Finset.sum_congr rfl fun e _ => hcard_each e
    _ = Fintype.card (↥S ↪ ↥B) * (N - S.card).factorial := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = B.card.descFactorial S.card * (N - S.card).factorial := by
          rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

/-- Hypergeometric-to-power inequality in `ℕ`: for `b ≤ N`,
`b.descFactorial s * N ^ s ≤ b ^ s * N.descFactorial s`. -/
theorem descFactorial_mul_pow_le {b N : Nat} (hbN : b ≤ N) :
    ∀ s : Nat, b.descFactorial s * N ^ s ≤ b ^ s * N.descFactorial s
  | 0 => by simp
  | s + 1 => by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
      by_cases hs : b < s
      · have h0 : b - s = 0 := Nat.sub_eq_zero_of_le (le_of_lt hs)
        rw [h0, Nat.zero_mul, Nat.zero_mul]
        exact Nat.zero_le _
      · have hsb : s ≤ b := not_lt.mp hs
        have hstep : (b - s) * N ≤ b * (N - s) := by
          have h : ((b : Int) - (s : Int)) * (N : Int) ≤ (b : Int) * ((N : Int) - (s : Int)) := by
            nlinarith
          have hsN : s ≤ N := le_trans hsb hbN
          zify [hsb, hsN]
          exact h
        have ih := descFactorial_mul_pow_le hbN s
        calc
          (b - s) * b.descFactorial s * (N ^ s * N)
            = (b.descFactorial s * N ^ s) * ((b - s) * N) := by ring
          _ ≤ (b ^ s * N.descFactorial s) * (b * (N - s)) := Nat.mul_le_mul ih hstep
          _ = b ^ s * b * ((N - s) * N.descFactorial s) := by ring

/-- Consequence for permutation subset-image counts: for `S, B : Finset (Fin N)`,
`|{σ ∈ S_N | σ(S) ⊆ B}| * N ^ |S| ≤ |B| ^ |S| * N!`. -/
theorem card_perm_maps_subset_mul_pow_le {N : Nat} (S B : Finset (Fin N)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
      (fun σ : Equiv.Perm (Fin N) => S.image (fun x => σ x) ⊆ B)).card * N ^ S.card ≤
      B.card ^ S.card * N.factorial := by
  rw [card_perm_maps_subset_into S B]
  have hbN : B.card ≤ N := by
    calc B.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  have hSN : S.card ≤ N := by
    calc S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  have hhyp := descFactorial_mul_pow_le hbN S.card
  have hfact := Nat.factorial_mul_descFactorial hSN
  calc
    B.card.descFactorial S.card * (N - S.card).factorial * N ^ S.card
      = (B.card.descFactorial S.card * N ^ S.card) * (N - S.card).factorial := by ring
    _ ≤ (B.card ^ S.card * N.descFactorial S.card) * (N - S.card).factorial :=
        Nat.mul_le_mul_right _ hhyp
    _ = B.card ^ S.card * ((N - S.card).factorial * N.descFactorial S.card) := by ring
    _ = B.card ^ S.card * N.factorial := by rw [hfact]

/-- Right-multiplication Euclidean division helper: `(a * m + b) / m = a` for `b < m`. -/
private theorem mul_right_add_div {a b m : Nat} (hm : 0 < m) (hb : b < m) :
    (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Right-multiplication Euclidean remainder helper: `(a * m + b) % m = b` for `b < m`. -/
private theorem mul_right_add_mod {a b m : Nat} (hb : b < m) :
    (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Simple `c₁`-layer uniform `d`-block partition graph on `N₁ = d * M₁` left vertices and
`c₁ * M₁` right vertices: for every configuration `π : Fin c₁ → Perm (Fin (d * M₁))`, layer `ℓ`
groups `(π ℓ)⁻¹(b * d + j)` (`j : Fin d`) into check `ℓ * M₁ + b`. Every configuration is
**deterministically simple** (zero parallel edges)! -/
def layerPartitionGraph (c₁ d M₁ : Nat) (hd : 0 < d) (hM₁ : 0 < M₁)
    (π : Fin c₁ → Equiv.Perm (Fin (d * M₁))) :
    RegBipartiteGraph (d * M₁) (c₁ * M₁) c₁ d where
  varNbr v ℓ :=
    ⟨ℓ.val * M₁ + (π ℓ v).val / d, by
      have hq : (π ℓ v).val / d < M₁ := Nat.div_lt_of_lt_mul (π ℓ v).isLt
      have h1 : (ℓ.val + 1) * M₁ ≤ c₁ * M₁ := Nat.mul_le_mul_right M₁ ℓ.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩
  varNbr_inj v ℓ₁ ℓ₂ heq := by
    have hval : ℓ₁.val * M₁ + (π ℓ₁ v).val / d = ℓ₂.val * M₁ + (π ℓ₂ v).val / d :=
      congrArg Fin.val heq
    have hq1 : (π ℓ₁ v).val / d < M₁ := Nat.div_lt_of_lt_mul (π ℓ₁ v).isLt
    have hq2 : (π ℓ₂ v).val / d < M₁ := Nat.div_lt_of_lt_mul (π ℓ₂ v).isLt
    have hdiv : (ℓ₁.val * M₁ + (π ℓ₁ v).val / d) / M₁ = (ℓ₂.val * M₁ + (π ℓ₂ v).val / d) / M₁ :=
      congrArg (· / M₁) hval
    rw [mul_right_add_div hM₁ hq1, mul_right_add_div hM₁ hq2] at hdiv
    exact Fin.ext hdiv
  checkNbr u j :=
    let ℓ : Fin c₁ := ⟨u.val / M₁, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm c₁ M₁))⟩
    (π ℓ).symm ⟨(u.val % M₁) * d + j.val, by
      have hm : u.val % M₁ < M₁ := Nat.mod_lt u.val hM₁
      have h1 : (u.val % M₁ + 1) * d ≤ M₁ * d := Nat.mul_le_mul_right d hm
      rw [Nat.add_mul, Nat.one_mul] at h1
      have hcomm : M₁ * d = d * M₁ := Nat.mul_comm M₁ d
      omega⟩
  checkNbr_inj u j₁ j₂ heq := by
    dsimp only at heq
    have hfin :=
      (π ⟨u.val / M₁,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm c₁ M₁))⟩).symm.injective heq
    have hval : (u.val % M₁) * d + j₁.val = (u.val % M₁) * d + j₂.val := congrArg Fin.val hfin
    exact Fin.ext (by omega)
  adj_iff v u := by
    constructor
    · rintro ⟨j, hj⟩
      dsimp only at hj
      let ℓ : Fin c₁ := ⟨u.val / M₁, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm c₁ M₁))⟩
      refine ⟨ℓ, Fin.ext ?_⟩
      have hpi : π ℓ v = ⟨(u.val % M₁) * d + j.val, by
          have hm : u.val % M₁ < M₁ := Nat.mod_lt u.val hM₁
          have h1 : (u.val % M₁ + 1) * d ≤ M₁ * d := Nat.mul_le_mul_right d hm
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : M₁ * d = d * M₁ := Nat.mul_comm M₁ d
          omega⟩ := by
        rw [← hj]
        exact (π ℓ).apply_symm_apply _
      have hval : (π ℓ v).val = (u.val % M₁) * d + j.val := congrArg Fin.val hpi
      have hdiv : (π ℓ v).val / d = u.val % M₁ := by
        rw [hval, mul_right_add_div hd j.isLt]
      change (u.val / M₁) * M₁ + (π ℓ v).val / d = u.val
      rw [hdiv, Nat.mul_comm]
      exact Nat.div_add_mod u.val M₁
    · rintro ⟨ℓ, hℓ⟩
      have hval : ℓ.val * M₁ + (π ℓ v).val / d = u.val := congrArg Fin.val hℓ
      have hq : (π ℓ v).val / d < M₁ := Nat.div_lt_of_lt_mul (π ℓ v).isLt
      have hu_div : u.val / M₁ = ℓ.val := by
        rw [← hval, mul_right_add_div hM₁ hq]
      have hu_mod : u.val % M₁ = (π ℓ v).val / d := by
        rw [← hval, mul_right_add_mod hq]
      refine ⟨⟨(π ℓ v).val % d, Nat.mod_lt _ hd⟩, ?_⟩
      dsimp only
      have hℓeq : (⟨u.val / M₁, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm c₁ M₁))⟩ : Fin c₁) = ℓ :=
        Fin.ext hu_div
      rw [hℓeq]
      have harg : (⟨(u.val % M₁) * d + (π ℓ v).val % d, by
          have hm : u.val % M₁ < M₁ := Nat.mod_lt u.val hM₁
          have h1 : (u.val % M₁ + 1) * d ≤ M₁ * d := Nat.mul_le_mul_right d hm
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : M₁ * d = d * M₁ := Nat.mul_comm M₁ d
          have hmod : (π ℓ v).val % d < d := Nat.mod_lt _ hd
          omega⟩ : Fin (d * M₁)) = π ℓ v := by
        apply Fin.ext
        change (u.val % M₁) * d + (π ℓ v).val % d = (π ℓ v).val
        rw [hu_mod, Nat.mul_comm]
        exact Nat.div_add_mod (π ℓ v).val d
      rw [harg]
      exact (π ℓ).symm_apply_apply v

/-- Deterministic singleton expansion of `layerPartitionGraph`: every singleton `{v}` has exact
neighborhood size `c₁`. -/
theorem layerPartitionGraph_card_nbrs_singleton {c₁ d M₁ : Nat} (hd : 0 < d) (hM₁ : 0 < M₁)
    (π : Fin c₁ → Equiv.Perm (Fin (d * M₁))) (v : Fin (d * M₁)) :
    ((layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs {v}).card = c₁ := by
  let G := layerPartitionGraph c₁ d M₁ hd hM₁ π
  have heq : G.nbrs {v} = Finset.univ.image (G.varNbr v) := by
    ext u
    rw [G.mem_nbrs_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hj⟩
      rw [Finset.mem_singleton] at hj
      obtain ⟨ℓ, hℓ⟩ := (G.adj_iff v u).mp ⟨j, hj⟩
      exact ⟨ℓ, Finset.mem_univ _, hℓ⟩
    · rintro ⟨ℓ, _, hℓ⟩
      obtain ⟨j, hj⟩ := (G.adj_iff v u).mpr ⟨ℓ, hℓ⟩
      exact ⟨j, by rw [hj]; exact Finset.mem_singleton_self v⟩
  rw [heq, Finset.card_image_of_injective _ (G.varNbr_inj v), Finset.card_univ, Fintype.card_fin]

/-- Exact fixed-`(S, T)` configuration-count bound via hypergeometric counting + pure-`ℕ` AM–GM:
`|{π | N_π(S) ⊆ T}| * (c₁ * M₁) ^ (c₁ * |S|) ≤ |T| ^ (c₁ * |S|) * ((d * M₁)!) ^ c₁`. -/
theorem layerPartitionGraph_fixed_subset_count {c₁ d M₁ : Nat} (hc₁ : 1 ≤ c₁) (hd : 0 < d) (hM₁ : 0 < M₁)
    (S : Finset (Fin (d * M₁))) (T : Finset (Fin (c₁ * M₁))) :
    ((Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin (d * M₁)))).filter
      (fun π => (layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs S ⊆ T)).card *
        (c₁ * M₁) ^ (c₁ * S.card) ≤
      T.card ^ (c₁ * S.card) * ((d * M₁).factorial) ^ c₁ := by
  let N₁ := d * M₁
  let Tslice : Fin c₁ → Finset (Fin M₁) := fun ℓ =>
    Finset.univ.filter (fun b : Fin M₁ =>
      (⟨ℓ.val * M₁ + b.val, by
        have h1 : (ℓ.val + 1) * M₁ ≤ c₁ * M₁ := Nat.mul_le_mul_right M₁ ℓ.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (c₁ * M₁)) ∈ T)
  let Bslice : Fin c₁ → Finset (Fin N₁) := fun ℓ =>
    Finset.univ.filter (fun x : Fin N₁ =>
      (⟨x.val / d, Nat.div_lt_of_lt_mul x.isLt⟩ : Fin M₁) ∈ Tslice ℓ)
  have hT_sum : ∑ ℓ : Fin c₁, (Tslice ℓ).card = T.card := by
    let fiber : Fin c₁ → Finset (Fin (c₁ * M₁)) := fun ℓ =>
      T.filter (fun u => u.val / M₁ = ℓ.val)
    have hunion : T = Finset.univ.biUnion fiber := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      constructor
      · intro hu
        exact ⟨⟨u.val / M₁, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm c₁ M₁))⟩, hu, rfl⟩
      · rintro ⟨_, hu, _⟩; exact hu
    have hdisj : ((Finset.univ : Finset (Fin c₁)) : Set (Fin c₁)).PairwiseDisjoint fiber := by
      intro ℓ₁ _ ℓ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact hne (Fin.ext (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2))
    have hcard_each : ∀ ℓ : Fin c₁, (Tslice ℓ).card = (fiber ℓ).card := by
      intro ℓ
      refine Finset.card_bij
        (fun b _ => ⟨ℓ.val * M₁ + b.val, by
          have h1 : (ℓ.val + 1) * M₁ ≤ c₁ * M₁ := Nat.mul_le_mul_right M₁ ℓ.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
        ?_ ?_ ?_
      · intro b hb
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, ?_⟩
        dsimp only
        rw [mul_right_add_div hM₁ b.isLt]
      · intro b₁ _ b₂ _ heq
        have hval : ℓ.val * M₁ + b₁.val = ℓ.val * M₁ + b₂.val := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huT, hdiv⟩
        refine ⟨⟨u.val % M₁, Nat.mod_lt _ hM₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have heq : (⟨ℓ.val * M₁ + u.val % M₁, by
              have h1 : (ℓ.val + 1) * M₁ ≤ c₁ * M₁ := Nat.mul_le_mul_right M₁ ℓ.isLt
              have hm : u.val % M₁ < M₁ := Nat.mod_lt _ hM₁
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (c₁ * M₁)) = u := by
            apply Fin.ext
            change ℓ.val * M₁ + u.val % M₁ = u.val
            rw [← hdiv, Nat.mul_comm]
            exact Nat.div_add_mod u.val M₁
          rwa [heq]
        · apply Fin.ext
          change ℓ.val * M₁ + u.val % M₁ = u.val
          rw [← hdiv, Nat.mul_comm]
          exact Nat.div_add_mod u.val M₁
    calc
      ∑ ℓ : Fin c₁, (Tslice ℓ).card = ∑ ℓ : Fin c₁, (fiber ℓ).card :=
        Finset.sum_congr rfl fun ℓ _ => hcard_each ℓ
      _ = (Finset.univ.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ = T.card := by rw [← hunion]
  have hB_card : ∀ ℓ : Fin c₁, (Bslice ℓ).card = d * (Tslice ℓ).card := by
    intro ℓ
    have hbij : (Bslice ℓ).card = (Tslice ℓ ×ˢ (Finset.univ : Finset (Fin d))).card := by
      refine Finset.card_bij
        (fun x _ => (⟨x.val / d, Nat.div_lt_of_lt_mul x.isLt⟩, ⟨x.val % d, Nat.mod_lt _ hd⟩))
        ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.val / d = x₂.val / d := congrArg (fun p => p.1.val) heq
        have h2 : x₁.val % d = x₂.val % d := congrArg (fun p => p.2.val) heq
        apply Fin.ext
        rw [← Nat.div_add_mod x₁.val d, ← Nat.div_add_mod x₂.val d, h1, h2]
      · intro p hp
        have hp1 := (Finset.mem_product.mp hp).1
        refine ⟨⟨p.1.val * d + p.2.val, by
            have h1 : (p.1.val + 1) * d ≤ M₁ * d := Nat.mul_le_mul_right d p.1.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hcomm : M₁ * d = d * M₁ := Nat.mul_comm M₁ d
            omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hdiv : (p.1.val * d + p.2.val) / d = p.1.val := by
            rw [mul_right_add_div hd p.2.isLt]
          have heq : (⟨(p.1.val * d + p.2.val) / d, by
              have h1 : (p.1.val + 1) * d ≤ M₁ * d := Nat.mul_le_mul_right d p.1.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hcomm : M₁ * d = d * M₁ := Nat.mul_comm M₁ d
              exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M₁) = p.1 := Fin.ext hdiv
          rwa [heq]
        · ext
          · change (p.1.val * d + p.2.val) / d = p.1.val
            rw [mul_right_add_div hd p.2.isLt]
          · change (p.1.val * d + p.2.val) % d = p.2.val
            rw [mul_right_add_mod p.2.isLt]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hpi_iff : ∀ π : Fin c₁ → Equiv.Perm (Fin N₁),
      (layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs S ⊆ T ↔
        ∀ ℓ : Fin c₁, S.image (⇑(π ℓ)) ⊆ Bslice ℓ := by
    intro π
    let G := layerPartitionGraph c₁ d M₁ hd hM₁ π
    constructor
    · intro hsub ℓ x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hu : G.varNbr v ℓ ∈ G.nbrs S := by
        obtain ⟨j, hj⟩ := (G.adj_iff v (G.varNbr v ℓ)).mpr ⟨ℓ, rfl⟩
        exact (G.mem_nbrs_iff S _).mpr ⟨j, by rw [hj]; exact hv⟩
      exact hsub hu
    · intro hall u hu
      rcases (G.mem_nbrs_iff S u).mp hu with ⟨j, hj⟩
      obtain ⟨ℓ, hℓ⟩ := (G.adj_iff (G.checkNbr u j) u).mp ⟨j, rfl⟩
      have hx : π ℓ (G.checkNbr u j) ∈ Bslice ℓ :=
        hall ℓ (Finset.mem_image_of_mem (π ℓ) hj)
      have hmemT := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
      have heq : (⟨ℓ.val * M₁ + (π ℓ (G.checkNbr u j)).val / d, by
          have hq : (π ℓ (G.checkNbr u j)).val / d < M₁ := Nat.div_lt_of_lt_mul (π ℓ _).isLt
          have h1 : (ℓ.val + 1) * M₁ ≤ c₁ * M₁ := Nat.mul_le_mul_right M₁ ℓ.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (c₁ * M₁)) = u := hℓ
      rwa [heq] at hmemT
  -- Factor configuration count across the c₁ independent layers via Fintype.prod_sum
  have hcard_factor :
      ((Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin N₁))).filter
        (fun π => (layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs S ⊆ T)).card =
      ∏ ℓ : Fin c₁,
        ((Finset.univ : Finset (Equiv.Perm (Fin N₁))).filter
          (fun σ : Equiv.Perm (Fin N₁) => S.image (fun x => σ x) ⊆ Bslice ℓ)).card := by
    have h1 :
        ((Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin N₁))).filter
          (fun π => (layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs S ⊆ T)).card =
        ∑ π : Fin c₁ → Equiv.Perm (Fin N₁),
          ∏ ℓ : Fin c₁, (if S.image (fun x => π ℓ x) ⊆ Bslice ℓ then (1 : Nat) else 0) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases h : (layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs S ⊆ T
      · have h' := (hpi_iff π).mp h
        simp [h, h']
      · have h' : ¬ ∀ ℓ : Fin c₁, S.image (⇑(π ℓ)) ⊆ Bslice ℓ := fun hall => h ((hpi_iff π).mpr hall)
        simp only [h, ↓reduceIte]
        push Not at h'
        rcases h' with ⟨ℓ, hℓ⟩
        have hℓ' : ¬ S.image (fun x => π ℓ x) ⊆ Bslice ℓ := hℓ
        exact (Finset.prod_eq_zero (Finset.mem_univ ℓ) (ite_eq_right_iff.mpr fun hc => absurd hc hℓ')).symm
    rw [h1, ← Fintype.prod_sum
      (fun ℓ (σ : Equiv.Perm (Fin N₁)) => if S.image (fun x => σ x) ⊆ Bslice ℓ then (1 : Nat) else 0)]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Finset.card_filter]
  -- Apply hypergeometric bound layerwise and AM–GM across layers
  have hprod_le :
      (∏ ℓ : Fin c₁,
        ((Finset.univ : Finset (Equiv.Perm (Fin N₁))).filter
          (fun σ : Equiv.Perm (Fin N₁) => S.image (fun x => σ x) ⊆ Bslice ℓ)).card) *
          (N₁ ^ S.card) ^ c₁ ≤
        d ^ (c₁ * S.card) * (∏ ℓ : Fin c₁, (Tslice ℓ).card) ^ S.card * (N₁.factorial) ^ c₁ := by
    have hlayer : ∀ ℓ : Fin c₁,
        ((Finset.univ : Finset (Equiv.Perm (Fin N₁))).filter
          (fun σ : Equiv.Perm (Fin N₁) => S.image (fun x => σ x) ⊆ Bslice ℓ)).card *
          N₁ ^ S.card ≤
          (d * (Tslice ℓ).card) ^ S.card * N₁.factorial := by
      intro ℓ
      simpa only [hB_card ℓ] using card_perm_maps_subset_mul_pow_le S (Bslice ℓ)
    have hP := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin c₁))) fun ℓ _ => hlayer ℓ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hP
    have hprod_d : ∏ ℓ : Fin c₁, (d * (Tslice ℓ).card) ^ S.card =
        d ^ (c₁ * S.card) * (∏ ℓ : Fin c₁, (Tslice ℓ).card) ^ S.card := by
      simp only [Nat.mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.prod_pow, ← Nat.pow_mul, Nat.mul_comm S.card c₁]
    rwa [hprod_d] at hP
  have hamgm : c₁ ^ c₁ * (∏ ℓ : Fin c₁, (Tslice ℓ).card) ≤ T.card ^ c₁ := by
    simpa only [hT_sum] using pow_mul_prod_le_sum_pow hc₁ (fun ℓ => (Tslice ℓ).card)
  have hamgm_pow : (c₁ ^ c₁) ^ S.card * (∏ ℓ : Fin c₁, (Tslice ℓ).card) ^ S.card ≤
      T.card ^ (c₁ * S.card) := by
    have h1 := Nat.pow_le_pow_left hamgm S.card
    rwa [Nat.mul_pow, ← Nat.pow_mul T.card] at h1
  have hcomb :
      ((Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin N₁))).filter
        (fun π => (layerPartitionGraph c₁ d M₁ hd hM₁ π).nbrs S ⊆ T)).card *
          (c₁ * M₁) ^ (c₁ * S.card) * d ^ (c₁ * S.card) ≤
        T.card ^ (c₁ * S.card) * (N₁.factorial) ^ c₁ * d ^ (c₁ * S.card) := by
    rw [hcard_factor]
    have hstep1 := Nat.mul_le_mul_left ((c₁ ^ c₁) ^ S.card) hprod_le
    have hstep2 := Nat.mul_le_mul_left (d ^ (c₁ * S.card))
      (Nat.mul_le_mul_right ((N₁.factorial) ^ c₁) hamgm_pow)
    have hlhs_eq :
        (c₁ ^ c₁) ^ S.card *
          ((∏ ℓ : Fin c₁,
            ((Finset.univ : Finset (Equiv.Perm (Fin N₁))).filter
          (fun σ : Equiv.Perm (Fin N₁) => S.image (fun x => σ x) ⊆ Bslice ℓ)).card) *
              (N₁ ^ S.card) ^ c₁) =
        (∏ ℓ : Fin c₁,
          ((Finset.univ : Finset (Equiv.Perm (Fin N₁))).filter
          (fun σ : Equiv.Perm (Fin N₁) => S.image (fun x => σ x) ⊆ Bslice ℓ)).card) *
            (c₁ * M₁) ^ (c₁ * S.card) * d ^ (c₁ * S.card) := by
      have h1 : (c₁ ^ c₁) ^ S.card = c₁ ^ (c₁ * S.card) := (Nat.pow_mul c₁ c₁ S.card).symm
      have h2 : (N₁ ^ S.card) ^ c₁ = d ^ (c₁ * S.card) * M₁ ^ (c₁ * S.card) := by
        dsimp only [N₁]
        rw [← Nat.pow_mul, Nat.mul_comm S.card c₁, Nat.mul_pow]
      rw [h1, h2, Nat.mul_pow]
      ring
    have hmid_eq :
        (c₁ ^ c₁) ^ S.card *
          (d ^ (c₁ * S.card) * (∏ ℓ : Fin c₁, (Tslice ℓ).card) ^ S.card * (N₁.factorial) ^ c₁) =
        d ^ (c₁ * S.card) *
          ((c₁ ^ c₁) ^ S.card * (∏ ℓ : Fin c₁, (Tslice ℓ).card) ^ S.card * (N₁.factorial) ^ c₁) := by
      ring
    have hrhs_eq :
        d ^ (c₁ * S.card) * (T.card ^ (c₁ * S.card) * (N₁.factorial) ^ c₁) =
          T.card ^ (c₁ * S.card) * (N₁.factorial) ^ c₁ * d ^ (c₁ * S.card) := by ring
    rw [hlhs_eq, hmid_eq] at hstep1
    rw [hrhs_eq] at hstep2
    exact le_trans hstep1 hstep2
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos hd)

/-- Explicit positive rational expansion radius `α₁(c₁, d) = 1 / (3 ^ (c₁ + 1) * d ^ 2)` for
inline `Proposition 8`. -/
def prop8Alpha (c₁ d : Nat) : ℚ :=
  1 / (((3 ^ (c₁ + 1) * d ^ 2 : Nat) : ℚ))

/-- `prop8Alpha c₁ d` is strictly positive whenever `0 < d`. -/
theorem prop8Alpha_pos (c₁ d : Nat) (hd : 0 < d) : 0 < prop8Alpha c₁ d := by
  unfold prop8Alpha
  have h1 : 0 < 3 ^ (c₁ + 1) * d ^ 2 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hd)
  exact div_pos zero_lt_one (Nat.cast_pos.mpr h1)

/-- `prop8Alpha c₁ d ≤ 1` whenever `0 < d`. -/
theorem prop8Alpha_le_one (c₁ d : Nat) (hd : 0 < d) : prop8Alpha c₁ d ≤ 1 := by
  unfold prop8Alpha
  have h1 : 1 ≤ 3 ^ (c₁ + 1) * d ^ 2 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hd)
  have h1q : (1 : ℚ) ≤ ((3 ^ (c₁ + 1) * d ^ 2 : Nat) : ℚ) := by exact_mod_cast h1
  exact (div_le_one (by linarith)).mpr h1q

/-- Per-size bad-configuration count bound for `Proposition 8`: for `c₁ ≥ 12`, `d ≥ 2`, `M₁ ≥ 1`,
and any subset size `s ≥ 2` with `s ≤ prop8Alpha c₁ d * (d * M₁)`, the number of configurations
`π` having SOME subset `S` of size `s` with `|N_π(S)| < (3 / 4) * c₁ * s` satisfies
`bad(s) * 3 ^ s ≤ ((d * M₁)!) ^ c₁`. -/
private theorem layerPartitionGraph_bad_count_size_s {c₁ d M₁ s : Nat}
    (hc₁ : 12 ≤ c₁) (hd : 2 ≤ d) (hM₁ : 1 ≤ M₁) (hs2 : 2 ≤ s)
    (hsα : (s : ℚ) ≤ prop8Alpha c₁ d * ((d * M₁ : Nat) : ℚ)) :
    ((Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin (d * M₁)))).filter (fun π =>
      ∃ S : Finset (Fin (d * M₁)), S.card = s ∧
        (((layerPartitionGraph c₁ d M₁ (by omega) hM₁ π).nbrs S).card : ℚ) <
          (3 / 4 : ℚ) * (c₁ : ℚ) * (s : ℚ))).card * 3 ^ s ≤
      ((d * M₁).factorial) ^ c₁ := by
  have hd_pos : 0 < d := by omega
  -- Extract exact Nat bound: 3^(c₁+1) * d * s ≤ M₁
  have hM1_ge : 3 ^ (c₁ + 1) * d * s ≤ M₁ := by
    unfold prop8Alpha at hsα
    have hden_pos : (0 : ℚ) < ((3 ^ (c₁ + 1) * d ^ 2 : Nat) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hd_pos))
    have hmul : (s : ℚ) * ((3 ^ (c₁ + 1) * d ^ 2 : Nat) : ℚ) ≤ ((d * M₁ : Nat) : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right hsα (le_of_lt hden_pos)
      have h2 : 1 / ((3 ^ (c₁ + 1) * d ^ 2 : Nat) : ℚ) * ((d * M₁ : Nat) : ℚ) *
          ((3 ^ (c₁ + 1) * d ^ 2 : Nat) : ℚ) = ((d * M₁ : Nat) : ℚ) := by
        field_simp [ne_of_gt hden_pos]
      linarith
    have hnat : s * (3 ^ (c₁ + 1) * d ^ 2) ≤ d * M₁ := by exact_mod_cast hmul
    have hrew : d * (3 ^ (c₁ + 1) * d * s) ≤ d * M₁ := by
      have : d * (3 ^ (c₁ + 1) * d * s) = s * (3 ^ (c₁ + 1) * d ^ 2) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hrew hd_pos
  -- Set target neighborhood bound r = (3 * c₁ * s - 1) / 4
  set cs := c₁ * s
  have hcs_pos : 1 ≤ cs := by dsimp only [cs]; nlinarith
  set r := (3 * cs - 1) / 4
  have hr_4 : 4 * r < 3 * cs := by omega
  have hr_le_c1M1 : r ≤ c₁ * M₁ := by
    have h3 : 1 ≤ 3 ^ (c₁ + 1) := Nat.pow_pos (by decide)
    have hds : d * s ≤ M₁ := by
      calc d * s = 1 * (d * s) := (Nat.one_mul _).symm
        _ ≤ 3 ^ (c₁ + 1) * (d * s) := Nat.mul_le_mul_right _ h3
        _ = 3 ^ (c₁ + 1) * d * s := by ring
        _ ≤ M₁ := hM1_ge
    have hsM : s ≤ M₁ := le_trans (Nat.le_mul_of_pos_left s hd_pos) hds
    have h3cs : 3 * c₁ * s = 3 * cs := by dsimp only [cs]; ring
    have h1 : 4 * r ≤ 3 * c₁ * s := by omega
    have h2 : 3 * c₁ * s ≤ 4 * (c₁ * M₁) := by
      calc 3 * c₁ * s ≤ 4 * c₁ * s := by nlinarith
        _ = 4 * (c₁ * s) := by ring
        _ ≤ 4 * (c₁ * M₁) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left c₁ hsM)
    omega
  set badS := (Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin (d * M₁)))).filter (fun π =>
    ∃ S : Finset (Fin (d * M₁)), S.card = s ∧
      (((layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs S).card : ℚ) <
        (3 / 4 : ℚ) * (c₁ : ℚ) * (s : ℚ))
  -- Cover badS by pairs (S, T) with |S| = s, |T| = r, N_π(S) ⊆ T
  let pairs := (Finset.univ : Finset (Fin (d * M₁))).powersetCard s ×ˢ
    (Finset.univ : Finset (Fin (c₁ * M₁))).powersetCard r
  have hcover : badS ⊆ pairs.biUnion (fun p =>
      Finset.univ.filter (fun π => (layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs p.1 ⊆ p.2)) := by
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨S, hScard, hlt⟩
    have hcard_le_r : ((layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs S).card ≤ r := by
      have hq4 : 4 * (((layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs S).card : ℚ) <
          (3 * c₁ * s : ℚ) := by linarith
      have hnat4 : 4 * ((layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs S).card < 3 * c₁ * s := by
        exact_mod_cast hq4
      have h3cs : 3 * c₁ * s = 3 * cs := by dsimp only [cs]; ring
      omega
    have hle_univ : r ≤ Fintype.card (Fin (c₁ * M₁)) := by simpa using hr_le_c1M1
    obtain ⟨T, hsubT, hTcard⟩ := Finset.exists_superset_card_eq hcard_le_r hle_univ
    refine Finset.mem_biUnion.mpr ⟨(S, T), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hsubT⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩⟩
  -- Union bound + layerPartitionGraph_fixed_subset_count
  have hunion_bound :
      badS.card * (c₁ * M₁) ^ (c₁ * s) ≤
        Nat.choose (d * M₁) s * Nat.choose (c₁ * M₁) r * r ^ (c₁ * s) * ((d * M₁).factorial) ^ c₁ := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_biUnion_le (s := pairs)
      (t := fun p => Finset.univ.filter (fun π =>
        (layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs p.1 ⊆ p.2))
    have hsum_le :
        (∑ p ∈ pairs, (Finset.univ.filter (fun π =>
            (layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs p.1 ⊆ p.2)).card) *
          (c₁ * M₁) ^ (c₁ * s) ≤
        pairs.card * (r ^ (c₁ * s) * ((d * M₁).factorial) ^ c₁) := by
      rw [Finset.sum_mul]
      calc
        ∑ p ∈ pairs,
            (Finset.univ.filter (fun π =>
              (layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs p.1 ⊆ p.2)).card *
              (c₁ * M₁) ^ (c₁ * s)
          ≤ ∑ _p ∈ pairs, (r ^ (c₁ * s) * ((d * M₁).factorial) ^ c₁) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
              have hp2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
              simpa only [hp1, hp2] using
                layerPartitionGraph_fixed_subset_count (by omega : 1 ≤ c₁) hd_pos hM₁ p.1 p.2
        _ = pairs.card * (r ^ (c₁ * s) * ((d * M₁).factorial) ^ c₁) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hpairs_card : pairs.card = Nat.choose (d * M₁) s * Nat.choose (c₁ * M₁) r := by
      dsimp only [pairs]
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have h3 := Nat.mul_le_mul_right ((c₁ * M₁) ^ (c₁ * s)) (le_trans h1 h2)
    have h4 := le_trans h3 hsum_le
    rw [hpairs_card] at h4
    simpa only [Nat.mul_assoc] using h4
  -- Apply BMRS02.choose_mul_pow_le_three_pow to both binomial coefficients
  set e := c₁ * s - r
  have hr_le_c1s : r ≤ c₁ * s := by change r ≤ cs; omega
  have he_add : r + e = c₁ * s := Nat.add_sub_of_le hr_le_c1s
  have he_ge_3s : 3 * s ≤ e := by
    have h4e : 4 * e ≥ cs := by change 4 * (cs - r) ≥ cs; omega
    have h12 : 12 * s ≤ cs := Nat.mul_le_mul_right s hc₁
    omega
  have he_sub_s_ge_2s : 2 * s ≤ e - s := by omega
  have hbm1 := PNP.BMRS02BipartiteExpanderStorageCore.choose_mul_pow_le_three_pow (d * M₁) s
  have hbm2 := PNP.BMRS02BipartiteExpanderStorageCore.choose_mul_pow_le_three_pow (c₁ * M₁) r
  have hstep1 :
      badS.card * s ^ s * (c₁ * M₁) ^ (c₁ * s) ≤
        (3 * (d * M₁)) ^ s * (3 * (c₁ * M₁)) ^ r * r ^ e * ((d * M₁).factorial) ^ c₁ := by
    have hmul := Nat.mul_le_mul_left (s ^ s) hunion_bound
    have hre : r ^ (c₁ * s) = r ^ r * r ^ e := by rw [← Nat.pow_add, he_add]
    calc
      badS.card * s ^ s * (c₁ * M₁) ^ (c₁ * s)
        = s ^ s * (badS.card * (c₁ * M₁) ^ (c₁ * s)) := by ring
      _ ≤ s ^ s * (Nat.choose (d * M₁) s * Nat.choose (c₁ * M₁) r *
            r ^ (c₁ * s) * ((d * M₁).factorial) ^ c₁) := hmul
      _ = (Nat.choose (d * M₁) s * s ^ s) * (Nat.choose (c₁ * M₁) r * r ^ r) *
            r ^ e * ((d * M₁).factorial) ^ c₁ := by rw [hre]; ring
      _ ≤ (3 * (d * M₁)) ^ s * (3 * (c₁ * M₁)) ^ r * r ^ e * ((d * M₁).factorial) ^ c₁ := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hbm1 hbm2))
  -- Cancel (c₁ * M₁)^r, bound r^e ≤ (c₁ * s)^e, and cancel s^s * c₁^e * M₁^s
  have hstep2 :
      badS.card * M₁ ^ (e - s) ≤
        3 ^ (s + r) * d ^ s * s ^ (e - s) * ((d * M₁).factorial) ^ c₁ := by
    have hr_le_pow : r ^ e ≤ (c₁ * s) ^ e := Nat.pow_le_pow_left hr_le_c1s e
    have h1 :
        badS.card * s ^ s * (c₁ * M₁) ^ e * (c₁ * M₁) ^ r ≤
          (3 ^ (s + r) * d ^ s * M₁ ^ s * (c₁ * s) ^ e * ((d * M₁).factorial) ^ c₁) *
            (c₁ * M₁) ^ r := by
      have hl : badS.card * s ^ s * (c₁ * M₁) ^ e * (c₁ * M₁) ^ r =
          badS.card * s ^ s * (c₁ * M₁) ^ (c₁ * s) := by
        rw [Nat.mul_assoc (badS.card * s ^ s), ← Nat.pow_add, Nat.add_comm e r, he_add]
      have hr : (3 * (d * M₁)) ^ s * (3 * (c₁ * M₁)) ^ r * r ^ e * ((d * M₁).factorial) ^ c₁ =
          (3 ^ (s + r) * d ^ s * M₁ ^ s * r ^ e * ((d * M₁).factorial) ^ c₁) * (c₁ * M₁) ^ r := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.pow_add]; ring
      rw [hl]
      refine le_trans hstep1 ?_
      rw [hr]
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr_le_pow))
    have hc1M1_pos : 0 < (c₁ * M₁) ^ r := Nat.pow_pos (Nat.mul_pos (by omega) hM₁)
    have h2 : badS.card * s ^ s * (c₁ * M₁) ^ e ≤
        3 ^ (s + r) * d ^ s * M₁ ^ s * (c₁ * s) ^ e * ((d * M₁).factorial) ^ c₁ :=
      Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using h1) hc1M1_pos
    have hse : s ^ e = s ^ s * s ^ (e - s) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : s ≤ e)]
    have hMe : M₁ ^ e = M₁ ^ s * M₁ ^ (e - s) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : s ≤ e)]
    have h3 :
        (badS.card * M₁ ^ (e - s)) * (s ^ s * c₁ ^ e * M₁ ^ s) ≤
          (3 ^ (s + r) * d ^ s * s ^ (e - s) * ((d * M₁).factorial) ^ c₁) *
            (s ^ s * c₁ ^ e * M₁ ^ s) := by
      have hl : (badS.card * M₁ ^ (e - s)) * (s ^ s * c₁ ^ e * M₁ ^ s) =
          badS.card * s ^ s * (c₁ * M₁) ^ e := by
        rw [Nat.mul_pow, hMe]; ring
      have hr : (3 ^ (s + r) * d ^ s * s ^ (e - s) * ((d * M₁).factorial) ^ c₁) *
            (s ^ s * c₁ ^ e * M₁ ^ s) =
          3 ^ (s + r) * d ^ s * M₁ ^ s * (c₁ * s) ^ e * ((d * M₁).factorial) ^ c₁ := by
        rw [Nat.mul_pow, hse]; ring
      rw [hl, hr]
      exact h2
    have hpos : 0 < s ^ s * c₁ ^ e * M₁ ^ s :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos hM₁)
    exact Nat.le_of_mul_le_mul_right h3 hpos
  -- Compare 3^s * 3^(s+r) * d^s ≤ (3^(c₁+1) * d)^(e - s) using e - s ≥ 2s
  have hcoeff_le : 3 ^ s * (3 ^ (s + r) * d ^ s) ≤ (3 ^ (c₁ + 1) * d) ^ (e - s) := by
    have h3exp : s + (s + r) ≤ (c₁ + 1) * (e - s) := by
      have h1 : s + (s + r) ≤ (c₁ + 2) * s := by
        calc s + (s + r) ≤ s + (s + c₁ * s) := by omega
          _ = (c₁ + 2) * s := by ring
      have h2 : (c₁ + 2) * s ≤ (c₁ + 1) * (2 * s) := by nlinarith
      have h3 : (c₁ + 1) * (2 * s) ≤ (c₁ + 1) * (e - s) :=
        Nat.mul_le_mul_left (c₁ + 1) he_sub_s_ge_2s
      exact le_trans (le_trans h1 h2) h3
    have hpow3 : 3 ^ (s + (s + r)) ≤ 3 ^ ((c₁ + 1) * (e - s)) :=
      Nat.pow_le_pow_right (by decide) h3exp
    have hpowd : d ^ s ≤ d ^ (e - s) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      3 ^ s * (3 ^ (s + r) * d ^ s)
        = 3 ^ (s + (s + r)) * d ^ s := by rw [Nat.pow_add]; ring
      _ ≤ 3 ^ ((c₁ + 1) * (e - s)) * d ^ (e - s) := Nat.mul_le_mul hpow3 hpowd
      _ = (3 ^ (c₁ + 1) * d) ^ (e - s) := by rw [Nat.mul_pow, Nat.pow_mul]
  have hM1_pow : (3 ^ (c₁ + 1) * d) ^ (e - s) * s ^ (e - s) ≤ M₁ ^ (e - s) := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hM1_ge (e - s)
  have hfinal : badS.card * 3 ^ s * M₁ ^ (e - s) ≤ ((d * M₁).factorial) ^ c₁ * M₁ ^ (e - s) := by
    calc
      badS.card * 3 ^ s * M₁ ^ (e - s)
        = 3 ^ s * (badS.card * M₁ ^ (e - s)) := by ring
      _ ≤ 3 ^ s * (3 ^ (s + r) * d ^ s * s ^ (e - s) * ((d * M₁).factorial) ^ c₁) :=
          Nat.mul_le_mul_left _ hstep2
      _ = (3 ^ s * (3 ^ (s + r) * d ^ s)) * s ^ (e - s) * ((d * M₁).factorial) ^ c₁ := by ring
      _ ≤ (3 ^ (c₁ + 1) * d) ^ (e - s) * s ^ (e - s) * ((d * M₁).factorial) ^ c₁ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff_le)
      _ ≤ M₁ ^ (e - s) * ((d * M₁).factorial) ^ c₁ :=
          Nat.mul_le_mul_right _ hM1_pow
      _ = ((d * M₁).factorial) ^ c₁ * M₁ ^ (e - s) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos hM₁)

/-- Geometric series upper bound in `ℚ`: `∑_{s ∈ [2, K]} (1 / 3) ^ s < 1`. -/
private theorem sum_inv_three_pow_lt_one (K : Nat) :
    ∑ s ∈ Finset.Icc 2 K, ((1 : ℚ) / 3) ^ s < 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
      have hsub : ∑ s ∈ Finset.Icc 2 (k + 1), ((1 : ℚ) / 3) ^ s ≤
          (1 : ℚ) / 6 - (1 : ℚ) / 2 * ((1 : ℚ) / 3) ^ (k + 1) := by
        clear ih
        induction k with
        | zero => simp; norm_num
        | succ m ihm =>
            have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
            rw [hIcc, Finset.sum_insert hnot]
            have hpow : ((1 : ℚ) / 3) ^ (m + 2) = ((1 : ℚ) / 3) * ((1 : ℚ) / 3) ^ (m + 1) := by
              rw [pow_succ']
            linarith
      have hpos : (0 : ℚ) ≤ (1 : ℚ) / 2 * ((1 : ℚ) / 3) ^ (k + 1) := by positivity
      linarith

/-- **`Proposition 8` (`exists_simple_3_4_expander`, `100%` Inline, `0` Black-Boxes):**
For **every** `c₁ ≥ 12`, `d ≥ 2`, and `M₁ ≥ 1`, there exists a simple `(c₁, d)`-regular bipartite
expander on `d * M₁` left vertices and `c₁ * M₁` right vertices with expansion radius
`α₁ = prop8Alpha c₁ d = 1 / (3 ^ (c₁ + 1) * d ^ 2)` and expansion factor `δ₁ = 3 / 4`. -/
theorem exists_simple_3_4_expander {c₁ d M₁ : Nat} (hc₁ : 12 ≤ c₁) (hd : 2 ≤ d) (hM₁ : 1 ≤ M₁) :
    Nonempty (RegBipartiteExpander (d * M₁) (c₁ * M₁) c₁ d (prop8Alpha c₁ d) (3 / 4)) := by
  have hd_pos : 0 < d := by omega
  set K := Nat.floor (prop8Alpha c₁ d * ((d * M₁ : Nat) : ℚ))
  let badAt : Nat → Finset (Fin c₁ → Equiv.Perm (Fin (d * M₁))) := fun s =>
    Finset.univ.filter (fun π =>
      ∃ S : Finset (Fin (d * M₁)), S.card = s ∧
        (((layerPartitionGraph c₁ d M₁ hd_pos hM₁ π).nbrs S).card : ℚ) <
          (3 / 4 : ℚ) * (c₁ : ℚ) * (s : ℚ))
  let allBad := (Finset.Icc 2 K).biUnion badAt
  have htot_pos : (0 : ℚ) < ((((d * M₁).factorial) ^ c₁ : Nat) : ℚ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (Nat.factorial_pos _))
  have hallBad_lt : (allBad.card : ℚ) < ((((d * M₁).factorial) ^ c₁ : Nat) : ℚ) := by
    have hcard_le : (allBad.card : ℚ) ≤ ∑ s ∈ Finset.Icc 2 K, ((badAt s).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ s ∈ Finset.Icc 2 K,
        ((badAt s).card : ℚ) ≤ ((1 : ℚ) / 3) ^ s * ((((d * M₁).factorial) ^ c₁ : Nat) : ℚ) := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs2, hsK⟩
      have hsα : (s : ℚ) ≤ prop8Alpha c₁ d * ((d * M₁ : Nat) : ℚ) := by
        have hfl : (K : ℚ) ≤ prop8Alpha c₁ d * ((d * M₁ : Nat) : ℚ) :=
          Nat.floor_le (mul_nonneg (le_of_lt (prop8Alpha_pos c₁ d hd_pos)) (Nat.cast_nonneg _))
        exact le_trans (Nat.cast_le.mpr hsK) hfl
      have hnat := layerPartitionGraph_bad_count_size_s hc₁ hd hM₁ hs2 hsα
      have hq : ((badAt s).card : ℚ) * (3 : ℚ) ^ s ≤ ((((d * M₁).factorial) ^ c₁ : Nat) : ℚ) := by
        exact_mod_cast hnat
      have h3pos : (0 : ℚ) < (3 : ℚ) ^ s := by positivity
      have hdiv := (le_div_iff₀ h3pos).mpr hq
      have hEq : ((((d * M₁).factorial) ^ c₁ : Nat) : ℚ) / (3 : ℚ) ^ s =
          ((1 : ℚ) / 3) ^ s * ((((d * M₁).factorial) ^ c₁ : Nat) : ℚ) := by
        rw [one_div_pow]
        ring
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    have hlt1 := sum_inv_three_pow_lt_one K
    have hmul := mul_lt_mul_of_pos_right hlt1 htot_pos
    linarith
  have hallBad_lt_univ : allBad.card < (Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin (d * M₁)))).card := by
    have huniv_card :
        (Finset.univ : Finset (Fin c₁ → Equiv.Perm (Fin (d * M₁)))).card =
          ((d * M₁).factorial) ^ c₁ := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp [Fintype.card_perm]
    rw [huniv_card]
    exact_mod_cast hallBad_lt
  obtain ⟨π, _, hπ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt_univ
  refine ⟨{
    toRegBipartiteGraph := layerPartitionGraph c₁ d M₁ hd_pos hM₁ π
    hc := by omega
    hd := hd_pos
    hα_pos := prop8Alpha_pos c₁ d hd_pos
    hα_le := prop8Alpha_le_one c₁ d hd_pos
    hδ_pos := by norm_num
    hδ_le := by norm_num
    expands := ?_
  }⟩
  intro S hS_le
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · by_cases hS1 : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
      have hnbr := layerPartitionGraph_card_nbrs_singleton hd_pos hM₁ π v
      rw [hnbr, Finset.card_singleton, Nat.cast_one, mul_one]
      have : (0 : ℚ) ≤ (c₁ : ℚ) := Nat.cast_nonneg c₁
      linarith
    · have hs2 : 2 ≤ S.card := by omega
      have hsK : S.card ≤ K := Nat.le_floor hS_le
      by_contra hlt
      push Not at hlt
      apply hπ_not_bad
      exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hs2, hsK⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, S, rfl, hlt⟩⟩

/-- Direct `c₁ = 12` specialization of `Proposition 8` (`exists_simple_3_4_expander_c12`):
deterministic degree `12 > 9` at `s = 1`, net exponent `2s ≥ 4` at `s ≥ 2`, simple `(12, d, α₁, 3/4)`-
bipartite expander for every `d ≥ 2` and `M₁ ≥ 1`. -/
theorem exists_simple_3_4_expander_c12 {d M₁ : Nat} (hd : 2 ≤ d) (hM₁ : 1 ≤ M₁) :
    Nonempty (RegBipartiteExpander (d * M₁) (12 * M₁) 12 d (prop8Alpha 12 d) (3 / 4)) :=
  exists_simple_3_4_expander (c₁ := 12) (by omega) hd hM₁

end InlineProposition8

/-! ## Section 2: Repaired `Proposition 4` / `Proposition 29` (`∀ C₀ ∃ G`, `[COSS24-E4, E5]`) -/

section RepairedProp4Prop29

/-- Computable list partitioning `Fin d` into `supp(w)` followed by `supp(w)ᶜ`. -/
def supportPortList {d : Nat} (w : BinVec d) : List (Fin d) :=
  (List.finRange d).filter (fun j => decide (w j ≠ 0)) ++
    (List.finRange d).filter (fun j => decide (w j = 0))

/-- `supportPortList w` has no duplicate elements. -/
theorem supportPortList_nodup {d : Nat} (w : BinVec d) : (supportPortList w).Nodup := by
  unfold supportPortList
  refine List.nodup_append.mpr ⟨(List.nodup_finRange d).filter _, (List.nodup_finRange d).filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  have h1 : w a ≠ 0 := by simpa [List.mem_filter] using ha
  have h2 : w a = 0 := by simpa [List.mem_filter] using hb
  exact h1 h2

/-- Every `j : Fin d` belongs to `supportPortList w`. -/
theorem mem_supportPortList {d : Nat} (w : BinVec d) (j : Fin d) : j ∈ supportPortList w := by
  unfold supportPortList
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  by_cases h : w j = 0
  · right; exact ⟨List.mem_finRange j, by simp [h]⟩
  · left; exact ⟨List.mem_finRange j, by simp [h]⟩

/-- The support prefix of `supportPortList w` has length `hammingWeight w`. -/
theorem supportPortList_prefix_length {d : Nat} (w : BinVec d) :
    ((List.finRange d).filter (fun j => decide (w j ≠ 0))).length = hammingWeight w := by
  have hnd : ((List.finRange d).filter (fun j => decide (w j ≠ 0))).Nodup :=
    (List.nodup_finRange d).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold hammingWeight vecSupp
  congr 1
  ext j
  simp [List.mem_finRange]

/-- `supportPortList w` has exact length `d`. -/
theorem supportPortList_length {d : Nat} (w : BinVec d) : (supportPortList w).length = d := by
  have hnd := supportPortList_nodup w
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : (supportPortList w).toFinset = Finset.univ := by
    ext j; simp [mem_supportPortList]
  rw [heq, Finset.card_univ, Fintype.card_fin]

/-- Computable port permutation `supportPortPerm : Equiv.Perm (Fin d)` mapping `{0, …, d0 - 1}`
onto `supp(w*)` and `{d0, …, d - 1}` onto `supp(w*)ᶜ` (zero `Classical.choice`!). -/
def supportPortPerm {d d0 : Nat} (w : BinVec d) (_hw : hammingWeight w = d0) :
    Equiv.Perm (Fin d) where
  toFun k :=
    let l := supportPortList w
    l[k.val]'(by dsimp only [l]; rw [supportPortList_length]; exact k.isLt)
  invFun j := ⟨(supportPortList w).idxOf j,
    Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (mem_supportPortList w j))
      (supportPortList_length w)⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    exact List.Nodup.idxOf_getElem (supportPortList_nodup w) k.val
      (by rw [supportPortList_length]; exact k.isLt)
  right_inv j := by
    dsimp only
    exact List.getElem_idxOf
      (List.idxOf_lt_length_iff.mpr (mem_supportPortList w j))

/-- Characteristic property of `supportPortPerm`: `w (portPerm k) = 1 ↔ k.val < d0` (and `= 0`
otherwise). -/
theorem supportPortPerm_apply_eq {d d0 : Nat} (w : BinVec d) (hw : hammingWeight w = d0) (k : Fin d) :
    w (supportPortPerm w hw k) = if k.val < d0 then 1 else 0 := by
  set l1 := (List.finRange d).filter (fun j => decide (w j ≠ 0))
  set l2 := (List.finRange d).filter (fun j => decide (w j = 0))
  have htot : (l1 ++ l2).length = d := supportPortList_length w
  have hlen1 : l1.length = d0 := by rw [supportPortList_prefix_length, hw]
  have hsp : supportPortPerm w hw k = GetElem.getElem (l1 ++ l2) k.val (by omega) := rfl
  rw [hsp]
  split_ifs with hk
  · have hlt : k.val < l1.length := by omega
    rw [List.getElem_append_left hlt]
    have hmem : l1[k.val]'hlt ∈ (List.finRange d).filter (fun j => decide (w j ≠ 0)) :=
      List.getElem_mem hlt
    have hne : w (l1[k.val]'hlt) ≠ 0 := by
      have h2 := (List.mem_filter.mp hmem).2
      simpa using h2
    generalize w (l1[k.val]'hlt) = b at hne ⊢
    revert b hne; decide
  · have hge : l1.length ≤ k.val := by omega
    rw [List.getElem_append_right hge]
    have hlt2 : k.val - l1.length < l2.length := by rw [List.length_append] at htot; omega
    have hmem : l2[k.val - l1.length]'hlt2 ∈ (List.finRange d).filter (fun j => decide (w j = 0)) :=
      List.getElem_mem hlt2
    have h2 := (List.mem_filter.mp hmem).2
    simpa using h2

/-- Inverse form of `supportPortPerm_apply_eq`: `(supportPortPerm w hw).symm j < d0 ↔ w j = 1`. -/
theorem supportPortPerm_symm_lt_iff {d d0 : Nat} (w : BinVec d) (hw : hammingWeight w = d0) (j : Fin d) :
    (if ((supportPortPerm w hw).symm j).val < d0 then (1 : ZMod 2) else 0) = w j := by
  have h := supportPortPerm_apply_eq w hw ((supportPortPerm w hw).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **Port-Permuted Three-Block Glued Bipartite Graph (`sharpExpanderGraph`, `COSS '24` Section 5
Repaired `[COSS24-E4, E5]`):**
Given a simple `(c₁, d)`-regular base graph `G₁` on `L₁` (`n₁` left vertices, `m₁` checks in `R₁`),
`d0 ≤ d`, `c = c₁ + 1`, `(d - d0) * c ≤ n₁`, `d ∣ (n₁ - (d - d0) * c)`, and any port permutation
`portPerm : Equiv.Perm (Fin d)` sending `{0, …, d0 - 1}` to the target `L₂`-ports of `R₂`:
- `L = L₁ ⊔ L₂` has `n₁ + d0` vertices (`L₁ = [0, n₁)`, `L₂ = [n₁, n₁ + d0)`).
- `R = R₁ ⊔ R₂ ⊔ R₃` has `m₁ + (c₁ + 1) + m₃` checks (`m₃ = (n₁ - (d - d0) * (c₁ + 1)) / d`).
- Every vertex in `L₁` keeps its `c₁` neighbors in `R₁` plus 1 neighbor in `R₂ ⊔ R₃`; every vertex
  in `L₂` connects to all `c₁ + 1` checks in `R₂`. Handles **both** `d > d0` and `d = d0`! -/
def sharpExpanderGraph {n₁ m₁ c₁ d d0 : Nat}
    (G₁ : RegBipartiteGraph n₁ m₁ c₁ d)
    (hd : 0 < d) (hd0 : d0 ≤ d)
    (hcap : (d - d0) * (c₁ + 1) ≤ n₁)
    (hdiv : d ∣ (n₁ - (d - d0) * (c₁ + 1)))
    (portPerm : Equiv.Perm (Fin d)) :
    RegBipartiteGraph (n₁ + d0) (m₁ + (c₁ + 1) + (n₁ - (d - d0) * (c₁ + 1)) / d) (c₁ + 1) d where
  varNbr v i :=
    if hv : v.val < n₁ then
      if hi : i.val < c₁ then
        let u1 := G₁.varNbr ⟨v.val, hv⟩ ⟨i.val, hi⟩
        ⟨u1.val, Nat.lt_of_lt_of_le (by have := u1.isLt; omega) (Nat.le_add_right _ _)⟩
      else
        if hlow : v.val < (d - d0) * (c₁ + 1) then
          ⟨m₁ + v.val / (d - d0), by
            have hdd0 : 0 < d - d0 := by
              by_contra h0
              have h' : d - d0 = 0 := by omega
              rw [h', Nat.zero_mul] at hlow
              exact Nat.not_lt_zero _ hlow
            have hq : v.val / (d - d0) < c₁ + 1 := Nat.div_lt_of_lt_mul hlow
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq m₁) (Nat.le_add_right _ _)⟩
        else
          ⟨m₁ + (c₁ + 1) + (v.val - (d - d0) * (c₁ + 1)) / d, by
            have hrem : v.val - (d - d0) * (c₁ + 1) < n₁ - (d - d0) * (c₁ + 1) := by omega
            have hq : (v.val - (d - d0) * (c₁ + 1)) / d < (n₁ - (d - d0) * (c₁ + 1)) / d := by
              rcases hdiv with ⟨m₃, hm₃⟩
              rw [hm₃, Nat.mul_div_cancel_left _ hd]
              exact Nat.div_lt_of_lt_mul (by rw [hm₃] at hrem; exact hrem)
            omega⟩
    else
      ⟨m₁ + i.val, Nat.lt_of_lt_of_le (by have := i.isLt; omega) (Nat.le_add_right _ _)⟩
  varNbr_inj v i₁ i₂ heq := by
    have hval := congrArg Fin.val heq
    by_cases hv : v.val < n₁
    · simp only [hv, ↓reduceDIte] at hval
      by_cases h1 : i₁.val < c₁ <;> by_cases h2 : i₂.val < c₁
      · simp only [h1, h2, ↓reduceDIte] at hval
        have hu : G₁.varNbr ⟨v.val, hv⟩ ⟨i₁.val, h1⟩ = G₁.varNbr ⟨v.val, hv⟩ ⟨i₂.val, h2⟩ :=
          Fin.ext hval
        have hi := G₁.varNbr_inj ⟨v.val, hv⟩ hu
        exact Fin.ext (congrArg (Fin.val : Fin c₁ → Nat) hi)
      · simp only [h1, h2, ↓reduceDIte] at hval
        have hlt := (G₁.varNbr ⟨v.val, hv⟩ ⟨i₁.val, h1⟩).isLt
        split_ifs at hval
        · dsimp only at hval; have := Nat.zero_le (v.val / (d - d0)); omega
        · dsimp only at hval; have := Nat.zero_le ((v.val - (d - d0) * (c₁ + 1)) / d); omega
      · simp only [h1, h2, ↓reduceDIte] at hval
        have hlt := (G₁.varNbr ⟨v.val, hv⟩ ⟨i₂.val, h2⟩).isLt
        split_ifs at hval
        · dsimp only at hval; have := Nat.zero_le (v.val / (d - d0)); omega
        · dsimp only at hval; have := Nat.zero_le ((v.val - (d - d0) * (c₁ + 1)) / d); omega
      · exact Fin.ext (by omega)
    · simp only [hv, ↓reduceDIte] at hval
      exact Fin.ext (by omega)
  checkNbr u j :=
    if hu1 : u.val < m₁ then
      let v1 := G₁.checkNbr ⟨u.val, hu1⟩ j
      ⟨v1.val, by omega⟩
    else if hu2 : u.val < m₁ + (c₁ + 1) then
      let k := portPerm.symm j
      if hk : k.val < d0 then
        ⟨n₁ + k.val, by omega⟩
      else
        ⟨(u.val - m₁) * (d - d0) + (k.val - d0), by
          have h1 : (u.val - m₁ + 1) * (d - d0) ≤ (c₁ + 1) * (d - d0) :=
            Nat.mul_le_mul_right (d - d0) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : (c₁ + 1) * (d - d0) = (d - d0) * (c₁ + 1) := Nat.mul_comm _ _
          omega⟩
    else
      ⟨(d - d0) * (c₁ + 1) + (u.val - (m₁ + (c₁ + 1))) * d + j.val, by
        rcases hdiv with ⟨m₃, hm₃⟩
        have hdiv_eq : (n₁ - (d - d0) * (c₁ + 1)) / d = m₃ := by
          rw [hm₃, Nat.mul_div_cancel_left _ hd]
        have hu_lt : u.val - (m₁ + (c₁ + 1)) < m₃ := by
          have hu : u.val < m₁ + (c₁ + 1) + m₃ := hdiv_eq ▸ u.isLt
          omega
        have h1 : (u.val - (m₁ + (c₁ + 1)) + 1) * d ≤ m₃ * d := Nat.mul_le_mul_right d hu_lt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hcomm : m₃ * d = d * m₃ := Nat.mul_comm _ _
        omega⟩
  checkNbr_inj u j₁ j₂ heq := by
    have hval := congrArg Fin.val heq
    by_cases hu1 : u.val < m₁
    · simp only [hu1, ↓reduceDIte] at hval
      exact G₁.checkNbr_inj ⟨u.val, hu1⟩ (Fin.ext hval)
    · by_cases hu2 : u.val < m₁ + (c₁ + 1)
      · simp only [hu1, hu2, ↓reduceDIte] at hval
        by_cases hk1 : (portPerm.symm j₁).val < d0 <;> by_cases hk2 : (portPerm.symm j₂).val < d0
        · simp only [hk1, hk2, ↓reduceDIte] at hval
          exact portPerm.symm.injective (Fin.ext (by omega))
        · simp only [hk1, hk2, ↓reduceDIte] at hval
          have h1 : (u.val - m₁ + 1) * (d - d0) ≤ (c₁ + 1) * (d - d0) :=
            Nat.mul_le_mul_right (d - d0) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : (c₁ + 1) * (d - d0) = (d - d0) * (c₁ + 1) := Nat.mul_comm _ _
          omega
        · simp only [hk1, hk2, ↓reduceDIte] at hval
          have h1 : (u.val - m₁ + 1) * (d - d0) ≤ (c₁ + 1) * (d - d0) :=
            Nat.mul_le_mul_right (d - d0) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : (c₁ + 1) * (d - d0) = (d - d0) * (c₁ + 1) := Nat.mul_comm _ _
          omega
        · simp only [hk1, hk2, ↓reduceDIte] at hval
          exact portPerm.symm.injective (Fin.ext (by omega))
      · simp only [hu1, hu2, ↓reduceDIte] at hval
        exact Fin.ext (by omega)
  adj_iff v u := by
    constructor
    · rintro ⟨j, hj⟩
      have hval := congrArg Fin.val hj
      by_cases hu1 : u.val < m₁
      · simp only [hu1, ↓reduceDIte] at hval
        have hv : v.val < n₁ := by
          have := (G₁.checkNbr ⟨u.val, hu1⟩ j).isLt; omega
        have h1 : G₁.checkNbr ⟨u.val, hu1⟩ j = ⟨v.val, hv⟩ := Fin.ext hval
        obtain ⟨i, hi⟩ := (G₁.adj_iff ⟨v.val, hv⟩ ⟨u.val, hu1⟩).mp ⟨j, h1⟩
        refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
        simp only [hv, i.isLt, ↓reduceDIte]
        exact congrArg Fin.val hi
      · by_cases hu2 : u.val < m₁ + (c₁ + 1)
        · simp only [hu1, hu2, ↓reduceDIte] at hval
          by_cases hk : (portPerm.symm j).val < d0
          · simp only [hk, ↓reduceDIte] at hval
            have hv : ¬(v.val < n₁) := by omega
            refine ⟨⟨u.val - m₁, by omega⟩, Fin.ext ?_⟩
            simp only [hv, ↓reduceDIte]; omega
          · simp only [hk, ↓reduceDIte] at hval
            have hdd0 : 0 < d - d0 := by omega
            have h1 : (u.val - m₁ + 1) * (d - d0) ≤ (c₁ + 1) * (d - d0) :=
              Nat.mul_le_mul_right (d - d0) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hcomm : (c₁ + 1) * (d - d0) = (d - d0) * (c₁ + 1) := Nat.mul_comm _ _
            have hlow : v.val < (d - d0) * (c₁ + 1) := by omega
            have hv : v.val < n₁ := by omega
            refine ⟨⟨c₁, by omega⟩, Fin.ext ?_⟩
            simp only [hv, lt_irrefl c₁, hlow, ↓reduceDIte]
            have hdiv_eq : v.val / (d - d0) = u.val - m₁ := by
              rw [← hval, mul_right_add_div hdd0 (by omega : (portPerm.symm j).val - d0 < d - d0)]
            omega
        · simp only [hu1, hu2, ↓reduceDIte] at hval
          rcases hdiv with ⟨m₃, hm₃⟩
          have hdiv_eq : (n₁ - (d - d0) * (c₁ + 1)) / d = m₃ := by
            rw [hm₃, Nat.mul_div_cancel_left _ hd]
          have hu_lt : u.val - (m₁ + (c₁ + 1)) < m₃ := by
            have hu : u.val < m₁ + (c₁ + 1) + m₃ := hdiv_eq ▸ u.isLt
            omega
          have h1 : (u.val - (m₁ + (c₁ + 1)) + 1) * d ≤ m₃ * d := Nat.mul_le_mul_right d hu_lt
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : m₃ * d = d * m₃ := Nat.mul_comm _ _
          have hv : v.val < n₁ := by omega
          have hnotlow : ¬(v.val < (d - d0) * (c₁ + 1)) := by omega
          refine ⟨⟨c₁, by omega⟩, Fin.ext ?_⟩
          simp only [hv, lt_irrefl c₁, hnotlow, ↓reduceDIte]
          have hsub : v.val - (d - d0) * (c₁ + 1) = (u.val - (m₁ + (c₁ + 1))) * d + j.val := by omega
          rw [hsub, mul_right_add_div hd j.isLt]
          omega
    · rintro ⟨i, hi⟩
      have hval := congrArg Fin.val hi
      by_cases hv : v.val < n₁
      · simp only [hv, ↓reduceDIte] at hval
        by_cases hci : i.val < c₁
        · simp only [hci, ↓reduceDIte] at hval
          have hu1 : u.val < m₁ := by
            have := (G₁.varNbr ⟨v.val, hv⟩ ⟨i.val, hci⟩).isLt; omega
          have h1 : G₁.varNbr ⟨v.val, hv⟩ ⟨i.val, hci⟩ = ⟨u.val, hu1⟩ := Fin.ext hval
          obtain ⟨j, hj⟩ := (G₁.adj_iff ⟨v.val, hv⟩ ⟨u.val, hu1⟩).mpr ⟨⟨i.val, hci⟩, h1⟩
          refine ⟨j, Fin.ext ?_⟩
          simp only [hu1, ↓reduceDIte]
          exact congrArg Fin.val hj
        · simp only [hci, ↓reduceDIte] at hval
          by_cases hlow : v.val < (d - d0) * (c₁ + 1)
          · simp only [hlow, ↓reduceDIte] at hval
            have hdd0 : 0 < d - d0 := by
              by_contra h0
              have h' : d - d0 = 0 := by omega
              rw [h', Nat.zero_mul] at hlow
              exact Nat.not_lt_zero _ hlow
            have hq : v.val / (d - d0) < c₁ + 1 := Nat.div_lt_of_lt_mul hlow
            have hq_nn := Nat.zero_le (v.val / (d - d0))
            have hu1 : ¬(u.val < m₁) := by omega
            have hu2 : u.val < m₁ + (c₁ + 1) := by omega
            let k : Fin d := ⟨d0 + v.val % (d - d0), by
              have := Nat.mod_lt v.val hdd0; omega⟩
            refine ⟨portPerm k, Fin.ext ?_⟩
            simp only [hu1, hu2, Equiv.symm_apply_apply, ↓reduceDIte]
            have hnotk : ¬(k.val < d0) := by dsimp only [k]; omega
            simp only [hnotk, ↓reduceDIte]
            change (u.val - m₁) * (d - d0) + (d0 + v.val % (d - d0) - d0) = v.val
            have hu_sub : u.val - m₁ = v.val / (d - d0) := by omega
            rw [hu_sub, Nat.add_sub_cancel_left, Nat.mul_comm]
            exact Nat.div_add_mod v.val (d - d0)
          · simp only [hlow, ↓reduceDIte] at hval
            have hq_nn := Nat.zero_le ((v.val - (d - d0) * (c₁ + 1)) / d)
            have hu1 : ¬(u.val < m₁) := by omega
            have hu2 : ¬(u.val < m₁ + (c₁ + 1)) := by omega
            refine ⟨⟨(v.val - (d - d0) * (c₁ + 1)) % d, Nat.mod_lt _ hd⟩, Fin.ext ?_⟩
            simp only [hu1, hu2, ↓reduceDIte]
            have hu_sub : u.val - (m₁ + (c₁ + 1)) = (v.val - (d - d0) * (c₁ + 1)) / d := by omega
            rw [hu_sub, Nat.mul_comm _ d]
            have hdm := Nat.div_add_mod (v.val - (d - d0) * (c₁ + 1)) d
            omega
      · simp only [hv, ↓reduceDIte] at hval
        have hu1 : ¬(u.val < m₁) := by omega
        have hu2 : u.val < m₁ + (c₁ + 1) := by omega
        let k : Fin d := ⟨v.val - n₁, by omega⟩
        refine ⟨portPerm k, Fin.ext ?_⟩
        simp only [hu1, hu2, Equiv.symm_apply_apply, ↓reduceDIte]
        have hk : k.val < d0 := by dsimp only [k]; omega
        simp only [hk, ↓reduceDIte]
        dsimp only [k]; omega

/-- Expansion theorem for `sharpExpanderGraph`: whenever `G₁` is a `(c₁, d, α₁, 3 / 4)`-bipartite
expander with `c₁ ≥ 12`, `2 ≤ d0 ≤ d`, `(d - d0) * (c₁ + 1) ≤ n₁`, `d ∣ (n₁ - (d - d0) * (c₁ + 1))`,
and `9 * d0 ≤ n₁`, `sharpExpanderGraph` is a simple `(c₁ + 1, d, (9 / 10) * α₁, 1 / d0)`-bipartite
expander! -/
def sharpExpander {n₁ m₁ c₁ d d0 : Nat} {α₁ : ℚ}
    (G₁ : RegBipartiteExpander n₁ m₁ c₁ d α₁ (3 / 4))
    (hc₁ : 12 ≤ c₁) (hd0_2 : 2 ≤ d0) (hd0_le : d0 ≤ d)
    (hcap : (d - d0) * (c₁ + 1) ≤ n₁)
    (hdiv : d ∣ (n₁ - (d - d0) * (c₁ + 1)))
    (h9 : 9 * d0 ≤ n₁)
    (portPerm : Equiv.Perm (Fin d)) :
    RegBipartiteExpander (n₁ + d0) (m₁ + (c₁ + 1) + (n₁ - (d - d0) * (c₁ + 1)) / d)
      (c₁ + 1) d ((9 / 10 : ℚ) * α₁) (1 / (d0 : ℚ)) where
  toRegBipartiteGraph := sharpExpanderGraph G₁.toRegBipartiteGraph G₁.hd hd0_le hcap hdiv portPerm
  hc := Nat.succ_pos c₁
  hd := G₁.hd
  hα_pos := mul_pos (by norm_num) G₁.hα_pos
  hα_le := by have := G₁.hα_le; linarith
  hδ_pos := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  hδ_le := by
    have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
    have hd0_ge1 : (1 : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast (by omega : 1 ≤ d0)
    exact (div_le_one hd0_pos).mpr hd0_ge1
  expands := by
    intro S hS_le
    let G := sharpExpanderGraph G₁.toRegBipartiteGraph G₁.hd hd0_le hcap hdiv portPerm
    let S₁_full := S.filter (fun v => v.val < n₁)
    let S₂_full := S.filter (fun v => ¬(v.val < n₁))
    have hS_split : S.card = S₁_full.card + S₂_full.card := by
      have h1 := Finset.sum_filter_add_sum_filter_not S (fun v : Fin (n₁ + d0) => v.val < n₁)
        (fun _ => (1 : Nat))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1.symm
    let S₁ : Finset (Fin n₁) := Finset.univ.filter (fun v : Fin n₁ => (⟨v.val, by omega⟩ : Fin (n₁ + d0)) ∈ S)
    have hS₁_card : S₁.card = S₁_full.card := by
      refine Finset.card_bij (fun v _ => ⟨v.val, by omega⟩) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, v.isLt⟩
      · intro v₁ _ v₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin (n₁ + d0) → Nat) heq)
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hlt⟩
        exact ⟨⟨v.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, Fin.ext rfl⟩
    have hS₂_le_d0 : S₂_full.card ≤ d0 := by
      have hsub : S₂_full ⊆ Finset.univ.filter (fun v : Fin (n₁ + d0) => ¬(v.val < n₁)) :=
        fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      have hcard : (Finset.univ.filter (fun v : Fin (n₁ + d0) => ¬(v.val < n₁))).card = d0 := by
        have hbij : (Finset.univ.filter (fun v : Fin (n₁ + d0) => ¬(v.val < n₁))).card =
            (Finset.univ : Finset (Fin d0)).card := by
          refine Finset.card_bij (fun v hv => ⟨v.val - n₁, by
              have := (Finset.mem_filter.mp hv).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun v₁ h1 v₂ h2 heq => by
              have h1' := (Finset.mem_filter.mp h1).2
              have h2' := (Finset.mem_filter.mp h2).2
              have hval : v₁.val - n₁ = v₂.val - n₁ := congrArg (Fin.val : Fin d0 → Nat) heq
              exact Fin.ext (by omega))
            (fun r _ => ⟨⟨n₁ + r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬(n₁ + r.val < n₁) by omega⟩, Fin.ext (by simp)⟩)
        simpa using hbij
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    -- Neighborhoods in R₁ and R₂ are disjoint subsets of G.nbrs S
    let N₁ := (G.nbrs S).filter (fun u => u.val < m₁)
    let N₂ := (G.nbrs S).filter (fun u => m₁ ≤ u.val ∧ u.val < m₁ + (c₁ + 1))
    have hdisj : Disjoint N₁ N₂ := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hN_ge : N₁.card + N₂.card ≤ (G.nbrs S).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact Finset.filter_subset _ _
      · exact Finset.filter_subset _ _
    -- Bound |N₁| ≥ |G₁.nbrs S₁| ≥ (3/4) c₁ |S₁| ≥ (1/d0)(c₁+1)|S₁|
    have hN₁_ge_G1 : (G₁.toRegBipartiteGraph.nbrs S₁).card ≤ N₁.card := by
      have hcard_img :
          ((G₁.toRegBipartiteGraph.nbrs S₁).image
            (fun u : Fin m₁ =>
              (⟨u.val, Nat.lt_of_lt_of_le (by have := u.isLt; omega) (Nat.le_add_right _ _)⟩ :
                Fin (m₁ + (c₁ + 1) + (n₁ - (d - d0) * (c₁ + 1)) / d)))).card =
            (G₁.toRegBipartiteGraph.nbrs S₁).card := by
        refine Finset.card_image_of_injective _ fun u₁ u₂ heq =>
          Fin.ext (congrArg (Fin.val : Fin (m₁ + (c₁ + 1) + (n₁ - (d - d0) * (c₁ + 1)) / d) → Nat) heq)
      rw [← hcard_img]
      refine Finset.card_le_card ?_
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨u1, hu1, rfl⟩
      rcases (G₁.toRegBipartiteGraph.mem_nbrs_iff S₁ u1).mp hu1 with ⟨j, hj⟩
      have hvS : (⟨(G₁.toRegBipartiteGraph.checkNbr u1 j).val, by omega⟩ : Fin (n₁ + d0)) ∈ S :=
        (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨(G.mem_nbrs_iff S _).mpr ⟨j, ?_⟩, u1.isLt⟩
      change (if hu : u1.val < m₁ then
        (⟨(G₁.toRegBipartiteGraph.checkNbr ⟨u1.val, hu⟩ j).val, by omega⟩ : Fin (n₁ + d0))
        else _) ∈ S
      simp only [u1.isLt, ↓reduceDIte]
      exact hvS
    have hS₁_le_α1 : (S₁.card : ℚ) ≤ α₁ * (n₁ : ℚ) := by
      have h9q : (9 : ℚ) * (d0 : ℚ) ≤ (n₁ : ℚ) := by exact_mod_cast h9
      have hS1_le_S : (S₁.card : ℚ) ≤ (S.card : ℚ) := by
        rw [hS₁_card, hS_split]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) S₂_full.card]
      have h10 : ((9 / 10 : ℚ) * α₁) * ((n₁ + d0 : Nat) : ℚ) ≤ α₁ * (n₁ : ℚ) := by
        have hα_nn : 0 ≤ α₁ := le_of_lt G₁.hα_pos
        push_cast
        nlinarith
      linarith
    have hN₁_exp : (1 / (d0 : ℚ)) * ((c₁ + 1 : Nat) : ℚ) * (S₁_full.card : ℚ) ≤ (N₁.card : ℚ) := by
      have h1 := G₁.expands S₁ hS₁_le_α1
      have h2 : ((G₁.toRegBipartiteGraph.nbrs S₁).card : ℚ) ≤ (N₁.card : ℚ) := by exact_mod_cast hN₁_ge_G1
      have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
      have hd0_ge2 : (2 : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast hd0_2
      have hinv : 1 / (d0 : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd0_ge2
      have hratio : (1 / (d0 : ℚ)) * ((c₁ + 1 : Nat) : ℚ) ≤ (3 / 4 : ℚ) * (c₁ : ℚ) := by
        have hc1_ge12 : (12 : ℚ) ≤ (c₁ : ℚ) := by exact_mod_cast hc₁
        push_cast
        nlinarith
      have hS1_nn : (0 : ℚ) ≤ (S₁.card : ℚ) := Nat.cast_nonneg _
      rw [← hS₁_card]
      nlinarith
    -- Bound |N₂| ≥ (1 / d0) * (c₁ + 1) * |S₂_full|
    have hN₂_exp : (1 / (d0 : ℚ)) * ((c₁ + 1 : Nat) : ℚ) * (S₂_full.card : ℚ) ≤ (N₂.card : ℚ) := by
      by_cases hS2_0 : S₂_full.card = 0
      · rw [hS2_0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS2_0)
        rcases Finset.mem_filter.mp hv with ⟨hvS, hv_ge⟩
        have hN₂_ge_c : c₁ + 1 ≤ N₂.card := by
          let f : Fin (c₁ + 1) → Fin (m₁ + (c₁ + 1) + (n₁ - (d - d0) * (c₁ + 1)) / d) :=
            fun i => ⟨m₁ + i.val, Nat.lt_of_lt_of_le (by have := i.isLt; omega) (Nat.le_add_right _ _)⟩
          have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
            Fin.ext (by have := congrArg Fin.val heq; dsimp only [f] at this; omega)
          have hsub : Finset.univ.image f ⊆ N₂ := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨?_, by dsimp only [f]; omega, by dsimp only [f]; omega⟩
            have hvar : G.varNbr v i = f i := by
              apply Fin.ext
              dsimp only [G, sharpExpanderGraph, f]
              simp only [hv_ge, ↓reduceDIte]
            obtain ⟨j, hj⟩ := (G.adj_iff v (f i)).mpr ⟨i, hvar⟩
            exact (G.mem_nbrs_iff S (f i)).mpr ⟨j, hj ▸ hvS⟩
          calc c₁ + 1 = (Finset.univ.image f).card := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
            _ ≤ N₂.card := Finset.card_le_card hsub
        have hN₂_ge_cq : ((c₁ + 1 : Nat) : ℚ) ≤ (N₂.card : ℚ) := by exact_mod_cast hN₂_ge_c
        have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
        have hS2_le_q : (S₂_full.card : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast hS₂_le_d0
        have hrat : (S₂_full.card : ℚ) / (d0 : ℚ) ≤ 1 := (div_le_one hd0_pos).mpr hS2_le_q
        have hc_nn : (0 : ℚ) ≤ ((c₁ + 1 : Nat) : ℚ) := Nat.cast_nonneg _
        have heq : (1 / (d0 : ℚ)) * ((c₁ + 1 : Nat) : ℚ) * (S₂_full.card : ℚ) =
            ((c₁ + 1 : Nat) : ℚ) * ((S₂_full.card : ℚ) / (d0 : ℚ)) := by ring
        nlinarith
    have hN_ge_q : (N₁.card : ℚ) + (N₂.card : ℚ) ≤ ((G.nbrs S).card : ℚ) := by exact_mod_cast hN_ge
    rw [hS_split]
    push_cast at hN₁_exp hN₂_exp ⊢
    linarith

/-- Indicator codeword `y_star` supported on `L₂ = [n₁, n₁ + d0)` in `sharpExpanderGraph`:
`y_star v = 1` iff `n₁ ≤ v.val`. -/
def blockL2Indicator (n₁ d0 : Nat) : BinVec (n₁ + d0) :=
  fun v => if v.val < n₁ then 0 else 1

/-- `blockL2Indicator n₁ d0` has exact Hamming weight `d0`. -/
theorem hammingWeight_blockL2Indicator (n₁ d0 : Nat) :
    hammingWeight (blockL2Indicator n₁ d0) = d0 := by
  unfold hammingWeight vecSupp blockL2Indicator
  have hbij :
      (Finset.univ.filter (fun v : Fin (n₁ + d0) => (if v.val < n₁ then (0 : ZMod 2) else 1) ≠ 0)).card =
        (Finset.univ : Finset (Fin d0)).card := by
    refine Finset.card_bij
      (fun v hv => ⟨v.val - n₁, by
        have h := (Finset.mem_filter.mp hv).2
        have hnot : ¬(v.val < n₁) := by
          intro hlt; simp only [hlt, ↓reduceIte] at h; exact h rfl
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ h1 v₂ h2 heq => by
        have h1' : ¬(v₁.val < n₁) := by
          intro hlt; have h := (Finset.mem_filter.mp h1).2; simp only [hlt, ↓reduceIte] at h; exact h rfl
        have h2' : ¬(v₂.val < n₁) := by
          intro hlt; have h := (Finset.mem_filter.mp h2).2; simp only [hlt, ↓reduceIte] at h; exact h rfl
        have hval : v₁.val - n₁ = v₂.val - n₁ := congrArg (Fin.val : Fin d0 → Nat) heq
        exact Fin.ext (by omega))
      (fun r _ => ⟨⟨n₁ + r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnot : ¬(n₁ + r.val < n₁) := by omega
          simp only [hnot, ↓reduceIte]
          decide⟩,
        Fin.ext (by simp)⟩)
  simpa using hbij

/-- When `sharpExpanderGraph` uses `supportPortPerm w hw` for a weight-`d0` inner codeword `w ∈ C₀`,
`blockL2Indicator n₁ d0` is a nonzero Tanner codeword of exact weight `d0`! -/
theorem blockL2Indicator_mem_tannerCode {n₁ m₁ c₁ d d0 : Nat}
    (G₁ : RegBipartiteGraph n₁ m₁ c₁ d)
    (C0 : LinearInnerCode d d0) (w : BinVec d) (hw_mem : C0.mem w = true)
    (hw_wt : hammingWeight w = d0)
    (hd : 0 < d) (hd0 : d0 ≤ d)
    (hcap : (d - d0) * (c₁ + 1) ≤ n₁)
    (hdiv : d ∣ (n₁ - (d - d0) * (c₁ + 1))) :
    TannerCode (sharpExpanderGraph G₁ hd hd0 hcap hdiv (supportPortPerm w hw_wt)) C0
      (blockL2Indicator n₁ d0) := by
  intro u
  let G := sharpExpanderGraph G₁ hd hd0 hcap hdiv (supportPortPerm w hw_wt)
  by_cases hu1 : u.val < m₁
  · have hzero : restrictCheck G (blockL2Indicator n₁ d0) u = 0 := by
      funext j
      unfold restrictCheck blockL2Indicator
      change (if (G.checkNbr u j).val < n₁ then (0 : ZMod 2) else 1) = 0
      have hlt : (G.checkNbr u j).val < n₁ := by
        dsimp only [G, sharpExpanderGraph]
        simp only [hu1, ↓reduceDIte]
        exact (G₁.checkNbr ⟨u.val, hu1⟩ j).isLt
      simp only [hlt, ↓reduceIte]
    rw [hzero]
    exact C0.zero_mem
  · by_cases hu2 : u.val < m₁ + (c₁ + 1)
    · have hw_eq : restrictCheck G (blockL2Indicator n₁ d0) u = w := by
        funext j
        unfold restrictCheck blockL2Indicator
        dsimp only [G, sharpExpanderGraph]
        simp only [hu1, hu2, ↓reduceDIte]
        by_cases hk : ((supportPortPerm w hw_wt).symm j).val < d0
        · simp only [hk, ↓reduceDIte]
          have hnot : ¬(n₁ + ((supportPortPerm w hw_wt).symm j).val < n₁) := by omega
          simp only [hnot, ↓reduceIte]
          have hsp := supportPortPerm_symm_lt_iff w hw_wt j
          simp only [hk, ↓reduceIte] at hsp
          exact hsp
        · simp only [hk, ↓reduceDIte]
          have h1 : (u.val - m₁ + 1) * (d - d0) ≤ (c₁ + 1) * (d - d0) :=
            Nat.mul_le_mul_right (d - d0) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : (c₁ + 1) * (d - d0) = (d - d0) * (c₁ + 1) := Nat.mul_comm _ _
          have hlt : (u.val - m₁) * (d - d0) + (((supportPortPerm w hw_wt).symm j).val - d0) < n₁ := by omega
          simp only [hlt, ↓reduceIte]
          have hsp := supportPortPerm_symm_lt_iff w hw_wt j
          simp only [hk, ↓reduceIte] at hsp
          exact hsp
      rw [hw_eq]
      exact hw_mem
    · have hzero : restrictCheck G (blockL2Indicator n₁ d0) u = 0 := by
        funext j
        unfold restrictCheck blockL2Indicator
        have hlt : (G.checkNbr u j).val < n₁ := by
          dsimp only [G, sharpExpanderGraph]
          simp only [hu1, hu2, ↓reduceDIte]
          rcases hdiv with ⟨m₃, hm₃⟩
          have hdiv_eq : (n₁ - (d - d0) * (c₁ + 1)) / d = m₃ := by
            rw [hm₃, Nat.mul_div_cancel_left _ hd]
          have hu_lt : u.val - (m₁ + (c₁ + 1)) < m₃ := by
            have hu : u.val < m₁ + (c₁ + 1) + m₃ := hdiv_eq ▸ u.isLt
            omega
          have h1 : (u.val - (m₁ + (c₁ + 1)) + 1) * d ≤ m₃ * d := Nat.mul_le_mul_right d hu_lt
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hcomm : m₃ * d = d * m₃ := Nat.mul_comm _ _
          omega
        simp only [hlt, ↓reduceIte]; rfl
      rw [hzero]
      exact C0.zero_mem

/-- Transport a `RegBipartiteExpander` along an equality `c = c'` of left degree. -/
private def castExpanderC {n m c c' d : Nat} {α δ : ℚ} (h : c = c')
    (G : RegBipartiteExpander n m c d α δ) : RegBipartiteExpander n m c' d α δ :=
  h ▸ G

/-- `TannerCode` membership is invariant under `castExpanderC`. -/
private theorem tannerCode_castExpanderC {n m c c' d d0 : Nat} {α δ : ℚ} (h : c = c')
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0) (y : BinVec n) :
    TannerCode (castExpanderC h G).toRegBipartiteGraph C0 y ↔
      TannerCode G.toRegBipartiteGraph C0 y := by
  subst h; rfl

/-- **`Proposition 4` / `Proposition 29` Repaired (`coSS24_prop4_prop29_repaired`, Universal
`∀ C₀ ∃ G`, `[COSS24-E4, E5]`):**
For **every** `2 ≤ d0 ≤ d` (handling **both** `d > d0` and `d = d0`), **every** `[d, k0, d0]`-linear
inner code `C₀` possessing a minimum-weight codeword `w*` (`hammingWeight w* = d0`), and **every**
blocklength `n = d * M₁ + d0` (`n ≡ d0 (mod d)`) with `n - d0 ≥ max ((d - d0) * (12 * d)) (9 * d0)`,
there exists a simple `(c, d, α, 1 / d0)`-bipartite expander `G` (`c = 12 * d`, `α = (9 / 10) *
prop8Alpha (12 * d - 1) d`, so **`δ * d0 = 1`**) whose Tanner code `T(G, C₀)` has a nonzero
codeword `y*` of **constant Hamming weight `d0`** (`d(T(G, C₀)) ≤ d0`) — making `Ω(n)`-error
decoding impossible! -/
theorem coSS24_prop4_prop29_repaired {d d0 M₁ : Nat}
    (hd0_2 : 2 ≤ d0) (hd0_le : d0 ≤ d)
    (C0 : LinearInnerCode d d0)
    (w : BinVec d) (hw_mem : C0.mem w = true) (hw_wt : hammingWeight w = d0)
    (hcap : (d - d0) * (12 * d) ≤ d * M₁)
    (h9 : 9 * d0 ≤ d * M₁) :
    ∃ (m : Nat)
      (G : RegBipartiteExpander (d * M₁ + d0) m (12 * d) d
        ((9 / 10 : ℚ) * prop8Alpha (12 * d - 1) d) (1 / (d0 : ℚ)))
      (y : BinVec (d * M₁ + d0)),
        TannerCode G.toRegBipartiteGraph C0 y ∧ y ≠ 0 ∧ hammingWeight y = d0 := by
  have hd_2 : 2 ≤ d := by omega
  have hM₁ : 1 ≤ M₁ := by
    by_contra h0
    have : M₁ = 0 := by omega
    rw [this, Nat.mul_zero] at h9
    omega
  set c₁ := 12 * d - 1
  have hc₁_12 : 12 ≤ c₁ := by dsimp only [c₁]; omega
  have hc₁_succ : c₁ + 1 = 12 * d := by dsimp only [c₁]; omega
  obtain ⟨G₁⟩ := exists_simple_3_4_expander hc₁_12 hd_2 hM₁
  have hcap' : (d - d0) * (c₁ + 1) ≤ d * M₁ := by rw [hc₁_succ]; exact hcap
  have hdiv : d ∣ (d * M₁ - (d - d0) * (c₁ + 1)) := by
    rw [hc₁_succ]
    refine ⟨M₁ - (d - d0) * 12, ?_⟩
    have hmul : (d - d0) * (12 * d) = d * ((d - d0) * 12) := by ring
    rw [hmul, ← Nat.mul_sub_left_distrib]
  let G0 := sharpExpander G₁ hc₁_12 hd0_2 hd0_le hcap' hdiv h9 (supportPortPerm w hw_wt)
  have hcw := blockL2Indicator_mem_tannerCode G₁.toRegBipartiteGraph C0 w hw_mem hw_wt
    G₁.hd hd0_le hcap' hdiv
  have hwt := hammingWeight_blockL2Indicator (d * M₁) d0
  have hne : blockL2Indicator (d * M₁) d0 ≠ 0 := by
    intro h0
    rw [h0] at hwt
    have hw0 : hammingWeight (0 : BinVec (d * M₁ + d0)) = 0 := by
      unfold hammingWeight vecSupp; simp
    omega
  refine ⟨_, castExpanderC hc₁_succ G0, blockL2Indicator (d * M₁) d0, ?_, hne, hwt⟩
  exact (tannerCode_castExpanderC hc₁_succ G0 C0 _).mpr hcw

/-- **`Proposition 4` / `Proposition 29` Exact `c = 13` Specialization (`coSS24_prop4_prop29_c13`):**
Whenever `d ∣ 13 * d0` (covering all `d = d0 ≥ 2` and all `d = 13`), `c₁ = 12`, `c = 13` yields an
exact simple `(13, d, (9 / 10) * prop8Alpha 12 d, 1 / d0)`-bipartite expander with
`d(T(G, C₀)) ≤ d0`! -/
theorem coSS24_prop4_prop29_c13 {d d0 M₁ : Nat}
    (hd0_2 : 2 ≤ d0) (hd0_le : d0 ≤ d) (hdiv13 : d ∣ 13 * d0)
    (C0 : LinearInnerCode d d0)
    (w : BinVec d) (hw_mem : C0.mem w = true) (hw_wt : hammingWeight w = d0)
    (hcap : (d - d0) * 13 ≤ d * M₁)
    (h9 : 9 * d0 ≤ d * M₁) :
    ∃ (m : Nat)
      (G : RegBipartiteExpander (d * M₁ + d0) m 13 d
        ((9 / 10 : ℚ) * prop8Alpha 12 d) (1 / (d0 : ℚ)))
      (y : BinVec (d * M₁ + d0)),
        TannerCode G.toRegBipartiteGraph C0 y ∧ y ≠ 0 ∧ hammingWeight y = d0 := by
  have hd_2 : 2 ≤ d := by omega
  have hM₁ : 1 ≤ M₁ := by
    by_contra h0
    have : M₁ = 0 := by omega
    rw [this, Nat.mul_zero] at h9
    omega
  obtain ⟨G₁⟩ := exists_simple_3_4_expander_c12 hd_2 hM₁
  have hdiv : d ∣ (d * M₁ - (d - d0) * 13) := by
    rcases hdiv13 with ⟨q, hq⟩
    have h1 : (d - d0) * 13 + 13 * d0 = d * 13 := by
      rw [Nat.sub_mul, Nat.mul_comm 13 d0, Nat.sub_add_cancel (Nat.mul_le_mul_right 13 hd0_le)]
    have h2 : (d - d0) * 13 = d * (13 - q) := by
      have hq_le : q ≤ 13 := by
        have : d * q ≤ d * 13 := by
          calc d * q = 13 * d0 := hq.symm
            _ ≤ 13 * d := Nat.mul_le_mul_left 13 hd0_le
            _ = d * 13 := Nat.mul_comm 13 d
        exact Nat.le_of_mul_le_mul_left this (by omega)
      rw [Nat.mul_sub_left_distrib, ← hq]
      omega
    rw [h2, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right d _
  let G := sharpExpander G₁ (by omega) hd0_2 hd0_le hcap hdiv h9 (supportPortPerm w hw_wt)
  have hcw := blockL2Indicator_mem_tannerCode G₁.toRegBipartiteGraph C0 w hw_mem hw_wt
    G₁.hd hd0_le hcap hdiv
  have hwt := hammingWeight_blockL2Indicator (d * M₁) d0
  have hne : blockL2Indicator (d * M₁) d0 ≠ 0 := by
    intro h0
    rw [h0] at hwt
    have hw0 : hammingWeight (0 : BinVec (d * M₁ + d0)) = 0 := by
      unfold hammingWeight vecSupp; simp
    omega
  exact ⟨_, G, blockL2Indicator (d * M₁) d0, hcw, hne, hwt⟩

/-- **Arithmetic Obstruction for Unconditional `c = 13` at `d = 4, d0 = 2`:**
For any `n = 4 * M₁ + 2` (`n ≡ 2 (mod 4)`), `4 ∤ 13 * n`, so NO `(13, 4)`-regular bipartite graph
on `n` left vertices can exist (explaining why `d ∣ c * d0` is necessary for exact `(c, d)`-regularity
when `n ≡ d0 (mod d)`). -/
theorem coSS24_prop4_c13_divisibility_obstruction (M₁ : Nat) :
    ¬ ∃ m : Nat, Nonempty (RegBipartiteGraph (4 * M₁ + 2) m 13 4) := by
  rintro ⟨m, ⟨G⟩⟩
  have hedge := G.reg_edge_count
  omega

end RepairedProp4Prop29

/-! ## Section 3: Standalone `exists_G_forall_C0_refutation` at `d = 4, d0 = 2` (`[COSS24-E4]`) -/

section RefutationExistsGForallC0

/-- The weight-2 vector `1100 ∈ (ZMod 2)^4` supported on ports `{0, 1}`. -/
def refutationCodeword : BinVec 4 :=
  fun j => if j.val < 2 then 1 else 0

/-- Valid `[4, 1, 2]` binary linear inner code `C₀_bad = {0000, 1100}` whose support `{0, 1}` is
completely disjoint from the fixed last-2-port slice `{2, 3}` of `COSS '24` Section 5. -/
def refutationInnerCode : LinearInnerCode 4 2 where
  mem x := decide (x = 0 ∨ x = refutationCodeword)
  zero_mem := by simp
  add_mem x y hx hy := by
    simp only [decide_eq_true_eq] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · left; simp
    · right; simp
    · right; simp
    · left
      funext j
      fin_cases j <;> decide
  hd0_pos := by decide
  min_dist x hx hne := by
    simp only [decide_eq_true_eq] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hne
    · decide

/-- Fixed last-2-port permutation of `Fin 4` sending `{0, 1} ↔ {2, 3}` so `sharpExpanderGraph`
wires `L₂` onto ports `{2, 3}` and `L₁` onto ports `{0, 1}` (matching `COSS '24` Section 5
verbatim). -/
def lastTwoPortPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

/-- **`exists_G_forall_C0_refutation` (`[COSS24-E4]`):**
For **every** `G` built by `COSS '24` Section 5's fixed last-2-port `R₂` single-block construction
from ANY simple `(c₁, 4, α₁, 3 / 4)`-bipartite expander `G₁` on `n₁` vertices with `c₁ ≥ 12`,
`2 * (c₁ + 1) ≤ n₁`, `4 ∣ (n₁ - 2 * (c₁ + 1))`, `18 ≤ n₁`, and `2 ≤ α₁ * n₁`:
1. `G` IS a genuine simple `(c₁ + 1, 4, (9 / 10) * α₁, 1 / 2)`-bipartite expander (`δ * d0 = 1`),
   YET
2. Every nonzero codeword `y ∈ TannerCode G refutationInnerCode` satisfies **`3 ≤ hammingWeight y`**
   (`d(T(G, C₀_bad)) ≥ 3 > 2 = d0`), directly refuting the paper's `∃ G ∀ C₀, d(T(G, C₀)) ≤ d0`
   WLOG claim! -/
theorem exists_G_forall_C0_refutation {n₁ m₁ c₁ : Nat} {α₁ : ℚ}
    (G₁ : RegBipartiteExpander n₁ m₁ c₁ 4 α₁ (3 / 4))
    (hc₁ : 12 ≤ c₁)
    (hcap : (4 - 2) * (c₁ + 1) ≤ n₁)
    (hdiv : 4 ∣ (n₁ - (4 - 2) * (c₁ + 1)))
    (h18 : 9 * 2 ≤ n₁)
    (hαn : (2 : ℚ) ≤ α₁ * (n₁ : ℚ)) :
    let G := sharpExpander G₁ hc₁ (by omega : 2 ≤ 2) (by omega : 2 ≤ 4) hcap hdiv h18 lastTwoPortPerm
    ∀ y : BinVec (n₁ + 2),
      TannerCode G.toRegBipartiteGraph refutationInnerCode y →
      y ≠ 0 →
      3 ≤ hammingWeight y := by
  intro G y hy hne
  by_contra hlt
  have hwt_le2 : hammingWeight y ≤ 2 := by omega
  -- Step 1: Every vertex in L₂ sits on port 2 or 3 of check m₁ ∈ R₂, where refutationInnerCode = 0!
  have hL2_zero : ∀ v : Fin (n₁ + 2), n₁ ≤ v.val → y v = 0 := by
    intro v hv
    let u0 : Fin (m₁ + (c₁ + 1) + (n₁ - (4 - 2) * (c₁ + 1)) / 4) := ⟨m₁, by omega⟩
    have hcw0 := hy u0
    simp only [refutationInnerCode, decide_eq_true_eq] at hcw0
    have hport_zero : ∀ j : Fin 4, 2 ≤ j.val → restrictCheck G.toRegBipartiteGraph y u0 j = 0 := by
      intro j hj
      rcases hcw0 with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; unfold refutationCodeword; simp [show ¬(j.val < 2) by omega]
    let jv : Fin 4 := ⟨2 + (v.val - n₁), by omega⟩
    have hjv_ge2 : 2 ≤ jv.val := by dsimp only [jv]; omega
    have hzero := hport_zero jv hjv_ge2
    have hnbr : G.toRegBipartiteGraph.checkNbr u0 jv = v := by
      apply Fin.ext
      dsimp only [G, sharpExpander, sharpExpanderGraph, u0]
      have hu1 : ¬(m₁ < m₁) := lt_irrefl m₁
      have hu2 : m₁ < m₁ + (c₁ + 1) := by omega
      simp only [hu1, hu2, ↓reduceDIte]
      have hr : v.val - n₁ = 0 ∨ v.val - n₁ = 1 := by omega
      rcases hr with hr0 | hr1
      · have hjv_eq : jv = (2 : Fin 4) := Fin.ext (by dsimp only [jv]; omega)
        rw [hjv_eq]
        have hperm : lastTwoPortPerm.symm (2 : Fin 4) = 0 := by decide
        have hlt2 : (lastTwoPortPerm.symm (2 : Fin 4)).val < 2 := by rw [hperm]; decide
        simp only [hlt2, ↓reduceDIte]
        simp only [hperm, Fin.val_zero]
        omega
      · have hjv_eq : jv = (3 : Fin 4) := Fin.ext (by dsimp only [jv]; omega)
        rw [hjv_eq]
        have hperm : lastTwoPortPerm.symm (3 : Fin 4) = 1 := by decide
        have hlt2 : (lastTwoPortPerm.symm (3 : Fin 4)).val < 2 := by rw [hperm]; decide
        simp only [hlt2, ↓reduceDIte]
        simp only [hperm, Fin.val_one]
        omega
    unfold restrictCheck at hzero
    rwa [hnbr] at hzero
  -- Step 2: Therefore supp(y) lies completely in L₁ with 1 ≤ |S₁| ≤ 2 ≤ α₁ * n₁
  let S₁ : Finset (Fin n₁) :=
    Finset.univ.filter (fun v : Fin n₁ => y ⟨v.val, by omega⟩ ≠ 0)
  have hS₁_card : S₁.card = hammingWeight y := by
    unfold hammingWeight vecSupp
    refine Finset.card_bij (fun v _ => ⟨v.val, by omega⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin (n₁ + 2) → Nat) heq)
    · intro v hv
      have hny := (Finset.mem_filter.mp hv).2
      have hv_lt : v.val < n₁ := by
        by_contra hge
        exact hny (hL2_zero v (not_lt.mp hge))
      exact ⟨⟨v.val, hv_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hny⟩, Fin.ext rfl⟩
  have hS₁_pos : 1 ≤ S₁.card := by
    by_contra h0
    have hS0 : S₁.card = 0 := by omega
    rw [hS₁_card] at hS0
    apply hne
    funext v
    by_contra hv0
    have hmem : v ∈ Finset.univ.filter (fun w : Fin (n₁ + 2) => y w ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩
    have hpos : 0 < hammingWeight y := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  have hS₁_le_α : (S₁.card : ℚ) ≤ α₁ * (n₁ : ℚ) := by
    have h1 : (S₁.card : ℚ) ≤ (2 : ℚ) := by rw [hS₁_card]; exact_mod_cast hwt_le2
    linarith
  -- Step 3: Since G₁ expands by 3/4 > 1/2, S₁ has a unique-neighbor check u₁ ∈ R₁!
  have hexp := G₁.expands S₁ hS₁_le_α
  have hsum_deg := G₁.toRegBipartiteGraph.sum_degIn_eq_c_mul_card S₁
  have hex_uniq : ∃ u₁ ∈ G₁.toRegBipartiteGraph.nbrs S₁, G₁.toRegBipartiteGraph.degIn S₁ u₁ = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ u₁ ∈ G₁.toRegBipartiteGraph.nbrs S₁, 2 ≤ G₁.toRegBipartiteGraph.degIn S₁ u₁ := by
      intro u₁ hu₁
      have hpos := (G₁.toRegBipartiteGraph.mem_nbrs_iff_degIn_pos S₁ u₁).mp hu₁
      have hne1 := hall u₁ hu₁
      omega
    have hsum_ge : 2 * (G₁.toRegBipartiteGraph.nbrs S₁).card ≤ c₁ * S₁.card := by
      calc
        2 * (G₁.toRegBipartiteGraph.nbrs S₁).card
          = ∑ _u₁ ∈ G₁.toRegBipartiteGraph.nbrs S₁, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ u₁ ∈ G₁.toRegBipartiteGraph.nbrs S₁, G₁.toRegBipartiteGraph.degIn S₁ u₁ :=
            Finset.sum_le_sum hge2
        _ ≤ ∑ u₁ : Fin m₁, G₁.toRegBipartiteGraph.degIn S₁ u₁ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = c₁ * S₁.card := hsum_deg
    have hsum_q : (2 : ℚ) * ((G₁.toRegBipartiteGraph.nbrs S₁).card : ℚ) ≤ (c₁ : ℚ) * (S₁.card : ℚ) := by
      exact_mod_cast hsum_ge
    have hcS_pos : (0 : ℚ) < (c₁ : ℚ) * (S₁.card : ℚ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hS₁_pos)
    linarith
  -- Step 4: Unique neighbor u₁ ∈ R₁ yields a weight-1 restriction, contradicting d0 = 2!
  rcases hex_uniq with ⟨u₁, _, hdeg1⟩
  let u : Fin (m₁ + (c₁ + 1) + (n₁ - (4 - 2) * (c₁ + 1)) / 4) := ⟨u₁.val, by omega⟩
  have hcw_u := hy u
  have hwt1 : hammingWeight (restrictCheck G.toRegBipartiteGraph y u) = 1 := by
    unfold hammingWeight vecSupp restrictCheck
    have heq_filt :
        (Finset.univ.filter (fun j : Fin 4 => y (G.toRegBipartiteGraph.checkNbr u j) ≠ 0)) =
          Finset.univ.filter (fun j : Fin 4 => G₁.toRegBipartiteGraph.checkNbr u₁ j ∈ S₁) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁]
      have hcn : G.toRegBipartiteGraph.checkNbr u j =
          ⟨(G₁.toRegBipartiteGraph.checkNbr u₁ j).val, by omega⟩ := by
        apply Fin.ext
        dsimp only [G, sharpExpander, sharpExpanderGraph, u]
        simp only [u₁.isLt, ↓reduceDIte]
      rw [hcn]
    rw [heq_filt]
    exact hdeg1
  have hne_u : restrictCheck G.toRegBipartiteGraph y u ≠ 0 := by
    intro h0
    rw [h0] at hwt1
    have hw0 : hammingWeight (0 : BinVec 4) = 0 := by unfold hammingWeight vecSupp; simp
    omega
  have hd_ge2 := refutationInnerCode.min_dist _ hcw_u hne_u
  omega

/-- **Unconditional Existential Refutation Instantiation (`exists_G_forall_C0_refutation_witness`):**
Combines inline `Proposition 8` (`exists_simple_3_4_expander`) with `exists_G_forall_C0_refutation`
to produce a concrete simple `(48, 4, (9/10) α₁, 1/2)`-bipartite expander `G` (`δ * d0 = 1`) from
`COSS '24` Section 5's fixed last-2-port construction for which `T(G, refutationInnerCode)` has
distance `≥ 3 > 2`. -/
theorem exists_G_forall_C0_refutation_witness :
    ∃ (n₁ m : Nat)
      (G : RegBipartiteExpander (n₁ + 2) m 48 4
        ((9 / 10 : ℚ) * prop8Alpha 47 4) (1 / 2)),
      ∀ y : BinVec (n₁ + 2),
        TannerCode G.toRegBipartiteGraph refutationInnerCode y →
        y ≠ 0 →
        3 ≤ hammingWeight y := by
  set M₁ := 8 * 3 ^ 48
  have hM₁ : 1 ≤ M₁ := by dsimp only [M₁]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨G₁⟩ := exists_simple_3_4_expander (c₁ := 47) (d := 4) (M₁ := M₁) (by omega) (by omega) hM₁
  have hcap : (4 - 2) * (47 + 1) ≤ 4 * M₁ := by
    dsimp only [M₁]
    have hpow : 1 ≤ 3 ^ 48 := Nat.pow_pos (by decide)
    have h3 : 27 ≤ 3 ^ 48 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
    omega
  have hdiv : 4 ∣ (4 * M₁ - (4 - 2) * (47 + 1)) := by
    refine ⟨M₁ - 24, ?_⟩
    dsimp only [M₁]
    have h3 : 27 ≤ 3 ^ 48 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
    omega
  have h18 : 9 * 2 ≤ 4 * M₁ := by
    dsimp only [M₁]
    have hpow : 1 ≤ 3 ^ 48 := Nat.pow_pos (by decide)
    omega
  have hαn : (2 : ℚ) ≤ prop8Alpha 47 4 * ((4 * M₁ : Nat) : ℚ) := by
    unfold prop8Alpha
    dsimp only [M₁]
    have hden : (0 : ℚ) < ((3 ^ (47 + 1) * 4 ^ 2 : Nat) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    rw [one_div_mul_eq_div, le_div_iff₀ hden]
    push_cast
    ring_nf
    linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 3) 48]
  refine ⟨4 * M₁, _, sharpExpander G₁ (by omega) (by omega) (by omega) hcap hdiv h18 lastTwoPortPerm, ?_⟩
  exact exists_G_forall_C0_refutation G₁ (by omega) hcap hdiv h18 hαn

end RefutationExistsGForallC0

end PNP.COSS24ThresholdSharpnessTheorem
