/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# Alon–Boppana Flower Lemma, Binomial Entropy Bounds, and Finite Entropy Chain Rule (`NR18` §2)

This module formalizes the combinatorial and finite information-theoretic foundations of
Sivaramakrishnan Natarajan Ramamoorthy and Anup Rao (*Lower Bounds on Non-Adaptive Data
Structures Maintaining Sets of Numbers, from Sunflowers*, *CCC 2018*, LIPIcs Vol. 102, Art. 27,
`doi:10.4230/LIPIcs.CCC.2018.27`; *ECCC TR17-040*, 2017):

1. **Flowers and the Alon–Boppana Flower Lemma (`Section 1`):**
   - `IsFlower X t p`: a strictly increasing subsequence of `p` petals from `X : Fin n → Finset α`
     each of size at most `t` whose pairwise intersections all lie inside a core of size at most
     `t`.
   - `IsUniformFlower X t p`: the uniform-cardinality flower predicate where every petal has exact
     size `t`.
   - `nr18_lemma9_flower_lemma`: self-contained constructive proof (`0` black boxes) that every
     sequence of `n > (p - 1) ^ (t + 1)` sets of cardinality at most `t` contains a `t`-flower
     with `p` petals.
   - `padToSize` and `nr18_lemma9_flower_lemma_uniform`: explicit dummy-address padding to exact
     cardinality `t` on `ℕ`, preserving pairwise disjointness outside the core.
2. **Logarithmic Inversion and Binomial Entropy Bounds (`Section 2`):**
   - `nr18_prop6_log_inversion`: inversion of `a * log₂(a * b) ≥ c` (with explicit `2 ≤ b * c`
     guard ensuring `log₂(log₂ c + log₂ b) ≥ 0`).
   - `nr18_prop7_choose_le_pow`, `nr18_prop7_log2_choose_le`, `nr18_prop7_choose_le_two_pow_binEntropy`,
     `nr18_prop7_choose_mul_pow_le_exp_pow`, and `nr18_prop7_sum_choose_mul_two_pow_le`: integer and
     `log₂` binomial bounds for finite subset encoding.
   - Exact algebraic thresholds for the median chronogram (`b ≥ 4 * w * t_ins`) and predecessor
     encoding (`a ≥ 32` even).
3. **Finite `Finset` Entropy Chain Rule and Conditioning Lemmas (`Section 3`):**
   - Built strictly over `PNP.LRT22EntropyAndInfoTheoryCore.FinDist` (zero `MeasureTheory`).
   - `condEntropy_pair_eq_add`, `condEntropy_pi_chain_rule`, `condEntropy_ge_sub`,
     `condEntropy_le_prob_of_det_on_false`, and product-uniform coordinate independence
     `condEntropy_uniform_pi_coord_indep`.
-/

set_option autoImplicit false

namespace PNP.NR18AlonBoppanaFlowerCore

open scoped BigOperators
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Flowers and the Alon–Boppana Flower Lemma (`Lemma 9`) -/

section FlowerLemma

/-- A `t`-flower with `p` petals extracted from `X : Fin n → Finset α`: a strictly increasing
subsequence `idx : Fin p → Fin n` of sets each of cardinality at most `t` together with a `core`
of cardinality at most `t` containing every pairwise intersection `X (idx i) ∩ X (idx j)` for
`i ≠ j`. -/
def IsFlower {α : Type*} [DecidableEq α] {n : ℕ} (X : Fin n → Finset α) (t p : ℕ) : Prop :=
  ∃ (idx : Fin p → Fin n) (core : Finset α),
    StrictMono idx ∧
    core.card ≤ t ∧
    (∀ i : Fin p, (X (idx i)).card ≤ t) ∧
    (∀ i j : Fin p, i ≠ j → X (idx i) ∩ X (idx j) ⊆ core)

/-- A uniform `t`-flower with `p` petals: every selected petal has exact cardinality `t`, and all
pairwise intersections of distinct petals lie inside a core of cardinality at most `t`. -/
def IsUniformFlower {α : Type*} [DecidableEq α] {n : ℕ} (X : Fin n → Finset α) (t p : ℕ) :
    Prop :=
  ∃ (idx : Fin p → Fin n) (core : Finset α),
    StrictMono idx ∧
    core.card ≤ t ∧
    (∀ i : Fin p, (X (idx i)).card = t) ∧
    (∀ i j : Fin p, i ≠ j → X (idx i) ∩ X (idx j) ⊆ core)

/-- Any uniform `t`-flower is a `t`-flower. -/
theorem IsUniformFlower.toIsFlower {α : Type*} [DecidableEq α] {n t p : ℕ}
    {X : Fin n → Finset α} (h : IsUniformFlower X t p) : IsFlower X t p := by
  rcases h with ⟨idx, core, hmono, hcore, hcard, hinter⟩
  exact ⟨idx, core, hmono, hcore, fun i => le_of_eq (hcard i), hinter⟩

/-- Binomial sum identity over subsets:
`∑ S ∈ A.powerset, q ^ (A.card - S.card) = (q + 1) ^ A.card`. -/
theorem sum_powerset_sub_card {α : Type*} [DecidableEq α] (A : Finset α) (q : ℕ) :
    ∑ S ∈ A.powerset, q ^ (A.card - S.card) = (q + 1) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
        have hleft : ∑ S ∈ s.powerset, q ^ ((insert a s).card - S.card) =
            q * ∑ S ∈ s.powerset, q ^ (s.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          rw [hcard, show s.card + 1 - S.card = (s.card - S.card) + 1 by omega, pow_succ']
        have hright : ∑ S ∈ s.powerset, q ^ ((insert a s).card - (insert a S).card) =
            ∑ S ∈ s.powerset, q ^ (s.card - S.card) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [hcard, Finset.card_insert_of_notMem haS]
          simp
        rw [hleft, hright, ih, hcard, pow_succ']
        ring
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have h2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        ext x
        by_cases hx : x = a
        · subst hx; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
        · have hmem := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hx] using hmem
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a S))

/-- **NR18 Lemma 9 / Alon–Boppana Flower Lemma (`nr18_lemma9_flower_lemma`):**
Let `X : Fin n → Finset α` be a sequence of `n` finite sets each of size at most `t`. If
`n > (p - 1) ^ (t + 1)`, then `X` contains a `t`-flower with `p` petals. -/
theorem nr18_lemma9_flower_lemma {α : Type*} [DecidableEq α]
    (t p n : ℕ) (X : Fin n → Finset α)
    (hcard : ∀ k : Fin n, (X k).card ≤ t)
    (hgt : (p - 1) ^ (t + 1) < n) :
    IsFlower X t p := by
  suffices hmain : ∀ (m t p n : ℕ), t + p ≤ m →
      ∀ (X : Fin n → Finset α), (∀ k : Fin n, (X k).card ≤ t) →
        (p - 1) ^ (t + 1) < n → IsFlower X t p from
    hmain (t + p) t p n le_rfl X hcard hgt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro t p n hsum X hcard hgt
      cases p with
      | zero =>
          exact ⟨Fin.elim0, ∅, fun i => Fin.elim0 i, Nat.zero_le t, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i⟩
      | succ p' =>
          cases p' with
          | zero =>
              have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
              refine ⟨fun _ => ⟨0, hn⟩, ∅, ?_, Nat.zero_le t, fun _ => hcard _, ?_⟩
              · intro i j hij
                exfalso
                exact ne_of_lt hij (Fin.ext (by omega))
              · intro i j hij
                exfalso
                exact hij (Fin.ext (by omega))
          | succ p'' =>
              cases t with
              | zero =>
                  have hpn : p'' + 2 ≤ n := by
                    have h1 : (p'' + 2 - 1) ^ (0 + 1) < n := hgt
                    simp only [Nat.zero_add, pow_one] at h1
                    omega
                  refine ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hpn⟩, ∅, ?_, le_rfl,
                    fun i => hcard _, ?_⟩
                  · intro i j hij; exact hij
                  · intro i j _ x hx
                    have hempty : ∀ k : Fin n, X k = ∅ := fun k =>
                      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard k))
                    rw [hempty] at hx
                    exact False.elim (Finset.notMem_empty x hx)
              | succ t' =>
                  let p := p'' + 2
                  let t := t' + 1
                  cases p'' with
                  | zero =>
                      have hn2 : 2 ≤ n := by
                        have h1 : (2 - 1) ^ (t + 1) < n := hgt
                        simp only [Nat.reduceSub, one_pow] at h1
                        omega
                      refine ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn2⟩,
                        X ⟨0, by omega⟩ ∩ X ⟨1, by omega⟩, ?_, ?_, fun i => hcard _, ?_⟩
                      · intro i j hij; exact hij
                      · exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hcard _)
                      · intro i j hij
                        have hi2 : i.val < 2 := i.isLt
                        have hj2 : j.val < 2 := j.isLt
                        rcases (by omega : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
                            with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
                        · dsimp only
                          have hi' : (⟨i.val, lt_of_lt_of_le i.isLt hn2⟩ : Fin n) = ⟨0, by omega⟩ :=
                            Fin.ext hi0
                          have hj' : (⟨j.val, lt_of_lt_of_le j.isLt hn2⟩ : Fin n) = ⟨1, by omega⟩ :=
                            Fin.ext hj1
                          rw [hi', hj']
                        · dsimp only
                          have hi' : (⟨i.val, lt_of_lt_of_le i.isLt hn2⟩ : Fin n) = ⟨1, by omega⟩ :=
                            Fin.ext hi1
                          have hj' : (⟨j.val, lt_of_lt_of_le j.isLt hn2⟩ : Fin n) = ⟨0, by omega⟩ :=
                            Fin.ext hj0
                          rw [hi', hj', Finset.inter_comm]
                  | succ p''' =>
                      by_contra hno
                      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
                      let X0 : Finset α := X ⟨0, hn_pos⟩
                      let Iof : Finset α → Finset (Fin n) := fun S =>
                        Finset.univ.filter fun k : Fin n => 0 < k.val ∧ X k ∩ X0 = S
                      have hbucket_le : ∀ S ∈ X0.powerset,
                          (Iof S).card ≤ (p''' + 1) ^ (t - S.card + 1) := by
                        intro S hS
                        by_contra hbig
                        have hbig' : (p''' + 1) ^ (t - S.card + 1) < (Iof S).card :=
                          Nat.lt_of_not_ge hbig
                        let emb := (Iof S).orderEmbOfFin rfl
                        let Y : Fin (Iof S).card → Finset α := fun k => X (emb k) \ S
                        have hYcard : ∀ k, (Y k).card ≤ t - S.card := by
                          intro k
                          have hmem : emb k ∈ Iof S := Finset.orderEmbOfFin_mem (Iof S) rfl k
                          have hinter : X (emb k) ∩ X0 = S := (Finset.mem_filter.mp hmem).2.2
                          have hsub : S ⊆ X (emb k) := by
                            intro x hx
                            rw [← hinter] at hx
                            exact (Finset.mem_inter.mp hx).1
                          have h1 : (Y k).card = (X (emb k)).card - S.card :=
                            Finset.card_sdiff_of_subset hsub
                          have h2 : (X (emb k)).card ≤ t := hcard (emb k)
                          omega
                        have hm_lt : (t - S.card) + (p''' + 2) < m := by
                          have hsum' : t + (p''' + 3) ≤ m := hsum
                          omega
                        have hgt' : ((p''' + 2) - 1) ^ ((t - S.card) + 1) < (Iof S).card := by
                          simpa [show p''' + 2 - 1 = p''' + 1 by omega] using hbig'
                        obtain ⟨idx', core', hmono', hcore', _, hinter'⟩ :=
                          ih ((t - S.card) + (p''' + 2)) hm_lt (t - S.card) (p''' + 2)
                            (Iof S).card le_rfl Y hYcard hgt'
                        apply hno
                        let idx : Fin (p''' + 3) → Fin n :=
                          Fin.cons ⟨0, hn_pos⟩ (fun i => emb (idx' i))
                        refine ⟨idx, core' ∪ S, ?_, ?_, fun i => hcard (idx i), ?_⟩
                        · intro i j hij
                          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                            · exfalso; exact lt_irrefl 0 hij
                            · have hmem : emb (idx' j') ∈ Iof S :=
                                Finset.orderEmbOfFin_mem (Iof S) rfl (idx' j')
                              exact (Finset.mem_filter.mp hmem).2.1
                          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                            · exfalso; exact Nat.not_lt_zero _ hij
                            · have hlt : i' < j' := Fin.succ_lt_succ_iff.mp hij
                              exact emb.strictMono (hmono' hlt)
                        · have hSX0 : S.card ≤ t :=
                            le_trans (Finset.card_le_card (Finset.mem_powerset.mp hS)) (hcard _)
                          have hun : (core' ∪ S).card ≤ core'.card + S.card :=
                            Finset.card_union_le core' S
                          omega
                        · intro i j hij
                          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                            · exfalso; exact hij rfl
                            · have hmem : emb (idx' j') ∈ Iof S :=
                                Finset.orderEmbOfFin_mem (Iof S) rfl (idx' j')
                              have hinter0 : X (emb (idx' j')) ∩ X0 = S :=
                                (Finset.mem_filter.mp hmem).2.2
                              have hsub_eq : X (idx 0) ∩ X (idx j'.succ) = S := by
                                dsimp only [idx, Fin.cons_zero, Fin.cons_succ]
                                rw [Finset.inter_comm]
                                exact hinter0
                              rw [hsub_eq]
                              exact Finset.subset_union_right
                          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                            · have hmem : emb (idx' i') ∈ Iof S :=
                                Finset.orderEmbOfFin_mem (Iof S) rfl (idx' i')
                              have hinter0 : X (emb (idx' i')) ∩ X0 = S :=
                                (Finset.mem_filter.mp hmem).2.2
                              have hsub_eq : X (idx i'.succ) ∩ X (idx 0) = S := by
                                dsimp only [idx, Fin.cons_zero, Fin.cons_succ]
                                exact hinter0
                              rw [hsub_eq]
                              exact Finset.subset_union_right
                            · have hij'' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
                              have hsub_y := hinter' i' j' hij''
                              intro x hx
                              rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
                              by_cases hxS : x ∈ S
                              · exact Finset.mem_union_right _ hxS
                              · have hy1 : x ∈ Y (idx' i') := Finset.mem_sdiff.mpr ⟨hx1, hxS⟩
                                have hy2 : x ∈ Y (idx' j') := Finset.mem_sdiff.mpr ⟨hx2, hxS⟩
                                exact Finset.mem_union_left _
                                  (hsub_y (Finset.mem_inter.mpr ⟨hy1, hy2⟩))
                      -- Partition `{k : Fin n | 0 < k.val}` across `S ∈ X0.powerset`.
                      have hpart : (Finset.univ.filter fun k : Fin n => 0 < k.val) =
                          X0.powerset.biUnion Iof := by
                        ext k
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                          Finset.mem_powerset, Iof]
                        constructor
                        · intro hk
                          exact ⟨X k ∩ X0, Finset.inter_subset_right, hk, rfl⟩
                        · rintro ⟨S, _, hk, _⟩
                          exact hk
                      have hdisj : (X0.powerset : Set (Finset α)).PairwiseDisjoint Iof := by
                        intro S₁ _ S₂ _ hne
                        dsimp [Function.onFun]
                        rw [Finset.disjoint_left]
                        intro k hk1 hk2
                        simp only [Iof, Finset.mem_filter] at hk1 hk2
                        exact hne (hk1.2.2.symm.trans hk2.2.2)
                      have hcard_pos : (Finset.univ.filter fun k : Fin n => 0 < k.val).card =
                          n - 1 := by
                        have huniv : Finset.univ =
                            insert (⟨0, hn_pos⟩ : Fin n)
                              (Finset.univ.filter fun k : Fin n => 0 < k.val) := by
                          ext k
                          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
                            true_and, true_iff]
                          by_cases hk0 : k.val = 0
                          · left; exact Fin.ext hk0
                          · right; omega
                        have hnot : (⟨0, hn_pos⟩ : Fin n) ∉
                            (Finset.univ.filter fun k : Fin n => 0 < k.val) := by
                          simp
                        have hsum_univ := congrArg Finset.card huniv
                        rw [Finset.card_univ, Fintype.card_fin,
                          Finset.card_insert_of_notMem hnot] at hsum_univ
                        omega
                      have hn_eq : n = 1 + ∑ S ∈ X0.powerset, (Iof S).card := by
                        have hsum_bi := Finset.card_biUnion hdisj
                        rw [← hpart, hcard_pos] at hsum_bi
                        omega
                      have hn_le : n ≤ 1 + ∑ S ∈ X0.powerset, (p''' + 1) ^ (t - S.card + 1) := by
                        have hs : ∑ S ∈ X0.powerset, (Iof S).card ≤
                            ∑ S ∈ X0.powerset, (p''' + 1) ^ (t - S.card + 1) :=
                          Finset.sum_le_sum fun S hS => hbucket_le S hS
                        omega
                      have hsum_bound :
                          ∑ S ∈ X0.powerset, (p''' + 1) ^ (t - S.card + 1) =
                            (p''' + 1) * (p''' + 1) ^ (t - X0.card) * (p''' + 2) ^ X0.card := by
                        have hterm : ∀ S ∈ X0.powerset,
                            (p''' + 1) ^ (t - S.card + 1) =
                              (p''' + 1) * (p''' + 1) ^ (t - X0.card) *
                                (p''' + 1) ^ (X0.card - S.card) := by
                          intro S hS
                          have hSle : S.card ≤ X0.card :=
                            Finset.card_le_card (Finset.mem_powerset.mp hS)
                          have hX0le : X0.card ≤ t := hcard ⟨0, hn_pos⟩
                          rw [show t - S.card + 1 = 1 + (t - X0.card) + (X0.card - S.card) by omega,
                            Nat.pow_add, Nat.pow_add, pow_one]
                        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_sub_card]
                      have hX0le : X0.card ≤ t := hcard ⟨0, hn_pos⟩
                      have hpow_le : (p''' + 1) ^ (t - X0.card) ≤ (p''' + 2) ^ (t - X0.card) :=
                        Nat.pow_le_pow_left (by omega) _
                      have hprod_le :
                          (p''' + 1) * (p''' + 1) ^ (t - X0.card) * (p''' + 2) ^ X0.card ≤
                            (p''' + 1) * (p''' + 2) ^ t := by
                        calc
                          (p''' + 1) * (p''' + 1) ^ (t - X0.card) * (p''' + 2) ^ X0.card
                              ≤ (p''' + 1) * (p''' + 2) ^ (t - X0.card) * (p''' + 2) ^ X0.card :=
                                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
                          _ = (p''' + 1) * ((p''' + 2) ^ (t - X0.card) * (p''' + 2) ^ X0.card) := by
                                  ring
                          _ = (p''' + 1) * (p''' + 2) ^ t := by
                                  rw [← Nat.pow_add, show t - X0.card + X0.card = t by omega]
                      have h1_le : 1 ≤ (p''' + 2) ^ t := Nat.one_le_pow t (p''' + 2) (by omega)
                      have hfinal : n ≤ (p''' + 2) ^ (t + 1) := by
                        calc
                          n ≤ 1 + ∑ S ∈ X0.powerset, (p''' + 1) ^ (t - S.card + 1) := hn_le
                          _ = 1 + (p''' + 1) * (p''' + 1) ^ (t - X0.card) * (p''' + 2) ^ X0.card := by
                                rw [hsum_bound]
                          _ ≤ 1 + (p''' + 1) * (p''' + 2) ^ t := Nat.add_le_add_left hprod_le 1
                          _ ≤ (p''' + 2) ^ t + (p''' + 1) * (p''' + 2) ^ t :=
                                Nat.add_le_add_right h1_le _
                          _ = (p''' + 2) ^ (t + 1) := by rw [pow_succ']; ring
                      have hgt'' : (p''' + 2) ^ (t + 1) < n := by
                        simpa [show p''' + 3 - 1 = p''' + 2 by omega] using hgt
                      omega

/-- Injective even embedding `a ↦ 2 * a` used to separate original cell addresses from dummy
padding addresses. -/
def origAddr (a : ℕ) : ℕ := 2 * a

/-- Disjoint odd dummy cell address `(k, r) ↦ 2 * (k * t + r) + 1` used to pad each petal `k`
to exact size `t`. -/
def dummyAddr (t k r : ℕ) : ℕ := 2 * (k * t + r) + 1

/-- `origAddr` is injective. -/
theorem origAddr_injective : Function.Injective origAddr := fun _ _ h => by
  unfold origAddr at h; omega

/-- `dummyAddr t k r` is never equal to `origAddr a`. -/
theorem dummyAddr_ne_origAddr (t k r a : ℕ) : dummyAddr t k r ≠ origAddr a := by
  unfold dummyAddr origAddr; omega

/-- `dummyAddr t k` is injective in `(k, r)` for `r < t`. -/
theorem dummyAddr_inj {t k₁ r₁ k₂ r₂ : ℕ} (hr₁ : r₁ < t) (hr₂ : r₂ < t)
    (h : dummyAddr t k₁ r₁ = dummyAddr t k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  unfold dummyAddr at h
  have hmul : k₁ * t + r₁ = k₂ * t + r₂ := by omega
  have hq : (k₁ * t + r₁) / t = (k₂ * t + r₂) / t := congrArg (· / t) hmul
  have hr : (k₁ * t + r₁) % t = (k₂ * t + r₂) % t := congrArg (· % t) hmul
  rw [Nat.mul_comm k₁ t, Nat.mul_comm k₂ t,
      Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr₁,
      Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr₂] at hq
  simp only [Nat.add_zero] at hq
  rw [Nat.mul_comm k₁ t, Nat.mul_comm k₂ t,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hr
  exact ⟨hq, hr⟩

/-- Pad each petal `X k : Finset ℕ` (`(X k).card ≤ t`) with distinct dummy odd addresses so that
every padded petal `padToSize X t k` has exact cardinality `t`. -/
def padToSize {n : ℕ} (X : Fin n → Finset ℕ) (t : ℕ) (k : Fin n) : Finset ℕ :=
  (X k).image origAddr ∪
    (Finset.range (t - (X k).card)).image (fun r => dummyAddr t k.val r)

/-- Every padded petal `padToSize X t k` has exact cardinality `t` whenever `(X k).card ≤ t`. -/
theorem padToSize_card {n t : ℕ} (X : Fin n → Finset ℕ)
    (hcard : ∀ k : Fin n, (X k).card ≤ t) (k : Fin n) :
    (padToSize X t k).card = t := by
  unfold padToSize
  have hdisj : Disjoint ((X k).image origAddr)
      ((Finset.range (t - (X k).card)).image (fun r => dummyAddr t k.val r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨r, _, hr⟩
    exact dummyAddr_ne_origAddr t k.val r a hr
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ origAddr_injective,
    Finset.card_image_of_injective]
  · rw [Finset.card_range]
    have hk := hcard k
    omega
  · intro r₁ r₂ hr
    dsimp only at hr
    unfold dummyAddr at hr
    set kt := k.val * t
    have hadd : kt + r₁ = kt + r₂ := by omega
    exact Nat.add_left_cancel hadd

/-- **Uniform-Size Flower Lemma Corollary (`nr18_lemma9_flower_lemma_uniform`):**
Padding sets `X : Fin n → Finset ℕ` of size at most `t` via `padToSize X t` produces a uniform
`t`-flower with `p` petals whenever `n > (p - 1) ^ (t + 1)` (whose unpadded sets also form a
`t`-flower on `ℕ`). -/
theorem nr18_lemma9_flower_lemma_uniform (t p n : ℕ) (X : Fin n → Finset ℕ)
    (hcard : ∀ k : Fin n, (X k).card ≤ t) (hgt : (p - 1) ^ (t + 1) < n) :
    IsUniformFlower (padToSize X t) t p := by
  obtain ⟨idx, core, hmono, hcore, _, hinter⟩ := nr18_lemma9_flower_lemma t p n X hcard hgt
  refine ⟨idx, core.image origAddr, hmono, ?_, fun i => padToSize_card X hcard (idx i), ?_⟩
  · exact le_trans Finset.card_image_le hcore
  · intro i j hij x hx
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    unfold padToSize at hx1 hx2
    rcases Finset.mem_union.mp hx1 with hx1o | hx1d <;>
      rcases Finset.mem_union.mp hx2 with hx2o | hx2d
    · rcases Finset.mem_image.mp hx1o with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hx2o with ⟨a₂, ha₂, haeq⟩
      have h12 : a₂ = a₁ := origAddr_injective haeq
      subst h12
      exact Finset.mem_image_of_mem origAddr
        (hinter i j hij (Finset.mem_inter.mpr ⟨ha₁, ha₂⟩))
    · rcases Finset.mem_image.mp hx1o with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2d with ⟨r, _, hr⟩
      exact False.elim (dummyAddr_ne_origAddr t (idx j).val r a hr)
    · rcases Finset.mem_image.mp hx1d with ⟨r, _, hr⟩
      rcases Finset.mem_image.mp hx2o with ⟨a, _, ha⟩
      exact False.elim (dummyAddr_ne_origAddr t (idx i).val r a (hr.trans ha.symm))
    · rcases Finset.mem_image.mp hx1d with ⟨r₁, hr₁, hr₁eq⟩
      rcases Finset.mem_image.mp hx2d with ⟨r₂, hr₂, hr₂eq⟩
      have hlt1 : r₁ < t - (X (idx i)).card := Finset.mem_range.mp hr₁
      have hlt2 : r₂ < t - (X (idx j)).card := Finset.mem_range.mp hr₂
      have heq := dummyAddr_inj (by omega : r₁ < t) (by omega : r₂ < t) (hr₁eq.trans hr₂eq.symm)
      exfalso
      exact hij (hmono.injective (Fin.ext heq.1))

end FlowerLemma

/-! ## Section 2: Logarithmic Inversion (`Prop 6`) & Binomial Entropy Bounds (`Prop 7`) -/

section Prop6And7

/-- **NR18 Proposition 6 (`nr18_prop6_log_inversion`):**
For every `a, b, c > 1` with `2 ≤ b * c` (ensuring `log₂ c + log₂ b ≥ 1`, so
`log₂(log₂ c + log₂ b) ≥ 0`), if `a * log₂(a * b) ≥ c`, then `a ≥ c / (log₂ c + log₂ b)`. -/
theorem nr18_prop6_log_inversion {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hbc : 2 ≤ b * c)
    (hineq : c ≤ a * log2 (a * b)) :
    c / (log2 c + log2 b) ≤ a := by
  by_contra hlt
  have hlt' : a < c / (log2 c + log2 b) := lt_of_not_ge hlt
  have hlogc_pos : 0 < log2 c := by
    unfold log2
    exact div_pos (Real.log_pos hc) log_two_pos
  have hlogb_pos : 0 < log2 b := by
    unfold log2
    exact div_pos (Real.log_pos hb) log_two_pos
  have hden_pos : 0 < log2 c + log2 b := add_pos hlogc_pos hlogb_pos
  have hden_ge_one : 1 ≤ log2 c + log2 b := by
    have hlogbc : 1 ≤ log2 (b * c) := by
      rw [← log2_two]
      exact log2_le_log2 (by norm_num) hbc
    rw [log2_mul (by linarith) (by linarith)] at hlogbc
    linarith
  have hlog_den_nonneg : 0 ≤ log2 (log2 c + log2 b) := log2_nonneg hden_ge_one
  have hab_lt : a * b < c * b / (log2 c + log2 b) := by
    calc
      a * b < (c / (log2 c + log2 b)) * b := mul_lt_mul_of_pos_right hlt' (by linarith)
      _ = c * b / (log2 c + log2 b) := by ring
  have hlog_ab_lt : log2 (a * b) < log2 c + log2 b - log2 (log2 c + log2 b) := by
    have hab_pos : 0 < a * b := mul_pos (by linarith) (by linarith)
    have hcb_pos : 0 < c * b := mul_pos (by linarith) (by linarith)
    have hlt_log : log2 (a * b) < log2 (c * b / (log2 c + log2 b)) := by
      unfold log2
      exact div_lt_div_of_pos_right (Real.log_lt_log hab_pos hab_lt) log_two_pos
    have hdiv_eq : log2 (c * b / (log2 c + log2 b)) = log2 c + log2 b - log2 (log2 c + log2 b) := by
      rw [log2_div (ne_of_gt hcb_pos) (ne_of_gt hden_pos),
        log2_mul (by linarith) (by linarith)]
    linarith
  have hlog_ab_pos : 0 < log2 (a * b) := by
    unfold log2
    have hab1 : 1 < a * b := by nlinarith
    exact div_pos (Real.log_pos hab1) log_two_pos
  have hprod_lt : a * log2 (a * b) <
      (c / (log2 c + log2 b)) * (log2 c + log2 b - log2 (log2 c + log2 b)) := by
    calc
      a * log2 (a * b) < (c / (log2 c + log2 b)) * log2 (a * b) :=
          mul_lt_mul_of_pos_right hlt' hlog_ab_pos
      _ < (c / (log2 c + log2 b)) * (log2 c + log2 b - log2 (log2 c + log2 b)) :=
          mul_lt_mul_of_pos_left hlog_ab_lt (div_pos (by linarith) hden_pos)
  have hrhs_le : (c / (log2 c + log2 b)) * (log2 c + log2 b - log2 (log2 c + log2 b)) ≤ c := by
    have hsub : log2 c + log2 b - log2 (log2 c + log2 b) ≤ log2 c + log2 b := by linarith
    calc
      (c / (log2 c + log2 b)) * (log2 c + log2 b - log2 (log2 c + log2 b))
          ≤ (c / (log2 c + log2 b)) * (log2 c + log2 b) :=
              mul_le_mul_of_nonneg_left hsub (div_nonneg (by linarith) (le_of_lt hden_pos))
      _ = c := div_mul_cancel₀ c (ne_of_gt hden_pos)
  linarith

/-- Elementary integer binomial upper bound: `Nat.choose a z ≤ a ^ z` for all `a, z : ℕ`. -/
theorem nr18_prop7_choose_le_pow (a z : ℕ) : Nat.choose a z ≤ a ^ z := by
  by_cases hz : z = 0
  · subst hz; simp
  have hfac_pos : 0 < z.factorial := Nat.factorial_pos z
  have hmul : Nat.choose a z * z.factorial = a.descFactorial z := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hdesc : a.descFactorial z ≤ a ^ z := by
    clear hmul hz hfac_pos
    induction z with
    | zero => simp
    | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le a k) ih
  have hle1 : Nat.choose a z ≤ Nat.choose a z * z.factorial := Nat.le_mul_of_pos_right _ hfac_pos
  exact le_trans hle1 (hmul ▸ hdesc)

/-- Base-2 logarithmic bound `log₂ (choose a z) ≤ z * log₂ a` for `1 ≤ a` and `z ≤ a`. -/
theorem nr18_prop7_log2_choose_le {a z : ℕ} (_ha : 1 ≤ a) (hza : z ≤ a) :
    log2 (Nat.choose a z : ℝ) ≤ (z : ℝ) * log2 (a : ℝ) := by
  have hc_pos : (0 : ℝ) < (Nat.choose a z : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hza)
  have hle : (Nat.choose a z : ℝ) ≤ ((a : ℝ) ^ z) := by
    exact_mod_cast nr18_prop7_choose_le_pow a z
  calc
    log2 (Nat.choose a z : ℝ) ≤ log2 ((a : ℝ) ^ z) := log2_le_log2 hc_pos hle
    _ = (z : ℝ) * log2 (a : ℝ) := log2_pow (a : ℝ) z

/-- Binary-entropy binomial upper bound: for `1 ≤ a` and `z ≤ a`,
`(Nat.choose a z : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * binEntropy ((z : ℝ) / (a : ℝ)))`. -/
theorem nr18_prop7_choose_le_two_pow_binEntropy {a z : ℕ} (ha : 1 ≤ a) (hza : z ≤ a) :
    (Nat.choose a z : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * binEntropy ((z : ℝ) / (a : ℝ))) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  by_cases hza_eq : z = a
  · rw [hza_eq]
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self ha_ne]
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz0)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (z : ℝ) / (a : ℝ)
  have hp_pos : 0 < p := div_pos hz_pos ha_pos
  have hp_lt_one : p < 1 := (div_lt_one ha_pos).mpr (Nat.cast_lt.mpr (by omega))
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have h1mp_eq : 1 - p = ((a - z : ℕ) : ℝ) / (a : ℝ) := by
    rw [Nat.cast_sub hza]
    dsimp only [p]
    field_simp [ne_of_gt ha_pos]
  have hbinom_one : ((p + (1 - p)) ^ a : ℝ) = 1 := by simp
  have hterm_le : (Nat.choose a z : ℝ) * p ^ z * (1 - p) ^ (a - z) ≤ 1 := by
    have hmem : z ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hza)
    have hsingle := Finset.single_le_sum
      (f := fun k => p ^ k * (1 - p) ^ (a - k) * (Nat.choose a k : ℝ))
      (fun k _ => by positivity) hmem
    calc
      (Nat.choose a z : ℝ) * p ^ z * (1 - p) ^ (a - z)
          = p ^ z * (1 - p) ^ (a - z) * (Nat.choose a z : ℝ) := by ring
      _ ≤ ∑ k ∈ Finset.range (a + 1), p ^ k * (1 - p) ^ (a - k) * (Nat.choose a k : ℝ) := hsingle
      _ = (p + (1 - p)) ^ a := (add_pow p (1 - p) a).symm
      _ = 1 := hbinom_one
  have hpow_eq : p ^ z * (1 - p) ^ (a - z) =
      (2 : ℝ) ^ (-((a : ℝ) * binEntropy p)) := by
    have hlog_eq : log2 (p ^ z * (1 - p) ^ (a - z)) = -((a : ℝ) * binEntropy p) := by
      rw [log2_mul (pow_ne_zero z (ne_of_gt hp_pos)) (pow_ne_zero (a - z) (ne_of_gt h1mp_pos)),
        log2_pow, log2_pow]
      unfold binEntropy negMulLog2
      simp only [not_le.mpr hp_pos, not_le.mpr h1mp_pos, ite_false]
      have hz_eq : (z : ℝ) = (a : ℝ) * p := by simp [p]; field_simp [ne_of_gt ha_pos]
      have haz_eq : ((a - z : ℕ) : ℝ) = (a : ℝ) * (1 - p) := by
        rw [h1mp_eq]; field_simp [ne_of_gt ha_pos]
      rw [hz_eq, haz_eq]
      ring
    have hpos_prod : 0 < p ^ z * (1 - p) ^ (a - z) :=
      mul_pos (pow_pos hp_pos z) (pow_pos h1mp_pos (a - z))
    have hrpow : (2 : ℝ) ^ log2 (p ^ z * (1 - p) ^ (a - z)) = p ^ z * (1 - p) ^ (a - z) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      unfold log2
      have hmul : Real.log 2 * (Real.log (p ^ z * (1 - p) ^ (a - z)) / Real.log 2) =
          Real.log (p ^ z * (1 - p) ^ (a - z)) := by
        field_simp [log_two_ne_zero]
      rw [hmul, Real.exp_log hpos_prod]
    rw [← hlog_eq, hrpow]
  have hprod : (Nat.choose a z : ℝ) * (2 : ℝ) ^ (-((a : ℝ) * binEntropy p)) ≤ 1 := by
    have heq : (Nat.choose a z : ℝ) * (p ^ z * (1 - p) ^ (a - z)) =
        (Nat.choose a z : ℝ) * p ^ z * (1 - p) ^ (a - z) := by ring
    rw [← hpow_eq, heq]
    exact hterm_le
  have hpos_rpow : 0 < (2 : ℝ) ^ ((a : ℝ) * binEntropy p) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul_pos := mul_le_mul_of_nonneg_right hprod (le_of_lt hpos_rpow)
  have hcancel : (2 : ℝ) ^ (-((a : ℝ) * binEntropy p)) * (2 : ℝ) ^ ((a : ℝ) * binEntropy p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  rw [mul_assoc, hcancel, mul_one, one_mul] at hmul_pos
  exact hmul_pos

/-- Exponential binomial upper bound: `(choose a z : ℝ) * z ^ z ≤ (Real.exp 1 * a) ^ z`. -/
theorem nr18_prop7_choose_mul_pow_le_exp_pow (a z : ℕ) :
    (Nat.choose a z : ℝ) * (z : ℝ) ^ z ≤ (Real.exp 1 * (a : ℝ)) ^ z := by
  by_cases hza : z ≤ a
  · have hch_fac : (Nat.choose a z : ℝ) * (z.factorial : ℝ) ≤ (a : ℝ) ^ z := by
      have hnat : Nat.choose a z * z.factorial = a.descFactorial z := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hdesc : a.descFactorial z ≤ a ^ z := by
        clear hnat hza
        induction z with
        | zero => simp
        | succ k ih =>
            rw [Nat.descFactorial_succ, pow_succ']
            exact Nat.mul_le_mul (Nat.sub_le a k) ih
      exact_mod_cast hnat ▸ hdesc
    have hpow_fac : (z : ℝ) ^ z ≤ (z.factorial : ℝ) * Real.exp (z : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg z) (z + 1)
      have hz_mem : z ∈ Finset.range (z + 1) := Finset.mem_range.mpr (Nat.lt_succ_self z)
      have hsingle := Finset.single_le_sum
        (f := fun i => (z : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hz_mem
      have hle : (z : ℝ) ^ z / (z.factorial : ℝ) ≤ Real.exp (z : ℝ) := le_trans hsingle hsum
      have hfac_pos : (0 : ℝ) < (z.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos z)
      linarith [(div_le_iff₀ hfac_pos).mp hle,
        show Real.exp (z : ℝ) * (z.factorial : ℝ) = (z.factorial : ℝ) * Real.exp (z : ℝ) by ring]
    have hexp_pow : Real.exp (z : ℝ) = (Real.exp 1) ^ z := by
      rw [← Real.exp_nat_mul, mul_one]
    calc
      (Nat.choose a z : ℝ) * (z : ℝ) ^ z
          ≤ (Nat.choose a z : ℝ) * ((z.factorial : ℝ) * Real.exp (z : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_fac (Nat.cast_nonneg _)
      _ = ((Nat.choose a z : ℝ) * (z.factorial : ℝ)) * (Real.exp 1) ^ z := by
              rw [hexp_pow]; ring
      _ ≤ (a : ℝ) ^ z * (Real.exp 1) ^ z :=
              mul_le_mul_of_nonneg_right hch_fac (by positivity)
      _ = (Real.exp 1 * (a : ℝ)) ^ z := by rw [← mul_pow, mul_comm]
  · have hzero : Nat.choose a z = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hza)
    simp [hzero]
    positivity

/-- Finite sum bound for subset encoding in `Theorem 3`: for `1 ≤ a` and `z_max ≤ a`,
`∑ z ∈ Finset.range (z_max + 1), Nat.choose a z * 2 ^ z ≤ (a + 1) * (2 * a) ^ z_max`. -/
theorem nr18_prop7_sum_choose_mul_two_pow_le {a z_max : ℕ} (ha : 1 ≤ a) (hzm : z_max ≤ a) :
    ∑ z ∈ Finset.range (z_max + 1), Nat.choose a z * 2 ^ z ≤ (a + 1) * (2 * a) ^ z_max := by
  have h2a_pos : 1 ≤ 2 * a := by omega
  have hterm : ∀ z ∈ Finset.range (z_max + 1),
      Nat.choose a z * 2 ^ z ≤ (2 * a) ^ z_max := by
    intro z hz
    have hzle : z ≤ z_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    calc
      Nat.choose a z * 2 ^ z ≤ a ^ z * 2 ^ z :=
          Nat.mul_le_mul_right _ (nr18_prop7_choose_le_pow a z)
      _ = (2 * a) ^ z := by rw [← Nat.mul_pow, mul_comm]
      _ ≤ (2 * a) ^ z_max := Nat.pow_le_pow_right h2a_pos hzle
  calc
    ∑ z ∈ Finset.range (z_max + 1), Nat.choose a z * 2 ^ z
        ≤ ∑ _z ∈ Finset.range (z_max + 1), (2 * a) ^ z_max := Finset.sum_le_sum hterm
    _ = (z_max + 1) * (2 * a) ^ z_max := by simp
    _ ≤ (a + 1) * (2 * a) ^ z_max := Nat.mul_le_mul_right _ (by omega)

/-- Exact median-chronogram real threshold for `b = 4 * w * t_ins` (`k = w * t_ins ≥ 1`):
`1 - (k + log₂(4 * k + 1)) / (4 * k) ≥ 1 / 6` (holds unconditionally for all `k ≥ 1`, accounting
for the `b + 1` possible subset cardinalities `|S_i| ∈ {0, ..., b}`). -/
theorem median_b_four_threshold_sixth {k b : ℕ} (hk : 1 ≤ k) (hb : 4 * k ≤ b) :
    (1 : ℝ) / 6 ≤ 1 - ((k : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb4 : 4 ≤ b := by omega
  have hlog_le : log2 ((b : ℝ) + 1) ≤ (7 / 12 : ℝ) * (b : ℝ) := by
    have hpow_nat : ∀ n : ℕ, 4 ≤ n → (n + 1) ^ 12 ≤ 128 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
          have h56 : 5 * (m + 2) ≤ 6 * (m + 1) := by omega
          have h56p : (5 * (m + 2)) ^ 12 ≤ (6 * (m + 1)) ^ 12 := Nat.pow_le_pow_left h56 12
          have h6_2 : 6 ^ 2 ≤ 2 * 5 ^ 2 := by decide
          have h6_12 : 6 ^ 12 ≤ 128 * 5 ^ 12 := by
            have h1 : (6 ^ 2) ^ 6 ≤ (2 * 5 ^ 2) ^ 6 := Nat.pow_le_pow_left h6_2 6
            have h2 : 2 ^ 6 ≤ 128 := by decide
            have h3 : (6 ^ 2) ^ 6 = 6 ^ 12 := by rw [← pow_mul]
            have h4 : (2 * 5 ^ 2) ^ 6 = 2 ^ 6 * 5 ^ 12 := by rw [mul_pow, ← pow_mul]
            rw [h3, h4] at h1
            exact le_trans h1 (Nat.mul_le_mul_right _ h2)
          have hstep : (m + 2) ^ 12 ≤ 128 * (m + 1) ^ 12 := by
            have h1 : 5 ^ 12 * (m + 2) ^ 12 ≤ 5 ^ 12 * (128 * (m + 1) ^ 12) := by
              calc
                5 ^ 12 * (m + 2) ^ 12 = (5 * (m + 2)) ^ 12 := by rw [mul_pow]
                _ ≤ (6 * (m + 1)) ^ 12 := h56p
                _ = 6 ^ 12 * (m + 1) ^ 12 := by rw [mul_pow]
                _ ≤ (128 * 5 ^ 12) * (m + 1) ^ 12 := Nat.mul_le_mul_right _ h6_12
                _ = 5 ^ 12 * (128 * (m + 1) ^ 12) := by ring
            exact Nat.le_of_mul_le_mul_left h1 (by positivity : 0 < 5 ^ 12)
          calc
            (m + 1 + 1) ^ 12 ≤ 128 * (m + 1) ^ 12 := hstep
            _ ≤ 128 * 128 ^ m := Nat.mul_le_mul_left 128 ih
            _ = 128 ^ (m + 1) := by rw [pow_succ']
    have hpow_real : ((b : ℝ) + 1) ^ 12 ≤ (2 : ℝ) ^ (7 * b) := by
      have h128 : (128 : ℕ) ^ b = 2 ^ (7 * b) := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
      exact_mod_cast h128 ▸ hpow_nat b hb4
    have hlog_pow : 12 * log2 ((b : ℝ) + 1) ≤ (7 * (b : ℝ)) := by
      have h1 : log2 (((b : ℝ) + 1) ^ 12) ≤ log2 ((2 : ℝ) ^ (7 * b)) :=
        log2_le_log2 (by positivity) hpow_real
      rw [log2_pow] at h1
      have h2eq : ((2 : ℝ) ^ (7 * b)) = (2 : ℝ) ^ ((7 * b : ℕ) : ℤ) := by norm_cast
      rw [h2eq, log2_two_zpow] at h1
      push_cast at h1
      exact h1
    linarith
  have hk_le : (k : ℝ) ≤ (1 / 4 : ℝ) * (b : ℝ) := by
    have : (4 : ℝ) * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hnum_le : (k : ℝ) + log2 ((b : ℝ) + 1) ≤ (5 / 6 : ℝ) * (b : ℝ) := by linarith
  have hdiv_le : ((k : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ) ≤ 5 / 6 :=
    (div_le_iff₀ hb_pos).mpr hnum_le
  linarith

/-- Stronger median-chronogram threshold `≥ 1 / 4` whenever `2 ≤ k` (with `b ≥ 4 * k`, so
`b ≥ 8`). -/
theorem median_b_four_threshold_quarter {k b : ℕ} (hk : 2 ≤ k) (hb : 4 * k ≤ b) :
    (1 : ℝ) / 4 ≤ 1 - ((k : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb8 : 8 ≤ b := by omega
  have hlog_le : log2 ((b : ℝ) + 1) ≤ (1 / 2 : ℝ) * (b : ℝ) := by
    have hpow_nat : ∀ n : ℕ, 8 ≤ n → (n + 1) ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
          have h56 : 8 * (m + 2) ≤ 9 * (m + 1) := by omega
          have hsq : 64 * (m + 2) ^ 2 ≤ 81 * (m + 1) ^ 2 := by
            have := Nat.pow_le_pow_left h56 2
            simpa [mul_pow] using this
          have h81 : 81 ≤ 2 * 64 := by decide
          have hstep : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by
            have h1 : 64 * (m + 2) ^ 2 ≤ (2 * 64) * (m + 1) ^ 2 :=
              le_trans hsq (Nat.mul_le_mul_right _ h81)
            have h2 : 64 * (m + 2) ^ 2 ≤ 64 * (2 * (m + 1) ^ 2) := by linarith
            exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 64)
          calc
            (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := hstep
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by rw [pow_succ']
    have hpow_real : ((b : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ b := by exact_mod_cast hpow_nat b hb8
    have h1 : log2 (((b : ℝ) + 1) ^ 2) ≤ log2 ((2 : ℝ) ^ b) :=
      log2_le_log2 (by positivity) hpow_real
    rw [log2_pow] at h1
    have h2eq : (2 : ℝ) ^ b = (2 : ℝ) ^ (b : ℤ) := by norm_cast
    rw [h2eq, log2_two_zpow] at h1
    push_cast at h1
    linarith
  have hk_le : (k : ℝ) ≤ (1 / 4 : ℝ) * (b : ℝ) := by
    have : (4 : ℝ) * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hnum_le : (k : ℝ) + log2 ((b : ℝ) + 1) ≤ (3 / 4 : ℝ) * (b : ℝ) := by linarith
  have hdiv_le : ((k : ℝ) + log2 ((b : ℝ) + 1)) / (b : ℝ) ≤ 3 / 4 :=
    (div_le_iff₀ hb_pos).mpr hnum_le
  linarith

/-- Predecessor `a ≥ 32` threshold: for all `a ≥ 32`, `log₂(a + 1) ≤ a / 4` (giving
`a / 2 - log₂(a + 1) ≥ a / 4`), and `2 * log₂ a ≤ (5 / 16) * a` (giving
`a / 2 - 2 * log₂ a ≥ (3 / 16) * a`). -/
theorem pred_a_thirtytwo_threshold {a : ℕ} (ha : 32 ≤ a) :
    log2 ((a : ℝ) + 1) ≤ (a : ℝ) / 4 ∧
    2 * log2 (a : ℝ) ≤ (5 / 16 : ℝ) * (a : ℝ) := by
  have hpow4_all : ∀ n : ℕ, 32 ≤ n → (n + 1) ^ 4 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        have h1 : (32 + 1) ^ 4 ≤ 64 ^ 4 := Nat.pow_le_pow_left (by decide) 4
        have h2 : 64 ^ 4 = 2 ^ 24 := by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
        have h3 : 2 ^ 24 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by decide)
        omega
    | succ m hm ih =>
        have h33 : 32 * (m + 2) ≤ 33 * (m + 1) := by omega
        have hpow : (32 * (m + 2)) ^ 4 ≤ (33 * (m + 1)) ^ 4 := Nat.pow_le_pow_left h33 4
        have h33_4 : 33 ^ 4 ≤ 2 * 32 ^ 4 := by decide
        have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
          have h1 : 32 ^ 4 * (m + 2) ^ 4 ≤ 32 ^ 4 * (2 * (m + 1) ^ 4) := by
            calc
              32 ^ 4 * (m + 2) ^ 4 = (32 * (m + 2)) ^ 4 := by rw [mul_pow]
              _ ≤ (33 * (m + 1)) ^ 4 := hpow
              _ = 33 ^ 4 * (m + 1) ^ 4 := by rw [mul_pow]
              _ ≤ (2 * 32 ^ 4) * (m + 1) ^ 4 := Nat.mul_le_mul_right _ h33_4
              _ = 32 ^ 4 * (2 * (m + 1) ^ 4) := by ring
          exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 32 ^ 4)
        calc
          (m + 1 + 1) ^ 4 ≤ 2 * (m + 1) ^ 4 := hstep
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ']
  have ha_pow4 : ((a : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ a := by exact_mod_cast hpow4_all a ha
  have hlog1 : log2 (((a : ℝ) + 1) ^ 4) ≤ log2 ((2 : ℝ) ^ a) :=
    log2_le_log2 (by positivity) ha_pow4
  rw [log2_pow, show (2 : ℝ) ^ a = (2 : ℝ) ^ (a : ℤ) by norm_cast, log2_two_zpow] at hlog1
  push_cast at hlog1
  have h1 : log2 ((a : ℝ) + 1) ≤ (a : ℝ) / 4 := by linarith
  have hpow32_all : ∀ n : ℕ, 32 ≤ n → n ^ 32 ≤ 2 ^ (5 * n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul]
    | succ m hm ih =>
        have h33 : 32 * (m + 1) ≤ 33 * m := by omega
        have hpow : (32 * (m + 1)) ^ 32 ≤ (33 * m) ^ 32 := Nat.pow_le_pow_left h33 32
        have h33_4 : 4 * 33 ^ 4 ≤ 5 * 32 ^ 4 := by decide
        have h33_32 : 4 ^ 8 * 33 ^ 32 ≤ 5 ^ 8 * 32 ^ 32 := by
          have h8 := Nat.pow_le_pow_left h33_4 8
          simp only [mul_pow, ← pow_mul] at h8
          exact h8
        have h5_8 : 5 ^ 8 ≤ 32 * 4 ^ 8 := by decide
        have hstep33 : 33 ^ 32 ≤ 32 * 32 ^ 32 := by
          have h1 : 4 ^ 8 * 33 ^ 32 ≤ 4 ^ 8 * (32 * 32 ^ 32) := by
            calc
              4 ^ 8 * 33 ^ 32 ≤ 5 ^ 8 * 32 ^ 32 := h33_32
              _ ≤ (32 * 4 ^ 8) * 32 ^ 32 := Nat.mul_le_mul_right _ h5_8
              _ = 4 ^ 8 * (32 * 32 ^ 32) := by ring
          exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 4 ^ 8)
        have hstep : (m + 1) ^ 32 ≤ 32 * m ^ 32 := by
          have h1' : 32 ^ 32 * (m + 1) ^ 32 ≤ 32 ^ 32 * (32 * m ^ 32) := by
            calc
              32 ^ 32 * (m + 1) ^ 32 = (32 * (m + 1)) ^ 32 := by rw [mul_pow]
              _ ≤ (33 * m) ^ 32 := hpow
              _ = 33 ^ 32 * m ^ 32 := by rw [mul_pow]
              _ ≤ (32 * 32 ^ 32) * m ^ 32 := Nat.mul_le_mul_right _ hstep33
              _ = 32 ^ 32 * (32 * m ^ 32) := by ring
          exact Nat.le_of_mul_le_mul_left h1' (by positivity : 0 < 32 ^ 32)
        calc
          (m + 1) ^ 32 ≤ 32 * m ^ 32 := hstep
          _ ≤ 32 * 2 ^ (5 * m) := Nat.mul_le_mul_left 32 ih
          _ = 2 ^ (5 * (m + 1)) := by
              rw [show 5 * (m + 1) = 5 * m + 5 by omega, pow_add, show (32 : ℕ) = 2 ^ 5 by decide]
              ring
  have ha_pow32 : (a : ℝ) ^ 32 ≤ (2 : ℝ) ^ (5 * a) := by exact_mod_cast hpow32_all a ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_32 : log2 ((a : ℝ) ^ 32) ≤ log2 ((2 : ℝ) ^ (5 * a)) :=
    log2_le_log2 (pow_pos ha_pos 32) ha_pow32
  rw [log2_pow, show (2 : ℝ) ^ (5 * a) = (2 : ℝ) ^ ((5 * a : ℕ) : ℤ) by norm_cast,
    log2_two_zpow] at hlog2_32
  push_cast at hlog2_32
  have h2 : 2 * log2 (a : ℝ) ≤ (5 / 16 : ℝ) * (a : ℝ) := by linarith
  exact ⟨h1, h2⟩

/-- For `a ≥ 48`, `2 * log₂ a ≤ a / 4` (hence `a / 2 - 2 * log₂ a ≥ a / 4`). -/
theorem pred_a_fortyeight_threshold {a : ℕ} (ha : 48 ≤ a) :
    2 * log2 (a : ℝ) ≤ (a : ℝ) / 4 := by
  have hpow8_all : ∀ n : ℕ, 48 ≤ n → n ^ 8 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        have h1 : 48 ^ 8 ≤ 64 ^ 8 := Nat.pow_le_pow_left (by decide) 8
        have h2 : 64 ^ 8 = 2 ^ 48 := by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
        exact le_trans h1 (le_of_eq h2)
    | succ m hm ih =>
        have h49 : 48 * (m + 1) ≤ 49 * m := by omega
        have hpow : (48 * (m + 1)) ^ 8 ≤ (49 * m) ^ 8 := Nat.pow_le_pow_left h49 8
        have h49_2 : 10 * 49 ^ 2 ≤ 11 * 48 ^ 2 := by decide
        have h49_8 : 10 ^ 4 * 49 ^ 8 ≤ 11 ^ 4 * 48 ^ 8 := by
          have h4 := Nat.pow_le_pow_left h49_2 4
          simp only [mul_pow, ← pow_mul] at h4
          exact h4
        have h11_4 : 11 ^ 4 ≤ 2 * 10 ^ 4 := by decide
        have hstep49 : 49 ^ 8 ≤ 2 * 48 ^ 8 := by
          have h1 : 10 ^ 4 * 49 ^ 8 ≤ 10 ^ 4 * (2 * 48 ^ 8) := by
            calc
              10 ^ 4 * 49 ^ 8 ≤ 11 ^ 4 * 48 ^ 8 := h49_8
              _ ≤ (2 * 10 ^ 4) * 48 ^ 8 := Nat.mul_le_mul_right _ h11_4
              _ = 10 ^ 4 * (2 * 48 ^ 8) := by ring
          exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 10 ^ 4)
        have hstep : (m + 1) ^ 8 ≤ 2 * m ^ 8 := by
          have h1' : 48 ^ 8 * (m + 1) ^ 8 ≤ 48 ^ 8 * (2 * m ^ 8) := by
            calc
              48 ^ 8 * (m + 1) ^ 8 = (48 * (m + 1)) ^ 8 := by rw [mul_pow]
              _ ≤ (49 * m) ^ 8 := hpow
              _ = 49 ^ 8 * m ^ 8 := by rw [mul_pow]
              _ ≤ (2 * 48 ^ 8) * m ^ 8 := Nat.mul_le_mul_right _ hstep49
              _ = 48 ^ 8 * (2 * m ^ 8) := by ring
          exact Nat.le_of_mul_le_mul_left h1' (by positivity : 0 < 48 ^ 8)
        calc
          (m + 1) ^ 8 ≤ 2 * m ^ 8 := hstep
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ']
  have ha_pow8 : (a : ℝ) ^ 8 ≤ (2 : ℝ) ^ a := by exact_mod_cast hpow8_all a ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog8 : log2 ((a : ℝ) ^ 8) ≤ log2 ((2 : ℝ) ^ a) :=
    log2_le_log2 (pow_pos ha_pos 8) ha_pow8
  rw [log2_pow, show (2 : ℝ) ^ a = (2 : ℝ) ^ (a : ℤ) by norm_cast, log2_two_zpow] at hlog8
  push_cast at hlog8
  linarith

end Prop6And7

/-! ## Section 3: Finite `Finset` Entropy Chain Rule & Conditioning Helpers (`0` `MeasureTheory`) -/

section FiniteEntropyChainRule

/-- **Entropy Invariance Under Injective Post-Composition on Support:**
if `f : α → γ` is injective on the support of `X` under `μ`, then `H[f ∘ X] = H[X]`. -/
theorem entropy_comp_inj_on_support {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (μ : FinDist Ω) (X : Ω → α) (f : α → γ)
    (hinj : ∀ ω₁ ω₂, 0 < μ.prob ω₁ → 0 < μ.prob ω₂ → f (X ω₁) = f (X ω₂) → X ω₁ = X ω₂) :
    entropy μ (f ∘ X) = entropy μ X := by
  unfold entropy entropyOf
  let imgX : Finset α := (Finset.univ.filter fun ω => 0 < μ.prob ω).image X
  let imgFX : Finset γ := (Finset.univ.filter fun ω => 0 < μ.prob ω).image (f ∘ X)
  have hmap_zero_X : ∀ a : α, a ∉ imgX → (μ.map X).prob a = 0 := by
    intro a ha
    unfold FinDist.map
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with hX
    · by_contra hne
      have hpos : 0 < μ.prob ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
      exact ha (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hpos⟩, hX⟩)
    · rfl
  have hmap_zero_FX : ∀ c : γ, c ∉ imgFX → (μ.map (f ∘ X)).prob c = 0 := by
    intro c hc
    unfold FinDist.map
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with hFX
    · by_contra hne
      have hpos : 0 < μ.prob ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
      exact hc (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hpos⟩, hFX⟩)
    · rfl
  have hsum_X : ∑ a : α, negMulLog2 ((μ.map X).prob a) =
      ∑ a ∈ imgX, negMulLog2 ((μ.map X).prob a) := by
    rw [← Finset.sum_subset (Finset.subset_univ imgX)]
    intro a _ ha
    rw [hmap_zero_X a ha, negMulLog2_zero]
  have hsum_FX : ∑ c : γ, negMulLog2 ((μ.map (f ∘ X)).prob c) =
      ∑ c ∈ imgFX, negMulLog2 ((μ.map (f ∘ X)).prob c) := by
    rw [← Finset.sum_subset (Finset.subset_univ imgFX)]
    intro c _ hc
    rw [hmap_zero_FX c hc, negMulLog2_zero]
  rw [hsum_FX, hsum_X]
  symm
  refine Finset.sum_bij (fun a _ => f a) ?_ ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨ω, hω, rfl⟩
    exact Finset.mem_image.mpr ⟨ω, hω, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rcases Finset.mem_image.mp ha₁ with ⟨ω₁, hω₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨ω₂, hω₂, rfl⟩
    exact hinj ω₁ ω₂ (Finset.mem_filter.mp hω₁).2 (Finset.mem_filter.mp hω₂).2 heq
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨ω, hω, rfl⟩
    exact ⟨X ω, Finset.mem_image.mpr ⟨ω, hω, rfl⟩, rfl⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨ω, hω, rfl⟩
    congr 1
    unfold FinDist.map
    refine Finset.sum_congr rfl fun ω' _ => ?_
    dsimp only [Function.comp_apply]
    by_cases hω' : 0 < μ.prob ω'
    · by_cases h1 : X ω' = X ω <;> by_cases h2 : f (X ω') = f (X ω)
      · simp [h1]
      · exact False.elim (h2 (congrArg f h1))
      · exact False.elim (h1 (hinj ω' ω hω' (Finset.mem_filter.mp hω).2 h2))
      · simp [h1, h2]
    · have hz : μ.prob ω' = 0 := le_antisymm (not_lt.mp hω') (μ.nonneg ω')
      split_ifs <;> simp [hz]

/-- Conditional entropy invariance under injective coarsening of the conditioning variable on the
support of `μ`. -/
theorem condEntropy_comp_inj_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (W : Ω → α) (Y : Ω → β) (g : β → γ)
    (hinj : ∀ ω₁ ω₂, 0 < μ.prob ω₁ → 0 < μ.prob ω₂ → g (Y ω₁) = g (Y ω₂) → Y ω₁ = Y ω₂) :
    condEntropy μ W (g ∘ Y) = condEntropy μ W Y := by
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
  have h1 : entropy μ (g ∘ Y) = entropy μ Y := entropy_comp_inj_on_support μ Y g hinj
  have h2 : entropy μ (fun ω => (W ω, (g ∘ Y) ω)) = entropy μ (fun ω => (W ω, Y ω)) := by
    let f : α × β → α × γ := fun p => (p.1, g p.2)
    have hfun : (fun ω => (W ω, (g ∘ Y) ω)) = f ∘ fun ω => (W ω, Y ω) := rfl
    rw [hfun]
    refine entropy_comp_inj_on_support μ (fun ω => (W ω, Y ω)) f ?_
    intro ω₁ ω₂ hω₁ hω₂ heq
    have h1' : W ω₁ = W ω₂ := congrArg Prod.fst heq
    have h2' : g (Y ω₁) = g (Y ω₂) := congrArg Prod.snd heq
    exact Prod.ext h1' (hinj ω₁ ω₂ hω₁ hω₂ h2')
  rw [h1, h2]

/-- **NR18 Proposition 4 (Conditional Chain Rule):**
`H[X₁, X₂ | Y] = H[X₁ | Y] + H[X₂ | (Y, X₁)]`. -/
theorem condEntropy_pair_eq_add {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype β] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β]
    (μ : FinDist Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) :
    condEntropy μ (fun ω => (X₁ ω, X₂ ω)) Y =
      condEntropy μ X₁ Y + condEntropy μ X₂ (fun ω => (Y ω, X₁ ω)) := by
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub,
    condEntropy_eq_entropy_pair_sub]
  let e₁ : (α₁ × α₂) × β ≃ α₂ × (β × α₁) :=
    { toFun := fun p => (p.1.2, (p.2, p.1.1))
      invFun := fun q => ((q.2.2, q.1), q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : α₁ × β ≃ β × α₁ := Equiv.prodComm α₁ β
  have hfun1 : (fun ω => (X₂ ω, (Y ω, X₁ ω))) = e₁ ∘ fun ω => ((X₁ ω, X₂ ω), Y ω) := rfl
  have hfun2 : (fun ω => (Y ω, X₁ ω)) = e₂ ∘ fun ω => (X₁ ω, Y ω) := rfl
  rw [hfun1, hfun2, entropy_comp_equiv, entropy_comp_equiv]
  ring

/-- Helper prefix-mask view of `f : Fin b → Bool` on coordinates `< j`, keeping a non-dependent
finite type `Fin b → Option Bool`. -/
def prefixMask {b : ℕ} (j : ℕ) (f : Fin b → Bool) : Fin b → Option Bool :=
  fun ℓ => if ℓ.val < j then some (f ℓ) else none

/-- Decidable equality for `Fin b → Option Bool`. -/
instance instDecidableEqPrefixMask (b : ℕ) : DecidableEq (Fin b → Option Bool) :=
  Fintype.decidablePiFintype

/-- **Finite `Finset` Entropy Chain Rule (`condEntropy_pi_chain_rule`):**
For any `X : Ω → Fin b → Bool` and conditioning `Y : Ω → β`,
`H[X | Y] = ∑ j : Fin b, H[fun ω => X ω j | fun ω => (Y ω, prefixMask j.val (X ω))]`. -/
theorem condEntropy_pi_chain_rule {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (b : ℕ) (μ : FinDist Ω) (X : Ω → Fin b → Bool) (Y : Ω → β) :
    condEntropy μ X Y =
      ∑ j : Fin b, condEntropy μ (fun ω => X ω j) (fun ω => (Y ω, prefixMask j.val (X ω))) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ b),
      condEntropy μ (fun ω => prefixMask k (X ω)) Y =
        ∑ j : Fin k,
          condEntropy μ (fun ω => X ω ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
            (fun ω => (Y ω, prefixMask j.val (X ω))) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        refine condEntropy_eq_zero_of_det μ Y (fun ω => prefixMask 0 (X ω)) ?_
        refine ⟨fun _ _ => none, fun ω _ => ?_⟩
        ext ℓ
        simp [prefixMask]
    | succ k ih =>
        intro hk
        have hk_le : k ≤ b := Nat.le_of_succ_le hk
        have hk_lt : k < b := hk
        let fpair : (Fin b → Option Bool) × Bool → (Fin b → Option Bool) := fun p ℓ =>
          if ℓ.val = k then some p.2 else p.1 ℓ
        have hcomp_eq : (fun ω => prefixMask (k + 1) (X ω)) =
            fpair ∘ fun ω => (prefixMask k (X ω), X ω ⟨k, hk_lt⟩) := by
          ext ω ℓ
          simp only [Function.comp_apply, fpair, prefixMask]
          by_cases hlt : ℓ.val < k
          · have hne : ℓ.val ≠ k := by omega
            have hlt1 : ℓ.val < k + 1 := by omega
            simp [hlt, hne, hlt1]
          · by_cases heq : ℓ.val = k
            · have hfin : (⟨k, hk_lt⟩ : Fin b) = ℓ := Fin.ext heq.symm
              simp [heq, hfin]
            · have hlt1 : ¬ ℓ.val < k + 1 := by omega
              simp [hlt, heq, hlt1]
        have hinj : ∀ ω₁ ω₂, 0 < μ.prob ω₁ → 0 < μ.prob ω₂ →
            fpair (prefixMask k (X ω₁), X ω₁ ⟨k, hk_lt⟩) =
            fpair (prefixMask k (X ω₂), X ω₂ ⟨k, hk_lt⟩) →
            (prefixMask k (X ω₁), X ω₁ ⟨k, hk_lt⟩) =
            (prefixMask k (X ω₂), X ω₂ ⟨k, hk_lt⟩) := by
          intro ω₁ ω₂ _ _ heq
          have hbit : some (X ω₁ ⟨k, hk_lt⟩) = some (X ω₂ ⟨k, hk_lt⟩) := by
            have h := congrFun heq ⟨k, hk_lt⟩
            simpa [fpair] using h
          have hbit' : X ω₁ ⟨k, hk_lt⟩ = X ω₂ ⟨k, hk_lt⟩ := Option.some.inj hbit
          refine Prod.ext ?_ hbit'
          refine funext fun ℓ => ?_
          by_cases hℓk : ℓ.val = k
          · simp [prefixMask, hℓk]
          · have h := congrFun heq ℓ
            simpa [fpair, hℓk] using h
        have hce_inj : condEntropy μ (fun ω => prefixMask (k + 1) (X ω)) Y =
            condEntropy μ (fun ω => (prefixMask k (X ω), X ω ⟨k, hk_lt⟩)) Y := by
          rw [hcomp_eq, condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
          congr 1
          let fprod : ((Fin b → Option Bool) × Bool) × β → (Fin b → Option Bool) × β :=
            fun p => (fpair p.1, p.2)
          have hfun : (fun ω => (fpair (prefixMask k (X ω), X ω ⟨k, hk_lt⟩), Y ω)) =
              fprod ∘ fun ω => ((prefixMask k (X ω), X ω ⟨k, hk_lt⟩), Y ω) := rfl
          dsimp only [Function.comp_apply]
          rw [hfun]
          refine entropy_comp_inj_on_support μ _ fprod ?_
          intro ω₁ ω₂ hω₁ hω₂ heq
          dsimp only [fprod] at heq
          have ⟨hx, hy⟩ := Prod.mk.inj heq
          exact Prod.ext (hinj ω₁ ω₂ hω₁ hω₂ hx) hy
        rw [hce_inj, condEntropy_pair_eq_add, ih hk_le, Fin.sum_univ_castSucc]
        rfl
  have hb_eq := hstep b le_rfl
  have hmask_eq : (fun ω => prefixMask b (X ω)) =
      (fun f : Fin b → Bool => fun ℓ : Fin b => some (f ℓ)) ∘ X := by
    ext ω ℓ
    simp [prefixMask, ℓ.isLt]
  have hleft : condEntropy μ (fun ω => prefixMask b (X ω)) Y = condEntropy μ X Y := by
    rw [hmask_eq, condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
    congr 1
    let fprod : (Fin b → Bool) × β → (Fin b → Option Bool) × β :=
      fun p => (fun ℓ => some (p.1 ℓ), p.2)
    have hfun : (fun ω => (fun ℓ => some (X ω ℓ), Y ω)) = fprod ∘ fun ω => (X ω, Y ω) := rfl
    dsimp only [Function.comp_apply]
    rw [hfun]
    refine entropy_comp_inj_on_support μ _ fprod ?_
    intro ω₁ ω₂ _ _ heq
    dsimp only [fprod] at heq
    have ⟨hx, hy⟩ := Prod.mk.inj heq
    refine Prod.ext (funext fun ℓ => Option.some.inj (congrFun hx ℓ)) hy
  rw [← hleft, hb_eq]

/-- Clean lower bound: `H[X | W] - H[Z] ≤ H[X | (Z, W)]`. -/
theorem condEntropy_pair_ge_sub {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Z : Ω → β) (W : Ω → γ) :
    condEntropy μ X W - entropy μ Z ≤ condEntropy μ X (fun ω => (Z ω, W ω)) := by
  have h1 : condEntropy μ (fun ω => (X ω, Z ω)) W =
      condEntropy μ X W + condEntropy μ Z (fun ω => (W ω, X ω)) :=
    condEntropy_pair_eq_add μ X Z W
  have h2 : condEntropy μ (fun ω => (Z ω, X ω)) W =
      condEntropy μ Z W + condEntropy μ X (fun ω => (W ω, Z ω)) :=
    condEntropy_pair_eq_add μ Z X W
  have hswap1 : condEntropy μ (fun ω => (X ω, Z ω)) W =
      condEntropy μ (fun ω => (Z ω, X ω)) W := by
    rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
    congr 1
    exact entropy_comp_equiv μ (fun ω => ((Z ω, X ω), W ω))
      { toFun := fun p => ((p.1.2, p.1.1), p.2)
        invFun := fun q => ((q.1.2, q.1.1), q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hswap2 : condEntropy μ X (fun ω => (Z ω, W ω)) =
      condEntropy μ X (fun ω => (W ω, Z ω)) :=
    (condEntropy_comp_equiv_right μ X (fun ω => (Z ω, W ω)) (Equiv.prodComm β γ)).symm
  have hnn : 0 ≤ condEntropy μ Z (fun ω => (W ω, X ω)) :=
    condEntropy_nonneg μ Z (fun ω => (W ω, X ω))
  have hle : condEntropy μ Z W ≤ entropy μ Z := condEntropy_le_entropy μ Z W
  linarith

/-- **Key Chronogram Conditioning Lemma (`condEntropy_le_prob_of_det_on_false`):**
If `E : Ω → Bool` is determined by `Y` on the support of `μ`, and whenever `E ω = false` the
Boolean variable `X ω` is determined by `Y ω`, then `H[X | Y] ≤ Pr[E = true]`. -/
theorem condEntropy_le_prob_of_det_on_false {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (μ : FinDist Ω) (X : Ω → Bool) (Y : Ω → β) (E : Ω → Bool)
    (hE : ∃ g : β → Bool, ∀ ω, 0 < μ.prob ω → E ω = g (Y ω))
    (hX : ∃ f : β → Bool, ∀ ω, 0 < μ.prob ω → E ω = false → X ω = f (Y ω)) :
    condEntropy μ X Y ≤ μ.probEvent (fun ω => E ω = true) := by
  rcases hE with ⟨g, hg⟩
  rcases hX with ⟨f, hf⟩
  rw [condEntropy_eq_sum_condOn]
  have hpt : ∀ y : β,
      (if hy : 0 < (μ.map Y).prob y then (μ.map Y).prob y * entropy (μ.condOn Y y hy) X else 0) ≤
        if g y = true then (μ.map Y).prob y else 0 := by
    intro y
    by_cases hy : 0 < (μ.map Y).prob y
    · by_cases hgy : g y = true
      · simp only [hy, ↓reduceDIte, hgy, ↓reduceIte]
        have hle1 : entropy (μ.condOn Y y hy) X ≤ 1 := entropy_bool_le_one _ _
        simpa using mul_le_mul_of_nonneg_left hle1 (le_of_lt hy)
      · have hgf : g y = false := Bool.eq_false_iff.mpr hgy
        simp only [hy, ↓reduceDIte, hgf, Bool.false_eq_true, ↓reduceIte]
        have hent0 : entropy (μ.condOn Y y hy) X ≤ log2 (({f y} : Finset Bool).card : ℝ) := by
          refine entropy_le_log2_card _ _ {f y} (Finset.singleton_nonempty _) ?_
          intro ω hω
          unfold FinDist.condOn at hω
          dsimp only at hω
          split_ifs at hω with hYy
          · have hωpos : 0 < μ.prob ω := by
              by_contra hle
              have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hle) (μ.nonneg ω)
              rw [h0, zero_div] at hω
              exact lt_irrefl _ hω
            have hEfalse : E ω = false := by rw [hg ω hωpos, hYy, hgf]
            rw [Finset.mem_singleton, hf ω hωpos hEfalse, hYy]
          · exact absurd hω (lt_irrefl _)
        simp only [Finset.card_singleton, Nat.cast_one, log2_one] at hent0
        have h0 : entropy (μ.condOn Y y hy) X = 0 := le_antisymm hent0 (entropy_nonneg _ _)
        rw [h0, mul_zero]
    · simp only [hy, ↓reduceDIte]
      by_cases hgy : g y = true
      · simp [hgy, (μ.map Y).nonneg y]
      · simp [hgy]
  have hsum_le : (∑ y : β, if hy : 0 < (μ.map Y).prob y then
        (μ.map Y).prob y * entropy (μ.condOn Y y hy) X else 0) ≤
      ∑ y : β, if g y = true then (μ.map Y).prob y else 0 :=
    Finset.sum_le_sum fun y _ => hpt y
  have hprob_eq : (∑ y : β, if g y = true then (μ.map Y).prob y else 0) =
      μ.probEvent (fun ω => E ω = true) := by
    unfold FinDist.map FinDist.probEvent
    have hrhs : ∑ y : β, (if g y = true then ∑ ω : Ω, (if Y ω = y then μ.prob ω else 0) else 0) =
        ∑ ω : Ω, (if g (Y ω) = true then μ.prob ω else 0) := by
      have hswap : ∀ y : β,
          (if g y = true then ∑ ω : Ω, (if Y ω = y then μ.prob ω else 0) else 0) =
            ∑ ω : Ω, (if Y ω = y ∧ g y = true then μ.prob ω else 0) := by
        intro y
        by_cases hgy : g y = true
        · simp [hgy]
        · simp [hgy]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hgy : g (Y ω) = true
      · simp only [hgy]
        rw [Finset.sum_eq_single (Y ω)]
        · simp [hgy]
        · intro y _ hy
          simp [Ne.symm hy]
        · intro hnu
          exact False.elim (hnu (Finset.mem_univ _))
      · simp only [hgy]
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with h
        · exfalso; rw [h.1] at hgy; exact hgy h.2
        · rfl
    rw [hrhs]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : 0 < μ.prob ω
    · simp [hg ω hω]
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hω) (μ.nonneg ω)
      simp [h0]
  exact le_trans hsum_le (le_of_eq hprob_eq)

/-- Uniform distribution over `(Fin a → Fin b → Bool) × Fin b` used in the median chronogram. -/
noncomputable def chronogramDist (a b : ℕ) (hb : 0 < b) :
    FinDist ((Fin a → Fin b → Bool) × Fin b) :=
  letI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  FinDist.uniform Finset.univ Finset.univ_nonempty

/-- Constant-fiber pushforward of a uniform distribution on `Finset.univ` is uniform on the
codomain `Finset.univ`, giving exact entropy `log₂ (Fintype.card α)`. -/
theorem entropy_uniform_const_fiber {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq Ω] [Nonempty Ω] [Nonempty α] [DecidableEq α]
    (X : Ω → α) (m : ℕ) (hm : 0 < m)
    (hmul : Fintype.card α * m = Fintype.card Ω)
    (hfiber : ∀ y : α, (Finset.univ.filter fun ω : Ω => X ω = y).card = m) :
    entropy (FinDist.uniform (Finset.univ : Finset Ω) Finset.univ_nonempty) X =
      log2 (Fintype.card α : ℝ) := by
  have hmap : (FinDist.uniform (Finset.univ : Finset Ω) Finset.univ_nonempty).map X =
      FinDist.uniform (Finset.univ : Finset α) Finset.univ_nonempty := by
    ext y
    unfold FinDist.map FinDist.uniform
    dsimp only
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
    have hsum : (∑ ω : Ω, if X ω = y then ((Fintype.card Ω : ℝ))⁻¹ else 0) =
        (m : ℝ) * ((Fintype.card Ω : ℝ))⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, hfiber y, nsmul_eq_mul]
    rw [hsum]
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hΩ_eq : (Fintype.card Ω : ℝ) = (Fintype.card α : ℝ) * (m : ℝ) := by
      exact_mod_cast hmul.symm
    rw [hΩ_eq]
    field_simp [ne_of_gt hcard_pos, ne_of_gt hm_pos]
  unfold entropy
  rw [hmap, entropyOf_uniform]
  simp

/-- In `chronogramDist a b hb`, the matrix coordinate `S_i : Ω → Fin b → Bool` has exact entropy
`b` conditioned on `S_{-i}` (`fun ω (k : {k : Fin a // k ≠ i}) => ω.1 k.1`). -/
theorem condEntropy_chronogram_coord {a b : ℕ} (hb : 0 < b) (i : Fin a) :
    letI : DecidableEq (Fin a → Fin b → Bool) := Fintype.decidablePiFintype
    letI : DecidableEq ({k : Fin a // k ≠ i} → Fin b → Bool) := Fintype.decidablePiFintype
    condEntropy (chronogramDist a b hb)
      (fun ω : (Fin a → Fin b → Bool) × Fin b => ω.1 i)
      (fun ω : (Fin a → Fin b → Bool) × Fin b => fun k : {k : Fin a // k ≠ i} => ω.1 k.1) =
      (b : ℝ) := by
  let _ : DecidableEq (Fin a → Fin b → Bool) := Fintype.decidablePiFintype
  let _ : DecidableEq (Fin b → Bool) := Fintype.decidablePiFintype
  let _ : DecidableEq ({k : Fin a // k ≠ i} → Fin b → Bool) := Fintype.decidablePiFintype
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let _ : Nonempty ((Fin a → Fin b → Bool) × Fin b) := inferInstance
  let μ := chronogramDist a b hb
  let Si : (Fin a → Fin b → Bool) × Fin b → (Fin b → Bool) := fun ω => ω.1 i
  let Smi : (Fin a → Fin b → Bool) × Fin b → ({k : Fin a // k ≠ i} → Fin b → Bool) :=
    fun ω k => ω.1 k.1
  let e : (Fin a → Fin b → Bool) ≃ (Fin b → Bool) × ({k : Fin a // k ≠ i} → Fin b → Bool) :=
    { toFun := fun f => (f i, fun k => f k.1)
      invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
      left_inv := fun f => by ext k r; by_cases h : k = i <;> simp [h]
      right_inv := fun p => by
        ext k r
        · simp
        · simp [k.2] }
  have hcard_Smi : Fintype.card ({k : Fin a // k ≠ i} → Fin b → Bool) = 2 ^ (b * (a - 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_mul, mul_comm]
  have hcard_Si : Fintype.card (Fin b → Bool) = 2 ^ b := by simp
  have ha_pos : 1 ≤ a := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hcard_Ω : Fintype.card ((Fin a → Fin b → Bool) × Fin b) =
      2 ^ b * (2 ^ (b * (a - 1)) * b) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    have hmul_a : b * a = b + b * (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by omega]
      ring
    rw [hmul_a, pow_add]
    ring
  have hpair_ent : entropy μ (fun ω => (Si ω, Smi ω)) =
      log2 (Fintype.card ((Fin b → Bool) × ({k : Fin a // k ≠ i} → Fin b → Bool)) : ℝ) := by
    refine entropy_uniform_const_fiber (fun ω => (Si ω, Smi ω)) b hb ?_ ?_
    · rw [Fintype.card_prod, hcard_Si, hcard_Smi, hcard_Ω]
      ring
    · rintro ⟨x, y⟩
      have hcard_eq : (Finset.univ.filter fun ω : (Fin a → Fin b → Bool) × Fin b =>
          (Si ω, Smi ω) = (x, y)).card = (Finset.univ : Finset (Fin b)).card := by
        refine Finset.card_bij (fun ω _ => ω.2) ?_ ?_ ?_
        · intro ω _; exact Finset.mem_univ _
        · intro ⟨f₁, j₁⟩ h₁ ⟨f₂, j₂⟩ h₂ hj
          dsimp only at hj
          subst hj
          have h1 := (Finset.mem_filter.mp h₁).2
          have h2 := (Finset.mem_filter.mp h₂).2
          have heq_f : e f₁ = e f₂ := Prod.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
            ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
          exact Prod.ext (e.injective heq_f) rfl
        · intro j _
          refine ⟨(e.symm (x, y), j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have he := e.apply_symm_apply (x, y)
          exact Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
      simpa using hcard_eq
  have hsmi_ent : entropy μ Smi =
      log2 (Fintype.card ({k : Fin a // k ≠ i} → Fin b → Bool) : ℝ) := by
    refine entropy_uniform_const_fiber Smi (2 ^ b * b) (Nat.mul_pos (Nat.two_pow_pos b) hb) ?_ ?_
    · rw [hcard_Smi, hcard_Ω]
      ring
    · intro y
      have hcard_eq : (Finset.univ.filter fun ω : (Fin a → Fin b → Bool) × Fin b =>
          Smi ω = y).card = (Finset.univ : Finset ((Fin b → Bool) × Fin b)).card := by
        refine Finset.card_bij (fun ω _ => (Si ω, ω.2)) ?_ ?_ ?_
        · intro ω _; exact Finset.mem_univ _
        · intro ⟨f₁, j₁⟩ h₁ ⟨f₂, j₂⟩ h₂ hp
          have hj : j₁ = j₂ := congrArg Prod.snd hp
          subst hj
          have h1 := (Finset.mem_filter.mp h₁).2
          have h2 := (Finset.mem_filter.mp h₂).2
          have hsi : f₁ i = f₂ i := congrArg Prod.fst hp
          have hsmi : (fun k : {k : Fin a // k ≠ i} => f₁ k.1) = (fun k => f₂ k.1) :=
            h1.trans h2.symm
          have heq_f : e f₁ = e f₂ := Prod.ext hsi hsmi
          exact Prod.ext (e.injective heq_f) rfl
        · rintro ⟨x, j⟩ _
          refine ⟨(e.symm (x, y), j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact (Prod.mk.inj (e.apply_symm_apply (x, y))).2
          · exact Prod.ext (Prod.mk.inj (e.apply_symm_apply (x, y))).1 rfl
      simpa only [Finset.card_univ, Fintype.card_prod, hcard_Si, Fintype.card_fin] using hcard_eq
  rw [condEntropy_eq_entropy_pair_sub, hpair_ent, hsmi_ent, Fintype.card_prod, Nat.cast_mul,
    log2_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    hcard_Si]
  have h2b : log2 ((2 ^ b : ℕ) : ℝ) = (b : ℝ) := by
    push_cast
    rw [show (2 : ℝ) ^ b = (2 : ℝ) ^ (b : ℤ) by norm_cast, log2_two_zpow, Int.cast_natCast]
  linarith

end FiniteEntropyChainRule

end PNP.NR18AlonBoppanaFlowerCore
