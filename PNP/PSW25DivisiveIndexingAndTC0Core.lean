/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PSW25CatalyticCommAndF2RankCore
import PNP.PSW25FullRuzsaSzemerediEqualityCore
import PNP.BCKLS14TransparentRegisterCore
import PNP.BCKLS14CatalyticTC1CompilerCore
import PNP.ThresholdAndNaturalProofsFrontier
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `k`-Divisive Indexing Lower Bounds, Bipartite Amortized BPs, & `s = 3` Catalytic `TC^0` (`PSW '25`, §§5–6)

This module formalizes Sections 5 and 6 of Edward Pyne, Nathan S. Sheffield, and William Wang,
*Catalytic Communication*, *ITCS 2025* (LIPIcs Vol. 325, pp. 79:1–79:24,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.79`) and *ECCC* TR24-188
(`https://eccc.weizmann.ac.il/report/2024/188/`).

## Main Contents

1. **`k`-Separability, `k`-Divisiveness, `Lemmas 7–8`, Inline KST, & `Theorem 4` (`§5`, `[F-PSW25-5]`):**
   - `KSeparable`, `DivisiveBipartite` (`Definitions 9–10`).
   - `lemma7_ind_to_divisive`: extracts a `2 ^ (2 ^ s + s)`-divisive bipartite graph with at least
     `2 ^ (n + c) / (2 ^ s + 1)` edges on `2 ^ c + 2 ^ (c + s * (2 ^ s + 1))` vertices from any
     3-round `s`-clean catalytic protocol for `IND_n`.
   - `lemma8_divisive_kst_free`: proves every `k`-divisive bipartite graph (`1 ≤ k`) is
     `K_{3k^2, 3k^2}`-free.
   - Inline pure-`ℕ` Kővári–Sós–Turán (`kst_bipartite_bound`) via elementary integer Young and
     power-mean inequalities (`nat_sum_pow_le`).
   - Guarded `Theorem 4` (`thm4_indexing_lower_bound`): unconditional lower bound
     `CC_{3,s}(IND_n) ≥ (1 + ε_s) n` for `n ≥ n₀(s)`.
2. **Bipartite Amortized Branching Programs (`§6.1`, `Prop 4`, `Cor 3–4`):**
   - `AmortizedBP` (`Definition 11`), `BipAmortizedBP` (`Definition 12`), and
     `prop4_catProtocol_iff_bipAmortizedBP`.
3. **`[F-PSW25-6]` Four-Fold Refutation & `[P2-PSW25-E7]` `s = 3` Multi-Round `TC^0` Compilation:**
   - Refutes `Algorithm 2 Power` at `k = 1`, `s = 1` `𝔽_p` parity & `C_p` 2-coloring, missing
     `P⁻¹`, and `p ^ m ≠ 2 ^ c`, plus refutes the naive `s = 2` `B₀ ∪ B₁` multi-round sketch.
   - Formalizes the repaired `s = 3` (`8`-state) constant-round (`≤ 2 * 4 ^ (2 * d)`) catalytic
     protocol via block indicators, 3-coloring `h₃`, and `BCKLS14.compileTC` (`P ++ P⁻¹`) for
     arbitrary `LayeredTC` and `TC0Circuit` (`InTC0`) circuits, with an explicit `MAJ_3` witness.
-/

set_option autoImplicit false

namespace PNP.PSW25DivisiveIndexingAndTC0Core

open scoped BigOperators
open Finset PNP.PSW25CatalyticCommAndF2RankCore PNP.PSW25FullRuzsaSzemerediEqualityCore

private theorem card_bitStr_eq (n : ℕ) : Fintype.card (BitStr n) = 2 ^ n := by
  simp [BitStr]

private theorem two_pow_pos (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)

/-! ## Section 1: `k`-Separability, `k`-Divisiveness (`Defs 9–10`), `Lemmas 7–8`, & Inline KST (`Thm 4`) -/

/-- Disjoint edge sets `E₁, E₂ ⊆ L × R` are **`k`-separable** (`Definition 9`) if `E₁ ∪ E₂`
admits a `k`-edge coloring in which no color meets both `E₁` and `E₂`, and every 3-edge
bipartite path whose outer edges have equal color forces the middle edge to share that color. -/
def KSeparable {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E₁ E₂ : Finset (L × R)) (k : ℕ) : Prop :=
  1 ≤ k ∧ Disjoint E₁ E₂ ∧ ∃ color : L × R → Fin k, (∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, color e₁ ≠ color e₂) ∧
      (∀ u₁ u₂ : L, ∀ v₁ v₂ : R, (u₁, v₁) ∈ E₁ ∪ E₂ → (u₂, v₁) ∈ E₁ ∪ E₂ → (u₂, v₂) ∈ E₁ ∪ E₂ →
        color (u₁, v₁) = color (u₂, v₂) → color (u₂, v₁) = color (u₁, v₁))

/-- A bipartite edge set `E ⊆ L × R` is **`k`-divisive** (`Definition 10`) if `E` partitions into
pairwise edge-disjoint matchings `M : Fin m → Finset (L × R)` such that for every `S ⊆ Fin m`,
`⋃ i ∈ S, M i` and `⋃ j ∉ S, M j` are `k`-separable. -/
def DivisiveBipartite {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (M : Fin m → Finset (L × R)), (∀ i, IsBipMatching (M i)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    E = Finset.univ.biUnion M ∧
    (∀ S : Finset (Fin m), KSeparable (S.biUnion M) ((Finset.univ \ S).biUnion M) k)

/-- **Lemma 7 (`IND_n` Protocol → `2 ^ (2 ^ s + s)`-Divisive Graph):**
Any 3-round, `s`-clean, `c`-catalytic protocol computing `IND_n` yields a
`2 ^ (2 ^ s + s)`-divisive bipartite graph on `BitStr c` and `BitStr (c + s * (2 ^ s + 1))`
with at least `2 ^ (n + c) / (2 ^ s + 1)` edges (more precisely, `(2 ^ s + 1) * E.card ≥ 2 ^ (n + c)`). -/
theorem lemma7_ind_to_divisive {n s c : ℕ} (hc : HasCatProtocol (indFn n) 3 s c) :
    ∃ E : Finset (BitStr c × BitStr (c + s * (2 ^ s + 1))), DivisiveBipartite E (2 ^ (2 ^ s + s)) ∧
      2 ^ (n + c) ≤ (2 ^ s + 1) * E.card := by
  classical
  obtain ⟨Q, hbad⟩ := lemma6_sometimes_one_way hc
  let L := BitStr c
  let R := BitStr (c + s * (2 ^ s + 1))
  let M (x : BitStr n) : Finset (L × R) := (Finset.univ.filter fun τ : L => ¬ Q.IsBad (indFn n) x τ).image
      (fun τ => (τ, Q.alpha x τ))
  have hM_match : ∀ x, IsBipMatching (M x) := by
    intro x e₁ h1 e₂ h2 hne
    obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, _, rfl⟩ := Finset.mem_image.mp h2
    have hτne : τ₁ ≠ τ₂ := fun h => hne (by rw [h])
    exact ⟨hτne, fun h => hτne (Q.alpha_inj x h)⟩
  have hM_disj : ∀ x₁ x₂ : BitStr n, x₁ ≠ x₂ → Disjoint (M x₁) (M x₂) := by
    intro x₁ x₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨τ₁, hm₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, hm₂, heq⟩ := Finset.mem_image.mp h2
    have hτ : τ₁ = τ₂ := (congrArg Prod.fst heq).symm
    have hγ : Q.alpha x₁ τ₁ = Q.alpha x₂ τ₂ := (congrArg Prod.snd heq).symm
    subst hτ
    have hnb1 := (Finset.mem_filter.mp hm₁).2
    have hnb2 := (Finset.mem_filter.mp hm₂).2
    let y : BitStr n → Bool := fun z => decide (z = x₁)
    have h1_eval : Q.betaOut y τ₁ (Q.betaRem y (Q.alpha x₁ τ₁)) = indFn n x₁ y := by by_contra h1c; exact hnb1 ⟨y, h1c⟩
    have h2_eval : Q.betaOut y τ₁ (Q.betaRem y (Q.alpha x₂ τ₁)) = indFn n x₂ y := by by_contra h2c; exact hnb2 ⟨y, h2c⟩
    rw [← hγ] at h2_eval
    have h01 := h1_eval.symm.trans h2_eval
    simp only [indFn, y, decide_true, decide_eq_false_iff_not.mpr hne.symm] at h01
    cases h01
  let eX : BitStr n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (card_bitStr_eq n)
  let Mfin (i : Fin (2 ^ n)) : Finset (L × R) := M (eX.symm i)
  let E : Finset (L × R) := Finset.univ.biUnion Mfin
  let k := 2 ^ (2 ^ s + s)
  have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
  let eCol : (BitStr s → Bool) × BitStr s ≃ Fin k := Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, k, pow_add])
  have hdiv : DivisiveBipartite E k := by
    refine ⟨2 ^ n, Mfin, fun i => hM_match (eX.symm i),
      fun i j hij => hM_disj _ _ (fun h => hij (eX.symm.injective h)), rfl, ?_⟩
    intro S
    refine ⟨hk_pos, Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨i, hi, hm₁⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j, hj, hm₂⟩ := Finset.mem_biUnion.mp h2
      have hij : eX.symm i ≠ eX.symm j := fun h =>
        (Finset.mem_sdiff.mp hj).2 ((eX.symm.injective h) ▸ hi)
      exact Finset.disjoint_left.mp (hM_disj _ _ hij) hm₁ hm₂, ?_⟩
    let yS : BitStr n → Bool := fun z => decide (eX z ∈ S)
    let colorFn : L × R → Fin k := fun e =>
      eCol (fun ω => Q.betaOut yS e.1 ω, Q.betaRem yS e.2)
    refine ⟨colorFn, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hc
      obtain ⟨i, hi, hm₁⟩ := Finset.mem_biUnion.mp he₁
      obtain ⟨j, hj, hm₂⟩ := Finset.mem_biUnion.mp he₂
      obtain ⟨τ₁, hgood₁, rfl⟩ := Finset.mem_image.mp hm₁
      obtain ⟨τ₂, hgood₂, rfl⟩ := Finset.mem_image.mp hm₂
      have hnb₁ := (Finset.mem_filter.mp hgood₁).2
      have hnb₂ := (Finset.mem_filter.mp hgood₂).2
      have h1_eval : Q.betaOut yS τ₁ (Q.betaRem yS (Q.alpha (eX.symm i) τ₁)) =
          indFn n (eX.symm i) yS := by by_contra hc1; exact hnb₁ ⟨yS, hc1⟩
      have h2_eval : Q.betaOut yS τ₂ (Q.betaRem yS (Q.alpha (eX.symm j) τ₂)) =
          indFn n (eX.symm j) yS := by by_contra hc2; exact hnb₂ ⟨yS, hc2⟩
      have heq_p := eCol.injective hc
      have hfun := congrArg Prod.fst heq_p
      have hrem := congrArg Prod.snd heq_p
      have hmid_eq : Q.betaOut yS τ₁ (Q.betaRem yS (Q.alpha (eX.symm i) τ₁)) =
          Q.betaOut yS τ₂ (Q.betaRem yS (Q.alpha (eX.symm j) τ₂)) := by
        dsimp only at hfun hrem
        rw [hrem, congrFun hfun _]
      rw [h1_eval, h2_eval] at hmid_eq
      simp only [indFn, yS, Equiv.apply_symm_apply, decide_eq_true_eq.mpr hi,
        decide_eq_false_iff_not.mpr (Finset.mem_sdiff.mp hj).2] at hmid_eq
      cases hmid_eq
    · intro u₁ u₂ v₁ v₂ _ _ _ hc
      have heq_p := eCol.injective hc
      have hfun := congrArg Prod.fst heq_p
      have hrem := congrArg Prod.snd heq_p
      dsimp only [colorFn] at hfun hrem ⊢
      exact congrArg eCol (Prod.ext hfun.symm rfl)
  have hdisj_fin : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin (2 ^ n))) Mfin :=
    fun i _ j _ hij => hM_disj _ _ (fun h => hij (eX.symm.injective h))
  have hE_card : E.card = ∑ x : BitStr n, (Finset.univ.filter fun τ : L => ¬ Q.IsBad (indFn n) x τ).card := by
    rw [show E = Finset.univ.biUnion Mfin from rfl, Finset.card_biUnion hdisj_fin]
    have hsum_e := Equiv.sum_comp eX.symm (fun x : BitStr n => (M x).card)
    dsimp only [Mfin]
    rw [hsum_e]
    refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ fun _ _ h =>
      congrArg Prod.fst h
  let GoodPairs := Finset.univ.filter fun q : BitStr n × L => ¬ Q.IsBad (indFn n) q.1 q.2
  let BadPairs := Finset.univ.filter fun q : BitStr n × L => Q.IsBad (indFn n) q.1 q.2
  have hsum_gb : GoodPairs.card + BadPairs.card = 2 ^ n * 2 ^ c := by
    have hdisj_gb : Disjoint GoodPairs BadPairs := Finset.disjoint_left.mpr fun q h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun_gb : GoodPairs ∪ BadPairs = Finset.univ := by
      ext q
      simp only [GoodPairs, BadPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Classical.em _).symm
    rw [← Finset.card_union_of_disjoint hdisj_gb, hun_gb, Finset.card_univ, Fintype.card_prod,
      card_bitStr_eq, card_bitStr_eq]
  let fPair (x : BitStr n) : L ↪ BitStr n × L := ⟨fun τ => (x, τ), fun _ _ h => (Prod.ext_iff.mp h).2⟩
  have hgood_eq : E.card = GoodPairs.card := by
    rw [hE_card]
    have hdisj_x : Set.PairwiseDisjoint ↑(Finset.univ : Finset (BitStr n)) (fun x =>
        (Finset.univ.filter fun τ : L => ¬ Q.IsBad (indFn n) x τ).map (fPair x)) :=
      fun x₁ _ x₂ _ hne => Finset.disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, hq⟩ := Finset.mem_map.mp h2
        exact hne (congrArg Prod.fst hq).symm
    have hmap_card : ∀ x : BitStr n, (Finset.univ.filter fun τ : L => ¬ Q.IsBad (indFn n) x τ).card =
          ((Finset.univ.filter fun τ : L => ¬ Q.IsBad (indFn n) x τ).map (fPair x)).card :=
      fun x => (Finset.card_map _).symm
    simp_rw [hmap_card, ← Finset.card_biUnion hdisj_x]
    congr 1; ext ⟨x, τ⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter, true_and, GoodPairs, fPair]
    exact ⟨fun ⟨_, τ', hnt, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hnt,
      fun hnt => ⟨x, τ, hnt, rfl⟩⟩
  have hc_X : Fintype.card (BitStr n) = 2 ^ n := card_bitStr_eq n
  rw [hc_X] at hbad
  change (2 ^ s + 1) * BadPairs.card ≤ 2 ^ s * (2 ^ n * 2 ^ c) at hbad
  refine ⟨E, hdiv, ?_⟩
  rw [hgood_eq, pow_add]
  have hmul_sum : (2 ^ s + 1) * GoodPairs.card + (2 ^ s + 1) * BadPairs.card =
      (2 ^ s + 1) * (2 ^ n * 2 ^ c) := by rw [← Nat.mul_add, hsum_gb]
  have hmul_rhs : (2 ^ s + 1) * (2 ^ n * 2 ^ c) = 2 ^ s * (2 ^ n * 2 ^ c) + 2 ^ n * 2 ^ c := by ring
  omega

/-- **Lemma 8 (`k`-Divisive Graphs Are `K_{3k^2, 3k^2}`-Free):**
For any `k ≥ 1`, a `k`-divisive bipartite graph `E ⊆ L × R` cannot contain a complete
bipartite subgraph `A ×ˢ B ⊆ E` with `A.card = 3 * k ^ 2` and `B.card = 3 * k ^ 2`. -/
theorem lemma8_divisive_kst_free {L R : Type*} [DecidableEq L] [DecidableEq R]
    {E : Finset (L × R)} {k : ℕ} (hk : 1 ≤ k) (hdiv : DivisiveBipartite E k) :
    ¬ ∃ (A : Finset L) (B : Finset R), A.card = 3 * k ^ 2 ∧ B.card = 3 * k ^ 2 ∧ A ×ˢ B ⊆ E := by
  rintro ⟨A, B, hAc, hBc, hAB⟩
  obtain ⟨m, M, hMatch, hDisj, hEeq, hSep⟩ := hdiv
  let H := A ×ˢ B
  have hH_card : H.card = 9 * k ^ 4 := by rw [Finset.card_product, hAc, hBc]; ring
  have hgreedy : ∀ t : ℕ, t ≤ k + 1 → (∀ i : Fin m, (H ∩ M i).card ≤ k) →
      ∃ S : Finset (Fin m), IsBipMatching (S.biUnion fun i => H ∩ M i) ∧ t ≤ (S.biUnion fun i => H ∩ M i).card := by
    intro t ht hle
    induction t with
    | zero =>
        exact ⟨∅, fun e₁ h1 => by simp at h1, Nat.zero_le _⟩
    | succ t ih =>
        obtain ⟨S, hSm, hSc⟩ := ih (Nat.le_of_succ_le ht)
        let cur := S.biUnion fun i => H ∩ M i
        by_cases hdone : t + 1 ≤ cur.card
        · exact ⟨S, hSm, hdone⟩
        · have hcur_eq : cur.card = t := by dsimp only [cur] at hdone ⊢; omega
          let Ucur := cur.image Prod.fst
          let Vcur := cur.image Prod.snd
          have hU_card : Ucur.card ≤ t := (Finset.card_image_le).trans_eq hcur_eq
          have hV_card : Vcur.card ≤ t := (Finset.card_image_le).trans_eq hcur_eq
          let blocked := H.filter fun e => e.1 ∈ Ucur ∨ e.2 ∈ Vcur
          have hblocked_sub : blocked ⊆ (Ucur ×ˢ B) ∪ (A ×ˢ Vcur) := fun ⟨u, v⟩ he => by
            have heH := (Finset.mem_filter.mp he).1
            obtain ⟨huA, hvB⟩ := Finset.mem_product.mp heH
            rcases (Finset.mem_filter.mp he).2 with huU | hvV
            · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨huU, hvB⟩)
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨huA, hvV⟩)
          have hblocked_le : blocked.card ≤ 6 * t * k ^ 2 := by
            calc blocked.card
                ≤ ((Ucur ×ˢ B) ∪ (A ×ˢ Vcur)).card := Finset.card_le_card hblocked_sub
              _ ≤ (Ucur ×ˢ B).card + (A ×ˢ Vcur).card := Finset.card_union_le _ _
              _ = Ucur.card * (3 * k ^ 2) + (3 * k ^ 2) * Vcur.card := by
                  rw [Finset.card_product, Finset.card_product, hAc, hBc]
              _ ≤ t * (3 * k ^ 2) + (3 * k ^ 2) * t := Nat.add_le_add (Nat.mul_le_mul_right _ hU_card)
                    (Nat.mul_le_mul_left (3 * k ^ 2) hV_card)
              _ = 6 * t * k ^ 2 := by ring
          let NonemptyIdx := (Finset.univ : Finset (Fin m)).filter fun i => (H ∩ M i).Nonempty
          let BlockedIdx := (Finset.univ : Finset (Fin m)).filter fun i =>
            (blocked ∩ M i).Nonempty
          have hH_part : H = Finset.univ.biUnion fun i => H ∩ M i := by
            ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
            refine ⟨fun he => ?_, fun ⟨_, h1, _⟩ => h1⟩
            have heE : e ∈ Finset.univ.biUnion M := hEeq ▸ hAB he
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp heE
            exact ⟨i, he, hi⟩
          have hH_le_nonempty : 9 * k ^ 4 ≤ NonemptyIdx.card * k := by
            calc 9 * k ^ 4 = H.card := hH_card.symm
              _ = (NonemptyIdx.biUnion fun i => H ∩ M i).card := by
                  have hpart2 : (Finset.univ.biUnion fun i => H ∩ M i) = NonemptyIdx.biUnion fun i => H ∩ M i := by
                    ext e
                    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, NonemptyIdx, Finset.mem_filter]
                    exact ⟨fun ⟨i, hi⟩ => ⟨i, ⟨e, hi⟩, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
                  conv_lhs => rw [hH_part, hpart2]
              _ ≤ ∑ i ∈ NonemptyIdx, (H ∩ M i).card := Finset.card_biUnion_le
              _ ≤ ∑ _i ∈ NonemptyIdx, k := Finset.sum_le_sum fun i _ => hle i
              _ = NonemptyIdx.card * k := by simp [smul_eq_mul]
          have hBlocked_le_card : BlockedIdx.card ≤ blocked.card := by
            calc BlockedIdx.card
                = ∑ _i ∈ BlockedIdx, 1 := by simp
              _ ≤ ∑ i ∈ BlockedIdx, (blocked ∩ M i).card := Finset.sum_le_sum fun i hi =>
                    Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
              _ = (BlockedIdx.biUnion fun i => blocked ∩ M i).card := (Finset.card_biUnion fun i _ j _ hij =>
                    Finset.disjoint_left.mpr fun e h1 h2 =>
                      Finset.disjoint_left.mp (hDisj i j hij)
                        (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2).symm
              _ ≤ blocked.card := Finset.card_le_card fun e he => by
                  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
                  exact (Finset.mem_inter.mp hi).1
          have hex_free_idx : (NonemptyIdx \ BlockedIdx).Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
            have hcmp := Finset.card_le_card hem
            have hmul : 9 * k ^ 4 ≤ BlockedIdx.card * k := le_trans hH_le_nonempty (Nat.mul_le_mul_right k hcmp)
            have hle_b : BlockedIdx.card * k ≤ 6 * k ^ 4 := by
              have ht_le : t ≤ k := by omega
              calc BlockedIdx.card * k
                  ≤ blocked.card * k := Nat.mul_le_mul_right k hBlocked_le_card
                _ ≤ (6 * t * k ^ 2) * k := Nat.mul_le_mul_right k hblocked_le
                _ ≤ (6 * k * k ^ 2) * k :=
                    Nat.mul_le_mul_right k (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 ht_le))
                _ = 6 * k ^ 4 := by ring
            have hkp : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k hk
            omega
          obtain ⟨i₀, hi₀⟩ := hex_free_idx
          have hi₀_ne := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi₀).1).2
          have hi₀_nblk : blocked ∩ M i₀ = ∅ := by
            by_contra hne
            apply (Finset.mem_sdiff.mp hi₀).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have hi₀_notS : i₀ ∉ S := fun hiS => by
            obtain ⟨e, he⟩ := hi₀_ne
            have hec : e ∈ cur := Finset.mem_biUnion.mpr ⟨i₀, hiS, he⟩
            have heH := (Finset.mem_inter.mp he).1
            have heM := (Finset.mem_inter.mp he).2
            have he_blk : e ∈ blocked := Finset.mem_filter.mpr ⟨heH, Or.inl
              (Finset.mem_image.mpr ⟨e, hec, rfl⟩)⟩
            have : e ∈ blocked ∩ M i₀ := Finset.mem_inter.mpr ⟨he_blk, heM⟩
            rw [hi₀_nblk] at this; exact Finset.notMem_empty e this
          have hno_touch : ∀ e₁ ∈ H ∩ M i₀, ∀ e₂ ∈ cur, e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
            intro e₁ h1 e₂ h2
            refine ⟨fun heq1 => ?_, fun heq2 => ?_⟩
            · have he1_blk : e₁ ∈ blocked := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).1,
                Or.inl (heq1 ▸ Finset.mem_image.mpr ⟨e₂, h2, rfl⟩)⟩
              have : e₁ ∈ blocked ∩ M i₀ := Finset.mem_inter.mpr ⟨he1_blk, (Finset.mem_inter.mp h1).2⟩
              rw [hi₀_nblk] at this; exact Finset.notMem_empty e₁ this
            · have he1_blk : e₁ ∈ blocked := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).1,
                Or.inr (heq2 ▸ Finset.mem_image.mpr ⟨e₂, h2, rfl⟩)⟩
              have : e₁ ∈ blocked ∩ M i₀ := Finset.mem_inter.mpr ⟨he1_blk, (Finset.mem_inter.mp h1).2⟩
              rw [hi₀_nblk] at this; exact Finset.notMem_empty e₁ this
          have hadd_match : IsBipMatching ((insert i₀ S).biUnion fun i => H ∩ M i) := by
            intro e₁ h1 e₂ h2 hne
            obtain ⟨j₁, hj₁, hm₁⟩ := Finset.mem_biUnion.mp h1
            obtain ⟨j₂, hj₂, hm₂⟩ := Finset.mem_biUnion.mp h2
            rw [Finset.mem_insert] at hj₁ hj₂
            rcases hj₁ with hj₁_eq | hj₁S <;> rcases hj₂ with hj₂_eq | hj₂S
            · subst hj₁_eq; subst hj₂_eq
              exact hMatch _ e₁ (Finset.mem_inter.mp hm₁).2 e₂ (Finset.mem_inter.mp hm₂).2 hne
            · subst hj₁_eq
              exact hno_touch e₁ hm₁ e₂ (Finset.mem_biUnion.mpr ⟨j₂, hj₂S, hm₂⟩)
            · subst hj₂_eq
              have hsym := hno_touch e₂ hm₂ e₁ (Finset.mem_biUnion.mpr ⟨j₁, hj₁S, hm₁⟩)
              exact ⟨hsym.1.symm, hsym.2.symm⟩
            · exact hSm e₁ (Finset.mem_biUnion.mpr ⟨j₁, hj₁S, hm₁⟩)
                e₂ (Finset.mem_biUnion.mpr ⟨j₂, hj₂S, hm₂⟩) hne
          have hdisj_add : Disjoint (H ∩ M i₀) cur :=
            Finset.disjoint_left.mpr fun e h1 h2 => (hno_touch e h1 e h2).1 rfl
          have hun_add : ((insert i₀ S).biUnion fun i => H ∩ M i) = (H ∩ M i₀) ∪ cur := Finset.biUnion_insert
          have hcard_add : ((insert i₀ S).biUnion fun i => H ∩ M i).card = (H ∩ M i₀).card + cur.card := by
            rw [hun_add, Finset.card_union_of_disjoint hdisj_add]
          have hi₀_pos : 1 ≤ (H ∩ M i₀).card := Finset.card_pos.mpr hi₀_ne
          exact ⟨insert i₀ S, hadd_match, by omega⟩
  have hclaim4 : ∃ S : Finset (Fin m), IsBipMatching (S.biUnion fun i => H ∩ M i) ∧
      k + 1 ≤ (S.biUnion fun i => H ∩ M i).card := by
    by_cases hbig : ∃ i : Fin m, k + 1 ≤ (H ∩ M i).card
    · obtain ⟨i, hi⟩ := hbig
      refine ⟨{i}, ?_, ?_⟩
      · simp only [Finset.singleton_biUnion]
        exact fun e₁ h1 e₂ h2 hne =>
          hMatch i e₁ (Finset.mem_inter.mp h1).2 e₂ (Finset.mem_inter.mp h2).2 hne
      · simpa only [Finset.singleton_biUnion] using hi
    · have hle : ∀ i : Fin m, (H ∩ M i).card ≤ k := fun i => by
        by_contra hgt; exact hbig ⟨i, by omega⟩
      exact hgreedy (k + 1) le_rfl hle
  obtain ⟨S, hS_match, hS_card⟩ := hclaim4
  obtain ⟨_, hDisjE, color, hSepDiff, hSepPath⟩ := hSep S
  let ES := S.biUnion M
  let EnotS := (Finset.univ \ S).biUnion M
  let matchEdges := S.biUnion fun i => H ∩ M i
  have hmatch_sub_ES : matchEdges ⊆ ES := fun e he => by
    obtain ⟨i, hiS, heHM⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i, hiS, (Finset.mem_inter.mp heHM).2⟩
  have hmatch_sub_H : matchEdges ⊆ H := fun e he => by
    obtain ⟨_, _, heHM⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp heHM).1
  have hnot_inj : ¬ Function.Injective (fun e : matchEdges => color e.1) := fun hinj => by
    have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    dsimp only [matchEdges] at hc
    omega
  obtain ⟨⟨e₁, he₁m⟩, ⟨e₂, he₂m⟩, hcol_eq, hne_sub⟩ := Function.not_injective_iff.mp hnot_inj
  have hne : e₁ ≠ e₂ := fun h => hne_sub (Subtype.ext h)
  have hdisj_pts := hS_match e₁ he₁m e₂ he₂m hne
  have he1H := Finset.mem_product.mp (hmatch_sub_H he₁m)
  have he2H := Finset.mem_product.mp (hmatch_sub_H he₂m)
  let mid := (e₂.1, e₁.2)
  have hmidH : mid ∈ H := Finset.mem_product.mpr ⟨he2H.1, he1H.2⟩
  have hmidE : mid ∈ ES ∪ EnotS := by
    have hE' : mid ∈ Finset.univ.biUnion M := hEeq ▸ hAB hmidH
    obtain ⟨j, _, hjM⟩ := Finset.mem_biUnion.mp hE'
    by_cases hjS : j ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hjS, hjM⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩, hjM⟩)
  have he1_un : e₁ ∈ ES ∪ EnotS := Finset.mem_union_left _ (hmatch_sub_ES he₁m)
  have he2_un : e₂ ∈ ES ∪ EnotS := Finset.mem_union_left _ (hmatch_sub_ES he₂m)
  have hmid_col : color mid = color e₁ := hSepPath e₁.1 e₂.1 e₁.2 e₂.2 he1_un hmidE he2_un hcol_eq
  have hmid_not_ES : mid ∉ ES := fun hm => by
    obtain ⟨j, hjS, hjM⟩ := Finset.mem_biUnion.mp hm
    have hmid_match : mid ∈ matchEdges := Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_inter.mpr ⟨hmidH, hjM⟩⟩
    have hneq_m : e₁ ≠ mid := fun h => hdisj_pts.1 (by simpa [mid] using congrArg Prod.fst h)
    exact (hS_match e₁ he₁m mid hmid_match hneq_m).2 rfl
  have hmid_EnotS : mid ∈ EnotS := by
    rcases Finset.mem_union.mp hmidE with hm | hm
    · exact absurd hm hmid_not_ES
    · exact hm
  exact hSepDiff e₁ (hmatch_sub_ES he₁m) mid hmid_EnotS hmid_col.symm

private theorem int_pow_sub_pow_eq (x y : ℤ) (t : ℕ) :
    x ^ (t + 1) - y ^ (t + 1) = (x - y) * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) := by
  induction t with
  | zero => simp
  | succ t iht =>
      have hsplit : ∑ j ∈ Finset.range (t + 2), x ^ j * y ^ (t + 1 - j) =
          y * (∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j)) + x ^ (t + 1) := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        have h1 : ∀ j ∈ Finset.range (t + 1), x ^ j * y ^ (t + 1 - j) = y * (x ^ j * y ^ (t - j)) := fun j hj => by
          have hj' := Finset.mem_range.mp hj
          rw [show t + 1 - j = (t - j) + 1 by omega, pow_succ]; ring
        rw [Finset.sum_congr rfl h1]
        simp
      rw [hsplit]
      calc x ^ (t + 2) - y ^ (t + 2)
          = y * (x ^ (t + 1) - y ^ (t + 1)) + (x - y) * x ^ (t + 1) := by ring
        _ = y * ((x - y) * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j)) + (x - y) * x ^ (t + 1) := by rw [iht]
        _ = (x - y) * (y * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) + x ^ (t + 1)) := by ring

private theorem nat_young_ineq (x y t : ℕ) (ht : 1 ≤ t) :
    t * x * y ^ (t - 1) ≤ x ^ t + (t - 1) * y ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      rcases eq_or_lt_of_le ht with h1 | hgt
      · have : t = 0 := by omega
        subst this; simp
      · have ht1 : 1 ≤ t := by omega
        have hih := ih ht1
        simp only [Nat.add_sub_cancel] at hih ⊢
        by_cases hxy : y ≤ x
        · have hgeom : (t + 1) * y ^ t ≤ ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) := by
            calc (t + 1) * y ^ t = ∑ _j ∈ Finset.range (t + 1), y ^ t := by simp [smul_eq_mul]
              _ ≤ ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) := Finset.sum_le_sum fun j hj => by
                  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  have hy_pow : y ^ t = y ^ j * y ^ (t - j) := by rw [← pow_add]; congr 1; omega
                  rw [hy_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxy j)
          have hdiff : y ^ (t + 1) + (x - y) * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) = x ^ (t + 1) := by
            zify [hxy]
            have hid := int_pow_sub_pow_eq (x : ℤ) (y : ℤ) t
            linarith
          have hstep : y ^ (t + 1) + (t + 1) * (x - y) * y ^ t ≤ x ^ (t + 1) := by
            calc y ^ (t + 1) + (t + 1) * (x - y) * y ^ t
                = y ^ (t + 1) + (x - y) * ((t + 1) * y ^ t) := by ring
              _ ≤ y ^ (t + 1) + (x - y) * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ hgeom) _
              _ = x ^ (t + 1) := hdiff
          zify [hxy] at hstep; zify
          have hlin : (y : ℤ) ^ (t + 1) + ((t : ℤ) + 1) * ((x : ℤ) - y) * y ^ t =
              ((t : ℤ) + 1) * x * y ^ t - (t : ℤ) * y ^ (t + 1) := by ring
          linarith
        · have hyx : x ≤ y := by omega
          have hgeom : ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) ≤ (t + 1) * y ^ t := by
            calc ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j)
                ≤ ∑ _j ∈ Finset.range (t + 1), y ^ t := Finset.sum_le_sum fun j hj => by
                    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                    have hy_pow : y ^ t = y ^ j * y ^ (t - j) := by rw [← pow_add]; congr 1; omega
                    rw [hy_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hyx j)
              _ = (t + 1) * y ^ t := by simp [smul_eq_mul]
          have hdiff : x ^ (t + 1) + (y - x) * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) = y ^ (t + 1) := by
            zify [hyx]
            have hid := int_pow_sub_pow_eq (x : ℤ) (y : ℤ) t
            calc (x : ℤ) ^ (t + 1) + ((y : ℤ) - (x : ℤ)) * ∑ j ∈ Finset.range (t + 1), (x : ℤ) ^ j * (y : ℤ) ^ (t - j)
                = (x : ℤ) ^ (t + 1) - ((x : ℤ) - (y : ℤ)) *
                    ∑ j ∈ Finset.range (t + 1), (x : ℤ) ^ j * (y : ℤ) ^ (t - j) := by ring
              _ = (y : ℤ) ^ (t + 1) := by rw [← hid]; ring
          have hstep : y ^ (t + 1) ≤ x ^ (t + 1) + (t + 1) * (y - x) * y ^ t := by
            calc y ^ (t + 1)
                = x ^ (t + 1) + (y - x) * ∑ j ∈ Finset.range (t + 1), x ^ j * y ^ (t - j) := hdiff.symm
              _ ≤ x ^ (t + 1) + (y - x) * ((t + 1) * y ^ t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hgeom) _
              _ = x ^ (t + 1) + (t + 1) * (y - x) * y ^ t := by ring
          zify [hyx] at hstep; zify
          have hlin : (x : ℤ) ^ (t + 1) + ((t : ℤ) + 1) * ((y : ℤ) - x) * y ^ t =
              (x : ℤ) ^ (t + 1) + ((t : ℤ) + 1) * y ^ (t + 1) - ((t : ℤ) + 1) * x * y ^ t := by ring
          linarith

private theorem nat_sum_pow_le {α : Type*} (S : Finset α) (a : α → ℕ) (t : ℕ) (ht : 1 ≤ t) :
    (∑ x ∈ S, a x) ^ t ≤ S.card ^ (t - 1) * ∑ x ∈ S, a x ^ t := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]; simp [Nat.zero_pow (by omega : 0 < t)]
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS
    set A := ∑ x ∈ S, a x
    have hpt : ∀ x ∈ S, t * (S.card * a x) * A ^ (t - 1) ≤
        (S.card * a x) ^ t + (t - 1) * A ^ t := fun x _ => nat_young_ineq (S.card * a x) A t ht
    have hsum := Finset.sum_le_sum hpt
    have hL : ∑ x ∈ S, t * (S.card * a x) * A ^ (t - 1) = t * S.card * A ^ t := by
      have h1 : ∀ x ∈ S, t * (S.card * a x) * A ^ (t - 1) = (t * S.card * A ^ (t - 1)) * a x := fun x _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      calc (t * S.card * A ^ (t - 1)) * A = t * S.card * (A ^ (t - 1) * A) := by ring
        _ = t * S.card * A ^ t := by rw [← pow_succ, show t - 1 + 1 = t by omega]
    have hR : ∑ x ∈ S, ((S.card * a x) ^ t + (t - 1) * A ^ t) =
        S.card ^ t * (∑ x ∈ S, a x ^ t) + S.card * (t - 1) * A ^ t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h2 : ∀ x ∈ S, (S.card * a x) ^ t = S.card ^ t * a x ^ t := fun x _ => mul_pow _ _ _
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      ring
    rw [hL, hR] at hsum
    have hmul : S.card * A ^ t ≤ S.card * (S.card ^ (t - 1) * ∑ x ∈ S, a x ^ t) := by
      calc S.card * A ^ t
          = t * S.card * A ^ t - S.card * (t - 1) * A ^ t := by
              have : t * S.card * A ^ t = S.card * (t - 1) * A ^ t + S.card * A ^ t := by zify [ht]; ring
              omega
        _ ≤ S.card ^ t * ∑ x ∈ S, a x ^ t := by omega
        _ = S.card * (S.card ^ (t - 1) * ∑ x ∈ S, a x ^ t) := by
            rw [← mul_assoc, ← pow_succ', show t - 1 + 1 = t by omega]
    exact Nat.le_of_mul_le_mul_left hmul hSpos

private theorem nat_sub_pow_le_fact_mul_choose (t d : ℕ) (ht : 1 ≤ t) :
    (d - (t - 1)) ^ t ≤ t.factorial * Nat.choose d t := by
  induction t generalizing d with
  | zero => omega
  | succ t ih =>
      rcases eq_or_lt_of_le ht with h1 | hgt
      · have : t = 0 := by omega
        subst this; simp
      · have ht1 : 1 ≤ t := by omega
        cases d with
        | zero => simp
        | succ k =>
            have hih := ih k ht1
            have hsub : k + 1 - t = k - (t - 1) := by omega
            calc (k + 1 - (t + 1 - 1)) ^ (t + 1)
                = (k + 1 - t) * (k - (t - 1)) ^ t := by rw [Nat.add_sub_cancel, pow_succ', hsub]
              _ ≤ (k + 1) * (t.factorial * Nat.choose k t) := Nat.mul_le_mul (by omega) hih
              _ = t.factorial * ((k + 1) * Nat.choose k t) := by ring
              _ = t.factorial * (Nat.choose (k + 1) (t + 1) * (t + 1)) := by rw [Nat.add_one_mul_choose_eq]
              _ = (t + 1).factorial * Nat.choose (k + 1) (t + 1) := by rw [Nat.factorial_succ]; ring

private theorem fact_mul_choose_le_pow (t n : ℕ) :
    t.factorial * Nat.choose n t ≤ n ^ t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      cases n with
      | zero => simp
      | succ k =>
          calc (t + 1).factorial * Nat.choose (k + 1) (t + 1)
              = t.factorial * (Nat.choose (k + 1) (t + 1) * (t + 1)) := by rw [Nat.factorial_succ]; ring
            _ = (k + 1) * (t.factorial * Nat.choose k t) := by rw [← Nat.add_one_mul_choose_eq]; ring
            _ ≤ (k + 1) * k ^ t := Nat.mul_le_mul_left _ (ih k)
            _ ≤ (k + 1) * (k + 1) ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t)
            _ = (k + 1) ^ (t + 1) := (pow_succ' _ _).symm

/-- **Inline Pure-`ℕ` Kővári–Sós–Turán Theorem (`Theorem 4` Ingredient):**
If `E ⊆ L × R` contains no `t × t` complete bipartite subgraph (`1 ≤ t`), then
`(E.card - (t - 1) * |L|) ^ t ≤ (t - 1) * |L| ^ (t - 1) * |R| ^ t` in pure `ℕ`. -/
theorem kst_bipartite_bound {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) {t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ ∃ (A : Finset L) (B : Finset R), A.card = t ∧ B.card = t ∧ A ×ˢ B ⊆ E) :
    (E.card - (t - 1) * Fintype.card L) ^ t ≤ (t - 1) * Fintype.card L ^ (t - 1) * Fintype.card R ^ t := by
  let deg (u : L) : ℕ := (Finset.univ.filter fun v : R => (u, v) ∈ E).card
  let fR (u : L) : R ↪ L × R := ⟨fun v => (u, v), fun _ _ h => (Prod.ext_iff.mp h).2⟩
  let fB (u : L) : Finset R ↪ L × Finset R := ⟨fun B => (u, B), fun _ _ h => (Prod.ext_iff.mp h).2⟩
  let fU (B : Finset R) : L ↪ L × Finset R := ⟨fun u => (u, B), fun _ _ h => (Prod.ext_iff.mp h).1⟩
  have hE_sum : ∑ u : L, deg u = E.card := by
    have hpart : E = (Finset.univ : Finset L).biUnion fun u =>
        (Finset.univ.filter fun v : R => (u, v) ∈ E).map (fR u) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter, true_and, fR]
      exact ⟨fun huv => ⟨u, v, huv, rfl⟩,
        fun ⟨_, _, hmem, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hmem⟩
    have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset L) (fun u =>
        (Finset.univ.filter fun v : R => (u, v) ∈ E).map (fR u)) := fun u₁ _ u₂ _ hne =>
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, he⟩ := Finset.mem_map.mp h2
        exact hne (congrArg Prod.fst he).symm
    rw [hpart, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun u _ => by dsimp only [deg]; exact (Finset.card_map (fR u)).symm
  let stars := (Finset.univ : Finset L) ×ˢ (Finset.univ : Finset R).powersetCard t
  let validStars := stars.filter fun p => ∀ v ∈ p.2, (p.1, v) ∈ E
  have hcnt_u : validStars.card = ∑ u : L, Nat.choose (deg u) t := by
    have hdisj_u : Set.PairwiseDisjoint ↑(Finset.univ : Finset L) (fun u =>
        ((Finset.univ.filter fun v : R => (u, v) ∈ E).powersetCard t).map (fB u)) :=
      fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, he⟩ := Finset.mem_map.mp h2
        exact hne (congrArg Prod.fst he).symm
    have hun : validStars = (Finset.univ : Finset L).biUnion fun u =>
        ((Finset.univ.filter fun v : R => (u, v) ∈ E).powersetCard t).map (fB u) := by
      ext ⟨u, B⟩
      simp only [validStars, stars, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Finset.mem_map, Finset.mem_powersetCard, fB]
      constructor
      · rintro ⟨⟨_, hBc⟩, hall⟩
        exact ⟨u, B, ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v hv⟩, hBc⟩, rfl⟩
      · rintro ⟨u', B', ⟨hsub, hBc⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨⟨Finset.subset_univ _, hBc⟩, fun v hv => (Finset.mem_filter.mp (hsub hv)).2⟩
    rw [hun, Finset.card_biUnion hdisj_u]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_map, Finset.card_powersetCard]
  have hcnt_B : validStars.card ≤ (t - 1) * Nat.choose (Fintype.card R) t := by
    have hdisj_B : Set.PairwiseDisjoint ↑((Finset.univ : Finset R).powersetCard t) (fun B =>
        (Finset.univ.filter fun u : L => ∀ v ∈ B, (u, v) ∈ E).map (fU B)) :=
      fun B₁ _ B₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, he⟩ := Finset.mem_map.mp h2
        exact hne (congrArg Prod.snd he).symm
    have hun : validStars = ((Finset.univ : Finset R).powersetCard t).biUnion fun B =>
        (Finset.univ.filter fun u : L => ∀ v ∈ B, (u, v) ∈ E).map (fU B) := by
      ext ⟨u, B⟩
      simp only [validStars, stars, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Finset.mem_map, Finset.mem_powersetCard, fU]
      constructor
      · rintro ⟨hB, hall⟩
        exact ⟨B, hB, u, hall, rfl⟩
      · rintro ⟨B', hB', u', hall, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨hB', hall⟩
    rw [hun, Finset.card_biUnion hdisj_B]
    have hB_le : ∀ B ∈ (Finset.univ : Finset R).powersetCard t,
        (Finset.univ.filter fun u : L => ∀ v ∈ B, (u, v) ∈ E).card ≤ t - 1 := fun B hB => by
      by_contra hgt
      have hge : t ≤ (Finset.univ.filter fun u : L => ∀ v ∈ B, (u, v) ∈ E).card := by omega
      obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq hge
      refine hfree ⟨A, B, hAc, (Finset.mem_powersetCard.mp hB).2, fun ⟨u, v⟩ huv => ?_⟩
      obtain ⟨huA, hvB⟩ := Finset.mem_product.mp huv
      exact (Finset.mem_filter.mp (hAsub huA)).2 v hvB
    calc ∑ B ∈ (Finset.univ : Finset R).powersetCard t,
          ((Finset.univ.filter fun u : L => ∀ v ∈ B, (u, v) ∈ E).map (fU B)).card
        = ∑ B ∈ (Finset.univ : Finset R).powersetCard t, (Finset.univ.filter fun u : L => ∀ v ∈ B, (u, v) ∈ E).card :=
            Finset.sum_congr rfl fun B _ => Finset.card_map _
      _ ≤ ∑ _B ∈ (Finset.univ : Finset R).powersetCard t, (t - 1) := Finset.sum_le_sum hB_le
      _ = ((Finset.univ : Finset R).powersetCard t).card * (t - 1) := by simp [smul_eq_mul]
      _ = (t - 1) * Nat.choose (Fintype.card R) t := by rw [Finset.card_powersetCard, Finset.card_univ]; ring
  have hchoose_le : ∑ u : L, Nat.choose (deg u) t ≤ (t - 1) * Nat.choose (Fintype.card R) t := hcnt_u ▸ hcnt_B
  let a (u : L) : ℕ := deg u - (t - 1)
  have hsum_a : E.card - (t - 1) * Fintype.card L ≤ ∑ u : L, a u := by
    have hpt : ∀ u : L, deg u ≤ a u + (t - 1) := fun u => by dsimp only [a]; omega
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset L)) fun u _ => hpt u
    rw [hE_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.mul_comm (Fintype.card L) (t - 1)] at hs
    omega
  have hmean : (∑ u : L, a u) ^ t ≤ Fintype.card L ^ (t - 1) * ∑ u : L, a u ^ t := by
    simpa [Finset.card_univ] using nat_sum_pow_le (Finset.univ : Finset L) a t ht
  have hpow_fact : ∑ u : L, a u ^ t ≤ t.factorial * ∑ u : L, Nat.choose (deg u) t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => nat_sub_pow_le_fact_mul_choose t (deg u) ht
  calc (E.card - (t - 1) * Fintype.card L) ^ t
      ≤ (∑ u : L, a u) ^ t := Nat.pow_le_pow_left hsum_a t
    _ ≤ Fintype.card L ^ (t - 1) * ∑ u : L, a u ^ t := hmean
    _ ≤ Fintype.card L ^ (t - 1) * (t.factorial * ∑ u : L, Nat.choose (deg u) t) := Nat.mul_le_mul_left _ hpow_fact
    _ ≤ Fintype.card L ^ (t - 1) * (t.factorial * ((t - 1) * Nat.choose (Fintype.card R) t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose_le)
    _ = (t - 1) * Fintype.card L ^ (t - 1) * (t.factorial * Nat.choose (Fintype.card R) t) := by ring
    _ ≤ (t - 1) * Fintype.card L ^ (t - 1) * Fintype.card R ^ t :=
        Nat.mul_le_mul_left _ (fact_mul_choose_le_pow t (Fintype.card R))

/-- **Theorem 4 (`CC_{3,s}(IND_n) ≥ (1 + ε_s) n` for `n ≥ n₀(s)`, `[F-PSW25-5]` Guarded):**
From any 3-round, `s`-clean, `c`-catalytic protocol computing `IND_n`:
1. Unconditional shifted inequality for all `n ≥ 2 * 2 ^ s + 3 * s + 4`:
   `t * n ≤ (t - 1) * c + C_s` where `t = 3 * 2 ^ (2 * (2 ^ s + s))` and
   `C_s = t * (s * (2 ^ s + 1) + s + 2) + 2 * (2 ^ s + s) + 2`.
2. Explicit multiplicative separation above `n₀(s) = max (2 * 2 ^ s + 3 * s + 4) (2 * C_s)`:
   `2 * (t - 1) * n + n ≤ 2 * (t - 1) * c` (hence `n + n / (2 * (t - 1)) ≤ c`). -/
theorem thm4_indexing_lower_bound (s n c : ℕ) (hc : HasCatProtocol (indFn n) 3 s c) :
    let k := 2 ^ (2 ^ s + s)
    let t := 3 * k ^ 2
    let C := t * (s * (2 ^ s + 1) + s + 2) + 2 * (2 ^ s + s) + 2
    let n₀ := Nat.max (2 * 2 ^ s + 3 * s + 4) (2 * C)
    (2 * 2 ^ s + 3 * s + 4 ≤ n → t * n ≤ (t - 1) * c + C) ∧
    (n₀ ≤ n → 2 * (t - 1) * n + n ≤ 2 * (t - 1) * c ∧ n + n / (2 * (t - 1)) ≤ c) := by
  intro k t C n₀
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
  have ht3 : 3 ≤ t := by
    have : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk1
    dsimp only [t]; omega
  have ht1 : 1 ≤ t := by omega
  have hmain : 2 * 2 ^ s + 3 * s + 4 ≤ n → t * n ≤ (t - 1) * c + C := by
    intro hn
    obtain ⟨E, hdiv, hE_lb⟩ := lemma7_ind_to_divisive hc
    have hfree := lemma8_divisive_kst_free hk1 hdiv
    have hkst := kst_bipartite_bound E ht1 hfree
    rw [card_bitStr_eq c, card_bitStr_eq (c + s * (2 ^ s + 1))] at hkst
    have hk_bound : t ≤ 2 ^ (2 * (2 ^ s + s) + 2) := by
      calc t = 3 * (2 ^ (2 ^ s + s)) ^ 2 := rfl
        _ = 3 * 2 ^ (2 * (2 ^ s + s)) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 4 * 2 ^ (2 * (2 ^ s + s)) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (2 * (2 ^ s + s) + 2) := by rw [pow_add]; ring
    have hguard : 2 * (t - 1) * (2 ^ s + 1) ≤ 2 ^ n := by
      have h1 : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by rw [pow_succ]; have := two_pow_pos s; omega
      have h2 : 2 * (t - 1) * (2 ^ s + 1) ≤ 2 ^ (2 * 2 ^ s + 3 * s + 4) := by
        calc 2 * (t - 1) * (2 ^ s + 1)
            ≤ 2 * 2 ^ (2 * (2 ^ s + s) + 2) * 2 ^ (s + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_trans (by omega) hk_bound)) h1
          _ = 2 ^ 1 * 2 ^ (2 * (2 ^ s + s) + 2) * 2 ^ (s + 1) := by simp [pow_one]
          _ = 2 ^ (1 + (2 * (2 ^ s + s) + 2) + (s + 1)) := by rw [← pow_add, ← pow_add]
          _ = 2 ^ (2 * 2 ^ s + 3 * s + 4) := by congr 1; ring
      exact le_trans h2 (Nat.pow_le_pow_right (by decide) hn)
    have hE_diff : 2 ^ (n + c) ≤ 2 * (2 ^ s + 1) * (E.card - (t - 1) * 2 ^ c) := by
      have hsub1 : 2 * (t - 1) * (2 ^ s + 1) * 2 ^ c ≤ 2 ^ (n + c) := by
        rw [pow_add]; exact Nat.mul_le_mul_right (2 ^ c) hguard
      have hsub2 : 2 * 2 ^ (n + c) ≤ 2 * (2 ^ s + 1) * E.card := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hE_lb
      let M := 2 * (2 ^ s + 1)
      have hM_pos : 0 < M := Nat.mul_pos (by decide) (Nat.succ_pos _)
      have hsub1' : M * ((t - 1) * 2 ^ c) ≤ 2 ^ (n + c) := by
        have : M * ((t - 1) * 2 ^ c) = 2 * (t - 1) * (2 ^ s + 1) * 2 ^ c := by dsimp [M]; ring
        omega
      have hsub2' : 2 * 2 ^ (n + c) ≤ M * E.card := hsub2
      by_cases hle : (t - 1) * 2 ^ c ≤ E.card
      · have h_mul_sub : M * (E.card - (t - 1) * 2 ^ c) = M * E.card - M * ((t - 1) * 2 ^ c) :=
          Nat.mul_sub_left_distrib M E.card ((t - 1) * 2 ^ c)
        change 2 ^ (n + c) ≤ M * (E.card - (t - 1) * 2 ^ c)
        omega
      · exfalso
        have hlt : E.card < (t - 1) * 2 ^ c := by omega
        have hmul : M * E.card < M * ((t - 1) * 2 ^ c) := Nat.mul_lt_mul_of_pos_left hlt hM_pos
        omega
    have hpow_lhs : 2 ^ (n * t + c * t) ≤ (2 * (2 ^ s + 1)) ^ t * (E.card - (t - 1) * 2 ^ c) ^ t := by
      rw [← add_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hE_diff t
    have hpow_2s1 : (2 * (2 ^ s + 1)) ^ t ≤ 2 ^ ((s + 2) * t) := by
      have h1 : 2 * (2 ^ s + 1) ≤ 2 ^ (s + 2) := by
        rw [show s + 2 = 1 + (s + 1) by omega, pow_add, pow_one, pow_succ]
        have := two_pow_pos s; omega
      calc (2 * (2 ^ s + 1)) ^ t ≤ (2 ^ (s + 2)) ^ t := Nat.pow_le_pow_left h1 t
        _ = 2 ^ ((s + 2) * t) := (pow_mul 2 (s + 2) t).symm
    have hpow_rhs : (2 * (2 ^ s + 1)) ^ t * (E.card - (t - 1) * 2 ^ c) ^ t ≤ 2 ^ (c * (2 * t - 1) + C) := by
      calc (2 * (2 ^ s + 1)) ^ t * (E.card - (t - 1) * 2 ^ c) ^ t
          ≤ 2 ^ ((s + 2) * t) * ((t - 1) * (2 ^ c) ^ (t - 1) * (2 ^ (c + s * (2 ^ s + 1))) ^ t) :=
              Nat.mul_le_mul hpow_2s1 hkst
        _ ≤ 2 ^ ((s + 2) * t) * (2 ^ (2 * (2 ^ s + s) + 2) * (2 ^ c) ^ (t - 1) * (2 ^ (c + s * (2 ^ s + 1))) ^ t) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (le_trans (by omega) hk_bound)))
        _ = 2 ^ (c * (2 * t - 1) + C) := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
              congr 1
              dsimp only [C]
              have h2t : 1 ≤ 2 * t := by omega
              zify [ht1, h2t]; ring
    have hexp : n * t + c * t ≤ c * (2 * t - 1) + C :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans hpow_lhs hpow_rhs)
    have h2t : 1 ≤ 2 * t := by omega
    zify [ht1, h2t] at hexp ⊢
    have hd1 : (c : ℤ) * (2 * t - 1) = 2 * ((c : ℤ) * t) - c := by ring
    have hd2 : ((t : ℤ) - 1) * c = (c : ℤ) * t - c := by ring
    have hd3 : (t : ℤ) * n = (n : ℤ) * t := by ring
    linarith
  refine ⟨hmain, fun hn => ?_⟩
  have hn1 : 2 * 2 ^ s + 3 * s + 4 ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn2 : 2 * C ≤ n := le_trans (Nat.le_max_right _ _) hn
  have h1 := hmain hn1
  have h2 : 2 * (t - 1) * n + n ≤ 2 * (t - 1) * c := by
    zify [ht1] at h1 hn2 ⊢
    have hm1 : 2 * ((t : ℤ) - 1) * n + n = 2 * ((t : ℤ) * n) - n := by ring
    have hm2 : 2 * ((t : ℤ) - 1) * c = 2 * (((t : ℤ) - 1) * c) := by ring
    linarith
  refine ⟨h2, ?_⟩
  have hD_pos : 0 < 2 * (t - 1) := by omega
  have hmul : 2 * (t - 1) * (n + n / (2 * (t - 1))) ≤ 2 * (t - 1) * c := by
    calc 2 * (t - 1) * (n + n / (2 * (t - 1)))
        = 2 * (t - 1) * n + 2 * (t - 1) * (n / (2 * (t - 1))) := by ring
      _ ≤ 2 * (t - 1) * n + n := Nat.add_le_add_left (Nat.mul_div_le _ _) _
      _ ≤ 2 * (t - 1) * c := h2
  exact Nat.le_of_mul_le_mul_left hmul hD_pos

/-! ## Section 2: Bipartite Amortized Branching Programs (`§6.1`, `Prop 4`, `Cor 3–4`) -/

/-- A layered **amortized branching program** (`Definition 11`) of amortized width `w ≥ 1`, length
`r + 2` (layer `0` of `m` vertices, layers `1..r` of `m * w` vertices labeled `(Fin m × Fin w)`,
and final accept/reject layer of `2` vertices). Layer `0` edges depend only on `Fin m`. -/
structure AmortizedBP (n w r m : ℕ) where
  -- Positive amortized width `w ≥ 1`.
  hw : 1 ≤ w
  -- Input coordinate queried at each layer `0..r` (where layer `r` feeds the final `{0,1}` layer).
  coord : Fin (r + 1) → Fin n
  -- Transition on layer `k : Fin r` given queried input bit.
  step : Fin r → Bool → Fin m × Fin w → Fin m × Fin w
  -- Layer `0` has `m` vertices: outgoing edges at `k = 0` depend only on `Fin m`.
  step0_indep : ∀ (h0 : 0 < r) b v w₁ w₂, step ⟨0, h0⟩ b (v, w₁) = step ⟨0, h0⟩ b (v, w₂)
  -- Final transition from penultimate layer `r` to accept/reject `{false, true}`.
  finalOut : Bool → Fin m × Fin w → Bool

/-- Executes an `AmortizedBP` from starting vertex `v₀ : Fin m` through penultimate layer `r`. -/
def AmortizedBP.run {n w r m : ℕ} (P : AmortizedBP n w r m) (x : BitStr n)
    (v₀ : Fin m) : Fin m × Fin w :=
  (List.finRange r).foldl (fun st k => P.step k (x (P.coord ⟨k.val, by omega⟩)) st)
    (v₀, ⟨0, P.hw⟩)

/-- Final Boolean output of an `AmortizedBP` on input `x : BitStr n` and start `v₀ : Fin m`. -/
def AmortizedBP.eval {n w r m : ℕ} (P : AmortizedBP n w r m) (x : BitStr n)
    (v₀ : Fin m) : Bool :=
  P.finalOut (x (P.coord ⟨r, Nat.lt_succ_self r⟩)) (P.run x v₀)

/-- `AmortizedBP.Computes P f`: every input `x` and start vertex `v₀` resets the penultimate
vertex label back to `v₀` and outputs `f x`. -/
def AmortizedBP.Computes {n w r m : ℕ} (P : AmortizedBP n w r m) (f : BitStr n → Bool) : Prop :=
  ∀ x v₀, (P.run x v₀).1 = v₀ ∧ P.eval x v₀ = f x

/-- A **bipartite amortized branching program** (`Definition 12`) of amortized width `w ≥ 1` and
length `r + 2` over `(X, Y)`: layers `0..r` are each labeled Alice (`true`) or Bob (`false`),
transitions read `x` or `y`, and layer `r + 1` has `2` accept/reject vertices. -/
structure BipAmortizedBP (X Y : Type*) (w r m : ℕ) where
  -- Positive amortized width `w ≥ 1`.
  hw : 1 ≤ w
  -- Party assignment for layers `0..r`: `true` = Alice (`x`), `false` = Bob (`y`).
  side : Fin (r + 1) → Bool
  -- Alice's transition at layer `k : Fin r`.
  aliceStep : Fin r → X → Fin m × Fin w → Fin m × Fin w
  -- Bob's transition at layer `k : Fin r`.
  bobStep : Fin r → Y → Fin m × Fin w → Fin m × Fin w
  -- Layer `0` has size `m`: outgoing transitions at `k = 0` ignore the `Fin w` coordinate.
  aliceStep0_indep : ∀ (h0 : 0 < r) x v w₁ w₂, aliceStep ⟨0, h0⟩ x (v, w₁) = aliceStep ⟨0, h0⟩ x (v, w₂)
  -- Symmetric layer-`0` independence for Bob.
  bobStep0_indep : ∀ (h0 : 0 < r) y v w₁ w₂, bobStep ⟨0, h0⟩ y (v, w₁) = bobStep ⟨0, h0⟩ y (v, w₂)
  -- Final decision when layer `r` is labeled Alice.
  aliceFinal : X → Fin m × Fin w → Bool
  -- Final decision when layer `r` is labeled Bob.
  bobFinal : Y → Fin m × Fin w → Bool

/-- Executes layer `k : Fin r` of a `BipAmortizedBP`. -/
def BipAmortizedBP.runStep {X Y : Type*} {w r m : ℕ} (P : BipAmortizedBP X Y w r m)
    (x : X) (y : Y) (k : Fin r) (st : Fin m × Fin w) : Fin m × Fin w :=
  if P.side ⟨k.val, by omega⟩ then P.aliceStep k x st else P.bobStep k y st

/-- State in penultimate layer `r` after running `r` transitions from `(v₀, 0)`. -/
def BipAmortizedBP.run {X Y : Type*} {w r m : ℕ} (P : BipAmortizedBP X Y w r m)
    (x : X) (y : Y) (v₀ : Fin m) : Fin m × Fin w :=
  (List.finRange r).foldl (fun st k => P.runStep x y k st) (v₀, ⟨0, P.hw⟩)

/-- Final Boolean output of a `BipAmortizedBP`. -/
def BipAmortizedBP.eval {X Y : Type*} {w r m : ℕ} (P : BipAmortizedBP X Y w r m)
    (x : X) (y : Y) (v₀ : Fin m) : Bool :=
  let st := P.run x y v₀
  if P.side ⟨r, Nat.lt_succ_self r⟩ then P.aliceFinal x st else P.bobFinal y st

/-- Correctness of a `BipAmortizedBP` (`Definition 12`). -/
def BipAmortizedBP.Computes {X Y : Type*} {w r m : ℕ} (P : BipAmortizedBP X Y w r m)
    (f : X → Y → Bool) : Prop :=
  ∀ x y v₀, (P.run x y v₀).1 = v₀ ∧ P.eval x y v₀ = f x y

/-- Strict Alice/Bob alternation of layers `0..r` in a `BipAmortizedBP`. -/
def BipAmortizedBP.Alternating {X Y : Type*} {w r m : ℕ} (P : BipAmortizedBP X Y w r m) : Prop :=
  ∀ k : Fin (r + 1), P.side k = decide (k.val % 2 = 0)

private noncomputable def bitStrZeroEquiv (s : ℕ) :
    { e : BitStr s ≃ Fin (2 ^ s) // e (fun _ => false) = ⟨0, two_pow_pos s⟩ } :=
  let eS : BitStr s ≃ Fin (2 ^ s) := Fintype.equivOfCardEq (by simp)
  let zeroS : BitStr s := fun _ => false
  let eS0 : Fin (2 ^ s) := ⟨0, two_pow_pos s⟩
  let fS : BitStr s ≃ BitStr s :=
    { toFun := fun ω => if ω = zeroS then eS.symm eS0 else if ω = eS.symm eS0 then zeroS else ω
      invFun := fun ω => if ω = zeroS then eS.symm eS0 else if ω = eS.symm eS0 then zeroS else ω
      left_inv := fun ω => by
        by_cases h1 : ω = zeroS
        · subst h1; by_cases h2 : zeroS = eS.symm eS0 <;> simp [h2]
        · by_cases h2 : ω = eS.symm eS0
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ω => by
        by_cases h1 : ω = zeroS
        · subst h1; by_cases h2 : zeroS = eS.symm eS0 <;> simp [h2]
        · by_cases h2 : ω = eS.symm eS0
          · subst h2; simp [h1]
          · simp [h1, h2] }
  ⟨fS.trans eS, by
    show eS (fS zeroS) = eS0
    simp only [fS, Equiv.coe_fn_mk, ↓reduceIte, eS.apply_symm_apply]⟩

/-- **Proposition 4 (`CC_{r,s}(f) ≤ c ↔` Length-`(r+2)` Alternating `BipAmortizedBP`):**
A function `f : X → Y → Bool` has an `r`-round, `s`-clean, `c`-catalytic protocol if and only if
there exists an alternating bipartite amortized branching program of amortized width `2 ^ s` and
length `r + 2` computing `2 ^ c` copies of `f`. -/
theorem prop4_catProtocol_iff_bipAmortizedBP {X Y : Type*} (f : X → Y → Bool) (r s c : ℕ) :
    HasCatProtocol f r s c ↔ ∃ P : BipAmortizedBP X Y (2 ^ s) r (2 ^ c), P.Alternating ∧ P.Computes f := by
  let eC : BitStr c ≃ Fin (2 ^ c) := Fintype.equivOfCardEq (by simp)
  let zeroS : BitStr s := fun _ => false
  let eS0 : Fin (2 ^ s) := ⟨0, two_pow_pos s⟩
  let eS_pair := bitStrZeroEquiv s
  let eS' : BitStr s ≃ Fin (2 ^ s) := eS_pair.1
  have heS'_zero : eS' zeroS = eS0 := eS_pair.2
  have heS'_symm_zero : eS'.symm eS0 = zeroS := by
    calc eS'.symm eS0 = eS'.symm (eS' zeroS) := congrArg eS'.symm heS'_zero.symm
      _ = zeroS := eS'.symm_apply_apply zeroS
  let eAll : BitStr c × BitStr s ≃ Fin (2 ^ c) × Fin (2 ^ s) := Equiv.prodCongr eC eS'
  constructor
  · rintro ⟨P, hP⟩
    let Q : BipAmortizedBP X Y (2 ^ s) r (2 ^ c) := {
      hw := two_pow_pos s
      side := fun k => decide (k.val % 2 = 0)
      aliceStep := fun k x st =>
        if hk : k.val = 0 then eAll (P.aliceStep k x (eC.symm st.1, zeroS))
        else eAll (P.aliceStep k x (eAll.symm st))
      bobStep := fun k y st =>
        if hk : k.val = 0 then eAll (P.bobStep k y (eC.symm st.1, zeroS))
        else eAll (P.bobStep k y (eAll.symm st))
      aliceStep0_indep := fun h0 x v w₁ w₂ => by simp
      bobStep0_indep := fun h0 y v w₁ w₂ => by simp
      aliceFinal := fun x st => P.aliceOut x (eAll.symm st)
      bobFinal := fun y st => P.bobOut y (eAll.symm st) }
    refine ⟨Q, fun _ => rfl, fun x y v₀ => ?_⟩
    have hrun_eq : Q.run x y v₀ = eAll (P.runRounds x y (eC.symm v₀)) := by
      unfold BipAmortizedBP.run CatProtocol.runRounds
      have he0 : (v₀, eS0) = eAll (eC.symm v₀, zeroS) := by simp [eAll, heS'_zero]
      rw [he0]
      have htail : ∀ (l : List (Fin r)), (∀ k ∈ l, 0 < k.val) → ∀ st : BitStr c × BitStr s,
            l.foldl (fun a k => Q.runStep x y k a) (eAll st) = eAll (l.foldl (fun a k => P.runStep x y k a) st) := by
        intro l hl st
        induction l generalizing st with
        | nil => rfl
        | cons k ks ih =>
            have hk0 : k.val ≠ 0 := Nat.ne_of_gt (hl k (by simp))
            have hstep : Q.runStep x y k (eAll st) = eAll (P.runStep x y k st) := by
              by_cases hpar : k.val % 2 = 0
              · simp only [BipAmortizedBP.runStep, CatProtocol.runStep, Q, hk0, hpar, decide_true,
                  ↓reduceIte, ↓reduceDIte, eAll.symm_apply_apply]
              · simp only [BipAmortizedBP.runStep, CatProtocol.runStep, Q, hk0, hpar, decide_false,
                  Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, eAll.symm_apply_apply]
            simp only [List.foldl_cons, hstep]
            exact ih (fun k' hk' => hl k' (by simp [hk'])) (P.runStep x y k st)
      cases r with
      | zero => rfl
      | succ r' =>
          have hfr : List.finRange (r' + 1) = ⟨0, Nat.succ_pos r'⟩ :: (List.finRange r').map Fin.succ := by
            rw [List.finRange_succ]; rfl
          change (List.finRange (r' + 1)).foldl (fun a k => Q.runStep x y k a)
              (eAll (eC.symm v₀, zeroS)) =
            eAll ((List.finRange (r' + 1)).foldl (fun a k => P.runStep x y k a)
              (eC.symm v₀, zeroS))
          rw [hfr, List.foldl_cons, List.foldl_cons]
          have h0 : Q.runStep x y ⟨0, Nat.succ_pos r'⟩ (eAll (eC.symm v₀, zeroS)) =
              eAll (P.runStep x y ⟨0, Nat.succ_pos r'⟩ (eC.symm v₀, zeroS)) := by
            simp [BipAmortizedBP.runStep, CatProtocol.runStep, Q, eAll]
          rw [h0]
          exact htail ((List.finRange r').map Fin.succ) (fun k hk => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk; exact Nat.succ_pos j.val) _
    obtain ⟨hr, he⟩ := hP x y (eC.symm v₀)
    refine ⟨?_, ?_⟩
    · rw [hrun_eq]
      change eC (P.runRounds x y (eC.symm v₀)).1 = v₀
      rw [hr, Equiv.apply_symm_apply]
    · simp only [BipAmortizedBP.eval, Q, hrun_eq, eAll.symm_apply_apply]
      simpa [CatProtocol.eval] using he
  · rintro ⟨Q, halt, hQ⟩
    let P : CatProtocol X Y r s c := {
      aliceStep := fun k x st => eAll.symm (Q.aliceStep k x (eAll st))
      bobStep := fun k y st => eAll.symm (Q.bobStep k y (eAll st))
      aliceOut := fun x st => Q.aliceFinal x (eAll st)
      bobOut := fun y st => Q.bobFinal y (eAll st) }
    refine ⟨P, fun x y τ => ?_⟩
    have hrun_eq : eAll (P.runRounds x y τ) = Q.run x y (eC τ) := by
      unfold CatProtocol.runRounds BipAmortizedBP.run
      have he0 : eAll (τ, zeroS) = (eC τ, eS0) := by simp [eAll, heS'_zero]
      rw [← he0]
      suffices hfold : ∀ (l : List (Fin r)) (st : BitStr c × BitStr s),
          eAll (l.foldl (fun a k => P.runStep x y k a) st) =
            l.foldl (fun a k => Q.runStep x y k a) (eAll st) from hfold (List.finRange r) _
      intro l st
      induction l generalizing st with
      | nil => rfl
      | cons k ks ih =>
          have hstep : eAll (P.runStep x y k st) = Q.runStep x y k (eAll st) := by
            have hk := halt ⟨k.val, by omega⟩
            by_cases hpar : k.val % 2 = 0
            · simp [CatProtocol.runStep, BipAmortizedBP.runStep, P, hk, hpar, Equiv.apply_symm_apply]
            · simp [CatProtocol.runStep, BipAmortizedBP.runStep, P, hk, hpar, Equiv.apply_symm_apply]
          simp only [List.foldl_cons, hstep, ih]
    obtain ⟨hr, he⟩ := hQ x y (eC τ)
    refine ⟨?_, ?_⟩
    · have h1 := congrArg Prod.fst hrun_eq
      change eC (P.runRounds x y τ).1 = (Q.run x y (eC τ)).1 at h1
      rw [hr] at h1
      exact eC.injective h1
    · have hlast := halt ⟨r, Nat.lt_succ_self r⟩
      simp only [CatProtocol.eval, P, hrun_eq]
      by_cases hpar : r % 2 = 0
      · simp only [hpar, ↓reduceIte]
        simpa [BipAmortizedBP.eval, hlast, hpar] using he
      · simp only [hpar, ↓reduceIte]
        simpa [BipAmortizedBP.eval, hlast, hpar] using he

/-- **Amortized BP → Bipartite Amortized BP:** Any layered `AmortizedBP` on `(x, y)` of length
`r + 2` and amortized width `2 ^ s` computing `2 ^ c` copies of `f (x, y)` embeds directly as a
`BipAmortizedBP` over `BitStr na × BitStr nb`, collapsing arbitrary input partition into catalytic
communication once adjacent same-party layers are merged (yielding `Corollaries 3–4`). -/
def amortizedBP_to_bip {na nb s r c : ℕ} (P : AmortizedBP (na + nb) (2 ^ s) r (2 ^ c)) :
    BipAmortizedBP (BitStr na) (BitStr nb) (2 ^ s) r (2 ^ c) where
  hw := P.hw
  side := fun k => decide ((P.coord k).val < na)
  aliceStep := fun k x st =>
    P.step k (if h : (P.coord ⟨k.val, by omega⟩).val < na then x ⟨_, h⟩ else false) st
  bobStep := fun k y st =>
    P.step k (if h : na ≤ (P.coord ⟨k.val, by omega⟩).val then
      y ⟨(P.coord ⟨k.val, by omega⟩).val - na, by omega⟩ else false) st
  aliceStep0_indep := fun h0 x v w₁ w₂ => P.step0_indep h0 _ v w₁ w₂
  bobStep0_indep := fun h0 y v w₁ w₂ => P.step0_indep h0 _ v w₁ w₂
  aliceFinal := fun x st =>
    P.finalOut (if h : (P.coord ⟨r, Nat.lt_succ_self r⟩).val < na then x ⟨_, h⟩ else false) st
  bobFinal := fun y st =>
    P.finalOut (if h : na ≤ (P.coord ⟨r, Nat.lt_succ_self r⟩).val then
      y ⟨(P.coord ⟨r, Nat.lt_succ_self r⟩).val - na, by omega⟩ else false) st

/-- Correctness preservation under `amortizedBP_to_bip`. -/
theorem amortizedBP_to_bip_computes {na nb s r c : ℕ}
    (P : AmortizedBP (na + nb) (2 ^ s) r (2 ^ c))
    (f : BitStr (na + nb) → Bool) (hP : P.Computes f) :
    (amortizedBP_to_bip P).Computes (fun x y =>
      f fun i => if h : i.val < na then x ⟨i.val, h⟩ else y ⟨i.val - na, by omega⟩) := by
  intro x y v₀
  let xy : BitStr (na + nb) := fun i =>
    if h : i.val < na then x ⟨i.val, h⟩ else y ⟨i.val - na, by omega⟩
  have hrun : (amortizedBP_to_bip P).run x y v₀ = P.run xy v₀ := by
    unfold BipAmortizedBP.run AmortizedBP.run
    congr 1
    funext st k
    simp only [BipAmortizedBP.runStep, amortizedBP_to_bip]
    by_cases hk : (P.coord ⟨k.val, by omega⟩).val < na
    · simp [hk, xy]
    · simp [hk, show na ≤ (P.coord ⟨k.val, by omega⟩).val by omega, xy]
  obtain ⟨hr, he⟩ := hP xy v₀
  refine ⟨by rw [hrun]; exact hr, ?_⟩
  dsimp only [BipAmortizedBP.eval]
  rw [hrun]
  dsimp only [amortizedBP_to_bip]
  by_cases hrf : (P.coord ⟨r, Nat.lt_succ_self r⟩).val < na
  · simp only [hrf, decide_true, ↓reduceIte, ↓reduceDIte]
    simp only [xy, AmortizedBP.eval, hrf, ↓reduceDIte] at he
    exact he
  · have hna_le : na ≤ (P.coord ⟨r, Nat.lt_succ_self r⟩).val := by omega
    simp only [hrf, hna_le, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    simp only [xy, AmortizedBP.eval, hrf, ↓reduceDIte] at he
    exact he

/-- Compresses an arbitrary-side `BipAmortizedBP` of `r` transition layers into an alternating
cat protocol with `r' ≤ 2 * r + 1` rounds (`2 * r` when layer `r` is Alice, `2 * r + 1` when Bob),
using `2` rounds per branching-program layer (`0` extra clean bits needed, valid for all `s ≥ 0`). -/
theorem bipAmortizedBP_to_catProtocol {X Y : Type*} {r s c : ℕ}
    (P : BipAmortizedBP X Y (2 ^ s) r (2 ^ c)) {f : X → Y → Bool} (hP : P.Computes f) :
    ∃ r' : ℕ, r' ≤ 2 * r + 1 ∧ HasCatProtocol f r' s c := by
  let eC : BitStr c ≃ Fin (2 ^ c) := Fintype.equivOfCardEq (by simp)
  let zeroS : BitStr s := fun _ => false
  let eS0 : Fin (2 ^ s) := ⟨0, two_pow_pos s⟩
  let eS_pair := bitStrZeroEquiv s
  let eS' : BitStr s ≃ Fin (2 ^ s) := eS_pair.1
  have heS'_zero : eS' zeroS = eS0 := eS_pair.2
  have heS'_symm_zero : eS'.symm eS0 = zeroS := by rw [← heS'_zero, Equiv.symm_apply_apply]
  let eAll : BitStr c × BitStr s ≃ Fin (2 ^ c) × Fin (2 ^ s) := Equiv.prodCongr eC eS'
  let r' := if P.side ⟨r, Nat.lt_succ_self r⟩ then 2 * r else 2 * r + 1
  have hr'_le : r' ≤ 2 * r + 1 := by dsimp only [r']; split_ifs <;> omega
  let Q : CatProtocol X Y r' s c := {
    aliceStep := fun k x st =>
      if hk : k.val / 2 < r then
        if P.side ⟨k.val / 2, by omega⟩ then eAll.symm (P.aliceStep ⟨k.val / 2, hk⟩ x (eAll st))
        else st
      else st
    bobStep := fun k y st =>
      if hk : k.val / 2 < r then
        if P.side ⟨k.val / 2, by omega⟩ then st
        else eAll.symm (P.bobStep ⟨k.val / 2, hk⟩ y (eAll st))
      else st
    aliceOut := fun x st => P.aliceFinal x (eAll st)
    bobOut := fun y st => P.bobFinal y (eAll st) }
  refine ⟨r', hr'_le, Q, fun x y τ => ?_⟩
  have hfold : ∀ m (hm : m ≤ r), ((List.finRange (2 * m)).foldl (fun st k =>
        Q.runStep x y ⟨k.val, by dsimp only [r']; split_ifs <;> omega⟩ st) (τ, zeroS)) =
      eAll.symm ((List.finRange m).foldl (fun st k =>
        P.runStep x y ⟨k.val, by omega⟩ st) (eC τ, eS0)) := by
    intro m hm
    induction m with
    | zero =>
        simp [List.finRange_zero, eAll, heS'_symm_zero]
    | succ m ih =>
        have hstep_m : List.finRange (2 * (m + 1)) = (List.finRange (2 * m)).map (Fin.castLE (by omega)) ++
              [⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            simp only [List.getElem_finRange]
            rcases Nat.lt_or_ge i (2 * m) with hlt | hge
            · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map, List.getElem_finRange]; rfl
            · rw [List.getElem_append_right (by simp; exact hge)]
              simp only [List.length_map, List.length_finRange]
              simp only [List.length_finRange] at hi1
              have hc : i - 2 * m = 0 ∨ i - 2 * m = 1 := by omega
              rcases hc with h0 | h1
              · simp [h0, Fin.ext_iff]; omega
              · simp [h1, Fin.ext_iff]; omega
        have hstep_b : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [⟨m, Nat.lt_succ_self m⟩] :=
          List.finRange_succ_last
        have hrec : (List.finRange (2 * m)).foldl (fun st k =>
            Q.runStep x y ⟨k.val, by dsimp only [r']; split_ifs <;> omega⟩ st) (τ, zeroS) =
            eAll.symm ((List.finRange m).foldl (fun st k =>
              P.runStep x y ⟨k.val, by omega⟩ st) (eC τ, eS0)) := ih (by omega)
        rw [hstep_m, List.foldl_append, List.foldl_map]
        have hcast_q : ((List.finRange (2 * m)).foldl (fun st k =>
            Q.runStep x y ⟨(Fin.castLE (by omega : 2 * m ≤ 2 * (m + 1)) k).val,
              by dsimp only [r']; split_ifs <;> omega⟩ st) (τ, zeroS)) =
            eAll.symm ((List.finRange m).foldl (fun st k =>
              P.runStep x y ⟨k.val, by omega⟩ st) (eC τ, eS0)) := hrec
        rw [hcast_q]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hstep_b, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
        have hdiv1 : (2 * m) / 2 = m := by omega
        have hdiv2 : (2 * m + 1) / 2 = m := by omega
        have hmod1 : (2 * m) % 2 = 0 := by omega
        have hmod2 : ¬ ((2 * m + 1) % 2 = 0) := by omega
        have hm_lt : m < r := by omega
        simp only [CatProtocol.runStep, hmod1, hmod2, ↓reduceIte, Q, hdiv1, hdiv2, hm_lt, ↓reduceDIte]
        by_cases hside : P.side ⟨m, by omega⟩
        · simp only [BipAmortizedBP.runStep, hside, ↓reduceIte, Equiv.apply_symm_apply]
          rfl
        · simp only [BipAmortizedBP.runStep, hside, Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
          rfl
  have hrun_eq : Q.runRounds x y τ = eAll.symm (P.run x y (eC τ)) := by
    unfold CatProtocol.runRounds BipAmortizedBP.run
    have heS0_eq : (⟨0, P.hw⟩ : Fin (2 ^ s)) = eS0 := rfl
    rw [heS0_eq]
    by_cases hlast : P.side ⟨r, Nat.lt_succ_self r⟩
    · have hr'_eq : r' = 2 * r := by dsimp only [r']; simp [hlast]
      have hfr : List.finRange r' = (List.finRange (2 * r)).map (Fin.castLE (by omega)) := by
        apply List.ext_getElem
        · simp [hr'_eq]
        · intro i _ _; simp
      rw [hfr, List.foldl_map]
      exact hfold r le_rfl
    · have hr'_eq : r' = 2 * r + 1 := by dsimp only [r']; simp [hlast]
      have hfr : List.finRange r' = (List.finRange (2 * r)).map (Fin.castLE (by omega)) ++ [⟨2 * r, by omega⟩] := by
        apply List.ext_getElem
        · simp [hr'_eq]
        · intro i hi1 _
          simp only [List.getElem_finRange]
          rcases Nat.lt_or_ge i (2 * r) with hlt | hge
          · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map, List.getElem_finRange]; rfl
          · rw [List.getElem_append_right (by simp; exact hge)]
            simp only [List.length_map, List.length_finRange] at hi1 ⊢
            have : i - 2 * r = 0 := by omega
            simp [this, Fin.ext_iff]; omega
      rw [hfr, List.foldl_append, List.foldl_map]
      have hf0 := hfold r le_rfl
      have hconv : (List.finRange (2 * r)).foldl (fun st k =>
          Q.runStep x y (Fin.castLE (by omega) k) st) (τ, zeroS) =
          eAll.symm (List.foldl (fun st k => P.runStep x y k st) (eC τ, eS0)
            (List.finRange r)) := hf0
      rw [hconv, List.foldl_cons, List.foldl_nil]
      simp only [CatProtocol.runStep, show (2 * r) % 2 = 0 by omega, ↓reduceIte, Q,
        show ¬ ((2 * r) / 2 < r) by omega, ↓reduceDIte]
  obtain ⟨hr, he⟩ := hP x y (eC τ)
  refine ⟨?_, ?_⟩
  · rw [hrun_eq]
    have h1 := congrArg eC.symm hr
    simpa [eAll] using h1
  · simp only [CatProtocol.eval, BipAmortizedBP.eval] at he ⊢
    rw [hrun_eq]
    by_cases hlast : P.side ⟨r, Nat.lt_succ_self r⟩
    · have hpar : r' % 2 = 0 := by dsimp only [r']; simp [hlast]
      simp only [hpar, hlast, ↓reduceIte, Q, eAll.apply_symm_apply] at he ⊢
      exact he
    · have hpar : r' % 2 = 1 := by dsimp only [r']; simp [hlast]
      simp only [hpar, hlast, Bool.false_eq_true, ↓reduceIte, Q, eAll.apply_symm_apply] at he ⊢
      exact he

/-- **Corollary 3 & Corollary 4 (`CM22` / `CM23` → Catalytic Communication):**
Any non-bipartite amortized branching program of length `r + 2`, amortized width `2 ^ s`,
computing `2 ^ c` copies of `f` (`f : BitStr (na + nb) → Bool`) yields a catalytic
communication protocol computing the split function in at most `2 * r + 1` rounds,
`s` clean bits, and `c` catalytic bits. -/
theorem amortizedBP_to_catProtocol {na nb r s c : ℕ}
    (P : AmortizedBP (na + nb) (2 ^ s) r (2 ^ c)) (f : BitStr (na + nb) → Bool)
    (hP : P.Computes f) :
    ∃ r' : ℕ, r' ≤ 2 * r + 1 ∧ HasCatProtocol (fun (x : BitStr na) (y : BitStr nb) =>
      f fun i => if h : i.val < na then x ⟨i.val, h⟩ else y ⟨i.val - na, by omega⟩) r' s c :=
  bipAmortizedBP_to_catProtocol (amortizedBP_to_bip P) (amortizedBP_to_bip_computes P f hP)

/-! ## Section 3: `[F-PSW25-6]` Four-Fold Refutation & `[P2-PSW25-E7]` `s = 3` Multi-Round `TC^0` -/

/-- Literal formulation of PSW '25 `Algorithm 2` `Power(r*, P, k)` at `k = 1` over a ring `R`
(`i = 1`: `r* -= -r₁`, `r₂ += f`, `r₁ += r₂`, `r* += r₂`, `r₂ -= f`, `r* += -r₁`). -/
def psw25Alg2Power1 {R : Type*} [Ring R] (r0 r1 r2 f : R) : R × R × R :=
  let r0_1 := r0 - (-1) ^ 1 * (1 : R) * r1 * r2 ^ 0
  let r2_1 := r2 + f
  let r1_1 := r1 + r2_1
  let r0_2 := r0_1 + r2_1 ^ 1
  let r2_2 := r2_1 - f
  let r0_3 := r0_2 + (-1) ^ 1 * (1 : R) * r1_1 * r2_2 ^ 0
  (r0_3, r1_1, r2_2)

/-- **`[F-PSW25-6]` Defect 1 (`Algorithm 2 Power` Telescoping Bug at `k = 1`):**
Running `psw25Alg2Power1` outputs `r0` (adding `0`, NOT `f^1 = f`!) while leaving helper register `r₁`
corrupted at `r₁ + r₂ + f`. -/
theorem alg2_power_fails_at_k1 {R : Type*} [CommRing R] (r0 r1 r2 f : R) :
    psw25Alg2Power1 r0 r1 r2 f = (r0, r1 + r2 + f, r2) := by
  unfold psw25Alg2Power1
  ext <;> ring

/-- **`[F-PSW25-6]` Defect 2a (Odd-Cycle `C_p` 2-Coloring Impossibility):**
For every odd `p` (`p % 2 = 1`), `ZMod p` has zero proper 2-colorings (`col z ≠ col (z + 1)`). -/
theorem odd_cycle_no_two_coloring {p : ℕ} (hp : p % 2 = 1) :
    ¬ ∃ col : ZMod p → Fin 2, ∀ z : ZMod p, col z ≠ col (z + 1) := by
  rintro ⟨col, hcol⟩
  have hk : ∀ k : ℕ, (k % 2 = 0 → col (k : ZMod p) = col 0) ∧ (k % 2 = 1 → col (k : ZMod p) ≠ col 0) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => by simp, fun h => by omega⟩
    | succ k ih =>
        have hstep := hcol (k : ZMod p)
        rw [show ((k + 1 : ℕ) : ZMod p) = (k : ZMod p) + 1 by push_cast; rfl]
        refine ⟨fun he => ?_, fun ho => ?_⟩
        · have hk1 := ih.2 (by omega)
          have hk01 : (col (k : ZMod p)).val = 0 ∨ (col (k : ZMod p)).val = 1 := by
            have := (col (k : ZMod p)).isLt; omega
          have hc01 : (col 0).val = 0 ∨ (col 0).val = 1 := by have := (col 0).isLt; omega
          have hnxt : (col ((k : ZMod p) + 1)).val < 2 := (col _).isLt
          have heq : (col ((k : ZMod p) + 1)).val = (col 0).val := by
            have hne1 : (col (k : ZMod p)).val ≠ (col ((k : ZMod p) + 1)).val := fun h => hstep (Fin.ext h)
            have hne2 : (col (k : ZMod p)).val ≠ (col 0).val := fun h => hk1 (Fin.ext h)
            omega
          exact Fin.ext heq
        · have hk0 := ih.1 (by omega)
          rw [hk0] at hstep
          exact hstep.symm
  have hp_eq : (p : ZMod p) = 0 := ZMod.natCast_self p
  have ho := (hk p).2 hp
  rw [hp_eq] at ho
  exact ho rfl

/-- **`[F-PSW25-6]` Defect 2b (`s = 1` `𝔽_p` `{0..p-1}` vs `{1..p}` Parity Bug):**
For any odd `p ≥ 3`, evaluating `parity {0..p-1} 0` vs `parity {1..p} 0` at `σ_out = 0` (`f = 0`)
returns `0 ≠ 1`, falsely claiming `f = 1` when no change occurred. -/
theorem odd_prime_parity_trick_fails {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) :
    let valZeroRange := (0 : ZMod p).val
    let valOneRange := p
    valZeroRange % 2 ≠ valOneRange % 2 := by
  have : NeZero p := ⟨by omega⟩
  simp [ZMod.val_zero, hp_odd]

/-- **`[F-PSW25-6]` Defect 3 (Missing `P⁻¹` Breaks Catalytic Reset):**
Over `ZMod p` (`2 ≤ p`), adding `1` (`f = 1`) without executing `P⁻¹` changes `τ` to `τ + 1 ≠ τ`. -/
theorem uncomputed_P_breaks_reset {p : ℕ} (hp : 2 ≤ p) (τ : ZMod p) : τ + 1 ≠ τ := by
  intro h
  have h1 : (1 : ZMod p) = 0 := by linear_combination h
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_one p, ZMod.val_zero] at hval
  exact one_ne_zero hval

/-- **`[F-PSW25-6]` Defect 4 (Modulus Mismatch `p ^ m ≠ 2 ^ c`):**
For every odd `p` and `c ≥ 1`, `p ^ m ≠ 2 ^ c` (so `Fin (p ^ m)` cannot pack surjectively into
`Fin (2 ^ c)` without block overflow bits). -/
theorem odd_prime_pow_ne_two_pow {p m c : ℕ} (hp_odd : p % 2 = 1) (hc : 1 ≤ c) :
    p ^ m ≠ 2 ^ c := by
  intro heq
  have hl : (p ^ m) % 2 = 1 := by
    clear heq
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  have hr : (2 ^ c) % 2 = 0 := by
    have : c = (c - 1) + 1 := by omega
    rw [this, pow_succ, Nat.mul_mod_left]
  rw [heq] at hl
  omega

/-- **`[P2-PSW25-E7]` Refutation of Naive `s = 2` Multi-Round `B₀ ∪ B₁` Sketch:**
Phase 2 Round 2 must simultaneously distinguish `{DONE_0, DONE_1}` (`2` finished states) and
`{H_0, H_1, H_2}` (`3` active `h₃`-colored states), requiring `5` distinct states (`> 4 = 2^2`).
At `M = 20, c = 5`, `τ₁ = 10 ∈ B₀` and `τ₂ = 25 ∈ B₁ \ B₀` collide under any `Fin 5 → BitStr 2`
encoding. -/
theorem s2_insufficient_for_phase_two_states :
    (¬ ∃ enc : Fin 5 → BitStr 2, Function.Injective enc) ∧
    (∃ M c : ℕ, M ≤ 2 ^ c ∧ 2 ^ c < 2 * M ∧ ∃ τ₁ τ₂ : Fin (2 ^ c), τ₁.val < M ∧ M ≤ τ₂.val ∧
        ∀ enc : Fin 5 → Fin 4, ∃ a b : Fin 5, a ≠ b ∧ enc a = enc b) := by
  refine ⟨fun ⟨enc, hinj⟩ => ?_, 20, 5, by decide, by decide, ⟨10, by decide⟩,
    ⟨25, by decide⟩, by decide, by decide, fun enc => ?_⟩
  · have hc := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_fin, card_bitStr_eq] at hc
    omega
  · by_contra hall
    push Not at hall
    have hinj : Function.Injective enc := fun a b hab => by
      by_contra hne; exact hall a b hne hab
    have hc := Fintype.card_le_of_injective enc hinj
    simp at hc

/-- Explicit 3-coloring `h₃ : ZMod p → Fin 3` for odd `p ≥ 3`:
`z ↦ 2` when `z.val + 1 = p`, and `z.val % 2` otherwise. -/
def h3Mod (p : ℕ) (z : ZMod p) : Fin 3 := if z.val + 1 = p then ⟨2, by decide⟩
  else ⟨z.val % 2, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2)) (by decide : 2 < 3)⟩

/-- Every transition `z ↦ z + 1` flips `h3Mod p` to a strictly distinct color (`C_p` has a proper
3-coloring for every odd `p ≥ 3`). -/
theorem h3Mod_add_one_ne {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (z : ZMod p) :
    h3Mod p z ≠ h3Mod p (z + 1) := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hz_lt : z.val < p := ZMod.val_lt z
  have hadd : (z + 1).val = (z.val + 1) % p := by rw [ZMod.val_add, ZMod.val_one p]
  unfold h3Mod
  by_cases htop : z.val + 1 = p
  · have hz1 : (z + 1).val = 0 := by rw [hadd, htop, Nat.mod_self]
    have h0_ne : (z + 1).val + 1 ≠ p := by rw [hz1]; omega
    simp only [htop, h0_ne, ↓reduceIte]
    intro heq
    have hv : (2 : ℕ) = (z + 1).val % 2 := congrArg Fin.val heq
    rw [hz1] at hv
    omega
  · have hlt_p : z.val + 1 < p := by omega
    have hz1 : (z + 1).val = z.val + 1 := by rw [hadd, Nat.mod_eq_of_lt hlt_p]
    by_cases hmid : z.val + 2 = p
    · have h1_top : (z + 1).val + 1 = p := by omega
      simp only [htop, h1_top, ↓reduceIte]
      intro heq
      have hv : z.val % 2 = 2 := congrArg Fin.val heq
      omega
    · have h1_ntop : (z + 1).val + 1 ≠ p := by omega
      simp only [htop, h1_ntop, ↓reduceIte]
      intro heq
      have hv : z.val % 2 = (z + 1).val % 2 := congrArg Fin.val heq
      rw [hz1] at hv
      omega

private def blockEncode {M c : ℕ} (hM_le : M ≤ 2 ^ c) (hpow_lt : 2 ^ c < 2 * M)
    (t : Fin (2 ^ c)) : Bool × Fin M :=
  if h : M ≤ t.val then
    (true, ⟨t.val - (2 ^ c - M), by omega⟩)
  else
    (false, ⟨t.val, by omega⟩)

private def blockDecode {M c : ℕ} (hM_le : M ≤ 2 ^ c) (b : Bool) (idx : Fin M) : Fin (2 ^ c) :=
  if b then ⟨idx.val + (2 ^ c - M), by omega⟩ else ⟨idx.val, by omega⟩

private theorem blockDecode_encode {M c : ℕ} (hM_le : M ≤ 2 ^ c) (hpow_lt : 2 ^ c < 2 * M)
    (t : Fin (2 ^ c)) :
    let p := blockEncode hM_le hpow_lt t
    blockDecode hM_le p.1 p.2 = t := by
  dsimp only [blockEncode, blockDecode]
  by_cases h : M ≤ t.val
  · simp only [h, ↓reduceDIte, ↓reduceIte]; apply Fin.ext; dsimp only; omega
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]

private theorem blockEncode_decode_false {M c : ℕ} (hM_le : M ≤ 2 ^ c) (idx : Fin M) :
    (blockDecode hM_le false idx).val < M := idx.isLt

/-- Instruction-level Alice input-locality predicate: every `addInput` reads `< na`. -/
def AliceOnly {R ι ρ : Type*} [Preorder ι] (na : ι) (P : PNP.BCKLS14.Prog R ι ρ) : Prop :=
  ∀ I ∈ P, ∀ t k c, I = PNP.BCKLS14.Instr.addInput t k c → k < na

/-- Instruction-level Bob input-locality predicate: every `addInput` reads `≥ na`. -/
def BobOnly {R ι ρ : Type*} [Preorder ι] (na : ι) (P : PNP.BCKLS14.Prog R ι ρ) : Prop :=
  ∀ I ∈ P, ∀ t k c, I = PNP.BCKLS14.Instr.addInput t k c → na ≤ k

/-- Programs that read no input (`addInput` never appears). -/
def InputFree {R ι ρ : Type*} (P : PNP.BCKLS14.Prog R ι ρ) : Prop :=
  ∀ I ∈ P, ∀ t k c, I ≠ PNP.BCKLS14.Instr.addInput t k c

private theorem InputFree.aliceOnly {R : Type*} {na : ℕ} {ρ : Type*}
    {P : PNP.BCKLS14.Prog R ℕ ρ} (h : InputFree P) : AliceOnly na P :=
  fun I hI t k c heq => absurd heq (h I hI t k c)

private theorem InputFree.bobOnly {R : Type*} {na : ℕ} {ρ : Type*}
    {P : PNP.BCKLS14.Prog R ℕ ρ} (h : InputFree P) : BobOnly na P :=
  fun I hI t k c heq => absurd heq (h I hI t k c)

private theorem InputFree.append {R ι ρ : Type*} {P Q : PNP.BCKLS14.Prog R ι ρ}
    (hP : InputFree P) (hQ : InputFree Q) : InputFree (P ++ Q) := by
  intro I hI t k c
  rcases List.mem_append.mp hI with h | h
  · exact hP I h t k c
  · exact hQ I h t k c

private theorem InputFree.inv {R ι ρ : Type*} [Neg R] {P : PNP.BCKLS14.Prog R ι ρ}
    (hP : InputFree P) : InputFree (PNP.BCKLS14.Prog.inv P) := fun I hI t k c heq => by
  obtain ⟨J, hJ, rfl⟩ := PNP.BCKLS14.Prog.mem_inv.mp hI
  cases J with
  | addInput t' k' c' => exact hP (.addInput t' k' c') hJ t' k' c' rfl
  | _ => cases heq

private theorem AliceOnly.append {R : Type*} {na : ℕ} {ρ : Type*}
    {P Q : PNP.BCKLS14.Prog R ℕ ρ} (hP : AliceOnly na P) (hQ : AliceOnly na Q) :
    AliceOnly na (P ++ Q) := fun I hI t k c heq => by
  rcases List.mem_append.mp hI with h | h
  · exact hP I h t k c heq
  · exact hQ I h t k c heq

private theorem BobOnly.append {R : Type*} {na : ℕ} {ρ : Type*}
    {P Q : PNP.BCKLS14.Prog R ℕ ρ} (hP : BobOnly na P) (hQ : BobOnly na Q) :
    BobOnly na (P ++ Q) := fun I hI t k c heq => by
  rcases List.mem_append.mp hI with h | h
  · exact hP I h t k c heq
  · exact hQ I h t k c heq

private theorem AliceOnly.inv {R : Type*} {na : ℕ} {ρ : Type*} [Neg R]
    {P : PNP.BCKLS14.Prog R ℕ ρ} (hP : AliceOnly na P) :
    AliceOnly na (PNP.BCKLS14.Prog.inv P) := fun I hI t k c heq => by
  obtain ⟨J, hJ, rfl⟩ := PNP.BCKLS14.Prog.mem_inv.mp hI
  cases J with
  | addInput t' k' c' => cases heq; exact hP (.addInput t k c') hJ t k c' rfl
  | _ => cases heq

private theorem BobOnly.inv {R : Type*} {na : ℕ} {ρ : Type*} [Neg R]
    {P : PNP.BCKLS14.Prog R ℕ ρ} (hP : BobOnly na P) :
    BobOnly na (PNP.BCKLS14.Prog.inv P) := fun I hI t k c heq => by
  obtain ⟨J, hJ, rfl⟩ := PNP.BCKLS14.Prog.mem_inv.mp hI
  cases J with
  | addInput t' k' c' => cases heq; exact hP (.addInput t k c') hJ t k c' rfl
  | _ => cases heq

private theorem exec_eq_of_aliceOnly {R : Type*} [Ring R] {ρ : Type*} [DecidableEq ρ]
    {na : ℕ} {P : PNP.BCKLS14.Prog R ℕ ρ} (hA : AliceOnly na P)
    {x₁ x₂ : ℕ → R} (hagr : ∀ k < na, x₁ k = x₂ k) (σ : ρ → R) :
    PNP.BCKLS14.exec P x₁ σ = PNP.BCKLS14.exec P x₂ σ := by
  induction P generalizing σ with
  | nil => rfl
  | cons I P ih =>
      have hA_I : ∀ t k c, I = .addInput t k c → k < na := fun t k c h => hA I (by simp) t k c h
      have hstep : I.step x₁ σ = I.step x₂ σ := by
        cases I with
        | addConst _ _ | addLin _ _ _ _ | addMul _ _ _ _ _ _ | addPowMul _ _ _ _ _ _ _ _ => rfl
        | addInput t k c =>
            simp only [PNP.BCKLS14.Instr.step, PNP.BCKLS14.Instr.target, PNP.BCKLS14.Instr.val,
              hagr k (hA_I t k c rfl)]
      rw [PNP.BCKLS14.exec_cons, PNP.BCKLS14.exec_cons, hstep]
      exact ih (fun J hJ => hA J (by simp [hJ])) _

private theorem exec_eq_of_bobOnly {R : Type*} [Ring R] {ρ : Type*} [DecidableEq ρ]
    {na : ℕ} {P : PNP.BCKLS14.Prog R ℕ ρ} (hB : BobOnly na P)
    {x₁ x₂ : ℕ → R} (hagr : ∀ k, na ≤ k → x₁ k = x₂ k) (σ : ρ → R) :
    PNP.BCKLS14.exec P x₁ σ = PNP.BCKLS14.exec P x₂ σ := by
  induction P generalizing σ with
  | nil => rfl
  | cons I P ih =>
      have hB_I : ∀ t k c, I = .addInput t k c → na ≤ k := fun t k c h => hB I (by simp) t k c h
      have hstep : I.step x₁ σ = I.step x₂ σ := by
        cases I with
        | addConst _ _ | addLin _ _ _ _ | addMul _ _ _ _ _ _ | addPowMul _ _ _ _ _ _ _ _ => rfl
        | addInput t k c =>
            simp only [PNP.BCKLS14.Instr.step, PNP.BCKLS14.Instr.target, PNP.BCKLS14.Instr.val,
              hagr k (hB_I t k c rfl)]
      rw [PNP.BCKLS14.exec_cons, PNP.BCKLS14.exec_cons, hstep]
      exact ih (fun J hJ => hB J (by simp [hJ])) _

/-- Alternating odd-chunk decomposition `A₀, (B₁, A₁), ..., (B_m, A_m)` of a `BCKLS14`
transparent program starting and ending with Alice-only blocks. -/
structure AltOddChunks (R : Type*) (na : ℕ) (ρ : Type*) where
  -- Initial Alice-only instruction block.
  head : PNP.BCKLS14.Prog R ℕ ρ
  -- Subsequent alternating pairs `(Bob, Alice)`.
  pairs : List (PNP.BCKLS14.Prog R ℕ ρ × PNP.BCKLS14.Prog R ℕ ρ)
  -- Proof that `head` only reads Alice inputs `< na`.
  head_alice : AliceOnly na head
  -- Proof that each pair alternates Bob (`≥ na`) then Alice (`< na`).
  pairs_spec : ∀ p ∈ pairs, BobOnly na p.1 ∧ AliceOnly na p.2

/-- Flattens an `AltOddChunks` back into a single sequential `BCKLS14.Prog`. -/
def AltOddChunks.flatten {R : Type*} {na : ℕ} {ρ : Type*}
    (c : AltOddChunks R na ρ) : PNP.BCKLS14.Prog R ℕ ρ :=
  c.head ++ c.pairs.flatMap (fun p => p.1 ++ p.2)

private def invPairsAux {R : Type*} {na : ℕ} {ρ : Type*} [Neg R]
    (acc : PNP.BCKLS14.Prog R ℕ ρ) (hacc : AliceOnly na acc) :
    (ps : List (PNP.BCKLS14.Prog R ℕ ρ × PNP.BCKLS14.Prog R ℕ ρ)) →
    (∀ p ∈ ps, BobOnly na p.1 ∧ AliceOnly na p.2) →
    { r : PNP.BCKLS14.Prog R ℕ ρ × List (PNP.BCKLS14.Prog R ℕ ρ × PNP.BCKLS14.Prog R ℕ ρ) //
      AliceOnly na r.1 ∧ (∀ p ∈ r.2, BobOnly na p.1 ∧ AliceOnly na p.2) ∧
      r.2.length = ps.length ∧
      r.1 ++ r.2.flatMap (fun p => p.1 ++ p.2) = PNP.BCKLS14.Prog.inv (ps.flatMap fun p => p.1 ++ p.2) ++ acc }
  | [], _ => ⟨(acc, []), by
      refine ⟨hacc, fun _ h => by simp at h, rfl, ?_⟩
      simp [PNP.BCKLS14.Prog.inv]⟩
  | (B, A) :: rest, hps =>
      let hrB : BobOnly na B := (hps (B, A) (by simp)).1
      let hrA : AliceOnly na A := (hps (B, A) (by simp)).2
      let recRes := invPairsAux (PNP.BCKLS14.Prog.inv A) hrA.inv rest
        (fun p hp => hps p (by simp [hp]))
      ⟨(recRes.1.1, recRes.1.2 ++ [(PNP.BCKLS14.Prog.inv B, acc)]), recRes.2.1, fun p hp => by
          rcases List.mem_append.mp hp with hm | hm
          · exact recRes.2.2.1 p hm
          · simp only [List.mem_singleton] at hm; subst hm; exact ⟨hrB.inv, hacc⟩,
        by simp [recRes.2.2.2.1], by
          have hfl := recRes.2.2.2.2
          simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
            PNP.BCKLS14.Prog.inv_append, ← List.append_assoc] at hfl ⊢
          rw [hfl]⟩

/-- Reverses an `AltOddChunks` into an `AltOddChunks` for `Prog.inv c.flatten` with exact same
pair count (`pairs.length`). -/
def AltOddChunks.inv {R : Type*} {na : ℕ} {ρ : Type*} [Neg R]
    (c : AltOddChunks R na ρ) :
    { ci : AltOddChunks R na ρ // ci.pairs.length = c.pairs.length ∧ ci.flatten = PNP.BCKLS14.Prog.inv c.flatten } :=
  let res := invPairsAux (PNP.BCKLS14.Prog.inv c.head) c.head_alice.inv c.pairs c.pairs_spec
  ⟨{ head := res.1.1
     pairs := res.1.2
     head_alice := res.2.1
     pairs_spec := res.2.2.1 },
    res.2.2.2.1,
    by
      dsimp only [AltOddChunks.flatten]
      rw [res.2.2.2.2, PNP.BCKLS14.Prog.inv_append]⟩

private def prependMid {R : Type*} {na : ℕ} {ρ : Type*}
    (mid : PNP.BCKLS14.Prog R ℕ ρ) (hmid : InputFree mid)
    (c : AltOddChunks R na ρ) :
    { co : AltOddChunks R na ρ // co.pairs.length = c.pairs.length ∧ co.flatten = mid ++ c.flatten } :=
  ⟨{ head := mid ++ c.head
     pairs := c.pairs
     head_alice := hmid.aliceOnly.append c.head_alice
     pairs_spec := c.pairs_spec },
    rfl, by simp [AltOddChunks.flatten, List.append_assoc]⟩

private def appendPairsMid {R : Type*} {na : ℕ} {ρ : Type*} :
    (ps : List (PNP.BCKLS14.Prog R ℕ ρ × PNP.BCKLS14.Prog R ℕ ρ)) →
    (∀ p ∈ ps, BobOnly na p.1 ∧ AliceOnly na p.2) →
    (mid : PNP.BCKLS14.Prog R ℕ ρ) → InputFree mid →
    (h1 : PNP.BCKLS14.Prog R ℕ ρ) → AliceOnly na h1 →
    (h2 : PNP.BCKLS14.Prog R ℕ ρ) → AliceOnly na h2 →
    { r : PNP.BCKLS14.Prog R ℕ ρ × List (PNP.BCKLS14.Prog R ℕ ρ × PNP.BCKLS14.Prog R ℕ ρ) //
      AliceOnly na r.1 ∧ (∀ p ∈ r.2, BobOnly na p.1 ∧ AliceOnly na p.2) ∧
      r.2.length = ps.length ∧
      r.1 ++ r.2.flatMap (fun p => p.1 ++ p.2) = h1 ++ ps.flatMap (fun p => p.1 ++ p.2) ++ mid ++ h2 }
  | [], _, mid, hmid, h1, hh1, h2, hh2 => ⟨(h1 ++ mid ++ h2, []), by
      refine ⟨(hh1.append hmid.aliceOnly).append hh2, fun _ h => by simp at h, rfl, ?_⟩
      simp [List.append_assoc]⟩
  | (B, A) :: [], hps, mid, hmid, h1, hh1, h2, hh2 => ⟨(h1, [(B, A ++ mid ++ h2)]), hh1, fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨(hps (B, A) (by simp)).1, ((hps (B, A) (by simp)).2.append hmid.aliceOnly).append hh2⟩,
      rfl, by simp [List.append_assoc]⟩
  | (B, A) :: q :: rest, hps, mid, hmid, h1, hh1, h2, hh2 =>
      let recRes := appendPairsMid (q :: rest) (fun p hp => hps p (by simp [hp]))
        mid hmid A (hps (B, A) (by simp)).2 h2 hh2
      ⟨(h1, (B, recRes.1.1) :: recRes.1.2), hh1, fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hmr
          · exact ⟨(hps (B, A) (by simp)).1, recRes.2.1⟩
          · exact recRes.2.2.1 p hmr,
        by simp [recRes.2.2.2.1], by
          have hfl := recRes.2.2.2.2
          simp only [List.flatMap_cons] at hfl ⊢
          rw [List.append_assoc B recRes.1.1 _, hfl]
          simp [List.append_assoc]⟩

private def appendMid {R : Type*} {na : ℕ} {ρ : Type*}
    (c₁ : AltOddChunks R na ρ) (mid : PNP.BCKLS14.Prog R ℕ ρ) (hmid : InputFree mid)
    (c₂ : AltOddChunks R na ρ) :
    { co : AltOddChunks R na ρ // co.pairs.length = c₁.pairs.length + c₂.pairs.length ∧
      co.flatten = c₁.flatten ++ mid ++ c₂.flatten } :=
  let res := appendPairsMid c₁.pairs c₁.pairs_spec mid hmid c₁.head c₁.head_alice
    c₂.head c₂.head_alice
  ⟨{ head := res.1.1
     pairs := res.1.2 ++ c₂.pairs
     head_alice := res.2.1
     pairs_spec := fun p hp => by
       rcases List.mem_append.mp hp with h | h
       · exact res.2.2.1 p h
       · exact c₂.pairs_spec p h },
    by simp [res.2.2.2.1], by
      dsimp only [AltOddChunks.flatten]
      rw [List.flatMap_append, ← List.append_assoc, res.2.2.2.2]
      simp [List.append_assoc]⟩

private def appendEnd {R : Type*} {na : ℕ} {ρ : Type*}
    (c : AltOddChunks R na ρ) (post : PNP.BCKLS14.Prog R ℕ ρ) (hpost : InputFree post) :
    { co : AltOddChunks R na ρ // co.pairs.length = c.pairs.length ∧ co.flatten = c.flatten ++ post } :=
  let e : AltOddChunks R na ρ := ⟨post, [], hpost.aliceOnly, fun _ h => by cases h⟩
  let r := appendMid c [] (fun _ h => by cases h) e
  ⟨r.1, by simp [r.2.1, e], by simpa [e, AltOddChunks.flatten] using r.2.2⟩

private theorem inputFree_powBlock {R : Type*} [CommRing R] {ι : Type*} (L D n : ℕ) :
    InputFree (PNP.BCKLS14.powBlock L D n : PNP.BCKLS14.Prog R ι PNP.BCKLS14.Reg) := by
  intro I hI t k c heq
  obtain ⟨_, _, _, _, rfl⟩ := PNP.BCKLS14.mem_powBlock hI
  cases heq

private theorem inputFree_polyBlock {R : Type*} [CommRing R] {ι : Type*}
    (L D n : ℕ) (coeff : ℕ → ℕ → R) :
    InputFree (PNP.BCKLS14.polyBlock L D n coeff : PNP.BCKLS14.Prog R ι PNP.BCKLS14.Reg) := by
  intro I hI t k c heq
  obtain ⟨_, _, _, _, rfl⟩ := PNP.BCKLS14.mem_polyBlock hI
  cases heq

private theorem inputFree_sumBlock {R : Type*} [CommRing R] (L : ℕ) (layer : List PNP.BCKLS14.ThrGate) :
    InputFree (PNP.BCKLS14.sumBlock L layer : PNP.BCKLS14.Prog R ℕ PNP.BCKLS14.Reg) := by
  intro I hI t k c heq
  simp only [PNP.BCKLS14.sumBlock, List.mem_flatMap, List.mem_range, List.mem_map] at hI
  obtain ⟨_, _, _, _, rfl⟩ := hI
  cases heq

private theorem inputFree_negBlock {R : Type*} [CommRing R] (L : ℕ) (layer : List PNP.BCKLS14.ThrGate) :
    InputFree (PNP.BCKLS14.negBlock L layer : PNP.BCKLS14.Prog R ℕ PNP.BCKLS14.Reg) := by
  intro I hI t k c heq
  simp only [PNP.BCKLS14.negBlock, List.mem_flatMap, List.mem_range, List.mem_singleton] at hI
  obtain ⟨_, _, rfl⟩ := hI
  cases heq

private def inputProgSplit {R : Type*} [Ring R] (na nb : ℕ) :
    { p : PNP.BCKLS14.Prog R ℕ PNP.BCKLS14.Reg × PNP.BCKLS14.Prog R ℕ PNP.BCKLS14.Reg //
      AliceOnly na p.1 ∧ BobOnly na p.2 ∧
      p.1 ++ p.2 = PNP.BCKLS14.inputProg (na + nb) } :=
  let A0 : PNP.BCKLS14.Prog R ℕ PNP.BCKLS14.Reg :=
    (List.range na).flatMap fun i => [PNP.BCKLS14.Instr.addInput (0, i, PNP.BCKLS14.Role.out) i 1]
  let B0 : PNP.BCKLS14.Prog R ℕ PNP.BCKLS14.Reg := ((List.range nb).map (na + ·)).flatMap fun i =>
      [PNP.BCKLS14.Instr.addInput (0, i, PNP.BCKLS14.Role.out) i 1]
  ⟨(A0, B0), fun I hI t k c heq => by
      simp only [A0, List.mem_flatMap, List.mem_range, List.mem_singleton] at hI
      obtain ⟨i, hi, rfl⟩ := hI
      cases heq; exact hi,
    fun I hI t k c heq => by
      simp only [B0, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton] at hI
      obtain ⟨i, ⟨j, _, rfl⟩, rfl⟩ := hI
      cases heq; omega,
    by
      dsimp only [A0, B0, PNP.BCKLS14.inputProg]
      rw [← List.flatMap_append, ← List.range_add]⟩

private noncomputable def wrapPolyChunks (p na L : ℕ) (layer : List PNP.BCKLS14.ThrGate)
    (S_ch : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg) :
    { c : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg // c.pairs.length = 4 * S_ch.pairs.length ∧
      c.flatten = PNP.BCKLS14.polyProg (L + 1) (p - 1) layer.length
        (PNP.BCKLS14.layerCoeff p layer) S_ch.flatten } :=
  let S_inv := S_ch.inv
  let powB := PNP.BCKLS14.powBlock (R := ZMod p) (L + 1) (p - 1) layer.length
  let polyB := PNP.BCKLS14.polyBlock (R := ZMod p) (L + 1) (p - 1) layer.length
    (PNP.BCKLS14.layerCoeff p layer)
  let hpow := inputFree_powBlock (R := ZMod p) (L + 1) (p - 1) layer.length
  let hpoly := inputFree_polyBlock (R := ZMod p) (L + 1) (p - 1) layer.length
    (PNP.BCKLS14.layerCoeff p layer)
  let p1 := prependMid powB hpow S_ch
  let p2 := appendMid p1.1 polyB hpoly S_inv.1
  let p3 := appendMid p2.1 (PNP.BCKLS14.Prog.inv powB) hpow.inv S_ch
  let p4 := appendMid p3.1 (PNP.BCKLS14.Prog.inv polyB) hpoly.inv S_inv.1
  ⟨p4.1, by rw [p4.2.1, p3.2.1, p2.2.1, p1.2.1, S_inv.2.1]; ring, by
      dsimp only [PNP.BCKLS14.polyProg]
      rw [p4.2.2, p3.2.2, p2.2.2, p1.2.2, S_inv.2.2]⟩

private noncomputable def compileTC_baseChunks (p na nb : ℕ) (layer0 : List PNP.BCKLS14.ThrGate) :
    { c : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg // c.pairs.length = 4 ∧
      c.flatten = PNP.BCKLS14.layerProg p 0 layer0 (PNP.BCKLS14.inputProg (na + nb)) } :=
  let sp := inputProgSplit (R := ZMod p) na nb
  let A0 := sp.1.1
  let B0 := sp.1.2
  let hA0 := sp.2.1
  let hB0 := sp.2.2.1
  let hAB := sp.2.2.2
  let sb := PNP.BCKLS14.sumBlock (R := ZMod p) 0 layer0
  let nb_blk := PNP.BCKLS14.negBlock (R := ZMod p) 0 layer0
  let hsb := inputFree_sumBlock (R := ZMod p) 0 layer0
  let hnb := inputFree_negBlock (R := ZMod p) 0 layer0
  let S_ch : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg := {
    head := PNP.BCKLS14.Prog.inv sb ++ A0
    pairs := [(B0 ++ sb ++ PNP.BCKLS14.Prog.inv B0, PNP.BCKLS14.Prog.inv A0 ++ nb_blk)]
    head_alice := hsb.inv.aliceOnly.append hA0
    pairs_spec := fun pr hpr => by
      simp only [List.mem_singleton] at hpr; subst hpr
      exact ⟨(hB0.append hsb.bobOnly).append hB0.inv, hA0.inv.append hnb.aliceOnly⟩ }
  have hS_fl : S_ch.flatten = PNP.BCKLS14.sumProg 0 layer0 (PNP.BCKLS14.inputProg (na + nb)) := by
    dsimp only [AltOddChunks.flatten, S_ch, PNP.BCKLS14.sumProg, A0, B0, sb, nb_blk]
    conv_rhs => rw [← hAB, PNP.BCKLS14.Prog.inv_append]
    simp [List.append_assoc]
  let W := wrapPolyChunks p na 0 layer0 S_ch
  ⟨W.1, by rw [W.2.1]; rfl, by dsimp only [PNP.BCKLS14.layerProg]; rw [W.2.2, hS_fl]⟩

private noncomputable def stepLayerChunks (p na L : ℕ) (layer : List PNP.BCKLS14.ThrGate)
    (Q : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg) :
    { c : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg // c.pairs.length = 8 * Q.pairs.length ∧
      c.flatten = PNP.BCKLS14.layerProg p L layer Q.flatten } :=
  let sb := PNP.BCKLS14.sumBlock (R := ZMod p) L layer
  let nb_blk := PNP.BCKLS14.negBlock (R := ZMod p) L layer
  let hsb := inputFree_sumBlock (R := ZMod p) L layer
  let hnb := inputFree_negBlock (R := ZMod p) L layer
  let Q_inv := Q.inv
  let s1 := prependMid (PNP.BCKLS14.Prog.inv sb) hsb.inv Q
  let s2 := appendMid s1.1 sb hsb Q_inv.1
  let S_ch := appendEnd s2.1 nb_blk hnb
  have hS_len : S_ch.1.pairs.length = 2 * Q.pairs.length := by rw [S_ch.2.1, s2.2.1, s1.2.1, Q_inv.2.1]; ring
  have hS_fl : S_ch.1.flatten = PNP.BCKLS14.sumProg L layer Q.flatten := by
    dsimp only [PNP.BCKLS14.sumProg]
    rw [S_ch.2.2, s2.2.2, s1.2.2, Q_inv.2.2]
  let W := wrapPolyChunks p na L layer S_ch.1
  ⟨W.1, by rw [W.2.1, hS_len]; ring, by dsimp only [PNP.BCKLS14.layerProg]; rw [W.2.2, hS_fl]⟩

private noncomputable def compileRestChunks (p na L : ℕ) (rest : List (List PNP.BCKLS14.ThrGate))
    (Q : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg) :
    { c : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg // c.pairs.length = 8 ^ rest.length * Q.pairs.length ∧
      c.flatten = PNP.BCKLS14.compileLayers p L Q.flatten rest } :=
  match rest with
  | [] => ⟨Q, by simp, rfl⟩
  | layer :: tail =>
      let st := stepLayerChunks p na L layer Q
      let recRes := compileRestChunks p na (L + 1) tail st.1
      ⟨recRes.1, by
          rw [recRes.2.1, st.2.1, List.length_cons, pow_succ']
          ring,
        by
          simpa [PNP.BCKLS14.compileLayers, st.2.2] using recRes.2.2⟩

/-- Any non-empty `LayeredTC` (`1 ≤ C.depth`, `C.inputs = na + nb`) splits cleanly into an
`AltOddChunks` for `compileTC p C` with exact pair count `4 * 8 ^ (C.depth - 1)`. -/
noncomputable def compileTC_chunks (p na nb : ℕ) (C : PNP.BCKLS14.LayeredTC)
    (hInp : C.inputs = na + nb) (hd : 1 ≤ C.depth) :
    { c : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg // c.pairs.length = 4 * 8 ^ (C.depth - 1) ∧
      c.flatten = PNP.BCKLS14.compileTC p C } :=
  match hl : C.layers with
  | [] => False.elim (by simp [PNP.BCKLS14.LayeredTC.depth, hl] at hd)
  | layer0 :: rest =>
      let base := compileTC_baseChunks p na nb layer0
      let restRes := compileRestChunks p na 1 rest base.1
      ⟨restRes.1, by
          rw [restRes.2.1, base.2.1]
          simp [PNP.BCKLS14.LayeredTC.depth, hl]
          ring,
        by
          dsimp only [PNP.BCKLS14.compileTC]
          rw [hInp, hl, PNP.BCKLS14.compileLayers]
          exact restRes.2.2.trans (congrArg (fun q => PNP.BCKLS14.compileLayers p 1 q rest)
            base.2.2)⟩

private theorem AltOddChunks.flatten_list_take_succ {R : Type*} [Ring R] {ρ : Type*} [DecidableEq ρ]
    (h : PNP.BCKLS14.Prog R ℕ ρ)
    (ps : List (PNP.BCKLS14.Prog R ℕ ρ × PNP.BCKLS14.Prog R ℕ ρ))
    (j : ℕ) (hj : j < ps.length) :
    (h ++ ((ps.take (j + 1)).flatMap fun p => p.1 ++ p.2)) =
      (h ++ ((ps.take j).flatMap fun p => p.1 ++ p.2)) ++ (ps[j].1 ++ ps[j].2) := by
  have hget : ps[j]? = some ps[j] := List.getElem?_eq_getElem hj
  rw [List.take_add_one, hget, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem UsesOnly_of_flatten {R : Type*} {na : ℕ} {ρ : Type*}
    {c : AltOddChunks R na ρ} {S : Finset ρ}
    (hc : PNP.BCKLS14.UsesOnly c.flatten S) :
    PNP.BCKLS14.UsesOnly c.head S ∧
    ∀ p ∈ c.pairs, PNP.BCKLS14.UsesOnly p.1 S ∧ PNP.BCKLS14.UsesOnly p.2 S := by
  refine ⟨fun I hI => hc I (List.mem_append_left _ hI), fun p hp => ?_⟩
  refine ⟨fun I hI => hc I (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hI⟩)),
    fun I hI => hc I (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ hI⟩))⟩

/-- Combined `(x, y)` Boolean input vector as `ℕ → ZMod p`. -/
def splitInputZMod (p na nb : ℕ) (x : BitStr na) (y : BitStr nb) : ℕ → ZMod p :=
  fun i => if h : i < na then PNP.BCKLS14.encB (x ⟨i, h⟩)
    else if h2 : i < na + nb then PNP.BCKLS14.encB (y ⟨i - na, by omega⟩) else 0

/-- Combined `(x, y)` Boolean input vector as `ℕ → Bool`. -/
def splitInputBool (na nb : ℕ) (x : BitStr na) (y : BitStr nb) : ℕ → Bool := fun i => if h : i < na then x ⟨i, h⟩
    else if h2 : i < na + nb then y ⟨i - na, by omega⟩ else false

private theorem splitInputZMod_eq_encB (p na nb : ℕ) (x : BitStr na) (y : BitStr nb) (i : ℕ) :
    splitInputZMod p na nb x y i = PNP.BCKLS14.encB (splitInputBool na nb x y i) := by
  dsimp only [splitInputZMod, splitInputBool]
  split_ifs <;> simp [PNP.BCKLS14.encB]

/-- **`[P2-PSW25-E7]` Repaired `s = 3` Multi-Round Protocol for Any `LayeredTC`:**
For any prime `p ≥ 3`, width `W`, and non-empty `LayeredTC` circuit `C` (`C.inputs = na + nb`,
`1 ≤ C.depth`, `C.WidthLE W`, `C.FaninLT p`), compiling `P ++ P⁻¹` (`P = BCKLS14.compileTC p C`)
yields a genuine multi-round catalytic protocol with:
- **`s = 3`** clean bits (`8 = 2 × 4` states `(b : Bool, slot : Fin 4)` tracking block indicator `b`
  and `h₃(σ₀ out) ∈ Fin 3` in Phase 1 / `ans ∈ Fin 2` in Phase 2),
- **`2 * 8 ^ C.depth + 1 ≤ 2 * 4 ^ (2 * C.depth)`** rounds,
- **`c = Nat.clog 2 (p ^ ((C.depth + 1) * (max W 1 * (p + 2))))`** catalytic bits. -/
theorem layeredTC_in_catComm_s3 {p na nb W : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (C : PNP.BCKLS14.LayeredTC) (hInp : C.inputs = na + nb)
    (hd : 1 ≤ C.depth) (hW : C.WidthLE W) (hfan : C.FaninLT p) :
    let W' := Nat.max W 1
    let R := (C.depth + 1) * (W' * (p + 2))
    let c := Nat.clog 2 (p ^ R)
    let f : BitStr na → BitStr nb → Bool := fun x y => C.eval (splitInputBool na nb x y) 0
    2 * 8 ^ C.depth + 1 ≤ 2 * 4 ^ (2 * C.depth) ∧
    HasCatProtocol f (2 * 8 ^ C.depth + 1) 3 c := by
  intro W' R c f
  have hround_le : 2 * 8 ^ C.depth + 1 ≤ 2 * 4 ^ (2 * C.depth) := by
    have hpow : 8 ^ C.depth + 1 ≤ 16 ^ C.depth := by
      have h8 : 8 ^ 1 ≤ 8 ^ C.depth := Nat.pow_le_pow_right (by decide) hd
      have hsub : 8 ^ C.depth * 2 ≤ 16 ^ C.depth := by
        calc 8 ^ C.depth * 2 ≤ 8 ^ C.depth * 2 ^ C.depth :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
          _ = (8 * 2) ^ C.depth := (mul_pow 8 2 C.depth).symm
          _ = 16 ^ C.depth := by ring
      omega
    have h4eq : 4 ^ (2 * C.depth) = 16 ^ C.depth := by rw [pow_mul]; ring
    omega
  refine ⟨hround_le, ?_⟩
  classical
  have hp_odd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have : NeZero p := ⟨by omega⟩
  have hW' : C.WidthLE W' := by
    refine ⟨le_trans hW.1 (Nat.le_max_left _ _), fun l hl => ?_⟩
    exact ⟨le_trans (hW.2 l hl).1 (Nat.le_max_left _ _),
      fun g hg ch hch => lt_of_lt_of_le ((hW.2 l hl).2 g hg ch hch) (Nat.le_max_left _ _)⟩
  let box := PNP.BCKLS14.regBox C.depth W' (p - 1)
  have hbox_card : box.card = R := by
    rw [PNP.BCKLS14.card_regBox]
    dsimp only [R]
    congr 2
    omega
  have hW'pos : 1 ≤ W' := Nat.le_max_right W 1
  let outReg : PNP.BCKLS14.Reg := (C.depth, 0, PNP.BCKLS14.Role.out)
  have hout_mem : outReg ∈ box := by
    rw [PNP.BCKLS14.mem_regBox]
    exact ⟨le_rfl, hW'pos, Or.inl rfl⟩
  have hR_pos : 1 ≤ R := hbox_card ▸ Finset.card_pos.mpr ⟨outReg, hout_mem⟩
  let M := p ^ R
  have hM_ge3 : 3 ≤ M := le_trans hp3 (Nat.le_self_pow (by omega : R ≠ 0) p)
  have hM_pos : 0 < M := by omega
  have hM_le : M ≤ 2 ^ c := Nat.le_pow_clog (by decide) M
  have hpow_lt : 2 ^ c < 2 * M := by
    by_contra hge
    change ¬ (2 ^ Nat.clog 2 M < 2 * M) at hge
    have hle : 2 * M ≤ 2 ^ Nat.clog 2 M := by omega
    cases hk : Nat.clog 2 M with
    | zero => rw [hk, pow_zero] at hle; omega
    | succ k =>
        rw [hk, pow_succ'] at hle
        have hclog := Nat.clog_le_of_le_pow (by omega : M ≤ 2 ^ k)
        rw [hk] at hclog
        omega
  let eBox : box ≃ Fin R := Fintype.equivFinOfCardEq (by simp [hbox_card])
  let eRadix : (Fin R → ZMod p) ≃ Fin M := Fintype.equivOfCardEq (by simp [M, ZMod.card p])
  let boxToFin (σ : PNP.BCKLS14.Reg → ZMod p) : Fin M := eRadix fun i => σ (eBox.symm i).1
  let finToBox (idx : Fin M) : PNP.BCKLS14.Reg → ZMod p :=
    fun r => if hr : r ∈ box then eRadix.symm idx (eBox ⟨r, hr⟩) else 0
  have hfin_out : ∀ idx r, r ∉ box → finToBox idx r = 0 := fun idx r hr => by
    simp [finToBox, hr]
  have hbox_fin : ∀ idx, boxToFin (finToBox idx) = idx := fun idx => by
    dsimp only [boxToFin]
    have hfun : (fun i : Fin R => finToBox idx (eBox.symm i).1) = eRadix.symm idx := by
      funext i
      simp only [finToBox, (eBox.symm i).2, ↓reduceDIte, Subtype.coe_eta, eBox.apply_symm_apply]
    rw [hfun, eRadix.apply_symm_apply]
  have hfin_box : ∀ σ, (∀ r ∉ box, σ r = 0) → finToBox (boxToFin σ) = σ := fun σ hσ => by
    funext r
    by_cases hr : r ∈ box
    · simp only [finToBox, hr, ↓reduceDIte, boxToFin, eRadix.symm_apply_apply]
      exact congrArg σ (congrArg Subtype.val (eBox.symm_apply_apply ⟨r, hr⟩))
    · simp [finToBox, hr, hσ r hr]
  let eTau : BitStr c ≃ Fin (2 ^ c) := Fintype.equivOfCardEq (by simp)
  let eClean : BitStr 3 ≃ Bool × Fin 4 := Fintype.equivOfCardEq (by decide)
  let rawOfIdx (idx : Fin M) : Fin (2 ^ c) := ⟨idx.val, lt_of_lt_of_le idx.isLt hM_le⟩
  let idxOfRaw (t : Fin (2 ^ c)) : Fin M := if h : t.val < M then ⟨t.val, h⟩ else ⟨0, hM_pos⟩
  have hidx_raw : ∀ idx : Fin M, idxOfRaw (rawOfIdx idx) = idx := fun idx => by
    simp [idxOfRaw, rawOfIdx, idx.isLt]
  let ch := compileTC_chunks p na nb C hInp hd
  let P_ch := ch.1
  have hm_eq : P_ch.pairs.length = 4 * 8 ^ (C.depth - 1) := ch.2.1
  have hP_fl : P_ch.flatten = PNP.BCKLS14.compileTC p C := ch.2.2
  let m := P_ch.pairs.length
  have hr_eq : 4 * m + 1 = 2 * 8 ^ C.depth + 1 := by
    have hpow : 8 ^ C.depth = 8 * 8 ^ (C.depth - 1) := by
      conv_lhs => rw [show C.depth = (C.depth - 1) + 1 by omega, pow_succ]
      ring
    dsimp only [m]; rw [hm_eq, hpow]; ring
  have hm_pos : 1 ≤ m := by
    have h8p : 1 ≤ 8 ^ (C.depth - 1) := Nat.one_le_pow _ _ (by decide)
    dsimp only [m]; rw [hm_eq]; omega
  let P_inv_ch := P_ch.inv.1
  have hm_inv : P_inv_ch.pairs.length = m := P_ch.inv.2.1
  have hP_inv_fl : P_inv_ch.flatten = PNP.BCKLS14.Prog.inv (PNP.BCKLS14.compileTC p C) := by rw [P_ch.inv.2.2, hP_fl]
  have hUses_P : PNP.BCKLS14.UsesOnly P_ch.flatten box := by rw [hP_fl]; exact PNP.BCKLS14.compileTC_usesOnly C hW'
  have hUses_Pinv : PNP.BCKLS14.UsesOnly P_inv_ch.flatten box := by
    rw [hP_inv_fl]; exact (PNP.BCKLS14.compileTC_usesOnly C hW').inv
  have hP_chunks_uses := UsesOnly_of_flatten hUses_P
  have hPinv_chunks_uses := UsesOnly_of_flatten hUses_Pinv
  let onlyX (x : BitStr na) : ℕ → ZMod p := fun i => if h : i < na then PNP.BCKLS14.encB (x ⟨i, h⟩) else 0
  let onlyY (y : BitStr nb) : ℕ → ZMod p :=
    fun i => if h1 : na ≤ i then if h2 : i < na + nb then PNP.BCKLS14.encB (y ⟨i - na, by omega⟩)
      else 0 else 0
  have heqX : ∀ x y k, k < na → splitInputZMod p na nb x y k = onlyX x k := fun x y k hk => by
    simp [splitInputZMod, onlyX, hk]
  have heqY : ∀ x y k, na ≤ k → splitInputZMod p na nb x y k = onlyY y k := fun x y k hk => by
    have hnot : ¬ k < na := by omega
    simp [splitInputZMod, onlyY, hnot, hk]
  let proto : CatProtocol (BitStr na) (BitStr nb) (4 * m + 1) 3 c := {
    aliceStep := fun k x ⟨τ, cl⟩ =>
      if k.val = 0 then
        let (b, idx₀) := blockEncode hM_le hpow_lt (eTau τ)
        let σ₀ := finToBox idx₀
        let col₀ := h3Mod p (σ₀ outReg)
        let σ₁ := PNP.BCKLS14.exec P_ch.head (onlyX x) σ₀
        (eTau.symm (rawOfIdx (boxToFin σ₁)), eClean.symm (b, ⟨col₀.val, by omega⟩))
      else if hk_lo : k.val < 2 * m then
        let j := k.val / 2 - 1
        let σ := finToBox (idxOfRaw (eTau τ))
        let blk := if hj : j < m then (P_ch.pairs[j]).2 else []
        let σ' := PNP.BCKLS14.exec blk (onlyX x) σ
        (eTau.symm (rawOfIdx (boxToFin σ')), cl)
      else if k.val = 2 * m then
        let σ := finToBox (idxOfRaw (eTau τ))
        let σ_mid := PNP.BCKLS14.exec (P_ch.pairs[m - 1]).2 (onlyX x) σ
        let (b, slot) := eClean cl
        let ans := decide ((h3Mod p (σ_mid outReg)).val ≠ slot.val)
        let σ_next := PNP.BCKLS14.exec P_inv_ch.head (onlyX x) σ_mid
        (eTau.symm (rawOfIdx (boxToFin σ_next)), eClean.symm (b, ⟨if ans then 1 else 0, by split_ifs <;> decide⟩))
      else if hk_hi : k.val < 4 * m then
        let j := (k.val - 2 * m) / 2 - 1
        let σ := finToBox (idxOfRaw (eTau τ))
        let blk := if hj : j < P_inv_ch.pairs.length then (P_inv_ch.pairs[j]).2 else []
        let σ' := PNP.BCKLS14.exec blk (onlyX x) σ
        (eTau.symm (rawOfIdx (boxToFin σ')), cl)
      else
        let σ := finToBox (idxOfRaw (eTau τ))
        let σ_end := PNP.BCKLS14.exec (P_inv_ch.pairs[m - 1]'(hm_inv.symm ▸ by omega)).2
          (onlyX x) σ
        let (b, _) := eClean cl
        (eTau.symm (blockDecode hM_le b (boxToFin σ_end)), cl)
    bobStep := fun k y ⟨τ, cl⟩ =>
      if hk_lo : k.val < 2 * m then
        let j := (k.val - 1) / 2
        let σ := finToBox (idxOfRaw (eTau τ))
        let blk := if hj : j < m then (P_ch.pairs[j]).1 else []
        let σ' := PNP.BCKLS14.exec blk (onlyY y) σ
        (eTau.symm (rawOfIdx (boxToFin σ')), cl)
      else
        let j := (k.val - 2 * m - 1) / 2
        let σ := finToBox (idxOfRaw (eTau τ))
        let blk := if hj : j < P_inv_ch.pairs.length then (P_inv_ch.pairs[j]).1 else []
        let σ' := PNP.BCKLS14.exec blk (onlyY y) σ
        (eTau.symm (rawOfIdx (boxToFin σ')), cl)
    aliceOut := fun _ _ => false
    bobOut := fun _ ⟨_, cl⟩ => decide ((eClean cl).2.val = 1) }
  have hcomp : proto.Computes f := by
    intro x y τ
    let inp := splitInputZMod p na nb x y
    let enc0 := blockEncode hM_le hpow_lt (eTau τ)
    let b₀ := enc0.1
    let idx₀ := enc0.2
    let σ₀ := finToBox idx₀
    let col₀ := h3Mod p (σ₀ outReg)
    let cl₁ := eClean.symm (b₀, ⟨col₀.val, by omega⟩)
    have hσ₀_out : ∀ r ∉ box, σ₀ r = 0 := hfin_out idx₀
    let runUpTo (t : ℕ) (ht : t ≤ 4 * m + 1) : BitStr c × BitStr 3 := (List.finRange t).foldl (fun st k =>
        proto.runStep x y ⟨k.val, by omega⟩ st) (τ, fun _ => false)
    have hrun_step : ∀ (t : ℕ) (ht : t + 1 ≤ 4 * m + 1), runUpTo (t + 1) ht =
          proto.runStep x y ⟨t, ht⟩ (runUpTo t (Nat.le_of_succ_le ht)) := fun t ht => by
      dsimp only [runUpTo]
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
      rfl
    have hru : ∀ t₁ t₂ (h1 : t₁ ≤ 4 * m + 1) (h2 : t₂ ≤ 4 * m + 1), t₁ = t₂ →
        runUpTo t₁ h1 = runUpTo t₂ h2 := by rintro _ _ h1 h2 rfl; rfl
    have hwalk : ∀ (Q : AltOddChunks (ZMod p) na PNP.BCKLS14.Reg)
        (hQ_len : Q.pairs.length = m) (hQ_uses : PNP.BCKLS14.UsesOnly Q.flatten box)
        (start : ℕ) (hstart_even : start % 2 = 0) (hstart : start + 2 * m ≤ 4 * m + 1)
        (σ_s : PNP.BCKLS14.Reg → ZMod p) (hσ_s_out : ∀ r ∉ box, σ_s r = 0) (cl_c : BitStr 3)
        (hrun0 : runUpTo (start + 1) (by omega) =
          (eTau.symm (rawOfIdx (boxToFin (PNP.BCKLS14.exec Q.head inp σ_s))), cl_c))
        (hBstep : ∀ j (hj : j < m) (σ : PNP.BCKLS14.Reg → ZMod p), (∀ r ∉ box, σ r = 0) →
          proto.bobStep ⟨start + 2 * j + 1, by omega⟩ y
            (eTau.symm (rawOfIdx (boxToFin σ)), cl_c) =
            (eTau.symm (rawOfIdx (boxToFin (PNP.BCKLS14.exec (Q.pairs[j]'(hQ_len ▸ hj)).1
              inp σ))), cl_c))
        (hAstep : ∀ j (hj : j < m - 1) (σ : PNP.BCKLS14.Reg → ZMod p), (∀ r ∉ box, σ r = 0) →
          proto.aliceStep ⟨start + 2 * j + 2, by omega⟩ x
            (eTau.symm (rawOfIdx (boxToFin σ)), cl_c) =
            (eTau.symm (rawOfIdx (boxToFin (PNP.BCKLS14.exec (Q.pairs[j]'(by omega)).2
              inp σ))), cl_c)),
        let σ_endB := PNP.BCKLS14.exec
          ((Q.head ++ ((Q.pairs.take (m - 1)).flatMap fun q => q.1 ++ q.2)) ++ (Q.pairs[m - 1]'(by omega)).1) inp σ_s
        (∀ r ∉ box, σ_endB r = 0) ∧
        runUpTo (start + 2 * m) hstart = (eTau.symm (rawOfIdx (boxToFin σ_endB)), cl_c) := by
      intro Q hQ_len hQ_uses start hstart_even hstart σ_s hσ_s_out cl_c hrun0 hBstep hAstep
      have hQ_cu := UsesOnly_of_flatten hQ_uses
      have hinner : ∀ j (hj : j ≤ m - 1), let progj := Q.head ++ ((Q.pairs.take j).flatMap fun q => q.1 ++ q.2)
          let σj := PNP.BCKLS14.exec progj inp σ_s
          (∀ r ∉ box, σj r = 0) ∧
          runUpTo (start + 2 * j + 1) (by omega) = (eTau.symm (rawOfIdx (boxToFin σj)), cl_c) := by
        intro j hj
        induction j with
        | zero =>
            simp only [Nat.mul_zero, Nat.add_zero, List.take_zero, List.flatMap_nil, List.append_nil]
            exact ⟨fun r hr => by
              rw [PNP.BCKLS14.exec_apply_of_not_mem hQ_cu.1 inp σ_s hr]; exact hσ_s_out r hr, hrun0⟩
        | succ j ih =>
            obtain ⟨ih_out, ih_st⟩ := ih (by omega)
            have hj_m : j < Q.pairs.length := by rw [hQ_len]; omega
            have hj_p := List.getElem_mem hj_m
            let progj := Q.head ++ ((Q.pairs.take j).flatMap fun q => q.1 ++ q.2)
            let σj := PNP.BCKLS14.exec progj inp σ_s
            let σjB := PNP.BCKLS14.exec (Q.pairs[j]).1 inp σj
            let σjA := PNP.BCKLS14.exec (Q.pairs[j]).2 inp σjB
            have hσjB_out : ∀ r ∉ box, σjB r = 0 := fun r hr => by
              dsimp only [σjB]; rw [PNP.BCKLS14.exec_apply_of_not_mem (hQ_cu.2 _ hj_p).1 inp σj hr]
              exact ih_out r hr
            have hσjA_out : ∀ r ∉ box, σjA r = 0 := fun r hr => by
              dsimp only [σjA]; rw [PNP.BCKLS14.exec_apply_of_not_mem (hQ_cu.2 _ hj_p).2 inp σjB hr]
              exact hσjB_out r hr
            have hσ_eq : PNP.BCKLS14.exec (Q.head ++ ((Q.pairs.take (j + 1)).flatMap
                fun q => q.1 ++ q.2)) inp σ_s = σjA := by
              rw [AltOddChunks.flatten_list_take_succ Q.head Q.pairs j hj_m,
                PNP.BCKLS14.exec_append, PNP.BCKLS14.exec_append]
            suffices hgoal : (∀ r ∉ box, σjA r = 0) ∧ runUpTo (start + 2 * (j + 1) + 1) (by omega) =
                  (eTau.symm (rawOfIdx (boxToFin σjA)), cl_c) by
              simpa only [← hσ_eq] using hgoal
            refine ⟨hσjA_out, ?_⟩
            rw [hru _ ((start + 2 * j + 2) + 1) (by omega) (by omega) (by ring),
              hrun_step (start + 2 * j + 2) (by omega), hrun_step (start + 2 * j + 1) (by omega), ih_st]
            have hmodB : (start + 2 * j + 1) % 2 ≠ 0 := by omega
            have hmodA : (start + 2 * j + 2) % 2 = 0 := by omega
            simp only [CatProtocol.runStep, hmodB, hmodA, ↓reduceIte]
            rw [hBstep j (by omega) σj ih_out, hAstep j (by omega) σjB hσjB_out]
      obtain ⟨hpm1_out, hrun_pm1⟩ := hinner (m - 1) le_rfl
      have hqm1 : m - 1 < Q.pairs.length := by rw [hQ_len]; omega
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [PNP.BCKLS14.exec_append, PNP.BCKLS14.exec_apply_of_not_mem (hQ_cu.2 _ (List.getElem_mem hqm1)).1 inp _ hr]
        exact hpm1_out r hr
      · rw [hru _ ((start + 2 * (m - 1) + 1) + 1) hstart (by omega) (by omega), hrun_step _ (by omega), hrun_pm1]
        have hmodB : (start + 2 * (m - 1) + 1) % 2 ≠ 0 := by omega
        simp only [CatProtocol.runStep, hmodB, ↓reduceIte]
        rw [hBstep (m - 1) (by omega) _ hpm1_out]
        conv_rhs => rw [PNP.BCKLS14.exec_append]
    have hph1 := hwalk P_ch rfl hUses_P 0 rfl (by omega) σ₀ hσ₀_out cl₁
      (by
        rw [hrun_step 0 (by omega), show runUpTo 0 (by omega) = (τ, fun _ => false) by
          simp [runUpTo, List.finRange_zero]]
        simp only [CatProtocol.runStep, Nat.zero_mod, ↓reduceIte, proto]
        rw [exec_eq_of_aliceOnly P_ch.head_alice (heqX x y) σ₀])
      (fun j hj σ hσ => by
        dsimp only [proto]
        have hlt : 0 + 2 * j + 1 < 2 * m := by omega
        have hj_eq : (0 + 2 * j + 1 - 1) / 2 = j := by omega
        have hbe := (exec_eq_of_bobOnly (P_ch.pairs_spec _ (List.getElem_mem hj)).1 (heqY x y) σ).symm
        simp only [hlt, ↓reduceDIte, hj_eq, hj, Equiv.apply_symm_apply, hidx_raw, hfin_box σ hσ]
        exact congrArg (fun z => (eTau.symm (rawOfIdx (boxToFin z)), cl₁)) hbe)
      (fun j hj σ hσ => by
        have hj_m : j < m := by omega
        dsimp only [proto]
        have hne0 : 0 + 2 * j + 2 ≠ 0 := by omega
        have hlt : 0 + 2 * j + 2 < 2 * m := by omega
        have hj_eq : (0 + 2 * j + 2) / 2 - 1 = j := by omega
        have hae := (exec_eq_of_aliceOnly (P_ch.pairs_spec _ (List.getElem_mem hj_m)).2
          (heqX x y) σ).symm
        simp only [hne0, hlt, ↓reduceIte, ↓reduceDIte, hj_eq, hj_m, Equiv.apply_symm_apply, hidx_raw, hfin_box σ hσ]
        exact congrArg (fun z => (eTau.symm (rawOfIdx (boxToFin z)), cl₁)) hae)
    have hm_sub : m - 1 < m := by omega
    have hAm_al := (P_ch.pairs_spec _ (List.getElem_mem hm_sub)).2
    let prog_pm1 := P_ch.head ++ ((P_ch.pairs.take (m - 1)).flatMap fun q => q.1 ++ q.2)
    let σ_midB := PNP.BCKLS14.exec (prog_pm1 ++ (P_ch.pairs[m - 1]).1) inp σ₀
    let σ_mid := PNP.BCKLS14.exec P_ch.flatten inp σ₀
    have hflat_eq : P_ch.flatten = (prog_pm1 ++ (P_ch.pairs[m - 1]).1) ++ (P_ch.pairs[m - 1]).2 := by
      have htake : P_ch.pairs.take m = P_ch.pairs := List.take_length
      have hsuc := AltOddChunks.flatten_list_take_succ P_ch.head P_ch.pairs (m - 1) hm_sub
      rw [show m - 1 + 1 = m by omega, htake] at hsuc
      dsimp only [AltOddChunks.flatten, prog_pm1]
      simpa [List.append_assoc] using hsuc
    have hσ_mid_eq : σ_mid = PNP.BCKLS14.exec (P_ch.pairs[m - 1]).2 inp σ_midB := by
      dsimp only [σ_mid]; rw [hflat_eq, PNP.BCKLS14.exec_append]
    have hσ_midB_out : ∀ r ∉ box, σ_midB r = 0 := hph1.1
    have hσ_mid_out : ∀ r ∉ box, σ_mid r = 0 := fun r hr => by
      dsimp only [σ_mid]; rw [PNP.BCKLS14.exec_apply_of_not_mem hUses_P inp σ₀ hr]
      exact hσ₀_out r hr
    have hrun_midB : runUpTo (2 * m) (by omega) = (eTau.symm (rawOfIdx (boxToFin σ_midB)), cl₁) := by
      rw [hru (2 * m) (0 + 2 * m) (by omega) (by omega) (by omega)]
      simpa only [σ_midB, prog_pm1, PNP.BCKLS14.exec_append] using hph1.2
    have htc_corr := PNP.BCKLS14.compileTC_correct C hfan (splitInputBool na nb x y) σ₀
    have hσ_mid_corr : σ_mid outReg = σ₀ outReg + PNP.BCKLS14.encB (C.eval (splitInputBool na nb x y) 0) := by
      have hfl_eval : σ_mid = σ₀ + PNP.BCKLS14.outVec C.depth fun g =>
          PNP.BCKLS14.encB (C.eval (splitInputBool na nb x y) g) := by
        dsimp only [σ_mid]; rw [hP_fl]
        have hinp : inp = fun i => PNP.BCKLS14.encB (splitInputBool na nb x y i) :=
          funext (splitInputZMod_eq_encB p na nb x y)
        rw [hinp]; exact htc_corr
      have h1 := congrFun hfl_eval outReg
      simpa [outReg, PNP.BCKLS14.outVec] using h1
    let ans := decide ((h3Mod p (σ_mid outReg)).val ≠ col₀.val)
    have hans_eq : ans = f x y := by
      dsimp only [ans, f]
      cases hf_eval : C.eval (splitInputBool na nb x y) 0
      · rw [hσ_mid_corr, hf_eval]
        simp [PNP.BCKLS14.encB, col₀]
      · rw [hσ_mid_corr, hf_eval]
        simp only [PNP.BCKLS14.encB, ↓reduceIte, decide_eq_true_eq]
        intro heq
        exact h3Mod_add_one_ne hp3 hp_odd (σ₀ outReg) (Fin.ext heq).symm
    let cl₂ := eClean.symm (b₀, ⟨if ans then 1 else 0, by split_ifs <;> decide⟩)
    have hmid_step : runUpTo (2 * m + 1) (by omega) =
        (eTau.symm (rawOfIdx (boxToFin (PNP.BCKLS14.exec P_inv_ch.head inp σ_mid))), cl₂) := by
      rw [hrun_step (2 * m) (by omega), hrun_midB]
      have hne0 : 2 * m ≠ 0 := by omega
      have hnlt : ¬ 2 * m < 2 * m := Nat.lt_irrefl _
      have hmod0 : (2 * m) % 2 = 0 := by omega
      have hmid_al : PNP.BCKLS14.exec (P_ch.pairs[m - 1]).2 (onlyX x) σ_midB = σ_mid := by
        rw [hσ_mid_eq]; exact (exec_eq_of_aliceOnly hAm_al (heqX x y) σ_midB).symm
      have hhead_al : PNP.BCKLS14.exec P_inv_ch.head (onlyX x) σ_mid = PNP.BCKLS14.exec P_inv_ch.head inp σ_mid :=
        (exec_eq_of_aliceOnly P_inv_ch.head_alice (heqX x y) σ_mid).symm
      simp only [CatProtocol.runStep, hmod0, ↓reduceIte, proto, hne0, hnlt, ↓reduceDIte,
        Equiv.apply_symm_apply, hidx_raw, hfin_box σ_midB hσ_midB_out, hmid_al, hhead_al,
        show eClean cl₁ = (b₀, ⟨col₀.val, by omega⟩) from eClean.apply_symm_apply _]
      rfl
    have hph2 := hwalk P_inv_ch hm_inv hUses_Pinv (2 * m) (Nat.mul_mod_right 2 m) (by omega)
      σ_mid hσ_mid_out cl₂ hmid_step
      (fun j hj σ hσ => by
        have hj_inv : j < P_inv_ch.pairs.length := by rw [hm_inv]; exact hj
        dsimp only [proto]
        have hnlo : ¬ (2 * m + 2 * j + 1 < 2 * m) := by omega
        have hj_eq : (2 * m + 2 * j + 1 - 2 * m - 1) / 2 = j := by omega
        have hbe := (exec_eq_of_bobOnly (P_inv_ch.pairs_spec _ (List.getElem_mem hj_inv)).1
          (heqY x y) σ).symm
        simp only [hnlo, ↓reduceDIte, hj_eq, hj_inv, Equiv.apply_symm_apply, hidx_raw, hfin_box σ hσ]
        exact congrArg (fun z => (eTau.symm (rawOfIdx (boxToFin z)), cl₂)) hbe)
      (fun j hj σ hσ => by
        have hj_inv : j < P_inv_ch.pairs.length := by rw [hm_inv]; omega
        dsimp only [proto]
        have hne0 : 2 * m + 2 * j + 2 ≠ 0 := by omega
        have hnlo : ¬ (2 * m + 2 * j + 2 < 2 * m) := by omega
        have hnem : 2 * m + 2 * j + 2 ≠ 2 * m := by omega
        have hhi : 2 * m + 2 * j + 2 < 4 * m := by omega
        have hj_eq : (2 * m + 2 * j + 2 - 2 * m) / 2 - 1 = j := by omega
        have hae := (exec_eq_of_aliceOnly (P_inv_ch.pairs_spec _ (List.getElem_mem hj_inv)).2
          (heqX x y) σ).symm
        simp only [hne0, hnlo, hnem, hhi, ↓reduceIte, ↓reduceDIte, hj_eq, hj_inv,
          Equiv.apply_symm_apply, hidx_raw, hfin_box σ hσ]
        exact congrArg (fun z => (eTau.symm (rawOfIdx (boxToFin z)), cl₂)) hae)
    have hinv_sub : m - 1 < P_inv_ch.pairs.length := by rw [hm_inv]; omega
    have hinv_Am_al := (P_inv_ch.pairs_spec _ (List.getElem_mem hinv_sub)).2
    let inv_prog_pm1 := P_inv_ch.head ++ ((P_inv_ch.pairs.take (m - 1)).flatMap fun q => q.1 ++ q.2)
    let σ_inv_B := PNP.BCKLS14.exec (inv_prog_pm1 ++ (P_inv_ch.pairs[m - 1]).1) inp σ_mid
    have hσ_inv_B_out : ∀ r ∉ box, σ_inv_B r = 0 := hph2.1
    have hrun_4m : runUpTo (4 * m) (by omega) = (eTau.symm (rawOfIdx (boxToFin σ_inv_B)), cl₂) := by
      rw [hru (4 * m) (2 * m + 2 * m) (by omega) (by omega) (by omega)]
      exact hph2.2
    have hflat_inv_eq : P_inv_ch.flatten = (inv_prog_pm1 ++
        (P_inv_ch.pairs[m - 1]).1) ++ (P_inv_ch.pairs[m - 1]).2 := by
      have htake : P_inv_ch.pairs.take P_inv_ch.pairs.length = P_inv_ch.pairs := List.take_length
      have hsuc := AltOddChunks.flatten_list_take_succ P_inv_ch.head P_inv_ch.pairs (m - 1) hinv_sub
      rw [show m - 1 + 1 = P_inv_ch.pairs.length by rw [hm_inv]; omega, htake] at hsuc
      exact hsuc.trans (List.append_assoc _ _ _).symm
    have hσ_end_eq : PNP.BCKLS14.exec (P_inv_ch.pairs[m - 1]).2 inp σ_inv_B = σ₀ := by
      calc PNP.BCKLS14.exec (P_inv_ch.pairs[m - 1]).2 inp σ_inv_B
          = PNP.BCKLS14.exec P_inv_ch.flatten inp σ_mid := by
              dsimp only [σ_inv_B]
              rw [← PNP.BCKLS14.exec_append, ← hflat_inv_eq]
        _ = PNP.BCKLS14.exec (PNP.BCKLS14.Prog.inv (PNP.BCKLS14.compileTC p C)) inp
              (PNP.BCKLS14.exec (PNP.BCKLS14.compileTC p C) inp σ₀) := by
              rw [hP_inv_fl]; dsimp only [σ_mid]; rw [hP_fl]
        _ = σ₀ := PNP.BCKLS14.exec_inv_exec _ inp σ₀
    have hfin_al : PNP.BCKLS14.exec (P_inv_ch.pairs[m - 1]'(hm_inv.symm ▸ by omega)).2
        (onlyX x) σ_inv_B = σ₀ := by
      rw [← exec_eq_of_aliceOnly hinv_Am_al (heqX x y) σ_inv_B, hσ_end_eq]
    have hrun_final : proto.runRounds x y τ = (τ, cl₂) := by
      change runUpTo (4 * m + 1) le_rfl = (τ, cl₂)
      rw [hrun_step (4 * m) le_rfl, hrun_4m]
      have hmod0 : (4 * m) % 2 = 0 := by omega
      have hne0 : 4 * m ≠ 0 := by omega
      have hnlo : ¬ (4 * m < 2 * m) := by omega
      have hnem : 4 * m ≠ 2 * m := by omega
      have hnhi : ¬ (4 * m < 4 * m) := Nat.lt_irrefl _
      simp only [CatProtocol.runStep, hmod0, ↓reduceIte, proto, hne0, hnlo, hnem, hnhi,
        ↓reduceDIte, Equiv.apply_symm_apply, hidx_raw, hfin_box σ_inv_B hσ_inv_B_out,
        hfin_al, σ₀, hbox_fin idx₀, show eClean cl₂ = (b₀, ⟨if ans then 1 else 0, by split_ifs <;> decide⟩) from
          eClean.apply_symm_apply _]
      refine Prod.ext ?_ rfl
      rw [show blockDecode hM_le b₀ idx₀ = eTau τ from blockDecode_encode hM_le hpow_lt (eTau τ)]
      exact eTau.symm_apply_apply τ
    refine ⟨congrArg Prod.fst hrun_final, ?_⟩
    have hr_odd : (4 * m + 1) % 2 = 1 := by omega
    simp only [CatProtocol.eval, hr_odd, proto, hrun_final,
      show eClean cl₂ = (b₀, ⟨if ans then 1 else 0, by split_ifs <;> decide⟩) from
        eClean.apply_symm_apply _]
    rw [← hans_eq]
    cases ans <;> simp
  exact hr_eq ▸ ⟨proto, hcomp⟩

/-! ## Section 4: Arbitrary `TC0Circuit` (`InTC0`) → `LayeredTC` Compiler & `MAJ_3` Witness -/

/-- Canonical leaf wire reference after eliminating `.neg` chains inside a `TC0Circuit`. -/
inductive BaseWire where
  -- Constant Boolean leaf.
  | const (b : Bool)
  -- Primary circuit input `idx`.
  | input (idx : ℕ)
  -- Non-negated threshold/majority gate index `g`.
  | gate (g : ℕ)
  deriving DecidableEq

/-- Resolves wire `i` in `gs : List TC0GateOp` to `(base, flipParity, thresholdDepth)`,
collapsing chains of `.neg` gates without increasing threshold depth. -/
def resolveWire (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (i : ℕ) :
    BaseWire × Bool × ℕ :=
  match gs[i]? with
  | none => (.const false, false, 0)
  | some (.const b) => (.const b, false, 0)
  | some (.input idx) => (.input idx, false, 0)
  | some (.neg s) =>
      if _ : s < i then
        let r := resolveWire gs s
        (r.1, !r.2.1, r.2.2)
      else (.const false, false, 0)
  | some (.maj srcs) =>
      (.gate i, false, 1 + srcs.foldl (fun acc s => max acc (if _ : s < i then (resolveWire gs s).2.2 else 0)) 0)
  | some (.ltf srcs _ _) =>
      (.gate i, false, 1 + srcs.foldl (fun acc s => max acc (if _ : s < i then (resolveWire gs s).2.2 else 0)) 0)

private theorem resolveWire_eq_const {gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp}
    {i : ℕ} {b : Bool} (hg : gs[i]? = some (.const b)) :
    resolveWire gs i = (.const b, false, 0) := by conv_lhs => unfold resolveWire; rw [hg]

private theorem resolveWire_eq_input {gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp}
    {i idx : ℕ} (hg : gs[i]? = some (.input idx)) :
    resolveWire gs i = (.input idx, false, 0) := by conv_lhs => unfold resolveWire; rw [hg]

private theorem resolveWire_eq_neg {gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp}
    {i s : ℕ} (hg : gs[i]? = some (.neg s)) (hs : s < i) :
    resolveWire gs i = let r := resolveWire gs s; (r.1, !r.2.1, r.2.2) := by
  conv_lhs => unfold resolveWire; rw [hg]; simp only [hs, ↓reduceDIte]

private theorem resolveWire_eq_maj {gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp}
    {i : ℕ} {srcs : List ℕ} (hg : gs[i]? = some (.maj srcs)) :
    resolveWire gs i = (.gate i, false,
      1 + srcs.foldl (fun acc s => max acc (if _ : s < i then (resolveWire gs s).2.2 else 0)) 0) := by
  conv_lhs => unfold resolveWire; rw [hg]

private theorem resolveWire_eq_ltf {gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp}
    {i : ℕ} {srcs : List ℕ} {ws : List ℤ} {th : ℤ} (hg : gs[i]? = some (.ltf srcs ws th)) :
    resolveWire gs i = (.gate i, false,
      1 + srcs.foldl (fun acc s => max acc (if _ : s < i then (resolveWire gs s).2.2 else 0)) 0) := by
  conv_lhs => unfold resolveWire; rw [hg]

/-- Maximum expanded literal multiplicity of any single gate in `gs` (sum of `1`s for `.maj` and
`w.natAbs`s for `.ltf`). -/
def tc0OpExpandedSize : PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp → ℕ
  | .const _ => 0
  | .input _ => 1
  | .neg _ => 1
  | .maj srcs => srcs.length
  | .ltf _ weights _ => weights.foldl (fun acc w => acc + w.natAbs) 0

/-- Maximum expanded fan-in across all gates of a `TC0Circuit`. -/
def tc0MaxExpandedFanin (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit) : ℕ :=
  C.gates.foldl (fun acc g => max acc (tc0OpExpandedSize g)) 0

private def compileLitPair (nv : ℕ) (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (s : ℕ) (pos : Bool) : List (ℕ × Bool) × ℕ :=
  match (resolveWire gs s).1 with
  | .const b => ([], if xor (xor b (resolveWire gs s).2.1) (!pos) then 1 else 0)
  | .input idx => ([(idx, xor pos (resolveWire gs s).2.1)], 0)
  | .gate g => ([(nv + g, xor pos (resolveWire gs s).2.1)], 0)

private def compileMajArgs (nv : ℕ) (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (srcs : List ℕ) : List (ℕ × Bool) × ℕ :=
  let (ch, cTrue) := srcs.foldl (fun acc s =>
    let res := compileLitPair nv gs s (!flipOut)
    (acc.1 ++ res.1, acc.2 + res.2)) ([], 0)
  let rawTh := if flipOut then (srcs.length + 1) / 2 else (srcs.length + 2) / 2
  (ch, rawTh - cTrue)

private def compileLtfArgs (nv : ℕ) (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (srcs : List ℕ) (weights : List ℤ) (thresh : ℤ) :
    List (ℕ × Bool) × ℕ :=
  let (ch, constBias, negSum) := (srcs.zip weights).foldl (fun (accCh, accB, accN) (s, w) =>
    let wEff := if flipOut then -w else w
    let pos := decide (0 ≤ wEff)
    let absW := wEff.natAbs
    match (resolveWire gs s).1 with
    | .const b =>
        let litTrue := xor b (resolveWire gs s).2.1
        (accCh, accB + (if litTrue then wEff else 0), accN)
    | .input idx =>
        (accCh ++ List.replicate absW (idx, xor pos (resolveWire gs s).2.1),
          accB, accN + if wEff < 0 then (absW : ℤ) else 0)
    | .gate g =>
        (accCh ++ List.replicate absW (nv + g, xor pos (resolveWire gs s).2.1),
          accB, accN + if wEff < 0 then (absW : ℤ) else 0)) ([], (0 : ℤ), (0 : ℤ))
  let targetTh := (if flipOut then 1 - thresh else thresh) - constBias + negSum
  let natTh := if targetTh ≤ 0 then 0 else targetTh.toNat
  (ch, natTh)

/-- Compiles gate `g` of `C` into a `BCKLS14.ThrGate`, optionally negating the gate output
(`flipOut`). -/
def compileTC0GateToThr (nv : ℕ) (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (g : ℕ) : PNP.BCKLS14.ThrGate :=
  match gs[g]? with
  | some (.maj srcs) =>
      let r := compileMajArgs nv gs flipOut srcs
      ⟨r.1, r.2⟩
  | some (.ltf srcs ws th) =>
      let r := compileLtfArgs nv gs flipOut srcs ws th
      ⟨r.1, r.2⟩
  | _ => ⟨[], 1⟩

private def resolveBaseEval (x : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) : BaseWire → Bool
  | .const b => b
  | .input idx => PNP.OracleCircuit.lookup x idx
  | .gate g =>
      PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x gs []) g

private theorem tc0Depths_append_singleton (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (g : PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) :
    PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs ++ [g]) = PNP.ThresholdAndNaturalProofsFrontier.tc0Depths gs ++
        [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth
          (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths gs) g] := by
  simp [PNP.ThresholdAndNaturalProofsFrontier.tc0Depths, List.foldl_append]

private theorem tc0EvalGates_append_singleton (x : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (g : PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (prev : List Bool) :
    PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x (gs ++ [g]) prev =
      PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x gs prev ++
        [g.eval x (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x gs prev)] := by
  simp [PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates, List.foldl_append]

private theorem tc0Depths_length_eq (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) :
    (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
      rw [tc0Depths_append_singleton, List.length_append, List.length_singleton, ih,
        List.length_append, List.length_singleton]

private theorem tc0Depths_getD_append_right
    (gs₁ gs₂ : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (i : ℕ) (hi : i < gs₁.length) :
    (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs₁ ++ gs₂)).getD i 0 =
      (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths gs₁).getD i 0 := by
  induction gs₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton gs₂ g ih =>
      rw [← List.append_assoc, tc0Depths_append_singleton]
      have hlen : i < (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs₁ ++ gs₂)).length := by
        rw [tc0Depths_length_eq, List.length_append]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
      exact ih

private theorem tc0EvalGates_length (x : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (l : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (prev : List Bool) :
    (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x l prev).length = prev.length + l.length := by
  induction l using List.reverseRecOn generalizing prev with
  | nil => simp [PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates]
  | append_singleton l g ih =>
      rw [tc0EvalGates_append_singleton, List.length_append, List.length_singleton, ih,
        List.length_append, List.length_singleton]
      omega

private theorem tc0EvalGates_getD_append_right (x : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs₁ gs₂ : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (i : ℕ) (hi : i < gs₁.length) :
    PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x (gs₁ ++ gs₂) []) i =
      PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x gs₁ []) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton gs₂ g ih =>
      rw [← List.append_assoc, tc0EvalGates_append_singleton]
      have hlen : i < (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates x (gs₁ ++ gs₂) []).length := by
        rw [tc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_append]; omega
      dsimp only [PNP.OracleCircuit.lookup]
      rw [List.getElem?_append_left hlen]; exact ih

private theorem tc0EvalGates_lookup_take (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (g : ℕ) (hg : g < gs.length) :
    PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) g =
      gs[g].eval w (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w (gs.take g) []) := by
  have htake : gs = (gs.take g ++ [gs[g]]) ++ gs.drop (g + 1) := by
    have hp := List.take_append_drop g gs
    rw [List.drop_eq_getElem_cons hg] at hp
    exact hp.symm.trans (List.append_assoc (gs.take g) [gs[g]] (gs.drop (g + 1))).symm
  have hlen_t : (gs.take g).length = g := List.length_take_of_le hg.le
  conv_lhs => rw [htake]
  rw [tc0EvalGates_getD_append_right w (gs.take g ++ [gs[g]]) (gs.drop (g + 1)) g
    (by rw [List.length_append, hlen_t, List.length_singleton]; omega), tc0EvalGates_append_singleton]
  have hti : (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w (gs.take g) []).length = g := by
    rw [tc0EvalGates_length, List.length_nil, Nat.zero_add, hlen_t]
  dsimp only [PNP.OracleCircuit.lookup]
  rw [List.getElem?_append_right (by omega), hti, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem tc0EvalGates_lookup_prefix (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) {s g : ℕ}
    (hg : g < gs.length) (hsg : s < g) :
    PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w (gs.take g) []) s =
      PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s := by
  have htake : gs = gs.take g ++ gs[g] :: gs.drop (g + 1) := by
    have hp := List.take_append_drop g gs
    rw [List.drop_eq_getElem_cons hg] at hp; exact hp.symm
  have hlen_t : (gs.take g).length = g := List.length_take_of_le hg.le
  conv_rhs => rw [htake]
  exact (tc0EvalGates_getD_append_right w (gs.take g) (gs[g] :: gs.drop (g + 1)) s
    (by omega)).symm

private theorem tc0EvalGates_lookup_maj (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) {g : ℕ} (hg : g < gs.length)
    {srcs : List ℕ} (hgg : gs[g] = .maj srcs) (hval : ∀ s ∈ srcs, s < g) :
    PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) g =
      decide (srcs.length + 1 ≤ 2 * (srcs.filter (PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []))).length) := by
  rw [tc0EvalGates_lookup_take w gs g hg, hgg]
  simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval]
  congr 1; congr 1
  exact congrArg (2 * ·) (congrArg List.length
    (List.filter_congr fun s hs => tc0EvalGates_lookup_prefix w gs hg (hval s hs)))

private theorem tc0EvalGates_lookup_ltf (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) {g : ℕ} (hg : g < gs.length)
    {srcs : List ℕ} {ws : List ℤ} {th : ℤ} (hgg : gs[g] = .ltf srcs ws th)
    (hval : ∀ s ∈ srcs, s < g) :
    PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) g =
      decide (th ≤ PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) srcs ws) := by
  rw [tc0EvalGates_lookup_take w gs g hg, hgg]
  simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval, PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum]
  congr 1; congr 1
  refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun pr hpr => ?_
  rw [tc0EvalGates_lookup_prefix w gs hg (hval pr.1 (List.of_mem_zip hpr).1)]

private theorem tc0Depth_foldl_max_le (l : List ℕ) (init D : ℕ) (hi : init ≤ D)
    (hl : ∀ x ∈ l, x ≤ D) : l.foldl max init ≤ D := by
  induction l generalizing init with
  | nil => exact hi
  | cons a t ih =>
      simp only [List.foldl_cons]
      exact ih _ (max_le hi (hl a List.mem_cons_self)) fun y hy => hl y (List.mem_cons_of_mem _ hy)

private theorem foldl_max_le_mem (l : List ℕ) (init a : ℕ) (ha : a ∈ l) : a ≤ l.foldl max init := by
  have hge_init : ∀ (m : List ℕ) init', init' ≤ m.foldl max init' := fun m => by
    induction m with
    | nil => intro _; exact le_rfl
    | cons _ _ ih => intro _; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
  induction l generalizing init with
  | nil => cases ha
  | cons b t ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact le_trans (le_max_right _ _) (hge_init t _)
      · exact ih _ ht

private theorem resolveWire_depth_eq (vc : ℕ)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (hvalid : ∀ i : Fin gs.length, gs[i.val].valid vc i.val = true) :
    ∀ i < gs.length, (resolveWire gs i).2.2 = (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths gs).getD i 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have htake : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by
        have hp := List.take_append_drop i gs
        rw [List.drop_eq_getElem_cons hi] at hp; exact hp.symm
      have hpre_eq : (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths gs).getD i 0 =
          PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth
            (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs.take i)) gs[i] := by
        conv_lhs => rw [htake]
        have hlen_t : (gs.take i).length = i := List.length_take_of_le hi.le
        have happ := tc0Depths_getD_append_right (gs.take i ++ [gs[i]]) (gs.drop (i + 1)) i
          (by rw [List.length_append, hlen_t, List.length_singleton]; omega)
        rw [show gs.take i ++ gs[i] :: gs.drop (i + 1) =
            (gs.take i ++ [gs[i]]) ++ gs.drop (i + 1) from by rw [List.append_assoc]; rfl, happ,
          tc0Depths_append_singleton, List.getD_eq_getElem?_getD]
        have hlen_td : (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs.take i)).length = i := by
          rw [tc0Depths_length_eq, hlen_t]
        rw [List.getElem?_append_right (by omega), hlen_td, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hget : gs[i]? = some gs[i] := List.getElem?_eq_getElem hi
      have hvi := hvalid ⟨i, hi⟩
      rw [hpre_eq]
      have hfold_eq : ∀ (srcs : List ℕ), (∀ s ∈ srcs, s < i) → ∀ acc : ℕ,
          srcs.foldl (fun a s => max a (if _ : s < i then (resolveWire gs s).2.2 else 0)) acc =
          srcs.foldl (fun a s => max a
            ((PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs.take i)).getD s 0)) acc := by
        intro srcs hsrcs acc
        induction srcs generalizing acc with
        | nil => rfl
        | cons s rest ihr =>
            have hs : s < i := hsrcs s List.mem_cons_self
            have hds_eq : (resolveWire gs s).2.2 =
                (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths (gs.take i)).getD s 0 := by
              rw [ih s hs (by omega)]
              have hlen_t : (gs.take i).length = i := List.length_take_of_le hi.le
              conv_lhs => rw [htake]
              exact tc0Depths_getD_append_right (gs.take i) (gs[i] :: gs.drop (i + 1)) s (by omega)
            simp only [List.foldl_cons, hs, ↓reduceDIte, hds_eq]
            exact ihr (fun s' hs' => hsrcs s' (List.mem_cons_of_mem _ hs')) _
      cases hgi : gs[i] with
      | const b =>
          rw [hgi] at hget; rw [resolveWire_eq_const hget]; rfl
      | input idx =>
          rw [hgi] at hget; rw [resolveWire_eq_input hget]; rfl
      | neg s =>
          simp only [hgi, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, decide_eq_true_eq] at hvi
          rw [hgi] at hget; rw [resolveWire_eq_neg hget hvi]
          dsimp only [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth]
          rw [ih s hvi (by omega)]
          have hlen_t : (gs.take i).length = i := List.length_take_of_le hi.le
          conv_lhs => rw [htake]
          exact tc0Depths_getD_append_right (gs.take i) (gs[i] :: gs.drop (i + 1)) s (by omega)
      | maj srcs =>
          simp only [hgi, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
            List.all_eq_true, decide_eq_true_eq] at hvi
          rw [hgi] at hget; rw [resolveWire_eq_maj hget]
          dsimp only [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth]
          exact congrArg (1 + ·) (hfold_eq srcs hvi 0)
      | ltf srcs ws th =>
          simp only [hgi, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq] at hvi
          rw [hgi] at hget; rw [resolveWire_eq_ltf hget]
          dsimp only [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth]
          exact congrArg (1 + ·) (hfold_eq srcs hvi.2 0)

private theorem resolveWire_depth_le (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hWF : C.WellFormed) :
    ∀ i < C.gates.length, (resolveWire C.gates i).2.2 ≤ C.depth := by
  intro i hi
  rw [resolveWire_depth_eq C.varCount C.gates hWF.2 i hi]
  have hlen : i < (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths C.gates).length := by
    rw [tc0Depths_length_eq]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact foldl_max_le_mem _ 0 _ (List.getElem_mem hlen)

/-- Compiles any non-trivial layer depth `D := max 1 C.depth` `TC0Circuit` over `nv` variables into
a `BCKLS14.LayeredTC` of exact depth `D = max 1 C.depth` using a single output gate at the top layer. -/
def tc0CircuitToLayeredTC (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit) :
    PNP.BCKLS14.LayeredTC :=
  let nv := C.varCount
  let gs := C.gates
  let D := Nat.max 1 C.depth
  let layerGate (ℓ w : ℕ) : PNP.BCKLS14.ThrGate := if w < nv then ⟨[(w, true)], 1⟩
    else
      let g := w - nv
      let info := resolveWire gs g
      if info.2.2 = ℓ + 1 then compileTC0GateToThr nv gs false g
      else if info.2.2 < ℓ + 1 then ⟨[(nv + g, true)], 1⟩
      else ⟨[], 1⟩
  let bodyLayers := (List.range (D - 1)).map fun ℓ =>
    (List.range (nv + gs.length)).map (layerGate ℓ)
  let outGate : PNP.BCKLS14.ThrGate := let info := resolveWire gs C.output
    match info.1 with
    | .const b => ⟨[], if xor b info.2.1 then 0 else 1⟩
    | .input idx => ⟨[(idx, !info.2.1)], 1⟩
    | .gate g₀ =>
        if info.2.2 = D then compileTC0GateToThr nv gs info.2.1 g₀
        else ⟨[(nv + g₀, !info.2.1)], 1⟩
  { inputs := nv, layers := bodyLayers ++ [[outGate]] }

private theorem compileMajArgs_fanin_le (nv : ℕ)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (srcs : List ℕ) :
    (compileMajArgs nv gs flipOut srcs).1.length ≤ srcs.length := by
  dsimp only [compileMajArgs]
  suffices h : ∀ (l : List ℕ) (acc : List (ℕ × Bool) × ℕ),
      (l.foldl (fun acc s => let res := compileLitPair nv gs s (!flipOut);
        (acc.1 ++ res.1, acc.2 + res.2)) acc).1.length ≤ acc.1.length + l.length by
    simpa using h srcs ([], 0)
  intro l
  induction l with
  | nil => intro acc; simp
  | cons s t ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hlen : (compileLitPair nv gs s (!flipOut)).1.length ≤ 1 := by
        dsimp only [compileLitPair]; cases (resolveWire gs s).1 <;> simp
      refine le_trans (ih _) ?_
      rw [List.length_append]; omega

private theorem compileLtfArgs_fanin_le (nv : ℕ)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (srcs : List ℕ) (ws : List ℤ) (th : ℤ) :
    (compileLtfArgs nv gs flipOut srcs ws th).1.length ≤ ws.foldl (fun acc w => acc + w.natAbs) 0 := by
  dsimp only [compileLtfArgs]
  suffices h : ∀ (ps : List (ℕ × ℤ)) (accCh : List (ℕ × Bool)) (accB accN : ℤ),
      (ps.foldl (fun (accCh, accB, accN) (s, w) =>
        let wEff := if flipOut then -w else w
        let pos := decide (0 ≤ wEff)
        let absW := wEff.natAbs
        match (resolveWire gs s).1 with
        | .const b =>
            let litTrue := xor b (resolveWire gs s).2.1
            (accCh, accB + (if litTrue then wEff else 0), accN)
        | .input idx =>
            (accCh ++ List.replicate absW (idx, xor pos (resolveWire gs s).2.1),
              accB, accN + if wEff < 0 then (absW : ℤ) else 0)
        | .gate g =>
            (accCh ++ List.replicate absW (nv + g, xor pos (resolveWire gs s).2.1),
              accB, accN + if wEff < 0 then (absW : ℤ) else 0))
        (accCh, accB, accN)).1.length ≤
      accCh.length + ps.foldl (fun acc p => acc + p.2.natAbs) 0 by
    have h1 := h (srcs.zip ws) [] 0 0
    have hzip_nil : ∀ (l₂ : List ℤ) init, init ≤ l₂.foldl (fun acc w => acc + w.natAbs) init := by
      intro l₂
      induction l₂ with
      | nil => intro _; exact le_rfl
      | cons _ _ ih2 =>
          intro _; simp only [List.foldl_cons]; exact le_trans (Nat.le_add_right _ _) (ih2 _)
    have hzip : ∀ (l₁ : List ℕ) (l₂ : List ℤ) (init : ℕ), (l₁.zip l₂).foldl (fun acc p => acc + p.2.natAbs) init ≤
          l₂.foldl (fun acc w => acc + w.natAbs) init := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ init; simp only [List.zip_nil_left, List.foldl_nil]; exact hzip_nil l₂ init
      | cons _ t1 ih1 =>
          intro l₂ init; cases l₂ with
          | nil => simp
          | cons _ t2 => simp only [List.zip_cons_cons, List.foldl_cons]; exact ih1 t2 _
    exact le_trans (by simpa using h1) (hzip srcs ws 0)
  intro ps
  induction ps with
  | nil => intro accCh _ _; simp
  | cons sw t ih =>
      intro accCh accB accN
      simp only [List.foldl_cons]
      have hfold_shift : ∀ (l : List (ℕ × ℤ)) init, l.foldl (fun acc p => acc + p.2.natAbs) init =
            init + l.foldl (fun acc p => acc + p.2.natAbs) 0 := fun l => by
        induction l with
        | nil => intro _; simp
        | cons q r ihr =>
            intro init
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihr (init + q.2.natAbs), ihr q.2.natAbs, Nat.add_assoc]
      have habs : (if flipOut then -sw.2 else sw.2).natAbs = sw.2.natAbs := by
        cases flipOut <;> simp
      cases (resolveWire gs sw.1).1
      · refine le_trans (ih _ _ _) ?_; rw [hfold_shift t (0 + sw.2.natAbs), Nat.zero_add]; omega
      all_goals
        refine le_trans (ih _ _ _) ?_
        simp only [List.length_append, List.length_replicate, habs]
        rw [hfold_shift t (0 + sw.2.natAbs), Nat.zero_add]; omega

private theorem resolveWire_base_bound (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hWF : C.WellFormed) :
    ∀ s < C.gates.length, match (resolveWire C.gates s).1 with
      | .const _ => True
      | .input idx => idx < C.varCount
      | .gate g0 => g0 < C.gates.length := by
  intro s hs
  induction s using Nat.strong_induction_on with
  | h k ihk =>
      have hgk : C.gates[k]? = some C.gates[k] := List.getElem?_eq_getElem hs
      have hvk := hWF.2 ⟨k, hs⟩
      cases hkk : C.gates[k] with
      | const _ => rw [hkk] at hgk; rw [resolveWire_eq_const hgk]; trivial
      | input i =>
          rw [hkk] at hgk; rw [resolveWire_eq_input hgk]
          simpa [hkk, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid] using hvk
      | neg s0 =>
          simp only [hkk, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, decide_eq_true_eq] at hvk
          rw [hkk] at hgk; rw [resolveWire_eq_neg hgk hvk]
          exact ihk s0 hvk (by omega)
      | maj _ => rw [hkk] at hgk; rw [resolveWire_eq_maj hgk]; exact hs
      | ltf _ _ _ => rw [hkk] at hgk; rw [resolveWire_eq_ltf hgk]; exact hs

private theorem resolveWire_gate_spec (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hWF : C.WellFormed) :
    ∀ s < C.gates.length, ∀ g0 : ℕ, (resolveWire C.gates s).1 = .gate g0 →
      g0 ≤ s ∧ g0 < C.gates.length ∧ (resolveWire C.gates g0).1 = .gate g0 ∧
      (resolveWire C.gates g0).2.2 = (resolveWire C.gates s).2.2 ∧
      1 ≤ (resolveWire C.gates g0).2.2 := by
  intro s hs
  induction s using Nat.strong_induction_on with
  | h k ihk =>
      intro g0 hbw
      have hgk : C.gates[k]? = some C.gates[k] := List.getElem?_eq_getElem hs
      have hvk := hWF.2 ⟨k, hs⟩
      cases hkk : C.gates[k] with
      | const _ => rw [hkk] at hgk; rw [resolveWire_eq_const hgk] at hbw; cases hbw
      | input _ => rw [hkk] at hgk; rw [resolveWire_eq_input hgk] at hbw; cases hbw
      | neg s0 =>
          simp only [hkk, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, decide_eq_true_eq] at hvk
          rw [hkk] at hgk; rw [resolveWire_eq_neg hgk hvk] at hbw ⊢
          obtain ⟨hle, hlt, hb0, hd0, hp0⟩ := ihk s0 hvk (by omega) g0 hbw
          exact ⟨le_trans hle (by omega), hlt, hb0, hd0, hp0⟩
      | maj srcs =>
          rw [hkk] at hgk; have hres := resolveWire_eq_maj hgk
          rw [hres] at hbw; dsimp only at hbw; cases hbw
          refine ⟨le_rfl, hs, by rw [hres], rfl, ?_⟩
          rw [hres]; dsimp only; omega
      | ltf srcs ws th =>
          rw [hkk] at hgk; have hres := resolveWire_eq_ltf hgk
          rw [hres] at hbw; dsimp only at hbw; cases hbw
          refine ⟨le_rfl, hs, by rw [hres], rfl, ?_⟩
          rw [hres]; dsimp only; omega

private theorem compileLitPair_children_lt (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hWF : C.WellFormed) {s : ℕ} (hs : s < C.gates.length) (pos : Bool) :
    ∀ p ∈ (compileLitPair C.varCount C.gates s pos).1, p.1 < C.varCount + C.gates.length := by
  intro p hp
  have hbi := resolveWire_base_bound C hWF s hs
  dsimp only [compileLitPair] at hp
  cases hbs : (resolveWire C.gates s).1 with
  | const _ => rw [hbs] at hp; cases hp
  | input idx => rw [hbs] at hp hbi; simp only [List.mem_singleton] at hp; subst hp; omega
  | gate g0 => rw [hbs] at hp hbi; simp only [List.mem_singleton] at hp; subst hp; omega

private theorem compileTC0GateToThr_children_lt
    (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit) (hWF : C.WellFormed)
    (fl : Bool) {g : ℕ} (hg : g < C.gates.length) :
    ∀ ch ∈ (compileTC0GateToThr C.varCount C.gates fl g).children, ch.1 < C.varCount + C.gates.length := by
  intro ch hch
  dsimp only [compileTC0GateToThr] at hch
  have hget : C.gates[g]? = some C.gates[g] := List.getElem?_eq_getElem hg
  have hvg := hWF.2 ⟨g, hg⟩
  rw [hget] at hch
  cases hgg : C.gates[g] with
  | const _ | input _ | neg _ => rw [hgg] at hch; cases hch
  | maj srcs =>
      rw [hgg] at hch hvg
      simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvg
      dsimp only [compileMajArgs] at hch
      have hinv : ∀ (l : List ℕ) (acc : List (ℕ × Bool) × ℕ), (∀ p ∈ acc.1, p.1 < C.varCount + C.gates.length) →
          (∀ s ∈ l, s < C.gates.length) →
          ∀ p ∈ (l.foldl (fun acc s => let res := compileLitPair C.varCount C.gates s (!fl);
            (acc.1 ++ res.1, acc.2 + res.2)) acc).1, p.1 < C.varCount + C.gates.length := by
        intro l
        induction l with
        | nil => intro acc hacc _ p hp; exact hacc p hp
        | cons s t ih =>
            intro acc hacc hl p hp
            apply ih _ _ (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')) p hp
            intro q hq
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact hacc q hq1
            · exact compileLitPair_children_lt C hWF (hl s List.mem_cons_self) (!fl) q hq2
      exact hinv srcs ([], 0) (fun _ h => by cases h) (fun s hs => lt_trans (hvg s hs) hg) ch hch
  | ltf srcs ws th =>
      rw [hgg] at hch hvg
      simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq] at hvg
      dsimp only [compileLtfArgs] at hch
      have hinv : ∀ (ps : List (ℕ × ℤ)) (accCh : List (ℕ × Bool)) (accB accN : ℤ),
          (∀ p ∈ accCh, p.1 < C.varCount + C.gates.length) →
          (∀ p ∈ ps, p.1 < C.gates.length) →
          ∀ q ∈ (ps.foldl (fun (accCh, accB, accN) (s, w) =>
            let wEff := if fl then -w else w
            let pos := decide (0 ≤ wEff)
            let absW := wEff.natAbs
            match (resolveWire C.gates s).1 with
            | .const b =>
                let litTrue := xor b (resolveWire C.gates s).2.1
                (accCh, accB + (if litTrue then wEff else 0), accN)
            | .input idx =>
                (accCh ++ List.replicate absW (idx, xor pos (resolveWire C.gates s).2.1),
                  accB, accN + if wEff < 0 then (absW : ℤ) else 0)
            | .gate g0 =>
                (accCh ++ List.replicate absW (C.varCount + g0, xor pos (resolveWire C.gates s).2.1),
                  accB, accN + if wEff < 0 then (absW : ℤ) else 0))
            (accCh, accB, accN)).1, q.1 < C.varCount + C.gates.length := by
        intro ps
        induction ps with
        | nil => intro accCh _ _ hacc _ q hq; exact hacc q hq
        | cons sw t ih =>
            intro accCh accB accN hacc hps q hq
            apply ih _ _ _ _ (fun p hp => hps p (List.mem_cons_of_mem _ hp)) q hq
            have hs_lt : sw.1 < C.gates.length := hps sw List.mem_cons_self
            have hbi := resolveWire_base_bound C hWF sw.1 hs_lt
            cases hbs : (resolveWire C.gates sw.1).1
            · exact hacc
            all_goals
              intro r hr; rcases List.mem_append.mp hr with hr1 | hr2
              · exact hacc r hr1
              · rw [List.mem_replicate] at hr2; obtain ⟨_, rfl⟩ := hr2; rw [hbs] at hbi; omega
      exact hinv (srcs.zip ws) [] 0 0 (fun _ h => by cases h)
        (fun p hp => lt_trans (hvg.2 p.1 (List.of_mem_zip hp).1) hg) ch hch

/-- Compiled `tc0CircuitToLayeredTC C` always has depth `max 1 C.depth` (`≥ 1`), width bounded
by `max (C.varCount + C.gates.length) 1`, and fan-in bounded by `max (tc0MaxExpandedFanin C) 1`. -/
theorem tc0CircuitToLayeredTC_bounds (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hWF : C.WellFormed) :
    let L := tc0CircuitToLayeredTC C
    L.inputs = C.varCount ∧
    L.depth = Nat.max 1 C.depth ∧
    1 ≤ L.depth ∧
    L.WidthLE (Nat.max (C.varCount + C.gates.length) 1) ∧
    L.FaninLT (Nat.max (tc0MaxExpandedFanin C) 1 + 1) := by
  intro L
  have hd_eq : L.depth = Nat.max 1 C.depth := by
    dsimp only [L, tc0CircuitToLayeredTC, PNP.BCKLS14.LayeredTC.depth]
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
    exact Nat.sub_add_cancel (le_max_left 1 C.depth)
  refine ⟨rfl, hd_eq, by rw [hd_eq]; exact le_max_left 1 C.depth, ?_, ?_⟩
  · refine ⟨le_trans (Nat.le_add_right _ C.gates.length) (Nat.le_max_left _ _), fun layer hl => ?_⟩
    dsimp only [L, tc0CircuitToLayeredTC] at hl
    rcases List.mem_append.mp hl with hbody | htop
    · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hbody
      refine ⟨by simp only [List.length_map, List.length_range]; exact Nat.le_max_left _ _, fun gt hgt c hc => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hgt
      have hw_lt : w < C.varCount + C.gates.length := List.mem_range.mp hw
      by_cases hwn : w < C.varCount
      · simp only [hwn, ↓reduceIte, List.mem_singleton] at hc
        subst hc; exact lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
      · simp only [hwn, ↓reduceIte] at hc
        split_ifs at hc
        · exact lt_of_lt_of_le
            (compileTC0GateToThr_children_lt C hWF false (by omega) c hc) (Nat.le_max_left _ _)
        · simp only [List.mem_singleton] at hc; subst hc
          exact lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
        · cases hc
    · simp only [List.mem_singleton] at htop; subst htop
      refine ⟨Nat.le_max_right _ _, fun gt hgt c hc => ?_⟩
      simp only [List.mem_singleton] at hgt; subst hgt
      have hbi := resolveWire_base_bound C hWF C.output hWF.1
      cases hb_out : (resolveWire C.gates C.output).1 with
      | const _ => rw [hb_out] at hc; cases hc
      | input idx =>
          rw [hb_out] at hc hbi
          simp only [List.mem_singleton] at hc; subst hc
          exact lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
      | gate g0 =>
          rw [hb_out] at hc hbi
          split_ifs at hc
          · exact lt_of_lt_of_le
              (compileTC0GateToThr_children_lt C hWF (resolveWire C.gates C.output).2.1 hbi c hc)
              (Nat.le_max_left _ _)
          · simp only [List.mem_singleton] at hc; subst hc
            exact lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
  · intro layer hl gt hgt
    have hthr_le : ∀ g fl, g < C.gates.length → (compileTC0GateToThr C.varCount C.gates fl g).fanin ≤
          Nat.max (tc0MaxExpandedFanin C) 1 := fun g fl hg => by
      dsimp only [PNP.BCKLS14.ThrGate.fanin, compileTC0GateToThr]
      rw [List.getElem?_eq_getElem hg]
      have hgm : tc0OpExpandedSize C.gates[g] ≤ tc0MaxExpandedFanin C := by
        dsimp only [tc0MaxExpandedFanin]
        have hfold_map : ∀ (l : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp) (init : ℕ),
            l.foldl (fun acc x => max acc (tc0OpExpandedSize x)) init =
              (l.map tc0OpExpandedSize).foldl max init := fun l => by
          induction l with
          | nil => intro _; simp
          | cons _ _ ih => intro _; simp [List.foldl_cons, ih]
        rw [hfold_map]
        exact foldl_max_le_mem _ 0 _ (List.mem_map.mpr ⟨C.gates[g], List.getElem_mem hg, rfl⟩)
      have hmax := Nat.le_max_left (tc0MaxExpandedFanin C) 1
      cases hgg : C.gates[g] with
      | const _ | input _ | neg _ => simp
      | maj srcs =>
          have h1 := compileMajArgs_fanin_le C.varCount C.gates fl srcs
          have h2 : srcs.length ≤ tc0MaxExpandedFanin C := by simpa [hgg, tc0OpExpandedSize] using hgm
          change (compileMajArgs C.varCount C.gates fl srcs).1.length ≤ _
          exact le_trans h1 (le_trans h2 hmax)
      | ltf srcs ws th =>
          have h1 := compileLtfArgs_fanin_le C.varCount C.gates fl srcs ws th
          have h2 : ws.foldl (fun acc w => acc + w.natAbs) 0 ≤ tc0MaxExpandedFanin C := by
            simpa [hgg, tc0OpExpandedSize] using hgm
          change (compileLtfArgs C.varCount C.gates fl srcs ws th).1.length ≤ _
          exact le_trans h1 (le_trans h2 hmax)
    dsimp only [L, tc0CircuitToLayeredTC] at hl
    rcases List.mem_append.mp hl with hbody | htop
    · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hbody
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hgt
      have hw_lt : w < C.varCount + C.gates.length := List.mem_range.mp hw
      by_cases hwn : w < C.varCount
      · simp [hwn, PNP.BCKLS14.ThrGate.fanin]
      · simp only [hwn, ↓reduceIte]
        split_ifs
        · exact Nat.lt_succ_of_le (hthr_le (w - C.varCount) false (by omega))
        · simp [PNP.BCKLS14.ThrGate.fanin]
        · simp [PNP.BCKLS14.ThrGate.fanin]
    · simp only [List.mem_singleton] at htop; subst htop
      simp only [List.mem_singleton] at hgt; subst hgt
      cases hbw : (resolveWire C.gates C.output).1 with
      | const _ | input _ => simp [PNP.BCKLS14.ThrGate.fanin]
      | gate g0 =>
          have hbi := resolveWire_base_bound C hWF C.output hWF.1
          rw [hbw] at hbi
          split_ifs
          · exact Nat.lt_succ_of_le (hthr_le g0 (resolveWire C.gates C.output).2.1 hbi)
          · simp [PNP.BCKLS14.ThrGate.fanin]

/-- Encodes `(x, y)` as a flat `Word` (`List Bool`) of length `na + nb`. -/
def wordOfPair (na nb : ℕ) (x : BitStr na) (y : BitStr nb) :
    PNP.ThresholdAndNaturalProofsFrontier.Word :=
  (List.finRange na).map x ++ (List.finRange nb).map y

private theorem lookup_wordOfPair (na nb : ℕ) (x : BitStr na) (y : BitStr nb) (i : ℕ) :
    PNP.OracleCircuit.lookup (wordOfPair na nb x y) i = splitInputBool na nb x y i := by
  unfold PNP.OracleCircuit.lookup wordOfPair splitInputBool
  by_cases h1 : i < na
  · have hl : ((List.finRange na).map x).length = na := by simp
    rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
    simp [h1]
  · have hl : ((List.finRange na).map x).length = na := by simp
    rw [List.getElem?_append_right (by omega), hl]
    by_cases h2 : i < na + nb
    · rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      simp [h1, h2]
    · have hr : ((List.finRange nb).map y).length = nb := by simp
      rw [List.getElem?_eq_none (by omega)]
      simp [h1, h2]

private theorem resolveWire_eval (vc : ℕ) (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (hvalid : ∀ i : Fin gs.length, gs[i.val].valid vc i.val = true) :
    ∀ i < gs.length, PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) i =
        xor (resolveBaseEval w gs (resolveWire gs i).1) (resolveWire gs i).2.1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hpre_eq := tc0EvalGates_lookup_take w gs i hi
      have hget : gs[i]? = some gs[i] := List.getElem?_eq_getElem hi
      have hvi := hvalid ⟨i, hi⟩
      rw [hpre_eq]
      cases hgi : gs[i] with
      | const b =>
          rw [hgi] at hget; rw [resolveWire_eq_const hget]
          simp [resolveBaseEval, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval]
      | input idx =>
          rw [hgi] at hget; rw [resolveWire_eq_input hget]
          simp [resolveBaseEval, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval]
      | neg s =>
          simp only [hgi, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, decide_eq_true_eq] at hvi
          rw [hgi] at hget; rw [resolveWire_eq_neg hget hvi]
          simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval]
          rw [tc0EvalGates_lookup_prefix w gs hi hvi, ih s hvi (by omega)]
          cases resolveBaseEval w gs (resolveWire gs s).1 <;> cases (resolveWire gs s).2.1 <;> rfl
      | maj srcs =>
          rw [hgi] at hget; rw [resolveWire_eq_maj hget]
          simp only [resolveBaseEval, Bool.xor_false]; rw [← hgi, ← hpre_eq]
      | ltf srcs ws th =>
          rw [hgi] at hget; rw [resolveWire_eq_ltf hget]
          simp only [resolveBaseEval, Bool.xor_false]; rw [← hgi, ← hpre_eq]

private theorem compileMajArgs_eval_eq (nv : ℕ)
    (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (srcs : List ℕ) (v : ℕ → Bool)
    (hv : ∀ s ∈ srcs, PNP.OracleCircuit.lookup
      (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s =
      xor (resolveBaseEval w gs (resolveWire gs s).1) (resolveWire gs s).2.1)
    (hvin : ∀ idx < nv, v idx = PNP.OracleCircuit.lookup w idx)
    (hin_bound : ∀ s ∈ srcs, ∀ idx, (resolveWire gs s).1 = .input idx → idx < nv)
    (hvgate : ∀ s ∈ srcs, ∀ g, (resolveWire gs s).1 = .gate g → v (nv + g) = resolveBaseEval w gs (.gate g)) :
    (PNP.BCKLS14.ThrGate.mk (compileMajArgs nv gs flipOut srcs).1
      (compileMajArgs nv gs flipOut srcs).2).eval v =
      xor (decide (srcs.length + 1 ≤ 2 * (srcs.filter (PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []))).length)) flipOut := by
  dsimp only [PNP.BCKLS14.ThrGate.eval, PNP.BCKLS14.ThrGate.count, compileMajArgs]
  have hfold : ∀ (l : List ℕ) (acc : List (ℕ × Bool) × ℕ), (∀ s ∈ l, PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s =
        xor (resolveBaseEval w gs (resolveWire gs s).1) (resolveWire gs s).2.1) →
      (∀ s ∈ l, ∀ idx, (resolveWire gs s).1 = .input idx → idx < nv) →
      (∀ s ∈ l, ∀ g, (resolveWire gs s).1 = .gate g → v (nv + g) = resolveBaseEval w gs (.gate g)) →
      let r := l.foldl (fun acc s => let res := compileLitPair nv gs s (!flipOut);
        (acc.1 ++ res.1, acc.2 + res.2)) acc
      r.1.countP (PNP.BCKLS14.litVal v) + r.2 = acc.1.countP (PNP.BCKLS14.litVal v) + acc.2 +
          (l.filter fun s => xor (PNP.OracleCircuit.lookup
            (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut).length := by
    intro l
    induction l with
    | nil => intro acc _ _ _; simp
    | cons s t ih =>
        intro acc hl hbi hvg
        simp only [List.foldl_cons, List.filter_cons]
        have hs := hl s List.mem_cons_self
        have hstep := ih (acc.1 ++ (compileLitPair nv gs s (!flipOut)).1,
          acc.2 + (compileLitPair nv gs s (!flipOut)).2)
          (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
          (fun s' hs' => hbi s' (List.mem_cons_of_mem _ hs'))
          (fun s' hs' => hvg s' (List.mem_cons_of_mem _ hs'))
        have hlit : (compileLitPair nv gs s (!flipOut)).1.countP (PNP.BCKLS14.litVal v) +
            (compileLitPair nv gs s (!flipOut)).2 =
            if xor (PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut
            then 1 else 0 := by
          dsimp only [compileLitPair]
          rw [hs]
          cases hbw : (resolveWire gs s).1 with
          | const b =>
              simp only [resolveBaseEval]
              exact (by decide : ∀ a b c : Bool, 0 + (if ((a ^^ b) ^^ !(!c)) = true then 1 else 0) =
                  if (a ^^ b ^^ c) = true then 1 else 0) b (resolveWire gs s).2.1 flipOut
          | input idx =>
              have hidx := hvin idx (hbi s List.mem_cons_self idx hbw)
              simp only [resolveBaseEval, List.countP_cons, List.countP_nil, Nat.zero_add, PNP.BCKLS14.litVal, hidx]
              exact (by decide : ∀ a b c : Bool, (if (if (!c ^^ b) = true then a else !a) = true then 1 else 0) + 0 =
                  if (a ^^ b ^^ c) = true then 1 else 0)
                (PNP.OracleCircuit.lookup w idx) (resolveWire gs s).2.1 flipOut
          | gate g =>
              have hvgg := hvg s List.mem_cons_self g hbw
              simp only [resolveBaseEval, List.countP_cons, List.countP_nil, Nat.zero_add, PNP.BCKLS14.litVal, hvgg]
              exact (by decide : ∀ a b c : Bool, (if (if (!c ^^ b) = true then a else !a) = true then 1 else 0) + 0 =
                  if (a ^^ b ^^ c) = true then 1 else 0)
                (resolveBaseEval w gs (.gate g)) (resolveWire gs s).2.1 flipOut
        have hfilt_len : (if xor (PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut
            then s :: t.filter (fun s => xor (PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut)
            else t.filter (fun s => xor (PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut)).length =
            (t.filter (fun s => xor (PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut)).length +
              (if xor (PNP.OracleCircuit.lookup
                (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut
              then 1 else 0) := by
          split_ifs <;> simp
        rw [hstep, List.countP_append, hfilt_len]
        have := hlit
        omega
  have hf := hfold srcs ([], 0) hv hin_bound hvgate
  simp only [List.countP_nil, Nat.zero_add] at hf
  have hcomp : ∀ (l : List ℕ), (l.filter fun s => xor (PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s) flipOut).length =
      if flipOut then l.length - (l.filter (PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []))).length
      else (l.filter (PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []))).length := fun l => by
    cases flipOut
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.xor_true, ↓reduceIte]
      induction l with
      | nil => simp
      | cons s t ih =>
          simp only [List.filter_cons, List.length_cons]
          have hle := List.length_filter_le
            (PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs [])) t
          by_cases hs : PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s = true
          · simp [hs, ih]
          · simp [hs, ih]; omega
  rw [hcomp] at hf
  have hk_le : (srcs.filter (PNP.OracleCircuit.lookup
      (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []))).length ≤ srcs.length :=
    List.length_filter_le _ _
  cases flipOut
  · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    rw [Bool.xor_false, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  · simp only [↓reduceIte] at hf ⊢
    rw [Bool.xor_true, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem compileLtfArgs_eval_eq (nv : ℕ)
    (w : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (gs : List PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp)
    (flipOut : Bool) (srcs : List ℕ) (ws : List ℤ) (th : ℤ) (v : ℕ → Bool)
    (hv : ∀ s ∈ srcs, PNP.OracleCircuit.lookup
      (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) s =
      xor (resolveBaseEval w gs (resolveWire gs s).1) (resolveWire gs s).2.1)
    (hvin : ∀ idx < nv, v idx = PNP.OracleCircuit.lookup w idx)
    (hin_bound : ∀ s ∈ srcs, ∀ idx, (resolveWire gs s).1 = .input idx → idx < nv)
    (hvgate : ∀ s ∈ srcs, ∀ g, (resolveWire gs s).1 = .gate g → v (nv + g) = resolveBaseEval w gs (.gate g)) :
    (PNP.BCKLS14.ThrGate.mk (compileLtfArgs nv gs flipOut srcs ws th).1
      (compileLtfArgs nv gs flipOut srcs ws th).2).eval v =
      xor (decide (th ≤ PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) srcs ws)) flipOut := by
  dsimp only [PNP.BCKLS14.ThrGate.eval, PNP.BCKLS14.ThrGate.count, compileLtfArgs,
    PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum]
  have hfold : ∀ (ps : List (ℕ × ℤ)) (accCh : List (ℕ × Bool)) (accB accN : ℤ), (∀ p ∈ ps, PNP.OracleCircuit.lookup
        (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) p.1 =
        xor (resolveBaseEval w gs (resolveWire gs p.1).1) (resolveWire gs p.1).2.1) →
      (∀ p ∈ ps, ∀ idx, (resolveWire gs p.1).1 = .input idx → idx < nv) →
      (∀ p ∈ ps, ∀ g, (resolveWire gs p.1).1 = .gate g → v (nv + g) = resolveBaseEval w gs (.gate g)) →
      let res := ps.foldl (fun (accCh, accB, accN) (s, w0) =>
        let wEff := if flipOut then -w0 else w0
        let pos := decide (0 ≤ wEff)
        let absW := wEff.natAbs
        match (resolveWire gs s).1 with
        | .const b =>
            let litTrue := xor b (resolveWire gs s).2.1
            (accCh, accB + (if litTrue then wEff else 0), accN)
        | .input idx =>
            (accCh ++ List.replicate absW (idx, xor pos (resolveWire gs s).2.1),
              accB, accN + if wEff < 0 then (absW : ℤ) else 0)
        | .gate g =>
            (accCh ++ List.replicate absW (nv + g, xor pos (resolveWire gs s).2.1),
              accB, accN + if wEff < 0 then (absW : ℤ) else 0)) (accCh, accB, accN)
      ((res.1.countP (PNP.BCKLS14.litVal v) : ℤ) + res.2.1 - res.2.2) =
        ((accCh.countP (PNP.BCKLS14.litVal v) : ℤ) + accB - accN) +
          (if flipOut then -PNP.ThresholdAndNaturalProofsFrontier.intSum ps (fun pr =>
            if PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) pr.1
            then pr.2 else 0)
          else PNP.ThresholdAndNaturalProofsFrontier.intSum ps (fun pr =>
            if PNP.OracleCircuit.lookup
              (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) pr.1
            then pr.2 else 0)) := by
    intro ps
    induction ps with
    | nil =>
        intro accCh accB accN _ _ _
        cases flipOut <;> simp [PNP.ThresholdAndNaturalProofsFrontier.intSum]
    | cons sw t ih =>
        intro accCh accB accN hps hbi hvg
        simp only [List.foldl_cons, PNP.ThresholdAndNaturalProofsFrontier.intSum_cons]
        have hs := hps sw List.mem_cons_self
        let wEff := if flipOut then -sw.2 else sw.2
        have h_base : ∀ (val neg : Bool) (w0 : ℤ), (if (if xor (decide (0 ≤ w0)) neg = true then val else !val) = true
              then (w0.natAbs : ℤ) else ((0 : ℕ) : ℤ)) -
            (if w0 < 0 then (w0.natAbs : ℤ) else 0) =
            (if xor val neg = true then w0 else 0) := by
          intro val neg w0
          by_cases h0 : 0 ≤ w0
          · have ha : (w0.natAbs : ℤ) = w0 := Int.natAbs_of_nonneg h0
            have hdec : decide (0 ≤ w0) = true := decide_eq_true h0
            have hn : ¬ w0 < 0 := by omega
            simp only [hdec, hn, ↓reduceIte, ha]
            cases val <;> cases neg <;> simp
          · have hn : w0 < 0 := by omega
            have ha : (w0.natAbs : ℤ) = -w0 := Int.ofNat_natAbs_of_nonpos hn.le
            have hdec : decide (0 ≤ w0) = false := decide_eq_false h0
            simp only [hdec, hn, ↓reduceIte, ha]
            cases val <;> cases neg <;> simp
        have h_ltf_step : ∀ (fl val neg : Bool) (w0 c0 accB accN S : ℤ), let wEff := if fl then -w0 else w0
            (c0 + (if (if xor (decide (0 ≤ wEff)) neg = true then val else !val) = true
              then (wEff.natAbs : ℤ) else ((0 : ℕ) : ℤ))) + accB -
            (accN + if wEff < 0 then (wEff.natAbs : ℤ) else 0) +
            (if fl = true then -S else S) =
            (c0 + accB - accN) + (if fl = true then -((if xor val neg = true then w0 else 0) + S)
               else ((if xor val neg = true then w0 else 0) + S)) :=
          fun fl val neg w0 c0 accB accN S => by
            cases fl
            · have hb := h_base val neg w0
              dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [eq_add_of_sub_eq hb]; ring
            · have hb := h_base val neg (-w0)
              dsimp only
              by_cases hvn : xor val neg = true
              · simp only [↓reduceIte, hvn] at hb ⊢
                rw [eq_add_of_sub_eq hb]; ring
              · simp only [Bool.false_eq_true, ↓reduceIte, hvn] at hb ⊢
                rw [eq_add_of_sub_eq hb]; ring
        cases hbw : (resolveWire gs sw.1).1 with
        | const b =>
            rw [ih _ _ _ (fun p hp => hps p (List.mem_cons_of_mem _ hp))
              (fun p hp => hbi p (List.mem_cons_of_mem _ hp))
              (fun p hp => hvg p (List.mem_cons_of_mem _ hp)), hs, hbw]
            cases flipOut <;> cases b <;> cases (resolveWire gs sw.1).2.1 <;> simp [resolveBaseEval] <;> ring
        | input idx =>
            rw [ih _ _ _ (fun p hp => hps p (List.mem_cons_of_mem _ hp))
              (fun p hp => hbi p (List.mem_cons_of_mem _ hp))
              (fun p hp => hvg p (List.mem_cons_of_mem _ hp)), List.countP_append, List.countP_replicate]
            have hidx := hvin idx (hbi sw List.mem_cons_self idx hbw)
            have hl1 : PNP.OracleCircuit.lookup
                (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) sw.1 =
                xor (PNP.OracleCircuit.lookup w idx) (resolveWire gs sw.1).2.1 := by
              rw [hs, hbw]; rfl
            rw [hl1, PNP.BCKLS14.litVal, hidx, Int.natCast_add, apply_ite (Nat.cast (R := ℤ))]
            exact h_ltf_step flipOut (PNP.OracleCircuit.lookup w idx) (resolveWire gs sw.1).2.1
              sw.2 _ accB accN _
        | gate g =>
            rw [ih _ _ _ (fun p hp => hps p (List.mem_cons_of_mem _ hp))
              (fun p hp => hbi p (List.mem_cons_of_mem _ hp))
              (fun p hp => hvg p (List.mem_cons_of_mem _ hp)), List.countP_append, List.countP_replicate]
            have hvgg := hvg sw List.mem_cons_self g hbw
            have hl1 : PNP.OracleCircuit.lookup
                (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w gs []) sw.1 =
                xor (resolveBaseEval w gs (.gate g)) (resolveWire gs sw.1).2.1 := by
              rw [hs, hbw]
            rw [hl1, PNP.BCKLS14.litVal, hvgg, Int.natCast_add, apply_ite (Nat.cast (R := ℤ))]
            exact h_ltf_step flipOut (resolveBaseEval w gs (.gate g)) (resolveWire gs sw.1).2.1
              sw.2 _ accB accN _
  have hf := hfold (srcs.zip ws) [] 0 0
    (fun p hp => hv p.1 (List.of_mem_zip hp).1)
    (fun p hp => hin_bound p.1 (List.of_mem_zip hp).1)
    (fun p hp => hvgate p.1 (List.of_mem_zip hp).1)
  simp only [List.countP_nil, Int.natCast_zero, Int.add_zero, Int.sub_zero, Int.zero_add] at hf
  have h_fin : ∀ (r1 : ℕ) (b1 n1 S th : ℤ) (fl : Bool), ((r1 : ℤ) + b1 - n1 = if fl then -S else S) →
      decide ((if (if fl then 1 - th else th) - b1 + n1 ≤ 0 then 0
        else ((if fl then 1 - th else th) - b1 + n1).toNat) ≤ r1) =
      xor (decide (th ≤ S)) fl := by
    intro r1 b1 n1 S th fl hEq
    have hto : ∀ t : ℤ, ¬ t ≤ 0 → (t.toNat : ℤ) = t := fun t ht => Int.toNat_of_nonneg (by omega)
    by_cases hth : th ≤ S
    · simp only [decide_eq_true hth]
      cases fl
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, decide_eq_true_eq] at hEq ⊢
        split_ifs with hlt <;> [omega; (have := hto _ hlt; omega)]
      · simp only [↓reduceIte, Bool.xor_true, Bool.not_true, decide_eq_false_iff_not] at hEq ⊢
        split_ifs with hlt <;> [omega; (have := hto _ hlt; omega)]
    · simp only [decide_eq_false hth]
      cases fl
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, decide_eq_false_iff_not] at hEq ⊢
        split_ifs with hlt <;> [omega; (have := hto _ hlt; omega)]
      · simp only [↓reduceIte, Bool.xor_true, Bool.not_false, decide_eq_true_eq] at hEq ⊢
        split_ifs with hlt <;> [omega; (have := hto _ hlt; omega)]
  exact h_fin _ _ _ _ th flipOut hf

/-- Semantic soundness of `tc0CircuitToLayeredTC`: for every well-formed `TC0Circuit` with
`C.varCount = na + nb` and all `(x, y)`, `(tc0CircuitToLayeredTC C).eval (splitInputBool na nb x y) 0`
equals `C.eval (wordOfPair na nb x y)`. -/
theorem tc0CircuitToLayeredTC_eval_eq (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit)
    (hWF : C.WellFormed) {na nb : ℕ} (hvc : C.varCount = na + nb)
    (x : BitStr na) (y : BitStr nb) :
    (tc0CircuitToLayeredTC C).eval (splitInputBool na nb x y) 0 = C.eval (wordOfPair na nb x y) := by
  let L := tc0CircuitToLayeredTC C
  let w := wordOfPair na nb x y
  let inp := splitInputBool na nb x y
  let D := Nat.max 1 C.depth
  have hD_pos : 1 ≤ D := le_max_left 1 C.depth
  have hres_eval : ∀ i < C.gates.length,
      PNP.OracleCircuit.lookup (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w C.gates []) i =
        xor (resolveBaseEval w C.gates (resolveWire C.gates i).1) (resolveWire C.gates i).2.1 :=
    resolveWire_eval C.varCount w C.gates hWF.2
  have hchild_depth : ∀ g (hg : g < C.gates.length), (resolveWire C.gates g).1 = .gate g →
      ∀ s, ((∃ srcs, (C.gates[g]'hg) = .maj srcs ∧ s ∈ srcs) ∨
        (∃ srcs ws th, (C.gates[g]'hg) = .ltf srcs ws th ∧ s ∈ srcs)) →
      s < C.gates.length ∧ (resolveWire C.gates s).2.2 + 1 ≤ (resolveWire C.gates g).2.2 := by
    intro g hg hbw s hs
    have hvg := hWF.2 ⟨g, hg⟩
    have hget : C.gates[g]? = some C.gates[g] := List.getElem?_eq_getElem hg
    have hmap : ∀ (srcs : List ℕ) (init : ℕ),
        srcs.foldl (fun acc t => max acc (if _ : t < g then (resolveWire C.gates t).2.2 else 0)) init =
          (srcs.map fun t => if _ : t < g then (resolveWire C.gates t).2.2 else 0).foldl max init := fun l => by
      induction l with
      | nil => intro _; simp
      | cons _ _ ih => intro _; simp only [List.foldl_cons, List.map_cons, ih]
    rcases hs with ⟨srcs, hgg, hs⟩ | ⟨srcs, ws, th, hgg, hs⟩
    · simp only [hgg, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, List.all_eq_true,
        decide_eq_true_eq] at hvg
      have hsg : s < g := hvg s hs; refine ⟨lt_trans hsg hg, ?_⟩
      rw [hgg] at hget; rw [resolveWire_eq_maj hget]
      have hfl := foldl_max_le_mem (srcs.map fun t => if _ : t < g then (resolveWire C.gates t).2.2 else 0)
        0 (resolveWire C.gates s).2.2 (List.mem_map.mpr ⟨s, hs, by simp [hsg]⟩)
      rw [← hmap] at hfl; dsimp only; omega
    · simp only [hgg, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq] at hvg
      have hsg : s < g := hvg.2 s hs; refine ⟨lt_trans hsg hg, ?_⟩
      rw [hgg] at hget; rw [resolveWire_eq_ltf hget]
      have hfl := foldl_max_le_mem (srcs.map fun t => if _ : t < g then (resolveWire C.gates t).2.2 else 0)
        0 (resolveWire C.gates s).2.2 (List.mem_map.mpr ⟨s, hs, by simp [hsg]⟩)
      rw [← hmap] at hfl; dsimp only; omega
  let bodyGate : ℕ → ℕ → PNP.BCKLS14.ThrGate := fun k u =>
    if u < C.varCount then ⟨[(u, true)], 1⟩
    else
      let g := u - C.varCount
      let info := resolveWire C.gates g
      if info.2.2 = k + 1 then compileTC0GateToThr C.varCount C.gates false g
      else if info.2.2 < k + 1 then ⟨[(C.varCount + g, true)], 1⟩
      else ⟨[], 1⟩
  let body := (List.range (D - 1)).map fun k =>
    (List.range (C.varCount + C.gates.length)).map (bodyGate k)
  have hlayer_inv : ∀ ℓ (hℓ : ℓ ≤ D - 1),
      let v := PNP.BCKLS14.evalLayers (PNP.BCKLS14.inputVals C.varCount inp) (body.take ℓ)
      (∀ idx < C.varCount, v idx = PNP.OracleCircuit.lookup w idx) ∧
      (∀ g < C.gates.length, (resolveWire C.gates g).1 = .gate g → (resolveWire C.gates g).2.2 ≤ ℓ →
        v (C.varCount + g) = resolveBaseEval w C.gates (.gate g)) := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
        simp only [List.take_zero, PNP.BCKLS14.evalLayers, List.foldl_nil]
        refine ⟨fun idx hidx => ?_, fun g hg hbw h0 => ?_⟩
        · simp only [PNP.BCKLS14.inputVals, inp, w, lookup_wordOfPair, hidx, decide_true, Bool.true_and]
        · have hge := (resolveWire_gate_spec C hWF g hg g hbw).2.2.2.2
          omega
    | succ ℓ ih =>
        obtain ⟨ih_in, ih_gt⟩ := ih (by omega)
        have hlt_D : ℓ < D - 1 := by omega
        have hbody_len : body.length = D - 1 := by simp [body]
        have htake : body.take (ℓ + 1) = body.take ℓ ++ [body[ℓ]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        have hbody_row : body[ℓ]'(by omega) = (List.range (C.varCount + C.gates.length)).map (bodyGate ℓ) := by
          simp only [body, List.getElem_map, List.getElem_range]
        have heval_app : ∀ init xs ys, PNP.BCKLS14.evalLayers init (xs ++ ys) =
            PNP.BCKLS14.evalLayers (PNP.BCKLS14.evalLayers init xs) ys := fun _ _ _ =>
          List.foldl_append
        have heval_sgl : ∀ init x, PNP.BCKLS14.evalLayers init [x] = PNP.BCKLS14.layerEval x init := fun _ _ => rfl
        dsimp only at ih_in ih_gt ⊢
        rw [htake, hbody_row, heval_app, heval_sgl]
        set v0 := PNP.BCKLS14.evalLayers (PNP.BCKLS14.inputVals C.varCount inp) (body.take ℓ)
        refine ⟨fun idx hidx => ?_, fun g hg hbw hle => ?_⟩
        · simp only [PNP.BCKLS14.layerEval, List.length_map, List.length_range,
            show idx < C.varCount + C.gates.length by omega, ↓reduceIte, PNP.BCKLS14.gateAt,
            List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by omega : idx < C.varCount + C.gates.length), Option.map_some,
            Option.getD_some, bodyGate, hidx, PNP.BCKLS14.ThrGate.eval, PNP.BCKLS14.ThrGate.count,
            List.countP_cons, List.countP_nil, PNP.BCKLS14.litVal, ih_in idx hidx]
          cases PNP.OracleCircuit.lookup w idx <;> simp
        · simp only [PNP.BCKLS14.layerEval, List.length_map, List.length_range,
            show C.varCount + g < C.varCount + C.gates.length by omega, ↓reduceIte,
            PNP.BCKLS14.gateAt, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by omega : C.varCount + g < C.varCount + C.gates.length),
            Option.map_some, Option.getD_some, bodyGate, show ¬ C.varCount + g < C.varCount by omega,
            ↓reduceIte, show C.varCount + g - C.varCount = g by omega]
          by_cases hdeq : (resolveWire C.gates g).2.2 = ℓ + 1
          · simp only [hdeq, ↓reduceIte, compileTC0GateToThr, List.getElem?_eq_getElem hg]
            have hget : C.gates[g]? = some C.gates[g] := List.getElem?_eq_getElem hg
            have hvg := hWF.2 ⟨g, hg⟩
            cases hgg : C.gates[g] with
            | const _ => rw [hgg] at hget; rw [resolveWire_eq_const hget] at hbw; cases hbw
            | input _ => rw [hgg] at hget; rw [resolveWire_eq_input hget] at hbw; cases hbw
            | neg s0 =>
                exfalso
                simp only [hgg, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, decide_eq_true_eq] at hvg
                rw [hgg] at hget; rw [resolveWire_eq_neg hget hvg] at hbw
                exact absurd (resolveWire_gate_spec C hWF s0 (by omega) g hbw).1 (by omega)
            | maj srcs =>
                have hmaj := compileMajArgs_eval_eq C.varCount w C.gates false srcs v0
                  (fun s hs => hres_eval s (hchild_depth g hg hbw s (Or.inl ⟨srcs, hgg, hs⟩)).1)
                  ih_in
                  (fun s hs idx hbi => by
                    have hsb := resolveWire_base_bound C hWF s
                      (hchild_depth g hg hbw s (Or.inl ⟨srcs, hgg, hs⟩)).1
                    rw [hbi] at hsb; exact hsb)
                  (fun s hs s0 hsb => by
                    obtain ⟨hs_lt, _⟩ := hchild_depth g hg hbw s (Or.inl ⟨srcs, hgg, hs⟩)
                    obtain ⟨_, hs0_lt, hs0_bw, _, _⟩ := resolveWire_gate_spec C hWF s hs_lt s0 hsb
                    exact ih_gt s0 hs0_lt hs0_bw (by omega))
                simp only [Bool.xor_false] at hmaj; rw [hmaj]
                have h0 := hres_eval g hg; rw [hbw] at h0
                rw [hgg] at hget; rw [resolveWire_eq_maj hget] at h0; dsimp only at h0
                simp only [Bool.xor_false] at h0; rw [← h0]
                simp only [hgg, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
                  List.all_eq_true, decide_eq_true_eq] at hvg
                exact (tc0EvalGates_lookup_maj w C.gates hg hgg hvg).symm
            | ltf srcs ws th =>
                have hltf := compileLtfArgs_eval_eq C.varCount w C.gates false srcs ws th v0
                  (fun s hs => hres_eval s (hchild_depth g hg hbw s (Or.inr ⟨srcs, ws, th, hgg, hs⟩)).1)
                  ih_in
                  (fun s hs idx hbi => by
                    have hsb := resolveWire_base_bound C hWF s
                      (hchild_depth g hg hbw s (Or.inr ⟨srcs, ws, th, hgg, hs⟩)).1
                    rw [hbi] at hsb; exact hsb)
                  (fun s hs s0 hsb => by
                    obtain ⟨hs_lt, _⟩ := hchild_depth g hg hbw s (Or.inr ⟨srcs, ws, th, hgg, hs⟩)
                    obtain ⟨_, hs0_lt, hs0_bw, _, _⟩ := resolveWire_gate_spec C hWF s hs_lt s0 hsb
                    exact ih_gt s0 hs0_lt hs0_bw (by omega))
                simp only [Bool.xor_false] at hltf; rw [hltf]
                have h0 := hres_eval g hg; rw [hbw] at h0
                rw [hgg] at hget; rw [resolveWire_eq_ltf hget] at h0; dsimp only at h0
                simp only [Bool.xor_false] at h0; rw [← h0]
                simp only [hgg, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
                  Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvg
                exact (tc0EvalGates_lookup_ltf w C.gates hg hgg hvg.2).symm
          · have hdlt : (resolveWire C.gates g).2.2 < ℓ + 1 := by omega
            simp only [hdeq, ↓reduceIte, hdlt, PNP.BCKLS14.ThrGate.eval,
              PNP.BCKLS14.ThrGate.count, List.countP_cons, List.countP_nil, PNP.BCKLS14.litVal,
              ih_gt g hg hbw (by omega)]
            cases resolveBaseEval w C.gates (.gate g) <;> simp
  obtain ⟨hv_in, hv_gt⟩ := hlayer_inv (D - 1) le_rfl
  rw [List.take_of_length_le (by simp [body])] at hv_in hv_gt
  let vTop := PNP.BCKLS14.evalLayers (PNP.BCKLS14.inputVals C.varCount inp) body
  have hL_eval : L.eval inp 0 = PNP.BCKLS14.layerEval [match (resolveWire C.gates C.output).1 with
      | .const b => ⟨[], if xor b (resolveWire C.gates C.output).2.1 then 0 else 1⟩
      | .input idx => ⟨[(idx, !(resolveWire C.gates C.output).2.1)], 1⟩
      | .gate g₀ => if (resolveWire C.gates C.output).2.2 = D then
          compileTC0GateToThr C.varCount C.gates (resolveWire C.gates C.output).2.1 g₀
        else ⟨[(C.varCount + g₀, !(resolveWire C.gates C.output).2.1)], 1⟩] vTop 0 := by
    conv_lhs =>
      dsimp only [L, tc0CircuitToLayeredTC, PNP.BCKLS14.LayeredTC.eval, PNP.BCKLS14.evalLayers]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hL_eval]
  simp only [PNP.BCKLS14.layerEval, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
    PNP.BCKLS14.gateAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  have hout_eval := hres_eval C.output hWF.1
  change _ = PNP.OracleCircuit.lookup
    (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w C.gates []) C.output
  rw [hout_eval]
  cases hbw : (resolveWire C.gates C.output).1 with
  | const b =>
      simp only [resolveBaseEval, PNP.BCKLS14.ThrGate.eval, PNP.BCKLS14.ThrGate.count, List.countP_nil]
      cases b <;> cases (resolveWire C.gates C.output).2.1 <;> simp
  | input idx =>
      have hbi := resolveWire_base_bound C hWF C.output hWF.1
      rw [hbw] at hbi
      simp only [resolveBaseEval, PNP.BCKLS14.ThrGate.eval, PNP.BCKLS14.ThrGate.count,
        List.countP_cons, List.countP_nil, PNP.BCKLS14.litVal]
      dsimp only [vTop]; simp only [hv_in idx hbi]
      cases PNP.OracleCircuit.lookup w idx <;> cases (resolveWire C.gates C.output).2.1 <;> simp
  | gate g0 =>
      obtain ⟨_, hg0_lt, hg0_bw, hg0_dep, _⟩ := resolveWire_gate_spec C hWF C.output hWF.1 g0 hbw
      have hdep_le : (resolveWire C.gates C.output).2.2 ≤ D :=
        le_trans (resolveWire_depth_le C hWF C.output hWF.1) (le_max_right 1 C.depth)
      dsimp only
      by_cases hdeq : (resolveWire C.gates C.output).2.2 = D
      · simp only [hdeq, ↓reduceIte, compileTC0GateToThr, List.getElem?_eq_getElem hg0_lt]
        have hget0 : C.gates[g0]? = some C.gates[g0] := List.getElem?_eq_getElem hg0_lt
        have hvg0 := hWF.2 ⟨g0, hg0_lt⟩
        cases hgg0 : C.gates[g0] with
        | const _ => rw [hgg0] at hget0; rw [resolveWire_eq_const hget0] at hg0_bw; cases hg0_bw
        | input _ => rw [hgg0] at hget0; rw [resolveWire_eq_input hget0] at hg0_bw; cases hg0_bw
        | neg s0 =>
            exfalso
            simp only [hgg0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, decide_eq_true_eq] at hvg0
            rw [hgg0] at hget0; rw [resolveWire_eq_neg hget0 hvg0] at hg0_bw
            exact absurd (resolveWire_gate_spec C hWF s0 (by omega) g0 hg0_bw).1 (by omega)
        | maj srcs =>
            have hmaj := compileMajArgs_eval_eq C.varCount w C.gates
              (resolveWire C.gates C.output).2.1 srcs vTop
              (fun s hs => hres_eval s (hchild_depth g0 hg0_lt hg0_bw s (Or.inl ⟨srcs, hgg0, hs⟩)).1)
              hv_in
              (fun s hs idx hbi => by
                have hsb := resolveWire_base_bound C hWF s
                  (hchild_depth g0 hg0_lt hg0_bw s (Or.inl ⟨srcs, hgg0, hs⟩)).1
                rw [hbi] at hsb; exact hsb)
              (fun s hs s0 hsb => by
                obtain ⟨hs_lt, _⟩ := hchild_depth g0 hg0_lt hg0_bw s (Or.inl ⟨srcs, hgg0, hs⟩)
                obtain ⟨_, hs0_lt, hs0_bw, _, _⟩ := resolveWire_gate_spec C hWF s hs_lt s0 hsb
                exact hv_gt s0 hs0_lt hs0_bw (by omega))
            rw [hmaj]
            have h0_eval := hres_eval g0 hg0_lt; rw [hg0_bw] at h0_eval
            rw [hgg0] at hget0; rw [resolveWire_eq_maj hget0] at h0_eval; dsimp only at h0_eval
            simp only [Bool.xor_false] at h0_eval
            simp only [hgg0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
              List.all_eq_true, decide_eq_true_eq] at hvg0
            rw [← tc0EvalGates_lookup_maj w C.gates hg0_lt hgg0 hvg0, h0_eval]
        | ltf srcs ws th =>
            have hltf := compileLtfArgs_eval_eq C.varCount w C.gates
              (resolveWire C.gates C.output).2.1 srcs ws th vTop
              (fun s hs => hres_eval s (hchild_depth g0 hg0_lt hg0_bw s (Or.inr ⟨srcs, ws, th, hgg0, hs⟩)).1)
              hv_in
              (fun s hs idx hbi => by
                have hsb := resolveWire_base_bound C hWF s
                  (hchild_depth g0 hg0_lt hg0_bw s (Or.inr ⟨srcs, ws, th, hgg0, hs⟩)).1
                rw [hbi] at hsb; exact hsb)
              (fun s hs s0 hsb => by
                obtain ⟨hs_lt, _⟩ := hchild_depth g0 hg0_lt hg0_bw s (Or.inr ⟨srcs, ws, th, hgg0, hs⟩)
                obtain ⟨_, hs0_lt, hs0_bw, _, _⟩ := resolveWire_gate_spec C hWF s hs_lt s0 hsb
                exact hv_gt s0 hs0_lt hs0_bw (by omega))
            rw [hltf]
            have h0_eval := hres_eval g0 hg0_lt; rw [hg0_bw] at h0_eval
            rw [hgg0] at hget0; rw [resolveWire_eq_ltf hget0] at h0_eval; dsimp only at h0_eval
            simp only [Bool.xor_false] at h0_eval
            simp only [hgg0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
              Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvg0
            rw [← tc0EvalGates_lookup_ltf w C.gates hg0_lt hgg0 hvg0.2, h0_eval]
      · simp only [hdeq, ↓reduceIte, PNP.BCKLS14.ThrGate.eval, PNP.BCKLS14.ThrGate.count,
          List.countP_cons, List.countP_nil, PNP.BCKLS14.litVal]
        dsimp only [vTop]; simp only [hv_gt g0 hg0_lt hg0_bw (by omega)]
        cases resolveBaseEval w C.gates (.gate g0) <;> cases (resolveWire C.gates C.output).2.1 <;> simp

private theorem odd_prime_gt_via_bertrand (B : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ B < p ∧ p ≤ 2 * Nat.max B 2 := by
  let M := Nat.max B 2
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_max_right B 2)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul M hM.ne'
  have hlt_B : B < p := lt_of_le_of_lt (Nat.le_max_left B 2) hlt
  have hge3 : 3 ≤ p := lt_of_le_of_lt (Nat.le_max_right B 2) hlt
  exact ⟨p, hp, hge3, hlt_B, hle⟩

/-- Auxiliary `TC^0` theorem packaging `BCKLS14.LayeredTC` + Bertrand odd-prime choice +
`layeredTC_in_catComm_s3` (`Theorem 5` `[P2-PSW25-E7]` **`s = 3`** constant-round protocol for any
depth-`d` `LayeredTC`, with round count `≤ 2 * 4 ^ (2 * d)` and `p ≤ 2 * max F 2`). -/
theorem thm5_tc0_constant_round_s3 {na nb : ℕ}
    (C : PNP.BCKLS14.LayeredTC) (hInp : C.inputs = na + nb)
    (hd : 1 ≤ C.depth) {W F : ℕ} (hW : C.WidthLE W) (hF : C.FaninLT (F + 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ F < p ∧ p ≤ 2 * Nat.max F 2 ∧ let W' := Nat.max W 1
      let c := Nat.clog 2 (p ^ ((C.depth + 1) * (W' * (p + 2))))
      2 * 8 ^ C.depth + 1 ≤ 2 * 4 ^ (2 * C.depth) ∧
      HasCatProtocol (fun x : BitStr na => fun y : BitStr nb =>
        C.eval (splitInputBool na nb x y) 0) (2 * 8 ^ C.depth + 1) 3 c := by
  obtain ⟨p, hp, hp3, hFp, hp_le⟩ := odd_prime_gt_via_bertrand F
  have : Fact p.Prime := ⟨hp⟩
  have hfan : C.FaninLT p := fun l hl g hg => lt_of_lt_of_le (hF l hl g hg) hFp
  have hcat := layeredTC_in_catComm_s3 hp3 C hInp hd hW hfan
  exact ⟨p, hp, hp3, hFp, hp_le, hcat⟩

/-- **Theorem 5 (`[P2-PSW25-E7]` `s = 3` Multi-Round Protocol for Arbitrary `TC0Circuit`):**
Every well-formed `TC0Circuit` `C` (`C.varCount = na + nb`, depth `d = max 1 C.depth`, expanded
fan-in `F = tc0MaxExpandedFanin C`, total wires `W = max (na + nb + C.gates.length) 1`) compiles
into a genuine multi-round catalytic protocol with `s = 3` clean bits (`8` states),
`2 * 8^d + 1 ≤ 2 * 4^{2d}` rounds, and `Nat.clog 2 (p ^ ((d + 1) * (W * (p + 2))))` catalytic bits
over an odd Bertrand prime `p ≤ 2 * max F 2`. -/
theorem thm5_inTC0_constant_round_s3 {na nb : ℕ}
    (C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit) (hWF : C.WellFormed)
    (hvc : C.varCount = na + nb) :
    let d := Nat.max 1 C.depth
    let W := Nat.max (na + nb + C.gates.length) 1
    let F := Nat.max (tc0MaxExpandedFanin C) 1
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ F < p ∧ p ≤ 2 * Nat.max F 2 ∧ let c := Nat.clog 2 (p ^ ((d + 1) * (W * (p + 2))))
      2 * 8 ^ d + 1 ≤ 2 * 4 ^ (2 * d) ∧
      HasCatProtocol (fun x : BitStr na => fun y : BitStr nb =>
        C.eval (wordOfPair na nb x y)) (2 * 8 ^ d + 1) 3 c := by
  intro d W F
  obtain ⟨hInp, hd_eq, hd_pos, hW, hF⟩ := tc0CircuitToLayeredTC_bounds C hWF
  have hInp' : (tc0CircuitToLayeredTC C).inputs = na + nb := hInp.trans hvc
  have hW' : (tc0CircuitToLayeredTC C).WidthLE W := by simpa [W, hvc] using hW
  obtain ⟨p, hp, hp3, hFp, hp_le, hround, hprot⟩ :=
    thm5_tc0_constant_round_s3 (tc0CircuitToLayeredTC C) hInp' hd_pos hW' hF
  refine ⟨p, hp, hp3, hFp, hp_le, ?_⟩
  change (tc0CircuitToLayeredTC C).depth = d at hd_eq
  have hW_max : W.max 1 = W := Nat.max_eq_left (Nat.le_max_right _ _)
  rw [hd_eq] at hround hprot
  rw [hW_max] at hprot
  refine ⟨hround, ?_⟩
  have heq : (fun x y => C.eval (wordOfPair na nb x y)) =
      (fun x y => (tc0CircuitToLayeredTC C).eval (splitInputBool na nb x y) 0) := by
    funext x y; exact (tc0CircuitToLayeredTC_eval_eq C hWF hvc x y).symm
  rw [heq]
  exact hprot

/-- **Concrete `[Real Instantiation]` `s = 3` Multi-Round Witness for `MAJ_3`:**
3-variable majority (`na = 2` Alice bits, `nb = 1` Bob bit) compiles into a 17-round (`≤ 2 * 4^2 =
32`), 3-clean (`8`-state), 98-catalytic-bit protocol over prime `p = 5` using `(1 + 1) * 3 * 7 = 42`
registers (`0` black-boxes). -/
theorem maj3_s3_17round_witness :
    let majGate : PNP.BCKLS14.ThrGate := ⟨[(0, true), (1, true), (2, true)], 2⟩
    let C : PNP.BCKLS14.LayeredTC := ⟨3, [[majGate]]⟩
    HasCatProtocol (fun x : BitStr 2 => fun y : BitStr 1 =>
      C.eval (splitInputBool 2 1 x y) 0) 17 3 (Nat.clog 2 (5 ^ 42)) ∧
    Nat.clog 2 (5 ^ 42) ≤ 98 := by
  intro majGate C
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hInp : C.inputs = 2 + 1 := rfl
  have hd : 1 ≤ C.depth := by decide
  have hW : C.WidthLE 3 := by
    refine ⟨le_rfl, fun layer hl => ?_⟩
    simp only [C, List.mem_singleton] at hl
    subst hl
    refine ⟨by decide, fun g hg c hc => ?_⟩
    simp only [List.mem_singleton] at hg; subst hg
    simp only [majGate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hfan : C.FaninLT 5 := fun layer hl g hg => by
    simp only [C, List.mem_singleton] at hl; subst hl
    simp only [List.mem_singleton] at hg; subst hg
    decide
  have hmain := (layeredTC_in_catComm_s3 (p := 5) (na := 2) (nb := 1) (W := 3)
    (by decide) C hInp hd hW hfan).2
  have hround : 2 * 8 ^ C.depth + 1 = 17 := by decide
  have hR : (C.depth + 1) * (Nat.max 3 1 * (5 + 2)) = 42 := by decide
  rw [hround, hR] at hmain
  refine ⟨hmain, ?_⟩
  apply Nat.clog_le_of_le_pow
  decide

end PNP.PSW25DivisiveIndexingAndTC0Core
