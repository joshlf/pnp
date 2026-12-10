/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GlinskihItsyksonTseitinNBPCore
import PNP.OBDDReorderExpanderTseitinLB
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Satisfiable Expander-Tseitin `2 ^ Ω(n)` Lower Bounds for `1-NBP`, Multi-Model Gap, & Barriers

Formalizes the unconditional exponential `2 ^ Ω(n)` lower bound on satisfiable Tseitin formulas
for read-once nondeterministic branching programs (`1-NBP`) from Ludmila Glinskih and Dmitry
Itsykson, *Satisfiable Tseitin Formulas Are Hard for Nondeterministic Read-Once Branching Programs*,
MFCS 2017 (`https://doi.org/10.4230/LIPIcs.MFCS.2017.26`), together with the polynomial-time vs.
`2 ^ Ω(n)` multi-model separation (`P` / `2-BP` / `1-coNBP` / `CNF` vs. `OBDD` / `1-NBP`) and the
four complexity-theoretic barriers:

1. **Unconditional Constant-Degree Expander (`Section 1`):**
   - Constructs `urqGraphOfPermTuple` from `220` permutations (`d = 440`, `|E| ≤ 220 * n`) and
     proves `exists_const_deg_loopless_expander` for all `n ≥ 20` with `(α, β) = (1 / 5, 1 / 10)`
     via exact rational MGF union bounds (`perm_tuple_hits_markov_le`).
2. **Main `1-NBP` Exponential Lower Bounds & Complete Graph (`Section 2`):**
   - `glinskih_itsykson_oneNBP_lower_bound` (Theorem 9) and
     `glinskih_itsykson_explicit_const_deg_oneNBP_lb` (`2 ^ (n / 15840)` / `2 ^ (|E| / 3484800)`).
   - `glinskih_itsykson_complete_graph_oneNBP_lb` (Corollary 19 on `K_n` via `PARITY_k` gadget
     expansion) plus the full errata regression suite (`PARITY_4` `≥ 7 > 4 + 2` nodes, Claim 18
     counterexample on `10` disjoint edges, floor depth, and truncation monotonicity).
3. **Clocked `BinaryMachine` `BMDecidableInP`, Multi-Model Separation, & Barriers (`Section 3`):**
   - `evalTseitinWord_bmDecidableInP : BMDecidableInP evalTseitinWord` via `CorePolyTimeFn` and
     `corePolyTimeFn_iff_bmPolyTimeFn` (`PNP.HeytingFPBinaryBridge`).
   - `tseitin_exponential_model_separation` unifying `BMDecidableInP`, `O(|E|)` `2-BP`,
     `O(n + |E|)` `1-coNBP`, `O(n)` `CNF`, `O(|E| * 2 ^ n)` `OBDD`, `2 ^ Ω(|E|)` `1-NBP` on
     satisfiable Tseitin formulas, and the complementary unsatisfiable `1-NBP(∧)` /
     `OBDD(∧, reorder)` lower bounds (`https://doi.org/10.1017/jsl.2019.53`).
   - Links to Relativization, Algebrization, Natural Proofs, Pich's `VTC⁰` / `VNC¹` unprovability,
     and `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.GlinskihItsyksonExpanderLBTheorem

open Classical
open scoped BigOperators
open PNP.FiniteSearch
open PNP.GlinskihItsyksonTseitinNBPCore
open PNP.Urquhart87ExpanderTseitinCore
open PNP.ReadOnceNBPProofCore
open PNP.Ajtai05BooleanBPCore

private def boolXorList {m : ℕ} (x : Assignment m) : List (Fin m) → Bool
  | [] => false
  | v :: vs => xor (x v) (boolXorList x vs)

/-! ## Section 1: Unconditional Constant-Degree Expander Construction -/

private theorem permTuple_union_bound_of_per_set {n k m : ℕ}
    (bad : Finset (Fin n) → (Fin k → Equiv.Perm (Fin n)) → Prop) (hm_le : m ≤ n)
    (hset : ∀ t ∈ Finset.Icc 1 m,
      ∀ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (bad A)).card : ℚ) * (Nat.choose n t : ℚ) ≤
          (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k) :
    ((Finset.univ.filter fun π : Fin k → Equiv.Perm (Fin n) =>
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧
        ∃ A : Finset (Fin n), A.card = t ∧ bad A π).card : ℚ) <
      (1 / 3 : ℚ) * (Nat.factorial n : ℚ) ^ k := by
  let U := Finset.univ.filter fun π : Fin k → Equiv.Perm (Fin n) =>
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧
    ∃ A : Finset (Fin n), A.card = t ∧ bad A π
  have hsub : U ⊆ (Finset.Icc 1 m).biUnion fun t =>
      (Finset.powersetCard t (Finset.univ : Finset (Fin n))).biUnion fun A =>
        Finset.univ.filter (bad A) := by
    intro π hπ
    obtain ⟨_, t, ht1, htm, A, hA, hbad⟩ := Finset.mem_filter.mp hπ
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, htm⟩,
      Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩⟩
  have hcard_le : (U.card : ℚ) ≤ ∑ t ∈ Finset.Icc 1 m,
      ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (bad A)).card : ℚ) := by
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.Icc 1 m).biUnion fun t =>
        (Finset.powersetCard t (Finset.univ : Finset (Fin n))).biUnion fun A =>
          Finset.univ.filter (bad A)).card ≤
        ∑ t ∈ Finset.Icc 1 m, ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter (bad A)).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have h12 : U.card ≤ ∑ t ∈ Finset.Icc 1 m,
        ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter (bad A)).card := h1.trans h2
    exact_mod_cast h12
  have hper_t : ∀ t ∈ Finset.Icc 1 m,
      ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (bad A)).card : ℚ) ≤
        (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k := by
    intro t ht
    have htm : t ≤ n := (Finset.mem_Icc.mp ht).2.trans hm_le
    have hch_pos : (0 : ℚ) < (Nat.choose n t : ℚ) := by exact_mod_cast Nat.choose_pos htm
    have hA_le : ∀ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (bad A)).card : ℚ) ≤
          (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k / (Nat.choose n t : ℚ) :=
      fun A hA => (le_div_iff₀ hch_pos).mpr (hset t ht A hA)
    calc ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          ((Finset.univ.filter (bad A)).card : ℚ)
        ≤ ∑ _A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k / (Nat.choose n t : ℚ) :=
          Finset.sum_le_sum hA_le
      _ = (Nat.choose n t : ℚ) *
            ((1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k / (Nat.choose n t : ℚ)) := by
          rw [Finset.sum_const, card_powersetCard_fin, nsmul_eq_mul]
      _ = (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k := by
          rw [mul_div_cancel₀ _ hch_pos.ne']
  have hpos_fact : (0 : ℚ) < (Nat.factorial n : ℚ) ^ k := by positivity
  calc (U.card : ℚ) ≤ ∑ t ∈ Finset.Icc 1 m,
        ∑ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          ((Finset.univ.filter (bad A)).card : ℚ) := hcard_le
    _ ≤ ∑ t ∈ Finset.Icc 1 m, (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ k :=
        Finset.sum_le_sum hper_t
    _ = (∑ t ∈ Finset.Icc 1 m, (1 / 4 : ℚ) ^ t) * (Nat.factorial n : ℚ) ^ k := by
        rw [Finset.sum_mul]
    _ < (1 / 3 : ℚ) * (Nat.factorial n : ℚ) ^ k :=
        mul_lt_mul_of_pos_right (geom_quarter_sum_lt_third m) hpos_fact

private theorem exists_permTuple_good (n k : ℕ)
    (bad1 bad2 : (Fin k → Equiv.Perm (Fin n)) → Prop)
    (h1 : ((Finset.univ.filter bad1).card : ℚ) < (1 / 3 : ℚ) * (Nat.factorial n : ℚ) ^ k)
    (h2 : ((Finset.univ.filter bad2).card : ℚ) < (1 / 3 : ℚ) * (Nat.factorial n : ℚ) ^ k) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ¬ bad1 π ∧ ¬ bad2 π := by
  let B := Finset.univ.filter fun π : Fin k → Equiv.Perm (Fin n) => bad1 π ∨ bad2 π
  have hB_sub : B ⊆ Finset.univ.filter bad1 ∪ Finset.univ.filter bad2 := by
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with hb1 | hb2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩)
  have hB_le : (B.card : ℚ) ≤ ((Finset.univ.filter bad1).card : ℚ) +
      ((Finset.univ.filter bad2).card : ℚ) := by
    have hnat := (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hpos_fact : (0 : ℚ) < (Nat.factorial n : ℚ) ^ k := by positivity
  have hB_lt : (B.card : ℚ) < (Nat.factorial n : ℚ) ^ k := by linarith
  have hB_nat : B.card < (Finset.univ : Finset (Fin k → Equiv.Perm (Fin n))).card := by
    rw [card_perm_tuple]; exact_mod_cast hB_lt
  have hne : (Finset.univ \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hsub : (Finset.univ : Finset (Fin k → Equiv.Perm (Fin n))) ⊆ B :=
      Finset.sdiff_eq_empty_iff_subset.mp hem
    have := Finset.card_le_card hsub; omega
  obtain ⟨π, hπ⟩ := hne
  have hnotB := (Finset.mem_sdiff.mp hπ).2
  exact ⟨π, fun hb1 => hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hb1⟩),
    fun hb2 => hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hb2⟩)⟩

/-- Construct a loopless `UrqGraph` on `n` vertices from a `k`-tuple of permutations
`π : Fin k → Equiv.Perm (Fin n)`, keeping one edge `(v, π j v)` per non-fixed pair `(j, v)`. -/
noncomputable def urqGraphOfPermTuple (n k : ℕ) (π : Fin k → Equiv.Perm (Fin n)) : UrqGraph where
  numV := n
  numE := (Finset.univ.filter fun p : Fin k × Fin n => π p.1 p.2 ≠ p.2).card
  endpoints e :=
    let p := ((Fintype.equivFinOfCardEq (Fintype.card_coe
      (Finset.univ.filter fun p : Fin k × Fin n => π p.1 p.2 ≠ p.2))).symm e).1
    (p.2, π p.1 p.2)
  no_loop e := by
    have hp := ((Fintype.equivFinOfCardEq (Fintype.card_coe
      (Finset.univ.filter fun p : Fin k × Fin n => π p.1 p.2 ≠ p.2))).symm e).2
    exact (Finset.mem_filter.mp hp).2.symm

/-- Structural, degree, edge-boundary, and internal-edge properties of `urqGraphOfPermTuple`. -/
theorem urqGraphOfPermTuple_props (n k : ℕ) (π : Fin k → Equiv.Perm (Fin n)) :
    (urqGraphOfPermTuple n k π).numV = n ∧
    (urqGraphOfPermTuple n k π).numE ≤ k * n ∧
    (urqGraphOfPermTuple n k π).IsBoundedDeg (2 * k) ∧
    (∀ A : Finset (Fin n),
      ((urqGraphOfPermTuple n k π).edgeBoundary A).card =
        2 * (k * A.card - permTupleHits π A)) ∧
    (∀ A : Finset (Fin n),
      (urqInternalEdges (urqGraphOfPermTuple n k π) A).card ≤ permTupleHits π A) := by
  let G := urqGraphOfPermTuple n k π
  let S := Finset.univ.filter fun p : Fin k × Fin n => π p.1 p.2 ≠ p.2
  let eqS := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hnumV : G.numV = n := rfl
  have hnumE : G.numE ≤ k * n := by
    change S.card ≤ k * n
    calc S.card ≤ (Finset.univ : Finset (Fin k × Fin n)).card := Finset.card_le_univ S
      _ = k * n := by simp
  have hdeg : G.IsBoundedDeg (2 * k) := by
    intro u
    change (G.incEdges u).card ≤ 2 * k
    have hinj : (G.incEdges u).card ≤ (Finset.univ : Finset (Fin k ⊕ Fin k)).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => let p := (eqS.symm e).1; if p.2 = u then Sum.inl p.1 else Sum.inr p.1)
        (fun _ _ => Finset.mem_univ _) ?_
      intro e₁ he₁ e₂ he₂ h
      have h1 := (UrqGraph.mem_incEdges G u e₁).mp he₁
      have h2 := (UrqGraph.mem_incEdges G u e₂).mp he₂
      change (eqS.symm e₁).1.2 = u ∨ π (eqS.symm e₁).1.1 (eqS.symm e₁).1.2 = u at h1
      change (eqS.symm e₂).1.2 = u ∨ π (eqS.symm e₂).1.1 (eqS.symm e₂).1.2 = u at h2
      dsimp only at h
      split at h <;> split at h
      · rename_i hu1 hu2
        rw [Sum.inl.injEq] at h
        exact eqS.symm.injective (Subtype.ext (Prod.ext h (hu1.trans hu2.symm)))
      · cases h
      · cases h
      · rename_i hu1 hu2
        rw [Sum.inr.injEq] at h
        have hr1 : π (eqS.symm e₁).1.1 (eqS.symm e₁).1.2 = u := h1.resolve_left hu1
        have hr2 : π (eqS.symm e₂).1.1 (eqS.symm e₂).1.2 = u := h2.resolve_left hu2
        rw [← h] at hr2
        have hv : (eqS.symm e₁).1.2 = (eqS.symm e₂).1.2 :=
          (π (eqS.symm e₁).1.1).injective (hr1.trans hr2.symm)
        exact eqS.symm.injective (Subtype.ext (Prod.ext h hv))
    simpa [two_mul] using hinj
  have hHit_card : ∀ A : Finset (Fin n),
      (Finset.univ.filter fun p : Fin k × Fin n => p.2 ∈ A ∧ π p.1 p.2 ∈ A).card =
        permTupleHits π A := by
    intro A
    have hsplit : Finset.univ.filter (fun p : Fin k × Fin n => p.2 ∈ A ∧ π p.1 p.2 ∈ A) =
        Finset.univ.biUnion fun j : Fin k =>
          (A.filter fun v => π j v ∈ A).map
            ⟨fun v => (j, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨j, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨hv, hπv⟩; exact ⟨j, v, ⟨hv, hπv⟩, rfl⟩
      · rintro ⟨j', v', ⟨hv', hπv'⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hv', hπv'⟩
    rw [hsplit, Finset.card_biUnion]
    · simp only [Finset.card_map, permTupleHits, permHits]
    · intro j₁ _ j₂ _ hj; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1
      obtain ⟨_, _, hp⟩ := Finset.mem_map.mp hp2; exact hj (Prod.mk.inj hp).1.symm
  have hbd : ∀ A : Finset (Fin n),
      (G.edgeBoundary A).card = 2 * (k * A.card - permTupleHits π A) := by
    intro A
    let OutSet := Finset.univ.filter fun p : Fin k × Fin n => p.2 ∈ A ∧ π p.1 p.2 ∉ A
    let InSet := Finset.univ.filter fun p : Fin k × Fin n => p.2 ∉ A ∧ π p.1 p.2 ∈ A
    let HitSet := Finset.univ.filter fun p : Fin k × Fin n => p.2 ∈ A ∧ π p.1 p.2 ∈ A
    have hdisj : Disjoint OutSet InSet := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2.1 h1.1
    have hbij : (G.edgeBoundary A).card = (OutSet ∪ InSet).card := by
      refine Finset.card_bij (fun e _ => (eqS.symm e).1) ?_ ?_ ?_
      · intro e he
        have he' : (G.endpoints e).1 ∈ A ∧ (G.endpoints e).2 ∉ A ∨
            (G.endpoints e).1 ∉ A ∧ (G.endpoints e).2 ∈ A :=
          (UrqGraph.mem_edgeBoundary G A e).mp he
        change (eqS.symm e).1.2 ∈ A ∧ π (eqS.symm e).1.1 (eqS.symm e).1.2 ∉ A ∨
          (eqS.symm e).1.2 ∉ A ∧ π (eqS.symm e).1.1 (eqS.symm e).1.2 ∈ A at he'
        exact Finset.mem_union.mpr (by
          rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
      · intro e₁ _ e₂ _ h; exact eqS.symm.injective (Subtype.ext h)
      · intro p hp
        have hpS : p ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hp with hpO | hpI
          · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hpO
            intro heq; exact h2 (heq.symm ▸ h1)
          · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hpI
            intro heq; exact h1 (heq ▸ h2)
        refine ⟨eqS ⟨p, hpS⟩, ?_, ?_⟩
        · refine (UrqGraph.mem_edgeBoundary G A (eqS ⟨p, hpS⟩)).mpr ?_
          have hsub : (eqS.symm (eqS ⟨p, hpS⟩)).1 = p := by rw [Equiv.symm_apply_apply]
          change (eqS.symm (eqS ⟨p, hpS⟩)).1.2 ∈ A ∧
            π (eqS.symm (eqS ⟨p, hpS⟩)).1.1 (eqS.symm (eqS ⟨p, hpS⟩)).1.2 ∉ A ∨
            (eqS.symm (eqS ⟨p, hpS⟩)).1.2 ∉ A ∧
            π (eqS.symm (eqS ⟨p, hpS⟩)).1.1 (eqS.symm (eqS ⟨p, hpS⟩)).1.2 ∈ A
          rw [hsub]
          rcases Finset.mem_union.mp hp with hpO | hpI
          · exact Or.inl (Finset.mem_filter.mp hpO).2
          · exact Or.inr (Finset.mem_filter.mp hpI).2
        · rw [Equiv.symm_apply_apply]
    have hOut : OutSet.card + HitSet.card = k * A.card := by
      have hdisjOH : Disjoint OutSet HitSet := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hdisjOH]
      have hunion : OutSet ∪ HitSet = (Finset.univ : Finset (Fin k)) ×ˢ A := by
        ext ⟨j, v⟩; simp only [OutSet, HitSet, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_product]; tauto
      rw [hunion, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hIn : InSet.card + HitSet.card = k * A.card := by
      have hdisjIH : Disjoint InSet HitSet := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.1 h2.1
      rw [← Finset.card_union_of_disjoint hdisjIH]
      have hcard_bij : (InSet ∪ HitSet).card = ((Finset.univ : Finset (Fin k)) ×ˢ A).card := by
        refine Finset.card_bij (fun p _ => (p.1, π p.1 p.2)) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_union.mp hp with hpI | hpH
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpI).2.2⟩
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpH).2.2⟩
        · intro p₁ _ p₂ _ h
          obtain ⟨hj, hv⟩ := Prod.ext_iff.mp h; dsimp only at hj hv; rw [← hj] at hv
          exact Prod.ext hj ((π p₁.1).injective hv)
        · intro q hq
          refine ⟨(q.1, (π q.1).symm q.2), ?_, by simp⟩
          have hqA := (Finset.mem_product.mp hq).2
          by_cases hmem : (π q.1).symm q.2 ∈ A
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hmem, by simpa using hqA⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hmem, by simpa using hqA⟩)
      simpa [Finset.card_product] using hcard_bij
    rw [hbij, Finset.card_union_of_disjoint hdisj, hHit_card] at *; omega
  have hint : ∀ A : Finset (Fin n),
      (urqInternalEdges G A).card ≤ permTupleHits π A := by
    intro A; rw [← hHit_card A]
    refine Finset.card_le_card_of_injOn (fun e => (eqS.symm e).1) ?_ ?_
    · intro e he
      have he' := (mem_urqInternalEdges (G := G) (A := A) (e := e)).mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1, he'.2⟩
    · intro e₁ _ e₂ _ h; exact eqS.symm.injective (Subtype.ext h)
  exact ⟨hnumV, hnumE, hdeg, hbd, hint⟩

private lemma mgf_cheeger_small_const : 12 * 2 ^ 220 ≤ 5 ^ 131 := by decide
private lemma mgf_cheeger_large_const : 15 * 5 ^ 220 ≤ 4 ^ 153 * 3 ^ 132 := by decide
private lemma mgf_internal_small_const : 12 * 11 ^ 220 ≤ 2 ^ 43 * 10 ^ 219 := by decide
private lemma mgf_internal_large_const : 240 * 11 ^ 220 ≤ 2 ^ 44 * 10 ^ 220 := by decide

private def badCheeger220 {n : ℕ} (A : Finset (Fin n)) (π : Fin 220 → Equiv.Perm (Fin n)) :
    Prop :=
  132 * A.card + 1 ≤ permTupleHits π A

private def badInternal220 {n : ℕ} (A : Finset (Fin n)) (π : Fin 220 → Equiv.Perm (Fin n)) :
    Prop :=
  44 * A.card + 1 ≤ permTupleHits π A

private lemma per_set_cheeger_bound {n t : ℕ} (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ n)
    (A : Finset (Fin n)) (hA : A.card = t) :
    ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (Nat.choose n t : ℚ) ≤
      (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ 220 := by
  have hn : 0 < n := by omega
  have htn : t ≤ n := by omega
  have hsub_le : (Finset.univ.filter (badCheeger220 A)).card ≤
      (Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
        132 * t ≤ permTupleHits π A).card := by
    refine Finset.card_le_card fun π hπ => ?_
    have hm := (Finset.mem_filter.mp hπ).2
    change 132 * A.card + 1 ≤ permTupleHits π A at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hch := choose_le_three_mul_div_pow_rat n t ht1 htn
  by_cases h5 : 5 * t ≤ n
  · let u : ℚ := (n : ℚ) / (t : ℚ)
    have hu : 0 ≤ u := by positivity
    have hm := perm_tuple_hits_markov_le n 220 (132 * t) hn A u hu
    have hcnt : ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (n / t : ℚ) ^ (132 * t) ≤
        (Nat.factorial n : ℚ) ^ 220 * (2 : ℚ) ^ (220 * t) := by
      have hnt_le : (n / t : ℚ) ≤ 1 + u := by dsimp only [u]; linarith
      have h1u : 1 + u * (A.card : ℚ) / (n : ℚ) = 2 := by
        have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
        have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
        dsimp only [u]; rw [hA]; field_simp; ring
      rw [h1u, hA] at hm
      have hpow_le : (n / t : ℚ) ^ (132 * t) ≤ (1 + u) ^ (132 * t) :=
        pow_le_pow_left₀ (by positivity) hnt_le _
      have hsub_q : ((Finset.univ.filter (badCheeger220 A)).card : ℚ) ≤
          ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
            132 * t ≤ permTupleHits π A).card : ℚ) := by exact_mod_cast hsub_le
      calc ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (n / t : ℚ) ^ (132 * t)
          ≤ ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
              132 * t ≤ permTupleHits π A).card : ℚ) * (1 + u) ^ (132 * t) :=
            mul_le_mul hsub_q hpow_le (by positivity) (by positivity)
        _ ≤ (Nat.factorial n : ℚ) ^ 220 * 2 ^ (220 * t) := hm
    have hnt_ge5 : (5 : ℚ) ≤ (n / t : ℚ) := by
      have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
      rw [le_div_iff₀ ht_pos]; exact_mod_cast h5
    have hratio : (3 * (2 : ℚ) ^ 220 / (n / t : ℚ) ^ 131) ≤ 1 / 4 := by
      have hpow131 : (5 : ℚ) ^ 131 ≤ (n / t : ℚ) ^ 131 := pow_le_pow_left₀ (by positivity) hnt_ge5 131
      have hpow_pos : (0 : ℚ) < (n / t : ℚ) ^ 131 := by positivity
      have hconst : (12 : ℚ) * (2 : ℚ) ^ 220 ≤ (5 : ℚ) ^ 131 := by exact_mod_cast mgf_cheeger_small_const
      rw [div_le_iff₀ hpow_pos]; linarith
    have hr_pos : (0 : ℚ) < (n / t : ℚ) ^ (132 * t) := by
      have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
      have hnt_pos : (0 : ℚ) < (n : ℚ) / (t : ℚ) := by positivity
      exact pow_pos hnt_pos _
    calc ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (Nat.choose n t : ℚ)
        ≤ ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (3 * (n : ℚ) / (t : ℚ)) ^ t :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = (((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (n / t : ℚ) ^ (132 * t)) *
            ((3 : ℚ) ^ t / (n / t : ℚ) ^ (131 * t)) := by
          have hnt_ne : (n / t : ℚ) ≠ 0 := by positivity
          have hexp : 132 * t = 131 * t + t := by omega
          rw [mul_div_assoc, mul_pow, hexp, pow_add]; field_simp
      _ ≤ ((Nat.factorial n : ℚ) ^ 220 * (2 : ℚ) ^ (220 * t)) *
            ((3 : ℚ) ^ t / (n / t : ℚ) ^ (131 * t)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = (3 * (2 : ℚ) ^ 220 / (n / t : ℚ) ^ 131) ^ t * (Nat.factorial n : ℚ) ^ 220 := by
          simp only [div_pow, mul_pow, ← pow_mul]; ring
      _ ≤ (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ 220 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio t) (by positivity)
  · let u : ℚ := 1 / 2
    have hu : 0 ≤ u := by norm_num
    have hm := perm_tuple_hits_markov_le n 220 (132 * t) hn A u hu
    have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
    have hn5 : (n : ℚ) / (t : ℚ) ≤ 5 := by
      rw [div_le_iff₀ ht_pos]; exact_mod_cast (by omega : n ≤ 5 * t)
    have hch15 : (Nat.choose n t : ℚ) ≤ 15 ^ t := by
      have hbase : 3 * (n : ℚ) / (t : ℚ) ≤ 15 := by rw [mul_div_assoc]; linarith
      exact hch.trans (pow_le_pow_left₀ (by positivity) hbase t)
    have h1u : 1 + u * (A.card : ℚ) / (n : ℚ) ≤ 5 / 4 := by
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      have ht_half : (t : ℚ) / (n : ℚ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]; exact_mod_cast (by omega : t * 2 ≤ 1 * n)
      dsimp only [u]; rw [hA, mul_div_assoc]; linarith
    have hcnt : ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (3 / 2 : ℚ) ^ (132 * t) ≤
        (Nat.factorial n : ℚ) ^ 220 * (5 / 4 : ℚ) ^ (220 * t) := by
      have hsub_q : ((Finset.univ.filter (badCheeger220 A)).card : ℚ) ≤
          ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
            132 * t ≤ permTupleHits π A).card : ℚ) := by exact_mod_cast hsub_le
      have hpow_r : (1 + u * (A.card : ℚ) / (n : ℚ)) ^ (220 * A.card) ≤
          (5 / 4 : ℚ) ^ (220 * t) := by
        rw [hA] at h1u ⊢; exact pow_le_pow_left₀ (by positivity) h1u _
      have h1u_eq : 1 + u = 3 / 2 := by dsimp only [u]; norm_num
      rw [h1u_eq] at hm
      calc ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (3 / 2 : ℚ) ^ (132 * t)
          ≤ ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
              132 * t ≤ permTupleHits π A).card : ℚ) * (3 / 2 : ℚ) ^ (132 * t) :=
            mul_le_mul_of_nonneg_right hsub_q (by positivity)
        _ ≤ (Nat.factorial n : ℚ) ^ 220 * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ (220 * A.card) := hm
        _ ≤ (Nat.factorial n : ℚ) ^ 220 * (5 / 4 : ℚ) ^ (220 * t) :=
            mul_le_mul_of_nonneg_left hpow_r (by positivity)
    have hratio : 15 * (5 / 4 : ℚ) ^ 220 / (3 / 2 : ℚ) ^ 132 ≤ 1 / 4 := by
      have hconst : (15 : ℚ) * 5 ^ 220 ≤ 4 ^ 153 * 3 ^ 132 := by exact_mod_cast mgf_cheeger_large_const
      rw [div_le_iff₀ (by positivity)]
      calc 15 * (5 / 4 : ℚ) ^ 220 = (15 * 5 ^ 220) / (4 : ℚ) ^ 220 := by rw [div_pow]; ring
        _ ≤ (4 ^ 153 * 3 ^ 132) / (4 : ℚ) ^ 220 := div_le_div_of_nonneg_right hconst (by positivity)
        _ = 1 / 4 * (3 / 2 : ℚ) ^ 132 := by
            have hpow2 : (4 : ℚ) ^ 153 * (4 : ℚ) * (2 : ℚ) ^ 132 = (4 : ℚ) ^ 220 := by
              have h66 : (2 : ℚ) ^ 132 = (4 : ℚ) ^ 66 := by
                rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
              rw [h66, ← pow_succ, ← pow_add]
            rw [div_pow, div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (3 : ℚ) ^ 132 * hpow2
    calc ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (Nat.choose n t : ℚ)
        ≤ ((Finset.univ.filter (badCheeger220 A)).card : ℚ) * 15 ^ t :=
          mul_le_mul_of_nonneg_left hch15 (by positivity)
      _ = (((Finset.univ.filter (badCheeger220 A)).card : ℚ) * (3 / 2 : ℚ) ^ (132 * t)) *
            (15 ^ t / (3 / 2 : ℚ) ^ (132 * t)) := by field_simp
      _ ≤ ((Nat.factorial n : ℚ) ^ 220 * (5 / 4 : ℚ) ^ (220 * t)) *
            (15 ^ t / (3 / 2 : ℚ) ^ (132 * t)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = (15 * (5 / 4 : ℚ) ^ 220 / (3 / 2 : ℚ) ^ 132) ^ t * (Nat.factorial n : ℚ) ^ 220 := by
          simp only [div_pow, mul_pow, ← pow_mul]; ring
      _ ≤ (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ 220 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio t) (by positivity)

private lemma per_set_internal_bound {n t : ℕ} (ht1 : 1 ≤ t) (ht10 : 10 * t ≤ n)
    (A : Finset (Fin n)) (hA : A.card = t) :
    ((Finset.univ.filter (badInternal220 A)).card : ℚ) * (Nat.choose n t : ℚ) ≤
      (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ 220 := by
  have hn : 0 < n := by omega
  have htn : t ≤ n := by omega
  have hsub_le : (Finset.univ.filter (badInternal220 A)).card ≤
      (Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
        44 * t ≤ permTupleHits π A).card := by
    refine Finset.card_le_card fun π hπ => ?_
    have hm := (Finset.mem_filter.mp hπ).2
    change 44 * A.card + 1 ≤ permTupleHits π A at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hch := choose_le_three_mul_div_pow_rat n t ht1 htn
  by_cases h20 : 20 * t ≤ n
  · let u : ℚ := (n : ℚ) / (10 * (t : ℚ))
    have hu : 0 ≤ u := by positivity
    have hm := perm_tuple_hits_markov_le n 220 (44 * t) hn A u hu
    have hcnt : ((Finset.univ.filter (badInternal220 A)).card : ℚ) * u ^ (44 * t) ≤
        (Nat.factorial n : ℚ) ^ 220 * (11 / 10 : ℚ) ^ (220 * t) := by
      have h1u : 1 + u * (A.card : ℚ) / (n : ℚ) = 11 / 10 := by
        have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
        have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
        dsimp only [u]; rw [hA]; field_simp; ring
      rw [h1u, hA] at hm
      have hpow_le : u ^ (44 * t) ≤ (1 + u) ^ (44 * t) :=
        pow_le_pow_left₀ hu (by linarith) _
      have hsub_q : ((Finset.univ.filter (badInternal220 A)).card : ℚ) ≤
          ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
            44 * t ≤ permTupleHits π A).card : ℚ) := by exact_mod_cast hsub_le
      calc ((Finset.univ.filter (badInternal220 A)).card : ℚ) * u ^ (44 * t)
          ≤ ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
              44 * t ≤ permTupleHits π A).card : ℚ) * (1 + u) ^ (44 * t) :=
            mul_le_mul hsub_q hpow_le (by positivity) (by positivity)
        _ ≤ (Nat.factorial n : ℚ) ^ 220 * (11 / 10 : ℚ) ^ (220 * t) := hm
    have hu_ge2 : (2 : ℚ) ≤ u := by
      have ht_pos : (0 : ℚ) < 10 * (t : ℚ) := by positivity
      dsimp only [u]; rw [le_div_iff₀ ht_pos]; exact_mod_cast (by omega : 2 * (10 * t) ≤ n)
    have hratio : 30 * (11 / 10 : ℚ) ^ 220 / u ^ 43 ≤ 1 / 4 := by
      have hpow43 : (2 : ℚ) ^ 43 ≤ u ^ 43 := pow_le_pow_left₀ (by positivity) hu_ge2 43
      have hconst : (12 : ℚ) * 11 ^ 220 ≤ 2 ^ 43 * 10 ^ 219 := by
        exact_mod_cast mgf_internal_small_const
      rw [div_le_iff₀ (by positivity)]
      calc 30 * (11 / 10 : ℚ) ^ 220 = (3 * 11 ^ 220) / (10 : ℚ) ^ 219 := by
            rw [div_pow]; field_simp; ring
        _ ≤ ((1 / 4 : ℚ) * 2 ^ 43 * 10 ^ 219) / (10 : ℚ) ^ 219 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
        _ = 1 / 4 * (2 : ℚ) ^ 43 := by field_simp
        _ ≤ 1 / 4 * u ^ 43 := by gcongr
    have hch30 : (Nat.choose n t : ℚ) ≤ (30 * u) ^ t := by
      have heq : 3 * (n : ℚ) / (t : ℚ) = 30 * u := by dsimp only [u]; ring
      rwa [heq] at hch
    have hu_pos : 0 < u := by positivity
    calc ((Finset.univ.filter (badInternal220 A)).card : ℚ) * (Nat.choose n t : ℚ)
        ≤ ((Finset.univ.filter (badInternal220 A)).card : ℚ) * (30 * u) ^ t :=
          mul_le_mul_of_nonneg_left hch30 (by positivity)
      _ = (((Finset.univ.filter (badInternal220 A)).card : ℚ) * u ^ (44 * t)) *
            ((30 * u) ^ t / u ^ (44 * t)) := by field_simp
      _ ≤ ((Nat.factorial n : ℚ) ^ 220 * (11 / 10 : ℚ) ^ (220 * t)) *
            ((30 * u) ^ t / u ^ (44 * t)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = (30 * (11 / 10 : ℚ) ^ 220 / u ^ 43) ^ t * (Nat.factorial n : ℚ) ^ 220 := by
          have hexp : u ^ (44 * t) = u ^ (43 * t) * u ^ t := by
            rw [← pow_add, show 43 * t + t = 44 * t by omega]
          simp only [div_pow, mul_pow, ← pow_mul]
          rw [hexp]; field_simp
      _ ≤ (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ 220 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio t) (by positivity)
  · let u : ℚ := 1
    have hu : 0 ≤ u := by norm_num
    have hm := perm_tuple_hits_markov_le n 220 (44 * t) hn A u hu
    have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
    have hn20 : (n : ℚ) / (t : ℚ) ≤ 20 := by
      rw [div_le_iff₀ ht_pos]; exact_mod_cast (by omega : n ≤ 20 * t)
    have hch60 : (Nat.choose n t : ℚ) ≤ 60 ^ t := by
      have hbase : 3 * (n : ℚ) / (t : ℚ) ≤ 60 := by rw [mul_div_assoc]; linarith
      exact hch.trans (pow_le_pow_left₀ (by positivity) hbase t)
    have h1u : 1 + u * (A.card : ℚ) / (n : ℚ) ≤ 11 / 10 := by
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      have ht_tenth : (t : ℚ) / (n : ℚ) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]; exact_mod_cast (by omega : t * 10 ≤ 1 * n)
      dsimp only [u]; rw [hA, one_mul]; linarith
    have hcnt : ((Finset.univ.filter (badInternal220 A)).card : ℚ) * (2 : ℚ) ^ (44 * t) ≤
        (Nat.factorial n : ℚ) ^ 220 * (11 / 10 : ℚ) ^ (220 * t) := by
      have hsub_q : ((Finset.univ.filter (badInternal220 A)).card : ℚ) ≤
          ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
            44 * t ≤ permTupleHits π A).card : ℚ) := by exact_mod_cast hsub_le
      have hpow_r : (1 + u * (A.card : ℚ) / (n : ℚ)) ^ (220 * A.card) ≤
          (11 / 10 : ℚ) ^ (220 * t) := by
        rw [hA] at h1u ⊢; exact pow_le_pow_left₀ (by positivity) h1u _
      have h1u_eq : 1 + u = 2 := by dsimp only [u]; norm_num
      rw [h1u_eq] at hm
      calc ((Finset.univ.filter (badInternal220 A)).card : ℚ) * (2 : ℚ) ^ (44 * t)
          ≤ ((Finset.univ.filter fun π : Fin 220 → Equiv.Perm (Fin n) =>
              44 * t ≤ permTupleHits π A).card : ℚ) * (2 : ℚ) ^ (44 * t) :=
            mul_le_mul_of_nonneg_right hsub_q (by positivity)
        _ ≤ (Nat.factorial n : ℚ) ^ 220 * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ (220 * A.card) := hm
        _ ≤ (Nat.factorial n : ℚ) ^ 220 * (11 / 10 : ℚ) ^ (220 * t) :=
            mul_le_mul_of_nonneg_left hpow_r (by positivity)
    have hratio : 60 * (11 / 10 : ℚ) ^ 220 / (2 : ℚ) ^ 44 ≤ 1 / 4 := by
      have hconst : (240 : ℚ) * 11 ^ 220 ≤ 2 ^ 44 * 10 ^ 220 := by
        exact_mod_cast mgf_internal_large_const
      rw [div_le_iff₀ (by positivity), div_pow]
      have h4 : (60 * (11 ^ 220 / 10 ^ 220) : ℚ) * 4 ≤ (2 : ℚ) ^ 44 := by
        rw [div_le_iff₀ (by positivity)] at *; linarith
      linarith
    calc ((Finset.univ.filter (badInternal220 A)).card : ℚ) * (Nat.choose n t : ℚ)
        ≤ ((Finset.univ.filter (badInternal220 A)).card : ℚ) * 60 ^ t :=
          mul_le_mul_of_nonneg_left hch60 (by positivity)
      _ = (((Finset.univ.filter (badInternal220 A)).card : ℚ) * (2 : ℚ) ^ (44 * t)) *
            (60 ^ t / (2 : ℚ) ^ (44 * t)) := by field_simp
      _ ≤ ((Nat.factorial n : ℚ) ^ 220 * (11 / 10 : ℚ) ^ (220 * t)) *
            (60 ^ t / (2 : ℚ) ^ (44 * t)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = (60 * (11 / 10 : ℚ) ^ 220 / (2 : ℚ) ^ 44) ^ t * (Nat.factorial n : ℚ) ^ 220 := by
          simp only [div_pow, mul_pow, ← pow_mul]; ring
      _ ≤ (1 / 4 : ℚ) ^ t * (Nat.factorial n : ℚ) ^ 220 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio t) (by positivity)

/-- **Unconditional Constant-Degree Expander Construction (`exists_const_deg_loopless_expander`):**
For every `n : ℕ` with `20 ≤ n`, there exists a connected loopless multigraph `G : UrqGraph` on `n`
vertices with `G.numE ≤ 220 * n` and `HasTseitinExpanderProp G 440 (1 / 5) (1 / 10)`, obtained
probabilistically over `220` independent permutations without any spectral external black box. -/
theorem exists_const_deg_loopless_expander (n : ℕ) (hn : 20 ≤ n) :
    ∃ G : UrqGraph,
      G.numV = n ∧
      G.numE ≤ 220 * n ∧
      HasTseitinExpanderProp G 440 (1 / 5) (1 / 10) := by
  let bad1 : (Fin 220 → Equiv.Perm (Fin n)) → Prop := fun π =>
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n / 2 ∧
    ∃ A : Finset (Fin n), A.card = t ∧ badCheeger220 A π
  let bad2 : (Fin 220 → Equiv.Perm (Fin n)) → Prop := fun π =>
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n / 10 ∧
    ∃ A : Finset (Fin n), A.card = t ∧ badInternal220 A π
  have h1 : ((Finset.univ.filter bad1).card : ℚ) < (1 / 3 : ℚ) * (Nat.factorial n : ℚ) ^ 220 := by
    refine permTuple_union_bound_of_per_set badCheeger220 (by omega) fun t ht A hA => ?_
    exact per_set_cheeger_bound (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega)
      A (Finset.mem_powersetCard.mp hA).2
  have h2 : ((Finset.univ.filter bad2).card : ℚ) < (1 / 3 : ℚ) * (Nat.factorial n : ℚ) ^ 220 := by
    refine permTuple_union_bound_of_per_set badInternal220 (by omega) fun t ht A hA => ?_
    exact per_set_internal_bound (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega)
      A (Finset.mem_powersetCard.mp hA).2
  obtain ⟨π, hn1, hn2⟩ := exists_permTuple_good n 220 bad1 bad2 h1 h2
  obtain ⟨hV, hE, hdeg, hbd, hint⟩ := urqGraphOfPermTuple_props n 220 π
  refine ⟨urqGraphOfPermTuple n 220 π, hV, hE, hasTseitinExpanderProp_of_bounds (by decide : 0 < 440)
    hdeg (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
  · intro A hA
    change 2 * A.card ≤ n at hA
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp h0
      rw [hAe]; simp
    · have hnbad : ¬ badCheeger220 (A : Finset (Fin n)) π := fun hb =>
        hn1 ⟨A.card, by omega, by omega, (A : Finset (Fin n)), rfl, hb⟩
      have hhits : permTupleHits π (A : Finset (Fin n)) ≤ 132 * A.card := by
        dsimp only [badCheeger220] at hnbad; exact Nat.le_of_lt_succ (Nat.not_le.mp hnbad)
      have hbd_eq := hbd A
      have hbd_ge : 176 * A.card ≤ ((urqGraphOfPermTuple n 220 π).edgeBoundary A).card := by
        rw [hbd_eq]; change 176 * A.card ≤ 2 * (220 * A.card - permTupleHits π (A : Finset (Fin n)))
        omega
      have hbd_r : (176 * (A.card : ℝ)) ≤
          (((urqGraphOfPermTuple n 220 π).edgeBoundary A).card : ℝ) := by exact_mod_cast hbd_ge
      calc ((1 - ((1 / 5 : ℚ) : ℝ)) / 2) * (440 : ℝ) * (A.card : ℝ)
          = 176 * (A.card : ℝ) := by norm_num
        _ ≤ (((urqGraphOfPermTuple n 220 π).edgeBoundary A).card : ℝ) := hbd_r
  · intro A hA
    change (A.card : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) * (n : ℝ) at hA
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp h0
      have hz : (urqInternalEdges (urqGraphOfPermTuple n 220 π) ∅).card = 0 := by
        simp [urqInternalEdges]
      rw [hAe, hz]; simp
    · have h10_le : 10 * A.card ≤ n := by
        have hA_r : (10 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) := by push_cast at hA; linarith
        exact_mod_cast hA_r
      have hnbad : ¬ badInternal220 (A : Finset (Fin n)) π := fun hb =>
        hn2 ⟨A.card, by omega, by omega, (A : Finset (Fin n)), rfl, hb⟩
      have hhits : permTupleHits π (A : Finset (Fin n)) ≤ 44 * A.card := by
        dsimp only [badInternal220] at hnbad; exact Nat.le_of_lt_succ (Nat.not_le.mp hnbad)
      have hint_le : (urqInternalEdges (urqGraphOfPermTuple n 220 π) A).card ≤ 44 * A.card :=
        (hint A).trans hhits
      have hint_r : ((urqInternalEdges (urqGraphOfPermTuple n 220 π) A).card : ℝ) ≤
          44 * (A.card : ℝ) := by exact_mod_cast hint_le
      have hnonneg : (0 : ℝ) ≤ ((440 : ℝ) / 2) * (A.card : ℝ) * ((A.card : ℝ) / (n : ℝ)) := by
        positivity
      calc ((urqInternalEdges (urqGraphOfPermTuple n 220 π) A).card : ℝ) ≤ 44 * (A.card : ℝ) :=
            hint_r
        _ ≤ ((440 : ℝ) / 2) * (A.card : ℝ) *
              ((A.card : ℝ) / (n : ℝ) + ((1 / 5 : ℚ) : ℝ)) := by
            push_cast; linarith

/-! ## Section 2: Main `1-NBP` Lower Bounds, Complete Graph `K_n`, & Errata Regression Suite -/

/-- **Theorem 9 (`glinskih_itsykson_oneNBP_lower_bound`, Glinskih–Itsykson 2017):**
For any `HasTseitinExpanderProp G d α β` (`0 < G.numV`, `0 < d`, `α < 1 / 3`,
`β < (1 - 3 * α) / 2`) and satisfiable vertex charge `σ`, every `WellFormedOneNBP` `N`
computing `evalTseitin G σ` has size at least
`2 ^ ((l / d) * (1 / (α + β) - 2 / (1 - α)))` at the floor depth `l := ⌊β * n⌋ - 1`. -/
theorem glinskih_itsykson_oneNBP_lower_bound {G : UrqGraph} {σ : VertexCharge G.numV}
    {d : ℕ} {α β : ℚ} (hexp : HasTseitinExpanderProp G d α β)
    (hn : 0 < G.numV) (hd : 0 < d) (hα : α < 1 / 3) (hβ : β < (1 - 3 * α) / 2)
    (hsat : ∃ x : Assignment G.numE, evalTseitin G σ x = true)
    {N : OneNBP G.numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x)
    (hl_pos : 1 ≤ Nat.floor ((β : ℝ) * (G.numV : ℝ)) - 1)
    (hl_quarter : Nat.floor ((β : ℝ) * (G.numV : ℝ)) - 1 ≤ G.numV / 4)
    (hl_edges : Nat.floor ((β : ℝ) * (G.numV : ℝ)) - 1 ≤ G.numE) :
    let l := Nat.floor ((β : ℝ) * (G.numV : ℝ)) - 1
    (2 : ℝ) ^ (((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ)))) ≤
      (N.size : ℝ) := by
  let l := Nat.floor ((β : ℝ) * (G.numV : ℝ)) - 1
  have hfl_ge : 2 ≤ Nat.floor ((β : ℝ) * (G.numV : ℝ)) := by omega
  have hlβ : (l : ℝ) + 1 ≤ (β : ℝ) * (G.numV : ℝ) := by
    have hle_nat : l + 1 ≤ Nat.floor ((β : ℝ) * (G.numV : ℝ)) := by dsimp [l]; omega
    have hle_r : ((l + 1 : ℕ) : ℝ) ≤ (Nat.floor ((β : ℝ) * (G.numV : ℝ)) : ℝ) := by
      exact_mod_cast hle_nat
    have hnonneg : 0 ≤ (β : ℝ) * (G.numV : ℝ) := by
      have hβ0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hexp.beta_pos
      positivity
    calc (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.floor ((β : ℝ) * (G.numV : ℝ)) : ℝ) := hle_r
      _ ≤ (β : ℝ) * (G.numV : ℝ) := Nat.floor_le hnonneg
  have hgap : 0 ≤ (1 : ℝ) / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ)) := by
    have hα0 : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hexp.alpha_nonneg
    have hβ0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hexp.beta_pos
    have hα_lt : (α : ℝ) < (1 / 3 : ℚ) := by exact_mod_cast hα
    have hβ_lt : (β : ℝ) < ((1 - 3 * α) / 2 : ℚ) := by exact_mod_cast hβ
    push_cast at hα_lt hβ_lt
    have h1α : 0 < 1 - (α : ℝ) := by linarith
    have hαβ : 0 < (α : ℝ) + (β : ℝ) := by linarith
    rw [sub_nonneg, div_le_div_iff₀ h1α hαβ]
    linarith
  exact general_expander_oneNBP_lb hexp hn hd hsat hwf hev hl_edges hl_quarter hlβ hgap

/-- **Explicit Constant-Degree `2 ^ Ω(n)` and Corollary 18 `2 ^ Ω(|E|)` Lower Bound:**
For every `n ≥ 20`, there exists a connected `440`-bounded-degree loopless graph `G` on `n`
vertices with `G.numE ≤ 220 * n` such that for **every** satisfiable vertex charge `σ`, any
`WellFormedOneNBP` computing `evalTseitin G σ` has size at least `2 ^ (n / 15840)` and
`2 ^ (G.numE / 3484800)`. -/
theorem glinskih_itsykson_explicit_const_deg_oneNBP_lb (n : ℕ) (hn : 20 ≤ n) :
    ∃ G : UrqGraph,
      G.numV = n ∧
      G.numE ≤ 220 * n ∧
      HasTseitinExpanderProp G 440 (1 / 5) (1 / 10) ∧
      ∀ (σ : VertexCharge G.numV),
        (∃ x : Assignment G.numE, evalTseitin G σ x = true) →
        ∀ (N : OneNBP G.numE), WellFormedOneNBP N = true →
          (∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x) →
          (2 : ℝ) ^ ((n : ℝ) / 15840) ≤ (N.size : ℝ) ∧
          2 ^ (n / 15840) ≤ N.size ∧
          2 ^ (G.numE / 3484800) ≤ N.size := by
  obtain ⟨G, hV, hE, hexp⟩ := exists_const_deg_loopless_expander n hn
  refine ⟨G, hV, hE, hexp, fun σ hsat N hwf hev => ?_⟩
  let l : ℕ := n / 10 - 1
  have hl_pos : 1 ≤ l := by dsimp [l]; omega
  have hl_quarter : l ≤ G.numV / 4 := by rw [hV]; dsimp [l]; omega
  have hl_edges : l ≤ G.numE := by
    have hsub := urqNumV_sub_numComponents_le_numE G
    rw [urqNumComponents_eq_one_of_isConnected (by rw [hV]; omega) hexp.conn, hV] at hsub
    dsimp [l]; omega
  have hlβ : (l : ℝ) + 1 ≤ (((1 / 10 : ℚ) : ℝ)) * (G.numV : ℝ) := by
    have h10 : 10 * (l + 1) ≤ n := by dsimp [l]; omega
    have h10_r : (10 : ℝ) * ((l : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h10
    rw [hV]; push_cast; linarith
  have hgap : 0 ≤ (1 : ℝ) / (((1 / 5 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ)) -
      2 / (1 - ((1 / 5 : ℚ) : ℝ)) := by norm_num
  have hgen := general_expander_oneNBP_lb hexp (by rw [hV]; omega) (by decide : 0 < 440)
    hsat hwf hev hl_edges hl_quarter hlβ hgap
  have hn30l : n ≤ 30 * l := by
    by_cases h30 : n < 30
    · have hl1 : l = 1 := by dsimp [l]; omega
      rw [hl1]; omega
    · have hge30 : 30 ≤ n := Nat.not_lt.mp h30
      dsimp [l]; omega
  have hexp_le : (n : ℝ) / 15840 ≤ ((l : ℝ) / (440 : ℝ)) *
      (1 / (((1 / 5 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ)) - 2 / (1 - ((1 / 5 : ℚ) : ℝ))) := by
    have hn30_r : (n : ℝ) ≤ 30 * (l : ℝ) := by exact_mod_cast hn30l
    push_cast; linarith
  have hr_lb : (2 : ℝ) ^ ((n : ℝ) / 15840) ≤ (N.size : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hgen
  have hnat_lb : 2 ^ (n / 15840) ≤ N.size := by
    have hdiv_r : ((n / 15840 : ℕ) : ℝ) ≤ (n : ℝ) / 15840 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self n 15840
    have hrpow : ((2 ^ (n / 15840) : ℕ) : ℝ) ≤ (N.size : ℝ) := by
      calc ((2 ^ (n / 15840) : ℕ) : ℝ) = (2 : ℝ) ^ ((n / 15840 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; norm_cast
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 15840) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_r
        _ ≤ (N.size : ℝ) := hr_lb
    exact_mod_cast hrpow
  have hE_lb : 2 ^ (G.numE / 3484800) ≤ N.size := by
    have hdivE : G.numE / 3484800 ≤ n / 15840 := by
      have h1 : G.numE / 3484800 ≤ (220 * n) / 3484800 := Nat.div_le_div_right hE
      have h2 : (220 * n) / 3484800 = n / 15840 := by
        rw [show (3484800 : ℕ) = 220 * 15840 by decide, Nat.mul_div_mul_left _ _ (by decide)]
      omega
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdivE).trans hnat_lb
  exact ⟨hr_lb, hnat_lb, hE_lb⟩

/-- Unordered pairs `(u, v) : Fin n × Fin n` with `u < v` forming the edge set of `K_n`. -/
def completeEdgePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The complete simple graph `K_n` as a loopless `UrqGraph`. -/
noncomputable def completeUrqGraph (n : ℕ) : UrqGraph where
  numV := n
  numE := (completeEdgePairs n).card
  endpoints e := ((Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs n))).symm e).1
  no_loop e := by
    have hp := ((Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs n))).symm e).2
    exact ne_of_lt (Finset.mem_filter.mp hp).2

/-- Connectivity of `K_n` for `0 < n` (`IsConnected`). -/
theorem completeUrqGraph_isConnected (n : ℕ) : (completeUrqGraph n).IsConnected := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact ⟨.nil u⟩
  · let eqP := Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs n))
    rcases lt_trichotomy u v with hlt | heq | hgt
    · have hp : (u, v) ∈ completeEdgePairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      let e := eqP ⟨(u, v), hp⟩
      have hend : (completeUrqGraph n).endpoints e = (u, v) := by
        dsimp [completeUrqGraph, e]; rw [Equiv.symm_apply_apply]
      exact ⟨EdgeWalk.cons e (by rw [hend]; exact Or.inl ⟨rfl, rfl⟩) (.nil v)⟩
    · exact absurd heq huv
    · have hp : (v, u) ∈ completeEdgePairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      let e := eqP ⟨(v, u), hp⟩
      have hend : (completeUrqGraph n).endpoints e = (v, u) := by
        dsimp [completeUrqGraph, e]; rw [Equiv.symm_apply_apply]
      exact ⟨(EdgeWalk.cons e (by rw [hend]; exact Or.inl ⟨rfl, rfl⟩) (.nil u)).reverse⟩

private lemma completeUrqGraph_endpoints_mk {n : ℕ} {p : Fin n × Fin n}
    (hp : p ∈ completeEdgePairs n) :
    (completeUrqGraph n).endpoints
      ((Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs n))) ⟨p, hp⟩) = p := by
  dsimp only [completeUrqGraph]
  rw [Equiv.symm_apply_apply]

private noncomputable def edgeToComplete {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (e : Fin G.numE) : Fin (completeUrqGraph n).numE :=
  let eqP := Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs n))
  let p := G.endpoints e
  let u := Fin.cast hV p.1
  let v := Fin.cast hV p.2
  if hlt : u < v then
    eqP ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  else
    eqP ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (not_lt.mp hlt) (fun h => G.no_loop e (Fin.ext (by
        have hv : v.val = u.val := congrArg Fin.val h
        exact hv.symm)))⟩⟩

private lemma completeUrqGraph_endpoints_edgeToComplete {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (e : Fin G.numE) :
    (completeUrqGraph n).endpoints (edgeToComplete hV e) =
      if Fin.cast hV (G.endpoints e).1 < Fin.cast hV (G.endpoints e).2 then
        (Fin.cast hV (G.endpoints e).1, Fin.cast hV (G.endpoints e).2)
      else
        (Fin.cast hV (G.endpoints e).2, Fin.cast hV (G.endpoints e).1) := by
  by_cases hlt : Fin.cast hV (G.endpoints e).1 < Fin.cast hV (G.endpoints e).2
  · simp only [edgeToComplete, hlt, ↓reduceDIte, ↓reduceIte]
    dsimp only [completeUrqGraph]; rw [Equiv.symm_apply_apply]
  · simp only [edgeToComplete, hlt, ↓reduceDIte, ↓reduceIte]
    dsimp only [completeUrqGraph]; rw [Equiv.symm_apply_apply]

private lemma fin_cast_eq_iff {m n : ℕ} (h : m = n) (a b : Fin m) :
    Fin.cast h a = Fin.cast h b ↔ a = b := by
  subst h; simp

private lemma edgeToComplete_incident {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (e : Fin G.numE) (w : Fin G.numV) :
    (completeUrqGraph n).incident (Fin.cast hV w) (edgeToComplete hV e) ↔ G.incident w e := by
  dsimp only [UrqGraph.incident]
  rw [completeUrqGraph_endpoints_edgeToComplete]
  split_ifs
  · exact ⟨fun h => h.elim (fun h1 => Or.inl ((fin_cast_eq_iff hV _ _).mp h1))
        (fun h2 => Or.inr ((fin_cast_eq_iff hV _ _).mp h2)),
      fun h => h.elim (fun h1 => Or.inl ((fin_cast_eq_iff hV _ _).mpr h1))
        (fun h2 => Or.inr ((fin_cast_eq_iff hV _ _).mpr h2))⟩
  · exact ⟨fun h => h.elim (fun h1 => Or.inr ((fin_cast_eq_iff hV _ _).mp h1))
        (fun h2 => Or.inl ((fin_cast_eq_iff hV _ _).mp h2)),
      fun h => h.elim (fun h1 => Or.inr ((fin_cast_eq_iff hV _ _).mpr h1))
        (fun h2 => Or.inl ((fin_cast_eq_iff hV _ _).mpr h2))⟩

private noncomputable def edgeBucket {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (eK : Fin (completeUrqGraph n).numE) : List (Fin G.numE) :=
  (List.finRange G.numE).filter fun e => decide (edgeToComplete hV e = eK)

private lemma edgeBucket_nodup {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (eK : Fin (completeUrqGraph n).numE) : (edgeBucket hV eK).Nodup :=
  (List.nodup_finRange G.numE).filter _

private lemma edgeBucket_length_le {n : ℕ} {G : UrqGraph} (hV : G.numV = n) {d : ℕ}
    (hdeg : G.IsBoundedDeg d) (eK : Fin (completeUrqGraph n).numE) :
    (edgeBucket hV eK).length ≤ d := by
  let u : Fin G.numV := Fin.cast hV.symm ((completeUrqGraph n).endpoints eK).1
  have hsub : (edgeBucket hV eK).toFinset ⊆ G.incEdges u := by
    intro e he
    have he' : edgeToComplete hV e = eK := by
      simpa [edgeBucket, List.mem_filter, List.mem_finRange] using he
    rw [UrqGraph.mem_incEdges]
    change G.incident u e
    rw [← edgeToComplete_incident hV e u, he']
    exact Or.inl (Fin.ext rfl)
  rw [← List.toFinset_card_of_nodup (edgeBucket_nodup hV eK)]
  exact (Finset.card_le_card hsub).trans (hdeg u)

private noncomputable def collapsedAssign {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (y : Assignment G.numE) : Assignment (completeUrqGraph n).numE :=
  fun eK => boolXorList y (edgeBucket hV eK)

private lemma evalTseitin_collapsedAssign {n : ℕ} {G : UrqGraph} (hV : G.numV = n)
    (σK : VertexCharge n) (y : Assignment G.numE) :
    evalTseitin (completeUrqGraph n) σK (collapsedAssign hV y) =
      evalTseitin G (fun w => σK (Fin.cast hV w)) y := by
  have hv : ∀ w : Fin G.numV,
      vertexParity (completeUrqGraph n) (assignToEdgeAssign (collapsedAssign hV y)) (Fin.cast hV w) =
        vertexParity G (assignToEdgeAssign y) w := by
    intro w
    dsimp only [vertexParity, assignToEdgeAssign, collapsedAssign]
    have heach : ∀ eK : Fin (completeUrqGraph n).numE,
        boolToZMod2 (boolXorList y (edgeBucket hV eK)) =
          ∑ e ∈ (edgeBucket hV eK).toFinset, boolToZMod2 (y e) := by
      intro eK
      have hgen : ∀ es : List (Fin G.numE), es.Nodup →
          boolToZMod2 (boolXorList y es) = ∑ e ∈ es.toFinset, boolToZMod2 (y e) := by
        intro es hnd
        induction es with
        | nil => simp [boolXorList, boolToZMod2]
        | cons e es ih =>
          obtain ⟨hnin, hes⟩ := List.nodup_cons.mp hnd
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnin)]
          simp only [boolXorList]
          rw [← ih hes]
          cases y e <;> cases boolXorList y es <;> decide
      exact hgen _ (edgeBucket_nodup hV eK)
    have hK_eq : ∑ eK ∈ (completeUrqGraph n).incEdges (Fin.cast hV w),
          boolToZMod2 (boolXorList y (edgeBucket hV eK)) =
        ∑ eK ∈ (completeUrqGraph n).incEdges (Fin.cast hV w),
          ∑ e ∈ (edgeBucket hV eK).toFinset, boolToZMod2 (y e) :=
      Finset.sum_congr rfl fun eK _ => heach eK
    rw [hK_eq, ← Finset.sum_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, UrqGraph.mem_incEdges, List.mem_toFinset, edgeBucket,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨eK, heK, rfl⟩; exact (edgeToComplete_incident hV e w).mp heK
      · intro hw; exact ⟨edgeToComplete hV e, (edgeToComplete_incident hV e w).mpr hw, rfl⟩
    · intro eK₁ _ eK₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [List.mem_toFinset, edgeBucket, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at he1 he2
      exact hne (he1.symm.trans he2)
  apply Bool.eq_iff_iff.mpr
  have h1 := evalTseitin_eq_true_iff (completeUrqGraph n) σK (collapsedAssign hV y)
  have h2 := evalTseitin_eq_true_iff G (fun w => σK (Fin.cast hV w)) y
  rw [h1, h2]
  constructor
  · intro h w
    have := h (Fin.cast hV w)
    rw [hv w] at this
    exact this
  · intro h u
    have hu1 : (Fin.cast hV (Fin.cast hV.symm (u : Fin n)) : Fin (completeUrqGraph n).numV) = u :=
      Fin.ext rfl
    have hu2 : Fin.cast hV (Fin.cast hV.symm (u : Fin n)) = (u : Fin n) := Fin.ext rfl
    calc vertexParity (completeUrqGraph n) (assignToEdgeAssign (collapsedAssign hV y)) u
        = vertexParity (completeUrqGraph n) (assignToEdgeAssign (collapsedAssign hV y))
            (Fin.cast hV (Fin.cast hV.symm (u : Fin n))) :=
            congrArg (vertexParity (completeUrqGraph n) (assignToEdgeAssign (collapsedAssign hV y)))
              hu1.symm
      _ = vertexParity G (assignToEdgeAssign y) (Fin.cast hV.symm (u : Fin n)) :=
            hv (Fin.cast hV.symm (u : Fin n))
      _ = σK (Fin.cast hV (Fin.cast hV.symm (u : Fin n))) := h (Fin.cast hV.symm (u : Fin n))
      _ = σK u := congrArg σK hu2

private def slotBlockLen : ℕ := 880

private def buildParityPairs {m : ℕ} (offF offT : ℕ) :
    List (Fin m) → List (OneNBPNode m) → List (OneNBPNode m) × ℕ × ℕ
  | [], prev => (prev, offF, offT)
  | e :: rest, prev =>
      let (cur, rF, rT) := buildParityPairs offF offT rest prev
      let base := cur.length
      (cur ++ [.branch e rF rT, .branch e rT rF], base, base + 1)

private def padToSlot {m : ℕ} (base len target : ℕ) (prev : List (OneNBPNode m)) :
    List (OneNBPNode m) :=
  prev ++ List.replicate (target - len) (.orNode (base + len - 1) (base + len - 1))

private def parityGadgetSlot {m : ℕ} (offF offT : ℕ) (vs : List (Fin m))
    (prev : List (OneNBPNode m)) : List (OneNBPNode m) :=
  let base := prev.length
  match vs with
  | [] =>
      let cur := prev ++ [.orNode offF offF]
      padToSlot base 1 slotBlockLen cur
  | e :: rest =>
      let (cur, rF, rT) := buildParityPairs offF offT rest prev
      let cur2 := cur ++ [.branch e rF rT]
      let used := cur2.length - base
      padToSlot base used slotBlockLen cur2

private noncomputable def expandOneNBPStep {mK mG : ℕ} (bucket : Fin mK → List (Fin mG))
    (prev : List (OneNBPNode mG)) : OneNBPNode mK → List (OneNBPNode mG)
  | .falseSink => prev ++ List.replicate slotBlockLen .falseSink
  | .trueSink => prev ++ List.replicate slotBlockLen .trueSink
  | .orNode iL iR =>
      let oL := (iL + 1) * slotBlockLen - 1
      let oR := (iR + 1) * slotBlockLen - 1
      let base := prev.length
      let cur := prev ++ [.orNode oL oR]
      padToSlot base 1 slotBlockLen cur
  | .branch eK lo hi =>
      let oL := (lo + 1) * slotBlockLen - 1
      let oH := (hi + 1) * slotBlockLen - 1
      parityGadgetSlot oL oH (bucket eK) prev

private noncomputable def expandOneNBP {mK mG : ℕ} (bucket : Fin mK → List (Fin mG))
    (N : OneNBP mK) : OneNBP mG :=
  { nodes := N.nodes.foldl (expandOneNBPStep bucket) []
    root := (N.root + 1) * slotBlockLen - 1 }

private lemma padToSlot_length {m : ℕ} (base len target : ℕ) (hlen : len ≤ target)
    (prev : List (OneNBPNode m)) (hprev : prev.length = base + len) :
    (padToSlot base len target prev).length = base + target := by
  dsimp [padToSlot]; rw [List.length_append, List.length_replicate, hprev]; omega

private lemma oneNBPQueriedRun_append_l {m : ℕ} :
    ∀ (xs ys : List (OneNBPNode m)) (prev : List (List (Fin m))),
      oneNBPQueriedRun prev (xs ++ ys) = oneNBPQueriedRun (oneNBPQueriedRun prev xs) ys
  | [], _, _ => rfl
  | _ :: xs, ys, _ => oneNBPQueriedRun_append_l xs ys _

private lemma oneNBPQueriedRun_length_l {m : ℕ} :
    ∀ (xs : List (OneNBPNode m)) (prev : List (List (Fin m))),
      (oneNBPQueriedRun prev xs).length = prev.length + xs.length
  | [], prev => (Nat.add_zero _).symm
  | x :: xs, prev => by
      simp only [oneNBPQueriedRun, List.length_cons]
      rw [oneNBPQueriedRun_length_l xs _, List.length_append, List.length_singleton]
      omega

private lemma oneNBPQueriedRun_getElem?_prefix_l {m : ℕ} :
    ∀ (xs : List (OneNBPNode m)) (prev : List (List (Fin m))) {i : ℕ},
      i < prev.length → getElem? (oneNBPQueriedRun prev xs) i = prev[i]?
  | [], _, _, _ => rfl
  | x :: xs, prev, i, hi => by
      have hi' : i < (prev ++ [oneNBPNodeVars prev x]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [oneNBPQueriedRun]
      rw [oneNBPQueriedRun_getElem?_prefix_l xs _ hi', List.getElem?_append_left hi]

private lemma oneNBPQueriedRun_getD_snoc {m : ℕ} (xs : List (OneNBPNode m)) (nd : OneNBPNode m) :
    (oneNBPQueriedRun [] (xs ++ [nd])).getD xs.length [] =
      oneNBPNodeVars (oneNBPQueriedRun [] xs) nd := by
  rw [oneNBPQueriedRun_append_l]
  change (oneNBPQueriedRun (oneNBPQueriedRun [] xs ++ [oneNBPNodeVars (oneNBPQueriedRun [] xs) nd])
    []).getD xs.length [] = _
  have hlen : (oneNBPQueriedRun [] xs).length = xs.length := by
    rw [oneNBPQueriedRun_length_l, List.length_nil, Nat.zero_add]
  simp only [oneNBPQueriedRun, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private lemma oneNBPQueriedRun_getD_prefix_l {m : ℕ} (xs ys : List (OneNBPNode m)) {i : ℕ}
    (hi : i < xs.length) :
    (oneNBPQueriedRun [] (xs ++ ys)).getD i [] = (oneNBPQueriedRun [] xs).getD i [] := by
  rw [oneNBPQueriedRun_append_l]
  have hlen : i < (oneNBPQueriedRun [] xs).length := by
    rw [oneNBPQueriedRun_length_l, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [oneNBPQueriedRun_getElem?_prefix_l ys _ hlen]

private lemma evalOneNBPNodes_append_l {m : ℕ} (x : Assignment m)
    (xs ys : List (OneNBPNode m)) (acc : List Bool) :
    evalOneNBPNodes x (xs ++ ys) acc = evalOneNBPNodes x ys (evalOneNBPNodes x xs acc) :=
  List.foldl_append

private lemma evalOneNBPNodes_length_l {m : ℕ} (x : Assignment m) :
    ∀ (xs : List (OneNBPNode m)) (acc : List Bool),
      (evalOneNBPNodes x xs acc).length = acc.length + xs.length
  | [], acc => (Nat.add_zero _).symm
  | nd :: xs, acc => by
      simp only [evalOneNBPNodes, List.foldl_cons]
      rw [show xs.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) (acc ++ [nd.evalStep x acc]) =
          evalOneNBPNodes x xs (acc ++ [nd.evalStep x acc]) from rfl]
      rw [evalOneNBPNodes_length_l x xs _, List.length_append, List.length_singleton, List.length_cons]
      omega

private lemma evalOneNBPNodes_getElem?_prefix_l {m : ℕ} (x : Assignment m) :
    ∀ (xs : List (OneNBPNode m)) (acc : List Bool) {i : ℕ},
      i < acc.length → getElem? (evalOneNBPNodes x xs acc) i = acc[i]?
  | [], _, _, _ => rfl
  | nd :: xs, acc, i, hi => by
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalOneNBPNodes, List.foldl_cons]
      rw [show xs.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) (acc ++ [nd.evalStep x acc]) =
          evalOneNBPNodes x xs (acc ++ [nd.evalStep x acc]) from rfl]
      rw [evalOneNBPNodes_getElem?_prefix_l x xs _ hi', List.getElem?_append_left hi]

private lemma evalOneNBPNodes_getD_snoc {m : ℕ} (x : Assignment m)
    (xs : List (OneNBPNode m)) (nd : OneNBPNode m) :
    (evalOneNBPNodes x (xs ++ [nd]) []).getD xs.length false =
      nd.evalStep x (evalOneNBPNodes x xs []) := by
  rw [evalOneNBPNodes_append_l]
  change (evalOneNBPNodes x xs [] ++ [nd.evalStep x (evalOneNBPNodes x xs [])]).getD xs.length false = _
  have hlen : (evalOneNBPNodes x xs []).length = xs.length := by
    rw [evalOneNBPNodes_length_l, List.length_nil, Nat.zero_add]
  simp [List.getD_eq_getElem?_getD, hlen]

private lemma evalOneNBPNodes_getD_prefix_l {m : ℕ} (x : Assignment m)
    (xs ys : List (OneNBPNode m)) {i : ℕ} (hi : i < xs.length) :
    (evalOneNBPNodes x (xs ++ ys) []).getD i false = (evalOneNBPNodes x xs []).getD i false := by
  rw [evalOneNBPNodes_append_l]
  have hlen : i < (evalOneNBPNodes x xs []).length := by
    rw [evalOneNBPNodes_length_l, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [evalOneNBPNodes_getElem?_prefix_l x ys _ hlen]

private lemma list_getD_append_right_single {α : Type*} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private lemma buildParityPairs_spec {m : ℕ} (offF offT : ℕ) :
    ∀ (vs : List (Fin m)) (prev : List (OneNBPNode m)),
      vs.Nodup →
      offF < prev.length → offT < prev.length →
      (∀ v ∈ vs,
        v ∉ (oneNBPQueriedRun [] prev).getD offF [] ∧
        v ∉ (oneNBPQueriedRun [] prev).getD offT []) →
      let res := buildParityPairs offF offT vs prev
      ∃ suf : List (OneNBPNode m),
        res.1 = prev ++ suf ∧
        suf.length = 2 * vs.length ∧
        res.2.1 < res.1.length ∧
        res.2.2 < res.1.length ∧
        (∀ w, w ∈ (oneNBPQueriedRun [] res.1).getD res.2.1 [] →
          w ∈ vs ∨ w ∈ (oneNBPQueriedRun [] prev).getD offF [] ∨
            w ∈ (oneNBPQueriedRun [] prev).getD offT []) ∧
        (∀ w, w ∈ (oneNBPQueriedRun [] res.1).getD res.2.2 [] →
          w ∈ vs ∨ w ∈ (oneNBPQueriedRun [] prev).getD offF [] ∨
            w ∈ (oneNBPQueriedRun [] prev).getD offT []) ∧
        (∀ x : Assignment m,
          (evalOneNBPNodes x res.1 []).getD res.2.1 false =
            (if boolXorList x vs then (evalOneNBPNodes x prev []).getD offT false
             else (evalOneNBPNodes x prev []).getD offF false) ∧
          (evalOneNBPNodes x res.1 []).getD res.2.2 false =
            (if boolXorList x vs then (evalOneNBPNodes x prev []).getD offF false
             else (evalOneNBPNodes x prev []).getD offT false)) ∧
        (∀ idx, prev.length ≤ idx → idx < res.1.length →
          match res.1.getD idx .falseSink with
          | .falseSink => True
          | .trueSink => True
          | .orNode iL iR => iL < idx ∧ iR < idx
          | .branch v lo hi =>
              lo < idx ∧ hi < idx ∧
              v ∉ (oneNBPQueriedRun [] res.1).getD lo [] ∧
              v ∉ (oneNBPQueriedRun [] res.1).getD hi [])
  | [], prev, _, hF, hT, _ => by
      dsimp only [buildParityPairs]
      refine ⟨[], by simp, rfl, hF, hT,
        fun _ hw => Or.inr (Or.inl hw), fun _ hw => Or.inr (Or.inr hw),
        fun _ => ⟨by simp [boolXorList], by simp [boolXorList]⟩,
        fun idx hge hlt => by omega⟩
  | e :: rest, prev, hnd, hF, hT, hdisj => by
      obtain ⟨henin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hdisj_rest : ∀ v ∈ rest,
          v ∉ (oneNBPQueriedRun [] prev).getD offF [] ∧
          v ∉ (oneNBPQueriedRun [] prev).getD offT [] :=
        fun v hv => hdisj v (List.mem_cons_of_mem _ hv)
      obtain ⟨suf0, hcur_eq, hsuf0_len, hrF_lt, hrT_lt, hvarsF, hvarsT, heval0, hwf0⟩ :=
        buildParityPairs_spec offF offT rest prev hrest_nd hF hT hdisj_rest
      rcases hp : buildParityPairs offF offT rest prev with ⟨cur, rF, rT⟩
      rw [hp] at hcur_eq hrF_lt hrT_lt hvarsF hvarsT heval0 hwf0
      dsimp only at hcur_eq hrF_lt hrT_lt hvarsF hvarsT heval0 hwf0
      dsimp only
      rw [buildParityPairs, hp]
      dsimp only
      have hedisj := hdisj e List.mem_cons_self
      have he_rF : e ∉ (oneNBPQueriedRun [] cur).getD rF [] := fun h =>
        (hvarsF e h).elim henin fun h' => h'.elim hedisj.1 hedisj.2
      have he_rT : e ∉ (oneNBPQueriedRun [] cur).getD rT [] := fun h =>
        (hvarsT e h).elim henin fun h' => h'.elim hedisj.1 hedisj.2
      set nd1 := OneNBPNode.branch e rF rT
      set nd2 := OneNBPNode.branch e rT rF
      set resNodes := cur ++ [nd1, nd2]
      have hres_split : resNodes = (cur ++ [nd1]) ++ [nd2] := by simp [resNodes]
      have hlen_res : resNodes.length = cur.length + 2 := by simp [resNodes]
      have hvars1 : ∀ w, w ∈ (oneNBPQueriedRun [] resNodes).getD cur.length [] →
          w ∈ e :: rest ∨ w ∈ (oneNBPQueriedRun [] prev).getD offF [] ∨
            w ∈ (oneNBPQueriedRun [] prev).getD offT [] := by
        intro w hw
        rw [hres_split, oneNBPQueriedRun_getD_prefix_l _ _ (by simp),
          oneNBPQueriedRun_getD_snoc] at hw
        dsimp [nd1, oneNBPNodeVars] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl List.mem_cons_self
        · rcases List.mem_append.mp hw' with hwF | hwT
          · rcases hvarsF w hwF with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2
          · rcases hvarsT w hwT with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2
      have hvars2 : ∀ w, w ∈ (oneNBPQueriedRun [] resNodes).getD (cur.length + 1) [] →
          w ∈ e :: rest ∨ w ∈ (oneNBPQueriedRun [] prev).getD offF [] ∨
            w ∈ (oneNBPQueriedRun [] prev).getD offT [] := by
        intro w hw
        have hlen1 : (cur ++ [nd1]).length = cur.length + 1 := by simp
        rw [hres_split, ← hlen1, oneNBPQueriedRun_getD_snoc] at hw
        dsimp [nd2, oneNBPNodeVars] at hw
        rw [oneNBPQueriedRun_getD_prefix_l _ _ hrT_lt,
          oneNBPQueriedRun_getD_prefix_l _ _ hrF_lt] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl List.mem_cons_self
        · rcases List.mem_append.mp hw' with hwT | hwF
          · rcases hvarsT w hwT with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2
          · rcases hvarsF w hwF with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2
      have hlen21 : cur.length < (cur ++ [nd1, nd2]).length := by simp
      have hlen22 : cur.length + 1 < (cur ++ [nd1, nd2]).length := by simp
      refine ⟨suf0 ++ [nd1, nd2], by rw [← List.append_assoc, ← hcur_eq],
        by simp [hsuf0_len]; omega, hlen21, hlen22,
        hvars1, hvars2, fun x => ?_, fun idx hge hlt => ?_⟩
      · have h1 : (evalOneNBPNodes x resNodes []).getD cur.length false =
            nd1.evalStep x (evalOneNBPNodes x cur []) := by
          rw [hres_split, evalOneNBPNodes_getD_prefix_l x _ _ (by simp), evalOneNBPNodes_getD_snoc]
        have h2 : (evalOneNBPNodes x resNodes []).getD (cur.length + 1) false =
            nd2.evalStep x (evalOneNBPNodes x (cur ++ [nd1]) []) := by
          have hlen1 : (cur ++ [nd1]).length = cur.length + 1 := by simp
          rw [hres_split, ← hlen1, evalOneNBPNodes_getD_snoc]
        have hrF_eq : (evalOneNBPNodes x (cur ++ [nd1]) []).getD rF false =
            (evalOneNBPNodes x cur []).getD rF false :=
          evalOneNBPNodes_getD_prefix_l x cur [nd1] hrF_lt
        have hrT_eq : (evalOneNBPNodes x (cur ++ [nd1]) []).getD rT false =
            (evalOneNBPNodes x cur []).getD rT false :=
          evalOneNBPNodes_getD_prefix_l x cur [nd1] hrT_lt
        obtain ⟨hevF, hevT⟩ := heval0 x
        dsimp [nd1, nd2, OneNBPNode.evalStep] at h1 h2
        rw [hrF_eq, hrT_eq] at h2
        rw [h1, h2, hevF, hevT]
        simp only [boolXorList]
        by_cases hxe : x e <;> by_cases hxr : boolXorList x rest <;> simp [hxe, hxr]
      · have heq_suf : resNodes = cur ++ [nd1, nd2] := rfl
        by_cases hidx_cur : idx < cur.length
        · have hget : resNodes.getD idx .falseSink = cur.getD idx .falseSink := by
            simp only [resNodes, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_cur]
          rw [hget]
          have hsub := hwf0 idx hge hidx_cur
          rcases hnd_i : cur.getD idx .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨iL, iR⟩
          · trivial
          · trivial
          · rw [hnd_i] at hsub
            obtain ⟨hlo, hhi, hmlo, hmhi⟩ := hsub
            dsimp only
            rw [heq_suf, oneNBPQueriedRun_getD_prefix_l _ _ (by omega : lo < cur.length),
              oneNBPQueriedRun_getD_prefix_l _ _ (by omega : hi < cur.length)]
            exact ⟨hlo, hhi, hmlo, hmhi⟩
          · rw [hnd_i] at hsub; exact hsub
        · have hidx_eq : idx = cur.length ∨ idx = cur.length + 1 := by omega
          rcases hidx_eq with rfl | rfl
          · have hget : resNodes.getD cur.length .falseSink = nd1 := by
              rw [hres_split, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            dsimp [nd1]
            rw [heq_suf, oneNBPQueriedRun_getD_prefix_l _ _ hrF_lt,
              oneNBPQueriedRun_getD_prefix_l _ _ hrT_lt]
            exact ⟨hrF_lt, hrT_lt, he_rF, he_rT⟩
          · have hget : resNodes.getD (cur.length + 1) .falseSink = nd2 := by
              have hlen1 : (cur ++ [nd1]).length = cur.length + 1 := by simp
              rw [hres_split, ← hlen1]; exact list_getD_append_right_single _ nd2 .falseSink
            rw [hget]
            dsimp [nd2]
            rw [heq_suf, oneNBPQueriedRun_getD_prefix_l _ _ hrT_lt,
              oneNBPQueriedRun_getD_prefix_l _ _ hrF_lt]
            exact ⟨by omega, by omega, he_rT, he_rF⟩

private lemma padToSlot_spec {m : ℕ} (base len target : ℕ) (hlen1 : 1 ≤ len) (hlenT : len ≤ target)
    (cur : List (OneNBPNode m)) (hcur : cur.length = base + len) :
    let res := padToSlot base len target cur
    res.take cur.length = cur ∧
    res.length = base + target ∧
    (∀ w, w ∈ (oneNBPQueriedRun [] res).getD (base + target - 1) [] →
      w ∈ (oneNBPQueriedRun [] cur).getD (base + len - 1) []) ∧
    (∀ x : Assignment m,
      (evalOneNBPNodes x res []).getD (base + target - 1) false =
        (evalOneNBPNodes x cur []).getD (base + len - 1) false) ∧
    (∀ idx, cur.length ≤ idx → idx < res.length →
      ∃ iL iR, res.getD idx .falseSink = .orNode iL iR ∧ iL < idx ∧ iR < idx) := by
  let lastIdx := base + len - 1
  have hlast_lt : lastIdx < cur.length := by dsimp [lastIdx]; omega
  suffices hgen : ∀ k : ℕ,
      let res := cur ++ List.replicate k (.orNode lastIdx lastIdx)
      res.take cur.length = cur ∧
      res.length = cur.length + k ∧
      (∀ w, w ∈ (oneNBPQueriedRun [] res).getD (cur.length + k - 1) [] →
        w ∈ (oneNBPQueriedRun [] cur).getD lastIdx []) ∧
      (∀ x : Assignment m,
        (evalOneNBPNodes x res []).getD (cur.length + k - 1) false =
          (evalOneNBPNodes x cur []).getD lastIdx false) ∧
      (∀ idx, cur.length ≤ idx → idx < res.length →
        ∃ iL iR, res.getD idx .falseSink = .orNode iL iR ∧ iL < idx ∧ iR < idx) by
    have h := hgen (target - len)
    have hlen_eq : cur.length + (target - len) = base + target := by omega
    dsimp only at h ⊢
    dsimp only [padToSlot]
    rw [hlen_eq] at h
    exact h
  intro k
  induction k with
  | zero =>
      refine ⟨by simp, by simp, fun _ hw => by simpa [lastIdx, hcur] using hw,
        fun _ => by simp [lastIdx, hcur], fun idx h1 h2 => by simp at h2; omega⟩
  | succ k ih =>
      obtain ⟨ih_take, ih_len, ih_vars, ih_ev, ih_wf⟩ := ih
      let res0 := cur ++ List.replicate k (.orNode lastIdx lastIdx)
      let res1 := res0 ++ [.orNode lastIdx lastIdx]
      have hres_eq : cur ++ List.replicate (k + 1) (.orNode lastIdx lastIdx) = res1 := by
        rw [List.replicate_succ', ← List.append_assoc]
      rw [hres_eq]
      have hlen0 : res0.length = cur.length + k := ih_len
      have hlast0 : lastIdx < res0.length := by omega
      refine ⟨?_, by simp [res1, hlen0]; omega, ?_, ?_, ?_⟩
      · rw [List.take_append_of_le_length (by omega : cur.length ≤ res0.length)]; exact ih_take
      · intro w hw
        have hpos : cur.length + (k + 1) - 1 = res0.length := by omega
        rw [hpos, oneNBPQueriedRun_getD_snoc] at hw
        dsimp [oneNBPNodeVars] at hw
        rw [oneNBPQueriedRun_getD_prefix_l cur _ hlast_lt] at hw
        rcases List.mem_append.mp hw with hw' | hw' <;>
          [exact hw'; exact hw']
      · intro x
        have hpos : cur.length + (k + 1) - 1 = res0.length := by omega
        rw [hpos, evalOneNBPNodes_getD_snoc]
        dsimp [OneNBPNode.evalStep]
        rw [evalOneNBPNodes_getD_prefix_l x cur _ hlast_lt, Bool.or_self]
      · intro idx hge hlt
        rw [List.length_append, List.length_singleton] at hlt
        by_cases hlast : idx < res0.length
        · have hget : res1.getD idx .falseSink = res0.getD idx .falseSink := by
            simp only [res1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlast]
          rw [hget]; exact ih_wf idx hge hlast
        · have heq : idx = res0.length := by omega
          subst heq
          refine ⟨lastIdx, lastIdx, list_getD_append_right_single res0 _ .falseSink,
            hlast0, hlast0⟩

private def WellFormedNodeAt {m : ℕ} (nodes : List (OneNBPNode m)) (j : ℕ) : Prop :=
  match nodes.getD j .falseSink with
  | .falseSink => True | .trueSink => True
  | .branch v lo hi => lo < j ∧ hi < j ∧
      v ∉ (oneNBPQueriedRun [] nodes).getD lo [] ∧
      v ∉ (oneNBPQueriedRun [] nodes).getD hi []
  | .orNode iL iR => iL < j ∧ iR < j

private def WellFormedNodePrefix {m : ℕ} (nodes : List (OneNBPNode m)) : Prop :=
  ∀ j < nodes.length, WellFormedNodeAt nodes j

private lemma wellFormedOneNBP_iff_prefix {m : ℕ} {N : OneNBP m} :
    WellFormedOneNBP N = true ↔ N.root < N.nodes.length ∧ WellFormedNodePrefix N.nodes :=
  wellFormedOneNBP_iff

private lemma slotState_step_wf_prev {m : ℕ} (xs suf : List (OneNBPNode m))
    (hwf_xs : WellFormedNodePrefix xs)
    {j : ℕ} (hj : j < xs.length) :
    WellFormedNodeAt (xs ++ suf) j := by
  have hget : (xs ++ suf).getD j .falseSink = xs.getD j .falseSink := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have h := hwf_xs j hj
  dsimp only [WellFormedNodeAt] at h ⊢
  rw [hget]
  rcases hnd : xs.getD j .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨iL, iR⟩
  · trivial
  · trivial
  · rw [hnd] at h; obtain ⟨hlo, hhi, h1, h2⟩ := h
    dsimp only
    rw [oneNBPQueriedRun_getD_prefix_l xs suf (by omega),
      oneNBPQueriedRun_getD_prefix_l xs suf (by omega)]
    exact ⟨hlo, hhi, h1, h2⟩
  · rw [hnd] at h; exact h

private lemma oneNBPQueriedRun_getD_step_l {m : ℕ} (nodes : List (OneNBPNode m))
    {i : ℕ} (hi : i < nodes.length) :
    (oneNBPQueriedRun [] nodes).getD i [] =
      oneNBPNodeVars (oneNBPQueriedRun [] (nodes.take i)) (nodes.getD i .falseSink) ∧
    (∀ j, j < i → (oneNBPQueriedRun [] (nodes.take i)).getD j [] =
      (oneNBPQueriedRun [] nodes).getD j []) := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (nodes.take i).length = i := List.length_take_of_le hi.le
  refine ⟨?_, fun j hj => ?_⟩
  · conv_lhs => rw [hsplit]
    have hpref := oneNBPQueriedRun_getD_prefix_l (nodes.take i ++ [nodes.getD i .falseSink])
      (nodes.drop (i + 1)) (i := i) (by simp [htake_len])
    have hassoc : nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) =
        (nodes.take i ++ [nodes.getD i .falseSink]) ++ nodes.drop (i + 1) := by simp
    have hs := oneNBPQueriedRun_getD_snoc (nodes.take i) (nodes.getD i .falseSink)
    rw [htake_len] at hs
    rw [hassoc, hpref, hs]
  · conv_rhs => rw [hsplit]
    exact (oneNBPQueriedRun_getD_prefix_l (nodes.take i) _ (htake_len.symm ▸ hj)).symm

private lemma sinkReplicate_spec {m : ℕ} (s : OneNBPNode m) (hs : s = .falseSink ∨ s = .trueSink)
    (prev : List (OneNBPNode m)) (n : ℕ) (hn : 1 ≤ n) :
    let res := prev ++ List.replicate n s
    res.take prev.length = prev ∧
    res.length = prev.length + n ∧
    (oneNBPQueriedRun [] res).getD (prev.length + n - 1) [] = [] ∧
    (∀ x : Assignment m,
      (evalOneNBPNodes x res []).getD (prev.length + n - 1) false =
        (match s with | .trueSink => true | _ => false)) ∧
    (∀ j, prev.length ≤ j → j < res.length →
      res.getD j .falseSink = .falseSink ∨ res.getD j .falseSink = .trueSink) := by
  let k := n - 1
  have hn_eq : n = k + 1 := by omega
  let suf := List.replicate k s
  have hres_eq : prev ++ List.replicate n s = (prev ++ suf) ++ [s] := by
    rw [hn_eq, List.replicate_succ', ← List.append_assoc]
  have hlen0 : (prev ++ suf).length = prev.length + k := by simp [suf]
  refine ⟨List.take_left, by simp, ?_, ?_, ?_⟩
  · rw [hres_eq, show prev.length + n - 1 = (prev ++ suf).length by omega,
      oneNBPQueriedRun_getD_snoc]
    rcases hs with rfl | rfl <;> rfl
  · intro x
    rw [hres_eq, show prev.length + n - 1 = (prev ++ suf).length by omega,
      evalOneNBPNodes_getD_snoc]
    rcases hs with rfl | rfl <;> rfl
  · intro j hge hlt
    have hget : (prev ++ List.replicate n s).getD j .falseSink = s := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      have hsub : j - prev.length < (List.replicate n s).length := by simp at hlt ⊢; omega
      simp [List.getElem?_eq_getElem hsub]
    rw [hget]; exact hs

private lemma slot_out_lt {x k : ℕ} (hx : x < k) :
    (x + 1) * slotBlockLen - 1 < k * slotBlockLen := by
  have h1 : (x + 1) * slotBlockLen ≤ k * slotBlockLen := Nat.mul_le_mul_right _ hx
  have hpos : 0 < (x + 1) * slotBlockLen :=
    Nat.mul_pos (Nat.succ_pos _) (by decide : 0 < slotBlockLen)
  omega

private lemma expandOneNBP_spec {n : ℕ} {G : UrqGraph} (hV : G.numV = n) {d : ℕ} (hd : d ≤ 440)
    (hdeg : G.IsBoundedDeg d) {N : OneNBP (completeUrqGraph n).numE}
    (hwf : WellFormedOneNBP N = true) :
    let N' := expandOneNBP (edgeBucket hV) N
    WellFormedOneNBP N' = true ∧
    N'.size = N.nodes.length * slotBlockLen ∧
    ∀ y : Assignment G.numE, evalOneNBP N' y = evalOneNBP N (collapsedAssign hV y) := by
  have hwf_unp := wellFormedOneNBP_iff.mp hwf
  let Inv : ℕ → List (OneNBPNode G.numE) → Prop := fun k nodes =>
    nodes.length = k * slotBlockLen ∧
    WellFormedNodePrefix nodes ∧
    (∀ i < k, ∀ v ∈ (oneNBPQueriedRun [] nodes).getD ((i + 1) * slotBlockLen - 1) [],
      edgeToComplete hV v ∈ (oneNBPQueriedRun [] N.nodes).getD i []) ∧
    (∀ i < k, ∀ y : Assignment G.numE,
      (evalOneNBPNodes y nodes []).getD ((i + 1) * slotBlockLen - 1) false =
        (evalOneNBPNodes (collapsedAssign hV y) N.nodes []).getD i false)
  have hfold : ∀ (k : ℕ), k ≤ N.nodes.length →
      Inv k ((N.nodes.take k).foldl (expandOneNBPStep (edgeBucket hV)) []) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨rfl, fun j hj => by simp at hj,
          fun i hi => False.elim (Nat.not_lt_zero i hi),
          fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | succ k ih =>
        have hk_lt : k < N.nodes.length := by omega
        obtain ⟨ih_len, ih_wf, ih_vars, ih_ev⟩ := ih (Nat.le_of_lt hk_lt)
        have htake : N.nodes.take (k + 1) = N.nodes.take k ++ [N.nodes.getD k .falseSink] := by
          have htk := List.take_succ_eq_append_getElem (i := k) hk_lt
          rw [htk]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set prev := (N.nodes.take k).foldl (expandOneNBPStep (edgeBucket hV)) []
        set nd := N.nodes.getD k .falseSink
        have hnd_wf := hwf_unp.2 k hk_lt
        obtain ⟨hN_vars_step, hN_vars_pre⟩ := oneNBPQueriedRun_getD_step_l N.nodes hk_lt
        have htake_pref : ∀ (res : List (OneNBPNode G.numE)),
            res.take prev.length = prev →
            (∃ suf, res = prev ++ suf) := fun res htk =>
          ⟨res.drop prev.length, (htk ▸ List.take_append_drop prev.length res).symm⟩
        have hslot_finish : ∀ (res : List (OneNBPNode G.numE)),
            res.take prev.length = prev →
            res.length = (k + 1) * slotBlockLen →
            (∀ j, prev.length ≤ j → j < res.length → WellFormedNodeAt res j) →
            (∀ v ∈ (oneNBPQueriedRun [] res).getD ((k + 1) * slotBlockLen - 1) [],
              edgeToComplete hV v ∈ (oneNBPQueriedRun [] N.nodes).getD k []) →
            (∀ y : Assignment G.numE,
              (evalOneNBPNodes y res []).getD ((k + 1) * slotBlockLen - 1) false =
                (evalOneNBPNodes (collapsedAssign hV y) N.nodes []).getD k false) →
            Inv (k + 1) res := by
          intro res htk hlen_res hwf_new hvars_k hev_k
          obtain ⟨suf, rfl⟩ := htake_pref res htk
          refine ⟨hlen_res, fun j hj => ?_, fun i hi v hv => ?_, fun i hi y => ?_⟩
          · by_cases hjp : j < prev.length
            · exact slotState_step_wf_prev prev suf ih_wf hjp
            · exact hwf_new j (Nat.not_lt.mp hjp) hj
          · by_cases hik : i < k
            · have hlt : (i + 1) * slotBlockLen - 1 < prev.length := by
                rw [ih_len]; exact slot_out_lt hik
              rw [oneNBPQueriedRun_getD_prefix_l prev suf hlt] at hv
              exact ih_vars i hik v hv
            · have heqi : i = k := by omega
              subst heqi; exact hvars_k v hv
          · by_cases hik : i < k
            · have hlt : (i + 1) * slotBlockLen - 1 < prev.length := by
                rw [ih_len]; exact slot_out_lt hik
              rw [evalOneNBPNodes_getD_prefix_l y prev suf hlt]
              exact ih_ev i hik y
            · have heqi : i = k := by omega
              subst heqi; exact hev_k y
        cases hnd : nd with
        | falseSink =>
            dsimp only [expandOneNBPStep]
            obtain ⟨htk, hlen_r, hq, hev_r, hwf_r⟩ :=
              sinkReplicate_spec (.falseSink : OneNBPNode G.numE) (Or.inl rfl) prev slotBlockLen (by decide)
            refine hslot_finish _ htk (by rw [hlen_r, ih_len]; ring) (fun j h1 h2 => ?_)
              (fun v hv => by rw [show (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 by
                rw [ih_len, Nat.add_mul, Nat.one_mul]] at hv; rw [hq] at hv; cases hv) (fun y => ?_)
            · dsimp only [WellFormedNodeAt]
              rcases hwf_r j h1 h2 with hfs | hts <;> [rw [hfs]; rw [hts]] <;> trivial
            · rw [show (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 by
                rw [ih_len, Nat.add_mul, Nat.one_mul], hev_r y]
              rw [evalOneNBPNodes_getD_step (collapsedAssign hV y) hwf hk_lt]
              change _ = nd.evalStep (collapsedAssign hV y) _
              rw [hnd]; rfl
        | trueSink =>
            dsimp only [expandOneNBPStep]
            obtain ⟨htk, hlen_r, hq, hev_r, hwf_r⟩ :=
              sinkReplicate_spec (.trueSink : OneNBPNode G.numE) (Or.inr rfl) prev slotBlockLen (by decide)
            refine hslot_finish _ htk (by rw [hlen_r, ih_len]; ring) (fun j h1 h2 => ?_)
              (fun v hv => by rw [show (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 by
                rw [ih_len, Nat.add_mul, Nat.one_mul]] at hv; rw [hq] at hv; cases hv) (fun y => ?_)
            · dsimp only [WellFormedNodeAt]
              rcases hwf_r j h1 h2 with hfs | hts <;> [rw [hfs]; rw [hts]] <;> trivial
            · rw [show (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 by
                rw [ih_len, Nat.add_mul, Nat.one_mul], hev_r y]
              rw [evalOneNBPNodes_getD_step (collapsedAssign hV y) hwf hk_lt]
              change _ = nd.evalStep (collapsedAssign hV y) _
              rw [hnd]; rfl
        | orNode iL iR =>
            have hnd' : N.nodes.getD k .falseSink = .orNode iL iR := hnd
            rw [hnd'] at hnd_wf
            obtain ⟨hiL, hiR⟩ := hnd_wf
            dsimp only [expandOneNBPStep]
            let oL := (iL + 1) * slotBlockLen - 1
            let oR := (iR + 1) * slotBlockLen - 1
            have hoL_lt : oL < prev.length := by
              rw [ih_len]; exact slot_out_lt hiL
            have hoR_lt : oR < prev.length := by
              rw [ih_len]; exact slot_out_lt hiR
            let cur := prev ++ [OneNBPNode.orNode oL oR]
            obtain ⟨hp_tk, hp_len, hp_vars, hp_ev, hp_wf⟩ :=
              padToSlot_spec prev.length 1 slotBlockLen (le_refl _) (by decide) cur (by simp [cur])
            have hfull_tk : (padToSlot prev.length 1 slotBlockLen cur).take prev.length = prev := by
              have hle : prev.length ≤ cur.length := by simp [cur]
              calc (padToSlot prev.length 1 slotBlockLen cur).take prev.length
                  = ((padToSlot prev.length 1 slotBlockLen cur).take cur.length).take prev.length := by
                    rw [List.take_take, Nat.min_eq_left hle]
                _ = cur.take prev.length := by rw [hp_tk]
                _ = prev := List.take_left
            refine hslot_finish _ hfull_tk (by rw [hp_len, ih_len]; ring) ?_ ?_ ?_
            · intro j hge hlt
              dsimp only [WellFormedNodeAt]
              by_cases hjc : j < cur.length
              · have hjeq : j = prev.length := by simp [cur] at hjc; omega
                subst hjeq
                have hget : (padToSlot prev.length 1 slotBlockLen cur).getD prev.length .falseSink =
                    .orNode oL oR := by
                  have hsufp : padToSlot prev.length 1 slotBlockLen cur =
                      cur ++ (padToSlot prev.length 1 slotBlockLen cur).drop cur.length :=
                    (hp_tk ▸ List.take_append_drop cur.length
                      (padToSlot prev.length 1 slotBlockLen cur)).symm
                  rw [hsufp]
                  dsimp only [cur]
                  rw [List.append_assoc, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (le_refl _), Nat.sub_self,
                    List.singleton_append, List.getElem?_cons_zero]
                  rfl
                rw [hget]; exact ⟨hoL_lt, hoR_lt⟩
              · obtain ⟨a, b, hab, ha, hb⟩ := hp_wf j (Nat.not_lt.mp hjc) hlt
                rw [hab]; exact ⟨ha, hb⟩
            · intro v hv
              have hidx : (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 := by
                rw [ih_len, Nat.add_mul, Nat.one_mul]
              rw [hidx] at hv
              have hv' := hp_vars v hv
              rw [show prev.length + 1 - 1 = prev.length by omega,
                show cur = prev ++ [.orNode oL oR] from rfl, oneNBPQueriedRun_getD_snoc] at hv'
              dsimp [oneNBPNodeVars] at hv'
              rw [hN_vars_step]
              change _ ∈ oneNBPNodeVars (oneNBPQueriedRun [] (N.nodes.take k)) nd
              rw [hnd]; dsimp [oneNBPNodeVars]
              rw [hN_vars_pre iL hiL, hN_vars_pre iR hiR]
              rcases List.mem_append.mp hv' with hL | hR
              · exact List.mem_append.mpr (Or.inl (ih_vars iL hiL v hL))
              · exact List.mem_append.mpr (Or.inr (ih_vars iR hiR v hR))
            · intro y
              have hidx : (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 := by
                rw [ih_len, Nat.add_mul, Nat.one_mul]
              rw [hidx, hp_ev y, show prev.length + 1 - 1 = prev.length by omega,
                show cur = prev ++ [.orNode oL oR] from rfl, evalOneNBPNodes_getD_snoc]
              dsimp [OneNBPNode.evalStep]
              rw [ih_ev iL hiL y, ih_ev iR hiR y, evalOneNBPNodes_getD_step (collapsedAssign hV y) hwf hk_lt]
              change _ = nd.evalStep (collapsedAssign hV y) _
              rw [hnd]; rfl
        | branch eK lo hi =>
            have hnd' : N.nodes.getD k .falseSink = .branch eK lo hi := hnd
            rw [hnd'] at hnd_wf
            obtain ⟨hlo, hhi, hmlo, hmhi⟩ := hnd_wf
            dsimp only [expandOneNBPStep]
            let oL := (lo + 1) * slotBlockLen - 1
            let oH := (hi + 1) * slotBlockLen - 1
            have hoL_lt : oL < prev.length := by
              rw [ih_len]; exact slot_out_lt hlo
            have hoH_lt : oH < prev.length := by
              rw [ih_len]; exact slot_out_lt hhi
            have hdisj_b : ∀ v ∈ edgeBucket hV eK,
                v ∉ (oneNBPQueriedRun [] prev).getD oL [] ∧
                v ∉ (oneNBPQueriedRun [] prev).getD oH [] := by
              intro v hv
              have hev : edgeToComplete hV v = eK := by
                simpa [edgeBucket, List.mem_filter, List.mem_finRange] using hv
              exact ⟨fun hmem => hmlo (hev ▸ ih_vars lo hlo v hmem),
                     fun hmem => hmhi (hev ▸ ih_vars hi hhi v hmem)⟩
            have hlen_bk := (edgeBucket_length_le hV hdeg eK).trans hd
            have hnd_bk := edgeBucket_nodup hV eK
            dsimp only [parityGadgetSlot]
            cases hbk : edgeBucket hV eK with
            | nil =>
                dsimp only
                let cur := prev ++ [OneNBPNode.orNode oL oL]
                obtain ⟨hp_tk, hp_len, hp_vars, hp_ev, hp_wf⟩ :=
                  padToSlot_spec prev.length 1 slotBlockLen (le_refl _) (by decide) cur (by simp [cur])
                have hfull_tk : (padToSlot prev.length 1 slotBlockLen cur).take prev.length = prev := by
                  have hle : prev.length ≤ cur.length := by simp [cur]
                  calc (padToSlot prev.length 1 slotBlockLen cur).take prev.length
                      = ((padToSlot prev.length 1 slotBlockLen cur).take cur.length).take prev.length := by
                        rw [List.take_take, Nat.min_eq_left hle]
                    _ = cur.take prev.length := by rw [hp_tk]
                    _ = prev := List.take_left
                refine hslot_finish _ hfull_tk (by rw [hp_len, ih_len]; ring) ?_ ?_ ?_
                · intro j hge hlt
                  dsimp only [WellFormedNodeAt]
                  by_cases hjc : j < cur.length
                  · have hjeq : j = prev.length := by simp [cur] at hjc; omega
                    subst hjeq
                    have hget : (padToSlot prev.length 1 slotBlockLen cur).getD prev.length .falseSink =
                        .orNode oL oL := by
                      have hsufp : padToSlot prev.length 1 slotBlockLen cur =
                          cur ++ (padToSlot prev.length 1 slotBlockLen cur).drop cur.length :=
                        (hp_tk ▸ List.take_append_drop cur.length
                          (padToSlot prev.length 1 slotBlockLen cur)).symm
                      rw [hsufp]
                      dsimp only [cur]
                      rw [List.append_assoc, List.getD_eq_getElem?_getD,
                        List.getElem?_append_right (le_refl _), Nat.sub_self,
                        List.singleton_append, List.getElem?_cons_zero]
                      rfl
                    rw [hget]; exact ⟨hoL_lt, hoL_lt⟩
                  · obtain ⟨a, b, hab, ha, hb⟩ := hp_wf j (Nat.not_lt.mp hjc) hlt
                    rw [hab]; exact ⟨ha, hb⟩
                · intro v hv
                  have hidx : (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 := by
                    rw [ih_len, Nat.add_mul, Nat.one_mul]
                  rw [hidx] at hv
                  have hv' := hp_vars v hv
                  rw [show prev.length + 1 - 1 = prev.length by omega,
                    show cur = prev ++ [.orNode oL oL] from rfl, oneNBPQueriedRun_getD_snoc] at hv'
                  dsimp [oneNBPNodeVars] at hv'
                  rw [hN_vars_step]
                  change _ ∈ oneNBPNodeVars (oneNBPQueriedRun [] (N.nodes.take k)) nd
                  rw [hnd]; dsimp [oneNBPNodeVars]
                  rw [hN_vars_pre lo hlo]
                  have hvL : v ∈ (oneNBPQueriedRun [] prev).getD oL [] := by
                    rcases List.mem_append.mp hv' with h | h <;> exact h
                  exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (ih_vars lo hlo v hvL)))
                · intro y
                  have hidx : (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 := by
                    rw [ih_len, Nat.add_mul, Nat.one_mul]
                  rw [hidx, hp_ev y, show prev.length + 1 - 1 = prev.length by omega,
                    show cur = prev ++ [.orNode oL oL] from rfl, evalOneNBPNodes_getD_snoc]
                  dsimp [OneNBPNode.evalStep]
                  rw [Bool.or_self, ih_ev lo hlo y,
                    evalOneNBPNodes_getD_step (collapsedAssign hV y) hwf hk_lt]
                  change _ = nd.evalStep (collapsedAssign hV y) _
                  rw [hnd]; simp only [OneNBPNode.evalStep, collapsedAssign, hbk, boolXorList,
                    Bool.false_eq_true, ↓reduceIte]
            | cons e rest =>
                dsimp only
                rw [hbk] at hnd_bk hdisj_b hlen_bk
                obtain ⟨henin, hrest_nd⟩ := List.nodup_cons.mp hnd_bk
                have hdisj_rest : ∀ v ∈ rest,
                    v ∉ (oneNBPQueriedRun [] prev).getD oL [] ∧
                    v ∉ (oneNBPQueriedRun [] prev).getD oH [] :=
                  fun v hv => hdisj_b v (List.mem_cons_of_mem _ hv)
                obtain ⟨suf0, hcur_eq, hsuf0_len, hrF_lt, hrT_lt, hvarsF, hvarsT, heval0, hwf0⟩ :=
                  buildParityPairs_spec oL oH rest prev hrest_nd hoL_lt hoH_lt hdisj_rest
                set cur := (buildParityPairs oL oH rest prev).1
                set rF := (buildParityPairs oL oH rest prev).2.1
                set rT := (buildParityPairs oL oH rest prev).2.2
                have hedisj := hdisj_b e List.mem_cons_self
                have he_rF : e ∉ (oneNBPQueriedRun [] cur).getD rF [] := fun h =>
                  (hvarsF e h).elim henin fun h' => h'.elim hedisj.1 hedisj.2
                have he_rT : e ∉ (oneNBPQueriedRun [] cur).getD rT [] := fun h =>
                  (hvarsT e h).elim henin fun h' => h'.elim hedisj.1 hedisj.2
                let cur2 := cur ++ [OneNBPNode.branch e rF rT]
                let used := cur2.length - prev.length
                have hcur2_len : cur2.length = prev.length + used := by
                  have : prev.length ≤ cur2.length := by simp [cur2, hcur_eq]
                  omega
                have hused_ge : 1 ≤ used := by simp [used, cur2, hcur_eq, hsuf0_len]
                have hused_cur : prev.length + used - 1 = cur.length := by
                  simp only [used, cur2, List.length_append, List.length_singleton]
                  have : prev.length ≤ cur.length := by simp [hcur_eq]
                  omega
                have hused_le : used ≤ slotBlockLen := by
                  simp only [used, cur2, List.length_append, List.length_singleton, hcur_eq, hsuf0_len]
                  simp only [List.length_cons] at hlen_bk
                  dsimp [slotBlockLen]; omega
                obtain ⟨hp_tk, hp_len, hp_vars, hp_ev, hp_wf⟩ :=
                  padToSlot_spec prev.length used slotBlockLen hused_ge hused_le cur2 hcur2_len
                have hcur_tk : cur.take prev.length = prev := by
                  rw [hcur_eq]; exact List.take_left
                have hcur2_tk : cur2.take prev.length = prev := by
                  dsimp only [cur2]
                  rw [hcur_eq, List.append_assoc]
                  exact List.take_left
                have hfull_tk : (padToSlot prev.length used slotBlockLen cur2).take prev.length = prev := by
                  have hle : prev.length ≤ cur2.length := by simp [cur2, hcur_eq]
                  calc (padToSlot prev.length used slotBlockLen cur2).take prev.length
                      = ((padToSlot prev.length used slotBlockLen cur2).take cur2.length).take prev.length := by
                        rw [List.take_take, Nat.min_eq_left hle]
                    _ = cur2.take prev.length := by rw [hp_tk]
                    _ = prev := hcur2_tk
                refine hslot_finish _ hfull_tk (by rw [hp_len, ih_len]; ring) ?_ ?_ ?_
                · intro j hge hlt
                  have hsufp : padToSlot prev.length used slotBlockLen cur2 =
                      cur2 ++ (padToSlot prev.length used slotBlockLen cur2).drop cur2.length :=
                    (hp_tk ▸ List.take_append_drop cur2.length
                      (padToSlot prev.length used slotBlockLen cur2)).symm
                  by_cases hj2 : j < cur2.length
                  · have h_sub : WellFormedNodePrefix cur2 := by
                      intro idx hidx
                      by_cases hic : idx < cur.length
                      · by_cases hip : idx < prev.length
                        · have hm := slotState_step_wf_prev prev (suf0 ++ [.branch e rF rT]) ih_wf hip
                          have hceq : cur2 = prev ++ (suf0 ++ [.branch e rF rT]) := by
                            dsimp only [cur2]; rw [hcur_eq, List.append_assoc]
                          rwa [← hceq] at hm
                        · dsimp only [WellFormedNodeAt]
                          have hsub := hwf0 idx (Nat.not_lt.mp hip) hic
                          have hget : cur2.getD idx .falseSink = cur.getD idx .falseSink := by
                            simp only [cur2, List.getD_eq_getElem?_getD, List.getElem?_append_left hic]
                          rw [hget]
                          rcases hnd_i : cur.getD idx .falseSink with _ | _ | ⟨v, la, ha⟩ | ⟨iL, iR⟩
                          · trivial
                          · trivial
                          · rw [hnd_i] at hsub
                            obtain ⟨hla, hha, h1, h2⟩ := hsub
                            dsimp only
                            rw [show cur2 = cur ++ [.branch e rF rT] from rfl,
                              oneNBPQueriedRun_getD_prefix_l cur _ (by omega),
                              oneNBPQueriedRun_getD_prefix_l cur _ (by omega)]
                            exact ⟨hla, hha, h1, h2⟩
                          · rw [hnd_i] at hsub; exact hsub
                      · dsimp only [WellFormedNodeAt]
                        have heq_idx : idx = cur.length := by simp [cur2] at hidx; omega
                        subst heq_idx
                        have hget : cur2.getD cur.length .falseSink = .branch e rF rT :=
                          list_getD_append_right_single cur _ .falseSink
                        rw [hget]
                        dsimp only
                        rw [show cur2 = cur ++ [.branch e rF rT] from rfl,
                          oneNBPQueriedRun_getD_prefix_l cur _ hrF_lt,
                          oneNBPQueriedRun_getD_prefix_l cur _ hrT_lt]
                        exact ⟨hrF_lt, hrT_lt, he_rF, he_rT⟩
                    rw [hsufp]
                    exact slotState_step_wf_prev cur2 _ h_sub hj2
                  · dsimp only [WellFormedNodeAt]
                    obtain ⟨a, b, hab, ha, hb⟩ := hp_wf j (Nat.not_lt.mp hj2) hlt
                    rw [hab]; exact ⟨ha, hb⟩
                · intro v hv
                  have hidx : (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 := by
                    rw [ih_len, Nat.add_mul, Nat.one_mul]
                  rw [hidx] at hv
                  have hv' := hp_vars v hv
                  rw [hused_cur,
                    show cur2 = cur ++ [.branch e rF rT] from rfl, oneNBPQueriedRun_getD_snoc] at hv'
                  dsimp [oneNBPNodeVars] at hv'
                  rw [hN_vars_step]
                  change _ ∈ oneNBPNodeVars (oneNBPQueriedRun [] (N.nodes.take k)) nd
                  rw [hnd]; dsimp [oneNBPNodeVars]
                  rw [hN_vars_pre lo hlo, hN_vars_pre hi hhi]
                  have hv_in : v = e ∨ v ∈ rest ∨
                      v ∈ (oneNBPQueriedRun [] prev).getD oL [] ∨
                      v ∈ (oneNBPQueriedRun [] prev).getD oH [] := by
                    rcases List.mem_cons.mp hv' with rfl | hv''
                    · exact Or.inl rfl
                    · rcases List.mem_append.mp hv'' with hvF | hvT
                      · exact Or.inr (hvarsF v hvF)
                      · exact Or.inr (hvarsT v hvT)
                  rcases hv_in with rfl | hvrest | hvL | hvH
                  · have he_b : v ∈ edgeBucket hV eK := by rw [hbk]; exact List.mem_cons_self
                    have heq : edgeToComplete hV v = eK := by
                      simpa [edgeBucket, List.mem_filter, List.mem_finRange] using he_b
                    rw [heq]; exact List.mem_cons_self
                  · have he_b : v ∈ edgeBucket hV eK := by
                      rw [hbk]; exact List.mem_cons_of_mem _ hvrest
                    have heq : edgeToComplete hV v = eK := by
                      simpa [edgeBucket, List.mem_filter, List.mem_finRange] using he_b
                    rw [heq]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (ih_vars lo hlo v hvL)))
                  · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (ih_vars hi hhi v hvH)))
                · intro y
                  have hidx : (k + 1) * slotBlockLen - 1 = prev.length + slotBlockLen - 1 := by
                    rw [ih_len, Nat.add_mul, Nat.one_mul]
                  rw [hidx, hp_ev y, hused_cur,
                    show cur2 = cur ++ [.branch e rF rT] from rfl, evalOneNBPNodes_getD_snoc]
                  dsimp [OneNBPNode.evalStep]
                  obtain ⟨hevF, hevT⟩ := heval0 y
                  rw [hevF, hevT, ih_ev lo hlo y, ih_ev hi hhi y,
                    evalOneNBPNodes_getD_step (collapsedAssign hV y) hwf hk_lt]
                  change _ = nd.evalStep (collapsedAssign hV y) _
                  rw [hnd]; simp only [OneNBPNode.evalStep, collapsedAssign, hbk, boolXorList]
                  by_cases hye : y e <;> by_cases hyr : boolXorList y rest <;> simp [hye, hyr]
  obtain ⟨hlen, hwf_nodes, _, hev⟩ := hfold N.nodes.length (le_refl _)
  rw [List.take_length] at hlen hwf_nodes hev
  have hroot' : (expandOneNBP (edgeBucket hV) N).root < (expandOneNBP (edgeBucket hV) N).nodes.length := by
    have h1 : (expandOneNBP (edgeBucket hV) N).nodes.length = N.nodes.length * slotBlockLen := hlen
    dsimp only [expandOneNBP] at h1 ⊢
    rw [h1]
    have hle : (N.root + 1) * slotBlockLen ≤ N.nodes.length * slotBlockLen :=
      Nat.mul_le_mul_right slotBlockLen (Nat.succ_le_of_lt hwf_unp.1)
    have hpos : 0 < (N.root + 1) * slotBlockLen :=
      Nat.mul_pos (Nat.succ_pos _) (by decide : 0 < slotBlockLen)
    omega
  have hwf' : WellFormedOneNBP (expandOneNBP (edgeBucket hV) N) = true := by
    refine wellFormedOneNBP_iff_prefix.mpr ⟨hroot', ?_⟩
    dsimp only [expandOneNBP]
    exact hwf_nodes
  refine ⟨hwf', hlen, fun y => ?_⟩
  exact hev N.root hwf_unp.1 y

/-- **Corollary 19 (`glinskih_itsykson_complete_graph_oneNBP_lb`, Glinskih–Itsykson 2017):**
For every `n ≥ 20` and satisfiable vertex charge `σ` over the complete graph `K_n`, every
`WellFormedOneNBP` `N` computing `evalTseitin (completeUrqGraph n) σ` has size at least
`(2 : ℝ) ^ ((n : ℝ) / 15840) / 880` (`2 ^ Ω(n) = 2 ^ Ω(√|E(K_n)|)`), constructed cleanly via
`880`-node `PARITY_k` gadget expansion without the false `k + 2` bound (`[GI17-E4]`). -/
theorem glinskih_itsykson_complete_graph_oneNBP_lb (n : ℕ) (hn : 20 ≤ n)
    (σ : VertexCharge n)
    (hsat : ∃ x : Assignment (completeUrqGraph n).numE,
      evalTseitin (completeUrqGraph n) σ x = true)
    {N : OneNBP (completeUrqGraph n).numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment (completeUrqGraph n).numE,
      evalOneNBP N x = evalTseitin (completeUrqGraph n) σ x) :
    (2 : ℝ) ^ ((n : ℝ) / 15840) ≤ 880 * (N.size : ℝ) := by
  obtain ⟨G, hV, _, hexp, hG_lb⟩ := glinskih_itsykson_explicit_const_deg_oneNBP_lb n hn
  have hcharge_sum : ∑ v : Fin G.numV, σ (Fin.cast hV v) = 0 := by
    obtain ⟨x, hx⟩ := hsat
    have hcomp := (tseitin_sat_iff_component_even_charge (completeUrqGraph n) σ).mp ⟨x, hx⟩
    have hc := hcomp (Quotient.mk _ ⟨0, by dsimp [completeUrqGraph]; omega⟩)
    have hall : urqCompVertices (completeUrqGraph n)
        (Quotient.mk _ ⟨0, by dsimp [completeUrqGraph]; omega⟩) = Finset.univ := by
      ext v
      simp only [urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Quotient.sound (completeUrqGraph_isConnected n v ⟨0, by dsimp [completeUrqGraph]; omega⟩)
    rw [hall] at hc
    calc ∑ v : Fin G.numV, σ (Fin.cast hV v)
        = ∑ w : Fin n, σ w :=
          Fintype.sum_equiv (Fin.castOrderIso hV).toEquiv _ _ (fun _ => rfl)
      _ = 0 := hc
  let σG : VertexCharge G.numV := fun v => σ (Fin.cast hV v)
  have hsatG : ∃ y : Assignment G.numE, evalTseitin G σG y = true := by
    refine (tseitin_sat_iff_component_even_charge G σG).mpr fun c => ?_
    have hall : urqCompVertices G c = Finset.univ := by
      ext v
      simp only [urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      induction c using Quotient.ind with | _ w =>
      exact Quotient.sound (hexp.conn v w)
    rw [hall]
    exact hcharge_sum
  obtain ⟨hwf', hsz', hev'⟩ := expandOneNBP_spec hV (le_refl 440) hexp.bounded_deg hwf
  have hG_comp : ∀ y : Assignment G.numE,
      evalOneNBP (expandOneNBP (edgeBucket hV) N) y = evalTseitin G σG y := by
    intro y
    rw [hev' y, hev (collapsedAssign hV y)]
    exact evalTseitin_collapsedAssign hV σ y
  obtain ⟨hr_lb, _, _⟩ := hG_lb σG hsatG (expandOneNBP (edgeBucket hV) N) hwf' hG_comp
  have hsz_r : ((expandOneNBP (edgeBucket hV) N).size : ℝ) = 880 * (N.size : ℝ) := by
    have : (expandOneNBP (edgeBucket hV) N).size = 880 * N.size := by
      rw [hsz', slotBlockLen, OneNBP.size]; ring
    exact_mod_cast this
  rwa [hsz_r] at hr_lb

/-- **`[GI17-E1]` Floor-Depth Bound (`Theorem 9`):**
For every `n ≥ 20` and `β = (1 / 10 : ℚ)`, the integer-floored depth
`l := Nat.floor ((β : ℝ) * (n : ℝ)) - 1` satisfies `1 ≤ l`, `l ≤ n / 4`,
`(l : ℝ) + 1 ≤ (β : ℝ) * (n : ℝ)`, and `n ≤ 30 * l`. -/
theorem glinskih_itsykson_floor_depth_le (n : ℕ) (hn : 20 ≤ n) :
    let l := Nat.floor (((1 / 10 : ℚ) : ℝ) * (n : ℝ)) - 1
    1 ≤ l ∧ l ≤ n / 4 ∧ (l : ℝ) + 1 ≤ (((1 / 10 : ℚ) : ℝ)) * (n : ℝ) ∧ n ≤ 30 * l := by
  have hfl : Nat.floor (((1 / 10 : ℚ) : ℝ) * (n : ℝ)) = n / 10 := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    have hdiv : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
    have hmod : n < 10 * (n / 10 + 1) := by omega
    have h1 : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
    have h2 : (n : ℝ) < (10 : ℝ) * (((n / 10 : ℕ) : ℝ) + 1) := by exact_mod_cast hmod
    constructor <;> linarith
  dsimp only
  rw [hfl]
  refine ⟨by omega, by omega, ?_, by omega⟩
  have h10 : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
  have h10_r : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10
  have hcast : ((n / 10 - 1 : ℕ) : ℝ) + 1 = ((n / 10 : ℕ) : ℝ) := by
    have hge1 : 1 ≤ n / 10 := by omega
    rw [Nat.cast_sub hge1]; ring
  rw [hcast]
  push_cast
  linarith

/-- Disjoint `10`-edge matching over `20` vertices (`{2 * i, 2 * i + 1}` for `i : Fin 10`),
used to witness `[GI17-E2]` (`Claim 18` *"at most"* statement error). -/
def disjoint10UrqGraph : UrqGraph where
  numV := 20
  numE := 10
  endpoints e := (⟨2 * e.val, by omega⟩, ⟨2 * e.val + 1, by omega⟩)
  no_loop e := by simp [Fin.ext_iff]

private lemma disjoint10_walk_div :
    ∀ {u v : Fin disjoint10UrqGraph.numV},
      EdgeWalk disjoint10UrqGraph u v → u.val / 2 = v.val / 2
  | _, _, .nil _ => rfl
  | u', _, @EdgeWalk.cons _ _ w' _ e he rest => by
      have hstep : u'.val / 2 = w'.val / 2 := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp only [disjoint10UrqGraph] at hv1 hv2
          omega
        · have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp only [disjoint10UrqGraph] at hv1 hv2
          omega
      exact hstep.trans (disjoint10_walk_div rest)

private noncomputable def edgeWalkRestrictToOrig {G : UrqGraph} {K : Finset (Fin G.numE)} :
    ∀ {u v : Fin G.numV}, EdgeWalk (urqRestrictEdges G K) u v → EdgeWalk G u v
  | _, _, .nil v => EdgeWalk.nil (G := G) v
  | _, _, .cons e he rest =>
      let eqK := Fintype.equivFinOfCardEq (Fintype.card_coe K)
      EdgeWalk.cons (G := G) (eqK.symm e).1 he (edgeWalkRestrictToOrig rest)

/-- **`[GI17-E2]` Claim 18 Statement Erratum Counterexample:**
1. On `disjoint10UrqGraph` (`20` vertices, `10` disjoint edges `K = Finset.univ`), the spanning
   forest of `G|_K` has size `10 > 1 > 10 / (440 * (1 / 5 + 1 / 10))`, refuting the literal
   *"at most"* phrasing of Claim 18.
2. On the actual `(440, 1 / 5, 1 / 10)` bounded-degree expander `G` at `n = 20`, any singleton
   edge subset `K = {e₀}` satisfies `(K.card : ℝ) + 1 ≤ (1 / 10) * 20` and has spanning forest
   size `1 > (K.card : ℝ) / (440 * (1 / 5 + 1 / 10))` (both counterexamples satisfy the
   proven *"at least"* direction `spanning_forest_size_ge_of_expander`). -/
theorem claim18_at_most_counterexample :
    (disjoint10UrqGraph.numV -
        urqNumComponents (urqRestrictEdges disjoint10UrqGraph Finset.univ) = 10 ∧
      (1 : ℝ) < 10 ∧
      ¬ ((10 : ℝ) ≤ (10 : ℝ) / ((440 : ℝ) * (((1 / 5 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ))))) ∧
    (∃ G : UrqGraph, HasTseitinExpanderProp G 440 (1 / 5) (1 / 10) ∧
      G.numV = 20 ∧
      ∃ K : Finset (Fin G.numE), K.card = 1 ∧
        (K.card : ℝ) + 1 ≤ (((1 / 10 : ℚ) : ℝ)) * (G.numV : ℝ) ∧
        (K.card : ℝ) / ((440 : ℝ) * (((1 / 5 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ))) <
          ((G.numV - urqNumComponents (urqRestrictEdges G K) : ℕ) : ℝ)) := by
  have hc10 : urqNumComponents (urqRestrictEdges disjoint10UrqGraph Finset.univ) = 10 := by
    let H := urqRestrictEdges disjoint10UrqGraph Finset.univ
    let φ : Quotient (urqCompSetoid H) → Fin 10 :=
      Quotient.lift (fun v => ⟨v.val / 2, Nat.div_lt_of_lt_mul v.isLt⟩)
        fun _a _b ⟨p⟩ => Fin.ext (disjoint10_walk_div (edgeWalkRestrictToOrig p))
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro c₁ c₂ h
        induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        have hdiv : a.val / 2 = b.val / 2 := Fin.mk.inj h
        let eqU := Fintype.equivFinOfCardEq
          (Fintype.card_coe (Finset.univ : Finset (Fin disjoint10UrqGraph.numE)))
        let e : Fin H.numE := eqU ⟨⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩, Finset.mem_univ _⟩
        let v0 : Fin H.numV := ⟨2 * (a.val / 2), by
          change 2 * (a.val / 2) < 20
          have ha20 : a.val < 20 := a.isLt
          omega⟩
        let v1 : Fin H.numV := ⟨2 * (a.val / 2) + 1, by
          change 2 * (a.val / 2) + 1 < 20
          have ha20 : a.val < 20 := a.isLt
          omega⟩
        have hend : H.endpoints e = (v0, v1) := by
          dsimp only [H, urqRestrictEdges, e]
          erw [Equiv.symm_apply_apply]
          rfl
        have hmem : ∀ z : Fin H.numV, z.val / 2 = a.val / 2 → urqSameComp H z v0 := by
          intro z hz
          by_cases hze : z.val = 2 * (a.val / 2)
          · have hzq : z = v0 := Fin.ext hze
            exact hzq ▸ urqSameComp_refl H v0
          · have hz20 : z.val < 20 := z.isLt
            have hzo : z.val = 2 * (a.val / 2) + 1 := by omega
            have hzq : z = v1 := Fin.ext hzo
            exact ⟨.cons e (by rw [hend]; exact Or.inr ⟨rfl, hzq.symm⟩) (.nil _)⟩
        exact Quotient.sound (urqSameComp_trans H (hmem a rfl) (urqSameComp_symm H (hmem b hdiv.symm)))
      · intro k
        refine ⟨Quotient.mk _ ⟨2 * k.val, by change 2 * k.val < 20; omega⟩, ?_⟩
        exact Fin.ext (by dsimp [φ]; omega)
    simpa [urqNumComponents] using Fintype.card_of_bijective hbij
  refine ⟨⟨?_, by norm_num, by norm_num⟩, ?_⟩
  · have hnum : disjoint10UrqGraph.numV = 20 := rfl
    rw [hnum, hc10]
  obtain ⟨G, hV, _, hexp⟩ := exists_const_deg_loopless_expander 20 (le_refl 20)
  have hposE : 0 < G.numE := by
    have hsub := urqNumV_sub_numComponents_le_numE G
    rw [urqNumComponents_eq_one_of_isConnected (by rw [hV]; omega) hexp.conn, hV] at hsub
    omega
  let K : Finset (Fin G.numE) := {⟨0, hposE⟩}
  have hK_card : K.card = 1 := Finset.card_singleton _
  have hKβ : (K.card : ℝ) + 1 ≤ (((1 / 10 : ℚ) : ℝ)) * (G.numV : ℝ) := by
    rw [hK_card, hV]; norm_num
  have hsf := spanning_forest_size_ge_of_expander hexp (by rw [hV]; omega) (by decide : 0 < 440) K hKβ
  have hsf_pos : (0 : ℝ) < (K.card : ℝ) / ((440 : ℝ) * (((1 / 5 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ))) := by
    rw [hK_card]; norm_num
  have hsf_ge1 : (1 : ℝ) ≤ ((G.numV - urqNumComponents (urqRestrictEdges G K) : ℕ) : ℝ) := by
    have hlt_1 : (0 : ℕ) < G.numV - urqNumComponents (urqRestrictEdges G K) := by
      by_contra h0
      have hz : ((G.numV - urqNumComponents (urqRestrictEdges G K) : ℕ) : ℝ) = 0 := by
        exact_mod_cast Nat.eq_zero_of_not_pos h0
      linarith
    exact_mod_cast hlt_1
  refine ⟨G, hexp, hV, K, hK_card, hKβ, ?_⟩
  rw [hK_card]
  have hlt_rat : ((1 : ℕ) : ℝ) / ((440 : ℝ) * (((1 / 5 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ))) < 1 := by
    norm_num
  exact hlt_rat.trans_le hsf_ge1

/-- **`[GI17-E3]` Section 3.5 Plus-Sign Threshold (`Corollary 20`):**
If `maxComponentsAfterDeleting G (G.numE - l) + maxComponentsAfterDeleting G l + r ≤ G.numV + 1`,
then any `WellFormedOneNBP N` computing satisfiable `TS_{G, σ}` satisfies `2 ^ r ≤ N.size`;
conversely, replacing `+` with `-` admits `k₂ - k₁ ≤ 0` even when `n + 1 - k₁ - k₂ = 0`. -/
theorem glinskih_itsykson_sec35_sign_cor20 {G : UrqGraph} {σ : VertexCharge G.numV}
    (hn : 0 < G.numV) (hconn : G.IsConnected)
    (hsat : ∃ x : Assignment G.numE, evalTseitin G σ x = true)
    {N : OneNBP G.numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x)
    {l r : ℕ} (hl : l ≤ G.numE)
    (hplus : maxComponentsAfterDeleting G (G.numE - l) +
      maxComponentsAfterDeleting G l + r ≤ G.numV + 1) :
    2 ^ r ≤ N.size ∧
    (∀ (n_ex k1 k2 : ℕ), 2 ≤ n_ex → k1 = n_ex → k2 = 1 →
      (k2 : ℤ) - (k1 : ℤ) ≤ 0 ∧ n_ex + 1 - k1 - k2 = 0) := by
  have hcor := arbitrary_graph_oneNBP_lb hn hconn hsat hwf hev hl
  have hpow : 2 ^ r ≤ 2 ^ (G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
      maxComponentsAfterDeleting G l) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  refine ⟨hpow.trans hcor, fun n_ex k1 k2 hn_ex hk1 hk2 => ?_⟩
  subst hk1; subst hk2; constructor <;> omega

/-- Explicit `4`-variable parity predicate `x 0 ^^ x 1 ^^ x 2 ^^ x 3`. -/
def parity4 (x : Assignment 4) : Bool :=
  xor (x 0) (xor (x 1) (xor (x 2) (x 3)))

private def parityOn4 (S : Finset (Fin 4)) (c : ZMod 2) (x : Assignment 4) : Bool :=
  decide (∑ i ∈ S, boolToZMod2 (x i) = c)

private lemma parity4_eq_parityOn4 (x : Assignment 4) :
    parity4 x = parityOn4 Finset.univ 1 x := by
  dsimp only [parity4, parityOn4]
  rw [Fin.sum_univ_four]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

private lemma parityOn4_update_mem {S : Finset (Fin 4)} {v : Fin 4} (hv : v ∈ S)
    (c : ZMod 2) (x : Assignment 4) (b : Bool) :
    parityOn4 S c (Function.update x v b) =
      parityOn4 (S.erase v) (c - boolToZMod2 b) x := by
  dsimp only [parityOn4]
  rw [← Finset.add_sum_erase S (fun i => boolToZMod2 (Function.update x v b i)) hv]
  simp only [Function.update_self]
  have hrest : ∑ i ∈ S.erase v, boolToZMod2 (Function.update x v b i) =
      ∑ i ∈ S.erase v, boolToZMod2 (x i) :=
    Finset.sum_congr rfl fun i hi => by
      simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

private lemma parityOn4_update_notMem {S : Finset (Fin 4)} {v : Fin 4} (hv : v ∉ S)
    (c : ZMod 2) (x : Assignment 4) (b : Bool) :
    parityOn4 S c (Function.update x v b) = parityOn4 S c x := by
  dsimp only [parityOn4]
  have hsum : ∑ i ∈ S, boolToZMod2 (Function.update x v b i) =
      ∑ i ∈ S, boolToZMod2 (x i) :=
    Finset.sum_congr rfl fun i hi => by
      simp [Function.update_of_ne (ne_of_mem_of_not_mem hi hv)]
  rw [hsum]

private lemma parityOn4_eq_imp_eq {S₁ S₂ : Finset (Fin 4)} {c₁ c₂ : ZMod 2}
    (h : ∀ x : Assignment 4, parityOn4 S₁ c₁ x = parityOn4 S₂ c₂ x) :
    S₁ = S₂ ∧ c₁ = c₂ := by
  have hc0 := h (fun _ => false)
  dsimp only [parityOn4] at hc0
  have hz : ∀ S : Finset (Fin 4), ∑ _i ∈ S, boolToZMod2 false = 0 := fun S => by
    simp [boolToZMod2]
  rw [hz S₁, hz S₂] at hc0
  have hc : c₁ = c₂ := by
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
      first | rfl | exact absurd hc0 (by decide)
  subst hc
  refine ⟨?_, rfl⟩
  ext v
  have hv := h (fun i => decide (i = v))
  dsimp only [parityOn4] at hv
  have hs : ∀ S : Finset (Fin 4),
      ∑ i ∈ S, boolToZMod2 (decide (i = v)) = if v ∈ S then 1 else 0 := by
    intro S
    by_cases hmem : v ∈ S
    · simp only [hmem, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hmem]
      have h0 : ∑ i ∈ S.erase v, boolToZMod2 (decide (i = v)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [decide_eq_false (Finset.mem_erase.mp hi).1, boolToZMod2]
      rw [h0, add_zero]; simp [boolToZMod2]
    · simp only [hmem, ↓reduceIte]
      exact Finset.sum_eq_zero fun i hi => by
        simp [decide_eq_false (ne_of_mem_of_not_mem hi hmem), boolToZMod2]
  rw [hs S₁, hs S₂] at hv
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂
  · exact iff_of_true h1 h2
  · simp only [h1, h2, ↓reduceIte] at hv
    exfalso; rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;> exact absurd hv (by decide)
  · simp only [h1, h2, ↓reduceIte] at hv
    exfalso; rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;> exact absurd hv (by decide)
  · exact iff_of_false h1 h2

private lemma evalOneNBPNodes_agree_of_queried {m : ℕ} {N : OneNBP m}
    (hwf : WellFormedOneNBP N = true) :
    ∀ (j : ℕ), j < N.nodes.length →
      ∀ (x y : Assignment m),
        (∀ v ∈ (oneNBPQueriedRun [] N.nodes).getD j [], x v = y v) →
        (evalOneNBPNodes x N.nodes []).getD j false =
          (evalOneNBPNodes y N.nodes []).getD j false := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj x y hagree
    rw [evalOneNBPNodes_getD_step x hwf hj, evalOneNBPNodes_getD_step y hwf hj]
    obtain ⟨hstep, hpre⟩ := oneNBPQueriedRun_getD_step_l N.nodes hj
    rw [hstep] at hagree
    have ha := (wellFormedOneNBP_iff.mp hwf).2 j hj
    rcases hnd : N.nodes.getD j .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨iL, iR⟩
    · rfl
    · rfl
    · rw [hnd] at ha hagree
      obtain ⟨hlo, hhi, _, _⟩ := ha
      dsimp only [oneNBPNodeVars] at hagree
      rw [hpre lo hlo, hpre hi hhi] at hagree
      dsimp only [OneNBPNode.evalStep]
      have hv_eq : x v = y v := hagree v List.mem_cons_self
      have hlo_eq := ih lo hlo (lt_trans hlo hj) x y fun u hu =>
        hagree u (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hu)))
      have hhi_eq := ih hi hhi (lt_trans hhi hj) x y fun u hu =>
        hagree u (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hu)))
      rw [hv_eq, hlo_eq, hhi_eq]
    · rw [hnd] at ha hagree
      obtain ⟨hiL, hiR⟩ := ha
      dsimp only [oneNBPNodeVars] at hagree
      rw [hpre iL hiL, hpre iR hiR] at hagree
      dsimp only [OneNBPNode.evalStep]
      have hL_eq := ih iL hiL (lt_trans hiL hj) x y fun u hu =>
        hagree u (List.mem_append.mpr (Or.inl hu))
      have hR_eq := ih iR hiR (lt_trans hiR hj) x y fun u hu =>
        hagree u (List.mem_append.mpr (Or.inr hu))
      rw [hL_eq, hR_eq]

private lemma evalOneNBPNodes_indep_of_not_mem {m : ℕ} {N : OneNBP m}
    (hwf : WellFormedOneNBP N = true) {j : ℕ} (hj : j < N.nodes.length)
    {w : Fin m} (hnin : w ∉ (oneNBPQueriedRun [] N.nodes).getD j [])
    (x : Assignment m) (b : Bool) :
    (evalOneNBPNodes (Function.update x w b) N.nodes []).getD j false =
      (evalOneNBPNodes x N.nodes []).getD j false :=
  evalOneNBPNodes_agree_of_queried hwf j hj _ _ fun v hv => by
    have hne : v ≠ w := fun h => hnin (h ▸ hv)
    simp [Function.update_of_ne hne]

private lemma detOneNBP_parityOn4_step {N : OneNBP 4} (hwf : WellFormedOneNBP N = true)
    (hdet : N.isDet = true) :
    ∀ (idx : ℕ), idx < N.nodes.length →
      ∀ (S : Finset (Fin 4)) (c : ZMod 2), S.Nonempty →
        (∀ x : Assignment 4, (evalOneNBPNodes x N.nodes []).getD idx false = parityOn4 S c x) →
        ∃ i ≤ idx, ∃ v ∈ S, ∃ lo hi : ℕ,
          lo < i ∧ hi < i ∧ N.nodes.getD i .falseSink = .branch v lo hi ∧
          (∀ x : Assignment 4,
            (evalOneNBPNodes x N.nodes []).getD i false = parityOn4 S c x) ∧
          (∀ x : Assignment 4,
            (evalOneNBPNodes x N.nodes []).getD lo false = parityOn4 (S.erase v) c x) ∧
          (∀ x : Assignment 4,
            (evalOneNBPNodes x N.nodes []).getD hi false = parityOn4 (S.erase v) (c - 1) x) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx S c hS hev
    have hnd_det : (N.nodes.getD idx .falseSink).isDet = true := by
      have hget : N.nodes.getD idx .falseSink = N.nodes[idx] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [hget]
      exact (List.all_eq_true.mp hdet) N.nodes[idx] (List.getElem_mem hidx)
    have hwf_idx := (wellFormedOneNBP_iff.mp hwf).2 idx hidx
    rcases hnd : N.nodes.getD idx .falseSink with _ | _ | ⟨w, l, h⟩ | ⟨iL, iR⟩
    · exfalso
      obtain ⟨v₀, hv₀⟩ := hS
      let x₀ : Assignment 4 := fun _ => false
      have h0 := hev x₀
      have h1 := hev (Function.update x₀ v₀ true)
      rw [evalOneNBPNodes_getD_step _ hwf hidx, hnd] at h0 h1
      dsimp only [OneNBPNode.evalStep] at h0 h1
      rw [parityOn4_update_mem hv₀] at h1
      dsimp only [parityOn4] at h0 h1
      have hs1 : ∑ i ∈ S, boolToZMod2 (x₀ i) = 0 := Finset.sum_eq_zero fun _ _ => rfl
      have hs2 : ∑ i ∈ S.erase v₀, boolToZMod2 (x₀ i) = 0 := Finset.sum_eq_zero fun _ _ => rfl
      rw [hs1] at h0; rw [hs2] at h1
      have hb1 : boolToZMod2 true = 1 := rfl
      rw [hb1] at h1
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
    · exfalso
      obtain ⟨v₀, hv₀⟩ := hS
      let x₀ : Assignment 4 := fun _ => false
      have h0 := hev x₀
      have h1 := hev (Function.update x₀ v₀ true)
      rw [evalOneNBPNodes_getD_step _ hwf hidx, hnd] at h0 h1
      dsimp only [OneNBPNode.evalStep] at h0 h1
      rw [parityOn4_update_mem hv₀] at h1
      dsimp only [parityOn4] at h0 h1
      have hs1 : ∑ i ∈ S, boolToZMod2 (x₀ i) = 0 := Finset.sum_eq_zero fun _ _ => rfl
      have hs2 : ∑ i ∈ S.erase v₀, boolToZMod2 (x₀ i) = 0 := Finset.sum_eq_zero fun _ _ => rfl
      rw [hs1] at h0; rw [hs2] at h1
      have hb1 : boolToZMod2 true = 1 := rfl
      rw [hb1] at h1
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact absurd h1 (by decide)
      · exact absurd h0 (by decide)
    · rw [hnd] at hwf_idx
      obtain ⟨hl, hh, hwl, hwh⟩ := hwf_idx
      have hl_lt : l < N.nodes.length := lt_trans hl hidx
      have hh_lt : h < N.nodes.length := lt_trans hh hidx
      by_cases hwS : w ∈ S
      · refine ⟨idx, le_rfl, w, hwS, l, h, hl, hh, hnd, hev, fun x => ?_, fun x => ?_⟩
        · have hx := hev (Function.update x w false)
          rw [evalOneNBPNodes_getD_step _ hwf hidx, hnd] at hx
          dsimp only [OneNBPNode.evalStep] at hx
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte] at hx
          rw [evalOneNBPNodes_indep_of_not_mem hwf hl_lt hwl,
            parityOn4_update_mem hwS] at hx
          simpa [boolToZMod2] using hx
        · have hx := hev (Function.update x w true)
          rw [evalOneNBPNodes_getD_step _ hwf hidx, hnd] at hx
          dsimp only [OneNBPNode.evalStep] at hx
          simp only [Function.update_self, ↓reduceIte] at hx
          rw [evalOneNBPNodes_indep_of_not_mem hwf hh_lt hwh,
            parityOn4_update_mem hwS] at hx
          exact hx
      · have hev_l : ∀ x : Assignment 4,
            (evalOneNBPNodes x N.nodes []).getD l false = parityOn4 S c x := by
          intro x
          have hx := hev (Function.update x w false)
          rw [evalOneNBPNodes_getD_step _ hwf hidx, hnd] at hx
          dsimp only [OneNBPNode.evalStep] at hx
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte] at hx
          rw [evalOneNBPNodes_indep_of_not_mem hwf hl_lt hwl,
            parityOn4_update_notMem hwS] at hx
          exact hx
        obtain ⟨i, hi_le, v, hv, lo, hi, hlo, hhi, hndi, hev_i, hev_lo, hev_hi⟩ :=
          ih l hl hl_lt S c hS hev_l
        exact ⟨i, hi_le.trans (Nat.le_of_lt hl), v, hv, lo, hi, hlo, hhi, hndi,
          hev_i, hev_lo, hev_hi⟩
    · rw [hnd] at hnd_det
      simp [OneNBPNode.isDet] at hnd_det

private lemma detOneNBP_parityOn4_branch_node {N : OneNBP 4} (hwf : WellFormedOneNBP N = true)
    (hdet : N.isDet = true) {idx : ℕ} (hidx : idx < N.nodes.length)
    {S : Finset (Fin 4)} (hS : S.Nonempty) (c : ZMod 2)
    (hev : ∀ x : Assignment 4, (evalOneNBPNodes x N.nodes []).getD idx false = parityOn4 S c x) :
    ∃ i < N.nodes.length, ∃ v ∈ S, ∃ lo hi : ℕ,
      (∀ x : Assignment 4, (evalOneNBPNodes x N.nodes []).getD i false = parityOn4 S c x) ∧
      (∀ x : Assignment 4, (evalOneNBPNodes x N.nodes []).getD lo false = parityOn4 (S.erase v) c x) ∧
      (∀ x : Assignment 4, (evalOneNBPNodes x N.nodes []).getD hi false = parityOn4 (S.erase v) (c - 1) x) ∧
      lo < N.nodes.length ∧ hi < N.nodes.length ∧
      (∃ v' lo' hi', N.nodes.getD i .falseSink = .branch v' lo' hi') := by
  obtain ⟨i, hi_le, v, hv, lo, hi, hlo, hhi, hndi, hi_ev, hlo_ev, hhi_ev⟩ :=
    detOneNBP_parityOn4_step hwf hdet idx hidx S c hS hev
  have hi_lt : i < N.nodes.length := lt_of_le_of_lt hi_le hidx
  exact ⟨i, hi_lt, v, hv, lo, hi, hi_ev, hlo_ev, hhi_ev, lt_trans hlo hi_lt, lt_trans hhi hi_lt,
    ⟨v, lo, hi, hndi⟩⟩

private lemma list_map_finRange_getElem {α : Type*} (xs : List α) :
    (List.finRange xs.length).map (fun i => xs[i]) = xs :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private lemma list_distinct_branch_indices_le {m : ℕ} (N : OneNBP m) (B : Finset ℕ)
    (p : OneNBPNode m → Bool)
    (hB : ∀ i ∈ B, i < N.nodes.length ∧ p (N.nodes.getD i .falseSink) = true) :
    B.card ≤ (N.nodes.filter p).length := by
  by_cases hBne : B.Nonempty
  · obtain ⟨j0, hj0⟩ := hBne
    have hfilt_eq : (N.nodes.filter p).length =
        ((List.finRange N.nodes.length).filter fun i : Fin N.nodes.length => p N.nodes[i]).length := by
      conv_lhs => rw [← list_map_finRange_getElem N.nodes]
      rw [List.filter_map, List.length_map]
      rfl
    rw [hfilt_eq]
    have hnd : ((List.finRange N.nodes.length).filter
        fun i : Fin N.nodes.length => p N.nodes[i]).Nodup :=
      (List.nodup_finRange N.nodes.length).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card_of_injOn (fun i => if hi : i < N.nodes.length then ⟨i, hi⟩
        else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (hB j0 hj0).1⟩) ?_ ?_
    · intro i hi
      obtain ⟨hlt, hp_i⟩ := hB i hi
      simp only [hlt, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, true_and]
      have hget : N.nodes.getD i .falseSink = N.nodes[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      change p N.nodes[i] = true
      rw [← hget]
      exact hp_i
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (hB i₁ hi₁).1
      have h2 := (hB i₂ hi₂).1
      simp only [h1, h2, ↓reduceDIte] at heq
      exact Fin.mk.inj heq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.card_empty]
    exact Nat.zero_le _

/-- **`[GI17-E4]` `PARITY_4` Deterministic `1-BP` Lower Bound (`Corollary 19` Erratum):**
Every deterministic syntactic read-once branching program (`WellFormedOneNBP N = true`, `N.isDet = true`)
computing `parity4` has at least `7` internal `.branch` nodes and at least `9` total nodes (`9 > 7 > 4 + 2 = 6`),
refuting the false `k + 2` upper bound of Corollary 19 (`[GI17-E4]`). -/
theorem parity4_branch_lower_bound {N : OneNBP 4} (hwf : WellFormedOneNBP N = true)
    (hdet : N.isDet = true) (hev : ∀ x : Assignment 4, evalOneNBP N x = parity4 x) :
    7 ≤ (N.nodes.filter fun nd => match nd with | .branch _ _ _ => true | _ => false).length ∧
    9 ≤ N.size ∧ 6 < N.size := by
  have hroot_lt : N.root < N.nodes.length := (wellFormedOneNBP_iff.mp hwf).1
  let S4 : Finset (Fin 4) := Finset.univ
  have hev4 : ∀ x : Assignment 4,
      (evalOneNBPNodes x N.nodes []).getD N.root false = parityOn4 S4 1 x := fun x =>
    (hev x).trans (parity4_eq_parityOn4 x)
  obtain ⟨i4, hi4_lt, v4, _, l3, h3, hi4_ev, hl3_ev, hh3_ev, hl3_lt, hh3_lt, hbr4⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hroot_lt ⟨0, Finset.mem_univ _⟩ 1 hev4
  let S3 : Finset (Fin 4) := S4.erase v4
  have hS3_card : S3.card = 3 := by
    dsimp [S3, S4]; rw [Finset.card_erase_of_mem (Finset.mem_univ v4), Finset.card_univ]; decide
  have hS3_ne : S3.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i3a, hi3a_lt, v3, hv3, l2, h2, hi3a_ev, hl2_ev, hh2_ev, hl2_lt, hh2_lt, hbr3a⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hl3_lt hS3_ne 1 hl3_ev
  obtain ⟨i3b, hi3b_lt, _, _, _, _, hi3b_ev, _, _, _, _, hbr3b⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hh3_lt hS3_ne (1 - 1) hh3_ev
  let S2 : Finset (Fin 4) := S3.erase v3
  have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem hv3, hS3_card]
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i2a, hi2a_lt, v2, hv2, l1, h1, hi2a_ev, hl1_ev, hh1_ev, hl1_lt, hh1_lt, hbr2a⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hl2_lt hS2_ne 1 hl2_ev
  obtain ⟨i2b, hi2b_lt, _, _, _, _, hi2b_ev, _, _, _, _, hbr2b⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hh2_lt hS2_ne (1 - 1) hh2_ev
  let S1 : Finset (Fin 4) := S2.erase v2
  have hS1_card : S1.card = 1 := by rw [Finset.card_erase_of_mem hv2, hS2_card]
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i1a, hi1a_lt, v1, hv1, l0, h0, hi1a_ev, hl0_ev, hh0_ev, hl0_lt, hh0_lt, hbr1a⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hl1_lt hS1_ne 1 hl1_ev
  obtain ⟨i1b, hi1b_lt, _, _, _, _, hi1b_ev, _, _, _, _, hbr1b⟩ :=
    detOneNBP_parityOn4_branch_node hwf hdet hh1_lt hS1_ne (1 - 1) hh1_ev
  let S0 : Finset (Fin 4) := S1.erase v1
  have hS0_card : S0.card = 0 := by rw [Finset.card_erase_of_mem hv1, hS1_card]
  have hne_fn : ∀ {a b : ℕ} {Sa Sb : Finset (Fin 4)} {ca cb : ZMod 2},
      (∀ x, (evalOneNBPNodes x N.nodes []).getD a false = parityOn4 Sa ca x) →
      (∀ x, (evalOneNBPNodes x N.nodes []).getD b false = parityOn4 Sb cb x) →
      (Sa.card ≠ Sb.card ∨ ca ≠ cb) → a ≠ b := by
    intro a b Sa Sb ca cb ha hb hdiff heq
    subst heq
    obtain ⟨hS, hc⟩ := parityOn4_eq_imp_eq (fun x => (ha x).symm.trans (hb x))
    rcases hdiff with hcard | hce
    · exact hcard (congrArg Finset.card hS)
    · exact hce hc
  have h10 : (1 : ZMod 2) ≠ (1 - 1 : ZMod 2) := by decide
  have hS4_card : S4.card = 4 := Finset.card_fin 4
  have hne_c : ∀ {a b : ℕ} {Sa Sb : Finset (Fin 4)} {ca cb : ZMod 2} {m n : ℕ},
      (∀ x, (evalOneNBPNodes x N.nodes []).getD a false = parityOn4 Sa ca x) →
      (∀ x, (evalOneNBPNodes x N.nodes []).getD b false = parityOn4 Sb cb x) →
      Sa.card = m → Sb.card = n → m ≠ n → a ≠ b :=
    fun ha hb hm hn hne => hne_fn ha hb (Or.inl (by rw [hm, hn]; exact hne))
  let B : Finset ℕ := {i4, i3a, i3b, i2a, i2b, i1a, i1b}
  have hi4_nin : i4 ∉ ({i3a, i3b, i2a, i2b, i1a, i1b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_c hi4_ev hi3a_ev hS4_card hS3_card (by decide),
      hne_c hi4_ev hi3b_ev hS4_card hS3_card (by decide),
      hne_c hi4_ev hi2a_ev hS4_card hS2_card (by decide),
      hne_c hi4_ev hi2b_ev hS4_card hS2_card (by decide),
      hne_c hi4_ev hi1a_ev hS4_card hS1_card (by decide),
      hne_c hi4_ev hi1b_ev hS4_card hS1_card (by decide)⟩
  have hi3a_nin : i3a ∉ ({i3b, i2a, i2b, i1a, i1b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_fn hi3a_ev hi3b_ev (Or.inr h10),
      hne_c hi3a_ev hi2a_ev hS3_card hS2_card (by decide),
      hne_c hi3a_ev hi2b_ev hS3_card hS2_card (by decide),
      hne_c hi3a_ev hi1a_ev hS3_card hS1_card (by decide),
      hne_c hi3a_ev hi1b_ev hS3_card hS1_card (by decide)⟩
  have hi3b_nin : i3b ∉ ({i2a, i2b, i1a, i1b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_c hi3b_ev hi2a_ev hS3_card hS2_card (by decide),
      hne_c hi3b_ev hi2b_ev hS3_card hS2_card (by decide),
      hne_c hi3b_ev hi1a_ev hS3_card hS1_card (by decide),
      hne_c hi3b_ev hi1b_ev hS3_card hS1_card (by decide)⟩
  have hi2a_nin : i2a ∉ ({i2b, i1a, i1b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_fn hi2a_ev hi2b_ev (Or.inr h10),
      hne_c hi2a_ev hi1a_ev hS2_card hS1_card (by decide),
      hne_c hi2a_ev hi1b_ev hS2_card hS1_card (by decide)⟩
  have hi2b_nin : i2b ∉ ({i1a, i1b} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_c hi2b_ev hi1a_ev hS2_card hS1_card (by decide),
      hne_c hi2b_ev hi1b_ev hS2_card hS1_card (by decide)⟩
  have hi1a_nin : i1a ∉ ({i1b} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact hne_fn hi1a_ev hi1b_ev (Or.inr h10)
  have hB_card : B.card = 7 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem hi4_nin, Finset.card_insert_of_notMem hi3a_nin,
      Finset.card_insert_of_notMem hi3b_nin, Finset.card_insert_of_notMem hi2a_nin,
      Finset.card_insert_of_notMem hi2b_nin, Finset.card_insert_of_notMem hi1a_nin,
      Finset.card_singleton]
  have hB_mem : ∀ i ∈ B, i < N.nodes.length ∧ ∃ v lo hi, N.nodes.getD i .falseSink = .branch v lo hi := by
    intro i hi
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hi4_lt, hbr4⟩
    · exact ⟨hi3a_lt, hbr3a⟩
    · exact ⟨hi3b_lt, hbr3b⟩
    · exact ⟨hi2a_lt, hbr2a⟩
    · exact ⟨hi2b_lt, hbr2b⟩
    · exact ⟨hi1a_lt, hbr1a⟩
    · exact ⟨hi1b_lt, hbr1b⟩
  let isBr : OneNBPNode 4 → Bool := fun nd => match nd with | .branch _ _ _ => true | _ => false
  have hB_br : ∀ i ∈ B, i < N.nodes.length ∧ isBr (N.nodes.getD i .falseSink) = true := by
    intro i hi
    obtain ⟨hlt, v, lo, hi_b, hnd_i⟩ := hB_mem i hi
    exact ⟨hlt, by dsimp only [isBr]; rw [hnd_i]⟩
  have h7 : 7 ≤ (N.nodes.filter isBr).length := by
    have hle := list_distinct_branch_indices_le N B isBr hB_br
    rw [hB_card] at hle
    exact hle
  let B9 : Finset ℕ := insert l0 (insert h0 B)
  have hl0_nin : l0 ∉ insert h0 B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_fn hl0_ev hh0_ev (Or.inr h10),
      hne_c hl0_ev hi4_ev hS0_card hS4_card (by decide),
      hne_c hl0_ev hi3a_ev hS0_card hS3_card (by decide),
      hne_c hl0_ev hi3b_ev hS0_card hS3_card (by decide),
      hne_c hl0_ev hi2a_ev hS0_card hS2_card (by decide),
      hne_c hl0_ev hi2b_ev hS0_card hS2_card (by decide),
      hne_c hl0_ev hi1a_ev hS0_card hS1_card (by decide),
      hne_c hl0_ev hi1b_ev hS0_card hS1_card (by decide)⟩
  have hh0_nin : h0 ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_c hh0_ev hi4_ev hS0_card hS4_card (by decide),
      hne_c hh0_ev hi3a_ev hS0_card hS3_card (by decide),
      hne_c hh0_ev hi3b_ev hS0_card hS3_card (by decide),
      hne_c hh0_ev hi2a_ev hS0_card hS2_card (by decide),
      hne_c hh0_ev hi2b_ev hS0_card hS2_card (by decide),
      hne_c hh0_ev hi1a_ev hS0_card hS1_card (by decide),
      hne_c hh0_ev hi1b_ev hS0_card hS1_card (by decide)⟩
  have hB9_card : B9.card = 9 := by
    dsimp only [B9]
    rw [Finset.card_insert_of_notMem hl0_nin, Finset.card_insert_of_notMem hh0_nin, hB_card]
  have hB9_sub : B9 ⊆ Finset.range N.nodes.length := by
    intro i hi
    simp only [B9, Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hiB
    · exact Finset.mem_range.mpr hl0_lt
    · exact Finset.mem_range.mpr hh0_lt
    · exact Finset.mem_range.mpr (hB_mem i hiB).1
  have h9 : 9 ≤ N.size := by
    have hle := Finset.card_le_card hB9_sub
    rw [hB9_card, Finset.card_range] at hle
    exact hle
  exact ⟨h7, h9, by omega⟩

/-- **`[GI17-E5]` Minimality-Free Trace Split Safety (`[P2-GI17-SPLIT]`):**
For any (possibly non-minimal or redundant) `WellFormedOneNBP N` computing satisfiable `TS_{G, σ}`,
every satisfying assignment `x` yields an exact `l`-variable prefix/suffix trace split at any
`l ≤ G.numE` (`splitTraceAtCount`) and satisfies `arbitrary_graph_oneNBP_lb`. -/
theorem glinskih_itsykson_nonminimal_split_safe {G : UrqGraph} {σ : VertexCharge G.numV}
    (hn : 0 < G.numV) (hconn : G.IsConnected)
    (hsat : ∃ x : Assignment G.numE, evalTseitin G σ x = true)
    {N : OneNBP G.numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x)
    {l : ℕ} (hl : l ≤ G.numE) :
    (∀ x : Assignment G.numE, evalTseitin G σ x = true →
      ∃ (mid : ℕ) (qs₁ qs₂ : List (Fin G.numE))
        (pre : OneNBPPrefix N N.root mid qs₁) (suf : OneNBPTrace N mid qs₂),
        qs₁.Nodup ∧ qs₁.length = l ∧ qs₂.length = G.numE - l ∧
        mid < N.size ∧ pre.accepts x = true ∧ suf.accepts x = true) ∧
    2 ^ (G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
      maxComponentsAfterDeleting G l) ≤ N.size := by
  refine ⟨fun x hx => ?_, arbitrary_graph_oneNBP_lb hn hconn hsat hwf hev hl⟩
  have hevx : evalOneNBP N x = true := (hev x).trans hx
  obtain ⟨qs, tr, hacc⟩ := extractAcceptingTrace hwf x hevx
  obtain ⟨hnd, hlen, _⟩ := oneNBPTrace_queries_all_edges hwf hev tr hacc
  have hfilt : ∀ xs : List (Fin G.numE), xs.filter (fun _ => true) = xs := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  obtain ⟨mid, qs₁, qs₂, pre, suf, ⟨hsp, hcnt, hmid_lt, hacc2⟩⟩ :=
    splitTraceAtCount (fun _ => true) tr l (by rw [hfilt, hlen]; exact hl)
  have hq1_len : qs₁.length = l := by rwa [hfilt] at hcnt
  have hq1_nd : qs₁.Nodup := by rw [hsp] at hnd; exact (List.nodup_append.mp hnd).1
  have hq2_len : qs₂.length = G.numE - l := by
    have := congrArg List.length hsp; rw [hlen, List.length_append, hq1_len] at this; omega
  exact ⟨mid, qs₁, qs₂, pre, suf, hq1_nd, hq1_len, hq2_len, hmid_lt, hacc2 x hacc⟩

/-- **`[GI17-E6]` Integer Truncation Monotonicity (`Claim 12`):**
For every `n : ℕ`, `2 * (n / 4) ≤ n / 2`; hence whenever `k - 1 ≤ n / 4`, we have
`k - 1 ≤ n / 2 - (k - 1)` cleanly under integer division. -/
theorem glinskih_itsykson_trunc_halves_mono :
    ∀ n : ℕ, 2 * (n / 4) ≤ n / 2 ∧
      ∀ k : ℕ, k - 1 ≤ n / 4 → k - 1 ≤ n / 2 - (k - 1) := by
  intro n
  refine ⟨by omega, fun k hk => by omega⟩

/-! ## Section 3: Clocked `BinaryMachine` `BMDecidableInP`, Model Separation, & 4 Barriers -/

section ClockedAndBarriers

open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn BMPolyTimeFn BMDecidableInP evalTransducer haltWordOutput isHaltConfig
   tapeWord readTapePrefix corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_comp
   core_pair core_eq core_ite core_iteBool core_fst core_fst_of core_snd core_snd_of
   core_isNil_of core_loopBits_bounded)
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord pairWord_length
   fstWord_length_le sndWord_length_le encodeWordList length_le_encodeWordList)

private theorem evaluate_of_evalTransducer_singleton {p : PNP.BinaryMachine.Program} {x : Word}
    {fuel : Nat} {b : Bool} (h : evalTransducer p x fuel = some [b]) :
    PNP.BinaryMachine.evaluate p x fuel = some b := by
  unfold evalTransducer haltWordOutput isHaltConfig at h
  unfold PNP.BinaryMachine.evaluate PNP.BinaryMachine.haltOutput
  set c := (PNP.BinaryMachine.boundedRun p fuel (PNP.BinaryMachine.initial x)).1
  cases hl : PNP.BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        have hhead : c.2.2.1 = some b := by
          unfold tapeWord at h
          cases hh : c.2.2.1 with
          | none => simp [hh, readTapePrefix] at h
          | some b' => simp only [hh, readTapePrefix, List.cons.injEq] at h; rw [h.1]
        simp [h0, hhead]
      · simp [h0] at h

/-- Self-delimiting binary encoding of a Tseitin instance `(G, σ)` and edge assignment `x` as
`pairWord chargesW edgesW`, using unary vertex tags. -/
def encodeTseitinInstance (G : UrqGraph) (σ : VertexCharge G.numV)
    (x : Assignment G.numE) : Word :=
  let chargesW := encodeWordList ((List.finRange G.numV).map fun v =>
    pairWord (List.replicate v.val true) [zmod2ToBool (σ v)])
  let edgesW := encodeWordList ((List.finRange G.numE).map fun e =>
    pairWord (List.replicate (G.endpoints e).1.val true)
      (pairWord (List.replicate (G.endpoints e).2.val true) [x e]))
  pairWord chargesW edgesW

private def tseitinEdgeStep (_ : Bool) (acc u : Word) : Word :=
  let rem := fstWord acc
  let par := sndWord acc
  if rem.isEmpty then acc
  else
    let vW := fstWord u
    let item := fstWord rem
    let eU := fstWord item
    let eV := fstWord (sndWord item)
    let eBit := (sndWord (sndWord item)).head? == some true
    let inc := (eU == vW) || (eV == vW)
    let curP := par.head? == some true
    let nextP := xor curP (if inc then eBit else false)
    pairWord (sndWord rem) [nextP]

private lemma core_tseitinEdgeStep :
    CorePolyTimeFn (fun p =>
      tseitinEdgeStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hpar := core_snd_of hacc
  have hvW := core_fst_of hu
  have hitem := core_fst_of hrem
  have heU := core_fst_of hitem
  have heV := core_fst_of (core_snd_of hitem)
  have heBitW := core_snd_of (core_snd_of hitem)
  have hincW := core_ite (core_eq heU hvW) (core_const [true]) (core_eq heV hvW)
  have heBitBool := core_ite heBitW (core_const [true]) (core_const [false])
  have hflip := core_ite hincW heBitBool (core_const [false])
  have hnextP := core_ite hflip
    (core_ite hpar (core_const [false]) (core_const [true]))
    (core_ite hpar (core_const [true]) (core_const [false]))
  exact (core_ite (core_isNil_of hrem) hacc (core_pair (core_snd_of hrem) hnextP)).of_eq
    fun p => by
      dsimp only [tseitinEdgeStep]
      cases (fstWord (fstWord (sndWord p))).isEmpty
      · by_cases h1 : fstWord (fstWord (fstWord (fstWord (sndWord p)))) = fstWord (sndWord (sndWord p)) <;>
          by_cases h2 : fstWord (sndWord (fstWord (fstWord (fstWord (sndWord p))))) =
            fstWord (sndWord (sndWord p)) <;>
          cases ((sndWord (sndWord (fstWord (fstWord (fstWord (sndWord p)))))).head? == some true) <;>
          cases ((sndWord (fstWord (sndWord p))).head? == some true) <;>
          simp [*]
      · simp

private def tseitinCheckVertexPair (u : Word) : Word :=
  sndWord ((sndWord u).foldl (fun a b => tseitinEdgeStep b a u) (pairWord (sndWord u) [false]))

private lemma core_tseitinCheckVertexPair : CorePolyTimeFn tseitinCheckVertexPair := by
  let P : Word → Word → Prop := fun u acc =>
    ∃ (rem : Word) (b : Bool), acc = pairWord rem [b] ∧ rem.length ≤ (sndWord u).length
  have hfold := core_loopBits_bounded core_snd (core_pair core_snd (core_const [false]))
    core_tseitinEdgeStep P 4 1
    (fun u => ⟨sndWord u, false, rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, b, hacc, hlen⟩ => by
      subst hacc
      have hlen_acc : (pairWord rem [b]).length ≤ 4 * (u.length + 1) ^ 1 := by
        have hsu := sndWord_length_le u
        rw [pairWord_length, List.length_singleton, Nat.pow_one]
        omega
      refine ⟨hlen_acc, ?_⟩
      cases hnil : rem.isEmpty with
      | true => exact ⟨rem, b, by simp [tseitinEdgeStep, hnil], hlen⟩
      | false =>
          let item := fstWord rem
          let inc := (fstWord item == fstWord u) || (fstWord (sndWord item) == fstWord u)
          let b' := xor b (if inc then (sndWord (sndWord item)).head? == some true else false)
          refine ⟨sndWord rem, b', ?_, le_trans (sndWord_length_le rem) hlen⟩
          dsimp only [tseitinEdgeStep]
          simp only [fstWord_pairWord, sndWord_pairWord, hnil, Bool.false_eq_true, ↓reduceIte]
          have hpb : ([b].head? == some true) = b := by cases b <;> rfl
          rw [hpb])
  exact core_snd_of hfold

private def tseitinOuterStep (_ : Bool) (acc u : Word) : Word :=
  let rem := fstWord acc
  let ok := sndWord acc
  if rem.isEmpty then acc
  else
    let chItem := fstWord rem
    let vW := fstWord chItem
    let tgtB := (sndWord chItem).head? == some true
    let vPar := (tseitinCheckVertexPair (pairWord vW (sndWord u))).head? == some true
    let vOk := vPar == tgtB
    let okNext := (ok.head? == some true) && vOk
    pairWord (sndWord rem) [okNext]

private lemma core_tseitinOuterStep :
    CorePolyTimeFn (fun p =>
      tseitinOuterStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hok := core_snd_of hacc
  have hch := core_fst_of hrem
  have hvW := core_fst_of hch
  have htgt := core_ite (core_snd_of hch) (core_const [true]) (core_const [false])
  have hvParW := core_comp core_tseitinCheckVertexPair (core_pair hvW (core_snd_of hu))
  have hvPar := core_ite hvParW (core_const [true]) (core_const [false])
  have hvOk := core_eq hvPar htgt
  have hokNext := core_ite hok hvOk (core_const [false])
  exact (core_ite (core_isNil_of hrem) hacc (core_pair (core_snd_of hrem) hokNext)).of_eq
    fun p => by
      dsimp only [tseitinOuterStep]
      cases (fstWord (fstWord (sndWord p))).isEmpty
      · cases ((sndWord (fstWord (sndWord p))).head? == some true) <;>
          cases ((tseitinCheckVertexPair (pairWord (fstWord (fstWord (fstWord (fstWord (sndWord p)))))
            (sndWord (sndWord (sndWord p))))).head? == some true) <;>
          cases ((sndWord (fstWord (fstWord (fstWord (sndWord p))))).head? == some true) <;>
          simp
      · simp

/-- Uniform polynomial-time Boolean Tseitin evaluator on encoded `(G, σ, x)` words. -/
def evalTseitinWord (w : Word) : Bool :=
  (sndWord ((fstWord w).foldl (fun a b => tseitinOuterStep b a w)
    (pairWord (fstWord w) [true]))).head? == some true

private lemma core_evalTseitinWord : CorePolyTimeFn (fun w => [evalTseitinWord w]) := by
  let P : Word → Word → Prop := fun u acc =>
    ∃ (rem : Word) (b : Bool), acc = pairWord rem [b] ∧ rem.length ≤ (fstWord u).length
  have hfold := core_loopBits_bounded core_fst (core_pair core_fst (core_const [true]))
    core_tseitinOuterStep P 4 1
    (fun u => ⟨fstWord u, true, rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, b, hacc, hlen⟩ => by
      subst hacc
      have hlen_acc : (pairWord rem [b]).length ≤ 4 * (u.length + 1) ^ 1 := by
        have hfu := fstWord_length_le u
        rw [pairWord_length, List.length_singleton, Nat.pow_one]
        omega
      refine ⟨hlen_acc, ?_⟩
      cases hnil : rem.isEmpty with
      | true => exact ⟨rem, b, by simp [tseitinOuterStep, hnil], hlen⟩
      | false =>
          let chItem := fstWord rem
          let tgtB := (sndWord chItem).head? == some true
          let vPar := (tseitinCheckVertexPair (pairWord (fstWord chItem) (sndWord u))).head? == some true
          let b' := b && (vPar == tgtB)
          refine ⟨sndWord rem, b', ?_, le_trans (sndWord_length_le rem) hlen⟩
          dsimp only [tseitinOuterStep]
          simp only [fstWord_pairWord, sndWord_pairWord, hnil, Bool.false_eq_true, ↓reduceIte]
          have hpb : ([b].head? == some true) = b := by cases b <;> rfl
          rw [hpb])
  exact (core_ite (core_snd_of hfold) (core_const [true]) (core_const [false])).of_eq fun w => by
    dsimp only [evalTseitinWord]
    cases ((sndWord ((fstWord w).foldl (fun a b => tseitinOuterStep b a w)
      (pairWord (fstWord w) [true]))).head? == some true) <;> rfl

private def boolXorListLoc {m : ℕ} (x : Assignment m) : List (Fin m) → Bool
  | [] => false
  | e :: es => xor (x e) (boolXorListLoc x es)

private lemma foldl_tseitinEdgeStep_spec (G : UrqGraph) (x : Assignment G.numE)
    (v : Fin G.numV) (u : Word) (hu : fstWord u = List.replicate v.val true) :
    ∀ (xs : List Bool) (es : List (Fin G.numE)) (p : Bool), es.length ≤ xs.length →
      xs.foldl (fun a b => tseitinEdgeStep b a u)
        (pairWord (encodeWordList (es.map fun e =>
          pairWord (List.replicate (G.endpoints e).1.val true)
            (pairWord (List.replicate (G.endpoints e).2.val true) [x e]))) [p]) =
      pairWord [] [xor p (boolXorListLoc x (es.filter fun e => decide (G.incident v e)))] := by
  intro xs
  induction xs with
  | nil =>
      intro es p hle
      have hnil : es = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hle)
      subst hnil
      simp [encodeWordList, boolXorListLoc]
  | cons b xs ih =>
      intro es p hle
      dsimp only [List.foldl_cons]
      cases es with
      | nil =>
          have hst : tseitinEdgeStep b (pairWord (encodeWordList []) [p]) u = pairWord [] [p] := by
            simp [tseitinEdgeStep, encodeWordList]
          simp only [List.map_nil]
          rw [hst]
          have hih := ih [] p (Nat.zero_le _)
          simp only [List.map_nil, List.filter_nil] at hih ⊢
          exact hih
      | cons e rest =>
          let eItem := pairWord (List.replicate (G.endpoints e).1.val true)
            (pairWord (List.replicate (G.endpoints e).2.val true) [x e])
          let restW := encodeWordList (rest.map fun e' =>
            pairWord (List.replicate (G.endpoints e').1.val true)
              (pairWord (List.replicate (G.endpoints e').2.val true) [x e']))
          have hne : (pairWord eItem restW).isEmpty = false := by
            have hpos : 0 < (pairWord eItem restW).length := by rw [pairWord_length]; omega
            cases hp : pairWord eItem restW with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          have hinc_eq : ((List.replicate (G.endpoints e).1.val true == List.replicate v.val true) ||
              (List.replicate (G.endpoints e).2.val true == List.replicate v.val true)) =
              decide (G.incident v e) := by
            have hr : ∀ a b : Fin G.numV,
                (List.replicate a.val true == List.replicate b.val true) = decide (a = b) := fun a b => by
              rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
              exact ⟨fun h => Fin.ext (by simpa using congrArg List.length h), fun h => by rw [h]⟩
            rw [hr, hr, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
              decide_eq_true_eq]
          have hstep : tseitinEdgeStep b (pairWord (pairWord eItem restW) [p]) u =
              pairWord restW [xor p (if G.incident v e then x e else false)] := by
            dsimp only [tseitinEdgeStep]
            rw [fstWord_pairWord, sndWord_pairWord, hne]
            simp only [Bool.false_eq_true, ↓reduceIte, hu, eItem, fstWord_pairWord, sndWord_pairWord,
              hinc_eq]
            have hhead1 : ([x e].head? == some true) = x e := by cases x e <;> rfl
            have hhead2 : ([p].head? == some true) = p := by cases p <;> rfl
            rw [hhead1, hhead2]
            by_cases hinc : G.incident v e <;> simp [hinc]
          change xs.foldl (fun a b => tseitinEdgeStep b a u)
            (tseitinEdgeStep b (pairWord (pairWord eItem restW) [p]) u) = _
          rw [hstep, ih rest _ (by simp at hle; omega)]
          rw [List.filter_cons]
          by_cases hinc : G.incident v e
          · simp [hinc, boolXorListLoc]
          · simp [hinc]

private lemma boolXorListLoc_filter_eq_vertexParity (G : UrqGraph) (x : Assignment G.numE)
    (v : Fin G.numV) :
    boolToZMod2 (boolXorListLoc x ((List.finRange G.numE).filter fun e => decide (G.incident v e))) =
      vertexParity G (assignToEdgeAssign x) v := by
  have hgen : ∀ es : List (Fin G.numE), es.Nodup →
      boolToZMod2 (boolXorListLoc x (es.filter fun e => decide (G.incident v e))) =
        ∑ e ∈ es.toFinset with G.incident v e, boolToZMod2 (x e) := by
    intro es hnd
    induction es with
    | nil => simp [boolXorListLoc, boolToZMod2]
    | cons e es ih =>
        obtain ⟨hnin, hes⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        by_cases hinc : G.incident v e
        · simp only [decide_eq_true hinc, ↓reduceIte, boolXorListLoc]
          have hf_eq : ((e :: es).toFinset.filter fun e' => G.incident v e') =
              insert e (es.toFinset.filter fun e' => G.incident v e') := by
            ext e'
            simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro ⟨rfl | he', h'⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨he', h'⟩
            · rintro (rfl | ⟨he', h'⟩)
              · exact ⟨Or.inl rfl, hinc⟩
              · exact ⟨Or.inr he', h'⟩
          rw [hf_eq, Finset.sum_insert (by simp [hnin]), ← ih hes]
          cases x e <;> cases boolXorListLoc x (es.filter fun e => decide (G.incident v e)) <;> decide
        · simp only [decide_eq_false hinc, Bool.false_eq_true, ↓reduceIte]
          have hf_eq : ((e :: es).toFinset.filter fun e' => G.incident v e') =
              es.toFinset.filter fun e' => G.incident v e' := by
            ext e'
            simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro ⟨rfl | he', h'⟩
              · exact absurd h' hinc
              · exact ⟨he', h'⟩
            · rintro ⟨he', h'⟩
              exact ⟨Or.inr he', h'⟩
          rw [hf_eq, ih hes]
  rw [hgen _ (List.nodup_finRange G.numE)]
  dsimp only [vertexParity, assignToEdgeAssign]
  congr 1
  ext e
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and,
    UrqGraph.mem_incEdges]

private lemma foldl_tseitinOuterStep_spec (G : UrqGraph) (σ : VertexCharge G.numV)
    (x : Assignment G.numE) (w : Word)
    (hw_snd : sndWord w = encodeWordList ((List.finRange G.numE).map fun e =>
      pairWord (List.replicate (G.endpoints e).1.val true)
        (pairWord (List.replicate (G.endpoints e).2.val true) [x e]))) :
    ∀ (xs : List Bool) (vs : List (Fin G.numV)) (ok : Bool), vs.length ≤ xs.length →
      xs.foldl (fun a b => tseitinOuterStep b a w)
        (pairWord (encodeWordList (vs.map fun v =>
          pairWord (List.replicate v.val true) [zmod2ToBool (σ v)])) [ok]) =
      pairWord [] [ok && vs.all fun v => decide (vertexParity G (assignToEdgeAssign x) v = σ v)] := by
  intro xs
  induction xs with
  | nil =>
      intro vs ok hle
      have hnil : vs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hle)
      subst hnil
      simp [encodeWordList]
  | cons b xs ih =>
      intro vs ok hle
      dsimp only [List.foldl_cons]
      cases vs with
      | nil =>
          have hst : tseitinOuterStep b (pairWord (encodeWordList []) [ok]) w = pairWord [] [ok] := by
            simp [tseitinOuterStep, encodeWordList]
          simp only [List.map_nil]
          rw [hst]
          have hih := ih [] ok (Nat.zero_le _)
          simp only [List.map_nil, List.all_nil] at hih ⊢
          exact hih
      | cons v rest =>
          let chItem := pairWord (List.replicate v.val true) [zmod2ToBool (σ v)]
          let restW := encodeWordList (rest.map fun v' =>
            pairWord (List.replicate v'.val true) [zmod2ToBool (σ v')])
          have hne : (pairWord chItem restW).isEmpty = false := by
            have hpos : 0 < (pairWord chItem restW).length := by rw [pairWord_length]; omega
            cases hp : pairWord chItem restW with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          let edgesList := (List.finRange G.numE).map fun e =>
            pairWord (List.replicate (G.endpoints e).1.val true)
              (pairWord (List.replicate (G.endpoints e).2.val true) [x e])
          have hed_len : (List.finRange G.numE).length ≤ (encodeWordList edgesList).length := by
            have hl := length_le_encodeWordList edgesList
            dsimp only [edgesList] at hl
            rwa [List.length_map] at hl
          have hpar_eq : tseitinCheckVertexPair (pairWord (List.replicate v.val true) (sndWord w)) =
              [boolXorListLoc x ((List.finRange G.numE).filter fun e => decide (G.incident v e))] := by
            dsimp only [tseitinCheckVertexPair]
            rw [sndWord_pairWord, hw_snd]
            have hf := foldl_tseitinEdgeStep_spec G x v
              (pairWord (List.replicate v.val true) (encodeWordList edgesList))
              (fstWord_pairWord _ _) (encodeWordList edgesList) (List.finRange G.numE) false hed_len
            rw [hf, sndWord_pairWord, Bool.false_xor]
          have hpar_z : (boolXorListLoc x ((List.finRange G.numE).filter fun e =>
              decide (G.incident v e)) == zmod2ToBool (σ v)) =
              decide (vertexParity G (assignToEdgeAssign x) v = σ v) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
              ← boolXorListLoc_filter_eq_vertexParity G x v]
            constructor
            · intro h
              have := congrArg boolToZMod2 h
              simpa using this
            · intro h
              have := congrArg zmod2ToBool h
              simpa using this
          have hstep : tseitinOuterStep b (pairWord (pairWord chItem restW) [ok]) w =
              pairWord restW [ok && decide (vertexParity G (assignToEdgeAssign x) v = σ v)] := by
            dsimp only [tseitinOuterStep]
            rw [fstWord_pairWord, sndWord_pairWord, hne]
            simp only [Bool.false_eq_true, ↓reduceIte, chItem, fstWord_pairWord, sndWord_pairWord,
              hpar_eq]
            have h1 : ([ok].head? == some true) = ok := by cases ok <;> rfl
            let bfs := (List.finRange G.numE).filter fun e => decide (G.incident v e)
            have h2 : ([boolXorListLoc x bfs].head? == some true) = boolXorListLoc x bfs := by
              cases boolXorListLoc x bfs <;> rfl
            have h3 : ([zmod2ToBool (σ v)].head? == some true) = zmod2ToBool (σ v) := by
              cases zmod2ToBool (σ v) <;> rfl
            rw [h1, h2, h3, hpar_z]
          change xs.foldl (fun a b => tseitinOuterStep b a w)
            (tseitinOuterStep b (pairWord (pairWord chItem restW) [ok]) w) = _
          rw [hstep, ih rest _ (by simp at hle; omega)]
          simp [List.all_cons, Bool.and_assoc]

/-- Exact agreement of `evalTseitinWord` with `evalTseitin` on every encoded `(G, σ, x)` word. -/
theorem evalTseitinWord_encodeTseitinInstance (G : UrqGraph) (σ : VertexCharge G.numV)
    (x : Assignment G.numE) :
    evalTseitinWord (encodeTseitinInstance G σ x) = evalTseitin G σ x := by
  dsimp only [evalTseitinWord]
  let chargesList := (List.finRange G.numV).map fun v =>
    pairWord (List.replicate v.val true) [zmod2ToBool (σ v)]
  have hc_len : (List.finRange G.numV).length ≤ (encodeWordList chargesList).length := by
    have hl := length_le_encodeWordList chargesList
    dsimp only [chargesList] at hl
    rwa [List.length_map] at hl
  have henc_fst : fstWord (encodeTseitinInstance G σ x) = encodeWordList chargesList :=
    fstWord_pairWord _ _
  have henc_snd : sndWord (encodeTseitinInstance G σ x) =
      encodeWordList ((List.finRange G.numE).map fun e =>
        pairWord (List.replicate (G.endpoints e).1.val true)
          (pairWord (List.replicate (G.endpoints e).2.val true) [x e])) :=
    sndWord_pairWord _ _
  rw [henc_fst]
  rw [foldl_tseitinOuterStep_spec G σ x (encodeTseitinInstance G σ x) henc_snd
    (encodeWordList chargesList) (List.finRange G.numV) true hc_len]
  rw [sndWord_pairWord]
  simp only [Bool.true_and]
  have hhead : ([((List.finRange G.numV).all fun v =>
      decide (vertexParity G (assignToEdgeAssign x) v = σ v))].head? == some true) =
      ((List.finRange G.numV).all fun v =>
        decide (vertexParity G (assignToEdgeAssign x) v = σ v)) := by
    cases ((List.finRange G.numV).all fun v =>
      decide (vertexParity G (assignToEdgeAssign x) v = σ v)) <;> rfl
  rw [hhead, Bool.eq_iff_iff, List.all_eq_true, evalTseitin_eq_true_iff]
  simp [List.mem_finRange]

/-- **Clocked `Type 0` Membership in `P` (`evalTseitinWord_bmDecidableInP`):**
The Tseitin evaluator `evalTseitinWord` is decided in deterministic polynomial time on a physical
clocked `BinaryMachine` (`BMDecidableInP evalTseitinWord`). -/
theorem evalTseitinWord_bmDecidableInP : BMDecidableInP evalTseitinWord := by
  rcases (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_evalTseitinWord with ⟨w⟩
  exact ⟨⟨w.prog, w.coeff, w.deg, fun x => evaluate_of_evalTransducer_singleton (w.spec x)⟩⟩

/-- **Multi-Model Exponential Separation (`tseitin_exponential_model_separation`):**
For every `n ≥ 20`:
1. `evalTseitinWord` lies in `BMDecidableInP` and agrees identically with `evalTseitin G σ x` on
   encoded instances `encodeTseitinInstance G σ x`.
2. There exists an explicit loopless bounded-degree expander `G` (`G.numV = n`, `G.numE ≤ 220 * n`,
   `HasTseitinExpanderProp G 440 (1 / 5) (1 / 10)`) such that for every satisfiable `σ`:
   - `CNF` upper bound: `≤ n * 2 ^ 439` clauses of width `≤ 440`;
   - deterministic `2-BP` upper bound: `BoolBP` size `≤ 4 * G.numE + 2`, `IsReadK 2`;
   - `1-coNBP` upper bound: `WellFormedOneNBP` size `≤ 4 * G.numE + 2 * n + 2`;
   - `OBDD` upper bound: `OBDD` size `(G.numE + 1) * 2 ^ n`;
   - syntactic `1-NBP` exponential lower bound on `G`: `2 ^ (n / 15840) ≤ N.size` and
     `2 ^ (G.numE / 3484800) ≤ N.size`;
   - syntactic `1-NBP` exponential lower bound on `K_n`: `(2 : ℝ) ^ ((n : ℝ) / 15840) ≤ 880 * N.size`.
3. Contrast with unsatisfiable odd-charge expander Tseitin refutations: `1-NBP(∧)` and
   `OBDD(∧, reorder)` require `2 ^ (n / 64000000)` proof size (`OBDDReorderExpanderTseitinLB`). -/
theorem tseitin_exponential_model_separation (n : ℕ) (hn : 20 ≤ n) :
    BMDecidableInP evalTseitinWord ∧
    (∀ (G : UrqGraph) (σ : VertexCharge G.numV) (x : Assignment G.numE),
      evalTseitinWord (encodeTseitinInstance G σ x) = evalTseitin G σ x) ∧
    (∃ G : UrqGraph,
      G.numV = n ∧
      G.numE ≤ 220 * n ∧
      HasTseitinExpanderProp G 440 (1 / 5) (1 / 10) ∧
      (∀ (σ : VertexCharge G.numV),
        (tseitinCNF G σ).card ≤ n * 2 ^ 439 ∧
        (∀ C ∈ tseitinCNF G σ, C.width ≤ 440) ∧
        (0 < G.numE → ∃ B : BoolBP G.numE,
          B.size ≤ 4 * G.numE + 2 ∧ B.length ≤ 2 * G.numE ∧
          B.IsReadK 2 ∧ B.Computes (evalTseitin G σ)) ∧
        (∃ Nc : OneNBP G.numE,
          WellFormedOneNBP Nc = true ∧ Nc.size ≤ 4 * G.numE + 2 * n + 2 ∧
          ∀ x : Assignment G.numE, evalOneNBP Nc x = !evalTseitin G σ x) ∧
        (∃ (D : PNP.OBDDProofSystemCore.OBDD G.numE) (N₀ : OneNBP G.numE),
          D.size = (G.numE + 1) * 2 ^ n ∧
          (∀ x : Assignment G.numE,
            PNP.OBDDProofSystemCore.evalOBDD D x = evalTseitin G σ x) ∧
          N₀.isDet = true ∧ N₀.size = (G.numE + 1) * 2 ^ n ∧
          ∀ x : Assignment G.numE, evalOneNBP N₀ x = evalTseitin G σ x)) ∧
      (∀ (σ : VertexCharge G.numV),
        (∃ x : Assignment G.numE, evalTseitin G σ x = true) →
        ∀ (N : OneNBP G.numE), WellFormedOneNBP N = true →
          (∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x) →
          2 ^ (n / 15840) ≤ N.size ∧ 2 ^ (G.numE / 3484800) ≤ N.size)) ∧
    (∀ (σ : VertexCharge n),
      (∃ x : Assignment (completeUrqGraph n).numE, evalTseitin (completeUrqGraph n) σ x = true) →
      ∀ {N : OneNBP (completeUrqGraph n).numE}, WellFormedOneNBP N = true →
        (∀ x : Assignment (completeUrqGraph n).numE,
          evalOneNBP N x = evalTseitin (completeUrqGraph n) σ x) →
        (2 : ℝ) ^ ((n : ℝ) / 15840) ≤ 880 * (N.size : ℝ)) ∧
    (∀ (charge : Fin n → Bool),
      PNP.DAGResolutionWidthSize.totalCharge
          (PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin
            (PNP.OBDDReorderExpanderTseitinLB.explicitMixExpanderGraph n)) charge = true →
      ∀ (P : OBDDReorderConjProof
          (PNP.DAGResolutionWidthSize.tseitinCNF
            (PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin
              (PNP.OBDDReorderExpanderTseitinLB.explicitMixExpanderGraph n)) charge)),
        2 ^ (n / 64000000) ≤ P.totalSize) := by
  obtain ⟨G, hV, hE, hexp, hG_lb⟩ := glinskih_itsykson_explicit_const_deg_oneNBP_lb n hn
  refine ⟨evalTseitinWord_bmDecidableInP, evalTseitinWord_encodeTseitinInstance, ?_, ?_, ?_⟩
  · refine ⟨G, hV, hE, hexp, fun σ => ?_, fun σ hsat N hwf hev => ?_⟩
    · obtain ⟨hcard, hwid, _⟩ := tseitin_cnf_linear_upper hexp.bounded_deg
      rw [hV] at hcard
      have hcard' : (tseitinCNF G σ).card ≤ n * 2 ^ 439 :=
        hcard.trans_eq (congrArg (fun k => n * 2 ^ k) (rfl : 440 - 1 = 439))
      obtain ⟨Nc, hNc_wf, hNc_sz, hNc_ev⟩ := tseitin_oneCoNBP_linear_upper G σ
      rw [hV] at hNc_sz
      obtain ⟨D, N₀, _, hD_sz, hD_ev, _, hN₀_det, hN₀_sz, hN₀_ev⟩ := tseitin_obdd_upper_bound G σ
      rw [hV] at hD_sz hN₀_sz
      exact ⟨hcard', hwid, fun hposE => tseitin_boolBP_linear_upper G hposE σ,
        ⟨Nc, hNc_wf, hNc_sz, hNc_ev⟩,
        ⟨D, N₀, hD_sz, hD_ev, hN₀_det, hN₀_sz, hN₀_ev⟩⟩
    · obtain ⟨_, h1, h2⟩ := hG_lb σ hsat N hwf hev
      exact ⟨h1, h2⟩
  · intro σ hsat N hwf hev
    exact glinskih_itsykson_complete_graph_oneNBP_lb n hn σ hsat hwf hev
  · intro charge hodd P
    exact PNP.OBDDReorderExpanderTseitinLB.obddReorderConj_expander_tseitin_exp_lb charge hodd P

/-- **Consistency-Free Barrier Package (`gi17_consistency_free_barriers`):**
Packages the unconditional `BMDecidableInP` / `2-BP` / `1-coNBP` / `CNF` vs. `1-NBP` separation
(`tseitin_exponential_model_separation`) together with the consistency-free Classical Barriers:
1. Aaronson–Wigderson bidirectional algebrization barrier (`algebrization_prevents_p_eq_np_and_p_neq_np`),
2. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`),
3. Unconditional `V⁰` vs. `VTC⁰` vs. `VNC¹` bounded-arithmetic witnessing & collapse contrast
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`, covering Pich's `VTC⁰`/`VNC¹` unprovability
   without needing `Peano` consistency). -/
theorem gi17_consistency_free_barriers :
    (∀ n : ℕ, 20 ≤ n → BMDecidableInP evalTseitinWord ∧
      (∀ (σ : VertexCharge n),
        (∃ x : Assignment (completeUrqGraph n).numE,
          evalTseitin (completeUrqGraph n) σ x = true) →
        ∀ {N : OneNBP (completeUrqGraph n).numE}, WellFormedOneNBP N = true →
          (∀ x : Assignment (completeUrqGraph n).numE,
            evalOneNBP N x = evalTseitin (completeUrqGraph n) σ x) →
          (2 : ℝ) ^ ((n : ℝ) / 15840) ≤ 880 * (N.size : ℝ))) ∧
    ((∀ {p n d : Nat}, 1 ≤ p → ∀ (T : PNP.AlgebrizationBarrier.AlgQueryTree (n + 1) p),
        T.depth ≤ d →
        (∀ X Y, T.eval (PNP.AlgebrizationBarrier.mleExt p
          (PNP.AlgebrizationBarrier.pairOracle X Y)) = PNP.AlgebrizationBarrier.disjPred X Y) →
        2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 +
            PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm
            (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have halg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨fun n hn => ?_, halg.2.2.1,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier, hpich.2.1⟩
  have hsep := tseitin_exponential_model_separation n hn
  exact ⟨hsep.1, hsep.2.2.2.1⟩

/-- **Atlas Four-Barrier Synthesis (`gi17_grand_barrier_synthesis`):**
Capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely to the
full Atlas synthesis combining `tseitin_exponential_model_separation` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem gi17_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (BMDecidableInP evalTseitinWord ∧
      ∀ n : ℕ, 20 ≤ n →
        ∃ G : UrqGraph, G.numV = n ∧ G.numE ≤ 220 * n ∧
          HasTseitinExpanderProp G 440 (1 / 5) (1 / 10) ∧
          (∀ (σ : VertexCharge G.numV),
            (∃ x : Assignment G.numE, evalTseitin G σ x = true) →
            ∀ (N : OneNBP G.numE), WellFormedOneNBP N = true →
              (∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x) →
              2 ^ (n / 15840) ≤ N.size ∧ 2 ^ (G.numE / 3484800) ≤ N.size)) ∧
    (((¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (SATCertificate.compileTableauFormula p x m T)).card)))) := by
  have hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨evalTseitinWord_bmDecidableInP, fun n hn => ?_⟩,
    ⟨⟨hg.1.1.2.1, hg.1.1.2.2.1, hg.1.1.2.2.2.1, hg.1.1.2.2.2.2.1, hg.1.2⟩,
      hg.2.1.1, fun p x m T => (hg.2.2.1.1 p x m T).1⟩⟩
  obtain ⟨G, hV, hE, hexp, hG_lb⟩ := glinskih_itsykson_explicit_const_deg_oneNBP_lb n hn
  exact ⟨G, hV, hE, hexp, fun σ hsat N hwf hev =>
    let ⟨_, h1, h2⟩ := hG_lb σ hsat N hwf hev; ⟨h1, h2⟩⟩

end ClockedAndBarriers

end PNP.GlinskihItsyksonExpanderLBTheorem


