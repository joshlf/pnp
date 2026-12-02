/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NordstromHastadLConfigPebblingCore
import PNP.NarrowSpaciousPebblingCore
import PNP.NordstromClauseSpaceProjectionEngine
import PNP.PebblingSubstitutionTimeSpace

/-!
# Nordström–Håstad `OR₂` Semantic Blob Projection and `L`-Configuration Space Compiler

This module bridges blackboard Resolution refutations of substituted pebbling formulas
(`pebOR2CNF G` and `pebXorCNF G`) to the labeled `L`-configuration and generalized blob-pebbling
calculus (`NordstromHastadLConfigPebblingCore`):

1. **Semantic Implied-Blob Projection (`ImplBlob`) & Unconditional Step Soundness:**
   For any clause blackboard `M : List (Clause (2 * G.numVerts))` over `pebOR2CNF G`,
   `ImplBlob M B W` holds iff every assignment `α` satisfying `M` with `or2Val α w = true` for all
   `w ∈ W` forces `or2Val α b = true` for at least one `b ∈ B`. We prove:
   - Exact equivalence with `SatOR2 M` (`implBlob_iff_satOR2`), monotonicity, and blob-cut closure
     (`implBlob_cut`);
   - Unconditional step-by-step blob-entailment soundness for EVERY valid `ResConfigStep` on
     `pebOR2CNF G` (`resConfig_pebOR2_blob_step_sound`): resolution/erasure preserves implied blobs
     backward, source axioms enter via white support, internal axioms `(u, w) → v` decompose into
     `(insert u B, W)`, `(insert w B, W)`, and `(B, insert v W)`, and sink axioms enter via
     `(insert G.sink B, W)`.
2. **Unconditional Structural Locality & Capacity Bounds for `pebOR2CNF` (No External Witness):**
   Without assuming any support-size witness, we prove three sharp combinatorial bounds for every
   clause blackboard `M` of clause space `s = cfgResClauseSpace M`:
   - **Hall White-Locality (`or2_hall_white_locality`):** for every black set `B`, there exists a
     vertex set `S_B` disjoint from `B` with `S_B.card ≤ cfgResClauseSpace M` such that
     `ImplBlob M B W ↔ ImplBlob M B (W ∩ (B ∪ S_B))` for EVERY white set `W`;
   - **Black Hitting-Set Bound (`or2_black_hitting_set_bound`):** whenever `¬ ImplBlob M ∅ W₀`,
     there exists a hitting set `H` with `H.card ≤ cfgResClauseSpace M` intersecting every `B`
     such that `ImplBlob M B W`, `W ⊆ W₀`, and `Disjoint B W`;
   - **Disjoint-Subgraph Blob Capacity (`or2_disjoint_subgraph_blob_capacity`):** for every
     satisfiable blackboard `M` (`¬ ImplBlob M ∅ ∅`), at most `cfgResClauseSpace M` pairwise
     vertex-disjoint non-trivial implied blobs `(B_i, W_i)` can hold simultaneously.
3. **Choice-Free `SubcfgDeriv → LConfigDeriv` Embedding & Universal Clause-Space Compilation:**
   - `subcfgDeriv_to_lConfigDeriv`: choice-free translation of any `SubcfgDeriv G` into an
     `LConfigDeriv G` with `D_L.peak ≤ D_S.peak`;
   - `hornSupportRefutation_to_lConfigDeriv`: every `HornSupportRefutation G` of support bound `s`
     compiles into an `LConfigDeriv G` of peak `≤ s + 3` and thence via
     `lConfigDeriv_to_bwPebTrace` into a complete `BWPebTrace G` (`bwPebCost G ≤ s + 3`);
   - `pebXorCNF_resConfig_to_lConfigDeriv` & `pebXorCNF_resSpace_to_lConfigDeriv`: unconditional
     universal `L`-configuration compilation for EVERY `PebDAG G` (`D.peak ≤ clauseSpace + 3`,
     `bwPebCost G ≤ clauseSpace + 3`);
   - `pebOR2CNF_to_lConfigDeriv_of_support`: direct `L`-configuration compilation for every
     `ResConfigProof (pebOR2CNF G)` equipped with an `OR2SupportWitness π s`.

## Honest Scope Note

The `ImplBlob` transition soundness, Hall white-locality (`|S_B| ≤ s`), black hitting-set bound
(`|H| ≤ s`), and disjoint-subgraph capacity (`≤ s`) hold unconditionally for every blackboard
Resolution refutation of `pebOR2CNF G`. Extracting a single global support-bounded
`LConfigDeriv G` directly from unrestricted disjunctive multi-black `pebOR2CNF` clauses without
an `OR2SupportWitness` (as in Sections 5–7 of Nordström–Håstad 2013) requires their full
submodular potential / blob-splitting induction and is not proved unconditionally here; the
unconditional `L`-configuration and black–white pebbling clause-space lower bounds proved in this
chain hold for `pebXorCNF G` (via `satXOR_hall_local`) and for support-bounded `pebOR2CNF G`
refutations.

## References

- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
- Jakob Nordström and Johan Håstad (2013), *Towards an Optimal Separation of Space and Length
  in Resolution*, Theory of Computing 9(14):471–557 (`doi:10.4086/toc.2013.v009a014`; STOC 2008).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NordstromHastadOR2SpaceProjection

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.NordstromHastadLConfigPebblingCore
open PNP.NarrowSpaciousPebblingCore
open PNP.NordstromClauseSpaceProjectionEngine

/-! ## Section 1: Semantic Implied-Blob Projection (`ImplBlob`) & Unconditional Step Soundness -/

/-- Semantic implied-blob relation `ImplBlob M B W` for a clause blackboard `M` over
`2 * G.numVerts` variables: every Boolean assignment `α` satisfying all clauses in `M` with
`or2Val α w = true` for every `w ∈ W` must set `or2Val α b = true` for at least one `b ∈ B`. -/
def ImplBlob {G : PebDAG} (M : List (Clause (2 * G.numVerts)))
    (B W : Finset (Fin G.numVerts)) : Prop :=
  ∀ α : Assignment (2 * G.numVerts),
    (∀ c ∈ M, Clause.eval c α = true) →
    (∀ w ∈ W, or2Val α w = true) →
    ∃ b ∈ B, or2Val α b = true

/-- Exact duality between `ImplBlob M B W` and the semantic vertex projection `SatOR2 M`. -/
theorem implBlob_iff_satOR2 {G : PebDAG} (M : List (Clause (2 * G.numVerts)))
    (B W : Finset (Fin G.numVerts)) :
    ImplBlob M B W ↔
      ∀ z ∈ SatOR2 (G := G) M, (∀ w ∈ W, z w = true) → ∃ b ∈ B, z b = true := by
  constructor
  · intro h z ⟨α, hαz, hαM⟩ hW
    obtain ⟨b, hbB, hb⟩ := h α hαM (fun w hw => (hαz w).trans (hW w hw))
    exact ⟨b, hbB, (hαz b).symm.trans hb⟩
  · intro h α hαM hW
    exact h (or2Val α) ⟨α, fun _ => rfl, hαM⟩ hW

/-- Monotonicity (weakening) of `ImplBlob` in both the black set `B` and the white set `W`. -/
theorem implBlob_mono {G : PebDAG} {M : List (Clause (2 * G.numVerts))}
    {B₁ B₂ W₁ W₂ : Finset (Fin G.numVerts)} (hB : B₁ ⊆ B₂) (hW : W₁ ⊆ W₂)
    (h : ImplBlob M B₁ W₁) : ImplBlob M B₂ W₂ := by
  intro α hαM hW₂
  obtain ⟨b, hb, hbv⟩ := h α hαM (fun w hw => hW₂ w (hW hw))
  exact ⟨b, hB hb, hbv⟩

/-- Overlapping black and white sets are trivially implied by every clause blackboard. -/
theorem implBlob_of_not_disjoint {G : PebDAG} (M : List (Clause (2 * G.numVerts)))
    {B W : Finset (Fin G.numVerts)} (hnd : ¬ Disjoint B W) : ImplBlob M B W := by
  intro α _ hW
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨v, hvB, hvW⟩ := hnd
  exact ⟨v, hvB, hW v hvW⟩

/-- **Semantic Blob Merger (`implBlob_cut`):** if `M` implies `(B₁, insert u W₁)` and
`(insert u B₂, W₂)`, then `M` implies `(B₁ ∪ B₂, W₁ ∪ W₂)`. -/
theorem implBlob_cut {G : PebDAG} {M : List (Clause (2 * G.numVerts))}
    {B₁ B₂ W₁ W₂ : Finset (Fin G.numVerts)} {u : Fin G.numVerts}
    (h₁ : ImplBlob M B₁ (insert u W₁)) (h₂ : ImplBlob M (insert u B₂) W₂) :
    ImplBlob M (B₁ ∪ B₂) (W₁ ∪ W₂) := by
  intro α hαM hW
  obtain ⟨b, hb, hbv⟩ := h₂ α hαM (fun w hw => hW w (Finset.mem_union_right _ hw))
  rcases Finset.mem_insert.mp hb with rfl | hb₂
  · obtain ⟨b₁, hb₁, hb₁v⟩ := h₁ α hαM (fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun hwu => hwu ▸ hbv)
        (fun hw₁ => hW w (Finset.mem_union_left _ hw₁)))
    exact ⟨b₁, Finset.mem_union_left _ hb₁, hb₁v⟩
  · exact ⟨b, Finset.mem_union_right _ hb₂, hbv⟩

/-- The empty blackboard implies `(B, W)` iff `B` and `W` intersect (in particular,
`¬ ImplBlob [] ∅ ∅`). -/
theorem implBlob_nil_iff {G : PebDAG} (B W : Finset (Fin G.numVerts)) :
    ImplBlob (G := G) [] B W ↔ ¬ Disjoint B W := by
  constructor
  · intro h hdisj
    let α : Assignment (2 * G.numVerts) := fun u => decide (xorVertOf u ∈ W)
    have hW : ∀ w ∈ W, or2Val α w = true := fun w hw => by
      simp [or2Val, α, xorVertOf_xorVarX, hw]
    obtain ⟨b, hbB, hbv⟩ := h α (fun _ hc => by cases hc) hW
    simp only [or2Val, α, xorVertOf_xorVarX, xorVertOf_xorVarY, Bool.or_self,
      decide_eq_true_eq] at hbv
    exact Finset.disjoint_left.mp hdisj hbB hbv
  · exact implBlob_of_not_disjoint []

/-- Any blackboard containing the empty clause `[]` implies the empty contradiction blob `(∅, ∅)`. -/
theorem implBlob_empty_of_mem_nil {G : PebDAG} {M : List (Clause (2 * G.numVerts))}
    (hmem : ([] : Clause (2 * G.numVerts)) ∈ M) : ImplBlob (G := G) M ∅ ∅ := by
  rw [implBlob_iff_satOR2, satOR2_empty_of_mem_nil hmem]
  intro _ hz; cases hz

/-- **Unconditional `pebOR2CNF` Step-by-Step Semantic Blob Soundness
(`resConfig_pebOR2_blob_step_sound`):**
every valid `ResConfigStep` on `pebOR2CNF G` from `cfg` to `cfg' = s.next cfg` satisfies one of:
1. Monotone preservation (`resolve` / `erase`): `ImplBlob cfg' B W → ImplBlob cfg B W`;
2. Source axiom download at `s` (`G.parents s = none`): `ImplBlob cfg' B W → ImplBlob cfg B (insert s W)`;
3. Internal axiom download at `(u, w) → v`: `ImplBlob cfg' B W` yields `ImplBlob cfg (insert u B) W`,
   `ImplBlob cfg (insert w B) W`, and `ImplBlob cfg B (insert v W)`;
4. Sink axiom download at `G.sink`: `ImplBlob cfg' B W → ImplBlob cfg (insert G.sink B) W`. -/
theorem resConfig_pebOR2_blob_step_sound {G : PebDAG}
    {cfg : List (Clause (2 * G.numVerts))} {s : ResConfigStep (2 * G.numVerts)}
    (hval : s.isValid (pebOR2CNF G) cfg = true) :
    (∀ B W, ImplBlob (G := G) (s.next cfg) B W → ImplBlob (G := G) cfg B W) ∨
    (∃ v : Fin G.numVerts, G.parents v = none ∧
      ∀ B W, ImplBlob (G := G) (s.next cfg) B W → ImplBlob (G := G) cfg B (insert v W)) ∨
    (∃ v u w : Fin G.numVerts, G.parents v = some (u, w) ∧
      ∀ B W, ImplBlob (G := G) (s.next cfg) B W →
        ImplBlob (G := G) cfg (insert u B) W ∧
        ImplBlob (G := G) cfg (insert w B) W ∧
        ImplBlob (G := G) cfg B (insert v W)) ∨
    (∀ B W, ImplBlob (G := G) (s.next cfg) B W → ImplBlob (G := G) cfg (insert G.sink B) W) := by
  rcases resConfig_pebOR2_step_sound (G := G) hval with hweak | ⟨v, hv⟩ | hsink
  · left
    intro B W h'
    rw [implBlob_iff_satOR2] at h' ⊢
    exact fun z hz hW => h' z (hweak hz) hW
  · cases hpar : G.parents v with
    | none =>
      right; left
      refine ⟨v, hpar, fun B W h' => ?_⟩
      rw [implBlob_iff_satOR2] at h' ⊢
      intro z hz hW
      have hax : pebVertAx G v z := by
        simp only [pebVertAx, hpar]
        exact hW v (Finset.mem_insert_self v W)
      exact h' z (hv ⟨hz, hax⟩) (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    | some uw =>
      rcases uw with ⟨u, w⟩
      right; right; left
      refine ⟨v, u, w, hpar, fun B W h' => ?_⟩
      rw [implBlob_iff_satOR2] at h'
      refine ⟨(implBlob_iff_satOR2 _ _ _).mpr fun z hz hW => ?_,
              (implBlob_iff_satOR2 _ _ _).mpr fun z hz hW => ?_,
              (implBlob_iff_satOR2 _ _ _).mpr fun z hz hW => ?_⟩
      · cases hzu : z u
        · have hax : pebVertAx G v z := by simp [pebVertAx, hpar, hzu]
          obtain ⟨b, hbB, hbv⟩ := h' z (hv ⟨hz, hax⟩) hW
          exact ⟨b, Finset.mem_insert_of_mem hbB, hbv⟩
        · exact ⟨u, Finset.mem_insert_self _ _, hzu⟩
      · cases hzw : z w
        · have hax : pebVertAx G v z := by simp [pebVertAx, hpar, hzw]
          obtain ⟨b, hbB, hbv⟩ := h' z (hv ⟨hz, hax⟩) hW
          exact ⟨b, Finset.mem_insert_of_mem hbB, hbv⟩
        · exact ⟨w, Finset.mem_insert_self _ _, hzw⟩
      · have hzv : z v = true := hW v (Finset.mem_insert_self _ _)
        have hax : pebVertAx G v z := by simp [pebVertAx, hpar, hzv]
        exact h' z (hv ⟨hz, hax⟩) (fun x hx => hW x (Finset.mem_insert_of_mem hx))
  · right; right; right
    intro B W h'
    rw [implBlob_iff_satOR2] at h' ⊢
    intro z hz hW
    cases hzs : z G.sink
    · obtain ⟨b, hbB, hbv⟩ := h' z (hsink ⟨hz, hzs⟩) hW
      exact ⟨b, Finset.mem_insert_of_mem hbB, hbv⟩
    · exact ⟨G.sink, Finset.mem_insert_self _ _, hzs⟩

/-! ## Section 2: Unconditional `OR₂` Hall White-Locality, Hitting-Set, and Capacity Bounds -/

private theorem or2_hall_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Nonempty β] (A : Finset α) (N : α → Finset β)
    (hhall : ∀ J ⊆ A, J.card ≤ (J.biUnion N).card) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ N a) ∧ (∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) := by
  classical
  induction hn : A.card using Nat.strong_induction_on generalizing A N with
  | h m ih =>
    by_cases hemp : A = ∅
    · subst hemp
      exact ⟨fun _ => Classical.arbitrary β, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      by_cases htight : ∃ J ⊆ A, J.Nonempty ∧ J ≠ A ∧ (J.biUnion N).card ≤ J.card
      · obtain ⟨J, hJA, hJne, hJneA, hJle⟩ := htight
        have hJ_lt : J.card < m := by
          rw [← hn]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJA, hJneA⟩)
        obtain ⟨f₁, hf₁m, hf₁i⟩ := ih J.card hJ_lt J N (fun L hL => hhall L (hL.trans hJA)) rfl
        let U := J.biUnion N
        let N₂ : α → Finset β := fun a => N a \ U
        have hAJ_lt : (A \ J).card < m := by
          rw [← hn, Finset.card_sdiff_of_subset hJA]; have := hJne.card_pos; omega
        have hhall₂ : ∀ K ⊆ A \ J, K.card ≤ (K.biUnion N₂).card := by
          intro K hK
          have hKA : K ⊆ A := hK.trans Finset.sdiff_subset
          have hJK_disj : Disjoint J K := Finset.disjoint_sdiff.mono_right hK
          have hU_disj : Disjoint U (K.biUnion N₂) := by
            rw [Finset.disjoint_left]; intro b hbU hbK
            obtain ⟨k, _, hbk⟩ := Finset.mem_biUnion.mp hbK
            exact (Finset.mem_sdiff.mp hbk).2 hbU
          have hbi : (J ∪ K).biUnion N = U ∪ (K.biUnion N₂) := by
            ext b; simp only [Finset.mem_biUnion, Finset.mem_union, U, N₂, Finset.mem_sdiff]
            constructor
            · rintro ⟨a, ha | ha, hba⟩
              · exact Or.inl ⟨a, ha, hba⟩
              · by_cases hbU : ∃ j ∈ J, b ∈ N j
                · exact Or.inl hbU
                · exact Or.inr ⟨a, ha, hba, hbU⟩
            · rintro (⟨a, ha, hba⟩ | ⟨a, ha, hba, _⟩)
              · exact ⟨a, Or.inl ha, hba⟩
              · exact ⟨a, Or.inr ha, hba⟩
          have htot := hhall (J ∪ K) (Finset.union_subset hJA hKA)
          have hU_eq : U.card = (J.biUnion N).card := rfl
          rw [Finset.card_union_of_disjoint hJK_disj, hbi,
            Finset.card_union_of_disjoint hU_disj, hU_eq] at htot
          omega
        obtain ⟨f₂, hf₂m, hf₂i⟩ := ih (A \ J).card hAJ_lt (A \ J) N₂ hhall₂ rfl
        refine ⟨fun a => if a ∈ J then f₁ a else f₂ a, fun a ha => ?_, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
        · by_cases haJ : a ∈ J
          · simp [haJ, hf₁m a haJ]
          · simp [haJ, (Finset.mem_sdiff.mp (hf₂m a (Finset.mem_sdiff.mpr ⟨ha, haJ⟩))).1]
        · by_cases h1 : a₁ ∈ J <;> by_cases h2 : a₂ ∈ J
          · simp only [h1, h2, ↓reduceIte] at heq; exact hf₁i a₁ h1 a₂ h2 heq
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd (heq ▸ Finset.mem_biUnion.mpr ⟨a₁, h1, hf₁m a₁ h1⟩)
              (Finset.mem_sdiff.mp (hf₂m a₂ (Finset.mem_sdiff.mpr ⟨ha₂, h2⟩))).2
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd (heq.symm ▸ Finset.mem_biUnion.mpr ⟨a₂, h2, hf₁m a₂ h2⟩)
              (Finset.mem_sdiff.mp (hf₂m a₁ (Finset.mem_sdiff.mpr ⟨ha₁, h1⟩))).2
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hf₂i a₁ (Finset.mem_sdiff.mpr ⟨ha₁, h1⟩) a₂ (Finset.mem_sdiff.mpr ⟨ha₂, h2⟩) heq
      · push Not at htight
        obtain ⟨a₀, ha₀⟩ := hne
        have ha₀_non : (N a₀).Nonempty := by
          rw [← Finset.card_pos]
          have := hhall {a₀} (Finset.singleton_subset_iff.mpr ha₀)
          simpa using this
        obtain ⟨b₀, hb₀⟩ := ha₀_non
        let A' := A.erase a₀
        let N' : α → Finset β := fun a => (N a).erase b₀
        have hA'_lt : A'.card < m := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha₀
        have hhall' : ∀ K ⊆ A', K.card ≤ (K.biUnion N').card := by
          intro K hK
          by_cases hKne : K.Nonempty
          · have hKA : K ⊆ A := hK.trans (Finset.erase_subset _ _)
            have hKneA : K ≠ A := fun h => Finset.notMem_erase a₀ A (hK (h ▸ ha₀))
            have hstrict := htight K hKA hKne hKneA
            have hsub : (K.biUnion N).erase b₀ ⊆ K.biUnion N' := fun b hb => by
              obtain ⟨hne_b, hbU⟩ := Finset.mem_erase.mp hb
              obtain ⟨k, hk, hbk⟩ := Finset.mem_biUnion.mp hbU
              exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_erase.mpr ⟨hne_b, hbk⟩⟩
            have hcard := Finset.card_le_card hsub
            by_cases hb₀mem : b₀ ∈ K.biUnion N
            · rw [Finset.card_erase_of_mem hb₀mem] at hcard; omega
            · rw [Finset.erase_eq_of_notMem hb₀mem] at hcard; omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hKne]; simp
        obtain ⟨f', hf'm, hf'i⟩ := ih A'.card hA'_lt A' N' hhall' rfl
        refine ⟨fun a => if a = a₀ then b₀ else f' a, fun a ha => ?_, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
        · by_cases ha0 : a = a₀
          · subst ha0; simp [hb₀]
          · simp [ha0, Finset.mem_of_mem_erase (hf'm a (Finset.mem_erase.mpr ⟨ha0, ha⟩))]
        · by_cases h1 : a₁ = a₀ <;> by_cases h2 : a₂ = a₀
          · exact h1.trans h2.symm
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd heq.symm
              (Finset.ne_of_mem_erase (hf'm a₂ (Finset.mem_erase.mpr ⟨h2, ha₂⟩)))
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd heq
              (Finset.ne_of_mem_erase (hf'm a₁ (Finset.mem_erase.mpr ⟨h1, ha₁⟩)))
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hf'i a₁ (Finset.mem_erase.mpr ⟨h1, ha₁⟩) a₂ (Finset.mem_erase.mpr ⟨h2, ha₂⟩) heq

private theorem or2_sat_lit_with_true_val {G : PebDAG} (lt : Lit (2 * G.numVerts)) :
    ∃ a b : Bool, (a || b) = true ∧
      ((lt.var = xorVarX (xorVertOf lt.var) ∧ (a == lt.sign) = true) ∨
       (lt.var = xorVarY (xorVertOf lt.var) ∧ (b == lt.sign) = true)) := by
  by_cases hmod : lt.var.val % 2 = 0
  · have hx : lt.var = xorVarX (xorVertOf lt.var) := by
      ext; simp [xorVarX, xorVertOf]; omega
    exact ⟨lt.sign, !lt.sign, by cases lt.sign <;> rfl, Or.inl ⟨hx, by simp⟩⟩
  · have hy : lt.var = xorVarY (xorVertOf lt.var) := by
      ext; simp [xorVarY, xorVertOf]; omega
    exact ⟨!lt.sign, lt.sign, by cases lt.sign <;> rfl, Or.inr ⟨hy, by simp⟩⟩

private theorem var_eq_xorVarX_or_xorVarY {G : PebDAG} (u : Fin (2 * G.numVerts)) :
    u = xorVarX (xorVertOf u) ∨ u = xorVarY (xorVertOf u) := by
  by_cases hmod : u.val % 2 = 0
  · left; ext; simp [xorVarX, xorVertOf]; omega
  · right; ext; simp [xorVarY, xorVertOf]; omega

/-- **Unconditional `OR₂` Hall White-Locality (`or2_hall_white_locality`):**
for EVERY clause blackboard `M` over `2 * G.numVerts` variables and EVERY black vertex set `B`,
there exists a Hall-matched white-support set `S_B` disjoint from `B` of cardinality
`S_B.card ≤ cfgResClauseSpace M` such that for EVERY white set `W`,
`ImplBlob M B W ↔ ImplBlob M B (W ∩ (B ∪ S_B))`
(and in particular `ImplBlob M B W ↔ ImplBlob M B (W ∩ S_B)` whenever `Disjoint B W`). -/
theorem or2_hall_white_locality {G : PebDAG} (M : List (Clause (2 * G.numVerts)))
    (B : Finset (Fin G.numVerts)) :
    ∃ S : Finset (Fin G.numVerts),
      S.card ≤ cfgResClauseSpace M ∧ Disjoint S B ∧
      (∀ W : Finset (Fin G.numVerts), ImplBlob M B W ↔ ImplBlob M B (W ∩ (B ∪ S))) ∧
      (∀ W : Finset (Fin G.numVerts), Disjoint B W →
        (ImplBlob M B W ↔ ImplBlob M B (W ∩ S))) := by
  classical
  let F : Finset (Finset (Lit (2 * G.numVerts))) := (M.map clauseSet).toFinset
  have hF_card : F.card = cfgResClauseSpace M := rfl
  let F_B : Finset (Finset (Lit (2 * G.numVerts))) :=
    F.filter (fun s => ∀ lt ∈ s, xorVertOf lt.var ∈ B → lt.sign = true)
  let N_B : Finset (Lit (2 * G.numVerts)) → Finset (Fin G.numVerts) :=
    fun s => clauseSetVerts s \ B
  let score : Finset (Finset (Lit (2 * G.numVerts))) → Nat :=
    fun K => K.card + G.numVerts - (K.biUnion N_B).card
  have hpow_ne : F_B.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset F_B⟩
  obtain ⟨Kstar, hKstar_mem, hKstar_max⟩ := Finset.exists_max_image F_B.powerset score hpow_ne
  have hKstar_sub : Kstar ⊆ F_B := Finset.mem_powerset.mp hKstar_mem
  let S : Finset (Fin G.numVerts) := Kstar.biUnion N_B
  have hS_disj : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro v hvS
    obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hvS
    exact (Finset.mem_sdiff.mp hvs).2
  have hS_le_N : (Kstar.biUnion N_B).card ≤ G.numVerts := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Kstar.biUnion N_B)
  have hKstar_score : G.numVerts ≤ Kstar.card + G.numVerts - (Kstar.biUnion N_B).card := by
    have h0 := hKstar_max ∅ (Finset.empty_mem_powerset F_B)
    simpa [score] using h0
  have hS_card : S.card ≤ cfgResClauseSpace M := by
    have h1 : (Kstar.biUnion N_B).card ≤ Kstar.card := by omega
    have h2 : Kstar.card ≤ F_B.card := Finset.card_le_card hKstar_sub
    have h3 : F_B.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ F)
    dsimp only [S]; omega
  let R : Finset (Finset (Lit (2 * G.numVerts))) := F_B \ Kstar
  let N_R : Finset (Lit (2 * G.numVerts)) → Finset (Fin G.numVerts) := fun s => N_B s \ S
  have hhall_R : ∀ J ⊆ R, J.card ≤ (J.biUnion N_R).card := by
    intro J hJ
    have hJK_disj : Disjoint Kstar J := Finset.disjoint_sdiff.mono_right hJ
    have hsub_FB : Kstar ∪ J ⊆ F_B :=
      Finset.union_subset hKstar_sub (hJ.trans Finset.sdiff_subset)
    have hmax := hKstar_max (Kstar ∪ J) (Finset.mem_powerset.mpr hsub_FB)
    have hbi_eq : (Kstar ∪ J).biUnion N_B = S ∪ J.biUnion N_R := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_union, S, N_R, Finset.mem_sdiff]
      constructor
      · rintro ⟨s, hsK | hsJ, hvs⟩
        · exact Or.inl ⟨s, hsK, hvs⟩
        · by_cases hvS : ∃ t ∈ Kstar, v ∈ N_B t
          · exact Or.inl hvS
          · exact Or.inr ⟨s, hsJ, hvs, hvS⟩
      · rintro (⟨s, hsK, hvs⟩ | ⟨s, hsJ, hvs, _⟩)
        · exact ⟨s, Or.inl hsK, hvs⟩
        · exact ⟨s, Or.inr hsJ, hvs⟩
    have hS_disj_JR : Disjoint S (J.biUnion N_R) := by
      rw [Finset.disjoint_left]
      intro v hvS hvJR
      obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hvJR
      exact (Finset.mem_sdiff.mp hvs).2 hvS
    have htot_le : S.card + (J.biUnion N_R).card ≤ G.numVerts := by
      rw [← Finset.card_union_of_disjoint hS_disj_JR]
      simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ J.biUnion N_R)
    have hmax' : (Kstar.card + J.card) + G.numVerts - (S.card + (J.biUnion N_R).card) ≤
        Kstar.card + G.numVerts - S.card := by
      dsimp only [score] at hmax
      rw [Finset.card_union_of_disjoint hJK_disj, hbi_eq,
        Finset.card_union_of_disjoint hS_disj_JR] at hmax
      exact hmax
    omega
  have : Nonempty (Fin G.numVerts) := ⟨G.sink⟩
  obtain ⟨matchF, hmatch_mem, hmatch_inj⟩ := or2_hall_matching R N_R hhall_R
  have hmain : ∀ W : Finset (Fin G.numVerts), ImplBlob M B W ↔ ImplBlob M B (W ∩ (B ∪ S)) := by
    intro W
    constructor
    · intro hImpl
      by_contra hnot
      dsimp only [ImplBlob] at hnot
      push Not at hnot
      obtain ⟨α, hαM, hαW, hαB⟩ := hnot
      have hαB_false : ∀ b ∈ B, α (xorVarX b) = false ∧ α (xorVarY b) = false := by
        intro b hb
        have hbf : or2Val α b = false := by
          cases h : or2Val α b
          · rfl
          · exact absurd h (hαB b hb)
        simpa [or2Val, Bool.or_eq_false_iff] using hbf
      let pairFor : Fin G.numVerts → Bool × Bool := fun v =>
        if hvBS : v ∈ B ∪ S then (α (xorVarX v), α (xorVarY v))
        else if hmat : ∃ s ∈ R, matchF s = v then
          let s := Classical.choose hmat
          have hs_spec : s ∈ R ∧ matchF s = v := Classical.choose_spec hmat
          have hv_mem : v ∈ clauseSetVerts s := by
            have h1 := hmatch_mem s hs_spec.1
            rw [hs_spec.2] at h1
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
          have hex_lit : ∃ lt ∈ s, xorVertOf lt.var = v := Finset.mem_image.mp hv_mem
          let lt := Classical.choose hex_lit
          let ab := Classical.choose (or2_sat_lit_with_true_val lt)
          let b' := Classical.choose (Classical.choose_spec (or2_sat_lit_with_true_val lt))
          (ab, b')
        else (true, true)
      let β : Assignment (2 * G.numVerts) := fun u =>
        if u.val % 2 = 0 then (pairFor (xorVertOf u)).1 else (pairFor (xorVertOf u)).2
      have hβ_x : ∀ v : Fin G.numVerts, β (xorVarX v) = (pairFor v).1 := fun v => by
        have hmod : (xorVarX v).val % 2 = 0 := by simp [xorVarX]
        simp only [β, hmod, ↓reduceIte, xorVertOf_xorVarX]
      have hβ_y : ∀ v : Fin G.numVerts, β (xorVarY v) = (pairFor v).2 := fun v => by
        have hmod : ¬ (xorVarY v).val % 2 = 0 := by simp [xorVarY]
        simp only [β, hmod, ↓reduceIte, xorVertOf_xorVarY]
      have hβ_agree : ∀ u : Fin (2 * G.numVerts), xorVertOf u ∈ B ∪ S → β u = α u := by
        intro u hu
        rcases var_eq_xorVarX_or_xorVarY u with hux | huy
        · conv_lhs => rw [hux]
          conv_rhs => rw [hux]
          rw [hβ_x]; dsimp only [pairFor]; simp only [hu, ↓reduceDIte]
        · conv_lhs => rw [huy]
          conv_rhs => rw [huy]
          rw [hβ_y]; dsimp only [pairFor]; simp only [hu, ↓reduceDIte]
      have hβ_or_out : ∀ v : Fin G.numVerts, v ∉ B ∪ S → or2Val β v = true := by
        intro v hv
        unfold or2Val; rw [hβ_x, hβ_y]
        dsimp only [pairFor]
        simp only [hv, ↓reduceDIte]
        split_ifs with hmat
        · exact (Classical.choose_spec (Classical.choose_spec (or2_sat_lit_with_true_val _))).1
        · rfl
      have hβ_sat_M : ∀ c ∈ M, Clause.eval c β = true := by
        intro c hc
        have hcsF : clauseSet c ∈ F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
        by_cases hcsFB : clauseSet c ∈ F_B
        · by_cases hcsK : clauseSet c ∈ Kstar
          · have hsub_BS : ∀ l ∈ c, xorVertOf l.var ∈ B ∪ S := by
              intro l hl
              by_cases hlB : xorVertOf l.var ∈ B
              · exact Finset.mem_union_left _ hlB
              · apply Finset.mem_union_right
                refine Finset.mem_biUnion.mpr ⟨clauseSet c, hcsK, Finset.mem_sdiff.mpr ⟨?_, hlB⟩⟩
                exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
            have heq : Clause.eval c β = Clause.eval c α := by
              apply Bool.eq_iff_iff.mpr
              simp only [Clause.eval, List.any_eq_true]
              constructor <;> rintro ⟨l, hl, hev⟩
              · exact ⟨l, hl, by simpa [Lit.eval, hβ_agree l.var (hsub_BS l hl)] using hev⟩
              · exact ⟨l, hl, by simpa [Lit.eval, hβ_agree l.var (hsub_BS l hl)] using hev⟩
            rw [heq]; exact hαM c hc
          · have hcsR : clauseSet c ∈ R := Finset.mem_sdiff.mpr ⟨hcsFB, hcsK⟩
            let v := matchF (clauseSet c)
            have hv_NR : v ∈ N_R (clauseSet c) := hmatch_mem (clauseSet c) hcsR
            have hv_nBS : v ∉ B ∪ S := by
              intro hvBS
              rcases Finset.mem_union.mp hvBS with hvB | hvS
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv_NR).1).2 hvB
              · exact (Finset.mem_sdiff.mp hv_NR).2 hvS
            have hmat : ∃ s ∈ R, matchF s = v := ⟨clauseSet c, hcsR, rfl⟩
            have hs_eq : Classical.choose hmat = clauseSet c :=
              hmatch_inj _ (Classical.choose_spec hmat).1 _ hcsR (Classical.choose_spec hmat).2
            have hv_mem : v ∈ clauseSetVerts (Classical.choose hmat) := by
              have h1 := hmatch_mem _ (Classical.choose_spec hmat).1
              rw [(Classical.choose_spec hmat).2] at h1
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
            have hex_lit : ∃ lt ∈ Classical.choose hmat, xorVertOf lt.var = v :=
              Finset.mem_image.mp hv_mem
            let lt := Classical.choose hex_lit
            have hlt_spec : lt ∈ Classical.choose hmat ∧ xorVertOf lt.var = v :=
              Classical.choose_spec hex_lit
            have hlt_c : lt ∈ c := by
              have : lt ∈ clauseSet c := hs_eq ▸ hlt_spec.1
              exact List.mem_toFinset.mp this
            have hspec_ab := Classical.choose_spec (Classical.choose_spec (or2_sat_lit_with_true_val lt))
            have hlt_eval : lt.eval β = true := by
              dsimp only [Lit.eval]
              have hpf : pairFor v = (Classical.choose (or2_sat_lit_with_true_val lt),
                  Classical.choose (Classical.choose_spec (or2_sat_lit_with_true_val lt))) := by
                dsimp only [pairFor]; simp only [hv_nBS, hmat, ↓reduceDIte]
              rcases hspec_ab.2 with ⟨hx, ha⟩ | ⟨hy, hb⟩
              · rw [hx, hlt_spec.2, hβ_x, hpf]; exact ha
              · rw [hy, hlt_spec.2, hβ_y, hpf]; exact hb
            exact List.any_eq_true.mpr ⟨lt, hlt_c, hlt_eval⟩
        · simp only [F_B, Finset.mem_filter, hcsF, true_and] at hcsFB
          push Not at hcsFB
          obtain ⟨lt, hlt_cs, hlt_B, hlt_sign⟩ := hcsFB
          have hlt_false : lt.sign = false := by cases h : lt.sign <;> simp_all
          have hlt_c : lt ∈ c := List.mem_toFinset.mp hlt_cs
          have hlt_eval : lt.eval β = true := by
            dsimp only [Lit.eval]
            rw [hβ_agree lt.var (Finset.mem_union_left _ hlt_B), hlt_false]
            rcases var_eq_xorVarX_or_xorVarY lt.var with hux | huy
            · rw [hux, (hαB_false _ hlt_B).1]; rfl
            · rw [huy, (hαB_false _ hlt_B).2]; rfl
          exact List.any_eq_true.mpr ⟨lt, hlt_c, hlt_eval⟩
      have hβ_W : ∀ w ∈ W, or2Val β w = true := by
        intro w hw
        by_cases hwBS : w ∈ B ∪ S
        · have heq : or2Val β w = or2Val α w := by
            unfold or2Val
            rw [hβ_agree (xorVarX w) (by simpa using hwBS),
                hβ_agree (xorVarY w) (by simpa using hwBS)]
          rw [heq]; exact hαW w (Finset.mem_inter.mpr ⟨hw, hwBS⟩)
        · exact hβ_or_out w hwBS
      obtain ⟨b, hbB, hbv⟩ := hImpl β hβ_sat_M hβ_W
      have heq : or2Val β b = or2Val α b := by
        unfold or2Val
        rw [hβ_agree (xorVarX b) (by simpa using Finset.mem_union_left S hbB),
            hβ_agree (xorVarY b) (by simpa using Finset.mem_union_left S hbB)]
      exact hαB b hbB (heq ▸ hbv)
    · exact implBlob_mono (Finset.Subset.refl B) Finset.inter_subset_left
  refine ⟨S, hS_card, hS_disj, hmain, fun W hBW => ?_⟩
  have hinter : W ∩ (B ∪ S) = W ∩ S := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hxW, hxBS⟩ => ⟨hxW, hxBS.elim (fun hxB => absurd hxW (Finset.disjoint_left.mp hBW hxB)) id⟩,
      fun ⟨hxW, hxS⟩ => ⟨hxW, Or.inr hxS⟩⟩
  rw [← hinter]
  exact hmain W

/-- **Unconditional `OR₂` Black Hitting-Set Bound (`or2_black_hitting_set_bound`):**
whenever `¬ ImplBlob M ∅ W₀`, there exists a vertex hitting set `H` of cardinality
`H.card ≤ cfgResClauseSpace M` such that every non-trivial implied blob `(B, W)` with
`ImplBlob M B W`, `W ⊆ W₀`, and `Disjoint B W` satisfies `(B ∩ H).Nonempty`. -/
theorem or2_black_hitting_set_bound {G : PebDAG} {M : List (Clause (2 * G.numVerts))}
    {W₀ : Finset (Fin G.numVerts)} (hnot : ¬ ImplBlob M ∅ W₀) :
    ∃ H : Finset (Fin G.numVerts), H.card ≤ cfgResClauseSpace M ∧
      ∀ B W : Finset (Fin G.numVerts),
        ImplBlob M B W → W ⊆ W₀ → Disjoint B W → (B ∩ H).Nonempty := by
  classical
  dsimp only [ImplBlob] at hnot
  push Not at hnot
  obtain ⟨α, hαM, hαW₀, _⟩ := hnot
  let F : Finset (Finset (Lit (2 * G.numVerts))) := (M.map clauseSet).toFinset
  have hsat_F : ∀ s ∈ F, ∃ lt ∈ s, lt.eval α = true := by
    intro s hs
    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨lt, hlt_c, hlt_ev⟩ := List.any_eq_true.mp (hαM c hcM)
    exact ⟨lt, List.mem_toFinset.mpr hlt_c, hlt_ev⟩
  let pickVert : Finset (Lit (2 * G.numVerts)) → Fin G.numVerts := fun s =>
    if hs : s ∈ F then xorVertOf (Classical.choose (hsat_F s hs)).var else G.sink
  let H : Finset (Fin G.numVerts) := F.image pickVert
  refine ⟨H, Finset.card_image_le, fun B W hImpl hWsub hBW => ?_⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hBH_disj : Disjoint B H := Finset.disjoint_iff_inter_eq_empty.mpr hemp
  let β : Assignment (2 * G.numVerts) := fun u =>
    if xorVertOf u ∈ B then false else α u
  have hβ_M : ∀ c ∈ M, Clause.eval c β = true := by
    intro c hc
    have hcsF : clauseSet c ∈ F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
    let lt := Classical.choose (hsat_F (clauseSet c) hcsF)
    have hlt_spec : lt ∈ clauseSet c ∧ lt.eval α = true := Classical.choose_spec (hsat_F (clauseSet c) hcsF)
    have hlt_H : xorVertOf lt.var ∈ H :=
      Finset.mem_image.mpr ⟨clauseSet c, hcsF, by simp [pickVert, hcsF, lt]⟩
    have hlt_nB : xorVertOf lt.var ∉ B := Finset.disjoint_right.mp hBH_disj hlt_H
    refine List.any_eq_true.mpr ⟨lt, List.mem_toFinset.mp hlt_spec.1, ?_⟩
    simpa [Lit.eval, β, hlt_nB] using hlt_spec.2
  have hβ_W : ∀ w ∈ W, or2Val β w = true := by
    intro w hw
    have hw_nB : w ∉ B := Finset.disjoint_right.mp hBW hw
    have h1 : or2Val β w = or2Val α w := by
      simp [or2Val, β, xorVertOf_xorVarX, xorVertOf_xorVarY, hw_nB]
    rw [h1]; exact hαW₀ w (hWsub hw)
  obtain ⟨b, hbB, hbv⟩ := hImpl β hβ_M hβ_W
  simp [or2Val, β, xorVertOf_xorVarX, xorVertOf_xorVarY, hbB] at hbv

/-- **Unconditional Disjoint-Subgraph Blob Capacity (`or2_disjoint_subgraph_blob_capacity`):**
for EVERY satisfiable clause blackboard `M` (`¬ ImplBlob M ∅ ∅`) and ANY finite family of
pairwise vertex-disjoint non-trivial implied blobs `{(B i, W i)}_{i ∈ I}` (`Disjoint (B i) (W i)`,
`ImplBlob M (B i) (W i)`, and `Disjoint (B i ∪ W i) (B j ∪ W j)` for `i ≠ j`), we have
`I.card ≤ cfgResClauseSpace M` (exact constant `1`). -/
theorem or2_disjoint_subgraph_blob_capacity {G : PebDAG} {M : List (Clause (2 * G.numVerts))}
    (hsat : ¬ ImplBlob M ∅ ∅) {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (B W : ι → Finset (Fin G.numVerts))
    (himpl : ∀ i ∈ I, ImplBlob M (B i) (W i))
    (hbw : ∀ i ∈ I, Disjoint (B i) (W i))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i ∪ W i) (B j ∪ W j)) :
    I.card ≤ cfgResClauseSpace M := by
  classical
  dsimp only [ImplBlob] at hsat
  push Not at hsat
  obtain ⟨α, hαM, _, _⟩ := hsat
  let F : Finset (Finset (Lit (2 * G.numVerts))) := (M.map clauseSet).toFinset
  have hsat_F : ∀ s ∈ F, ∃ lt ∈ s, lt.eval α = true := by
    intro s hs
    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨lt, hlt_c, hlt_ev⟩ := List.any_eq_true.mp (hαM c hcM)
    exact ⟨lt, List.mem_toFinset.mpr hlt_c, hlt_ev⟩
  let pickVert : Finset (Lit (2 * G.numVerts)) → Fin G.numVerts := fun s =>
    if hs : s ∈ F then xorVertOf (Classical.choose (hsat_F s hs)).var else G.sink
  let H : Finset (Fin G.numVerts) := F.image pickVert
  have hhit : ∀ i ∈ I, ∃ v ∈ H, v ∈ B i ∪ W i := by
    intro i hi
    by_contra hno
    push Not at hno
    let β : Assignment (2 * G.numVerts) := fun u =>
      if xorVertOf u ∈ B i then false
      else if xorVertOf u ∈ W i then true
      else α u
    have hβ_M : ∀ c ∈ M, Clause.eval c β = true := by
      intro c hc
      have hcsF : clauseSet c ∈ F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
      let lt := Classical.choose (hsat_F (clauseSet c) hcsF)
      have hlt_spec : lt ∈ clauseSet c ∧ lt.eval α = true :=
        Classical.choose_spec (hsat_F (clauseSet c) hcsF)
      have hlt_H : xorVertOf lt.var ∈ H :=
        Finset.mem_image.mpr ⟨clauseSet c, hcsF, by simp [pickVert, hcsF, lt]⟩
      have hlt_nout : xorVertOf lt.var ∉ B i ∪ W i := hno _ hlt_H
      have hlt_nB : xorVertOf lt.var ∉ B i := fun h => hlt_nout (Finset.mem_union_left _ h)
      have hlt_nW : xorVertOf lt.var ∉ W i := fun h => hlt_nout (Finset.mem_union_right _ h)
      refine List.any_eq_true.mpr ⟨lt, List.mem_toFinset.mp hlt_spec.1, ?_⟩
      simpa [Lit.eval, β, hlt_nB, hlt_nW] using hlt_spec.2
    have hβ_W : ∀ w ∈ W i, or2Val β w = true := by
      intro w hw
      have hw_nB : w ∉ B i := Finset.disjoint_right.mp (hbw i hi) hw
      simp [or2Val, β, xorVertOf_xorVarX, xorVertOf_xorVarY, hw_nB, hw]
    obtain ⟨b, hbB, hbv⟩ := himpl i hi β hβ_M hβ_W
    simp [or2Val, β, xorVertOf_xorVarX, xorVertOf_xorVarY, hbB] at hbv
  let f : ι → Fin G.numVerts := fun i =>
    if hi : i ∈ I then Classical.choose (hhit i hi) else G.sink
  have hf_mem : ∀ i ∈ I, f i ∈ H := fun i hi => by
    simp only [f, hi, ↓reduceDIte]; exact (Classical.choose_spec (hhit i hi)).1
  have hf_inj : Set.InjOn f (I : Set ι) := by
    intro i hi j hj heq
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    have hj' : j ∈ I := Finset.mem_coe.mp hj
    by_contra hne
    have hvi : f i ∈ B i ∪ W i := by
      simp only [f, hi', ↓reduceDIte]; exact (Classical.choose_spec (hhit i hi')).2
    have hvj : f j ∈ B j ∪ W j := by
      simp only [f, hj', ↓reduceDIte]; exact (Classical.choose_spec (hhit j hj')).2
    exact Finset.disjoint_left.mp (hdisj i hi' j hj' hne) hvi (heq ▸ hvj)
  exact le_trans (Finset.card_le_card_of_injOn f (fun i hi => hf_mem i hi) hf_inj)
    Finset.card_image_le

/-! ## Section 3: Choice-Free `SubcfgDeriv → LConfigDeriv` Bridge & Universal Space Compilation -/

private def pebSubcfgToLPebble {G : PebDAG} (sub : PebSubcfg G) : LPebble G :=
  ⟨sub.head, sub.white⟩

private theorem lConfig_lookupId_append_fresh {G : PebDAG} {L : LConfig G} {k i : Nat}
    {peb : LPebble G} (hfresh : ∀ p ∈ L, p.1 ≠ k) :
    LConfig.lookupId (L ++ [(k, peb)]) i =
      if i = k then some peb else LConfig.lookupId L i := by
  unfold LConfig.lookupId
  rw [List.find?_append]
  cases hf : L.find? (fun p => p.1 == i) with
  | some q =>
    have hq_mem := List.mem_of_find?_eq_some hf
    have hqb := List.find?_some (p := fun p : Nat × LPebble G => p.1 == i) hf
    have hqi : q.1 = i := beq_iff_eq.mp hqb
    have hine : i ≠ k := hqi ▸ hfresh q hq_mem
    simp [hine]
  | none =>
    simp only [Option.or_none, List.find?_cons, List.find?_nil]
    by_cases hik : i = k
    · subst hik; simp
    · have hbeq : (k == i) = false := beq_false_of_ne (Ne.symm hik)
      simp [hik, hbeq]

private theorem lConfig_lookupId_filter_ne {G : PebDAG} {L : LConfig G} {id i : Nat} :
    LConfig.lookupId (L.filter (fun p => p.1 != id)) i =
      if i = id then none else LConfig.lookupId L i := by
  induction L with
  | nil => simp [LConfig.lookupId]
  | cons q qs ih =>
    unfold LConfig.lookupId at ih ⊢
    by_cases hqid : q.1 = id
    · have hbn : (q.1 != id) = false := by simp [hqid]
      simp only [List.filter_cons, hbn, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hiid : i = id
      · simp [hiid]
      · have hbq : (q.1 == i) = false := beq_false_of_ne (by omega)
        simp [hiid, hbq]
    · have hbn : (q.1 != id) = true := by simp [hqid]
      simp only [List.filter_cons, hbn, ↓reduceIte, List.find?_cons]
      by_cases hqi : q.1 = i
      · have hiid : i ≠ id := by omega
        have hbq : (q.1 == i) = true := beq_iff_eq.mpr hqi
        simp [hiid, hbq]
      · have hbq : (q.1 == i) = false := beq_false_of_ne hqi
        simp only [hbq, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem lConfig_cost_le_livePebbles {G : PebDAG} {L : LConfig G} {live : SubcfgLive G}
    (hsub : ∀ p ∈ L, ∃ q ∈ live, q.2.head = p.2.head ∧ p.2.white = q.2.white) :
    L.cost ≤ (livePebbles live).card := by
  apply Finset.card_le_card
  intro v hv
  rcases LConfig.mem_pebbles.mp hv with ⟨p, hpL, hphd⟩ | ⟨p, hpL, hpw⟩
  · obtain ⟨q, hq, hqhd, _⟩ := hsub p hpL
    exact Finset.mem_union_left _ ((mem_liveBlack_iff live v).mpr ⟨q, hq, hqhd.trans hphd⟩)
  · obtain ⟨q, hq, _, hqw⟩ := hsub p hpL
    exact Finset.mem_union_right _ ((mem_liveWhite_iff live v).mpr ⟨q, hq, hqw ▸ hpw⟩)

private theorem liveLookup_mem_and_eq {G : PebDAG} {live : SubcfgLive G} {id : Nat}
    {sub : PebSubcfg G} (h : liveLookup live id = some sub) :
    (id, sub) ∈ live := by
  unfold liveLookup at h
  cases hf : live.find? (fun p => p.1 == id) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    have hpm := List.mem_of_find?_eq_some hf
    have hpb := List.find?_some (p := fun p : Nat × PebSubcfg G => p.1 == id) hf
    have hp1 : p.1 = id := beq_iff_eq.mp hpb
    have hp2 : p.2 = sub := Option.some.inj (by simpa using h)
    rcases p with ⟨k, v⟩; dsimp only at hp1 hp2; subst hp1; subst hp2
    exact hpm

private theorem liveLookup_liveErase_eq {G : PebDAG} (live : SubcfgLive G) (id j : Nat) :
    liveLookup (liveErase live id) j = if j = id then none else liveLookup live j := by
  induction live with
  | nil => simp [liveErase, liveLookup]
  | cons p ps ih =>
    unfold liveErase
    by_cases hpid : p.1 = id
    · have hb : (p.1 != id) = false := by simp [hpid]
      simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]
      change liveLookup (liveErase ps id) j = _
      rw [ih]
      by_cases hjid : j = id
      · simp [hjid]
      · have hbq : (p.1 == j) = false := beq_false_of_ne (by omega)
        simp [liveLookup, hjid, hbq]
    · have hb : (p.1 != id) = true := by simp [hpid]
      simp only [List.filter_cons, hb, ↓reduceIte]
      change liveLookup (p :: liveErase ps id) j = _
      unfold liveLookup at ih ⊢
      simp only [List.find?_cons]
      by_cases hpj : p.1 = j
      · have hjid : j ≠ id := by omega
        have hbq : (p.1 == j) = true := beq_iff_eq.mpr hpj
        simp [hbq, hjid]
      · have hbq : (p.1 == j) = false := beq_false_of_ne hpj
        simp only [hbq, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem mem_liveErase_iff {G : PebDAG} {live : SubcfgLive G} {id : Nat}
    {q : Nat × PebSubcfg G} :
    q ∈ liveErase live id ↔ q ∈ live ∧ q.1 ≠ id := by
  simp [liveErase, List.mem_filter]

private def translateSubcfgEvent {G : PebDAG} (k : Nat) (idMap : Nat → Option Nat) :
    SubcfgEvent G → LConfigEvent G
  | .introVert _ v =>
      match G.parents v with
      | none => .introSource v
      | some _ => .introInternal v
  | .introSink _ => .introSink
  | .merge _ oid iid u => .merge ((idMap oid).getD k) ((idMap iid).getD k) u
  | .erase id => .erase ((idMap id).getD k)

private def stepIdMap {G : PebDAG} (k : Nat) (idMap : Nat → Option Nat) :
    SubcfgEvent G → (Nat → Option Nat)
  | .erase _ => idMap
  | e => fun x => if x = e.targetId then some k else idMap x

private def translateSubcfgList {G : PebDAG} :
    Nat → (Nat → Option Nat) → List (SubcfgEvent G) → List (LConfigEvent G)
  | _, _, [] => []
  | k, idMap, e :: es =>
      translateSubcfgEvent k idMap e :: translateSubcfgList (k + 1) (stepIdMap k idMap e) es

private theorem lConfigTracePeak_cons {G : PebDAG} (L : LConfig G) (tr : List (LConfig G)) :
    lConfigTracePeak (L :: tr) = max L.cost (lConfigTracePeak tr) := by
  unfold lConfigTracePeak
  have hgen : ∀ (xs : List (LConfig G)) (a : Nat),
      xs.foldl (fun acc x => max acc x.cost) a = max a (xs.foldl (fun acc x => max acc x.cost) 0) := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max a x.cost), ih x.cost, Nat.max_assoc]
  simpa [List.foldl_cons] using hgen tr L.cost

private theorem translateSubcfgList_spec {G : PebDAG} :
    ∀ (es : List (SubcfgEvent G)) (k : Nat) (idMap : Nat → Option Nat)
      (live : SubcfgLive G) (used : Finset Nat) (L : LConfig G),
      subcfgEventsValid live used es →
      (∀ p ∈ L, p.1 < k) →
      (∀ q ∈ live, q.1 ∈ used) →
      (∀ x, (idMap x).isSome = true ↔ x ∈ used) →
      (∀ x y j, idMap x = some j → idMap y = some j → x = y) →
      (∀ x j, idMap x = some j → j < k) →
      (∀ id j, idMap id = some j → LConfig.lookupId L j = (liveLookup live id).map pebSubcfgToLPebble) →
      (∀ p ∈ L, ∃ q ∈ live, q.2.head = p.2.head ∧ p.2.white = q.2.white ∧ idMap q.1 = some p.1) →
      let les := translateSubcfgList k idMap es
      lConfigValid k L les = true ∧
      lConfigTracePeak (lConfigTrace k L les) ≤ subcfgEventsPeak live es ∧
      (∀ sub, (∃ id, liveLookup (runSubcfgEvents live es) id = some sub) →
        ∃ j, (j, pebSubcfgToLPebble sub) ∈ lConfigRun k L les) := by
  intro es
  induction es with
  | nil =>
    intro k idMap live used L _ _ hused hdom _ _ hlk hsub
    refine ⟨rfl, ?_, fun sub ⟨id, hid⟩ => ?_⟩
    · simp [translateSubcfgList, lConfigTrace, lConfigTracePeak, subcfgEventsPeak]
      exact lConfig_cost_le_livePebbles (fun p hp => by
        obtain ⟨q, hq, h1, h2, _⟩ := hsub p hp; exact ⟨q, hq, h1, h2⟩)
    · dsimp only [runSubcfgEvents] at hid
      have hid_u : id ∈ used := hused _ (liveLookup_mem_and_eq hid)
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ((hdom id).mpr hid_u)
      have hlkL : LConfig.lookupId L j = some (pebSubcfgToLPebble sub) := by
        rw [hlk id j hj, hid]; rfl
      unfold LConfig.lookupId at hlkL
      cases hf : L.find? (fun p => p.1 == j) with
      | none => rw [hf] at hlkL; cases hlkL
      | some p =>
        rw [hf] at hlkL
        have hpm := List.mem_of_find?_eq_some hf
        have hp2 : p.2 = pebSubcfgToLPebble sub := Option.some.inj (by simpa using hlkL)
        exact ⟨p.1, by rcases p with ⟨a, b⟩; dsimp only at hp2; subst hp2; exact hpm⟩
  | cons e rest ih =>
    intro k idMap live used L hval hltK hused hdom hinj hmaplt hlk hsub
    obtain ⟨he_val, hrest_val⟩ := hval
    let le := translateSubcfgEvent k idMap e
    let idMap' : Nat → Option Nat := stepIdMap k idMap e
    let used' := match e with | .erase _ => used | _ => insert e.targetId used
    let live' := applySubcfgEvent live e
    let L' := le.apply k L
    have hcost_now : L.cost ≤ (livePebbles live).card :=
      lConfig_cost_le_livePebbles (fun p hp => by
        obtain ⟨q, hq, h1, h2, _⟩ := hsub p hp; exact ⟨q, hq, h1, h2⟩)
    have hstep : le.isValid L = true ∧
        (∀ p ∈ L', p.1 < k + 1) ∧
        (∀ q ∈ live', q.1 ∈ used') ∧
        (∀ x, (idMap' x).isSome = true ↔ x ∈ used') ∧
        (∀ x y j, idMap' x = some j → idMap' y = some j → x = y) ∧
        (∀ x j, idMap' x = some j → j < k + 1) ∧
        (∀ id j, idMap' id = some j →
          LConfig.lookupId L' j = (liveLookup live' id).map pebSubcfgToLPebble) ∧
        (∀ p ∈ L', ∃ q ∈ live', q.2.head = p.2.head ∧ p.2.white = q.2.white ∧ idMap' q.1 = some p.1) := by
      cases e with
      | introVert id v =>
        have hid_fresh : id ∉ used := he_val
        have hL'_eq : L' = L ++ [(k, ⟨some v, dagParentSet G v⟩)] := by
          dsimp only [L', le, translateSubcfgEvent]
          cases hp : G.parents v with
          | none => simp [LConfigEvent.apply, LConfigEvent.output, hp, dagParentSet]
          | some uw => rcases uw with ⟨u, w⟩; simp [LConfigEvent.apply, LConfigEvent.output, hp, dagParentSet]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [le, translateSubcfgEvent]
          cases hp : G.parents v <;> simp [LConfigEvent.isValid, LConfigEvent.output, hp]
        · intro p hp; rw [hL'_eq, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact Nat.lt_succ_of_lt (hltK p hp)
          · omega
        · intro q hq; dsimp only [live', applySubcfgEvent, used', SubcfgEvent.targetId] at hq ⊢
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hused q hq')
        · intro x; dsimp only [idMap', stepIdMap, used', SubcfgEvent.targetId]
          by_cases hx : x = id
          · subst hx; simp
          · simp [hx, hdom x]
        · intro x y j hx hy; dsimp only [idMap', stepIdMap, SubcfgEvent.targetId] at hx hy
          by_cases hxi : x = id <;> by_cases hyi : y = id
          · exact hxi.trans hyi.symm
          · simp only [hxi, hyi, ↓reduceIte, Option.some.injEq] at hx hy
            have := hmaplt y j hy; omega
          · simp only [hxi, hyi, ↓reduceIte, Option.some.injEq] at hx hy
            have := hmaplt x j hx; omega
          · simp only [hxi, hyi, ↓reduceIte] at hx hy; exact hinj x y j hx hy
        · intro x j hx; dsimp only [idMap', stepIdMap, SubcfgEvent.targetId] at hx
          by_cases hxi : x = id
          · simp only [hxi, ↓reduceIte, Option.some.injEq] at hx; omega
          · simp only [hxi, ↓reduceIte] at hx; exact Nat.lt_succ_of_lt (hmaplt x j hx)
        · intro x j hx; rw [hL'_eq, lConfig_lookupId_append_fresh (fun p hp => by have := hltK p hp; omega)]
          dsimp only [idMap', stepIdMap, live', applySubcfgEvent, liveLookup, SubcfgEvent.targetId] at hx ⊢
          by_cases hxi : x = id
          · subst hxi; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
            simp [pebSubcfgToLPebble]
          · simp only [hxi, ↓reduceIte] at hx
            have hjk : j ≠ k := by have := hmaplt x j hx; omega
            have hbq : (id == x) = false := beq_false_of_ne (Ne.symm hxi)
            simp only [hjk, hbq, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
            exact hlk x j hx
        · intro p hp; rw [hL'_eq, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · obtain ⟨q, hq, h1, h2, h3⟩ := hsub p hp
            have hqne : q.1 ≠ id := fun h => hid_fresh (h ▸ hused q hq)
            exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2,
              by simp [idMap', stepIdMap, SubcfgEvent.targetId, hqne, h3]⟩
          · exact ⟨(id, ⟨some v, dagParentSet G v⟩), List.mem_cons_self, rfl, rfl,
              by simp [idMap', stepIdMap, SubcfgEvent.targetId]⟩
      | introSink id =>
        have hid_fresh : id ∉ used := he_val
        have hL'_eq : L' = L ++ [(k, ⟨none, {G.sink}⟩)] := rfl
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; rw [hL'_eq, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact Nat.lt_succ_of_lt (hltK p hp)
          · omega
        · intro q hq; dsimp only [live', applySubcfgEvent, used', SubcfgEvent.targetId] at hq ⊢
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hused q hq')
        · intro x; dsimp only [idMap', stepIdMap, used', SubcfgEvent.targetId]
          by_cases hx : x = id
          · subst hx; simp
          · simp [hx, hdom x]
        · intro x y j hx hy; dsimp only [idMap', stepIdMap, SubcfgEvent.targetId] at hx hy
          by_cases hxi : x = id <;> by_cases hyi : y = id
          · exact hxi.trans hyi.symm
          · simp only [hxi, hyi, ↓reduceIte, Option.some.injEq] at hx hy
            have := hmaplt y j hy; omega
          · simp only [hxi, hyi, ↓reduceIte, Option.some.injEq] at hx hy
            have := hmaplt x j hx; omega
          · simp only [hxi, hyi, ↓reduceIte] at hx hy; exact hinj x y j hx hy
        · intro x j hx; dsimp only [idMap', stepIdMap, SubcfgEvent.targetId] at hx
          by_cases hxi : x = id
          · simp only [hxi, ↓reduceIte, Option.some.injEq] at hx; omega
          · simp only [hxi, ↓reduceIte] at hx; exact Nat.lt_succ_of_lt (hmaplt x j hx)
        · intro x j hx; rw [hL'_eq, lConfig_lookupId_append_fresh (fun p hp => by have := hltK p hp; omega)]
          dsimp only [idMap', stepIdMap, live', applySubcfgEvent, liveLookup, SubcfgEvent.targetId] at hx ⊢
          by_cases hxi : x = id
          · subst hxi; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
            simp [pebSubcfgToLPebble]
          · simp only [hxi, ↓reduceIte] at hx
            have hjk : j ≠ k := by have := hmaplt x j hx; omega
            have hbq : (id == x) = false := beq_false_of_ne (Ne.symm hxi)
            simp only [hjk, hbq, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
            exact hlk x j hx
        · intro p hp; rw [hL'_eq, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · obtain ⟨q, hq, h1, h2, h3⟩ := hsub p hp
            have hqne : q.1 ≠ id := fun h => hid_fresh (h ▸ hused q hq)
            exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2,
              by simp [idMap', stepIdMap, SubcfgEvent.targetId, hqne, h3]⟩
          · exact ⟨(id, ⟨none, {G.sink}⟩), List.mem_cons_self, rfl, rfl,
              by simp [idMap', stepIdMap, SubcfgEvent.targetId]⟩
      | merge id oid iid u =>
        obtain ⟨hid_fresh, o, i, ho, hi, hihd, huo⟩ := he_val
        have hoid_u : oid ∈ used := hused _ (liveLookup_mem_and_eq ho)
        have hiid_u : iid ∈ used := hused _ (liveLookup_mem_and_eq hi)
        obtain ⟨jo, hjo⟩ := Option.isSome_iff_exists.mp ((hdom oid).mpr hoid_u)
        obtain ⟨ji, hji⟩ := Option.isSome_iff_exists.mp ((hdom iid).mpr hiid_u)
        have hlo : LConfig.lookupId L jo = some (pebSubcfgToLPebble o) := by
          rw [hlk oid jo hjo, ho]; rfl
        have hli : LConfig.lookupId L ji = some (pebSubcfgToLPebble i) := by
          rw [hlk iid ji hji, hi]; rfl
        have hout : LConfigEvent.output L le = some ⟨o.head, (o.white.erase u) ∪ i.white⟩ := by
          dsimp only [le, translateSubcfgEvent, LConfigEvent.output]
          rw [hjo, hji]; simp only [Option.getD_some, hlo, hli]
          simp [pebSubcfgToLPebble, huo, hihd]
        have hL'_eq : L' = L ++ [(k, ⟨o.head, (o.white.erase u) ∪ i.white⟩)] := by
          dsimp only [L', le, translateSubcfgEvent, LConfigEvent.apply]
          rw [show LConfigEvent.output L (.merge ((idMap oid).getD k) ((idMap iid).getD k) u) =
            some ⟨o.head, (o.white.erase u) ∪ i.white⟩ from hout]
        have hlive'_eq : live' = (id, ⟨o.head, (o.white.erase u) ∪ i.white⟩) :: live := by
          simp [live', applySubcfgEvent, ho, hi]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [LConfigEvent.isValid, le, translateSubcfgEvent] at hout ⊢
          rw [hout]; rfl
        · intro p hp; rw [hL'_eq, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact Nat.lt_succ_of_lt (hltK p hp)
          · omega
        · intro q hq; rw [hlive'_eq] at hq
          dsimp only [used', SubcfgEvent.targetId]
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hused q hq')
        · intro x; dsimp only [idMap', stepIdMap, used', SubcfgEvent.targetId]
          by_cases hx : x = id
          · subst hx; simp
          · simp [hx, hdom x]
        · intro x y j hx hy; dsimp only [idMap', stepIdMap, SubcfgEvent.targetId] at hx hy
          by_cases hxi : x = id <;> by_cases hyi : y = id
          · exact hxi.trans hyi.symm
          · simp only [hxi, hyi, ↓reduceIte, Option.some.injEq] at hx hy
            have := hmaplt y j hy; omega
          · simp only [hxi, hyi, ↓reduceIte, Option.some.injEq] at hx hy
            have := hmaplt x j hx; omega
          · simp only [hxi, hyi, ↓reduceIte] at hx hy; exact hinj x y j hx hy
        · intro x j hx; dsimp only [idMap', stepIdMap, SubcfgEvent.targetId] at hx
          by_cases hxi : x = id
          · simp only [hxi, ↓reduceIte, Option.some.injEq] at hx; omega
          · simp only [hxi, ↓reduceIte] at hx; exact Nat.lt_succ_of_lt (hmaplt x j hx)
        · intro x j hx; rw [hL'_eq, hlive'_eq,
            lConfig_lookupId_append_fresh (fun p hp => by have := hltK p hp; omega)]
          dsimp only [idMap', stepIdMap, liveLookup, SubcfgEvent.targetId] at hx ⊢
          by_cases hxi : x = id
          · subst hxi; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
            simp [pebSubcfgToLPebble]
          · simp only [hxi, ↓reduceIte] at hx
            have hjk : j ≠ k := by have := hmaplt x j hx; omega
            have hbq : (id == x) = false := beq_false_of_ne (Ne.symm hxi)
            simp only [hjk, hbq, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
            exact hlk x j hx
        · intro p hp; rw [hL'_eq, List.mem_append, List.mem_singleton] at hp
          rw [hlive'_eq]
          rcases hp with hp | rfl
          · obtain ⟨q, hq, h1, h2, h3⟩ := hsub p hp
            have hqne : q.1 ≠ id := fun h => hid_fresh (h ▸ hused q hq)
            exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2,
              by simp [idMap', stepIdMap, SubcfgEvent.targetId, hqne, h3]⟩
          · exact ⟨(id, ⟨o.head, (o.white.erase u) ∪ i.white⟩), List.mem_cons_self, rfl, rfl,
              by simp [idMap', stepIdMap, SubcfgEvent.targetId]⟩
      | erase id =>
        let targetK := (idMap id).getD k
        have hL'_eq : L' = L.filter (fun p => p.1 != targetK) := rfl
        have hlive'_eq : live' = liveErase live id := rfl
        refine ⟨rfl, ?_, ?_, hdom, hinj, fun x j hx => Nat.lt_succ_of_lt (hmaplt x j hx), ?_, ?_⟩
        · intro p hp; rw [hL'_eq, List.mem_filter] at hp
          exact Nat.lt_succ_of_lt (hltK p hp.1)
        · intro q hq; rw [hlive'_eq, mem_liveErase_iff] at hq
          exact hused q hq.1
        · intro x j hx; rw [hL'_eq, hlive'_eq, lConfig_lookupId_filter_ne, liveLookup_liveErase_eq]
          dsimp only [idMap', stepIdMap] at hx
          cases hidm : idMap id with
          | none =>
            have htk : targetK = k := by simp [targetK, hidm]
            have hjk : j ≠ k := by have := hmaplt x j hx; omega
            have hxi : x ≠ id := fun h => by rw [h, hidm] at hx; cases hx
            simp only [htk, hjk, hxi, ↓reduceIte]
            exact hlk x j hx
          | some jid =>
            have htk : targetK = jid := by simp [targetK, hidm]
            by_cases hxi : x = id
            · subst hxi; rw [hidm] at hx; injection hx with hjj; subst hjj; simp [htk]
            · have hne : j ≠ jid := fun h => hxi (hinj x id j hx (h ▸ hidm))
              simp only [htk, hne, hxi, ↓reduceIte]
              exact hlk x j hx
        · intro p hp; rw [hL'_eq, List.mem_filter] at hp
          obtain ⟨q, hq, h1, h2, h3⟩ := hsub p hp.1
          have hqne : q.1 ≠ id := fun heq => by
            have hpne : p.1 ≠ targetK := by simpa using hp.2
            have htk : targetK = p.1 := by dsimp only [targetK]; rw [← heq, h3]; rfl
            exact hpne htk.symm
          exact ⟨q, (mem_liveErase_iff).mpr ⟨hq, hqne⟩, h1, h2, h3⟩
    obtain ⟨hv_e, hlt', hused', hdom', hinj', hmaplt', hlk', hsub'⟩ := hstep
    obtain ⟨hv_r, hpk_r, hfin_r⟩ := ih (k + 1) idMap' live' used' L'
      hrest_val hlt' hused' hdom' hinj' hmaplt' hlk' hsub'
    refine ⟨?_, ?_, hfin_r⟩
    · simp only [translateSubcfgList, lConfigValid, Bool.and_eq_true]
      exact ⟨hv_e, hv_r⟩
    · simp only [translateSubcfgList, lConfigTrace, lConfigTracePeak_cons, subcfgEventsPeak]
      exact max_le_max hcost_now hpk_r

/-- **Choice-Free `SubcfgDeriv → LConfigDeriv` Embedding (`subcfgDeriv_to_lConfigDeriv`):**
every pebble-subconfiguration derivation `D : SubcfgDeriv G` compiles choice-freely into a
labeled `L`-configuration derivation `D_L : LConfigDeriv G` with `D_L.peak ≤ D.peak`. -/
def subcfgDeriv_to_lConfigDeriv {G : PebDAG} (D : SubcfgDeriv G) :
    { D_L : LConfigDeriv G // D_L.peak ≤ D.peak } :=
  let les := translateSubcfgList 0 (fun _ => none) D.events
  have hspec := translateSubcfgList_spec D.events 0 (fun _ => none) [] ∅ [] D.hvalid
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ => by simp) (fun _ _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ h => by cases h)
  ⟨{ events := les
     valid := hspec.1
     derives_empty := hspec.2.2 ⟨none, ∅⟩ ⟨D.finalId, D.hfinal⟩ }, hspec.2.1⟩

/-- **Support-Bounded Horn Refutation to `LConfigDeriv G` (`hornSupportRefutation_to_lConfigDeriv`):**
every `HornSupportRefutation G` with support bound `s` compiles to an `LConfigDeriv G` of peak
`≤ s + 3`, and via `lConfigDeriv_to_bwPebTrace` into a complete `BWPebTrace G` of peak `≤ s + 3`. -/
theorem hornSupportRefutation_to_lConfigDeriv {G : PebDAG} (ref : HornSupportRefutation G) :
    (∃ D : LConfigDeriv G, D.peak ≤ ref.maxSpace + 3) ∧
    bwPebCost G ≤ ref.maxSpace + 3 := by
  obtain ⟨Ds, hDs⟩ := hornSupportRefutation_to_subcfgDeriv ref
  let r := subcfgDeriv_to_lConfigDeriv Ds
  have hpk : r.1.peak ≤ ref.maxSpace + 3 := le_trans r.2 hDs
  exact ⟨⟨r.1, hpk⟩, le_trans (lConfig_cost_ge_bwPeb r.1) hpk⟩

/-- **Universal `pebXorCNF` Clause-Space-to-`L`-Configuration Projection (`ResConfigProof`):**
for EVERY fan-in-`2` DAG `G : PebDAG` and EVERY blackboard Resolution refutation
`π : ResConfigProof (pebXorCNF G)`, there exists an `LConfigDeriv G` of peak `≤ π.clauseSpace + 3`,
hence `bwPebCost G ≤ π.clauseSpace + 3`. -/
theorem pebXorCNF_resConfig_to_lConfigDeriv {G : PebDAG} (π : ResConfigProof (pebXorCNF G)) :
    (∃ D : LConfigDeriv G, D.peak ≤ π.clauseSpace + 3) ∧
    bwPebCost G ≤ π.clauseSpace + 3 := by
  obtain ⟨ref, _, hmax⟩ := resConfig_to_xorRefutation π
  obtain ⟨href, _, hmaxH⟩ := xorRefutation_to_hornSupportRefutation ref
  rw [hmax] at hmaxH
  rw [← hmaxH]
  exact hornSupportRefutation_to_lConfigDeriv href

/-- **Universal `pebXorCNF` Clause-Space-to-`L`-Configuration Projection (`ResSpaceProof`):**
for EVERY fan-in-`2` DAG `G : PebDAG` and EVERY `ResSpaceProof (pebXorCNF G)` `π`, there exists an
`LConfigDeriv G` of peak `≤ resClauseSpace π + 3`, hence `bwPebCost G ≤ resClauseSpace π + 3`. -/
theorem pebXorCNF_resSpace_to_lConfigDeriv {G : PebDAG} (π : ResSpaceProof (pebXorCNF G)) :
    (∃ D : LConfigDeriv G, D.peak ≤ resClauseSpace π + 3) ∧
    bwPebCost G ≤ resClauseSpace π + 3 := by
  have hpres := resSpace_to_resConfig_preserves π
  obtain ⟨⟨D, hD⟩, hbw⟩ := pebXorCNF_resConfig_to_lConfigDeriv (resSpace_to_resConfig π)
  exact ⟨⟨D, le_trans hD (Nat.add_le_add_right hpres.2.1 3)⟩,
    le_trans hbw (Nat.add_le_add_right hpres.2.1 3)⟩

/-- **Support-Bounded `pebOR2CNF` `L`-Configuration Projection (`pebOR2CNF_to_lConfigDeriv_of_support`):**
every blackboard Resolution refutation `π : ResConfigProof (pebOR2CNF G)` equipped with an
`OR2SupportWitness π s` compiles to an `LConfigDeriv G` of peak `≤ s + 3` and satisfies
`bwPebCost G ≤ s + 3`. -/
theorem pebOR2CNF_to_lConfigDeriv_of_support {G : PebDAG}
    {π : ResConfigProof (pebOR2CNF G)} {s : Nat} (W : OR2SupportWitness π s) :
    (∃ D : LConfigDeriv G, D.peak ≤ s + 3) ∧ bwPebCost G ≤ s + 3 := by
  obtain ⟨⟨tr, htr⟩, hbw⟩ := pebOR2CNF_clauseSpace_to_bwPebble_of_support W
  classical
  let cfgAt : Nat → List (Clause (2 * G.numVerts)) := fun t => resConfigRun [] (π.steps.take t)
  let sets : Nat → Set (Fin G.numVerts → Bool) := fun t => SatOR2 (G := G) (cfgAt t)
  let nextH : Nat → Set (Fin G.numVerts → Bool) → Set (Fin G.numVerts → Bool) := fun t cur =>
    if sets t ⊆ sets (t + 1) then
      projSet cur (W.supports (t + 1))
    else if h : ∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1) then
      projSet (cur ∩ { z | pebVertAx G (Classical.choose h) z }) (W.supports (t + 1))
    else
      projSet (cur ∩ { z | z G.sink = false }) (W.supports (t + 1))
  let H : Nat → Set (Fin G.numVerts → Bool) := Nat.rec Set.univ (fun t cur => nextH t cur)
  have hstep_valid : ∀ t, t < π.length →
      (sets t ⊆ sets (t + 1)) ∨
      (∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1)) ∨
      (sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1)) := by
    intro t ht
    have htake : ∀ (cfg : List (Clause (2 * G.numVerts))) (ss : List (ResConfigStep (2 * G.numVerts)))
        (r : Nat) (hr : r < ss.length), resConfigValid (pebOR2CNF G) cfg ss = true →
        (ss[r]'hr).isValid (pebOR2CNF G) (resConfigRun cfg (ss.take r)) = true ∧
        resConfigRun cfg (ss.take (r + 1)) = (ss[r]'hr).next (resConfigRun cfg (ss.take r)) := by
      intro cfg ss
      induction ss generalizing cfg with
      | nil => intro r hr; cases hr
      | cons st rest ih =>
        intro r hr hv
        simp only [resConfigValid, Bool.and_eq_true] at hv
        cases r with
        | zero => exact ⟨hv.1, rfl⟩
        | succ r' => exact ih (st.next cfg) r' (Nat.lt_of_succ_lt_succ hr) hv.2
    obtain ⟨hval, hnext⟩ := htake [] π.steps t ht π.valid
    have hsound := resConfig_pebOR2_step_sound (G := G) hval
    have hcfg : cfgAt (t + 1) = (π.steps[t]'ht).next (cfgAt t) := hnext
    simpa only [sets, hcfg] using hsound
  have hproj_sub : ∀ {A S : Set (Fin G.numVerts → Bool)} {U : Finset (Fin G.numVerts)},
      A ⊆ S → (∀ z z', (∀ v ∈ U, z' v = z v) → z ∈ S → z' ∈ S) → projSet A U ⊆ S :=
    fun hAS hLoc _ ⟨y, hy, ha⟩ => hLoc y _ ha (hAS hy)
  have hH_inv : ∀ t, t ≤ π.length → IsHornClosed (H t) ∧ H t ⊆ sets t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨isHornClosed_univ _, ?_⟩
      change Set.univ ⊆ SatOR2 (G := G) []
      rw [satOR2_nil]
    | succ t ih =>
      intro htle
      have htlt : t < π.length := Nat.lt_of_succ_le htle
      obtain ⟨hHorn, hSub⟩ := ih (Nat.le_of_lt htlt)
      change IsHornClosed (nextH t (H t)) ∧ nextH t (H t) ⊆ sets (t + 1)
      dsimp only [nextH]
      split_ifs with hweak hvert
      · exact ⟨isHornClosed_projSet hHorn _,
          hproj_sub (hSub.trans hweak) (W.local_sets (t + 1) htle)⟩
      · have hv := Classical.choose_spec hvert
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_pebVertAx G _)) _, ?_⟩
        exact hproj_sub (fun z hz => hv ⟨hSub hz.1, hz.2⟩) (W.local_sets (t + 1) htle)
      · have hsink : sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1) := by
          rcases hstep_valid t htlt with h1 | h2 | h3
          · exact absurd h1 hweak
          · exact absurd h2 hvert
          · exact h3
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_sinkFalse G)) _, ?_⟩
        exact hproj_sub (fun z hz => hsink ⟨hSub hz.1, hz.2⟩) (W.local_sets (t + 1) htle)
  let href : HornSupportRefutation G := {
    len := π.length
    maxSpace := s
    sets := H
    supports := W.supports
    start_univ := rfl
    end_empty := by
      have hsub := (hH_inv π.length le_rfl).2
      have hemp : sets π.length = ∅ := by
        simp only [sets, cfgAt, ResConfigProof.length, List.take_length]
        exact satOR2_empty_of_mem_nil π.derives_nil
      rw [hemp] at hsub
      exact Set.subset_empty_iff.mp hsub
    horn_closed := fun t ht => (hH_inv t ht).1
    support_card_le := W.support_card_le
    local_sets := fun t _ z z' hagree hz => by
      cases t with
      | zero => exact Set.mem_univ _
      | succ k =>
        change z' ∈ nextH k (H k)
        change z ∈ nextH k (H k) at hz
        dsimp only [nextH] at hz ⊢
        split_ifs at hz ⊢ <;>
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
    step_valid := fun t _ => by
      change (H t ⊆ nextH t (H t)) ∨
        (∃ v : Fin G.numVerts, H t ∩ { z | pebVertAx G v z } ⊆ nextH t (H t)) ∨
        (H t ∩ { z | z G.sink = false } ⊆ nextH t (H t))
      dsimp only [nextH]
      split_ifs with hweak hvert
      · left; exact subset_projSet _ _
      · right; left; exact ⟨Classical.choose hvert, subset_projSet _ _⟩
      · right; right; exact subset_projSet _ _
  }
  exact ⟨(hornSupportRefutation_to_lConfigDeriv href).1, hbw⟩

/-- **Bundled `OR₂` Projection & `L`-Configuration Compiler Summary
(`nordstrom_hastad_or2_projection_summary`):**
combines unconditional `pebOR2CNF` properties (4-CNF width, linear size, `ImplBlob` step soundness,
Hall white-locality, black hitting-set, and disjoint-subgraph capacity) with universal `pebXorCNF`
and support-bounded `pebOR2CNF` compilation into `LConfigDeriv G` and `BWPebTrace G`. -/
theorem nordstrom_hastad_or2_projection_summary (G : PebDAG) :
    (CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      (pebOR2CNF G).length ≤ 4 * G.numVerts + 2 ∧
      ∃ π : DAGResProof (pebOR2CNF G), π.size ≤ 10 * G.numVerts + 5 ∧ π.width ≤ 4) ∧
    (∀ (M : List (Clause (2 * G.numVerts))) (B : Finset (Fin G.numVerts)),
      ∃ S : Finset (Fin G.numVerts), S.card ≤ cfgResClauseSpace M ∧ Disjoint S B ∧
        ∀ W, ImplBlob M B W ↔ ImplBlob M B (W ∩ (B ∪ S))) ∧
    (∀ π : ResConfigProof (pebXorCNF G),
      (∃ D : LConfigDeriv G, D.peak ≤ π.clauseSpace + 3) ∧ bwPebCost G ≤ π.clauseSpace + 3) ∧
    (∀ π : ResSpaceProof (pebXorCNF G),
      (∃ D : LConfigDeriv G, D.peak ≤ resClauseSpace π + 3) ∧ bwPebCost G ≤ resClauseSpace π + 3) ∧
    (∀ (π : ResConfigProof (pebOR2CNF G)) (s : Nat), OR2SupportWitness π s →
      (∃ D : LConfigDeriv G, D.peak ≤ s + 3) ∧ bwPebCost G ≤ s + 3) :=
  ⟨⟨pebOR2CNF_unsat G, cnfWidth_pebOR2CNF_le_4 G, pebOR2CNF_length_le G,
      pebOR2CNF_dagRes_linear_const_width G⟩,
   fun M B => by
     obtain ⟨S, hcard, hdisj, hiff, _⟩ := or2_hall_white_locality M B
     exact ⟨S, hcard, hdisj, hiff⟩,
   pebXorCNF_resConfig_to_lConfigDeriv,
   pebXorCNF_resSpace_to_lConfigDeriv,
   fun _ _ W => pebOR2CNF_to_lConfigDeriv_of_support W⟩

end PNP.NordstromHastadOR2SpaceProjection
