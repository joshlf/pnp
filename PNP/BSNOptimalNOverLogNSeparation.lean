/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSNUniversalSpaceProjectionCore
import PNP.PTCOmegaNOverLogNPebblingLB
import PNP.BenSassonDAGSizeSpaceTradeoffs
import PNP.PCRSizeSpaceTradeoffAllFields

/-!
# Optimal `Ω(N / log N)` Clause-Space Separation and Simultaneous Time–Space Trade-Offs (BSN 2008)

This module proves the **optimal `Ω(N / log N)` vs. `O(N)` clause-space-versus-length separation in
Resolution** of Ben-Sasson & Nordström (*FOCS 2008*, `doi:10.1109/focs.2008.42`) and Nordström
(*LMCS* 9(3):15, 2013, `doi:10.2168/lmcs-9(3:15)2013`), together with general non-authoritarian
simultaneous length–space trade-offs:

1. **Black–White Superconcentrator Bottleneck (`Section 1`):**
   - `BWPebSeq G`: `Finset`-valued black–white pebbling traces on an ambient `IdxDAG`, with canonical
     embedding `bwTrace_toBWPebSeq : BWPebTrace G → BWPebSeq (pebToIdxDAG G)`.
   - `BWPebledIn` and `BWEvalIn`: whenever a vertex `v` is pebbled during `[t₁, t₂]` and absent from
     both endpoints `t₁` and `t₂`, either a black pebble is placed on `v` or a white pebble is
     removed from `v` at some step `q ∈ [t₁, t₂)` with all predecessors pebbled at step `q`.
   - `superconcentrator_bw_pebbling_bottleneck`: in any `n`-superconcentrator embedded in `G`, if
     `B` outputs are pebbled during `[t₁, t₂]` with `2 * |((peb t₁ ∪ peb t₂) ∩ φ.verts)| < |B|`,
     then at least `n - |((peb t₁ ∪ peb t₂) ∩ φ.verts)|` inputs undergo a black–white evaluation
     step during `[t₁, t₂)`.
2. **Tight `Θ(N / log N)` Black–White Pebbling on Linear-Size Fan-in-2 DAGs (`Section 2`):**
   - `ptc_bw_interval_lemma`: inductive two-endpoint Gilbert–Tarjan / Paul–Tarjan–Celoni interval
     accounting upgraded to black–white pebbling on `ptcGraph i` (`200 * 2^i` outputs, size
     `≤ 204800 * (i + 1) * 2 ^ i`).
   - `ptc_bw_pebbling_omega_n_over_log_n`: `m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1)`,
     paired with the black-to-black–white simulation upper bound `bwPebCost (ptcPebDAG m) ≤
     206000 * (m / (Nat.log 2 m + 1) + 1) + 4` (`ptcPebDAG_bw_pebbling_tight`).
3. **Optimal `Ω(N / log N)` Clause-Space vs. `O(N)` Length & `O(1)` Width Separation (`Section 3`):**
   - `bsn_optimal_space_vs_length_width_separation`: for EVERY `IsNonAuthoritarian f` (`k`-ary) and
     EVERY `m`, `pebSubstCNF (ptcPebDAG m) f` is an unsatisfiable `(3 * k)`-CNF with `O(m)`
     variables/clauses admitting `O(m)` length & `O(k)` width refutations, yet EVERY
     `ResConfigProof`, `ResSpaceProof`, and `DAGResProof` requires `Ω(m / log m)` clause space /
     size, instantiated on `xorGadget 2`, `eq2Gadget`, and `maj3Gadget`, and contrasted against
     `O(1)` authoritarian collapse on the same DAG `ptcPebDAG m`.
4. **General Non-Authoritarian Simultaneous Time–Space Trade-Offs (`Section 4`):**
   - `bsn_nonAuth_resConfig_to_xorRefutation`: every `ResConfigProof (pebSubstCNF G f)` for any
     non-authoritarian `f` extracts a length- and space-preserving `XORRefutation G`.
   - `bsn_nonAuth_iterSpine_exp_tradeoff` and `bsn_nonAuth_csTradeoff_time_space`: exponential and
     parametric Resolution length–space trade-offs lifted from `pebXorCNF` to arbitrary
     `IsNonAuthoritarian f`.

## References

- Eli Ben-Sasson and Jakob Nordström (2008), *Short Proofs May Be Spacious: An Optimal Separation
  of Space and Length in Resolution*, FOCS 2008, 709–718 (`doi:10.1109/focs.2008.42`).
- Jakob Nordström (2013), *Pebble Games, Proof Complexity, and Time–Space Trade-offs*, Logical
  Methods in Computer Science 9(3):15 (`doi:10.2168/lmcs-9(3:15)2013`).
- John R. Gilbert and Robert Endre Tarjan (1978), *Variations of a pebble game on graphs*,
  Technical Report STAN-CS-78-661, Stanford University.
- Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10(1), 239–251 (`doi:10.1007/bf01683275`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP

namespace BSNOptimalNOverLogNSeparation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BenSassonTreeVsDAGSpaceCore
open PNP.BenSassonDAGSizeSpaceTradeoffs
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.SuperconcentratorGraphCore
open PNP.PTCPebblingExpansionSubgraphCore
open PNP.PTCOmegaNOverLogNPebblingLB
open PNP.PCRSizeSpaceTradeoffAllFields
open PNP.BSNSubstitutionPebblingCore
open PNP.BSNUniversalSpaceProjectionCore

/-! ## Section 1: Black–White Pebble Sequences and Superconcentrator Bottleneck -/

/-- Valid single black–white pebbling transition between `Finset Nat` black/white sets `(b, w)`
and `(b', w')` on an ambient `IdxDAG`. -/
inductive BWPebSeqStep (G : IdxDAG) (b w : Finset Nat) : Finset Nat → Finset Nat → Prop where
  | placeBlack (v : Nat) (hv : v < G.size) (hp : ∀ u ∈ G.preds v, u ∈ b ∪ w) :
      BWPebSeqStep G b w (insert v b) w
  | removeBlack (v : Nat) :
      BWPebSeqStep G b w (b.erase v) w
  | placeWhite (v : Nat) :
      BWPebSeqStep G b w b (insert v w)
  | removeWhite (v : Nat) (hv : v < G.size) (hp : ∀ u ∈ G.preds v, u ∈ b ∪ w) :
      BWPebSeqStep G b w b (w.erase v)

/-- A `Finset`-valued black–white pebbling trace on an ambient `IdxDAG`. -/
structure BWPebSeq (G : IdxDAG) where
  -- Number of time steps (`configs` are indexed `0, …, len`).
  len : Nat
  -- Black pebble set at each time `t ≤ len`.
  black : Nat → Finset Nat
  -- White pebble set at each time `t ≤ len`.
  white : Nat → Finset Nat
  -- Valid black–white transition at every step `t < len`.
  step_valid : ∀ t, t < len → BWPebSeqStep G (black t) (white t) (black (t + 1)) (white (t + 1))

/-- Combined set of all black and white pebbles (`black t ∪ white t`) at time `t`. -/
def BWPebSeq.peb {G : IdxDAG} (P : BWPebSeq G) (t : Nat) : Finset Nat :=
  P.black t ∪ P.white t

/-- A single `BWPebSeq` step modifies at most one vertex: forward cardinality growth `≤ +1`. -/
theorem BWPebSeq.card_inter_step_le {G : IdxDAG} (P : BWPebSeq G) (V : Finset Nat) {t : Nat}
    (ht : t < P.len) :
    (P.peb (t + 1) ∩ V).card ≤ (P.peb t ∩ V).card + 1 := by
  have hsub : ∃ v, P.peb (t + 1) ⊆ insert v (P.peb t) := by
    have hst := P.step_valid t ht
    generalize hb' : P.black (t + 1) = b' at hst
    generalize hw' : P.white (t + 1) = w' at hst
    cases hst with
    | placeBlack v _ _ =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with (rfl | hxB) | hxW
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxB)
      · exact Or.inr (Or.inr hxW)
    | removeBlack v =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | hxW
      · exact Or.inr (Or.inl (Finset.mem_of_mem_erase hxB))
      · exact Or.inr (Or.inr hxW)
    | placeWhite v =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | (rfl | hxW)
      · exact Or.inr (Or.inl hxB)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hxW)
    | removeWhite v _ _ =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | hxW
      · exact Or.inr (Or.inl hxB)
      · exact Or.inr (Or.inr (Finset.mem_of_mem_erase hxW))
  obtain ⟨v, hv⟩ := hsub
  have hinter : P.peb (t + 1) ∩ V ⊆ insert v (P.peb t ∩ V) := by
    intro x hx
    obtain ⟨hx1, hxV⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp (hv hx1) with rfl | hxt
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxt, hxV⟩)
  exact le_trans (Finset.card_le_card hinter) (Finset.card_insert_le _ _)

/-- A single `BWPebSeq` step modifies at most one vertex: backward cardinality bound `≤ +1`. -/
theorem BWPebSeq.card_inter_prev_le {G : IdxDAG} (P : BWPebSeq G) (V : Finset Nat) {t : Nat}
    (ht : t < P.len) :
    (P.peb t ∩ V).card ≤ (P.peb (t + 1) ∩ V).card + 1 := by
  have hsub : ∃ v, P.peb t ⊆ insert v (P.peb (t + 1)) := by
    have hst := P.step_valid t ht
    generalize hb' : P.black (t + 1) = b' at hst
    generalize hw' : P.white (t + 1) = w' at hst
    cases hst with
    | placeBlack v _ _ =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | hxW
      · exact Or.inr (Or.inl (Or.inr hxB))
      · exact Or.inr (Or.inr hxW)
    | removeBlack v =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | hxW
      · by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxv, hxB⟩))
      · exact Or.inr (Or.inr hxW)
    | placeWhite v =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | hxW
      · exact Or.inr (Or.inl hxB)
      · exact Or.inr (Or.inr (Or.inr hxW))
    | removeWhite v _ _ =>
      refine ⟨v, fun x hx => ?_⟩
      simp only [BWPebSeq.peb, hb', hw', Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hxB | hxW
      · exact Or.inr (Or.inl hxB)
      · by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hxv, hxW⟩))
  obtain ⟨v, hv⟩ := hsub
  have hinter : P.peb t ∩ V ⊆ insert v (P.peb (t + 1) ∩ V) := by
    intro x hx
    obtain ⟨hx1, hxV⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp (hv hx1) with rfl | hxt
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxt, hxV⟩)
  exact le_trans (Finset.card_le_card hinter) (Finset.card_insert_le _ _)

/-- Bridge: `(tr.cfgs[t]).ParentsPebbled v` implies `u ∈ peb t` for all `u ∈ (pebToIdxDAG G).preds v.val`. -/
private theorem parentsPebbled_to_idx {G : PebDAG} (cfg : BWPebConfig G) (v : Fin G.numVerts)
    (hp : cfg.ParentsPebbled v) :
    ∀ u ∈ (pebToIdxDAG G).preds v.val, u ∈ cfg.black.image Fin.val ∪ cfg.white.image Fin.val := by
  intro u hu
  change u ∈ pebPreds G v.val at hu
  unfold pebPreds at hu
  simp only [v.isLt, ↓reduceDIte] at hu
  cases hpar : G.parents v with
  | none => rw [hpar] at hu; cases hu
  | some uw =>
    rcases uw with ⟨u₁, u₂⟩
    rw [hpar] at hu
    obtain ⟨h1, h2⟩ := hp u₁ u₂ hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rcases Finset.mem_union.mp h1 with hb | hw
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    · rcases Finset.mem_union.mp h2 with hb | hw
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)

/-- Project any published `BWPebTrace G` on a `PebDAG` to a `BWPebSeq (pebToIdxDAG G)`. -/
def bwTrace_toBWPebSeq {G : PebDAG} (tr : BWPebTrace G) : BWPebSeq (pebToIdxDAG G) where
  len := tr.cfgs.length - 1
  black := fun t => if h : t < tr.cfgs.length then (tr.cfgs[t]'h).black.image Fin.val else ∅
  white := fun t => if h : t < tr.cfgs.length then (tr.cfgs[t]'h).white.image Fin.val else ∅
  step_valid := by
    intro t ht
    have ht1 : t + 1 < tr.cfgs.length := by have := tr.hnonempty; omega
    have ht0 : t < tr.cfgs.length := by omega
    simp only [ht0, ht1, ↓reduceDIte]
    have hstep := tr.hsteps t ht1
    generalize hnxt : tr.cfgs[t + 1]'ht1 = c' at hstep
    cases hstep with
    | placeBlack v hp =>
      simpa only [← hnxt, Finset.image_insert] using
        BWPebSeqStep.placeBlack v.val v.isLt (parentsPebbled_to_idx (tr.cfgs[t]'ht0) v hp)
    | removeBlack v =>
      simpa only [← hnxt, Finset.image_erase Fin.val_injective] using
        BWPebSeqStep.removeBlack (G := pebToIdxDAG G)
          (b := (tr.cfgs[t]'ht0).black.image Fin.val)
          (w := (tr.cfgs[t]'ht0).white.image Fin.val) v.val
    | placeWhite v =>
      simpa only [← hnxt, Finset.image_insert] using
        BWPebSeqStep.placeWhite (G := pebToIdxDAG G)
          (b := (tr.cfgs[t]'ht0).black.image Fin.val)
          (w := (tr.cfgs[t]'ht0).white.image Fin.val) v.val
    | removeWhite v hp =>
      simpa only [← hnxt, Finset.image_erase Fin.val_injective] using
        BWPebSeqStep.removeWhite v.val v.isLt (parentsPebbled_to_idx (tr.cfgs[t]'ht0) v hp)

/-- Initial configuration of `bwTrace_toBWPebSeq tr` is empty. -/
theorem bwTrace_toBWPebSeq_init {G : PebDAG} (tr : BWPebTrace G) :
    (bwTrace_toBWPebSeq tr).peb 0 = ∅ := by
  have h0 : 0 < tr.cfgs.length := tr.hnonempty
  simp [BWPebSeq.peb, bwTrace_toBWPebSeq, h0, tr.hstart]

/-- Final configuration of `bwTrace_toBWPebSeq tr` is empty. -/
theorem bwTrace_toBWPebSeq_end {G : PebDAG} (tr : BWPebTrace G) :
    (bwTrace_toBWPebSeq tr).peb (bwTrace_toBWPebSeq tr).len = ∅ := by
  have hlast : tr.cfgs.length - 1 < tr.cfgs.length := Nat.sub_lt tr.hnonempty Nat.zero_lt_one
  simp [BWPebSeq.peb, bwTrace_toBWPebSeq, hlast, tr.hend]

private theorem bwFoldl_max_card_le {G : PebDAG} (cfgs : List (BWPebConfig G)) :
    ∀ acc i (hi : i < cfgs.length),
      (cfgs[i]'hi).card ≤ cfgs.foldl (fun a c => max a c.card) acc := by
  induction cfgs with
  | nil => intro acc i hi; simp at hi
  | cons x xs ih =>
    intro acc i hi
    rcases i with _ | i
    · have htail : ∀ z (zs : List (BWPebConfig G)),
          z ≤ zs.foldl (fun a c => max a c.card) z := by
        intro z zs
        induction zs generalizing z with
        | nil => exact le_rfl
        | cons y ys ih2 =>
          simpa using le_trans (le_max_left z y.card) (ih2 (max z y.card))
      simpa using le_trans (le_max_right acc x.card) (htail (max acc x.card) xs)
    · simpa using ih (max acc x.card) i (Nat.succ_lt_succ_iff.mp hi)

/-- Every configuration of `bwTrace_toBWPebSeq tr` has cardinality at most `tr.peak`. -/
theorem bwTrace_toBWPebSeq_card_le {G : PebDAG} (tr : BWPebTrace G) (t : Nat) :
    ((bwTrace_toBWPebSeq tr).peb t).card ≤ tr.peak := by
  unfold BWPebSeq.peb bwTrace_toBWPebSeq
  dsimp only
  by_cases ht : t < tr.cfgs.length
  · simp only [ht, ↓reduceDIte]
    rw [← Finset.image_union]
    have hcard : ((tr.cfgs[t]'ht).pebbles.image Fin.val).card ≤ (tr.cfgs[t]'ht).pebbles.card :=
      Finset.card_image_le
    exact le_trans hcard (bwFoldl_max_card_le tr.cfgs 0 t ht)
  · simp [ht]

/-- `BWPebledIn P t₁ t₂ v`: vertex `v` holds either a black or white pebble at some `t ∈ [t₁, t₂]`. -/
def BWPebledIn {G : IdxDAG} (P : BWPebSeq G) (t₁ t₂ v : Nat) : Prop :=
  ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ v ∈ P.peb t

/-- `BWEvalIn P t₁ t₂ v`: vertex `v` is evaluated (present at step `q` or `q + 1` with all
predecessors pebbled at `q`) at some step `q` with `t₁ ≤ q < t₂`. -/
def BWEvalIn {G : IdxDAG} (P : BWPebSeq G) (t₁ t₂ v : Nat) : Prop :=
  ∃ q, t₁ ≤ q ∧ q < t₂ ∧ v ∈ P.peb q ∪ P.peb (q + 1) ∧ ∀ u ∈ G.preds v, u ∈ P.peb q

/-- Monotonicity of `BWPebledIn` under interval enlargement. -/
theorem BWPebledIn.mono {G : IdxDAG} {P : BWPebSeq G} {t₁ t₂ t₁' t₂' v : Nat}
    (h : BWPebledIn P t₁ t₂ v) (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') : BWPebledIn P t₁' t₂' v :=
  let ⟨t, ht1, ht2, hm⟩ := h
  ⟨t, le_trans h1 ht1, le_trans ht2 h2, hm⟩

/-- Monotonicity of `BWEvalIn` under interval enlargement. -/
theorem BWEvalIn.mono {G : IdxDAG} {P : BWPebSeq G} {t₁ t₂ t₁' t₂' v : Nat}
    (h : BWEvalIn P t₁ t₂ v) (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') : BWEvalIn P t₁' t₂' v :=
  let ⟨q, hq1, hq2, hm, hp⟩ := h
  ⟨q, le_trans h1 hq1, lt_of_lt_of_le hq2 h2, hm, hp⟩

/-- Every evaluated vertex in `[t₁, t₂)` is pebbled at some step in `[t₁, t₂]`. -/
theorem BWEvalIn.pebbledIn {G : IdxDAG} {P : BWPebSeq G} {t₁ t₂ v : Nat}
    (h : BWEvalIn P t₁ t₂ v) : BWPebledIn P t₁ t₂ v := by
  obtain ⟨q, hq1, hq2, hm, _⟩ := h
  rcases Finset.mem_union.mp hm with hq | hq1m
  · exact ⟨q, hq1, le_of_lt hq2, hq⟩
  · exact ⟨q + 1, by omega, hq2, hq1m⟩

/-- Every predecessor `u` of a vertex evaluated in `[t₁, t₂)` is pebbled during `[t₁, t₂]`. -/
theorem BWEvalIn.pred_pebbledIn {G : IdxDAG} {P : BWPebSeq G} {t₁ t₂ u v : Nat}
    (hv : BWEvalIn P t₁ t₂ v) (hu : u ∈ G.preds v) : BWPebledIn P t₁ t₂ u := by
  obtain ⟨q, hq1, hq2, _, hp⟩ := hv
  exact ⟨q, hq1, le_of_lt hq2, hp u hu⟩

/-- The sink of `G` is pebbled along `bwTrace_toBWPebSeq tr`. -/
theorem bwTrace_toBWPebSeq_sink {G : PebDAG} (tr : BWPebTrace G) :
    BWPebledIn (bwTrace_toBWPebSeq tr) 0 (bwTrace_toBWPebSeq tr).len G.sink.val := by
  obtain ⟨i, hi, hmem⟩ := tr.hsink
  refine ⟨i, Nat.zero_le _, by change i ≤ tr.cfgs.length - 1; omega, ?_⟩
  unfold BWPebSeq.peb bwTrace_toBWPebSeq
  dsimp only
  simp only [hi, ↓reduceDIte]
  rcases Finset.mem_union.mp hmem with hb | hw
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)

/-- If `v` is pebbled during `[t₁, t₂]` (`t₂ ≤ P.len`) and absent from both endpoints `t₁` and
`t₂`, then `v` undergoes a black-placement or white-removal evaluation step during `[t₁, t₂)`. -/
theorem bw_evalIn_of_mem_not_end {G : IdxDAG} {P : BWPebSeq G} {t₁ t₂ v : Nat}
    (ht₂ : t₂ ≤ P.len) (hv : BWPebledIn P t₁ t₂ v)
    (hnot1 : v ∉ P.peb t₁) (hnot2 : v ∉ P.peb t₂) :
    BWEvalIn P t₁ t₂ v := by
  classical
  obtain ⟨t, ht1t, htt2, hmem⟩ := hv
  rcases Finset.mem_union.mp hmem with hblk | hwht
  · -- Black pebble at `t` while absent at `t₁`: find first appearance `t₁ + d`.
    have hnot_b1 : v ∉ P.black t₁ := fun h => hnot1 (Finset.mem_union_left _ h)
    have hex : ∃ d, t₁ + d ≤ t ∧ v ∈ P.black (t₁ + d) :=
      ⟨t - t₁, by omega, by simpa [show t₁ + (t - t₁) = t by omega] using hblk⟩
    set d := Nat.find hex
    obtain ⟨hd_le, hd_mem⟩ := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : Nat.find hex = 0 := by omega
      rw [hd0, Nat.add_zero] at hd_mem
      exact hnot_b1 hd_mem
    let q := t₁ + (d - 1)
    have hprev : v ∉ P.black q := fun hp =>
      Nat.find_min hex (show d - 1 < d by omega) ⟨by omega, hp⟩
    have hsucc : v ∈ P.black (q + 1) := by
      simpa [q, show t₁ + (d - 1) + 1 = t₁ + d by omega] using hd_mem
    have hq_lt : q < P.len := by omega
    have hst := P.step_valid q hq_lt
    generalize hb' : P.black (q + 1) = b' at hst
    generalize hw' : P.white (q + 1) = w' at hst
    have hsucc' : v ∈ b' := hb' ▸ hsucc
    cases hst with
    | placeBlack w _ hp =>
      rcases Finset.mem_insert.mp hsucc' with rfl | hqmem
      · exact ⟨q, by omega, by omega, Finset.mem_union_right _ (Finset.mem_union_left _ hsucc), hp⟩
      · exact absurd hqmem hprev
    | removeBlack w =>
      exact absurd (Finset.mem_of_mem_erase hsucc') hprev
    | placeWhite _ =>
      exact absurd hsucc' hprev
    | removeWhite _ _ _ =>
      exact absurd hsucc' hprev
  · -- White pebble at `t` while absent at `t₂`: find first disappearance `t + d`.
    have hnot_w2 : v ∉ P.white t₂ := fun h => hnot2 (Finset.mem_union_right _ h)
    have hex : ∃ d, t + d ≤ t₂ ∧ v ∉ P.white (t + d) :=
      ⟨t₂ - t, by omega, by simpa [show t + (t₂ - t) = t₂ by omega] using hnot_w2⟩
    set d := Nat.find hex
    obtain ⟨hd_le, hd_nmem⟩ := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : Nat.find hex = 0 := by omega
      rw [hd0, Nat.add_zero] at hd_nmem
      exact hd_nmem hwht
    let q := t + (d - 1)
    have hprev : v ∈ P.white q := by
      by_contra hnot
      exact Nat.find_min hex (show d - 1 < d by omega) ⟨by omega, hnot⟩
    have hsucc : v ∉ P.white (q + 1) := by
      simpa [q, show t + (d - 1) + 1 = t + d by omega] using hd_nmem
    have hq_lt : q < P.len := by omega
    have hst := P.step_valid q hq_lt
    generalize hb' : P.black (q + 1) = b' at hst
    generalize hw' : P.white (q + 1) = w' at hst
    have hsucc' : v ∉ w' := hw' ▸ hsucc
    cases hst with
    | placeBlack _ _ _ =>
      exact absurd hprev hsucc'
    | removeBlack _ =>
      exact absurd hprev hsucc'
    | placeWhite w =>
      exact absurd (Finset.mem_insert_of_mem hprev) hsucc'
    | removeWhite w _ hp =>
      have hvw : v = w := by
        by_contra hne
        exact hsucc' (Finset.mem_erase.mpr ⟨hne, hprev⟩)
      subst hvw
      exact ⟨q, by omega, by omega, Finset.mem_union_left _ (Finset.mem_union_right _ hprev), hp⟩

/-- **Black–White Path Bottleneck Lemma:** if `v` is reachable from `u` in `G` avoiding both
endpoint configurations `P.peb t₁ ∪ P.peb t₂` and `v` is pebbled during `[t₁, t₂]`, then `u`
must undergo a black–white evaluation step during `[t₁, t₂)`. -/
theorem bw_evalIn_of_reachAvoiding {G : IdxDAG} {P : BWPebSeq G} {t₁ t₂ u v : Nat}
    (ht₂ : t₂ ≤ P.len) (hreach : ReachAvoiding G (P.peb t₁ ∪ P.peb t₂) u v)
    (hv : BWPebledIn P t₁ t₂ v) :
    BWEvalIn P t₁ t₂ u := by
  induction hreach with
  | refl _ huS =>
    exact bw_evalIn_of_mem_not_end ht₂ hv
      (fun h => huS (Finset.mem_union_left _ h))
      (fun h => huS (Finset.mem_union_right _ h))
  | step _ _ hxy hwS ih =>
    have hev := bw_evalIn_of_mem_not_end ht₂ hv
      (fun h => hwS (Finset.mem_union_left _ h))
      (fun h => hwS (Finset.mem_union_right _ h))
    exact ih (hev.pred_pebbledIn hxy)

/-- **Superconcentrator Black–White Pebbling Bottleneck Lemma:**
Let `H : IODAG n` be an `n`-superconcentrator embedded via `φ : SubDAG H G` in an ambient `IdxDAG`
`G`, and let `P : BWPebSeq G` be any black–white pebbling trace. During any interval `[t₁, t₂]`
(`t₂ ≤ P.len`), if `B : Finset (Fin n)` is a set of outputs pebbled during `[t₁, t₂]` with
`2 * ((P.peb t₁ ∪ P.peb t₂) ∩ φ.verts).card < B.card`, then there exists `A_eval : Finset (Fin n)`
of inputs evaluated during `[t₁, t₂)` such that
`n ≤ A_eval.card + ((P.peb t₁ ∪ P.peb t₂) ∩ φ.verts).card`. -/
theorem superconcentrator_bw_pebbling_bottleneck {n : Nat} {H : IODAG n} {G : IdxDAG}
    (hSC : IsSuperconcentratorCut H) (φ : SubDAG H G) (P : BWPebSeq G)
    {t₁ t₂ : Nat} (ht₂ : t₂ ≤ P.len) (B : Finset (Fin n))
    (hB : ∀ j ∈ B, BWPebledIn P t₁ t₂ (φ.map (H.out j)))
    (hlt : 2 * ((P.peb t₁ ∪ P.peb t₂) ∩ φ.verts).card < B.card) :
    ∃ A_eval : Finset (Fin n),
      (∀ i ∈ A_eval, BWEvalIn P t₁ t₂ (φ.map (H.inp i))) ∧
      n ≤ A_eval.card + ((P.peb t₁ ∪ P.peb t₂) ∩ φ.verts).card := by
  classical
  let S : Finset Nat := P.peb t₁ ∪ P.peb t₂
  let S_pre : Finset Nat := (Finset.range H.size).filter (fun x => φ.map x ∈ S)
  have hSpre_card : S_pre.card = (S ∩ φ.verts).card := by
    refine Finset.card_bij (fun x _ => φ.map x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxlt, hxS⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxS, Finset.mem_image.mpr ⟨x, hxlt, rfl⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      exact φ.map_inj x₁ x₂
        (Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1) heq
    · intro v hv
      obtain ⟨hvS, hvV⟩ := Finset.mem_inter.mp hv
      simp only [SubDAG.verts, Finset.mem_image] at hvV
      obtain ⟨x, hxlt, rfl⟩ := hvV
      exact ⟨x, Finset.mem_filter.mpr ⟨hxlt, hvS⟩, rfl⟩
  let B_clean : Finset (Fin n) := B.filter (fun j => φ.map (H.out j) ∉ S)
  let B_hit : Finset (Fin n) := B.filter (fun j => ¬ (φ.map (H.out j) ∉ S))
  have hB_split : B_clean.card + B_hit.card = B.card :=
    Finset.card_filter_add_card_filter_not _
  have hBhit_le : B_hit.card ≤ S_pre.card := by
    rw [hSpre_card]
    have hsub : B_hit.image (fun j => φ.map (H.out j)) ⊆ S ∩ φ.verts := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjS : φ.map (H.out j) ∈ S := by
        have := (Finset.mem_filter.mp hj).2
        simpa only [not_not] using this
      exact Finset.mem_inter.mpr ⟨hjS,
        Finset.mem_image.mpr ⟨H.out j, Finset.mem_range.mpr (H.out_lt j), rfl⟩⟩
    have hinj : Function.Injective (fun j : Fin n => φ.map (H.out j)) := fun j₁ j₂ heq =>
      H.out_inj (φ.map_inj _ _ (H.out_lt j₁) (H.out_lt j₂) heq)
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj] at hle
  have hBclean_gt : S_pre.card < B_clean.card := by
    have h1 : B_hit.card ≤ ((P.peb t₁ ∪ P.peb t₂) ∩ φ.verts).card := by
      simpa [S] using (hSpre_card ▸ hBhit_le)
    rw [hSpre_card]
    dsimp only [S]
    omega
  let A_eval : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => BWEvalIn P t₁ t₂ (φ.map (H.inp i)))
  let A_miss : Finset (Fin n) := Finset.univ \ A_eval
  have hsep : Separates H.toIdxDAG (A_miss.image H.inp) (B_clean.image H.out) S_pre := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have hGreach := φ.reachAvoiding S hreach
    have hjB : j ∈ B := (Finset.mem_filter.mp hj).1
    have hevA : BWEvalIn P t₁ t₂ (φ.map (H.inp i)) :=
      bw_evalIn_of_reachAvoiding ht₂ hGreach (hB j hjB)
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hevA⟩)
  have hcut := hSC A_miss B_clean S_pre hsep
  have hAmiss_card : A_miss.card + A_eval.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A_eval)
    simpa [A_miss] using h
  rw [← hSpre_card]
  exact ⟨A_eval, fun i hi => (Finset.mem_filter.mp hi).2, by omega⟩

/-- Every complete black–white pebbling of `iodagToPebDAG H hn pad` pebbles all `n` outputs of
`H` along `[0, len]`. -/
theorem iodagToPebDAG_all_outputs_bw_pebbled {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat)
    (tr : BWPebTrace (iodagToPebDAG H hn pad)) (j : Fin n) :
    BWPebledIn (bwTrace_toBWPebSeq tr) 0 (bwTrace_toBWPebSeq tr).len
      ((iodagToPebDAG_subDAG H hn pad).map (H.out j)) := by
  let P := bwTrace_toBWPebSeq tr
  have hreach := iodagToPebDAG_out_reach_sink H hn pad j
  have hS : P.peb 0 ∪ P.peb P.len = ∅ := by
    rw [bwTrace_toBWPebSeq_init, bwTrace_toBWPebSeq_end, Finset.empty_union]
  rw [← hS] at hreach
  have hev := bw_evalIn_of_reachAvoiding le_rfl hreach (bwTrace_toBWPebSeq_sink tr)
  exact hev.pebbledIn

/-! ## Section 2: Gilbert–Tarjan / Paul–Tarjan–Celoni `Ω(N / log N)` Black–White Pebbling LB -/

/-- **Rightward extension of a high-pebble interval.**
Given `f : Nat → Nat` with backward step bound `f t ≤ f (t + 1) + 1`, an interval `[a, R]` with
`f R < T`, and a subinterval `[a, b] ⊆ [a, R]` where `T ≤ f t` throughout, there exists `v` with
`b ≤ v < R` such that `T ≤ f t` on `[a, v]` and `f v ≤ T`. -/
theorem extend_ge_interval_right (f : Nat → Nat) (len : Nat)
    (hprev : ∀ t, t < len → f t ≤ f (t + 1) + 1)
    {a b R T : Nat} (hab : a ≤ b) (hbR : b ≤ R) (hRlen : R ≤ len)
    (hR : f R < T) (hge : ∀ t, a ≤ t → t ≤ b → T ≤ f t) :
    ∃ v, b ≤ v ∧ v < R ∧ f v ≤ T ∧ ∀ t, a ≤ t → t ≤ v → T ≤ f t := by
  suffices h : ∀ d, ∀ b', b' + d = R → a ≤ b' →
      (∀ t, a ≤ t → t ≤ b' → T ≤ f t) →
      ∃ v, b' ≤ v ∧ v < R ∧ f v ≤ T ∧ ∀ t, a ≤ t → t ≤ v → T ≤ f t from
    h (R - b) b (by omega) hab hge
  intro d
  induction d with
  | zero =>
    intro b' hb' _ hge'
    rw [Nat.add_zero] at hb'
    subst hb'
    have h1 := hge' b' (by omega) le_rfl
    omega
  | succ d ih =>
    intro b' hb' hab' hge'
    by_cases hnext : T ≤ f (b' + 1)
    · obtain ⟨v, hbv, hvR, hfv, hall⟩ := ih (b' + 1) (by omega) (by omega) (fun t ht1 ht2 => by
        by_cases heq : t = b' + 1
        · subst heq; exact hnext
        · exact hge' t ht1 (by omega))
      exact ⟨v, by omega, hvR, hfv, hall⟩
    · refine ⟨b', le_rfl, by omega, ?_, hge'⟩
      have hst := hprev b' (by omega)
      omega

/-- **Base case (`i = 0`) of the black–white PTC interval-accounting lemma.** -/
theorem ptc_bw_interval_lemma_zero {G : IdxDAG} (φ : SubDAG (ptcGraph 0) G) (P : BWPebSeq G)
    {σ τ : Nat} (hστ : σ ≤ τ) (hτ : τ ≤ P.len) (B : Finset (Fin (ptcN 0)))
    (hpebσ : (P.peb σ ∩ φ.verts).card ≤ 3 * ptcM 0)
    (hpebτ : (P.peb τ ∩ φ.verts).card ≤ 3 * ptcM 0)
    (hBcard : 80 * ptcM 0 ≤ B.card)
    (hB : ∀ j ∈ B, BWPebledIn P σ τ (φ.map ((ptcGraph 0).out j))) :
    ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN 0)),
      σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
      (∀ t, σ₀ ≤ t → t ≤ τ₀ → ptcM 0 ≤ (P.peb t ∩ φ.verts).card) ∧
      180 * ptcM 0 ≤ A.card ∧
      ∀ r ∈ A, BWEvalIn P σ₀ τ₀ (φ.map ((ptcGraph 0).inp r)) := by
  classical
  change (P.peb σ ∩ φ.verts).card ≤ 3 at hpebσ
  change (P.peb τ ∩ φ.verts).card ≤ 3 at hpebτ
  change 80 ≤ B.card at hBcard
  let combImg (j : Fin ptcK) : Finset Nat := (completeBipComb ptcK j).image φ.map
  have hcomb_sub : ∀ j : Fin ptcK, combImg j ⊆ φ.verts := by
    intro j x hx
    simp only [combImg, completeBipComb, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨v, ⟨t, ht, rfl⟩, rfl⟩ := hx
    simp only [SubDAG.verts, Finset.mem_image, Finset.mem_range]
    refine ⟨ptcK + j.val * ptcK + t, ?_, rfl⟩
    change ptcK + j.val * ptcK + t < ptcK + ptcK * ptcK
    have hj1 : j.val + 1 ≤ ptcK := j.isLt
    have hmul : (j.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj1
    have h1 : (j.val + 1) * ptcK = j.val * ptcK + ptcK := by ring
    omega
  have hcomb_disj : ∀ j₁ : Fin ptcK, ∀ j₂ : Fin ptcK,
      j₁ ≠ j₂ → Disjoint (combImg j₁) (combImg j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [combImg, Finset.mem_image] at hx1 hx2
    obtain ⟨v₁, hv₁, rfl⟩ := hx1
    obtain ⟨v₂, hv₂, heq⟩ := hx2
    have hlt1 : v₁ < (ptcGraph 0).size := by
      simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv₁
      obtain ⟨t, ht, rfl⟩ := hv₁
      change ptcK + j₁.val * ptcK + t < ptcK + ptcK * ptcK
      have hj1 : j₁.val + 1 ≤ ptcK := j₁.isLt
      have hmul : (j₁.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj1
      have h1 : (j₁.val + 1) * ptcK = j₁.val * ptcK + ptcK := by ring
      omega
    have hlt2 : v₂ < (ptcGraph 0).size := by
      simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv₂
      obtain ⟨t, ht, rfl⟩ := hv₂
      change ptcK + j₂.val * ptcK + t < ptcK + ptcK * ptcK
      have hj2 : j₂.val + 1 ≤ ptcK := j₂.isLt
      have hmul : (j₂.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj2
      have h1 : (j₂.val + 1) * ptcK = j₂.val * ptcK + ptcK := by ring
      omega
    have hv_eq : v₁ = v₂ := φ.map_inj v₁ v₂ hlt1 hlt2 heq.symm
    subst hv_eq
    exact Finset.disjoint_left.mp (completeBipComb_disjoint ptcK hne) hv₁ hv₂
  -- Helper: given an interval `[u, v]` with `|(peb u ∪ peb v) ∩ φ| ≤ 6`, `1 ≤ peb` throughout,
  -- and `7 ≤ B'.card`, find `180` newly evaluated inputs inside `[u, v)`.
  have hnonzero_solve : ∀ (u v : Nat) (B' : Finset (Fin (ptcN 0))),
      σ ≤ u → u ≤ v → v ≤ τ →
      (∀ t, u ≤ t → t ≤ v → 1 ≤ (P.peb t ∩ φ.verts).card) →
      ((P.peb u ∪ P.peb v) ∩ φ.verts).card ≤ 6 → 7 ≤ B'.card →
      (∀ j ∈ B', BWPebledIn P u v (φ.map ((ptcGraph 0).out j))) →
      ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN 0)),
        σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
        (∀ t, σ₀ ≤ t → t ≤ τ₀ → ptcM 0 ≤ (P.peb t ∩ φ.verts).card) ∧
        180 * ptcM 0 ≤ A.card ∧
        ∀ r ∈ A, BWEvalIn P σ₀ τ₀ (φ.map ((ptcGraph 0).inp r)) := by
    intro u v B' hσu huv hvτ hge hSuv hB'c hB'
    have hex_j : ∃ j ∈ B', Disjoint (P.peb u ∪ P.peb v) (combImg j) := by
      by_contra hall
      push Not at hall
      have hhit : ∀ j ∈ B', ((P.peb u ∪ P.peb v) ∩ combImg j).Nonempty := by
        intro j hj
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hall j hj)
        exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
      have hgeC := card_inter_biUnion_ge_of_disjoint B' combImg (P.peb u ∪ P.peb v)
        (fun a _ b _ h => hcomb_disj a b h) hhit
      have hsub : (P.peb u ∪ P.peb v) ∩ B'.biUnion combImg ⊆ (P.peb u ∪ P.peb v) ∩ φ.verts := by
        apply Finset.inter_subset_inter_left
        intro x hx
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
        exact hcomb_sub j hxj
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨j, hjB', hjDisj⟩ := hex_j
    let S := P.peb u ∪ P.peb v
    let A : Finset (Fin (ptcN 0)) :=
      Finset.univ.filter (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∉ S)
    have hA_card : 180 ≤ A.card := by
      let Abad : Finset (Fin (ptcN 0)) :=
        Finset.univ.filter (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∈ S)
      have hsplit : A.card + Abad.card = 200 := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (ptcN 0))))
          (p := fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∉ S)
        have h' : Finset.univ.filter
            (fun r : Fin (ptcN 0) => ¬ φ.map ((ptcGraph 0).inp r) ∉ S) = Abad := by
          ext r; simp only [Abad, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [h'] at h
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hbad_le : Abad.card ≤ ((P.peb u ∪ P.peb v) ∩ φ.verts).card := by
        have hsub : Abad.image (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r)) ⊆
            (P.peb u ∪ P.peb v) ∩ φ.verts := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2,
            Finset.mem_image.mpr ⟨(ptcGraph 0).inp r, Finset.mem_range.mpr ((ptcGraph 0).inp_lt r), rfl⟩⟩
        have hinj : Function.Injective (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r)) :=
          fun r₁ r₂ heq => (ptcGraph 0).inp_inj
            (φ.map_inj _ _ ((ptcGraph 0).inp_lt r₁) ((ptcGraph 0).inp_lt r₂) heq)
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj] at hle
      omega
    refine ⟨u, v, A, hσu, huv, hvτ, fun t ht1 ht2 => by simpa [ptcM] using hge t ht1 ht2,
      by simpa [ptcM] using hA_card, fun r hr => ?_⟩
    have hrS : φ.map ((ptcGraph 0).inp r) ∉ S := (Finset.mem_filter.mp hr).2
    let S_pre := (Finset.range (ptcGraph 0).size).filter (fun x => φ.map x ∈ S)
    have hr_pre : (completeBipIODAG ptcK).inp r ∉ S_pre := fun hm =>
      hrS (Finset.mem_filter.mp hm).2
    have hcomb_pre : Disjoint S_pre (completeBipComb ptcK j) := by
      rw [Finset.disjoint_left]
      intro w hwS hwC
      exact Finset.disjoint_left.mp hjDisj (Finset.mem_filter.mp hwS).2
        (Finset.mem_image_of_mem _ hwC)
    have hreach0 := completeBip_reachAvoiding ptcK S_pre r j hr_pre hcomb_pre
    have hreach := φ.reachAvoiding S hreach0
    exact bw_evalIn_of_reachAvoiding (by omega) hreach (hB' j hjB')
  -- Split `[σ, τ]` at times where `(P.peb t ∩ φ.verts).card = 0`.
  rcases exists_first_last_le (fun t => (P.peb t ∩ φ.verts).card) 0 hστ with
    hall_ge | ⟨tF, tL, hσtF, htFtL, htLτ, hpebF0, hpebL0, hbef, haft⟩
  · have hSuv : ((P.peb σ ∪ P.peb τ) ∩ φ.verts).card ≤ 6 := by
      rw [Finset.union_inter_distrib_right]
      exact le_trans (Finset.card_union_le _ _) (by omega)
    exact hnonzero_solve σ τ B le_rfl hστ le_rfl
      (fun t ht1 ht2 => by have := hall_ge t ht1 ht2; omega) hSuv (by omega) hB
  · let B1 := B.filter (fun j => ∃ t, σ ≤ t ∧ t < tF ∧ φ.map ((ptcGraph 0).out j) ∈ P.peb t)
    let B2 := B.filter (fun j => BWPebledIn P tF tL (φ.map ((ptcGraph 0).out j)))
    let B3 := B.filter (fun j => ∃ t, tL < t ∧ t ≤ τ ∧ φ.map ((ptcGraph 0).out j) ∈ P.peb t)
    have hcov : B ⊆ B1 ∪ B2 ∪ B3 := by
      intro j hj
      obtain ⟨t, ht1, ht2, hm⟩ := hB j hj
      by_cases h1 : t < tF
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, t, ht1, h1, hm⟩))
      · by_cases h2 : t ≤ tL
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hj, t, by omega, h2, hm⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, t, by omega, ht2, hm⟩)
    have hsum : B.card ≤ B1.card + B2.card + B3.card := by
      calc B.card ≤ (B1 ∪ B2 ∪ B3).card := Finset.card_le_card hcov
        _ ≤ (B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
        _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    by_cases hB1 : 10 ≤ B1.card
    · have hσlt : σ < tF := by
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < B1.card)
        obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hj).2
        omega
      have hpeb_prev : (P.peb (tF - 1) ∩ φ.verts).card ≤ 1 := by
        have := P.card_inter_prev_le φ.verts (t := tF - 1) (by omega)
        rw [show tF - 1 + 1 = tF by omega] at this
        omega
      have hSuv : ((P.peb σ ∪ P.peb (tF - 1)) ∩ φ.verts).card ≤ 6 := by
        rw [Finset.union_inter_distrib_right]
        exact le_trans (Finset.card_union_le _ _) (by omega)
      exact hnonzero_solve σ (tF - 1) B1 le_rfl (by omega) (by omega)
        (fun t ht1 ht2 => by have := hbef t ht1 (by omega); omega) hSuv (by omega)
        (fun j hj => let ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hj).2; ⟨t, ht1, by omega, hm⟩)
    · by_cases hB3 : 10 ≤ B3.card
      · have htLlt : tL < τ := by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < B3.card)
          obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hj).2
          omega
        have hpeb_nxt : (P.peb (tL + 1) ∩ φ.verts).card ≤ 1 := by
          have := P.card_inter_step_le φ.verts (t := tL) (by omega)
          omega
        have hSuv : ((P.peb (tL + 1) ∪ P.peb τ) ∩ φ.verts).card ≤ 6 := by
          rw [Finset.union_inter_distrib_right]
          exact le_trans (Finset.card_union_le _ _) (by omega)
        exact hnonzero_solve (tL + 1) τ B3 (by omega) (by omega) le_rfl
          (fun t ht1 ht2 => by have := haft t (by omega) ht2; omega) hSuv (by omega)
          (fun j hj => let ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hj).2; ⟨t, by omega, ht2, hm⟩)
      · -- Middle interval `[tF, tL]` has `peb(tF ∩ φ) = ∅`, `peb(tL ∩ φ) = ∅`, and `B2.Nonempty`.
        have hB2_pos : 0 < B2.card := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hB2_pos
        obtain ⟨tStar, htFtStar, htStartL, hmStar⟩ := (Finset.mem_filter.mp hj).2
        have hjVert : φ.map ((ptcGraph 0).out j) ∈ φ.verts :=
          Finset.mem_image.mpr ⟨(ptcGraph 0).out j, Finset.mem_range.mpr ((ptcGraph 0).out_lt j), rfl⟩
        have hposStar : 1 ≤ (P.peb tStar ∩ φ.verts).card :=
          Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨hmStar, hjVert⟩⟩
        have htF_lt_Star : tF < tStar := by
          by_contra hle
          have h0 : (P.peb tStar ∩ φ.verts).card ≤ 0 := by
            rw [show tStar = tF by omega]; exact hpebF0
          omega
        have htStar_lt_L : tStar < tL := by
          by_contra hle
          have h0 : (P.peb tStar ∩ φ.verts).card ≤ 0 := by
            rw [show tStar = tL by omega]; exact hpebL0
          omega
        let ZL := (Finset.Icc tF tStar).filter (fun t => (P.peb t ∩ φ.verts).card = 0)
        let ZR := (Finset.Icc tStar tL).filter (fun t => (P.peb t ∩ φ.verts).card = 0)
        have hZLne : ZL.Nonempty := ⟨tF, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, htFtStar⟩, by omega⟩⟩
        have hZRne : ZR.Nonempty := ⟨tL, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨htStartL, le_rfl⟩, by omega⟩⟩
        let z₁ := ZL.max' hZLne
        let z₂ := ZR.min' hZRne
        have hz1_mem := Finset.mem_filter.mp (Finset.max'_mem ZL hZLne)
        have hz2_mem := Finset.mem_filter.mp (Finset.min'_mem ZR hZRne)
        have hz1_ge : tF ≤ z₁ := (Finset.mem_Icc.mp hz1_mem.1).1
        have hz1_le : z₁ ≤ tStar := (Finset.mem_Icc.mp hz1_mem.1).2
        have hz1_0 : (P.peb z₁ ∩ φ.verts).card = 0 := hz1_mem.2
        have hz2_ge : tStar ≤ z₂ := (Finset.mem_Icc.mp hz2_mem.1).1
        have hz2_le : z₂ ≤ tL := (Finset.mem_Icc.mp hz2_mem.1).2
        have hz2_0 : (P.peb z₂ ∩ φ.verts).card = 0 := hz2_mem.2
        have hz1_lt : z₁ < tStar := by
          by_contra hle
          have h0 : (P.peb tStar ∩ φ.verts).card = 0 := by
            rw [show tStar = z₁ by omega]; exact hz1_0
          omega
        have hz2_gt : tStar < z₂ := by
          by_contra hle
          have h0 : (P.peb tStar ∩ φ.verts).card = 0 := by
            rw [show tStar = z₂ by omega]; exact hz2_0
          omega
        have hge_mid : ∀ t, z₁ + 1 ≤ t → t ≤ z₂ - 1 → 1 ≤ (P.peb t ∩ φ.verts).card := by
          intro t ht1 ht2
          by_contra hlt1
          have h0 : (P.peb t ∩ φ.verts).card = 0 := by omega
          by_cases hleS : t ≤ tStar
          · have hmem : t ∈ ZL := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hleS⟩, h0⟩
            have := Finset.le_max' ZL t hmem
            omega
          · have hmem : t ∈ ZR := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩
            have := Finset.min'_le ZR t hmem
            omega
        have hz1_empty : P.peb z₁ ∩ φ.verts = ∅ := Finset.card_eq_zero.mp hz1_0
        have hz2_empty : P.peb z₂ ∩ φ.verts = ∅ := Finset.card_eq_zero.mp hz2_0
        have hstep_z1 : (P.peb (z₁ + 1) ∩ φ.verts).card ≤ 1 := by
          have := P.card_inter_step_le φ.verts (t := z₁) (by omega)
          omega
        have hstep_z2 : (P.peb (z₂ - 1) ∩ φ.verts).card ≤ 1 := by
          have := P.card_inter_prev_le φ.verts (t := z₂ - 1) (by omega)
          rw [show z₂ - 1 + 1 = z₂ by omega] at this
          omega
        let badSet : Finset Nat := (P.peb (z₁ + 1) ∩ φ.verts) ∪ (P.peb (z₂ - 1) ∩ φ.verts)
        have hbad_card : badSet.card ≤ 2 := le_trans (Finset.card_union_le _ _) (by omega)
        let A : Finset (Fin (ptcN 0)) :=
          Finset.univ.filter (fun r => φ.map ((ptcGraph 0).inp r) ∉ badSet)
        have hA_card : 180 ≤ A.card := by
          let Abad : Finset (Fin (ptcN 0)) :=
            Finset.univ.filter (fun r => φ.map ((ptcGraph 0).inp r) ∈ badSet)
          have hsplit : A.card + Abad.card = 200 := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin (ptcN 0))))
              (p := fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∉ badSet)
            have h' : Finset.univ.filter
                (fun r : Fin (ptcN 0) => ¬ φ.map ((ptcGraph 0).inp r) ∉ badSet) = Abad := by
              ext r; simp only [Abad, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            rw [h'] at h
            rw [Finset.card_univ, Fintype.card_fin] at h
            exact h
          have hbad_le : Abad.card ≤ badSet.card := by
            have hsub : Abad.image (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r)) ⊆ badSet := by
              intro x hx
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
              exact (Finset.mem_filter.mp hr).2
            have hinj : Function.Injective (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r)) :=
              fun r₁ r₂ heq => (ptcGraph 0).inp_inj
                (φ.map_inj _ _ ((ptcGraph 0).inp_lt r₁) ((ptcGraph 0).inp_lt r₂) heq)
            have hle := Finset.card_le_card hsub
            rwa [Finset.card_image_of_injective _ hinj] at hle
          omega
        refine ⟨z₁ + 1, z₂ - 1, A, by omega, by omega, by omega,
          fun t ht1 ht2 => by simpa [ptcM] using hge_mid t ht1 ht2,
          by simpa [ptcM] using hA_card, fun r hr => ?_⟩
        have hr_nbad : φ.map ((ptcGraph 0).inp r) ∉ badSet := (Finset.mem_filter.mp hr).2
        let S_pre := (Finset.range (ptcGraph 0).size).filter (fun x => φ.map x ∈ P.peb z₁ ∪ P.peb z₂)
        have hSpre_empty : S_pre = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hxlt, hxmem⟩ := Finset.mem_filter.mp hx
          have hxV : φ.map x ∈ φ.verts :=
            Finset.mem_image.mpr ⟨x, hxlt, rfl⟩
          rcases Finset.mem_union.mp hxmem with h1 | h2
          · have : φ.map x ∈ P.peb z₁ ∩ φ.verts := Finset.mem_inter.mpr ⟨h1, hxV⟩
            rw [hz1_empty] at this; cases this
          · have : φ.map x ∈ P.peb z₂ ∩ φ.verts := Finset.mem_inter.mpr ⟨h2, hxV⟩
            rw [hz2_empty] at this; cases this
        have hreach0 : ReachAvoiding (completeBipIODAG ptcK).toIdxDAG S_pre
            ((completeBipIODAG ptcK).inp r) ((completeBipIODAG ptcK).out j) := by
          rw [hSpre_empty]
          exact completeBip_reachAvoiding ptcK ∅ r j (by simp) (by simp)
        have hev := bw_evalIn_of_reachAvoiding (by omega)
          (φ.reachAvoiding (P.peb z₁ ∪ P.peb z₂) hreach0)
          ⟨tStar, by omega, by omega, hmStar⟩
        obtain ⟨q, hzq1, hzq2, hqm, hqp⟩ := hev
        have hxV : φ.map ((ptcGraph 0).inp r) ∈ φ.verts :=
          Finset.mem_image.mpr ⟨(ptcGraph 0).inp r, Finset.mem_range.mpr ((ptcGraph 0).inp_lt r), rfl⟩
        have hq_ne_z1 : q ≠ z₁ := by
          rintro rfl
          rcases Finset.mem_union.mp hqm with h0 | h1
          · have : φ.map ((ptcGraph 0).inp r) ∈ P.peb z₁ ∩ φ.verts :=
              Finset.mem_inter.mpr ⟨h0, hxV⟩
            rw [hz1_empty] at this; cases this
          · exact hr_nbad (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hxV⟩))
        have hq_ne_z2 : q ≠ z₂ - 1 := by
          intro hqeq
          rw [hqeq] at hqm
          rw [show z₂ - 1 + 1 = z₂ by omega] at hqm
          rcases Finset.mem_union.mp hqm with h0 | h1
          · exact hr_nbad (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h0, hxV⟩))
          · have : φ.map ((ptcGraph 0).inp r) ∈ P.peb z₂ ∩ φ.verts :=
              Finset.mem_inter.mpr ⟨h1, hxV⟩
            rw [hz2_empty] at this; cases this
        exact ⟨q, by omega, by omega, hqm, hqp⟩

/-- **Main Gilbert–Tarjan / Paul–Tarjan–Celoni Black–White Interval-Accounting Lemma
(`ptc_bw_interval_lemma`).**
If `[σ, τ]` has at most `3 * 2 ^ i` black+white pebbles on `ptcGraph i` at both endpoints `σ` and
`τ` and pebbles at least `80 * 2 ^ i` outputs of `ptcGraph i` during `[σ, τ]`, then there is a
subinterval `[σ₀, τ₀] ⊆ [σ, τ]` throughout which at least `2 ^ i` pebbles remain on `ptcGraph i`
and at least `180 * 2 ^ i` inputs undergo a black–white evaluation step during `[σ₀, τ₀)`. -/
theorem ptc_bw_interval_lemma : ∀ (i : Nat) {G : IdxDAG} (φ : SubDAG (ptcGraph i) G) (P : BWPebSeq G)
    {σ τ : Nat}, σ ≤ τ → τ ≤ P.len → ∀ (B : Finset (Fin (ptcN i))),
    (P.peb σ ∩ φ.verts).card ≤ 3 * ptcM i →
    (P.peb τ ∩ φ.verts).card ≤ 3 * ptcM i →
    80 * ptcM i ≤ B.card →
    (∀ j ∈ B, BWPebledIn P σ τ (φ.map ((ptcGraph i).out j))) →
    ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN i)),
      σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
      (∀ t, σ₀ ≤ t → t ≤ τ₀ → ptcM i ≤ (P.peb t ∩ φ.verts).card) ∧
      180 * ptcM i ≤ A.card ∧
      ∀ r ∈ A, BWEvalIn P σ₀ τ₀ (φ.map ((ptcGraph i).inp r)) := by
  intro i
  induction i with
  | zero =>
    intro G φ P σ τ hστ hτ B hpebσ hpebτ hBcard hB
    exact ptc_bw_interval_lemma_zero φ P hστ hτ B hpebσ hpebτ hBcard hB
  | succ i ih =>
    intro G φ P σ τ hστ hτ B hpebσ hpebτ hBcard hB
    classical
    set m := ptcM i
    have hm_pos : 1 ≤ m := Nat.one_le_two_pow
    have hM_succ : ptcM (i + 1) = 2 * m := by
      simp only [ptcM, m, pow_succ, mul_comm]
    have hNi : ptcN i = 200 * m := ptcN_eq i
    have hNi1 : ptcN (i + 1) = 400 * m := by
      change 2 * ptcN i = 400 * m; omega
    rw [hM_succ] at hpebσ hpebτ hBcard ⊢
    let φB := (ptcSubBot (ptcGraph i)).comp φ
    let φ1 := (ptcSubG1 (ptcGraph i)).comp φ
    let φ2 := (ptcSubG2 (ptcGraph i)).comp φ
    let φT := (ptcSubTop (ptcGraph i)).comp φ
    have hsubB : φB.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
    have hsub1 : φ1.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
    have hsub2 : φ2.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
    have hsubT : φT.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
    have hdisj12 : Disjoint φ1.verts φ2.verts := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [φ1, φ2, SubDAG.verts, SubDAG.comp, Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨u₁, hu₁, rfl⟩ := hx1
      obtain ⟨u₂, hu₂, heq⟩ := hx2
      have hlt1 := (ptcSubG1 (ptcGraph i)).map_lt u₁ hu₁
      have hlt2 := (ptcSubG2 (ptcGraph i)).map_lt u₂ hu₂
      have hEq := φ.map_inj _ _ hlt1 hlt2 heq.symm
      exact Finset.disjoint_left.mp (ptcSubG1_disjoint_G2 (ptcGraph i))
        (Finset.mem_image.mpr ⟨u₁, Finset.mem_range.mpr hu₁, rfl⟩)
        (Finset.mem_image.mpr ⟨u₂, Finset.mem_range.mpr hu₂, hEq.symm⟩)
    have hpeb_add12 : ∀ t,
        (P.peb t ∩ φ1.verts).card + (P.peb t ∩ φ2.verts).card ≤ (P.peb t ∩ φ.verts).card := by
      intro t
      have hd : Disjoint (P.peb t ∩ φ1.verts) (P.peb t ∩ φ2.verts) :=
        hdisj12.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.inter_subset_inter_left hsub1) (Finset.inter_subset_inter_left hsub2))
    have hbot_full : ∀ (u v : Nat) (B' : Finset (Fin (ptcN (i + 1)))),
        σ ≤ u → u ≤ v → v ≤ τ →
        (∀ t, u ≤ t → t ≤ v → 2 * m ≤ (P.peb t ∩ φ.verts).card) →
        ((P.peb u ∪ P.peb v) ∩ φ.verts).card ≤ 12 * m →
        25 * m ≤ B'.card →
        (∀ j ∈ B', BWPebledIn P u v (φ.map ((ptcGraph (i + 1)).out j))) →
        ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN (i + 1))),
          σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
          (∀ t, σ₀ ≤ t → t ≤ τ₀ → 2 * m ≤ (P.peb t ∩ φ.verts).card) ∧
          180 * (2 * m) ≤ A.card ∧
          ∀ r ∈ A, BWEvalIn P σ₀ τ₀ (φ.map ((ptcGraph (i + 1)).inp r)) := by
      intro u v B' hσu huv hvτ hge hSuv hB'c hB'
      obtain ⟨A, hA, hAcard⟩ := superconcentrator_bw_pebbling_bottleneck
        (ptcGraph_isSuperconcentrator (i + 1)) φ P (by omega) B' hB' (by omega)
      exact ⟨u, v, A, hσu, huv, hvτ, hge, by omega, hA⟩
    rcases exists_first_last_le (fun t => (P.peb t ∩ φ.verts).card) (2 * m - 1) hστ with
      hall_ge | ⟨tF, tL, hσtF, htFtL, htLτ, hpebF, hpebL, hbefore, hafter⟩
    · have hSuv : ((P.peb σ ∪ P.peb τ) ∩ φ.verts).card ≤ 12 * m := by
        rw [Finset.union_inter_distrib_right]
        exact le_trans (Finset.card_union_le _ _) (by omega)
      exact hbot_full σ τ B le_rfl hστ le_rfl
        (fun t ht1 ht2 => by have := hall_ge t ht1 ht2; omega) hSuv (by omega) hB
    · let B1 := B.filter (fun j => ∃ t, σ ≤ t ∧ t < tF ∧ φ.map ((ptcGraph (i + 1)).out j) ∈ P.peb t)
      let B2 := B.filter (fun j => BWPebledIn P tF tL (φ.map ((ptcGraph (i + 1)).out j)))
      let B3 := B.filter (fun j => ∃ t, tL < t ∧ t ≤ τ ∧ φ.map ((ptcGraph (i + 1)).out j) ∈ P.peb t)
      have hcov : B ⊆ B1 ∪ B2 ∪ B3 := by
        intro j hj
        obtain ⟨t, ht1, ht2, hm⟩ := hB j hj
        by_cases h1 : t < tF
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hj, t, ht1, h1, hm⟩))
        · by_cases h2 : t ≤ tL
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hj, t, by omega, h2, hm⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, t, by omega, ht2, hm⟩)
      have hsum : B.card ≤ B1.card + B2.card + B3.card := by
        calc B.card ≤ (B1 ∪ B2 ∪ B3).card := Finset.card_le_card hcov
          _ ≤ (B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
          _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      by_cases hB1 : 25 * m ≤ B1.card
      · have hσlt : σ < tF := by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < B1.card)
          obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hj).2
          omega
        have hpebF_prev : (P.peb (tF - 1) ∩ φ.verts).card ≤ 2 * m := by
          have := P.card_inter_prev_le φ.verts (t := tF - 1) (by omega)
          rw [show tF - 1 + 1 = tF by omega] at this
          omega
        have hSuv : ((P.peb σ ∪ P.peb (tF - 1)) ∩ φ.verts).card ≤ 12 * m := by
          rw [Finset.union_inter_distrib_right]
          exact le_trans (Finset.card_union_le _ _) (by omega)
        exact hbot_full σ (tF - 1) B1 le_rfl (by omega) (by omega)
          (fun t ht1 ht2 => by have := hbefore t ht1 (by omega); omega) hSuv hB1
          (fun j hj => let ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hj).2; ⟨t, ht1, by omega, hm⟩)
      · by_cases hB3 : 25 * m ≤ B3.card
        · have htLlt : tL < τ := by
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < B3.card)
            obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hj).2
            omega
          have hpebL1 : (P.peb (tL + 1) ∩ φ.verts).card ≤ 2 * m := by
            have := P.card_inter_step_le φ.verts (t := tL) (by omega)
            omega
          have hSuv : ((P.peb (tL + 1) ∪ P.peb τ) ∩ φ.verts).card ≤ 12 * m := by
            rw [Finset.union_inter_distrib_right]
            exact le_trans (Finset.card_union_le _ _) (by omega)
          exact hbot_full (tL + 1) τ B3 (by omega) (by omega) le_rfl
            (fun t ht1 ht2 => by have := hafter t (by omega) ht2; omega) hSuv hB3
            (fun j hj => let ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hj).2; ⟨t, by omega, ht2, hm⟩)
        · -- Subcase IIc: `[tF, tL]` pebbles `≥ 110 * m` outputs and both endpoints have `< 2 * m`.
          have hB2_ge : 110 * m ≤ B2.card := by omega
          have hB2 : ∀ j ∈ B2, BWPebledIn P tF tL (φ.map ((ptcGraph (i + 1)).out j)) :=
            fun j hj => (Finset.mem_filter.mp hj).2
          have hpebF_lt : (P.peb tF ∩ φ.verts).card < 2 * m := by omega
          have hpebL_lt : (P.peb tL ∩ φ.verts).card < 2 * m := by omega
          have hfinish_G1_inps : ∀ (c d : Nat) (A1 : Finset (Fin (ptcN i))),
              tF ≤ c → c ≤ d → d ≤ tL →
              (∀ t, c ≤ t → t ≤ d → 2 * m ≤ (P.peb t ∩ φ.verts).card) →
              180 * m ≤ A1.card →
              (∀ r ∈ A1, BWEvalIn P c d (φ1.map ((ptcGraph i).inp r))) →
              ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN (i + 1))),
                σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
                (∀ t, σ₀ ≤ t → t ≤ τ₀ → 2 * m ≤ (P.peb t ∩ φ.verts).card) ∧
                180 * (2 * m) ≤ A.card ∧
                ∀ r ∈ A, BWEvalIn P σ₀ τ₀ (φ.map ((ptcGraph (i + 1)).inp r)) := by
            intro c d A1 htFc hcd hdtL hge hA1c hA1
            obtain ⟨u, htFu, huc, hpebu, hgeL⟩ := extend_ge_interval
              (fun t => (P.peb t ∩ φ.verts).card) P.len
              (fun t ht => P.card_inter_step_le φ.verts ht)
              htFc hcd (by omega) hpebF_lt hge
            obtain ⟨v, hdv, hvtL, hpebv, hgeLR⟩ := extend_ge_interval_right
              (fun t => (P.peb t ∩ φ.verts).card) P.len
              (fun t ht => P.card_inter_prev_le φ.verts ht)
              (by omega : u ≤ d) (by omega : d ≤ tL) (by omega : tL ≤ P.len) hpebL_lt hgeL
            let Bbot : Finset (Fin (2 * ptcN i)) :=
              A1.image (fun r => ⟨r.val, by have := r.isLt; omega⟩)
            have hBbot_c : Bbot.card = A1.card :=
              Finset.card_image_of_injective _
                (fun r₁ r₂ h => Fin.ext (congrArg (fun x : Fin (2 * ptcN i) => x.val) h))
            have hBbot_peb : ∀ q ∈ Bbot,
                BWPebledIn P u v (φB.map ((valiantSC (2 * ptcN i)).out q)) := by
              intro q hq
              simp only [Bbot, Finset.mem_image] at hq
              obtain ⟨r, hr, rfl⟩ := hq
              have hev : BWEvalIn P u v (φ1.map ((ptcGraph i).inp r)) :=
                (hA1 r hr).mono huc hdv
              have hedge : φB.map ((valiantSC (2 * ptcN i)).out ⟨r.val, by have := r.isLt; omega⟩) ∈
                  G.preds (φ1.map ((ptcGraph i).inp r)) :=
                φ.map_edge _ ((ptcSubG1 (ptcGraph i)).map_lt _ ((ptcGraph i).inp_lt r)) _
                  (ptcStep_edge_bot_G1 (ptcGraph i) r)
              exact hev.pred_pebbledIn hedge
            have hSB_uv : ((P.peb u ∪ P.peb v) ∩ φB.verts).card ≤ 4 * m := by
              rw [Finset.union_inter_distrib_right]
              have h1 : (P.peb u ∩ φB.verts).card ≤ 2 * m :=
                le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hsubB)) hpebu
              have h2 : (P.peb v ∩ φB.verts).card ≤ 2 * m :=
                le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hsubB)) hpebv
              exact le_trans (Finset.card_union_le _ _) (by omega)
            obtain ⟨A, hA, hAcard⟩ := superconcentrator_bw_pebbling_bottleneck
              (valiantSC_isSuperconcentrator (2 * ptcN i)) φB P (by omega) Bbot hBbot_peb
              (by omega)
            have hAc : 180 * (2 * m) ≤ A.card := by omega
            exact ⟨u, v, A, by omega, by omega, by omega, hgeLR, hAc, hA⟩
          have hfinish_G1_outs : ∀ (c d : Nat) (B1' : Finset (Fin (ptcN i))),
              tF ≤ c → c ≤ d → d ≤ tL →
              (∀ t, c ≤ t → t ≤ d → 2 * m ≤ (P.peb t ∩ φ.verts).card) →
              50 * m ≤ B1'.card →
              (∀ j ∈ B1', BWPebledIn P c d (φ1.map ((ptcGraph i).out j))) →
              ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN (i + 1))),
                σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
                (∀ t, σ₀ ≤ t → t ≤ τ₀ → 2 * m ≤ (P.peb t ∩ φ.verts).card) ∧
                180 * (2 * m) ≤ A.card ∧
                ∀ r ∈ A, BWEvalIn P σ₀ τ₀ (φ.map ((ptcGraph (i + 1)).inp r)) := by
            intro c d B1' htFc hcd hdtL hge hB1c hB1'
            obtain ⟨u, htFu, huc, hpebu, hgeL⟩ := extend_ge_interval
              (fun t => (P.peb t ∩ φ.verts).card) P.len
              (fun t ht => P.card_inter_step_le φ.verts ht)
              htFc hcd (by omega) hpebF_lt hge
            obtain ⟨v, hdv, hvtL, hpebv, hgeLR⟩ := extend_ge_interval_right
              (fun t => (P.peb t ∩ φ.verts).card) P.len
              (fun t ht => P.card_inter_prev_le φ.verts ht)
              (by omega : u ≤ d) (by omega : d ≤ tL) (by omega : tL ≤ P.len) hpebL_lt hgeL
            have hS1_uv : ((P.peb u ∪ P.peb v) ∩ φ1.verts).card ≤ 4 * m := by
              rw [Finset.union_inter_distrib_right]
              have h1 : (P.peb u ∩ φ1.verts).card ≤ 2 * m :=
                le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hsub1)) hpebu
              have h2 : (P.peb v ∩ φ1.verts).card ≤ 2 * m :=
                le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hsub1)) hpebv
              exact le_trans (Finset.card_union_le _ _) (by omega)
            obtain ⟨A1, hA1, hA1card⟩ := superconcentrator_bw_pebbling_bottleneck
              (ptcGraph_isSuperconcentrator i) φ1 P (by omega) B1'
              (fun j hj => (hB1' j hj).mono huc hdv) (by omega)
            exact hfinish_G1_inps u v A1 (by omega) (by omega) (by omega) hgeLR (by omega) hA1
          -- Step 1: Bottleneck `SC_top` on `[tF, tL]`.
          have hST_lt : ((P.peb tF ∪ P.peb tL) ∩ φT.verts).card < 4 * m := by
            have h1 := Finset.card_le_card (Finset.inter_subset_inter_left (s := P.peb tF) hsubT)
            have h2 := Finset.card_le_card (Finset.inter_subset_inter_left (s := P.peb tL) hsubT)
            have hu : ((P.peb tF ∪ P.peb tL) ∩ φT.verts).card ≤
                (P.peb tF ∩ φT.verts).card + (P.peb tL ∩ φT.verts).card := by
              rw [Finset.union_inter_distrib_right]
              exact Finset.card_union_le _ _
            omega
          have hST_FL : 2 * ((P.peb tF ∪ P.peb tL) ∩ φT.verts).card < B2.card := by omega
          obtain ⟨Atop, hAtop, hAtop_c⟩ := superconcentrator_bw_pebbling_bottleneck
            (valiantSC_isSuperconcentrator (2 * ptcN i)) φT P (by omega) B2 hB2 hST_FL
          let B_G2 : Finset (Fin (ptcN i)) :=
            Finset.univ.filter (fun r => ⟨ptcN i + r.val, by have := r.isLt; omega⟩ ∈ Atop)
          have hBG2_c : 80 * m ≤ B_G2.card := by
            let Atop1 := Atop.filter (fun x : Fin (2 * ptcN i) => x.val < ptcN i)
            let Atop2 := Atop.filter (fun x : Fin (2 * ptcN i) => ¬ x.val < ptcN i)
            have hsp : Atop1.card + Atop2.card = Atop.card :=
              Finset.card_filter_add_card_filter_not _
            have hAtop1_le : Atop1.card ≤ ptcN i := by
              have hsub : Atop1.image Fin.val ⊆ Finset.range (ptcN i) := by
                intro v hv
                simp only [Finset.mem_image, Atop1, Finset.mem_filter] at hv
                obtain ⟨x, ⟨_, hlt⟩, rfl⟩ := hv
                exact Finset.mem_range.mpr hlt
              have := Finset.card_le_card hsub
              rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
            have hAtop2_eq : B_G2.card = Atop2.card := by
              refine Finset.card_bij (fun r _ => ⟨ptcN i + r.val, by have := r.isLt; omega⟩) ?_ ?_ ?_
              · intro r hr
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, by dsimp only; omega⟩
              · intro r₁ _ r₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
              · intro x hx
                obtain ⟨hxA, hxm⟩ := Finset.mem_filter.mp hx
                refine ⟨⟨x.val - ptcN i, by have := x.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · convert hxA using 1; ext; dsimp only; omega
                · ext; dsimp only; omega
            have hST_le : ((P.peb tF ∪ P.peb tL) ∩ φT.verts).card ≤ 4 * m := le_of_lt hST_lt
            omega
          have hBG2_peb : ∀ r ∈ B_G2, BWPebledIn P tF tL (φ2.map ((ptcGraph i).out r)) := by
            intro r hr
            have hev := hAtop _ (Finset.mem_filter.mp hr).2
            have hedge : φ2.map ((ptcGraph i).out r) ∈
                G.preds (φT.map ((valiantSC (2 * ptcN i)).inp
                  ⟨ptcN i + r.val, by have := r.isLt; omega⟩)) :=
              φ.map_edge _ ((ptcSubTop (ptcGraph i)).map_lt _
                ((valiantSC (2 * ptcN i)).inp_lt ⟨ptcN i + r.val, by have := r.isLt; omega⟩)) _
                (ptcStep_edge_G2_top (ptcGraph i) r)
            exact hev.pred_pebbledIn hedge
          -- Step 2: Apply IH to `G₂` on `[tF, tL]`.
          have hpeb2_F : (P.peb tF ∩ φ2.verts).card ≤ 3 * m := by
            have := Finset.card_le_card (Finset.inter_subset_inter_left (s := P.peb tF) hsub2)
            omega
          have hpeb2_L : (P.peb tL ∩ φ2.verts).card ≤ 3 * m := by
            have := Finset.card_le_card (Finset.inter_subset_inter_left (s := P.peb tL) hsub2)
            omega
          obtain ⟨a₁, b₁, A_G2, htFa₁, ha₁b₁, hb₁tL, hge2, hAG2_c, hAG2⟩ :=
            ih φ2 P htFtL (by omega) B_G2 hpeb2_F hpeb2_L hBG2_c hBG2_peb
          have hBG1_peb : ∀ r ∈ A_G2, BWPebledIn P a₁ b₁ (φ1.map ((ptcGraph i).out r)) := by
            intro r hr
            have hev := hAG2 r hr
            have hedge : φ1.map ((ptcGraph i).out r) ∈ G.preds (φ2.map ((ptcGraph i).inp r)) :=
              φ.map_edge _ ((ptcSubG2 (ptcGraph i)).map_lt _ ((ptcGraph i).inp_lt r)) _
                (ptcStep_edge_G1_G2 (ptcGraph i) r)
            exact hev.pred_pebbledIn hedge
          -- Step 3: Split `[a₁, b₁]` at first/last times where `peb(G₁, t) ≤ 3 * m`.
          rcases exists_first_last_le (fun t => (P.peb t ∩ φ1.verts).card) (3 * m) ha₁b₁ with
            hall1 | ⟨t₁, t₂, ha₁t₁, ht₁t₂, ht₂b₁, hpeb1_1, hpeb1_2, hbef1, haft1⟩
          · exact hfinish_G1_outs a₁ b₁ A_G2 htFa₁ ha₁b₁ hb₁tL
              (fun t ht1 ht2 => by
                have h1 := hall1 t ht1 ht2
                have h2 := hge2 t ht1 ht2
                have hadd := hpeb_add12 t
                omega)
              (by omega) hBG1_peb
          · let C1 := A_G2.filter (fun r => ∃ t, a₁ ≤ t ∧ t < t₁ ∧ φ1.map ((ptcGraph i).out r) ∈ P.peb t)
            let C2 := A_G2.filter (fun r => BWPebledIn P t₁ t₂ (φ1.map ((ptcGraph i).out r)))
            let C3 := A_G2.filter (fun r => ∃ t, t₂ < t ∧ t ≤ b₁ ∧ φ1.map ((ptcGraph i).out r) ∈ P.peb t)
            have hcovC : A_G2 ⊆ C1 ∪ C2 ∪ C3 := by
              intro r hr
              obtain ⟨t, ht1, ht2, hm⟩ := hBG1_peb r hr
              by_cases h1 : t < t₁
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hr, t, ht1, h1, hm⟩))
              · by_cases h2 : t ≤ t₂
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hr, t, by omega, h2, hm⟩))
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, t, by omega, ht2, hm⟩)
            have hsumC : A_G2.card ≤ C1.card + C2.card + C3.card := by
              calc A_G2.card ≤ (C1 ∪ C2 ∪ C3).card := Finset.card_le_card hcovC
                _ ≤ (C1 ∪ C2).card + C3.card := Finset.card_union_le _ _
                _ ≤ C1.card + C2.card + C3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
            by_cases hC1 : 50 * m ≤ C1.card
            · have ha₁lt₁ : a₁ < t₁ := by
                obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < C1.card)
                obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hr).2
                omega
              exact hfinish_G1_outs a₁ (t₁ - 1) C1 htFa₁ (by omega) (by omega)
                (fun t ht1 ht2 => by
                  have h1 := hbef1 t ht1 (by omega)
                  have h2 := hge2 t (by omega) (by omega)
                  have hadd := hpeb_add12 t
                  omega)
                hC1 (fun r hr => let ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hr).2; ⟨t, ht1, by omega, hm⟩)
            · by_cases hC3 : 50 * m ≤ C3.card
              · have ht₂ltb₁ : t₂ < b₁ := by
                  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < C3.card)
                  obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hr).2
                  omega
                exact hfinish_G1_outs (t₂ + 1) b₁ C3 (by omega) (by omega) hb₁tL
                  (fun t ht1 ht2 => by
                    have h1 := haft1 t (by omega) ht2
                    have h2 := hge2 t (by omega) (by omega)
                    have hadd := hpeb_add12 t
                    omega)
                  hC3 (fun r hr => let ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hr).2; ⟨t, by omega, ht2, hm⟩)
              · have hC2_ge : 80 * m ≤ C2.card := by omega
                have hC2 : ∀ r ∈ C2, BWPebledIn P t₁ t₂ (φ1.map ((ptcGraph i).out r)) :=
                  fun r hr => (Finset.mem_filter.mp hr).2
                obtain ⟨c, d, A1, ht₁c, hcd, hdt₂, hge1, hA1c, hA1⟩ :=
                  ih φ1 P ht₁t₂ (by omega) C2 hpeb1_1 hpeb1_2 hC2_ge hC2
                exact hfinish_G1_inps c d A1 (by omega) hcd (by omega)
                  (fun t ht1 ht2 => by
                    have h1 := hge1 t ht1 ht2
                    have h2 := hge2 t (by omega) (by omega)
                    have hadd := hpeb_add12 t
                    omega)
                  hA1c hA1

/-- **Level-`i` black–white pebbling lower bound for `ptcGraph i`:**
every valid `BWPebTrace` of `iodagToPebDAG (ptcGraph i) (ptcN_pos i) pad` has `2 ^ i ≤ tr.peak`. -/
theorem ptcGraph_bwPeb_lb (i pad : Nat)
    (tr : BWPebTrace (iodagToPebDAG (ptcGraph i) (ptcN_pos i) pad)) :
    2 ^ i ≤ tr.peak := by
  let P := bwTrace_toBWPebSeq tr
  let φ := iodagToPebDAG_subDAG (ptcGraph i) (ptcN_pos i) pad
  have hpeb0 : (P.peb 0 ∩ φ.verts).card ≤ 3 * ptcM i := by
    rw [bwTrace_toBWPebSeq_init tr, Finset.empty_inter, Finset.card_empty]
    exact Nat.zero_le _
  have hpebEnd : (P.peb P.len ∩ φ.verts).card ≤ 3 * ptcM i := by
    rw [bwTrace_toBWPebSeq_end tr, Finset.empty_inter, Finset.card_empty]
    exact Nat.zero_le _
  have hBcard : 80 * ptcM i ≤ (Finset.univ : Finset (Fin (ptcN i))).card := by
    rw [Finset.card_univ, Fintype.card_fin, ptcN_eq i]
    change 80 * 2 ^ i ≤ 200 * 2 ^ i
    omega
  have hB : ∀ j ∈ (Finset.univ : Finset (Fin (ptcN i))),
      BWPebledIn P 0 P.len (φ.map ((ptcGraph i).out j)) :=
    fun j _ => iodagToPebDAG_all_outputs_bw_pebbled (ptcGraph i) (ptcN_pos i) pad tr j
  obtain ⟨σ₀, τ₀, _, h0σ₀, hσ₀τ₀, _, hge, _, _⟩ :=
    ptc_bw_interval_lemma i φ P (Nat.zero_le P.len) le_rfl Finset.univ hpeb0 hpebEnd hBcard hB
  have hAt := hge σ₀ le_rfl hσ₀τ₀
  have hle1 : (P.peb σ₀ ∩ φ.verts).card ≤ (P.peb σ₀).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hle2 : (P.peb σ₀).card ≤ tr.peak := bwTrace_toBWPebSeq_card_le tr σ₀
  change 2 ^ i ≤ (P.peb σ₀ ∩ φ.verts).card at hAt
  omega

/-- Erase a subset of black pebbles one vertex at a time while monotonically decreasing cardinality. -/
private theorem blackPebReach_erase_finset {G : PebDAG} {s' : Nat}
    {Q P : Finset (Fin G.numVerts)} (hQP : Q ⊆ P) (hP : P.card ≤ s') :
    BlackPebReachDAG G s' P Q := by
  have haux : ∀ d : Nat, ∀ P : Finset (Fin G.numVerts),
      Q ⊆ P → P.card ≤ s' → (P \ Q).card = d → BlackPebReachDAG G s' P Q := by
    intro d
    induction d with
    | zero =>
      intro P hQP hP hd0
      have hPQ : P ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd0)
      have heq : P = Q := Finset.Subset.antisymm hPQ hQP
      subst heq
      exact .refl hP
    | succ d ih =>
      intro P hQP hP hd
      have hne : (P \ Q).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxP, hxQ⟩ := Finset.mem_sdiff.mp hx
      have hsub' : Q ⊆ P.erase x := fun y hy => Finset.mem_erase.mpr
        ⟨fun hyx => hxQ (hyx ▸ hy), hQP hy⟩
      have hcard' : (P.erase x).card ≤ s' := le_trans Finset.card_erase_le hP
      have hsdiff : (P.erase x \ Q).card = d := by
        have heq : P.erase x \ Q = (P \ Q).erase x := by
          ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hx, hd, Nat.add_sub_cancel]
      exact .step hP (.remove x) (ih (P.erase x) hsub' hcard' hsdiff)
  exact haux (P \ Q).card P hQP hP rfl

/-- Compile one `BlackPebStep G s` transition into `BlackPebReachDAG G (s + 1)`. -/
private theorem blackPebStep_to_reach {G : PebDAG} {s : Nat}
    {A B : List (Fin G.numVerts)} (hA : A.toFinset.card ≤ s + 1)
    (hst : BlackPebStep G s A B) :
    BlackPebReachDAG G (s + 1) A.toFinset B.toFinset := by
  cases hst with
  | del hsub =>
    exact blackPebReach_erase_finset (fun x hx => List.mem_toFinset.mpr
      (hsub x (List.mem_toFinset.mp hx))) hA
  | place v hlen hsub hpars =>
    have hPcard : A.toFinset.card ≤ s := le_trans (List.toFinset_card_le A) hlen
    have hpars' : ∀ u w, G.parents v = some (u, w) → u ∈ A.toFinset ∧ w ∈ A.toFinset := by
      intro u w hp
      obtain ⟨hu, hw⟩ := hpars u w hp
      exact ⟨List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hw⟩
    have hstep1 : BlackPebMoveDAG G A.toFinset (insert v A.toFinset) := .place v hpars'
    have hsub' : B.toFinset ⊆ insert v A.toFinset := by
      intro x hx
      rcases hsub x (List.mem_toFinset.mp hx) with rfl | hxA
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hxA)
    have hcard_ins : (insert v A.toFinset).card ≤ s + 1 :=
      le_trans (Finset.card_insert_le _ _) (by omega)
    exact .step (le_trans hPcard (Nat.le_succ s)) hstep1
      (blackPebReach_erase_finset hsub' hcard_ins)

/-- Convert any `BlackPebTrace G s` into `BlackPebReachDAG G (s + 1) ∅ {G.sink}` and hence
`bwPebCost G ≤ s + 1`. -/
theorem blackPebTrace_to_bwPebCost {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) :
    BlackPebReachDAG G (s + 1) ∅ {G.sink} ∧
    (∃ bw : BWPebTrace G, bw.peak ≤ s + 1) ∧ bwPebCost G ≤ s + 1 := by
  have hreach_i : ∀ (i : Nat) (hi : i < tr.configs.length),
      BlackPebReachDAG G (s + 1) ∅ (tr.configs[i]'hi).toFinset := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : tr.configs[0]'hi = [] := by
        rw [← List.head_eq_getElem_zero tr.nonempty]
        exact tr.init_nil
      rw [h0, List.toFinset_nil]
      exact .refl (by simp)
    | succ i ih =>
      intro hi
      have hi0 : i < tr.configs.length := Nat.lt_of_succ_lt hi
      have hprev := ih hi0
      have hstep := blackPebStep_to_reach hprev.end_card_le (tr.steps_valid i hi)
      exact hprev.trans hstep
  have hne : 0 < tr.configs.length := List.length_pos_of_ne_nil tr.nonempty
  have hlast_lt : tr.configs.length - 1 < tr.configs.length := Nat.sub_lt hne Nat.zero_lt_one
  have hlast := hreach_i (tr.configs.length - 1) hlast_lt
  have hsink_sub : ({G.sink} : Finset (Fin G.numVerts)) ⊆
      (tr.configs[tr.configs.length - 1]'hlast_lt).toFinset := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    rw [List.mem_toFinset]
    have heq : tr.configs[tr.configs.length - 1]'hlast_lt = tr.configs.getLast tr.nonempty := by
      rw [List.getLast_eq_getElem]
    rw [heq]
    exact tr.sink_final
  have hfin : BlackPebReachDAG G (s + 1) ∅ {G.sink} :=
    hlast.trans (blackPebReach_erase_finset hsink_sub hlast.end_card_le)
  have hbw := blackPeb_implies_bwPeb hfin
  exact ⟨hfin, hbw.1, hbw.2⟩

/-- **Gilbert–Tarjan / Paul–Tarjan–Celoni `Ω(N / log N)` Black–White Pebbling Lower Bound
(`ptc_bw_pebbling_omega_n_over_log_n`):**
for EVERY `m : Nat`, the linear-size fan-in-2 DAG `ptcPebDAG m` (`m ≤ numVerts ≤ 205002 * (m + 1)`)
satisfies `m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1)`. -/
theorem ptc_bw_pebbling_omega_n_over_log_n (m : Nat) :
    m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1) := by
  classical
  let S : Set Nat := { s : Nat | ∃ tr : BWPebTrace (ptcPebDAG m), tr.peak ≤ s }
  have hne : S.Nonempty := by
    obtain ⟨tr0⟩ := blackPebblable_numVerts (ptcPebDAG m)
    obtain ⟨_, ⟨bw, hbw⟩, _⟩ := blackPebTrace_to_bwPebCost tr0
    exact ⟨(ptcPebDAG m).numVerts + 1, bw, hbw⟩
  obtain ⟨tr, htr⟩ := Nat.sInf_mem hne
  change tr.peak ≤ bwPebCost (ptcPebDAG m) at htr
  have hpow : 2 ^ ptcScale m ≤ bwPebCost (ptcPebDAG m) :=
    le_trans (ptcGraph_bwPeb_lb (ptcScale m) m tr) htr
  set L := Nat.log 2 m + 1
  set q := m / L
  set i := ptcScale m
  have hL_pos : 1 ≤ L := by omega
  have hdiv_lt : m < (q + 1) * L := by
    have hmod : m % L < L := Nat.mod_lt m hL_pos
    have hdm : L * q + m % L = m := Nat.div_add_mod m L
    have heq : (q + 1) * L = L * q + L := by ring
    omega
  by_cases hq : q = 0
  · have hm_lt : m < L := by rw [hq] at hdiv_lt; omega
    have h1 : L ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * L :=
      Nat.le_mul_of_pos_left L (by omega)
    omega
  · have hq_lt : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) q
    have hpow2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
    have hq1 : q + 1 ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) := by omega
    have hmul : (q + 1) * L ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * L :=
      Nat.mul_le_mul_right L hq1
    omega

/-- **Tight `Θ(m / log m)` Black–White Pebbling Price of `ptcPebDAG m`:**
combines linear vertex count `m ≤ N ≤ 205002 * (m + 1)`, unconditional `Ω(m / log m)` black–white
lower bound, and matching `O(m / log m)` upper bound (`ptcPebDAG_black_pebbling_ub` simulated into
black–white pebbling). -/
theorem ptcPebDAG_bw_pebbling_tight (m : Nat) :
    m ≤ (ptcPebDAG m).numVerts ∧
    (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
    m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1) ∧
    bwPebCost (ptcPebDAG m) ≤ 206000 * (m / (Nat.log 2 m + 1) + 1) + 4 := by
  obtain ⟨tr⟩ := ptcPebDAG_black_pebbling_ub m
  obtain ⟨_, _, hbw⟩ := blackPebTrace_to_bwPebCost tr
  exact ⟨ptcPebDAG_numVerts_ge m, ptcPebDAG_numVerts_le m,
    ptc_bw_pebbling_omega_n_over_log_n m, by omega⟩

/-! ## Section 3: Optimal `Ω(N / log N)` Clause-Space vs. `O(N)` Length & `O(1)` Width Separation -/

/-- **Ben-Sasson & Nordström (`FOCS 2008`, Theorem 1.1) Optimal Separation of Clause Space and
Length in Resolution (`bsn_optimal_space_vs_length_width_separation`):**
for EVERY `k : Nat`, EVERY non-authoritarian Boolean gadget `f : (Fin k → Bool) → Bool`
(`IsNonAuthoritarian f`), and EVERY scale `m : Nat`, the explicit `(3 * k)`-CNF formula
`F := pebSubstCNF (ptcPebDAG m) f` over `k * (ptcPebDAG m).numVerts` variables satisfies:
1. linear DAG size `m ≤ N ≤ 205002 * (m + 1)`, bounded clause count, width `≤ 3 * k`, and
   unsatisfiability (`CNF.Unsatisfiable F`);
2. linear-length, constant-width refutations in `ResConfigProof`, `DAGResProof`, and `ResSpaceProof`;
3. optimal `Ω(N / log N)` lower bounds on clause space (and `DAGResProof` size) for EVERY
   refutation, matching the universal `O(N / log N)` Resolution clause-space ceiling up to a
   constant factor. -/
theorem bsn_optimal_space_vs_length_width_separation {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (m : Nat) :
    let G := ptcPebDAG m
    let F := pebSubstCNF G f
    m ≤ G.numVerts ∧
    G.numVerts ≤ 205002 * (m + 1) ∧
    F.length ≤ G.numVerts * 2 ^ (3 * k) + 2 ^ k ∧
    cnfWidth F ≤ 3 * k ∧
    CNF.Unsatisfiable F ∧
    (∃ π : ResConfigProof F,
      π.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
      π.maxWidth ≤ 3 * k) ∧
    (∃ π : DAGResProof F,
      π.size ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) + 1 ∧
      π.width ≤ 3 * k) ∧
    (∃ π : ResSpaceProof F,
      π.steps.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1)) ∧
    (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
    (∀ π : ResSpaceProof F, m ≤ 2 * (resClauseSpace π + 4) * (Nat.log 2 m + 1)) ∧
    (∀ π : DAGResProof F, m ≤ 2 * (π.size + 4) * (Nat.log 2 m + 1)) := by
  intro G F
  have hbw := ptc_bw_pebbling_omega_n_over_log_n m
  have hlog : 1 ≤ Nat.log 2 m + 1 := by omega
  refine ⟨ptcPebDAG_numVerts_ge m, ptcPebDAG_numVerts_le m, pebSubstCNF_length_le G f,
    cnfWidth_pebSubstCNF_le G f, pebSubstCNF_unsat G f,
    pebSubstCNF_linear_length_const_width G f, pebSubstCNF_dagRes_linear_const_width G f,
    pebSubstCNF_resSpace_linear_const_width G f, ?_, ?_, ?_⟩
  · intro π
    have hsp := bsn_nonAuth_clauseSpace_ge_bwPeb hf π
    have hmul : 2 * (bwPebCost G + 1) * (Nat.log 2 m + 1) ≤
        2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans hbw hmul
  · intro π
    have hsp := (bsn_nonAuth_resSpace_ge_bwPeb hf π).2
    have hmul : 2 * (bwPebCost G + 1) * (Nat.log 2 m + 1) ≤
        2 * (resClauseSpace π + 4) * (Nat.log 2 m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans hbw hmul
  · intro π
    have hsp := bsn_nonAuth_dagRes_size_ge_bwPeb hf π
    have hmul : 2 * (bwPebCost G + 1) * (Nat.log 2 m + 1) ≤
        2 * (π.size + 4) * (Nat.log 2 m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans hbw hmul

/-- Optimal `Ω(N / log N)` clause-space vs. `O(N)` length & width-`≤ 6` separation instantiated for
`xorGadget 2`. -/
theorem bsn_optimal_sep_xor2 (m : Nat) :
    let G := ptcPebDAG m
    let F := pebSubstCNF G (xorGadget 2)
    cnfWidth F ≤ 6 ∧ CNF.Unsatisfiable F ∧
    (∃ π : ResConfigProof F, π.length ≤ G.numVerts * 160 + 8 ∧ π.maxWidth ≤ 6) ∧
    (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
    (∀ π : ResSpaceProof F, m ≤ 2 * (resClauseSpace π + 4) * (Nat.log 2 m + 1)) := by
  intro G F
  have hsep := bsn_optimal_space_vs_length_width_separation (xorGadget_isNonAuthoritarian (k := 2) (by decide)) m
  rcases hsep with ⟨_, _, _, hw, hunsat, ⟨π, hlen, hmw⟩, _, _, hlb1, hlb2, _⟩
  exact ⟨hw, hunsat, ⟨π, by simpa using hlen, hmw⟩, hlb1, hlb2⟩

/-- Optimal `Ω(N / log N)` clause-space vs. `O(N)` length & width-`≤ 6` separation instantiated for
`eq2Gadget`. -/
theorem bsn_optimal_sep_eq2 (m : Nat) :
    let G := ptcPebDAG m
    let F := pebSubstCNF G eq2Gadget
    cnfWidth F ≤ 6 ∧ CNF.Unsatisfiable F ∧
    (∃ π : ResConfigProof F, π.length ≤ G.numVerts * 160 + 8 ∧ π.maxWidth ≤ 6) ∧
    (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
    (∀ π : ResSpaceProof F, m ≤ 2 * (resClauseSpace π + 4) * (Nat.log 2 m + 1)) := by
  intro G F
  have hsep := bsn_optimal_space_vs_length_width_separation eq2Gadget_isNonAuthoritarian m
  rcases hsep with ⟨_, _, _, hw, hunsat, ⟨π, hlen, hmw⟩, _, _, hlb1, hlb2, _⟩
  exact ⟨hw, hunsat, ⟨π, by simpa using hlen, hmw⟩, hlb1, hlb2⟩

/-- Optimal `Ω(N / log N)` clause-space vs. `O(N)` length & width-`≤ 9` separation instantiated for
`maj3Gadget`. -/
theorem bsn_optimal_sep_maj3 (m : Nat) :
    let G := ptcPebDAG m
    let F := pebSubstCNF G maj3Gadget
    cnfWidth F ≤ 9 ∧ CNF.Unsatisfiable F ∧
    (∃ π : ResConfigProof F, π.length ≤ G.numVerts * 1152 + 16 ∧ π.maxWidth ≤ 9) ∧
    (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
    (∀ π : ResSpaceProof F, m ≤ 2 * (resClauseSpace π + 4) * (Nat.log 2 m + 1)) := by
  intro G F
  have hsep := bsn_optimal_space_vs_length_width_separation maj3Gadget_isNonAuthoritarian m
  rcases hsep with ⟨_, _, _, hw, hunsat, ⟨π, hlen, hmw⟩, _, _, hlb1, hlb2, _⟩
  exact ⟨hw, hunsat, ⟨π, by simpa using hlen, hmw⟩, hlb1, hlb2⟩

/-- **Authoritarian Collapse Contrast on `ptcPebDAG m`:**
even on the exact `Ω(m / log m)` hard black–white pebbling DAG `ptcPebDAG m`, authoritarian gadgets
(`idGadget`, `and2Gadget`, `dictator2Gadget`) collapse `pebSubstCNF (ptcPebDAG m) f` to constant
`O(1)` clause space (`≤ 3`, `≤ 9`, `≤ 33`), explaining why non-authoritarianism is the sharp
threshold driving Ben-Sasson & Nordström's universal separation. -/
theorem bsn_ptc_authoritarian_collapse_contrast (m : Nat) :
    m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1) ∧
    (∃ π : ResConfigProof (pebSubstCNF (ptcPebDAG m) idGadget), π.clauseSpace ≤ 3) ∧
    (∃ π : ResConfigProof (pebSubstCNF (ptcPebDAG m) and2Gadget), π.clauseSpace ≤ 9) ∧
    (∃ π : ResConfigProof (pebSubstCNF (ptcPebDAG m) dictator2Gadget), π.clauseSpace ≤ 33) := by
  have ⟨⟨_, hid⟩, ⟨_, hand⟩, ⟨_, hdict⟩, _⟩ := authoritarian_collapses_space
  exact ⟨ptc_bw_pebbling_omega_n_over_log_n m, hid (ptcPebDAG m), hand (ptcPebDAG m),
    hdict (ptcPebDAG m)⟩

/-! ## Section 4: General Non-Authoritarian Simultaneous Time–Space Trade-Offs -/

private theorem cfgAt_mem_trace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (t : Nat) (ht : t ≤ ss.length) :
    resConfigRun cfg (ss.take t) ∈ resConfigTrace cfg ss := by
  induction ss generalizing cfg t with
  | nil =>
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    exact List.mem_cons_self
  | cons s ss ih =>
    cases t with
    | zero => exact List.mem_cons_self
    | succ k =>
      simp only [List.length_cons] at ht
      exact List.mem_cons_of_mem _ (ih (s.next cfg) k (Nat.le_of_succ_le_succ ht))

private theorem cfgResClauseSpace_take_le {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) (t : Nat) (ht : t ≤ π.length) :
    cfgResClauseSpace (resConfigRun [] (π.steps.take t)) ≤ π.clauseSpace := by
  have hmem := cfgAt_mem_trace [] π.steps t ht
  exact cfgResClauseSpace_le_resConfig_clauseSpace π hmem

private theorem resConfigValid_take_step' {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (t : Nat) (ht : t < ss.length)
    (hval : resConfigValid cnf cfg ss = true) :
    (ss[t]'ht).isValid cnf (resConfigRun cfg (ss.take t)) = true ∧
    resConfigRun cfg (ss.take (t + 1)) = (ss[t]'ht).next (resConfigRun cfg (ss.take t)) := by
  induction ss generalizing cfg t with
  | nil => cases ht
  | cons s ss ih =>
    simp only [resConfigValid, Bool.and_eq_true] at hval
    cases t with
    | zero => exact ⟨hval.1, rfl⟩
    | succ k =>
      simp only [List.length_cons] at ht
      exact ih (s.next cfg) k (Nat.lt_of_succ_lt_succ ht) hval.2

/-- **Length- and Space-Preserving `XORRefutation` Extraction for Non-Authoritarian Substitution:**
for EVERY fan-in-2 DAG `G : PebDAG`, EVERY non-authoritarian gadget `f : (Fin k → Bool) → Bool`, and
EVERY blackboard resolution refutation `π : ResConfigProof (pebSubstCNF G f)`, `SatSubst G f` along
`π` yields a valid `XORRefutation G` with `ref.len = π.length` and `ref.maxSpace = π.clauseSpace`. -/
theorem bsn_nonAuth_resConfig_to_xorRefutation {G : PebDAG} {k : Nat}
    {f : (Fin k → Bool) → Bool} (hf : IsNonAuthoritarian f)
    (π : ResConfigProof (pebSubstCNF G f)) :
    ∃ ref : XORRefutation G, ref.len = π.length ∧ ref.maxSpace = π.clauseSpace := by
  classical
  let cfgAt : Nat → List (Clause (k * G.numVerts)) := fun t => resConfigRun [] (π.steps.take t)
  have hsup : ∀ t, ∃ S : Finset (Fin G.numVerts), S.card ≤ cfgResClauseSpace (cfgAt t) ∧
      ∀ z z' : Fin G.numVerts → Bool, (∀ v ∈ S, z' v = z v) →
        z ∈ SatSubst (G := G) f (cfgAt t) → z' ∈ SatSubst (G := G) f (cfgAt t) :=
    fun t => satSubst_hall_local (G := G) hf (cfgAt t)
  let supports : Nat → Finset (Fin G.numVerts) := fun t => Classical.choose (hsup t)
  let ref : XORRefutation G := {
    len := π.length
    maxSpace := π.clauseSpace
    sets := fun t => SatSubst (G := G) f (cfgAt t)
    supports := supports
    start_univ := by
      simp only [cfgAt, List.take_zero, resConfigRun]
      exact satSubst_nil G hf
    end_empty := by
      simp only [cfgAt, ResConfigProof.length, List.take_length]
      exact satSubst_empty_of_mem_nil π.derives_nil
    support_card_le := fun t ht =>
      le_trans (Classical.choose_spec (hsup t)).1 (cfgResClauseSpace_take_le π t ht)
    local_sets := fun t _ => (Classical.choose_spec (hsup t)).2
    step_valid := fun t ht => by
      obtain ⟨hval, hnext⟩ := resConfigValid_take_step' (pebSubstCNF G f) [] π.steps t ht π.valid
      have hcfg : cfgAt (t + 1) = (π.steps[t]'ht).next (cfgAt t) := hnext
      rw [hcfg]
      cases hs : π.steps[t]'ht with
      | download c =>
        rw [hs] at hval
        have hsub : SatSubst (G := G) f ((ResConfigStep.download c).next (cfgAt t)) ⊆
            SatSubst (G := G) f (cfgAt t) := by
          intro z ⟨α, hαz, hαM⟩
          exact ⟨α, hαz, fun cl hcl => hαM cl (List.mem_append_left _ hcl)⟩
        rcases resConfig_pebSubst_step_sound (G := G) f hval with h1 | ⟨v, hv⟩ | hsink
        · left; exact h1
        · right; left; exact ⟨v, hv, hsub⟩
        · right; right; exact ⟨hsink, hsub⟩
      | resolve v iL iR =>
        rw [hs] at hval
        left
        intro z ⟨α, hαz, hαM⟩
        refine ⟨α, hαz, fun cl hcl => ?_⟩
        simp only [ResConfigStep.next, List.mem_append, List.mem_singleton] at hcl
        rcases hcl with hcl | rfl
        · exact hαM cl hcl
        · dsimp only [ResConfigStep.isValid] at hval
          let xs := cfgAt t
          cases hiL : xs[iL]? with
          | none => rw [hiL] at hval; cases hval
          | some cL =>
            cases hiR : xs[iR]? with
            | none => rw [hiL, hiR] at hval; cases hval
            | some cR =>
              have hcL : (cfgAt t).getD iL [] = cL := by
                change xs.getD iL [] = cL
                rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiL
              have hcR : (cfgAt t).getD iR [] = cR := by
                change xs.getD iR [] = cR
                rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiR
              rw [hcL, hcR]
              exact exactResolvent_eval_true
                (hαM cL (List.mem_of_getElem? hiL)) (hαM cR (List.mem_of_getElem? hiR))
      | erase keep =>
        rw [hs] at hval
        left
        simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hval
        intro z ⟨α, hαz, hαM⟩
        refine ⟨α, hαz, fun cl hcl => ?_⟩
        simp only [ResConfigStep.next, List.mem_map] at hcl
        obtain ⟨idx, hidx, rfl⟩ := hcl
        have hlt := hval.2 idx hidx
        let xs := cfgAt t
        have hget : (cfgAt t).getD idx [] = xs[idx]'hlt := by
          change xs.getD idx [] = xs[idx]'hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        rw [hget]
        exact hαM _ (List.getElem_mem hlt)
  }
  exact ⟨ref, rfl, rfl⟩

/-- **General Non-Authoritarian Exponential Simultaneous Time–Space Trade-Off on `iterSpineDAG`:**
for EVERY non-authoritarian gadget `f : (Fin k → Bool) → Bool` (`IsNonAuthoritarian f`) and EVERY
stage depth `d ≥ 1`, taking `m = 6 * (2 * d + 30) + 1` (`N = O_k(d³)`), `pebSubstCNF G f` admits
BOTH an `O_k(N)`-length width-`≤ 3 * k` refutation AND exponential length `> 2 ^ d`
(`2 ^ Ω(N^{1/3})`) whenever clause space is bounded by `≤ 2 * d + 30`, together with the full
parametric `(m, d, q)` trade-off for both `ResConfigProof` and `ResSpaceProof`. -/
theorem bsn_nonAuth_iterSpine_exp_tradeoff {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (d : Nat) (hd : 1 ≤ d) :
    let m := 6 * (2 * d + 30) + 1
    let hm : 1 ≤ m := by omega
    let G := iterSpineDAG m d hm hd
    let F := pebSubstCNF G f
    cnfWidth F ≤ 3 * k ∧
    CNF.Unsatisfiable F ∧
    (∃ p1 : ResConfigProof F,
      p1.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
      p1.maxWidth ≤ 3 * k) ∧
    (∀ (π : ResConfigProof F) (q : Nat), 1 ≤ q →
      (q + 1) * (2 * π.clauseSpace) < m → q ^ d * (m - 2 * π.clauseSpace - 1) < π.length) ∧
    (∀ π : ResConfigProof F, π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length) ∧
    (∀ π : ResSpaceProof F, resClauseSpace π ≤ 2 * d + 30 → 2 ^ d < π.steps.length) := by
  intro m hm G F
  have hparam : ∀ (π : ResConfigProof F) (q : Nat), 1 ≤ q →
      (q + 1) * (2 * π.clauseSpace) < m → q ^ d * (m - 2 * π.clauseSpace - 1) < π.length := by
    intro π q hq1 hq
    obtain ⟨ref, hlen, hsp⟩ := bsn_nonAuth_resConfig_to_xorRefutation hf π
    rw [← hlen, ← hsp]
    exact iterSpine_xor_exp_length_lb hm hd ref q hq1 (by rwa [hsp])
  refine ⟨cnfWidth_pebSubstCNF_le G f, pebSubstCNF_unsat G f,
    pebSubstCNF_linear_length_const_width G f, hparam, ?_, ?_⟩
  · intro π hsp
    have hq : (2 + 1) * (2 * π.clauseSpace) < m := by omega
    have hlb := hparam π 2 (by decide) hq
    have hm1 : 1 ≤ m - 2 * π.clauseSpace - 1 := by omega
    have hpow : 2 ^ d ≤ 2 ^ d * (m - 2 * π.clauseSpace - 1) := Nat.le_mul_of_pos_right _ hm1
    exact lt_of_le_of_lt hpow hlb
  · intro π hsp
    have hpres := resSpace_to_resConfig_preserves π
    have hq : (2 + 1) * (2 * (resSpace_to_resConfig π).clauseSpace) < m := by omega
    have hlb := hparam (resSpace_to_resConfig π) 2 (by decide) hq
    have hm1 : 1 ≤ m - 2 * (resSpace_to_resConfig π).clauseSpace - 1 := by omega
    have hpow : 2 ^ d ≤ 2 ^ d * (m - 2 * (resSpace_to_resConfig π).clauseSpace - 1) :=
      Nat.le_mul_of_pos_right _ hm1
    exact lt_of_lt_of_le (lt_of_le_of_lt hpow hlb) hpres.1

/-- **General Non-Authoritarian Parametric Simultaneous Time–Space Trade-Off on `csTradeoffDAG`:**
for EVERY `k₀ : Nat`, EVERY non-authoritarian gadget `f : (Fin k₀ → Bool) → Bool`, and EVERY
`(k, L, m)` with `2 ≤ k`, `1 ≤ L`, `1 ≤ m`, `pebSubstCNF (csTradeoffDAG k L m) f` admits a
linear-length constant-width refutation (`≤ 3 * k₀`), yet every `ResConfigProof` (and
`ResSpaceProof`) satisfying `q * (2 * space) < m` needs length strictly exceeding
`q * ((k - 2 * space) * L - 1)`. -/
theorem bsn_nonAuth_csTradeoff_time_space {k0 : Nat} {f : (Fin k0 → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    let G := csTradeoffDAG k L m hk hL hm
    let F := pebSubstCNF G f
    cnfWidth F ≤ 3 * k0 ∧
    CNF.Unsatisfiable F ∧
    (∃ p1 : ResConfigProof F,
      p1.length ≤ G.numVerts * (2 ^ k0 * ((2 ^ k0 + 1) * 2 ^ (k0 + 1))) + 2 ^ (k0 + 1) ∧
      p1.maxWidth ≤ 3 * k0) ∧
    (∀ (π : ResConfigProof F) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
    (∀ (π : ResSpaceProof F) (q : Nat),
      q * (2 * resClauseSpace π) < m →
        q * ((k - 2 * resClauseSpace π) * L - 1) < π.steps.length) := by
  intro G F
  have hparam : ∀ (π : ResConfigProof F) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length := by
    intro π q hq
    obtain ⟨ref, hlen, hsp⟩ := bsn_nonAuth_resConfig_to_xorRefutation hf π
    rw [← hlen, ← hsp]
    exact xorRefutation_csTradeoff_length_lb k L m hk hL hm ref q (by rwa [hsp])
  refine ⟨cnfWidth_pebSubstCNF_le G f, pebSubstCNF_unsat G f,
    pebSubstCNF_linear_length_const_width G f, hparam, ?_⟩
  intro π q hq
  have hpres := resSpace_to_resConfig_preserves π
  have hq' : q * (2 * (resSpace_to_resConfig π).clauseSpace) < m := by
    have hmul : 2 * (resSpace_to_resConfig π).clauseSpace ≤ 2 * resClauseSpace π := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q hmul) hq
  have hlb := hparam (resSpace_to_resConfig π) q hq'
  have hsub : k - 2 * resClauseSpace π ≤ k - 2 * (resSpace_to_resConfig π).clauseSpace := by omega
  have hmul2 : q * ((k - 2 * resClauseSpace π) * L - 1) ≤
      q * ((k - 2 * (resSpace_to_resConfig π).clauseSpace) * L - 1) :=
    Nat.mul_le_mul_left q (Nat.sub_le_sub_right (Nat.mul_le_mul_right L hsub) 1)
  exact lt_of_lt_of_le (lt_of_le_of_lt hmul2 hlb) hpres.1

/-- **Summary Bundle of BSN 2008 Optimal Separation & Non-Authoritarian Trade-Offs.** -/
theorem bsn_nonAuth_ptc_time_space_summary :
    (∀ n : Nat, (valiantSC n).size ≤ 512 * n ∧ IsSuperconcentratorCut (valiantSC n)) ∧
    (∀ m : Nat, m ≤ (ptcPebDAG m).numVerts ∧ (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
      m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1) ∧
      bwPebCost (ptcPebDAG m) ≤ 206000 * (m / (Nat.log 2 m + 1) + 1) + 4) ∧
    (∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f → ∀ m : Nat,
      let G := ptcPebDAG m
      let F := pebSubstCNF G f
      cnfWidth F ≤ 3 * k ∧ CNF.Unsatisfiable F ∧
      (∃ π : ResConfigProof F,
        π.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
        π.maxWidth ≤ 3 * k) ∧
      (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
      (∀ π : DAGResProof F, m ≤ 2 * (π.size + 4) * (Nat.log 2 m + 1))) ∧
    (∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f →
      ∀ (d : Nat) (hd : 1 ≤ d),
        let m := 6 * (2 * d + 30) + 1
        let G := iterSpineDAG m d (by omega) hd
        let F := pebSubstCNF G f
        (∃ p1 : ResConfigProof F,
          p1.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
          p1.maxWidth ≤ 3 * k) ∧
        (∀ π : ResConfigProof F, π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length)) := by
  refine ⟨fun n => ⟨valiantSC_size_le n, valiantSC_isSuperconcentrator n⟩,
    ptcPebDAG_bw_pebbling_tight, ?_, ?_⟩
  · intro k f hf m
    have h := bsn_optimal_space_vs_length_width_separation hf m
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · intro k f hf d hd
    have h := bsn_nonAuth_iterSpine_exp_tradeoff hf d hd
    exact ⟨h.2.2.1, h.2.2.2.2.1⟩

end BSNOptimalNOverLogNSeparation

end PNP

