/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CL23AvgCondMinEntropyAndEdgeROCore
import PNP.Li23FlipFlopSumsetRamseyCore
import PNP.GPT22DirectionalAffineExtractorCore
import PNP.GPT22AverageCaseAndRegularResXorCore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Cut Decomposition & Sumset / Directional-Affine Lower Bounds for Edge-RO Linear BPs (`CL23`)

This module formalizes the read-once linear branching program lower-bound framework (Sections 3
and 4.1) and non-malleable directional affine extractor equivalence (Appendix B) from Eshan
Chattopadhyay and Jyun-Jie Liao, *Hardness Against Linear Branching Programs and More*
(*CCC 2023*, LIPIcs Vol. 264, Art. 9, pp. 9:1–9:27,
`https://doi.org/10.4230/LIPIcs.CCC.2023.9`, ECCC `TR22-153`):

1. **Edge-Cut Decomposition (`CL23 Lemma 30`, `cl23_lemma30_edge_cut`):**
   - Extends disjoint subspaces `Pre(u)` and `Post(v)` to complementary `(n - d, d)` subspaces
     `Pre'_u` and `Post'_v` (`compl_subspaces_extend_of_disjoint`) using the node-intersection
     dimension bound `dim(Pre(u) ⊓ Post(u)) ≤ 1` of `IsCL23EdgeReadOnce`.
   - Decomposes the uniform input `X ~ U_n` as `X = A ⊕ B` conditioned on an edge cut `E` of
     support size at most `max 1 (2 * P.numInner) ≤ 2 * P.size`, with conditional independence
     `(A, B)|_{E=e} = A_e × B_e`, `B_e` uniform on a `d`-dimensional linear subspace `V_e^B`,
     `Supp(A_e) ⊆ V_e^A` (`V_e^A ⊓ V_e^B = ⊥`), and `P.eval X = g(E, B)`.
2. **Sumset Lower Bounds (`CL23 Theorems 11 & 8`):**
   - Proves `cl23_thm11_sumset_rolbp_lb` (for extractors against almost-affine, non-intersecting
     sumset sources `A + B`) and `cl23_thm8_sumset_rolbp_lb` (for general `IsSumsetExtractor`),
     yielding `ROLBP_{9ε}(SumExt') > 2^{n - k₁ - k₂ - 2}` via `Lemma 30`, `Lemma 24`, and two
     applications of sign-fixed `Lemma 29`.
3. **Directional Affine Extractors (`CL23 Section 4.1`, `Lemmas 31–32`, Repaired `Theorem 33`,
   `Corollary 35`):**
   - Proves `cl23_lemma31_dae_almost_universal` via `Lemma 28` and `cl23_cor32_dae_almost_affine`
     via `Lemma 27` (`2√(ε/2) ≤ 3√(ε/2)`).
   - Proves the repaired `Theorem 33` (`cl23_thm33_dae_rolbp_lb`) with exact size threshold
     `ε · 2^{n - d - 2} < P.size` (fixing the factor-`2` exponent slip in the printed bound) and
     sharp correlation `9√(ε/2) ≤ 27√(ε/2)`.
   - Instantiates `GPT22` `cubicTraceDAE` (`gpt22_thm15_cubic_trace_dae`) to obtain unconditional
     exponential average-case hardness against edge-RO linear BPs (`cl23_cor35_cubic_trace_rolbp_lb`).
4. **Sharp Non-Malleability Against Constant Shifts (`CL23 Appendix B`, `Lemma 52` & `Theorem 51`):**
   - Proves the exact rational `1·ε` identity `cl23_appB_lemma52_exact` (`(|a|+|b|)/2 = max |a+b|/2
     |a-b|/2`), sharpening `[21] Lemma 3.8`'s `4ε` to `1ε`, and proves `cl23_appB_thm51_dae_nonmalleable`
     yielding exact `1·√ε` non-malleability for `d ≥ log(1/ε)` (`1 ≤ ε · 2^d`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CL23SumsetROLBPLowerBoundTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor vecZMod_injective
    vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    f2Dot f2Dot_zero_left f2Dot_xor_right boolSign card_assignment)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim orthComp mem_orthComp subspaceDim_add_orthComp
    subspaceEmbed vecZMod_subspaceEmbed_mem subspaceEmbed_injective
    mem_subspace_iff_exists_subspaceEmbed)
open PNP.NisanZuckermanExtractorCore
  (probEvent probEvent_mapDist unifDist unifDist_apply mapDist mapDist_comp prodDist
    prodDist_apply marginalFst marginalFst_apply marginalSnd marginalSnd_apply condSndFiber
    tvDist l1Dist tvDist_nonneg tvDist_symm tvDist_triangle tvDist_le_one tvDist_mapDist_le
    abs_probEvent_sub_le_tvDist HasMaxProb HasMinEntropy HasMaxProb.mono)
open PNP.GPT22LinearBPAndAffineMixedCore
  (LinearBP LinearBP.size LinearBP.child LinearBP.child_gt LinearBP.child_lt
    LinearBP.evalAt LinearBP.evalAt_inner LinearBP.evalAt_sink LinearBP.eval
    BPPath BPPath.accepts evalAt_of_bpPath_accepts CanReach CanReach.refl CanReach.trans
    CanReach.step CanReach.le_and_lt tracePathToSink PreQueries PreSubspace preSubspace_root
    PostSubspace postSubspace_sink EffPostSubspace effPostSubspace_le_postSubspace
    effEval_invariant_of_orthComp_effPost IsStronglyReadOnce)
open PNP.CL23AvgCondMinEntropyAndEdgeROCore
  (NZDist avgCondMaxProb HasAvgCondMaxProb HasAvgCondMaxProb.mono reassocDist dropMidDist
    cl23_lemma24_dors_chain_rule avgCondMaxProb_cond_indep cl23_lemma27_uniform_seed_loss
    cl23_lemma28_almost_universal_lhl_sq cl23_lemma28_almost_universal_lhl_sqrt
    cl23_lemma29_avg_cond_extractor IsSeededExtractorOn IsStrongSeededExtractorOn
    CL23PreSubspace IsCL23EdgeReadOnce cl23_edgeRO_node_inf_dim_le_one
    cl23_appA_claim48_strongly_ro_to_edge_ro)
open PNP.Li23FlipFlopSumsetRamseyCore
  (xorVec xorVec_assoc xorVec_comm xorVec_self SumsetDist IsSumsetExtractor)
open PNP.GPT22DirectionalAffineExtractorCore
  (affBias affBias_eq_avg dirDeriv IsDirectionalAffineExtractor cubicTraceDAE
    gpt22_thm15_cubic_trace_dae)
open PNP.GPT22AverageCaseAndRegularResXorCore (fnDist)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

@[simp] private theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

private theorem f2Dot_eq_false_iff_dot {n : Nat} (q b : Assignment n) :
    f2Dot q b = false ↔ vecZMod q ⬝ᵥ vecZMod b = 0 := by
  dsimp only [f2Dot]
  rcases zmod2_eq_zero_or_one (vecZMod q ⬝ᵥ vecZMod b) with h | h <;> simp [h]

private theorem xorVec_eq_vecXor {n : Nat} (a b : Assignment n) :
    xorVec a b = vecXor a b := by
  funext i; rfl

/-! ## Section 1: Disjoint Subspace Extension & `CL23 Lemma 30` Edge-Cut Decomposition -/

section EdgeCutLemma30

private theorem vecXor_cancel_left {n : Nat} (a b : Assignment n) :
    vecXor a (vecXor a b) = b := by
  rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]

private theorem subspaceDim_bot (n : Nat) : subspaceDim (⊥ : LinearSubspace n) = 0 :=
  finrank_bot (ZMod 2) _

/-- Finite set of bitstring representatives of vectors in `V : LinearSubspace n`. -/
noncomputable def subspaceFinset {n : Nat} (V : LinearSubspace n) :
    Finset (Assignment n) := by
  classical
  exact Finset.univ.filter fun b => vecZMod b ∈ V

private theorem mem_subspaceFinset {n : Nat} (V : LinearSubspace n) (b : Assignment n) :
    b ∈ subspaceFinset V ↔ vecZMod b ∈ V := by
  classical
  dsimp only [subspaceFinset]
  simp

/-- Every linear subspace `V : LinearSubspace n` contains `vecZero n`, so `subspaceFinset V` is
nonempty. -/
theorem subspaceFinset_nonempty {n : Nat} (V : LinearSubspace n) :
    (subspaceFinset V).Nonempty :=
  ⟨vecZero n, (mem_subspaceFinset V _).mpr (by rw [vecZMod_zero]; exact V.zero_mem)⟩

private theorem subspaceFinset_card {n : Nat} (V : LinearSubspace n) :
    (subspaceFinset V).card = 2 ^ subspaceDim V := by
  have himg : subspaceFinset V = Finset.univ.image (subspaceEmbed V) := by
    ext b
    simp only [mem_subspaceFinset, Finset.mem_image, Finset.mem_univ, true_and,
      mem_subspace_iff_exists_subspaceEmbed, eq_comm]
  rw [himg, Finset.card_image_of_injective _ (subspaceEmbed_injective V),
    Finset.card_univ, card_assignment]

private theorem subspaceDim_le_n {n : Nat} (V : LinearSubspace n) : subspaceDim V ≤ n :=
  (Submodule.finrank_le V).trans_eq (Module.finrank_fin_fun (ZMod 2))

private theorem inf_span_singleton_bot {n : Nat} {Q : LinearSubspace n}
    {z : Fin n → ZMod 2} (hz : z ∉ Q) : Q ⊓ Submodule.span (ZMod 2) {z} = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hxQ, c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · simp only [one_smul] at hxQ
      exact False.elim (hz hxQ)
  · rintro rfl
    exact ⟨Q.zero_mem, 0, zero_smul _ _⟩

private theorem subspaceDim_sup_singleton {n : Nat} (Q : LinearSubspace n)
    {z : Fin n → ZMod 2} (hz : z ∉ Q) :
    subspaceDim (Q ⊔ Submodule.span (ZMod 2) {z}) = subspaceDim Q + 1 := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ Q.zero_mem)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q (Submodule.span (ZMod 2) {z})
  rw [inf_span_singleton_bot hz, finrank_bot, add_zero, finrank_span_singleton hz0] at hsup
  exact hsup

private theorem subspace_step_disjoint {n : Nat} (U W : LinearSubspace n)
    (hdisj : U ⊓ W = ⊥) (hlt : subspaceDim U + subspaceDim W < n) :
    ∃ U' : LinearSubspace n, U ≤ U' ∧ U' ⊓ W = ⊥ ∧ subspaceDim U' = subspaceDim U + 1 := by
  have hsup_dim : subspaceDim (U ⊔ W) = subspaceDim U + subspaceDim W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hdisj, finrank_bot, add_zero] at h
    exact h
  have hne_top : U ⊔ W ≠ ⊤ := by
    intro htop
    have hfin : subspaceDim (U ⊔ W) = n := by
      rw [htop]
      exact finrank_top (ZMod 2) (Fin n → ZMod 2) |>.trans (Module.finrank_fin_fun (ZMod 2))
    omega
  have hz_ex : ∃ z : Fin n → ZMod 2, z ∉ U ⊔ W := by
    by_contra hall
    push Not at hall
    apply hne_top
    ext x
    exact ⟨fun _ => trivial, fun _ => hall x⟩
  obtain ⟨z, hz⟩ := hz_ex
  let U' := U ⊔ Submodule.span (ZMod 2) {z}
  have hzU : z ∉ U := fun h => hz (Submodule.mem_sup_left h)
  have hdim' : subspaceDim U' = subspaceDim U + 1 := subspaceDim_sup_singleton U hzU
  have hdisj' : U' ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU', hxW⟩
    rcases Submodule.mem_sup.mp hxU' with ⟨u, hu, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, add_zero] at hxW ⊢
      have hbot : u ∈ U ⊓ W := ⟨hu, hxW⟩
      rw [hdisj, Submodule.mem_bot] at hbot
      exact hbot
    · rw [one_smul] at hxW
      exfalso
      apply hz
      have hz_mem : z = (u + z) - u := by abel
      rw [hz_mem]
      exact (U ⊔ W).sub_mem (Submodule.mem_sup_right hxW) (Submodule.mem_sup_left hu)
  exact ⟨U', le_sup_left, hdisj', hdim'⟩

private theorem extend_first_subspace {n d : Nat} (hd : d ≤ n) (U W : LinearSubspace n)
    (hdisj : U ⊓ W = ⊥) (hU : subspaceDim U ≤ n - d) (hW : subspaceDim W ≤ d) :
    ∀ k : Nat, n - d - subspaceDim U = k →
      ∃ U' : LinearSubspace n, U ≤ U' ∧ U' ⊓ W = ⊥ ∧ subspaceDim U' = n - d := by
  intro k
  induction k generalizing U with
  | zero =>
      intro hk
      exact ⟨U, le_rfl, hdisj, by omega⟩
  | succ k ih =>
      intro hk
      have hlt : subspaceDim U + subspaceDim W < n := by omega
      obtain ⟨U1, hUU1, hdisj1, hdim1⟩ := subspace_step_disjoint U W hdisj hlt
      obtain ⟨U', hU1U', hdisj', hdim'⟩ := ih U1 hdisj1 (by omega) (by omega)
      exact ⟨U', hUU1.trans hU1U', hdisj', hdim'⟩

/-- **Disjoint Subspace Extension (`CL23 Lemma 30` helper):**
Any pair of subspaces `U, W ⊆ 𝔽₂^n` with `U ⊓ W = ⊥`, `dim U ≤ n - d`, and `dim W ≤ d` (`d ≤ n`)
extends to complementary subspaces `U' ≥ U`, `W' ≥ W` with `U' ⊓ W' = ⊥`, `U' ⊔ W' = ⊤`,
`dim U' = n - d`, and `dim W' = d`. -/
theorem compl_subspaces_extend_of_disjoint {n d : Nat} (hd : d ≤ n) (U W : LinearSubspace n)
    (hdisj : U ⊓ W = ⊥) (hU : subspaceDim U ≤ n - d) (hW : subspaceDim W ≤ d) :
    ∃ U' W' : LinearSubspace n,
      U ≤ U' ∧ W ≤ W' ∧ U' ⊓ W' = ⊥ ∧ U' ⊔ W' = ⊤ ∧
      subspaceDim U' = n - d ∧ subspaceDim W' = d := by
  obtain ⟨U', hUU', hdisjU', hdimU'⟩ := extend_first_subspace hd U W hdisj hU hW _ rfl
  have hdisjWU' : W ⊓ U' = ⊥ := by rw [inf_comm]; exact hdisjU'
  have hextW : ∀ k : Nat,
      ∀ W0 : LinearSubspace n, W ≤ W0 → W0 ⊓ U' = ⊥ → subspaceDim W0 ≤ d →
        d - subspaceDim W0 = k →
        ∃ W' : LinearSubspace n, W0 ≤ W' ∧ W' ⊓ U' = ⊥ ∧ subspaceDim W' = d := by
    intro k
    induction k with
    | zero =>
        intro W0 _ hdisj0 hW0 hk0
        exact ⟨W0, le_rfl, hdisj0, by omega⟩
    | succ k ih =>
        intro W0 hWW0 hdisj0 hW0 hk0
        have hlt : subspaceDim W0 + subspaceDim U' < n := by omega
        obtain ⟨W1, hWW1, hdisj1, hdim1⟩ := subspace_step_disjoint W0 U' hdisj0 hlt
        obtain ⟨W', hW1W', hdisj', hdim'⟩ := ih W1 (hWW0.trans hWW1) hdisj1 (by omega) (by omega)
        exact ⟨W', hWW1.trans hW1W', hdisj', hdim'⟩
  obtain ⟨W', hWW', hdisjW'U', hdimW'⟩ := hextW (d - subspaceDim W) W le_rfl hdisjWU' hW rfl
  have hdisj' : U' ⊓ W' = ⊥ := by rw [inf_comm]; exact hdisjW'U'
  have hsup_dim : subspaceDim (U' ⊔ W') = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U' W'
    rw [hdisj', finrank_bot, add_zero] at h
    dsimp only [subspaceDim] at hdimU' hdimW' ⊢
    omega
  have hsup' : U' ⊔ W' = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fin_fun]
    exact hsup_dim
  exact ⟨U', W', hUU', hWW', hdisj', hsup', hdimU', hdimW'⟩

private theorem orthComp_disj_of_compl {n : Nat} {U' W' : LinearSubspace n}
    (hsup : U' ⊔ W' = ⊤) : orthComp W' ⊓ orthComp U' = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvW, hvU⟩
  have hv_top : ∀ w : Fin n → ZMod 2, w ⬝ᵥ v = 0 := by
    intro w
    have hw : w ∈ U' ⊔ W' := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, z, hz, rfl⟩
    rw [add_dotProduct, dotProduct_comm u v, hvU u hu, dotProduct_comm z v, hvW z hz, zero_add]
  rw [Submodule.mem_bot]
  ext i
  have hsingle := hv_top (Pi.single i (1 : ZMod 2))
  simpa [dotProduct, Pi.single_apply] using hsingle

private theorem compl_pack_bijective {n d : Nat} (hd : d ≤ n) {Pre' Post' : LinearSubspace n}
    (hsup : Pre' ⊔ Post' = ⊤) (hdimPre : subspaceDim Pre' = n - d)
    (hdimPost : subspaceDim Post' = d) :
    let VA := orthComp Post'
    let VB := orthComp Pre'
    Function.Bijective (fun p : Assignment (subspaceDim VA) × Assignment (subspaceDim VB) =>
      vecXor (subspaceEmbed VA p.1) (subspaceEmbed VB p.2)) := by
  intro VA VB
  have hdimVA : subspaceDim VA = n - d := by
    have h := subspaceDim_add_orthComp Post'
    dsimp only [VA]
    rw [hdimPost] at h
    omega
  have hdimVB : subspaceDim VB = d := by
    have h := subspaceDim_add_orthComp Pre'
    dsimp only [VB]
    rw [hdimPre] at h
    omega
  have hcard : Fintype.card (Assignment (subspaceDim VA) × Assignment (subspaceDim VB)) =
      Fintype.card (Assignment n) := by
    rw [Fintype.card_prod, card_assignment, card_assignment, card_assignment, hdimVA, hdimVB,
      ← pow_add, Nat.sub_add_cancel hd]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hz : vecXor (subspaceEmbed VA u₁) (subspaceEmbed VA u₂) =
      vecXor (subspaceEmbed VB v₁) (subspaceEmbed VB v₂) := by
    funext i
    have hi := congrFun heq i
    dsimp only [vecXor] at hi ⊢
    cases h1 : subspaceEmbed VA u₁ i <;> cases h2 : subspaceEmbed VA u₂ i <;>
      cases h3 : subspaceEmbed VB v₁ i <;> cases h4 : subspaceEmbed VB v₂ i <;> simp_all
  have hmem_inf : vecZMod (vecXor (subspaceEmbed VA u₁) (subspaceEmbed VA u₂)) ∈ VA ⊓ VB := by
    refine ⟨?_, ?_⟩
    · rw [vecZMod_xor]
      exact VA.add_mem (vecZMod_subspaceEmbed_mem VA u₁) (vecZMod_subspaceEmbed_mem VA u₂)
    · rw [hz, vecZMod_xor]
      exact VB.add_mem (vecZMod_subspaceEmbed_mem VB v₁) (vecZMod_subspaceEmbed_mem VB v₂)
  rw [orthComp_disj_of_compl hsup, Submodule.mem_bot] at hmem_inf
  have hu0 : vecXor (subspaceEmbed VA u₁) (subspaceEmbed VA u₂) = vecZero n := by
    apply vecZMod_injective
    rwa [vecZMod_zero]
  have hv0 : vecXor (subspaceEmbed VB v₁) (subspaceEmbed VB v₂) = vecZero n := by
    rw [← hz]; exact hu0
  have hueq : subspaceEmbed VA u₁ = subspaceEmbed VA u₂ := by
    funext i
    have hi := congrFun hu0 i
    dsimp only [vecXor, vecZero] at hi
    cases h1 : subspaceEmbed VA u₁ i <;> cases h2 : subspaceEmbed VA u₂ i <;> simp_all
  have hveq : subspaceEmbed VB v₁ = subspaceEmbed VB v₂ := by
    funext i
    have hi := congrFun hv0 i
    dsimp only [vecXor, vecZero] at hi
    cases h1 : subspaceEmbed VB v₁ i <;> cases h2 : subspaceEmbed VB v₂ i <;> simp_all
  exact Prod.ext (subspaceEmbed_injective VA hueq) (subspaceEmbed_injective VB hveq)

private noncomputable def traceCutEdge {n : Nat} (P : LinearBP n) (d u : Nat) (_hu : u < P.size)
    (hdim : d < subspaceDim (PostSubspace P u)) (x : Assignment n) : Fin P.numInner × Bool :=
  have hu_in : u < P.numInner := by
    by_contra hnot
    rw [postSubspace_sink P (Nat.le_of_not_lt hnot), subspaceDim_bot] at hdim
    omega
  let b := f2Dot (P.nodes ⟨u, hu_in⟩).query x
  let v := P.child ⟨u, hu_in⟩ b
  if hv : d < subspaceDim (PostSubspace P v) then
    traceCutEdge P d v (P.child_lt ⟨u, hu_in⟩ b) hv x
  else (⟨u, hu_in⟩, b)
termination_by P.size - u
decreasing_by
  have hgt : u < P.child ⟨u, hu_in⟩ (f2Dot (P.nodes ⟨u, hu_in⟩).query x) :=
    P.child_gt ⟨u, hu_in⟩ _
  have hlt : P.child ⟨u, hu_in⟩ (f2Dot (P.nodes ⟨u, hu_in⟩).query x) < P.size :=
    P.child_lt ⟨u, hu_in⟩ _
  omega

private theorem traceCutEdge_spec {n : Nat} (P : LinearBP n) (d u : Nat) (hu : u < P.size)
    (hdim : d < subspaceDim (PostSubspace P u)) (x : Assignment n) :
    let eb := traceCutEdge P d u hu hdim x
    ∃ p : BPPath P u eb.1.val,
      p.accepts x = true ∧ f2Dot (P.nodes eb.1).query x = eb.2 ∧
      d < subspaceDim (PostSubspace P eb.1.val) ∧
      subspaceDim (PostSubspace P (P.child eb.1 eb.2)) ≤ d := by
  have hu_in : u < P.numInner := by
    by_contra hnot
    rw [postSubspace_sink P (Nat.le_of_not_lt hnot), subspaceDim_bot] at hdim
    omega
  set b := f2Dot (P.nodes ⟨u, hu_in⟩).query x
  set v := P.child ⟨u, hu_in⟩ b
  by_cases hv : d < subspaceDim (PostSubspace P v)
  · have hstep : traceCutEdge P d u hu hdim x =
        traceCutEdge P d v (P.child_lt ⟨u, hu_in⟩ b) hv x := by
      conv_lhs => unfold traceCutEdge
      dsimp only [b, v]
      split_ifs with h'
      · rfl
      · exact False.elim (h' hv)
    have hgt : u < v := P.child_gt ⟨u, hu_in⟩ b
    have hlt : v < P.size := P.child_lt ⟨u, hu_in⟩ b
    obtain ⟨p', hp', hdot', hdu', hdv'⟩ := traceCutEdge_spec P d v hlt hv x
    dsimp only
    rw [hstep]
    refine ⟨.cons hu_in b rfl p', ?_, hdot', hdu', hdv'⟩
    dsimp only [BPPath.accepts]
    rw [decide_eq_true (rfl : f2Dot (P.nodes ⟨u, hu_in⟩).query x = b), Bool.true_and]
    exact hp'
  · have hstep : traceCutEdge P d u hu hdim x = (⟨u, hu_in⟩, b) := by
      conv_lhs => unfold traceCutEdge
      dsimp only [b, v]
      split_ifs with h'
      · exact False.elim (hv h')
      · rfl
    dsimp only
    rw [hstep]
    exact ⟨.nil u hu, rfl, rfl, hdim, Nat.le_of_not_lt hv⟩
termination_by P.size - u
decreasing_by
  have hgt : u < P.child ⟨u, hu_in⟩ (f2Dot (P.nodes ⟨u, hu_in⟩).query x) :=
    P.child_gt ⟨u, hu_in⟩ _
  have hlt : P.child ⟨u, hu_in⟩ (f2Dot (P.nodes ⟨u, hu_in⟩).query x) < P.size :=
    P.child_lt ⟨u, hu_in⟩ _
  omega

private theorem traceCutEdge_xor_orth {n : Nat} (P : LinearBP n) (d u : Nat) (hu : u < P.size)
    (hdim : d < subspaceDim (PostSubspace P u)) (y z : Assignment n)
    (u_e : Fin P.numInner) (b_e : Bool)
    (hcut : traceCutEdge P d u hu hdim y = (u_e, b_e))
    (hreach_u : CanReach P 0 u)
    (hz : vecZMod z ∈ orthComp (CL23PreSubspace P u_e.val)) :
    traceCutEdge P d u hu hdim (vecXor y z) = (u_e, b_e) := by
  have hu_in : u < P.numInner := by
    by_contra hnot
    rw [postSubspace_sink P (Nat.le_of_not_lt hnot), subspaceDim_bot] at hdim
    omega
  unfold traceCutEdge at hcut ⊢
  dsimp only at hcut ⊢
  set b := f2Dot (P.nodes ⟨u, hu_in⟩).query y
  set v := P.child ⟨u, hu_in⟩ b
  have hq_mem : vecZMod (P.nodes ⟨u, hu_in⟩).query ∈ CL23PreSubspace P u_e.val := by
    by_cases hv : d < subspaceDim (PostSubspace P v)
    · have hcut_v : traceCutEdge P d v (P.child_lt ⟨u, hu_in⟩ b) hv y = (u_e, b_e) := by
        simpa [b, v, hv] using hcut
      obtain ⟨p', _, _, _, _⟩ := traceCutEdge_spec P d v (P.child_lt ⟨u, hu_in⟩ b) hv y
      have hcu : (traceCutEdge P d v (P.child_lt ⟨u, hu_in⟩ b) hv y).1.val = u_e.val := by
        rw [hcut_v]
      have hreach_v : CanReach P v u_e.val := hcu ▸ ⟨p'⟩
      dsimp only [CL23PreSubspace]
      simp only [u_e.isLt, ↓reduceDIte]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨u, hu_in⟩, b, hreach_u, hreach_v, rfl⟩)
    · have hcut_u : (⟨u, hu_in⟩, b) = (u_e, b_e) := by
        simpa [b, v, hv] using hcut
      have hu_eq : (⟨u, hu_in⟩ : Fin P.numInner) = u_e := congrArg Prod.fst hcut_u
      dsimp only [CL23PreSubspace]
      simp only [u_e.isLt, ↓reduceDIte]
      rw [← hu_eq]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hdot0 : vecZMod (P.nodes ⟨u, hu_in⟩).query ⬝ᵥ vecZMod z = 0 := by
    rw [dotProduct_comm]
    exact hz _ hq_mem
  have hfz : f2Dot (P.nodes ⟨u, hu_in⟩).query z = false :=
    (f2Dot_eq_false_iff_dot _ z).mpr hdot0
  have hfeq : f2Dot (P.nodes ⟨u, hu_in⟩).query (vecXor y z) =
      f2Dot (P.nodes ⟨u, hu_in⟩).query y := by
    rw [f2Dot_xor_right, hfz, Bool.xor_false]
  simp only [hfeq]
  by_cases hv : d < subspaceDim (PostSubspace P (P.child ⟨u, hu_in⟩
      (f2Dot (P.nodes ⟨u, hu_in⟩).query y)))
  · simp only [hv, ↓reduceDIte] at hcut ⊢
    have hgt : u < v := P.child_gt ⟨u, hu_in⟩ b
    have hlt : v < P.size := P.child_lt ⟨u, hu_in⟩ b
    exact traceCutEdge_xor_orth P d v hlt hv y z u_e b_e hcut
      (hreach_u.trans (.step hu_in b rfl)) hz
  · simp only [hv, ↓reduceDIte] at hcut ⊢
    exact hcut
termination_by P.size - u
decreasing_by
  have hgt : u < P.child ⟨u, hu_in⟩ (f2Dot (P.nodes ⟨u, hu_in⟩).query y) :=
    P.child_gt ⟨u, hu_in⟩ _
  have hlt : P.child ⟨u, hu_in⟩ (f2Dot (P.nodes ⟨u, hu_in⟩).query y) < P.size :=
    P.child_lt ⟨u, hu_in⟩ _
  omega

/-- Canonical edge-cut map `cl23EdgeCut P d : Assignment n → Option (Fin P.numInner × Bool)`
from `CL23 Lemma 30`: returns `none` when `dim(Post(0)) ≤ d` (covering constant/shallow BPs),
and otherwise returns the unique first edge `(u →_b v)` along `x`'s path whose target satisfies
`dim(Post(v)) ≤ d`. -/
noncomputable def cl23EdgeCut {n : Nat} (P : LinearBP n) (d : Nat) (x : Assignment n) :
    Option (Fin P.numInner × Bool) :=
  if h : d < subspaceDim (PostSubspace P 0) then
    some (traceCutEdge P d 0 P.nonempty h x)
  else none

private theorem pre_dim_le_sub_of_edgeRO {n d : Nat} {P : LinearBP n}
    (hRO : IsCL23EdgeReadOnce P) {u : Fin P.numInner} (hu : CanReach P 0 u.val)
    (hdim : d < subspaceDim (PostSubspace P u.val)) :
    subspaceDim (CL23PreSubspace P u.val) ≤ n - d := by
  have hinf := cl23_edgeRO_node_inf_dim_le_one hRO u hu
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (CL23PreSubspace P u.val) (PostSubspace P u.val)
  have hsup : subspaceDim (CL23PreSubspace P u.val ⊔ PostSubspace P u.val) ≤ n :=
    subspaceDim_le_n _
  dsimp only [subspaceDim] at hdim hinf hsup ⊢
  omega

/-- Uniform distribution supported on a nonempty finite set `S : Finset α`. -/
noncomputable def unifFinsetDist {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : NZDist α where
  p x := if x ∈ S then (S.card : ℚ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun x : α => x ∈ S) = S := by ext x; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    have hc : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.card_pos)
    exact mul_inv_cancel₀ hc

private theorem unifFinsetDist_apply {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (x : α) :
    (unifFinsetDist S hS).p x = if x ∈ S then (S.card : ℚ)⁻¹ else 0 := rfl

private theorem unifFinsetDist_hasMaxProb {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    HasMaxProb (unifFinsetDist S hS) (S.card : ℚ)⁻¹ := fun x => by
  dsimp only [unifFinsetDist]
  split_ifs
  · exact le_rfl
  · positivity

private theorem evalAt_congr_aux {n : Nat} (P : LinearBP n) {v₁ v₂ : Nat}
    (hv₁ : v₁ < P.size) (hv₂ : v₂ < P.size) (heq : v₁ = v₂) (x : Assignment n) :
    P.evalAt v₁ hv₁ x = P.evalAt v₂ hv₂ x := by
  subst heq; rfl

private theorem cl23_edgeCut_eval {n : Nat} (P : LinearBP n) (d : Nat) (x : Assignment n) :
    match cl23EdgeCut P d x with
    | none => P.eval x = P.evalAt 0 P.nonempty x
    | some eb => P.eval x = P.evalAt (P.child eb.1 eb.2) (P.child_lt eb.1 eb.2) x := by
  dsimp only [cl23EdgeCut]
  split_ifs with h
  · obtain ⟨p, hp, hdot, _, _⟩ := traceCutEdge_spec P d 0 P.nonempty h x
    dsimp only
    let eb := traceCutEdge P d 0 P.nonempty h x
    change P.eval x = P.evalAt (P.child eb.1 eb.2) (P.child_lt eb.1 eb.2) x
    dsimp only [LinearBP.eval]
    rw [evalAt_of_bpPath_accepts p x hp, P.evalAt_inner eb.1.isLt x]
    have heq : P.child ⟨eb.1.val, eb.1.isLt⟩ (f2Dot (P.nodes ⟨eb.1.val, eb.1.isLt⟩).query x) =
        P.child eb.1 eb.2 := by
      exact congrArg (P.child eb.1) hdot
    exact evalAt_congr_aux P _ _ heq x
  · rfl

/-- **Edge-Cut Sum Decomposition (`CL23 Lemma 30` with `max 1 (2 * P.numInner)` Root Guard):**
Let `X ~ unifDist (Assignment n)`, `P : LinearBP n` satisfy `IsCL23EdgeReadOnce P`, and `d ≤ n`.
Then there exist an edge-cut map `E : Assignment n → Option (Fin P.numInner × Bool)`, a support
set `suppE` of cardinality `1 ≤ suppE.card ≤ max 1 (2 * P.numInner) ≤ 2 * P.size`, maps `A, B`,
subspaces `VA, VB`, and a deterministic function `g` such that for the induced distribution
`J := mapDist (fun x => ((A x, B x), E x)) X`:
1. `∀ x, vecXor (A x) (B x) = x` and `∀ x, g (E x) (B x) = P.eval x`.
2. For every `e` with `0 < (marginalSnd J).p e`, `VA e` and `VB e` are complementary linear
   subspaces of dimensions `n - d` and `d` (`VA e ⊓ VB e = ⊥`, `subspaceDim (VA e) = n - d`,
   `subspaceDim (VB e) = d`), and `condSndFiber J e he = prodDist (Xe e) (Ye e)`, where `Ye e`
   is uniform over `VB e` (`HasMinEntropy (Ye e) d`) and `Supp(Xe e) ⊆ VA e`. -/
theorem cl23_lemma30_edge_cut {n d : Nat} (P : LinearBP n)
    (hRO : IsCL23EdgeReadOnce P) (hd : d ≤ n) :
    let E : Assignment n → Option (Fin P.numInner × Bool) := cl23EdgeCut P d
    ∃ (suppE : Finset (Option (Fin P.numInner × Bool)))
      (A B : Assignment n → Assignment n)
      (g : Option (Fin P.numInner × Bool) → Assignment n → Bool)
      (VA VB : Option (Fin P.numInner × Bool) → LinearSubspace n)
      (Xe : Option (Fin P.numInner × Bool) → NZDist (Assignment n))
      (Ye : Option (Fin P.numInner × Bool) → NZDist (Assignment n)),
      1 ≤ suppE.card ∧ suppE.card ≤ max 1 (2 * P.numInner) ∧ suppE.card ≤ 2 * P.size ∧
      (∀ x : Assignment n, E x ∈ suppE) ∧
      (∀ x : Assignment n, vecXor (A x) (B x) = x) ∧
      (∀ x : Assignment n, g (E x) (B x) = P.eval x) ∧
      (let J := mapDist (fun x => ((A x, B x), E x)) (unifDist (Assignment n))
       ∀ (e : Option (Fin P.numInner × Bool)) (he : 0 < (marginalSnd J).p e),
         subspaceDim (VA e) = n - d ∧
         subspaceDim (VB e) = d ∧
         VA e ⊓ VB e = ⊥ ∧
         (∀ a : Assignment n, vecZMod a ∉ VA e → (Xe e).p a = 0) ∧
         (∀ b : Assignment n, vecZMod b ∉ VB e → (Ye e).p b = 0) ∧
         HasMinEntropy (Ye e) d ∧
         HasMaxProb (Ye e) ((2 : ℚ) ^ d)⁻¹ ∧
         condSndFiber J e he = prodDist (Xe e) (Ye e)) := by
  classical
  let E : Assignment n → Option (Fin P.numInner × Bool) := cl23EdgeCut P d
  let suppE : Finset (Option (Fin P.numInner × Bool)) :=
    if d < subspaceDim (PostSubspace P 0) then Finset.univ.image some else {none}
  have hE_mem : ∀ x : Assignment n, E x ∈ suppE := fun x => by
    dsimp only [E, cl23EdgeCut, suppE]
    split_ifs with h
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_singleton.mpr rfl
  have hsupp_pos : 1 ≤ suppE.card := by
    dsimp only [suppE]
    split_ifs with h
    · have h0_in : 0 < P.numInner := by
        by_contra hnot
        rw [postSubspace_sink P (Nat.le_of_not_lt hnot), subspaceDim_bot] at h
        omega
      let eb0 : Fin P.numInner × Bool := (⟨0, h0_in⟩, false)
      exact Finset.card_pos.mpr ⟨some eb0, Finset.mem_image_of_mem _ (Finset.mem_univ eb0)⟩
    · simp
  have hsupp_ub : suppE.card ≤ max 1 (2 * P.numInner) := by
    dsimp only [suppE]
    split_ifs with h
    · calc (Finset.univ.image (some : Fin P.numInner × Bool → _)).card
          ≤ (Finset.univ : Finset (Fin P.numInner × Bool)).card := Finset.card_image_le
        _ = 2 * P.numInner := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
            ring
        _ ≤ max 1 (2 * P.numInner) := le_max_right _ _
    · simp [le_max_left]
  have hsupp_size : suppE.card ≤ 2 * P.size := by
    refine hsupp_ub.trans ?_
    have hps := P.nonempty
    dsimp only [LinearBP.size] at hps ⊢
    omega
  have hex_compl : ∀ (e : Option (Fin P.numInner × Bool)), (∃ x : Assignment n, E x = e) →
      ∃ Pre' Post' : LinearSubspace n,
        (match e with
         | none => ⊥
         | some (u, _) => CL23PreSubspace P u.val) ≤ Pre' ∧
        (match e with
         | none => PostSubspace P 0
         | some (u, b) => PostSubspace P (P.child u b)) ≤ Post' ∧
        Pre' ⊓ Post' = ⊥ ∧ Pre' ⊔ Post' = ⊤ ∧
        subspaceDim Pre' = n - d ∧ subspaceDim Post' = d := by
    intro e hex
    rcases hex with ⟨x, hx⟩
    cases e with
    | none =>
        have hnot : ¬ d < subspaceDim (PostSubspace P 0) := by
          dsimp only [E, cl23EdgeCut] at hx
          split_ifs at hx with h
          exact h
        have hdim0 : subspaceDim (PostSubspace P 0) ≤ d := Nat.le_of_not_lt hnot
        exact compl_subspaces_extend_of_disjoint hd ⊥ (PostSubspace P 0)
          (bot_inf_eq (PostSubspace P 0)) (by rw [subspaceDim_bot]; exact Nat.zero_le _) hdim0
    | some eb =>
        rcases eb with ⟨u_e, b_e⟩
        have hdim0 : d < subspaceDim (PostSubspace P 0) := by
          dsimp only [E, cl23EdgeCut] at hx
          split_ifs at hx with h
          exact h
        have hcut : traceCutEdge P d 0 P.nonempty hdim0 x = (u_e, b_e) := by
          dsimp only [E, cl23EdgeCut] at hx
          simp only [hdim0, ↓reduceDIte, Option.some.injEq] at hx
          exact hx
        obtain ⟨p, _, _, hdu, hdv⟩ := traceCutEdge_spec P d 0 P.nonempty hdim0 x
        rw [hcut] at p hdu hdv
        have hreach_u : CanReach P 0 u_e.val := ⟨p⟩
        have hpre_le : subspaceDim (CL23PreSubspace P u_e.val) ≤ n - d :=
          pre_dim_le_sub_of_edgeRO hRO hreach_u hdu
        have hdisj : CL23PreSubspace P u_e.val ⊓ PostSubspace P (P.child u_e b_e) = ⊥ :=
          hRO.1 u_e b_e hreach_u
        exact compl_subspaces_extend_of_disjoint hd _ _ hdisj hpre_le hdv
  let getCompl (e : Option (Fin P.numInner × Bool)) :
      { p : LinearSubspace n × LinearSubspace n //
        ((∃ x : Assignment n, E x = e) →
          (match e with | none => ⊥ | some (u, _) => CL23PreSubspace P u.val) ≤ p.1 ∧
          (match e with
           | none => PostSubspace P 0
           | some (u, b) => PostSubspace P (P.child u b)) ≤ p.2 ∧
          p.1 ⊓ p.2 = ⊥ ∧ p.1 ⊔ p.2 = ⊤ ∧
          subspaceDim p.1 = n - d ∧ subspaceDim p.2 = d) } :=
    if h : ∃ x : Assignment n, E x = e then
      ⟨(Classical.choose (hex_compl e h), Classical.choose (Classical.choose_spec (hex_compl e h))),
        fun _ => Classical.choose_spec (Classical.choose_spec (hex_compl e h))⟩
    else ⟨(⊥, ⊤), fun hc => False.elim (h hc)⟩
  let VA : Option (Fin P.numInner × Bool) → LinearSubspace n := fun e => orthComp (getCompl e).1.2
  let VB : Option (Fin P.numInner × Bool) → LinearSubspace n := fun e => orthComp (getCompl e).1.1
  have hbij : ∀ (e : Option (Fin P.numInner × Bool)) (he : ∃ x : Assignment n, E x = e),
      Function.Bijective
        (fun p : Assignment (subspaceDim (VA e)) × Assignment (subspaceDim (VB e)) =>
          vecXor (subspaceEmbed (VA e) p.1) (subspaceEmbed (VB e) p.2)) := by
    intro e he
    have hc := (getCompl e).2 he
    exact compl_pack_bijective hd hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
  let splitEquiv (e : Option (Fin P.numInner × Bool)) (he : ∃ x : Assignment n, E x = e) :
      (Assignment (subspaceDim (VA e)) × Assignment (subspaceDim (VB e))) ≃ Assignment n :=
    Equiv.ofBijective _ (hbij e he)
  let Ae : Option (Fin P.numInner × Bool) → Assignment n → Assignment n := fun e x =>
    if h : ∃ x₀ : Assignment n, E x₀ = e then
      subspaceEmbed (VA e) ((splitEquiv e h).symm x).1
    else x
  let Be : Option (Fin P.numInner × Bool) → Assignment n → Assignment n := fun e x =>
    if h : ∃ x₀ : Assignment n, E x₀ = e then
      subspaceEmbed (VB e) ((splitEquiv e h).symm x).2
    else vecZero n
  let A : Assignment n → Assignment n := fun x => Ae (E x) x
  let B : Assignment n → Assignment n := fun x => Be (E x) x
  let g : Option (Fin P.numInner × Bool) → Assignment n → Bool := fun e b =>
    match e with
    | none => P.eval b
    | some (u, br) => P.evalAt (P.child u br) (P.child_lt u br) b
  have hAe_mem : ∀ e (he : ∃ x₀, E x₀ = e) x, vecZMod (Ae e x) ∈ VA e := by
    intro e he x
    dsimp only [Ae]; simp only [he, ↓reduceDIte]
    exact vecZMod_subspaceEmbed_mem (VA e) _
  have hBe_mem : ∀ e (he : ∃ x₀, E x₀ = e) x, vecZMod (Be e x) ∈ VB e := by
    intro e he x
    dsimp only [Be]; simp only [he, ↓reduceDIte]
    exact vecZMod_subspaceEmbed_mem (VB e) _
  have hAeBe_sum : ∀ e (he : ∃ x₀, E x₀ = e) x, vecXor (Ae e x) (Be e x) = x := by
    intro e he x
    dsimp only [Ae, Be]; simp only [he, ↓reduceDIte]
    exact (splitEquiv e he).apply_symm_apply x
  have hAeBe_uniq : ∀ e (he : ∃ x₀, E x₀ = e) a b,
      vecZMod a ∈ VA e → vecZMod b ∈ VB e →
      Ae e (vecXor a b) = a ∧ Be e (vecXor a b) = b := by
    intro e he a b ha hb
    obtain ⟨u, rfl⟩ := (mem_subspace_iff_exists_subspaceEmbed (VA e) a).mp ha
    obtain ⟨v, rfl⟩ := (mem_subspace_iff_exists_subspaceEmbed (VB e) b).mp hb
    have hinv :
        (splitEquiv e he).symm (vecXor (subspaceEmbed (VA e) u) (subspaceEmbed (VB e) v)) =
          (u, v) :=
      (splitEquiv e he).left_inv (u, v)
    dsimp only [Ae, Be]
    simp only [he, ↓reduceDIte]
    rw [hinv]
    exact ⟨rfl, rfl⟩
  have hE_xor_B : ∀ e (he : ∃ x₀, E x₀ = e) y b, vecZMod b ∈ VB e →
      (E (vecXor y b) = e ↔ E y = e) := by
    intro e he y b hb
    have hb_pre : ∀ (u : Fin P.numInner) (br : Bool), e = some (u, br) →
        vecZMod b ∈ orthComp (CL23PreSubspace P u.val) := by
      intro u br hsome
      subst hsome
      have hc := (getCompl (some (u, br))).2 he
      intro w hw
      exact hb w (hc.1 hw)
    have hfwd : ∀ y' : Assignment n, E y' = e → E (vecXor y' b) = e := by
      intro y' hy'
      cases heq : e with
      | none =>
          rw [heq] at hy'
          dsimp only [E, cl23EdgeCut] at hy' ⊢
          split_ifs at hy' ⊢ with h0
          rfl
      | some eb =>
          rcases eb with ⟨u_e, b_e⟩
          rw [heq] at hy'
          dsimp only [E, cl23EdgeCut] at hy' ⊢
          split_ifs at hy' ⊢ with h0
          simp only [Option.some.injEq] at hy' ⊢
          exact traceCutEdge_xor_orth P d 0 P.nonempty h0 y' b u_e b_e hy'
            (.refl P P.nonempty) (hb_pre u_e b_e heq)
    constructor
    · intro hyb
      have hy := hfwd (vecXor y b) hyb
      simpa [vecXor_assoc, vecXor_self, vecXor_zero_right] using hy
    · intro hy
      exact hfwd y hy
  have hX_eq : ∀ x : Assignment n, vecXor (A x) (B x) = x := fun x =>
    hAeBe_sum (E x) ⟨x, rfl⟩ x
  have hg_eq : ∀ x : Assignment n, g (E x) (B x) = P.eval x := by
    intro x
    have he : ∃ x₀, E x₀ = E x := ⟨x, rfl⟩
    have ha_mem : vecZMod (A x) ∈ VA (E x) := hAe_mem (E x) he x
    have hsum := hX_eq x
    have hc := (getCompl (E x)).2 he
    cases he_val : E x with
    | none =>
        have ha_post : vecZMod (A x) ∈ orthComp (EffPostSubspace P 0) := by
          rw [he_val] at hc ha_mem
          intro w hw
          exact ha_mem w (hc.2.1 (effPostSubspace_le_postSubspace P 0 hw))
        dsimp only [g, B]
        rw [he_val]
        have hinv := effEval_invariant_of_orthComp_effPost P 0 P.nonempty ha_post (Be none x)
        have hsum' : vecXor (Be none x) (A x) = x := by
          rw [vecXor_comm]; simpa [B, he_val] using hsum
        dsimp only [LinearBP.eval]
        rw [hsum'] at hinv
        exact hinv.symm
    | some eb =>
        rcases eb with ⟨u_e, b_e⟩
        have ha_post : vecZMod (A x) ∈ orthComp (EffPostSubspace P (P.child u_e b_e)) := by
          rw [he_val] at hc ha_mem
          intro w hw
          exact ha_mem w (hc.2.1 (effPostSubspace_le_postSubspace P (P.child u_e b_e) hw))
        dsimp only [g, B]
        rw [he_val]
        have hinv := effEval_invariant_of_orthComp_effPost P (P.child u_e b_e)
          (P.child_lt u_e b_e) ha_post (Be (some (u_e, b_e)) x)
        have hsum' : vecXor (Be (some (u_e, b_e)) x) (A x) = x := by
          rw [vecXor_comm]; simpa [B, he_val] using hsum
        rw [hsum'] at hinv
        have hcut_ev := cl23_edgeCut_eval P d x
        change (match E x with
          | none => P.eval x = P.evalAt 0 P.nonempty x
          | some eb => P.eval x = P.evalAt (P.child eb.1 eb.2) (P.child_lt eb.1 eb.2) x) at hcut_ev
        rw [he_val] at hcut_ev
        rw [hcut_ev]
        exact hinv.symm
  let J := mapDist (fun x => ((A x, B x), E x)) (unifDist (Assignment n))
  let S_e (e : Option (Fin P.numInner × Bool)) : Finset (Assignment n) :=
    Finset.univ.filter fun a => vecZMod a ∈ VA e ∧ E a = e
  let VB_set (e : Option (Fin P.numInner × Bool)) : Finset (Assignment n) :=
    Finset.univ.filter fun b => vecZMod b ∈ VB e
  have hVB_ne : ∀ e, (VB_set e).Nonempty := fun e =>
    ⟨vecZero n, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [vecZMod_zero]; exact (VB e).zero_mem⟩⟩
  have hVB_card : ∀ e (he : ∃ x₀, E x₀ = e), (VB_set e).card = 2 ^ d := by
    intro e he
    have hc := (getCompl e).2 he
    have hdimVB : subspaceDim (VB e) = d := by
      have h := subspaceDim_add_orthComp (getCompl e).1.1
      dsimp only [VB]
      rw [hc.2.2.2.2.1] at h
      omega
    have himg : VB_set e = Finset.univ.image (subspaceEmbed (VB e)) := by
      ext b
      simp only [VB_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        mem_subspace_iff_exists_subspaceEmbed, eq_comm]
    rw [himg, Finset.card_image_of_injective _ (subspaceEmbed_injective (VB e)),
      Finset.card_univ, card_assignment, hdimVB]
  have hSe_ne : ∀ e, 0 < (marginalSnd J).p e → (S_e e).Nonempty := by
    intro e he
    have hex_x : ∃ x : Assignment n, E x = e := by
      by_contra hnone
      push Not at hnone
      have hm0 : (marginalSnd J).p e = 0 := by
        rw [marginalSnd_apply]
        refine Finset.sum_eq_zero fun ab _ => ?_
        dsimp only [J, mapDist]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : ((A x, B x), E x) ≠ (ab, e) := fun h => hnone x (congrArg Prod.snd h)
        simp [hne]
      linarith
    rcases hex_x with ⟨x₀, hx₀⟩
    have hA_va : vecZMod (A x₀) ∈ VA e := by
      rw [← hx₀]
      exact hAe_mem (E x₀) ⟨x₀, rfl⟩ x₀
    have hB_vb : vecZMod (B x₀) ∈ VB e := by
      rw [← hx₀]
      exact hBe_mem (E x₀) ⟨x₀, rfl⟩ x₀
    have hA_E : E (A x₀) = e := by
      have hxb : vecXor (A x₀) (B x₀) = x₀ := hX_eq x₀
      have hEx : E (vecXor (A x₀) (B x₀)) = e := by rw [hxb, hx₀]
      exact (hE_xor_B e ⟨x₀, hx₀⟩ (A x₀) (B x₀) hB_vb).mp hEx
    exact ⟨A x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_va, hA_E⟩⟩
  let Xe : Option (Fin P.numInner × Bool) → NZDist (Assignment n) := fun e =>
    if hs : (S_e e).Nonempty then unifFinsetDist (S_e e) hs else unifDist (Assignment n)
  let Ye : Option (Fin P.numInner × Bool) → NZDist (Assignment n) := fun e =>
    unifFinsetDist (VB_set e) (hVB_ne e)
  refine ⟨suppE, A, B, g, VA, VB, Xe, Ye, hsupp_pos, hsupp_ub, hsupp_size,
    hE_mem, hX_eq, hg_eq, ?_⟩
  dsimp only
  intro e he
  have hex_x : ∃ x : Assignment n, E x = e := by
    by_contra hnone
    push Not at hnone
    have hm0 : (marginalSnd J).p e = 0 := by
      rw [marginalSnd_apply]
      refine Finset.sum_eq_zero fun ab _ => ?_
      dsimp only [J, mapDist]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ((A x, B x), E x) ≠ (ab, e) := fun h => hnone x (congrArg Prod.snd h)
      simp [hne]
    linarith
  have hc := (getCompl e).2 hex_x
  have hdimVA : subspaceDim (VA e) = n - d := by
    have h := subspaceDim_add_orthComp (getCompl e).1.2
    dsimp only [VA]
    rw [hc.2.2.2.2.2] at h
    omega
  have hdimVB : subspaceDim (VB e) = d := by
    have h := subspaceDim_add_orthComp (getCompl e).1.1
    dsimp only [VB]
    rw [hc.2.2.2.2.1] at h
    omega
  have hdisj : VA e ⊓ VB e = ⊥ := orthComp_disj_of_compl hc.2.2.2.1
  have hs_ne : (S_e e).Nonempty := hSe_ne e he
  have hXe_supp : ∀ a : Assignment n, vecZMod a ∉ VA e → (Xe e).p a = 0 := by
    intro a ha
    dsimp only [Xe]; simp only [hs_ne, ↓reduceDIte, unifFinsetDist_apply]
    have hnot : a ∉ S_e e := fun hm => ha (Finset.mem_filter.mp hm).2.1
    simp [hnot]
  have hYe_supp : ∀ b : Assignment n, vecZMod b ∉ VB e → (Ye e).p b = 0 := by
    intro b hb
    dsimp only [Ye, unifFinsetDist_apply]
    have hnot : b ∉ VB_set e := fun hm => hb (Finset.mem_filter.mp hm).2
    simp [hnot]
  have hYe_max : HasMaxProb (Ye e) ((2 : ℚ) ^ d)⁻¹ := by
    have h1 := unifFinsetDist_hasMaxProb (VB_set e) (hVB_ne e)
    rw [hVB_card e hex_x] at h1
    push_cast at h1
    exact h1
  have hYe_min : HasMinEntropy (Ye e) d := by
    intro b
    have h1 := hYe_max b
    rwa [inv_eq_one_div] at h1
  refine ⟨hdimVA, hdimVB, hdisj, hXe_supp, hYe_supp, hYe_min, hYe_max, ?_⟩
  have hJ_val : ∀ a b : Assignment n, J.p ((a, b), e) =
      if a ∈ S_e e ∧ b ∈ VB_set e then ((2 : ℚ) ^ n)⁻¹ else 0 := by
    intro a b
    dsimp only [J, mapDist]
    by_cases hab : a ∈ S_e e ∧ b ∈ VB_set e
    · simp only [hab, ↓reduceIte]
      have ha_va : vecZMod a ∈ VA e := (Finset.mem_filter.mp hab.1).2.1
      have ha_E : E a = e := (Finset.mem_filter.mp hab.1).2.2
      have hb_vb : vecZMod b ∈ VB e := (Finset.mem_filter.mp hab.2).2
      have hx_ab : vecXor a b ∈ (Finset.univ : Finset (Assignment n)) := Finset.mem_univ _
      rw [Finset.sum_eq_single (vecXor a b)]
      · have hEab : E (vecXor a b) = e := (hE_xor_B e hex_x a b hb_vb).mpr ha_E
        obtain ⟨hAa, hBb⟩ := hAeBe_uniq e hex_x a b ha_va hb_vb
        have hA' : A (vecXor a b) = a := by dsimp only [A]; rw [hEab, hAa]
        have hB' : B (vecXor a b) = b := by dsimp only [B]; rw [hEab, hBb]
        simp only [hEab, hA', hB', ↓reduceIte, unifDist_apply, card_assignment]
        push_cast; rfl
      · intro x _ hne
        have hne_eq : ((A x, B x), E x) ≠ ((a, b), e) := by
          intro h
          have he1 : A x = a := congrArg (fun z => z.1.1) h
          have he2 : B x = b := congrArg (fun z => z.1.2) h
          apply hne
          rw [← hX_eq x, he1, he2]
        simp [hne_eq]
      · intro hmiss; exact absurd hx_ab hmiss
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases heq : ((A x, B x), E x) = ((a, b), e)
      · exfalso; apply hab
        have he1 : A x = a := congrArg (fun z => z.1.1) heq
        have he2 : B x = b := congrArg (fun z => z.1.2) heq
        have he3 : E x = e := congrArg Prod.snd heq
        have ha_va : vecZMod a ∈ VA e := by
          rw [← he1]; dsimp only [A]; rw [he3]; exact hAe_mem e hex_x x
        have hb_vb : vecZMod b ∈ VB e := by
          rw [← he2]; dsimp only [B]; rw [he3]; exact hBe_mem e hex_x x
        have ha_E : E a = e := by
          rw [← he1]; dsimp only [A]; rw [he3]
          refine (hE_xor_B e hex_x (Ae e x) (Be e x) ?_).mp ?_
          · exact hBe_mem e hex_x x
          · rw [hAeBe_sum e hex_x x]; exact he3
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_va, ha_E⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_vb⟩⟩
      · simp [heq]
  have hm_val : (marginalSnd J).p e =
      ((S_e e).card : ℚ) * ((VB_set e).card : ℚ) * ((2 : ℚ) ^ n)⁻¹ := by
    rw [marginalSnd_apply, Fintype.sum_prod_type]
    have hrew : ∀ a : Assignment n, (∑ b : Assignment n, J.p ((a, b), e)) =
        if a ∈ S_e e then ((VB_set e).card : ℚ) * ((2 : ℚ) ^ n)⁻¹ else 0 := by
      intro a
      simp_rw [hJ_val]
      by_cases ha : a ∈ S_e e
      · simp only [ha, true_and, ↓reduceIte, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun b => b ∈ VB_set e) = VB_set e := by ext; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      · simp [ha]
    simp_rw [hrew, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun a => a ∈ S_e e) = S_e e := by ext; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    ring
  ext ⟨a, b⟩
  change J.p ((a, b), e) / (marginalSnd J).p e = (prodDist (Xe e) (Ye e)).p (a, b)
  dsimp only [prodDist, Xe, Ye]
  simp only [hs_ne, ↓reduceDIte, unifFinsetDist_apply, hJ_val, hm_val]
  have hScard_ne : ((S_e e).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_ne.card_pos)
  have hVB_pos : 0 < (VB_set e).card := (hVB_ne e).card_pos
  have hVBcard_ne : ((VB_set e).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hVB_pos)
  have h2n_ne : ((2 : ℚ) ^ n) ≠ 0 := by positivity
  by_cases ha : a ∈ S_e e <;> by_cases hb : b ∈ VB_set e <;> simp [ha, hb]
  field_simp [hScard_ne, hVBcard_ne, h2n_ne]

end EdgeCutLemma30

/-! ## Section 2: Almost-Affine Sumset & Sumset Lower Bounds (`CL23 Theorems 11 & 8`) -/

section SumsetLowerBounds

private theorem probEvent_fst_eq_snd_unif {n : Nat} (g : Assignment n → Bool) :
    probEvent (prodDist (unifDist Bool) (mapDist g (unifDist (Assignment n))))
      (fun z => decide (z.1 = z.2)) = (1 / 2 : ℚ) := by
  unfold probEvent
  rw [Fintype.sum_prod_type]
  have hterm : ∀ b1 : Bool,
      (∑ b2 : Bool, if decide (b1 = b2) = true then
        (prodDist (unifDist Bool) (mapDist g (unifDist (Assignment n)))).p (b1, b2) else 0) =
      (1 / 2 : ℚ) * (mapDist g (unifDist (Assignment n))).p b1 := by
    intro b1
    rw [Fintype.sum_bool]
    cases b1 <;> simp [prodDist_apply, unifDist_apply]
  simp_rw [hterm, ← Finset.mul_sum, (mapDist g (unifDist (Assignment n))).sum_one, mul_one]

private theorem probEvent_eq_one_sub_fnDist {n : Nat} (f g : Assignment n → Bool) :
    probEvent (mapDist (fun x => (f x, g x)) (unifDist (Assignment n)))
      (fun z => decide (z.1 = z.2)) = 1 - fnDist f g := by
  rw [probEvent_mapDist]
  unfold probEvent
  have hpart : (∑ x : Assignment n,
        if decide (f x = g x) = true then (unifDist (Assignment n)).p x else 0) +
      (∑ x : Assignment n,
        if decide (f x ≠ g x) = true then (unifDist (Assignment n)).p x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← (unifDist (Assignment n)).sum_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : f x = g x <;> simp [h]
  have hneq : (∑ x : Assignment n,
        if decide (f x ≠ g x) = true then (unifDist (Assignment n)).p x else 0) = fnDist f g := by
    simp only [unifDist_apply, card_assignment, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun x : Assignment n => decide (f x ≠ g x) = true) =
        Finset.univ.filter (fun x : Assignment n => f x ≠ g x) := by
      ext x; simp
    rw [hf]
    unfold fnDist
    push_cast
    rw [div_eq_mul_inv]
  linarith

private theorem abs_half_sub_fnDist_le_tvDist {n : Nat} (f g : Assignment n → Bool) :
    |(1 / 2 : ℚ) - fnDist f g| ≤
      tvDist (mapDist (fun x => (f x, g x)) (unifDist (Assignment n)))
        (prodDist (unifDist Bool) (mapDist g (unifDist (Assignment n)))) := by
  have habs := abs_probEvent_sub_le_tvDist
    (mapDist (fun x => (f x, g x)) (unifDist (Assignment n)))
    (prodDist (unifDist Bool) (mapDist g (unifDist (Assignment n))))
    (fun z => decide (z.1 = z.2))
  rw [probEvent_eq_one_sub_fnDist f g, probEvent_fst_eq_snd_unif g] at habs
  rwa [show (1 - fnDist f g) - (1 / 2 : ℚ) = (1 / 2 : ℚ) - fnDist f g by ring] at habs

private theorem avgCondMaxProb_cut_bound {n d m : Nat}
    (E : Assignment n → Option (Fin m × Bool))
    {suppE : Finset (Option (Fin m × Bool))}
    (hE_mem : ∀ x : Assignment n, E x ∈ suppE)
    (A B : Assignment n → Assignment n)
    (VB : Option (Fin m × Bool) → LinearSubspace n)
    (Xe Ye : Option (Fin m × Bool) → NZDist (Assignment n))
    (hX : ∀ x : Assignment n, vecXor (A x) (B x) = x)
    (hIndep : let J := mapDist (fun x => ((A x, B x), E x)) (unifDist (Assignment n))
      ∀ (e : Option (Fin m × Bool)) (he : 0 < (marginalSnd J).p e),
        subspaceDim (VB e) = d ∧
        (∀ b : Assignment n, vecZMod b ∉ VB e → (Ye e).p b = 0) ∧
        condSndFiber J e he = prodDist (Xe e) (Ye e)) :
    let J := mapDist (fun x => ((A x, B x), E x)) (unifDist (Assignment n))
    avgCondMaxProb (dropMidDist J) ≤ (suppE.card : ℚ) * (2 ^ d : ℚ) / (2 ^ n : ℚ) := by
  classical
  intro J
  let VB_set : Option (Fin m × Bool) → Finset (Assignment n) := fun e =>
    Finset.univ.filter fun b => vecZMod b ∈ VB e
  let S_eff : Option (Fin m × Bool) → Finset (Assignment n) := fun e =>
    if 0 < (marginalSnd J).p e then VB_set e else ∅
  have hJ_le : ∀ ab e, J.p (ab, e) ≤ ((2 : ℚ) ^ n)⁻¹ := by
    intro ⟨a, b⟩ e
    dsimp only [J, mapDist]
    by_cases hsum : E (vecXor a b) = e ∧ A (vecXor a b) = a ∧ B (vecXor a b) = b
    · rw [Finset.sum_eq_single (vecXor a b)]
      · simp only [unifDist_apply, card_assignment]
        split_ifs
        · push_cast; exact le_rfl
        · positivity
      · intro x _ hne
        by_cases heq : ((A x, B x), E x) = ((a, b), e)
        · exfalso; apply hne
          have h1 : A x = a := congrArg (fun z => z.1.1) heq
          have h2 : B x = b := congrArg (fun z => z.1.2) heq
          rw [← hX x, h1, h2]
        · simp [heq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have h0 : (∑ x : Assignment n,
          if ((A x, B x), E x) = ((a, b), e) then (unifDist (Assignment n)).p x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases heq : ((A x, B x), E x) = ((a, b), e)
        · exfalso; apply hsum
          have h1 : A x = a := congrArg (fun z => z.1.1) heq
          have h2 : B x = b := congrArg (fun z => z.1.2) heq
          have h3 : E x = e := congrArg Prod.snd heq
          have hx : vecXor a b = x := by rw [← h1, ← h2, hX x]
          rw [hx]; exact ⟨h3, h1, h2⟩
        · simp [heq]
      rw [h0]; positivity
  have hJ_max : avgCondMaxProb J ≤ (suppE.card : ℚ) * ((2 : ℚ) ^ n)⁻¹ := by
    unfold avgCondMaxProb
    have hzero : ∀ e : Option (Fin m × Bool), e ∉ suppE →
        Finset.univ.sup' Finset.univ_nonempty (fun ab : Assignment n × Assignment n => J.p (ab, e)) =
          0 := by
      intro e he
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro ab _
        dsimp only [J, mapDist]
        refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
        have hne : ((A x, B x), E x) ≠ (ab, e) := fun h => he (by
          have hs := congrArg Prod.snd h
          dsimp only at hs
          rw [← hs]
          exact hE_mem x)
        simp [hne]
      · obtain ⟨ab₀⟩ := (inferInstance : Nonempty (Assignment n × Assignment n))
        exact le_trans (J.nonneg (ab₀, e))
          (Finset.le_sup' (fun ab => J.p (ab, e)) (Finset.mem_univ ab₀))
    have hsub : (∑ e : Option (Fin m × Bool),
          Finset.univ.sup' Finset.univ_nonempty (fun ab => J.p (ab, e))) =
        ∑ e ∈ suppE, Finset.univ.sup' Finset.univ_nonempty (fun ab => J.p (ab, e)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => hzero e he
    rw [hsub]
    calc ∑ e ∈ suppE, Finset.univ.sup' Finset.univ_nonempty (fun ab => J.p (ab, e))
        ≤ ∑ _e ∈ suppE, ((2 : ℚ) ^ n)⁻¹ := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [Finset.sup'_le_iff]; intro ab _; exact hJ_le ab e
      _ = (suppE.card : ℚ) * ((2 : ℚ) ^ n)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSupp_B : ∀ a b e, 0 < J.p ((a, b), e) → b ∈ S_eff e := by
    intro a b e hpos
    have hm_pos : 0 < (marginalSnd J).p e := by
      rw [marginalSnd_apply]
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun ab _ => J.nonneg (ab, e)) (Finset.mem_univ (a, b)))
    obtain ⟨_, hYe_supp, hfib⟩ := hIndep e hm_pos
    have hfib_pos : 0 < (condSndFiber J e hm_pos).p (a, b) := by
      dsimp only [condSndFiber]; exact div_pos hpos hm_pos
    rw [hfib, prodDist_apply] at hfib_pos
    have hYb_pos : 0 < (Ye e).p b := by
      by_contra hnot
      have h0 : (Ye e).p b = 0 := le_antisymm (not_lt.mp hnot) ((Ye e).nonneg b)
      rw [h0, mul_zero] at hfib_pos
      exact lt_irrefl _ hfib_pos
    dsimp only [S_eff]; simp only [hm_pos, ↓reduceIte]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    rw [hYe_supp b hnot] at hYb_pos
    exact lt_irrefl _ hYb_pos
  have hSeff_card : ∀ e, (S_eff e).card ≤ 2 ^ d := by
    intro e
    dsimp only [S_eff]
    by_cases hm_pos : 0 < (marginalSnd J).p e
    · simp only [hm_pos, ↓reduceIte]
      obtain ⟨hdimVB, _, _⟩ := hIndep e hm_pos
      have himg : VB_set e = Finset.univ.image (subspaceEmbed (VB e)) := by
        ext b
        simp only [VB_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          mem_subspace_iff_exists_subspaceEmbed, eq_comm]
      rw [himg, Finset.card_image_of_injective _ (subspaceEmbed_injective (VB e)),
        Finset.card_univ, card_assignment, hdimVB]
    · simp [hm_pos]
  have hchain := cl23_lemma24_dors_chain_rule J S_eff (2 ^ d) hSeff_card hSupp_B
  have hindep_eq := avgCondMaxProb_cond_indep J fun e he => ⟨Xe e, Ye e, (hIndep e he).2.2⟩
  rw [hindep_eq] at hchain
  calc avgCondMaxProb (dropMidDist J)
      ≤ ((2 ^ d : Nat) : ℚ) * avgCondMaxProb J := hchain.1
    _ ≤ (2 ^ d : ℚ) * ((suppE.card : ℚ) * ((2 : ℚ) ^ n)⁻¹) := by
        push_cast
        exact mul_le_mul_of_nonneg_left hJ_max (by positivity)
    _ = (suppE.card : ℚ) * (2 ^ d : ℚ) / (2 ^ n : ℚ) := by ring

private theorem tvDist_unit_drop {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (P Q : NZDist γ) :
    tvDist (mapDist (fun c => (c, ())) P) (mapDist (fun c => (c, ())) Q) = tvDist P Q := by
  unfold tvDist l1Dist
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hP : (mapDist (fun x => (x, ())) P).p (c, ()) = P.p c := by
    dsimp only [mapDist]
    have hrew : ∀ x : γ, (if (x, ()) = (c, ()) then P.p x else 0) = if x = c then P.p x else 0 :=
      fun x => by simp
    simp_rw [hrew, Finset.sum_ite_eq']; simp
  have hQ : (mapDist (fun x => (x, ())) Q).p (c, ()) = Q.p c := by
    dsimp only [mapDist]
    have hrew : ∀ x : γ, (if (x, ()) = (c, ()) then Q.p x else 0) = if x = c then Q.p x else 0 :=
      fun x => by simp
    simp_rw [hrew, Finset.sum_ite_eq']; simp
  simp [hP, hQ]

private theorem inner_leakage_seeded_extractor {n k₂ : Nat} {p₁ ε_sub : ℚ}
    (SumExt' : Assignment n → Bool)
    (hExt : ∀ (A B : NZDist (Assignment n)) (VA VB : LinearSubspace n),
      HasMaxProb A p₁ → HasMinEntropy B k₂ →
      (∀ a : Assignment n, vecZMod a ∉ VA → A.p a = 0) →
      (∀ b : Assignment n, vecZMod b ∉ VB → B.p b = 0) →
      subspaceDim VB ≤ k₂ + 1 → VA ⊓ VB = ⊥ →
      tvDist (mapDist SumExt' (SumsetDist A B)) (unifDist Bool) ≤ ε_sub)
    (VA VB : LinearSubspace n) (hdimVB : subspaceDim VB = k₂ + 1) (hdisj : VA ⊓ VB = ⊥)
    (Ye : NZDist (Assignment n)) (hYe_supp : ∀ b, vecZMod b ∉ VB → Ye.p b = 0)
    (hYe_max : HasMaxProb Ye ((2 : ℚ) ^ (k₂ + 1))⁻¹)
    (g : Assignment n → Bool) :
    IsSeededExtractorOn (fun a b => SumExt' (vecXor a b)) (subspaceFinset VA) Ye g p₁ (3 * ε_sub) := by
  classical
  intro A' hA'_supp hA'_max
  let VA_set := subspaceFinset VA
  have hε0 : 0 ≤ ε_sub := by
    have htv := hExt A' Ye VA VB hA'_max (by
      intro b
      calc Ye.p b ≤ ((2 : ℚ) ^ (k₂ + 1))⁻¹ := hYe_max b
        _ ≤ ((2 : ℚ) ^ k₂)⁻¹ := by
            have hle : (2 : ℚ) ^ k₂ ≤ (2 : ℚ) ^ (k₂ + 1) := by
              rw [pow_succ]; linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ k₂ by positivity]
            simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hle
        _ = 1 / (2 : ℚ) ^ k₂ := by ring)
      (fun a ha => hA'_supp a (fun hm => ha ((mem_subspaceFinset VA a).mp hm)))
      hYe_supp (by omega) hdisj
    exact le_trans (tvDist_nonneg _ _) htv
  let J : NZDist ((Assignment n × Assignment n) × Bool) :=
    mapDist (fun ba : Assignment n × Assignment n => (ba, g ba.1)) (prodDist Ye A')
  let Be_c : Bool → NZDist (Assignment n) := fun c =>
    if hc : 0 < (marginalSnd J).p c then
      { p := fun b => if g b = c then Ye.p b / (marginalSnd J).p c else 0
        nonneg := fun b => by split_ifs; exact div_nonneg (Ye.nonneg b) hc.le; exact le_rfl
        sum_one := by
          have hm_eq : (marginalSnd J).p c = ∑ b : Assignment n, if g b = c then Ye.p b else 0 := by
            rw [marginalSnd_apply, Fintype.sum_prod_type]
            have hrew : ∀ b : Assignment n,
                (∑ a : Assignment n, J.p ((b, a), c)) = if g b = c then Ye.p b else 0 := by
              intro b
              dsimp only [J, mapDist]
              rw [Finset.sum_comm, Fintype.sum_prod_type]
              have h1 : ∀ b' : Assignment n,
                  (∑ a' : Assignment n, ∑ a : Assignment n,
                    if ((b', a'), g b') = ((b, a), c) then (prodDist Ye A').p (b', a') else 0) =
                  if b' = b ∧ g b' = c then Ye.p b' else 0 := by
                intro b'
                by_cases hbb : b' = b
                · subst hbb
                  by_cases hgb : g b' = c
                  · simp only [hgb, and_self, ↓reduceIte]
                    have ha' : ∀ a' : Assignment n, (∑ a : Assignment n,
                        if ((b', a'), c) = ((b', a), c) then (prodDist Ye A').p (b', a') else 0) =
                        Ye.p b' * A'.p a' := fun a' => by
                      have hr : ∀ a : Assignment n,
                          (if ((b', a'), c) = ((b', a), c) then (prodDist Ye A').p (b', a') else 0) =
                          if a = a' then Ye.p b' * A'.p a' else 0 := fun a => by
                        by_cases haa : a = a'
                        · subst haa; simp [prodDist_apply]
                        · have hne : ((b', a'), c) ≠ ((b', a), c) := fun h =>
                            haa (congrArg (fun z => z.1.2) h).symm
                          simp [hne, haa]
                      rw [Finset.sum_congr rfl fun a _ => hr a, Finset.sum_ite_eq']
                      simp
                    refine Eq.trans (Finset.sum_congr rfl fun a' _ => ha' a') ?_
                    rw [← Finset.mul_sum, A'.sum_one, mul_one]
                  · simp only [hgb, and_false, ↓reduceIte]
                    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a _ => ?_
                    have hne : ((b', a'), g b') ≠ ((b', a), c) := fun h =>
                      hgb (congrArg Prod.snd h)
                    simp [hne]
                · simp only [hbb, false_and, ↓reduceIte]
                  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a _ => ?_
                  have hne : ((b', a'), g b') ≠ ((b, a), c) := fun h =>
                    hbb (congrArg (fun z => z.1.1) h)
                  simp [hne]
              refine Eq.trans (Finset.sum_congr rfl fun b' _ => h1 b') ?_
              by_cases hgb : g b = c
              · have h2 : ∀ b' : Assignment n,
                    (if b' = b ∧ g b' = c then Ye.p b' else 0) =
                    if b' = b then Ye.p b else 0 := fun b' => by
                  by_cases hbb : b' = b
                  · subst hbb; simp [hgb]
                  · simp [hbb]
                rw [Finset.sum_congr rfl fun b' _ => h2 b', Finset.sum_ite_eq']
                simp [hgb]
              · have h2 : ∀ b' : Assignment n,
                    (if b' = b ∧ g b' = c then Ye.p b' else 0) = 0 := fun b' => by
                  by_cases hbb : b' = b
                  · subst hbb; simp [hgb]
                  · simp [hbb]
                rw [Finset.sum_congr rfl fun b' _ => h2 b', Finset.sum_const_zero, ite_eq_right]
                intro hcontra; exact False.elim (hgb hcontra)
            rw [Finset.sum_congr rfl fun b _ => hrew b]
          have hdiv : ∀ x : Assignment n,
              (if g x = c then Ye.p x / (marginalSnd J).p c else 0) =
              (if g x = c then Ye.p x else 0) / (marginalSnd J).p c := fun x => by
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun x _ => hdiv x, ← Finset.sum_div, ← hm_eq,
            div_self (ne_of_gt hc)] }
    else Ye
  have hm_eq : ∀ c : Bool, (marginalSnd J).p c = ∑ b : Assignment n, if g b = c then Ye.p b else 0 := by
    intro c
    rw [marginalSnd_apply, Fintype.sum_prod_type]
    have hrew : ∀ b : Assignment n,
        (∑ a : Assignment n, J.p ((b, a), c)) = if g b = c then Ye.p b else 0 := by
      intro b
      dsimp only [J, mapDist]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      have h1 : ∀ b' : Assignment n,
          (∑ a' : Assignment n, ∑ a : Assignment n,
            if ((b', a'), g b') = ((b, a), c) then (prodDist Ye A').p (b', a') else 0) =
            if b' = b ∧ g b' = c then Ye.p b' else 0 := by
        intro b'
        by_cases hbb : b' = b
        · subst hbb
          by_cases hgb : g b' = c
          · simp only [hgb, and_self, ↓reduceIte]
            have ha' : ∀ a' : Assignment n, (∑ a : Assignment n,
                if ((b', a'), c) = ((b', a), c) then (prodDist Ye A').p (b', a') else 0) =
                Ye.p b' * A'.p a' := fun a' => by
              have hr : ∀ a : Assignment n, (if ((b', a'), c) = ((b', a), c) then
                  (prodDist Ye A').p (b', a') else 0) = if a = a' then Ye.p b' * A'.p a' else 0 := fun a => by
                by_cases haa : a = a'
                · subst haa; simp [prodDist_apply]
                · have hne : ((b', a'), c) ≠ ((b', a), c) := fun h =>
                    haa (congrArg (fun z => z.1.2) h).symm
                  simp [hne, haa]
              rw [Finset.sum_congr rfl fun a _ => hr a, Finset.sum_ite_eq']
              simp
            refine Eq.trans (Finset.sum_congr rfl fun a' _ => ha' a') ?_
            rw [← Finset.mul_sum, A'.sum_one, mul_one]
          · simp only [hgb, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a _ => ?_
            have hne : ((b', a'), g b') ≠ ((b', a), c) := fun h => hgb (congrArg Prod.snd h)
            simp [hne]
        · simp only [hbb, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun a _ => ?_
          have hne : ((b', a'), g b') ≠ ((b, a), c) := fun h => hbb (congrArg (fun z => z.1.1) h)
          simp [hne]
      refine Eq.trans (Finset.sum_congr rfl fun b' _ => h1 b') ?_
      by_cases hgb : g b = c
      · have h2 : ∀ b' : Assignment n, (if b' = b ∧ g b' = c then Ye.p b' else 0) =
            if b' = b then Ye.p b else 0 := fun b' => by
          by_cases hbb : b' = b
          · subst hbb; simp [hgb]
          · simp [hbb]
        rw [Finset.sum_congr rfl fun b' _ => h2 b', Finset.sum_ite_eq']
        simp [hgb]
      · have h2 : ∀ b' : Assignment n, (if b' = b ∧ g b' = c then Ye.p b' else 0) = 0 := fun b' => by
          by_cases hbb : b' = b
          · subst hbb; simp [hgb]
          · simp [hbb]
        rw [Finset.sum_congr rfl fun b' _ => h2 b', Finset.sum_const_zero, ite_eq_right]
        intro hcontra; exact False.elim (hgb hcontra)
    exact Finset.sum_congr rfl fun b _ => hrew b
  have hJ_val : ∀ b a : Assignment n, ∀ c : Bool,
      J.p ((b, a), c) = if g b = c then Ye.p b * A'.p a else 0 := by
    intro b a c
    dsimp only [J, mapDist]
    by_cases hgb : g b = c
    · simp only [hgb, ↓reduceIte]
      rw [Finset.sum_eq_single (b, a)]
      · simp [hgb, prodDist_apply]
      · intro ba _ hne
        have hne' : (ba, g ba.1) ≠ ((b, a), c) := fun h => hne (congrArg Prod.fst h)
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hgb, ↓reduceIte]
      refine Finset.sum_eq_zero fun ba _ => ?_
      by_cases heq : (ba, g ba.1) = ((b, a), c)
      · exfalso; apply hgb
        have h1 : ba.1 = b := congrArg (fun z => z.1.1) heq
        have h2 : g ba.1 = c := congrArg Prod.snd heq
        rwa [h1] at h2
      · simp [heq]
  have hIndepJ : ∀ (c : Bool) (hc : 0 < (marginalSnd J).p c),
      condSndFiber J c hc = prodDist (Be_c c) A' := by
    intro c hc
    ext ⟨b, a⟩
    dsimp only [condSndFiber, prodDist, Be_c]
    simp only [hc, ↓reduceDIte, hJ_val]
    split_ifs with hgb
    · ring
    · rw [zero_div, zero_mul]
  have hAvgJ : HasAvgCondMaxProb (dropMidDist J) ((2 : ℚ) ^ k₂)⁻¹ := by
    unfold HasAvgCondMaxProb avgCondMaxProb dropMidDist
    have hpt : ∀ (c : Bool) (b : Assignment n),
        (∑ a : Assignment n, J.p ((b, a), c)) ≤ ((2 : ℚ) ^ (k₂ + 1))⁻¹ := by
      intro c b
      simp_rw [hJ_val]
      by_cases hgb : g b = c
      · simp only [hgb, ↓reduceIte, ← Finset.mul_sum, A'.sum_one, mul_one]
        exact hYe_max b
      · simp only [hgb, ↓reduceIte, Finset.sum_const_zero]
        positivity
    calc ∑ c : Bool, Finset.univ.sup' Finset.univ_nonempty
          (fun b : Assignment n => ∑ a : Assignment n, J.p ((b, a), c))
        ≤ ∑ _c : Bool, ((2 : ℚ) ^ (k₂ + 1))⁻¹ := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.sup'_le_iff]; intro b _; exact hpt c b
      _ = 2 * ((2 : ℚ) ^ (k₂ + 1))⁻¹ := by simp [Fintype.sum_bool, two_mul]
      _ = ((2 : ℚ) ^ k₂)⁻¹ := by
          rw [pow_succ]; field_simp [show (2 : ℚ) ^ k₂ ≠ 0 by positivity]
  let VB_set := subspaceFinset VB
  have hVB_card_eq : VB_set.card = 2 ^ (k₂ + 1) := by
    rw [subspaceFinset_card, hdimVB]
  have hExt_c : ∀ c : Bool, 0 < (marginalSnd J).p c → ∃ X_c_set : Finset (Assignment n),
      2 ≤ ((2 : ℚ) ^ k₂)⁻¹ * (X_c_set.card : ℚ) ∧
      (∀ b : Assignment n, b ∉ X_c_set → (Be_c c).p b = 0) ∧
      IsSeededExtractorOn (fun b a => SumExt' (vecXor a b)) X_c_set A' (fun _ => ())
        ((2 : ℚ) ^ k₂)⁻¹ ε_sub := by
    intro c hc
    refine ⟨VB_set, ?_, ?_, ?_⟩
    · rw [hVB_card_eq]
      push_cast
      rw [pow_succ]
      have hne0 : (2 : ℚ) ^ k₂ ≠ 0 := by positivity
      calc (2 : ℚ) ≤ 2 := le_rfl
        _ = ((2 : ℚ) ^ k₂)⁻¹ * ((2 : ℚ) ^ k₂ * 2) := by field_simp [hne0]
    · intro b hb
      dsimp only [Be_c]; simp only [hc, ↓reduceDIte]
      split_ifs
      · rw [hYe_supp b (fun hm => hb ((mem_subspaceFinset VB b).mpr hm)), zero_div]
      · rfl
    · intro B' hB'_supp hB'_min
      have hB'_min' : HasMinEntropy B' k₂ := by
        intro b; have h1 := hB'_min b; rwa [inv_eq_one_div] at h1
      have htv := hExt A' B' VA VB hA'_max hB'_min'
        (fun a ha => hA'_supp a (fun hm => ha ((mem_subspaceFinset VA a).mp hm)))
        (fun b hb => hB'_supp b (fun hm => hb ((mem_subspaceFinset VB b).mp hm)))
        (by omega) hdisj
      have hP_eq : mapDist (fun ba : Assignment n × Assignment n => (SumExt' (vecXor ba.2 ba.1), ()))
          (prodDist B' A') = mapDist (fun c => (c, ())) (mapDist SumExt' (SumsetDist A' B')) := by
        have hsum_comm : SumsetDist A' B' =
            mapDist (fun ba : Assignment n × Assignment n => vecXor ba.2 ba.1) (prodDist B' A') := by
          unfold SumsetDist
          ext z
          dsimp only [mapDist]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hba : xorVec b a = vecXor b a := xorVec_eq_vecXor b a
          by_cases h1 : vecXor b a = z <;> simp [prodDist_apply, hba, h1, mul_comm]
        rw [hsum_comm, mapDist_comp, mapDist_comp]
      have hQ_eq : prodDist (unifDist Bool) (mapDist (fun _ : Assignment n => ()) A') =
          mapDist (fun c => (c, ())) (unifDist Bool) := by
        ext ⟨c, ⟨⟩⟩
        rw [prodDist_apply]
        have hm1 : (mapDist (fun _ : Assignment n => ()) A').p () = 1 := by
          dsimp only [mapDist]; simp [A'.sum_one]
        have hm2 : (mapDist (fun x : Bool => (x, ())) (unifDist Bool)).p (c, ()) =
            (unifDist Bool).p c := by
          dsimp only [mapDist]
          have hrew : ∀ x : Bool, (if (x, ()) = (c, ()) then (unifDist Bool).p x else 0) =
              if x = c then (unifDist Bool).p x else 0 := fun x => by simp
          rw [Finset.sum_congr rfl fun x _ => hrew x, Finset.sum_ite_eq']
          simp
        rw [hm1, mul_one, hm2]
      rw [hP_eq, hQ_eq, tvDist_unit_drop]
      exact htv
  have h29 := cl23_lemma29_avg_cond_extractor J Be_c (fun _ => A')
    (fun b a => SumExt' (vecXor a b)) (fun _ _ => ())
    (show (0 : ℚ) < ((2 : ℚ) ^ k₂)⁻¹ by positivity) hε0 hIndepJ hAvgJ hExt_c
  let proj : Bool × (Bool × Unit) → Bool × Bool := fun x => (x.1, x.2.1)
  have hdp := le_trans (tvDist_mapDist_le proj _ _) h29
  have hL : mapDist proj (mapDist (fun bac => (SumExt' (vecXor bac.1.2 bac.1.1), (bac.2, ()))) J) =
      mapDist (fun ab : Assignment n × Assignment n => (SumExt' (vecXor ab.1 ab.2), g ab.2))
        (prodDist A' Ye) := by
    rw [mapDist_comp]
    dsimp only [J]
    rw [mapDist_comp]
    ext ⟨c, t⟩
    dsimp only [mapDist]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [proj, prodDist_apply, mul_comm]
  have hR : mapDist proj (prodDist (unifDist Bool)
        (mapDist (fun bac : (Assignment n × Assignment n) × Bool => (bac.2, ())) J)) =
      prodDist (unifDist Bool) (mapDist g Ye) := by
    ext ⟨c, t⟩
    dsimp only [mapDist, prodDist]
    have hunit : (∑ x : Bool × (Bool × Unit),
        if proj x = (c, t) then
          (unifDist Bool).p x.1 * ∑ y : (Assignment n × Assignment n) × Bool,
            if (y.2, ()) = x.2 then J.p y else 0
        else 0) =
        (unifDist Bool).p c * ∑ y : (Assignment n × Assignment n) × Bool,
          if y.2 = t then J.p y else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ x2 : Bool × Unit,
          (∑ x1 : Bool,
            if proj (x1, x2) = (c, t) then
              (unifDist Bool).p x1 * ∑ y, if (y.2, ()) = x2 then J.p y else 0
            else 0) =
          if x2 = (t, ()) then
            (unifDist Bool).p c * ∑ y, if y.2 = t then J.p y else 0
          else 0 := by
        intro ⟨x2b, ⟨⟩⟩
        by_cases hxb : x2b = t
        · subst hxb; simp only [↓reduceIte]
          have h1 : ∀ x1 : Bool,
              (if proj (x1, (x2b, ())) = (c, x2b) then
                (unifDist Bool).p x1 * ∑ y, if (y.2, ()) = (x2b, ()) then J.p y else 0
              else 0) =
              if x1 = c then (unifDist Bool).p c * ∑ y, if y.2 = x2b then J.p y else 0 else 0 := by
            intro x1
            by_cases hx1 : x1 = c
            · subst hx1; simp [proj]
            · simp [proj, hx1]
          rw [Finset.sum_congr rfl fun x1 _ => h1 x1, Finset.sum_ite_eq']
          simp
        · simp only [hxb, ↓reduceIte, Prod.mk.injEq, and_true]
          refine Finset.sum_eq_zero fun x1 _ => ?_
          simp [proj, hxb]
      rw [Finset.sum_congr rfl fun x2 _ => hinner x2, Finset.sum_ite_eq']
      simp
    rw [hunit]
    congr 1
    have hsum_y : (∑ y : (Assignment n × Assignment n) × Bool, if y.2 = t then J.p y else 0) =
        ∑ b : Assignment n, if g b = t then Ye.p b else 0 := by
      have h1 : ∀ y : (Assignment n × Assignment n) × Bool,
          (if y.2 = t then J.p y else 0) =
          ∑ ba : Assignment n × Assignment n,
            if g ba.1 = t ∧ (ba, g ba.1) = y then (prodDist Ye A').p ba else 0 := by
        intro ⟨ba₀, c₀⟩
        by_cases hc0 : c₀ = t
        · subst hc0
          dsimp only [J, mapDist]
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun ba _ => ?_
          by_cases heq : (ba, g ba.1) = (ba₀, c₀)
          · have hg_eq : g ba.1 = c₀ := congrArg Prod.snd heq
            simp [heq, hg_eq]
          · simp [heq]
        · simp only [hc0, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun ba _ => ?_
          by_cases hgt : g ba.1 = t ∧ (ba, g ba.1) = (ba₀, c₀)
          · exfalso; apply hc0
            have hs := congrArg Prod.snd hgt.2
            dsimp only at hs
            exact hs.symm.trans hgt.1
          · simp only [hgt, ↓reduceIte]
      rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hgt : g b = t
      · simp only [hgt, true_and, ↓reduceIte]
        have ha_eq : ∀ a : Assignment n,
            (∑ y : (Assignment n × Assignment n) × Bool,
              if ((b, a), t) = y then (prodDist Ye A').p (b, a) else 0) =
            Ye.p b * A'.p a := fun a => by
          have hr : ∀ y : (Assignment n × Assignment n) × Bool,
              (if ((b, a), t) = y then (prodDist Ye A').p (b, a) else 0) =
              if y = ((b, a), t) then Ye.p b * A'.p a else 0 := fun y => by
            by_cases hy : y = ((b, a), t) <;> simp [hy, eq_comm, prodDist_apply]
          rw [Finset.sum_congr rfl fun y _ => hr y, Finset.sum_ite_eq']
          simp
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ha_eq a) ?_
        rw [← Finset.mul_sum, A'.sum_one, mul_one]
      · simp only [hgt, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_y]
  rwa [hL, hR] at hdp

/-- General rational core theorem uniting `CL23 Theorem 11` and repaired `CL23 Theorem 33`.
Under `2 ≤ p₁ * 2^(n - (k₂ + 1))` and `(max 1 (2 * P.numInner)) * 2^(k₂ + 1) / 2^n ≤ p₁`,
any `(p₁, k₂)` almost-affine non-intersecting sumset extractor `SumExt'` with error `ε_sub`
fools every `IsCL23EdgeReadOnce P` with statistical distance at most `9 * ε_sub`. -/
theorem cl23_sumset_almost_affine_rational_core {n k₂ : Nat} {p₁ ε_sub : ℚ}
    (hk2 : k₂ + 1 ≤ n) (hp1 : 0 < p₁) (hε0 : 0 ≤ ε_sub)
    (SumExt' : Assignment n → Bool)
    (hExt : ∀ (A B : NZDist (Assignment n)) (VA VB : LinearSubspace n),
      HasMaxProb A p₁ → HasMinEntropy B k₂ →
      (∀ a : Assignment n, vecZMod a ∉ VA → A.p a = 0) →
      (∀ b : Assignment n, vecZMod b ∉ VB → B.p b = 0) →
      subspaceDim VB ≤ k₂ + 1 → VA ⊓ VB = ⊥ →
      tvDist (mapDist SumExt' (SumsetDist A B)) (unifDist Bool) ≤ ε_sub)
    {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (hSize_pow : 2 ≤ p₁ * (2 ^ (n - (k₂ + 1)) : ℚ))
    (hSize_cut : (max 1 (2 * P.numInner) : ℚ) * (2 ^ (k₂ + 1) : ℚ) / (2 ^ n : ℚ) ≤ p₁) :
    tvDist (mapDist (fun x => (SumExt' x, P.eval x)) (unifDist (Assignment n)))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) ≤ 9 * ε_sub ∧
    |(1 / 2 : ℚ) - fnDist SumExt' P.eval| ≤ 9 * ε_sub ∧
    (1 / 2 : ℚ) - 9 * ε_sub ≤ fnDist SumExt' P.eval := by
  classical
  obtain ⟨suppE, A, B, g, VA, VB, Xe, Ye, hsupp_pos, hsupp_ub, _, hE_mem, hX_eq, hg_eq, hFib⟩ :=
    cl23_lemma30_edge_cut P hRO hk2
  let E : Assignment n → Option (Fin P.numInner × Bool) := cl23EdgeCut P (k₂ + 1)
  let J := mapDist (fun x => ((A x, B x), E x)) (unifDist (Assignment n))
  have hAvg : HasAvgCondMaxProb (dropMidDist J) p₁ := by
    have hcut_bd := avgCondMaxProb_cut_bound E hE_mem A B VB Xe Ye hX_eq
      (fun e he => ⟨(hFib e he).2.1, (hFib e he).2.2.2.2.1, (hFib e he).2.2.2.2.2.2.2⟩)
    have hcard_q : (suppE.card : ℚ) ≤ (max 1 (2 * P.numInner) : ℚ) := by exact_mod_cast hsupp_ub
    have h1 : (suppE.card : ℚ) * (2 ^ (k₂ + 1) : ℚ) / (2 ^ n : ℚ) ≤
        (max 1 (2 * P.numInner) : ℚ) * (2 ^ (k₂ + 1) : ℚ) / (2 ^ n : ℚ) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_q (by positivity))
        (by positivity)
    exact (hcut_bd.trans h1).trans hSize_cut
  have hExt_out : ∀ e : Option (Fin P.numInner × Bool), 0 < (marginalSnd J).p e →
      ∃ X_e_set : Finset (Assignment n),
        2 ≤ p₁ * (X_e_set.card : ℚ) ∧
        (∀ a : Assignment n, a ∉ X_e_set → (Xe e).p a = 0) ∧
        IsSeededExtractorOn (fun a b => SumExt' (vecXor a b)) X_e_set (Ye e) (g e) p₁
          (3 * ε_sub) := by
    intro e he
    have hf := hFib e he
    let VA_set := subspaceFinset (VA e)
    have hVA_card : VA_set.card = 2 ^ (n - (k₂ + 1)) := by
      rw [subspaceFinset_card, hf.1]
    refine ⟨VA_set, ?_, ?_, ?_⟩
    · rw [hVA_card]; push_cast; exact hSize_pow
    · intro a ha
      exact hf.2.2.2.1 a (fun hm => ha ((mem_subspaceFinset (VA e) a).mpr hm))
    · exact inner_leakage_seeded_extractor SumExt' hExt (VA e) (VB e)
        hf.2.1 hf.2.2.1 (Ye e) hf.2.2.2.2.1 hf.2.2.2.2.2.2.1 (g e)
  have h29 := cl23_lemma29_avg_cond_extractor J Xe Ye (fun a b => SumExt' (vecXor a b)) g
    hp1 (by linarith) (fun e he => (hFib e he).2.2.2.2.2.2.2) hAvg hExt_out
  let proj : Bool × (Option (Fin P.numInner × Bool) × Bool) → Bool × Bool := fun z => (z.1, z.2.2)
  have hdp := le_trans (tvDist_mapDist_le proj _ _) h29
  have hL : mapDist proj (mapDist (fun abe => (SumExt' (vecXor abe.1.1 abe.1.2), (abe.2, g abe.2 abe.1.2))) J) =
      mapDist (fun x => (SumExt' x, P.eval x)) (unifDist (Assignment n)) := by
    rw [mapDist_comp]; dsimp only [J]; rw [mapDist_comp]
    congr 1; funext x; dsimp only [proj]; rw [hX_eq x, hg_eq x]
  have hR : mapDist proj (prodDist (unifDist Bool)
        (mapDist (fun abe => (abe.2, g abe.2 abe.1.2)) J)) =
      prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n))) := by
    ext ⟨c, b⟩
    dsimp only [mapDist, prodDist]
    have hinner : (∑ z : Bool × (Option (Fin P.numInner × Bool) × Bool),
          if proj z = (c, b) then
            (unifDist Bool).p z.1 * ∑ abe, if (abe.2, g abe.2 abe.1.2) = z.2 then J.p abe else 0
          else 0) =
        (unifDist Bool).p c * ∑ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
          if g abe.2 abe.1.2 = b then J.p abe else 0 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ c' : Bool, (∑ eb : Option (Fin P.numInner × Bool) × Bool,
          if proj (c', eb) = (c, b) then
            (unifDist Bool).p c' * ∑ abe, if (abe.2, g abe.2 abe.1.2) = eb then J.p abe else 0
          else 0) =
          if c' = c then
            (unifDist Bool).p c * ∑ eb : Option (Fin P.numInner × Bool) × Bool,
              if eb.2 = b then ∑ abe, if (abe.2, g abe.2 abe.1.2) = eb then J.p abe else 0 else 0
          else 0 := by
        intro c'
        by_cases hcc : c' = c
        · rw [hcc]
          have hpull : ∀ eb : Option (Fin P.numInner × Bool) × Bool,
              (if proj (c, eb) = (c, b) then
                (unifDist Bool).p c * ∑ abe, if (abe.2, g abe.2 abe.1.2) = eb then J.p abe else 0
              else 0) =
              (unifDist Bool).p c *
                (if eb.2 = b then ∑ abe, if (abe.2, g abe.2 abe.1.2) = eb then J.p abe else 0
                 else 0) := by
            intro eb
            dsimp only [proj]
            by_cases heb : eb.2 = b <;> simp [heb]
          rw [Finset.sum_congr rfl fun eb _ => hpull eb, ← Finset.mul_sum]
          simp only [↓reduceIte]
        · simp only [hcc, ↓reduceIte]
          refine Finset.sum_eq_zero fun eb _ => ?_
          simp [proj, hcc]
      rw [Finset.sum_congr rfl fun c' _ => h1 c', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      have h2 : ∀ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
          (∑ b' : Bool, ∑ e' : Option (Fin P.numInner × Bool),
            if b' = b then if (abe.2, g abe.2 abe.1.2) = (e', b') then J.p abe else 0 else 0) =
          if g abe.2 abe.1.2 = b then J.p abe else 0 := by
        intro abe
        have hb' : ∀ b' : Bool, (if b' = b then
            ∑ e' : Option (Fin P.numInner × Bool),
              if (abe.2, g abe.2 abe.1.2) = (e', b') then J.p abe else 0
            else 0) =
            if b' = b then (if g abe.2 abe.1.2 = b then J.p abe else 0) else 0 := by
          intro b'
          by_cases hbb : b' = b
          · subst hbb; simp only [↓reduceIte]
            by_cases hgb : g abe.2 abe.1.2 = b'
            · simp only [hgb, ↓reduceIte]
              have hr : ∀ e' : Option (Fin P.numInner × Bool),
                  (if (abe.2, b') = (e', b') then J.p abe else 0) =
                    if e' = abe.2 then J.p abe else 0 := fun e' => by
                by_cases hee : e' = abe.2 <;> simp [hee, eq_comm]
              rw [Finset.sum_congr rfl fun e' _ => hr e', Finset.sum_ite_eq']
              simp
            · simp only [hgb, ↓reduceIte]
              refine Finset.sum_eq_zero fun e' _ => ?_
              have hne : (abe.2, g abe.2 abe.1.2) ≠ (e', b') := fun h => hgb (congrArg Prod.snd h)
              simp [hne]
          · simp [hbb]
        have hr' : (∑ b' : Bool, ∑ e' : Option (Fin P.numInner × Bool),
            if b' = b then if (abe.2, g abe.2 abe.1.2) = (e', b') then J.p abe else 0 else 0) =
            ∑ b' : Bool, if b' = b then
              ∑ e' : Option (Fin P.numInner × Bool),
                if (abe.2, g abe.2 abe.1.2) = (e', b') then J.p abe else 0
              else 0 := Finset.sum_congr rfl fun b' _ => by
            by_cases hbb : b' = b <;> simp [hbb]
        rw [hr', Finset.sum_congr rfl fun b' _ => hb' b', Finset.sum_ite_eq']
        simp
      have hswap : (∑ eb : Option (Fin P.numInner × Bool) × Bool,
          if eb.2 = b then ∑ abe, if (abe.2, g abe.2 abe.1.2) = eb then J.p abe else 0 else 0) =
          ∑ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
            ∑ b' : Bool, ∑ e' : Option (Fin P.numInner × Bool),
              if b' = b then if (abe.2, g abe.2 abe.1.2) = (e', b') then J.p abe else 0 else 0 := by
        rw [Fintype.sum_prod_type]
        have hstep : ∀ b' : Bool, (∑ x : Option (Fin P.numInner × Bool),
            if b' = b then ∑ abe, if (abe.2, g abe.2 abe.1.2) = (x, b') then J.p abe else 0
            else 0) =
            ∑ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
              ∑ x : Option (Fin P.numInner × Bool),
                if b' = b then if (abe.2, g abe.2 abe.1.2) = (x, b') then J.p abe else 0 else 0 := by
          intro b'
          by_cases hbb : b' = b
          · simp only [hbb, ↓reduceIte]; exact Finset.sum_comm
          · simp [hbb]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun b' _ => hstep b', Finset.sum_comm]
      rw [hswap]; exact Finset.sum_congr rfl fun abe _ => h2 abe
    rw [hinner]
    congr 1
    dsimp only [J, mapDist]
    have hsplit : (∑ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
        if g abe.2 abe.1.2 = b then
          ∑ x : Assignment n, if ((A x, B x), E x) = abe then (unifDist (Assignment n)).p x else 0
        else 0) =
        ∑ abe, ∑ x, if g abe.2 abe.1.2 = b then
          if ((A x, B x), E x) = abe then (unifDist (Assignment n)).p x else 0
        else 0 := by
      refine Finset.sum_congr rfl fun abe _ => ?_
      by_cases hgb : g abe.2 abe.1.2 = b <;> simp [hgb]
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (∑ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
        if g abe.2 abe.1.2 = b then
          if ((A x, B x), E x) = abe then (unifDist (Assignment n)).p x else 0
        else 0) =
        if P.eval x = b then (unifDist (Assignment n)).p x else 0 := by
      have hrew : ∀ abe : (Assignment n × Assignment n) × Option (Fin P.numInner × Bool),
          (if g abe.2 abe.1.2 = b then
            if ((A x, B x), E x) = abe then (unifDist (Assignment n)).p x else 0 else 0) =
          if abe = ((A x, B x), E x) then
            (if P.eval x = b then (unifDist (Assignment n)).p x else 0)
          else 0 := by
        intro abe
        by_cases heq : abe = ((A x, B x), E x)
        · subst heq; dsimp only [E]; rw [hg_eq x]; simp
        · simp [heq, eq_comm]
      rw [Finset.sum_congr rfl fun abe _ => hrew abe, Finset.sum_ite_eq']
      simp
    exact hx
  have htv_final : tvDist (mapDist (fun x => (SumExt' x, P.eval x)) (unifDist (Assignment n)))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) ≤ 9 * ε_sub := by
    rw [hL, hR] at hdp
    linarith [hdp]
  have habs := (abs_half_sub_fnDist_le_tvDist SumExt' P.eval).trans htv_final
  exact ⟨htv_final, habs, by linarith [(abs_le.mp habs).2]⟩

/-- **Almost-Affine Non-Intersecting Sumset ROLBP Lower Bound (`CL23 Theorem 11`):**
Let `SumExt' : Assignment n → Bool` extract (`tvDist ≤ ε`) from any independent `(k₁, k₂)`
sumset source `A + B` where `B` is almost-affine (`dim(span(Supp B)) ≤ k₂ + 1`) and `A, B`
have disjoint spans (`VA ⊓ VB = ⊥`). Then every `IsCL23EdgeReadOnce P` (hence in particular
every `IsStronglyReadOnce P`) of size `P.size ≤ 2 ^ (n - k₁ - k₂ - 2)` (`k₁ + k₂ + 2 ≤ n`) has
correlation advantage at most `9 * ε` (`|1/2 - fnDist SumExt' P.eval| ≤ 9 * ε`). Equivalently,
achieving advantage `> 9 * ε` requires size `> 2 ^ (n - k₁ - k₂ - 2)`. -/
theorem cl23_thm11_sumset_rolbp_lb {n k₁ k₂ : Nat} {ε : ℚ}
    (hε0 : 0 ≤ ε) (hk : k₁ + k₂ + 2 ≤ n) (SumExt' : Assignment n → Bool)
    (hExt : ∀ (A B : NZDist (Assignment n)) (VA VB : LinearSubspace n),
      HasMinEntropy A k₁ → HasMinEntropy B k₂ →
      (∀ a : Assignment n, vecZMod a ∉ VA → A.p a = 0) →
      (∀ b : Assignment n, vecZMod b ∉ VB → B.p b = 0) →
      subspaceDim VB ≤ k₂ + 1 → VA ⊓ VB = ⊥ →
      tvDist (mapDist SumExt' (SumsetDist A B)) (unifDist Bool) ≤ ε)
    {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (hSize : P.size ≤ 2 ^ (n - k₁ - k₂ - 2)) :
    tvDist (mapDist (fun x => (SumExt' x, P.eval x)) (unifDist (Assignment n)))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) ≤ 9 * ε ∧
    |(1 / 2 : ℚ) - fnDist SumExt' P.eval| ≤ 9 * ε ∧
    (1 / 2 : ℚ) - 9 * ε ≤ fnDist SumExt' P.eval := by
  have hk2 : k₂ + 1 ≤ n := by omega
  have hp1 : (0 : ℚ) < ((2 : ℚ) ^ k₁)⁻¹ := by positivity
  have hExt' : ∀ (A B : NZDist (Assignment n)) (VA VB : LinearSubspace n),
      HasMaxProb A ((2 : ℚ) ^ k₁)⁻¹ → HasMinEntropy B k₂ →
      (∀ a : Assignment n, vecZMod a ∉ VA → A.p a = 0) →
      (∀ b : Assignment n, vecZMod b ∉ VB → B.p b = 0) →
      subspaceDim VB ≤ k₂ + 1 → VA ⊓ VB = ⊥ →
      tvDist (mapDist SumExt' (SumsetDist A B)) (unifDist Bool) ≤ ε := by
    intro A B VA VB hA hB hAs hBs hVd hdisj
    refine hExt A B VA VB ?_ hB hAs hBs hVd hdisj
    intro a; have h1 := hA a; rwa [inv_eq_one_div] at h1
  have hSize_pow : 2 ≤ ((2 : ℚ) ^ k₁)⁻¹ * (2 ^ (n - (k₂ + 1)) : ℚ) := by
    have hexp : n - (k₂ + 1) = (k₁ + 1) + (n - k₁ - k₂ - 2) := by omega
    rw [hexp, pow_add, pow_succ]
    have h2k1 : (2 : ℚ) ^ k₁ ≠ 0 := by positivity
    have h1_le : (1 : ℚ) ≤ (2 : ℚ) ^ (n - k₁ - k₂ - 2) := by
      have : (1 : Nat) ≤ 2 ^ (n - k₁ - k₂ - 2) := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    calc (2 : ℚ) ≤ 2 * (2 : ℚ) ^ (n - k₁ - k₂ - 2) := by linarith
      _ = ((2 : ℚ) ^ k₁)⁻¹ * ((2 : ℚ) ^ k₁ * 2 * (2 : ℚ) ^ (n - k₁ - k₂ - 2)) := by
          field_simp [h2k1]
  have hSize_cut : (max 1 (2 * P.numInner) : ℚ) * (2 ^ (k₂ + 1) : ℚ) / (2 ^ n : ℚ) ≤
      ((2 : ℚ) ^ k₁)⁻¹ := by
    have hmax_le : max 1 (2 * P.numInner) ≤ 2 * P.size := by
      have hp := P.nonempty
      dsimp only [LinearBP.size] at hp ⊢
      omega
    have hmax_pow : max 1 (2 * P.numInner) ≤ 2 ^ (n - k₁ - k₂ - 1) := by
      have h1 : 2 * P.size ≤ 2 * 2 ^ (n - k₁ - k₂ - 2) := Nat.mul_le_mul_left 2 hSize
      have hpow : 2 ^ (n - k₁ - k₂ - 1) = 2 * 2 ^ (n - k₁ - k₂ - 2) := by
        rw [show n - k₁ - k₂ - 1 = (n - k₁ - k₂ - 2) + 1 by omega, pow_succ]; ring
      omega
    have hmax_q : (max 1 (2 * P.numInner) : ℚ) ≤ (2 : ℚ) ^ (n - k₁ - k₂ - 1) := by
      exact_mod_cast hmax_pow
    have h2n_eq : (2 : ℚ) ^ n = (2 : ℚ) ^ k₁ * (2 : ℚ) ^ (k₂ + 1) * (2 : ℚ) ^ (n - k₁ - k₂ - 1) := by
      have hadd : k₁ + (k₂ + 1) + (n - k₁ - k₂ - 1) = n := by omega
      nth_rw 1 [← hadd, pow_add, pow_add]
    have h2n_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h2k1_ne : (2 : ℚ) ^ k₁ ≠ 0 := by positivity
    calc (max 1 (2 * P.numInner) : ℚ) * (2 ^ (k₂ + 1) : ℚ) / (2 ^ n : ℚ)
        ≤ ((2 : ℚ) ^ (n - k₁ - k₂ - 1)) * (2 ^ (k₂ + 1) : ℚ) / (2 ^ n : ℚ) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmax_q (by positivity)) (by positivity)
      _ = ((2 : ℚ) ^ k₁)⁻¹ := by
          rw [h2n_eq]
          field_simp [h2k1_ne, show (2 : ℚ) ^ (k₂ + 1) ≠ 0 by positivity,
            show (2 : ℚ) ^ (n - k₁ - k₂ - 1) ≠ 0 by positivity]
  exact cl23_sumset_almost_affine_rational_core hk2 hp1 hε0 SumExt' hExt' hRO hSize_pow hSize_cut

/-- **Contrapositive Size Lower Bound for `CL23 Theorem 11`:**
Any `IsCL23EdgeReadOnce P` (including any `IsStronglyReadOnce P`) achieving `|(1/2) - fnDist| > 9 * ε`
(or distinguishing advantage `> 9 * ε`) against `SumExt'` must have `2 ^ (n - k₁ - k₂ - 2) < P.size`. -/
theorem cl23_thm11_sumset_size_gt {n k₁ k₂ : Nat} {ε : ℚ}
    (hε0 : 0 ≤ ε) (hk : k₁ + k₂ + 2 ≤ n) (SumExt' : Assignment n → Bool)
    (hExt : ∀ (A B : NZDist (Assignment n)) (VA VB : LinearSubspace n),
      HasMinEntropy A k₁ → HasMinEntropy B k₂ →
      (∀ a : Assignment n, vecZMod a ∉ VA → A.p a = 0) →
      (∀ b : Assignment n, vecZMod b ∉ VB → B.p b = 0) →
      subspaceDim VB ≤ k₂ + 1 → VA ⊓ VB = ⊥ →
      tvDist (mapDist SumExt' (SumsetDist A B)) (unifDist Bool) ≤ ε)
    {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (hAdv : 9 * ε < |(1 / 2 : ℚ) - fnDist SumExt' P.eval|) :
    2 ^ (n - k₁ - k₂ - 2) < P.size := by
  by_contra hle
  have h1 := (cl23_thm11_sumset_rolbp_lb hε0 hk SumExt' hExt hRO (Nat.le_of_not_lt hle)).2.1
  linarith

/-- **Sumset Extractor ROLBP Lower Bound (`CL23 Theorem 8`):**
Every `(k₁, k₂, ε)`-sumset extractor `IsSumsetExtractor SumExt k₁ k₂ ε` (`k₁ + k₂ + 2 ≤ n`)
requires `ROLBP_{9ε}(SumExt) > 2 ^ (n - k₁ - k₂ - 2)`, for both `IsCL23EdgeReadOnce P` and
`IsStronglyReadOnce P`. -/
theorem cl23_thm8_sumset_rolbp_lb {n k₁ k₂ : Nat} {ε : ℚ}
    (hε0 : 0 ≤ ε) (hk : k₁ + k₂ + 2 ≤ n) (SumExt : Assignment n → Bool)
    (hSum : IsSumsetExtractor SumExt k₁ k₂ ε)
    {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (hSize : P.size ≤ 2 ^ (n - k₁ - k₂ - 2)) :
    tvDist (mapDist (fun x => (SumExt x, P.eval x)) (unifDist (Assignment n)))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) ≤ 9 * ε ∧
    |(1 / 2 : ℚ) - fnDist SumExt P.eval| ≤ 9 * ε ∧
    (1 / 2 : ℚ) - 9 * ε ≤ fnDist SumExt P.eval :=
  cl23_thm11_sumset_rolbp_lb hε0 hk SumExt (fun A B _ _ hA hB _ _ _ _ => hSum A B hA hB) hRO hSize

end SumsetLowerBounds

/-! ## Section 3: Directional Affine Extractors & Cubic Trace Lower Bounds (`CL23 Section 4.1`) -/

section DirectionalAffineLowerBounds

private theorem dae_pair_collision_prob {n d : Nat} {ε : ℚ} {DAExt : Assignment n → Bool}
    (hDAE : IsDirectionalAffineExtractor n d ε DAExt)
    (V : LinearSubspace n) (hdimV : d ≤ subspaceDim V) (s₀ : Assignment n) :
    let B : NZDist (Assignment n) :=
      mapDist (fun b => vecXor s₀ b) (unifFinsetDist (subspaceFinset V) (subspaceFinset_nonempty V))
    ∀ a₁ a₂ : Assignment n, a₁ ≠ a₂ →
      (∑ b : Assignment n,
        if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then B.p b else 0) ≤ (1 + ε) / 2 := by
  classical
  intro B a₁ a₂ hne
  let VB_set := subspaceFinset V
  have hVB_ne := subspaceFinset_nonempty V
  have hB_card : VB_set.card = 2 ^ subspaceDim V := subspaceFinset_card V
  have ha_ne : vecXor a₁ a₂ ≠ vecZero n := by
    intro heq
    apply hne
    funext i
    have hi := congrFun heq i
    dsimp only [vecXor, vecZero] at hi
    cases ha1 : a₁ i <;> cases ha2 : a₂ i <;> simp_all
  have hbias := hDAE (vecXor a₁ a₂) ha_ne V (vecXor a₁ s₀) hdimV
  have hsum_eq : (∑ b : Assignment n,
      if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then B.p b else 0) =
      (1 + affBias (dirDeriv (vecXor a₁ a₂) DAExt) V (vecXor a₁ s₀)) / 2 := by
    rw [affBias_eq_avg]
    have hprob_b : (∑ b : Assignment n,
        if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then B.p b else 0) =
        (2 ^ subspaceDim V : ℚ)⁻¹ * ∑ u : Assignment (subspaceDim V),
          if (dirDeriv (vecXor a₁ a₂) DAExt) (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) = false
          then (1 : ℚ) else 0 := by
      dsimp only [B, mapDist, unifFinsetDist]
      rw [hB_card]
      push_cast
      change (∑ b : Assignment n,
          if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
            ∑ x : Assignment n, if vecXor s₀ x = b then
              if x ∈ VB_set then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0
          else 0) =
          (2 ^ subspaceDim V : ℚ)⁻¹ * ∑ u : Assignment (subspaceDim V),
            if (dirDeriv (vecXor a₁ a₂) DAExt) (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) = false
            then (1 : ℚ) else 0
      have hpull : (∑ b : Assignment n,
          if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
            ∑ x : Assignment n, if vecXor s₀ x = b then
              if x ∈ VB_set then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0
          else 0) =
          ∑ x : Assignment n, ∑ b : Assignment n,
            if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
              if vecXor s₀ x = b then
                if x ∈ VB_set then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0
            else 0 := by
        have hsplit : ∀ b : Assignment n,
            (if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
              ∑ x : Assignment n, if vecXor s₀ x = b then
                if x ∈ VB_set then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0
            else 0) =
            ∑ x : Assignment n,
              if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
                if vecXor s₀ x = b then
                  if x ∈ VB_set then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0
              else 0 := fun b => by
          by_cases hDA : DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) <;> simp [hDA]
        rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_comm]
      rw [hpull, Finset.mul_sum]
      have hsub_u : ∀ x : Assignment n, (∑ b : Assignment n,
          if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
            if vecXor s₀ x = b then if x ∈ VB_set then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0
          else 0) =
          if x ∈ VB_set then
            (if DAExt (vecXor a₁ (vecXor s₀ x)) = DAExt (vecXor a₂ (vecXor s₀ x)) then
              ((2 ^ subspaceDim V : ℚ))⁻¹ else 0)
          else 0 := by
        intro x
        by_cases hx : x ∈ VB_set
        · simp only [hx, ↓reduceIte]
          have hr : ∀ b : Assignment n,
              (if DAExt (vecXor a₁ b) = DAExt (vecXor a₂ b) then
                if vecXor s₀ x = b then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 else 0) =
              if b = vecXor s₀ x then
                (if DAExt (vecXor a₁ (vecXor s₀ x)) = DAExt (vecXor a₂ (vecXor s₀ x)) then
                  ((2 ^ subspaceDim V : ℚ))⁻¹ else 0) else 0 := by
            intro b
            by_cases hb : b = vecXor s₀ x
            · subst hb; simp
            · simp [hb, eq_comm]
          simp_rw [hr, Finset.sum_ite_eq']; simp
        · simp [hx]
      simp_rw [hsub_u]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun x : Assignment n => x ∈ VB_set) = VB_set := by ext; simp
      rw [hf]
      have himg : VB_set = Finset.univ.image (subspaceEmbed V) := by
        ext x
        simp only [VB_set, mem_subspaceFinset, Finset.mem_image, Finset.mem_univ, true_and,
          mem_subspace_iff_exists_subspaceEmbed, eq_comm]
      rw [himg, Finset.sum_image (fun u₁ _ u₂ _ h => subspaceEmbed_injective V h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hderiv : dirDeriv (vecXor a₁ a₂) DAExt (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) =
          false ↔ DAExt (vecXor a₁ (vecXor s₀ (subspaceEmbed V u))) =
            DAExt (vecXor a₂ (vecXor s₀ (subspaceEmbed V u))) := by
        have h1 : vecXor (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) (vecXor a₁ a₂) =
            vecXor a₂ (vecXor s₀ (subspaceEmbed V u)) := by
          funext i; simp only [vecXor]
          cases a₁ i <;> cases a₂ i <;> cases s₀ i <;> cases subspaceEmbed V u i <;> rfl
        have h2 : vecXor (vecXor a₁ s₀) (subspaceEmbed V u) =
            vecXor a₁ (vecXor s₀ (subspaceEmbed V u)) := vecXor_assoc _ _ _
        dsimp only [dirDeriv]
        rw [h1, h2]
        cases DAExt (vecXor a₁ (vecXor s₀ (subspaceEmbed V u))) <;>
          cases DAExt (vecXor a₂ (vecXor s₀ (subspaceEmbed V u))) <;> decide
      by_cases hder : dirDeriv (vecXor a₁ a₂) DAExt (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) = false
      · have hder' := hderiv.mp hder
        simp [hder, hder']
      · have hder' : ¬ DAExt (vecXor a₁ (vecXor s₀ (subspaceEmbed V u))) =
            DAExt (vecXor a₂ (vecXor s₀ (subspaceEmbed V u))) := fun h => hder (hderiv.mpr h)
        simp [hder, hder']
    have hsign_eq : ∀ b : Bool, (if b = false then (1 : ℚ) else 0) =
        (1 + (if b = false then (1 : ℚ) else -1)) / 2 := by
      intro b; cases b <;> norm_num
    have hsum_sign : (∑ u : Assignment (subspaceDim V),
        if (dirDeriv (vecXor a₁ a₂) DAExt) (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) = false
        then (1 : ℚ) else 0) =
        ((2 ^ subspaceDim V : ℚ) + ∑ u : Assignment (subspaceDim V),
          boolSign ℚ (dirDeriv (vecXor a₁ a₂) DAExt)
            (vecXor (vecXor a₁ s₀) (subspaceEmbed V u))) / 2 := by
      have hr : ∀ u : Assignment (subspaceDim V),
          (if (dirDeriv (vecXor a₁ a₂) DAExt) (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) = false
            then (1 : ℚ) else 0) =
          (1 + boolSign ℚ (dirDeriv (vecXor a₁ a₂) DAExt)
            (vecXor (vecXor a₁ s₀) (subspaceEmbed V u))) / 2 := fun u => by
        by_cases hder :
            dirDeriv (vecXor a₁ a₂) DAExt (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) = true
        · simp [hder, boolSign, PNP.XORCommFourierSparsityCore.walshSignF]
        · have hderf : dirDeriv (vecXor a₁ a₂) DAExt (vecXor (vecXor a₁ s₀) (subspaceEmbed V u)) =
              false := Bool.eq_false_iff.mpr hder
          simp [hderf, boolSign, PNP.XORCommFourierSparsityCore.walshSignF]
      simp_rw [hr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_assignment, nsmul_eq_mul, mul_one]
      norm_cast
    rw [hprob_b, hsum_sign]
    have h2d_ne : (2 : ℚ) ^ subspaceDim V ≠ 0 := by positivity
    field_simp [h2d_ne]
  rw [hsum_eq]
  have hle := (abs_le.mp hbias).2
  linarith

private theorem sum_ite_const_sum {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] (f : α → β → ℚ) :
    (∑ x : α, if P x then ∑ y : β, f x y else 0) =
      ∑ y : β, ∑ x : α, if P x then f x y else 0 := by
  have h : ∀ x : α, (if P x then ∑ y : β, f x y else 0) = ∑ y : β, if P x then f x y else 0 :=
    fun x => by by_cases hx : P x <;> simp [hx]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm]

/-- **Directional Affine Extraction on Almost-Affine Sumset Sources (`CL23 Lemma 31`):**
Let `DAExt` satisfy `IsDirectionalAffineExtractor n d ε DAExt` (`|affBias| ≤ ε`, i.e.,
statistical distance `≤ ε / 2` in `CL23` notation) with `0 ≤ ε`. If `B` is uniform over an
affine subspace `s₀ + V` of dimension `≥ d` and `A` has `HasMaxProb A pMax`, then
`4 * tvDist (DAExt(A + B), B) (U_1, B) ^ 2 ≤ 2 * pMax + ε`, and when `pMax ≤ ε / 2`,
`tvDist ≤ √(ε / 2)`. -/
theorem cl23_lemma31_dae_almost_universal {n d : Nat} {ε : ℚ} (hε0 : 0 ≤ ε)
    {DAExt : Assignment n → Bool} (hDAE : IsDirectionalAffineExtractor n d ε DAExt)
    (V : LinearSubspace n) (hdimV : d ≤ subspaceDim V) (s₀ : Assignment n)
    (A : NZDist (Assignment n)) {pMax : ℚ} (hmax : HasMaxProb A pMax) :
    let B : NZDist (Assignment n) :=
      mapDist (fun b => vecXor s₀ b) (unifFinsetDist (subspaceFinset V) (subspaceFinset_nonempty V))
    4 * (tvDist (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist A B))
      (prodDist (unifDist Bool) B)) ^ 2 ≤ 2 * pMax + ε ∧
    (pMax ≤ ε / 2 →
      (tvDist (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist A B))
        (prodDist (unifDist Bool) B) : ℝ) ≤ Real.sqrt ((ε : ℝ) / 2)) := by
  intro B
  have hcol := dae_pair_collision_prob hDAE V hdimV s₀
  have hcard2 : (Fintype.card Bool : ℚ) = 2 := by decide
  have hsq := cl23_lemma28_almost_universal_lhl_sq (fun a b => DAExt (vecXor a b)) B
    (div_nonneg (by linarith) (Nat.cast_nonneg _))
    (fun a₁ a₂ hne => by rw [hcard2]; exact hcol a₁ a₂ hne) A hmax
  rw [hcard2] at hsq
  refine ⟨hsq, fun hp => ?_⟩
  have hsqrt := cl23_lemma28_almost_universal_lhl_sqrt (fun a b => DAExt (vecXor a b)) B hε0
    (fun a₁ a₂ hne => by rw [hcard2]; exact hcol a₁ a₂ hne) A
    (hmax.mono (by rw [hcard2]; exact hp))
  exact hsqrt

/-- **Almost-Affine Seed Extension (`CL23 Corollary 32`):**
For any `IsDirectionalAffineExtractor n d ε DAExt` (`0 ≤ ε`, `1 ≤ d ≤ n`), if `A` and `B` are
independent with `HasMaxProb A (ε / 2)`, `HasMinEntropy B (d - 1)`, and `Supp(B) ⊆ V` for a
subspace `V` with `subspaceDim V ≤ d`, then
`tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) ≤ 2 * √(ε / 2) ≤ 3 * √(ε / 2)`. -/
theorem cl23_cor32_dae_almost_affine {n d : Nat} {ε : ℚ} (hε0 : 0 ≤ ε)
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {DAExt : Assignment n → Bool} (hDAE : IsDirectionalAffineExtractor n d ε DAExt)
    (A B : NZDist (Assignment n)) (V : LinearSubspace n)
    (hA : HasMaxProb A (ε / 2)) (hB : HasMinEntropy B (d - 1))
    (hSuppB : ∀ b : Assignment n, vecZMod b ∉ V → B.p b = 0)
    (hdimV : subspaceDim V ≤ d) :
    (tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) : ℝ) ≤
      2 * Real.sqrt ((ε : ℝ) / 2) ∧
    (tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) : ℝ) ≤
      3 * Real.sqrt ((ε : ℝ) / 2) := by
  classical
  have hsqrt_nn : 0 ≤ Real.sqrt ((ε : ℝ) / 2) := Real.sqrt_nonneg _
  obtain ⟨_, V', _, hVV', _, _, _, hdimV'⟩ :=
    compl_subspaces_extend_of_disjoint hdn ⊥ V (bot_inf_eq V)
      (by rw [subspaceDim_bot]; exact Nat.zero_le _) hdimV
  let V'_set := subspaceFinset V'
  have hV'_ne := subspaceFinset_nonempty V'
  have hV'_card : V'_set.card = 2 ^ d := by
    rw [subspaceFinset_card, hdimV']
  let U_V' : NZDist (Assignment n) := unifFinsetDist V'_set hV'_ne
  have hU_V'_eq : U_V' = mapDist (fun b => vecXor (vecZero n) b) U_V' := by
    ext b; dsimp only [mapDist]
    have hrew : ∀ x : Assignment n,
        (if vecXor (vecZero n) x = b then U_V'.p x else 0) = if x = b then U_V'.p x else 0 :=
      fun x => by simp [vecXor_zero_left]
    simp_rw [hrew, Finset.sum_ite_eq']; simp
  have hB_supp' : ∀ b : Assignment n, b ∉ V'_set → B.p b = 0 := fun b hb =>
    hSuppB b fun hv => hb ((mem_subspaceFinset V' b).mpr (hVV' hv))
  have hB_max : HasMaxProb B (2 / (V'_set.card : ℚ)) := by
    intro b
    rw [hV'_card]
    have hb := hB b
    have hexp : (1 : ℚ) / (2 : ℚ) ^ (d - 1) = 2 / ((2 ^ d : Nat) : ℚ) := by
      rw [show d = (d - 1) + 1 by omega, pow_succ]
      push_cast
      have hne : (2 : ℚ) ^ (d - 1) ≠ 0 := by positivity
      field_simp [hne]
    rwa [← hexp]
  have hU_V'_unif : ∀ y : Assignment n, U_V'.p y =
      if y ∈ V'_set then (1 : ℚ) / (V'_set.card : ℚ) else 0 := fun y => by
    dsimp only [U_V', unifFinsetDist]; rw [one_div]
  have htv_rat : ∀ q : ℚ, Real.sqrt ((ε : ℝ) / 2) < (q : ℝ) →
      tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) ≤ 2 * q := by
    intro q hq
    have hExt_seed : IsStrongSeededExtractorOn (fun a b => DAExt (vecXor a b)) Finset.univ
        U_V' (ε / 2) q := by
      intro A' _ hA'_max
      have h31' := (cl23_lemma31_dae_almost_universal hε0 hDAE V' (by omega)
        (vecZero n) A' hA'_max).2 le_rfl
      rw [← hU_V'_eq] at h31'
      have hrl : (tvDist (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), id ab.2)) (prodDist A' U_V'))
          (prodDist (unifDist Bool) (mapDist id U_V')) : ℝ) ≤ (q : ℝ) := by
        simpa [NisanZuckermanExtractorCore.mapDist_id] using h31'.trans hq.le
      exact_mod_cast hrl
    have hloss := cl23_lemma27_uniform_seed_loss (fun a b => DAExt (vecXor a b))
      Finset.univ V'_set U_V' B hU_V'_unif hB_supp' hB_max hExt_seed (by norm_num)
    have hB_res := hloss A (fun _ h => False.elim (h (Finset.mem_univ _))) hA
    rw [NisanZuckermanExtractorCore.mapDist_id] at hB_res
    have hdp := tvDist_mapDist_le Prod.fst
      (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist A B))
      (prodDist (unifDist Bool) B)
    have hL : mapDist Prod.fst
        (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist A B)) =
        mapDist DAExt (SumsetDist A B) := by
      rw [mapDist_comp]
      ext c
      unfold SumsetDist
      dsimp only [mapDist, prodDist]
      rw [sum_ite_const_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      symm
      rw [Finset.sum_eq_single (xorVec ab.1 ab.2)]
      · simp [xorVec_eq_vecXor]
      · intro x _ hne
        by_cases hc : DAExt x = c <;> simp [hc, ne_comm.mp hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR : mapDist Prod.fst (prodDist (unifDist Bool) B) = unifDist Bool := by
      exact NisanZuckermanExtractorCore.marginalFst_prodDist (unifDist Bool) B
    rw [hL, hR] at hdp
    exact hdp.trans hB_res
  have h2sqrt : (tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) : ℝ) ≤
      2 * Real.sqrt ((ε : ℝ) / 2) := by
    by_contra hgt
    have hlt : Real.sqrt ((ε : ℝ) / 2) <
        (tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) : ℝ) / 2 := by
      linarith [not_le.mp hgt]
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_le : (tvDist (mapDist DAExt (SumsetDist A B)) (unifDist Bool) : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast htv_rat q hq1
    linarith
  exact ⟨h2sqrt, h2sqrt.trans (by linarith)⟩

/-- **Directional Affine Extractor ROLBP Lower Bound (`CL23 Theorem 33`, `[F-CL23-1]` repaired):**
If `DAExt` is an `IsDirectionalAffineExtractor n d ε DAExt` (`|affBias| ≤ ε`, corresponding to
statistical distance `≤ ε / 2`) with `0 ≤ ε` and `d + 2 ≤ n`, then every `IsCL23EdgeReadOnce P`
(and every `IsStronglyReadOnce P`) of size `P.size ≤ ε * 2 ^ (n - d - 2)` satisfies
`tvDist (DAExt(X), P(X)) (U_1, P(X)) ≤ 18 * √(ε / 2) ≤ 27 * √(ε / 2)`, so achieving
`|(1/2) - fnDist DAExt P.eval| > 18 * √(ε / 2)` (or `> 27 * √(ε / 2)`) requires
`ε * 2 ^ (n - d - 2) < P.size` (repairing the printed `ε * 2 ^ (n - d - 1)` slip). -/
theorem cl23_thm33_dae_rolbp_lb {n d : Nat} {ε : ℚ} (hε0 : 0 ≤ ε) (hd : d + 2 ≤ n)
    {DAExt : Assignment n → Bool} (hDAE : IsDirectionalAffineExtractor n d ε DAExt)
    {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (hSize : (P.size : ℚ) ≤ ε * (2 ^ (n - d - 2) : ℚ)) :
    (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) ≤
      18 * Real.sqrt ((ε : ℝ) / 2) ∧
    (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) ≤
      27 * Real.sqrt ((ε : ℝ) / 2) ∧
    |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)| ≤ 18 * Real.sqrt ((ε : ℝ) / 2) ∧
    |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)| ≤ 27 * Real.sqrt ((ε : ℝ) / 2) := by
  have hsqrt_nn : 0 ≤ Real.sqrt ((ε : ℝ) / 2) := Real.sqrt_nonneg _
  have hε_pos : 0 < ε := by
    by_contra hnot
    have hle0 : ε ≤ 0 := not_lt.mp hnot
    have heq0 : ε = 0 := le_antisymm hle0 hε0
    rw [heq0, zero_mul] at hSize
    have hps : (1 : ℚ) ≤ (P.size : ℚ) := by exact_mod_cast P.nonempty
    linarith
  have hcore_real :
      (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
        (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) ≤
        18 * Real.sqrt ((ε : ℝ) / 2) := by
    by_cases hd0 : d = 0
    · subst hd0
      have ha_ne : (fun _ : Fin n => true) ≠ vecZero n := by
        intro h
        have h0 := congrFun h ⟨0, by omega⟩
        simp [vecZero] at h0
      have hba := hDAE (fun _ => true) ha_ne ⊥ (vecZero n) (by simp)
      have h1_le_eps : (1 : ℚ) ≤ ε := by
        have heq : affBias (dirDeriv (fun _ => true) DAExt) ⊥ (vecZero n) =
            boolSign ℚ (dirDeriv (fun _ => true) DAExt) (vecZero n) := by
          rw [affBias_eq_avg]
          have hbot_eq : ∀ u : Assignment (subspaceDim (⊥ : LinearSubspace n)),
              boolSign ℚ (dirDeriv (fun _ => true) DAExt)
                (vecXor (vecZero n) (subspaceEmbed (⊥ : LinearSubspace n) u)) =
              boolSign ℚ (dirDeriv (fun _ => true) DAExt) (vecZero n) := by
            intro u
            have hmem : vecZMod (subspaceEmbed (⊥ : LinearSubspace n) u) ∈ (⊥ : LinearSubspace n) :=
              vecZMod_subspaceEmbed_mem ⊥ u
            rw [Submodule.mem_bot] at hmem
            have hz0 : subspaceEmbed (⊥ : LinearSubspace n) u = vecZero n := by
              apply vecZMod_injective; rwa [vecZMod_zero]
            rw [hz0, vecXor_zero_right]
          rw [Finset.sum_congr rfl fun u _ => hbot_eq u, Finset.sum_const, Finset.card_univ,
            card_assignment, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        rw [heq] at hba
        have habs : |boolSign ℚ (dirDeriv (fun _ => true) DAExt) (vecZero n)| = 1 := by
          dsimp only [boolSign]
          exact PNP.XORCommFourierSparsityCore.abs_walshSignF_rat _
        linarith
      have htv1 : (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
          (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) ≤ 1 := by
        exact_mod_cast tvDist_le_one _ _
      have hsqrt_ge : (1 : ℝ) ≤ 18 * Real.sqrt ((ε : ℝ) / 2) := by
        have he_q : (1 / 2 : ℚ) ≤ ε / 2 := by linarith
        have he_r : (1 / 2 : ℝ) ≤ (ε : ℝ) / 2 := by
          have hc : ((1 / 2 : ℚ) : ℝ) ≤ ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast he_q
          simpa using hc
        have hsq : (1 / 324 : ℝ) ≤ (ε : ℝ) / 2 := by linarith
        have h1 : (1 / 18 : ℝ) ≤ Real.sqrt ((ε : ℝ) / 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 18)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      exact htv1.trans hsqrt_ge
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hk2_le : (d - 1) + 1 ≤ n := by omega
      have hp1 : (0 : ℚ) < ε / 2 := by linarith
      have hSize_pow : 2 ≤ (ε / 2) * (2 ^ (n - ((d - 1) + 1)) : ℚ) := by
        rw [show n - ((d - 1) + 1) = (n - d - 2) + 2 by omega, pow_add]
        have hps : (1 : ℚ) ≤ (P.size : ℚ) := by exact_mod_cast P.nonempty
        linarith [hSize, hps]
      have hSize_cut :
          (max 1 (2 * P.numInner) : ℚ) * (2 ^ ((d - 1) + 1) : ℚ) / (2 ^ n : ℚ) ≤ ε / 2 := by
        have hmax_le : (max 1 (2 * P.numInner) : ℚ) ≤ 2 * (P.size : ℚ) := by
          have hp := P.nonempty
          have h1 : max 1 (2 * P.numInner) ≤ 2 * P.size := by
            dsimp only [LinearBP.size] at hp ⊢; omega
          exact_mod_cast h1
        have h2n_eq : (2 : ℚ) ^ n = (2 : ℚ) ^ ((d - 1) + 1) * (2 : ℚ) ^ (n - d - 2) * 4 := by
          have hexp : ((d - 1) + 1) + (n - d - 2) + 2 = n := by omega
          nth_rw 1 [← hexp, pow_add, pow_add]
          norm_num
        have h2d_ne : (2 : ℚ) ^ ((d - 1) + 1) ≠ 0 := by positivity
        have h2nd_ne : (2 : ℚ) ^ (n - d - 2) ≠ 0 := by positivity
        calc (max 1 (2 * P.numInner) : ℚ) * (2 ^ ((d - 1) + 1) : ℚ) / (2 ^ n : ℚ)
            ≤ (2 * (P.size : ℚ)) * (2 ^ ((d - 1) + 1) : ℚ) / (2 ^ n : ℚ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmax_le (by positivity)) (by positivity)
          _ ≤ (2 * (ε * (2 ^ (n - d - 2) : ℚ))) * (2 ^ ((d - 1) + 1) : ℚ) / (2 ^ n : ℚ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [hSize]) (by positivity)) (by positivity)
          _ = ε / 2 := by
              rw [h2n_eq]
              field_simp [h2d_ne, h2nd_ne]
              ring
      have hrat_bound : ∀ q : ℚ, 2 * Real.sqrt ((ε : ℝ) / 2) < (q : ℝ) →
          tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
            (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) ≤ 9 * q := by
        intro q hq
        have hq0 : 0 ≤ q := by
          have : (0 : ℝ) ≤ (q : ℝ) := (mul_nonneg (by norm_num) hsqrt_nn).trans hq.le
          exact_mod_cast this
        refine (cl23_sumset_almost_affine_rational_core hk2_le hp1 hq0 DAExt
          (fun A B _ VB hA hB _ hBs hdimV _ => ?_) hRO hSize_pow hSize_cut).1
        have hB_min : HasMinEntropy B (d - 1) := hB
        have hdimV' : subspaceDim VB ≤ d := by omega
        have h32 := (cl23_cor32_dae_almost_affine hε0 hd1 (by omega) hDAE A B VB hA hB_min hBs hdimV').1
        exact_mod_cast h32.trans hq.le
      by_contra hgt
      have hlt : 2 * Real.sqrt ((ε : ℝ) / 2) <
          (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
            (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) / 9 := by
        linarith [not_le.mp hgt]
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq_le :
          (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
            (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) ≤ 9 * (q : ℝ) := by
        exact_mod_cast hrat_bound q hq1
      linarith
  have habs_q : |(1 / 2 : ℚ) - fnDist DAExt P.eval| ≤
      tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
        (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) :=
    abs_half_sub_fnDist_le_tvDist DAExt P.eval
  have habs_r : |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)| ≤
      (tvDist (mapDist (fun x => (DAExt x, P.eval x)) (unifDist (Assignment n)))
        (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment n)))) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr habs_q
    simpa [Rat.cast_abs, Rat.cast_sub, Rat.cast_div] using h
  refine ⟨hcore_real, hcore_real.trans (by linarith), habs_r.trans hcore_real,
    (habs_r.trans hcore_real).trans (by linarith)⟩

/-- **Contrapositive Size Lower Bound for `CL23 Theorem 33` (`[F-CL23-1]`):**
Any `IsCL23EdgeReadOnce P` (including any `IsStronglyReadOnce P`) achieving
`|(1/2) - fnDist DAExt P.eval| > 18 * √(ε / 2)` (or `> 27 * √(ε / 2)`) against a
`(d, ε)`-directional affine extractor (`d + 2 ≤ n`) must have `ε * 2 ^ (n - d - 2) < P.size`. -/
theorem cl23_thm33_size_gt {n d : Nat} {ε : ℚ} (hε0 : 0 ≤ ε) (hd : d + 2 ≤ n)
    {DAExt : Assignment n → Bool} (hDAE : IsDirectionalAffineExtractor n d ε DAExt)
    {P : LinearBP n} (hRO : IsCL23EdgeReadOnce P)
    (hAdv : 18 * Real.sqrt ((ε : ℝ) / 2) < |(1 / 2 : ℝ) - (fnDist DAExt P.eval : ℝ)|) :
    ε * (2 ^ (n - d - 2) : ℚ) < (P.size : ℚ) := by
  by_contra hle
  have h1 := (cl23_thm33_dae_rolbp_lb hε0 hd hDAE hRO (not_lt.mp hle)).2.2.1
  linarith

/-- **Explicit Cubic-Trace ROLBP Lower Bound (`CL23 Corollary 35`):**
Instantiating `CL23 Theorem 33` with `gpt22_thm15_cubic_trace_dae` gives an explicit function
`cubicTraceDAE k hk : Assignment (3 * k) → Bool` (reusing `GPT22`) against which every
`IsCL23EdgeReadOnce P` of size `P.size ≤ 2 ^ (k - 2 * c - 2)` (`2 * c + 2 ≤ k`, matching
`c + 2 ≤ k` under `ε = 2^(-c)`) has distinguishing advantage at most
`18 / √(2^(c+1)) ≤ 27 / √(2^(c+1))`. -/
theorem cl23_cor35_cubic_trace_rolbp_lb (k c : Nat) (hk : 1 ≤ k) (hc : c + 2 ≤ k)
    {P : LinearBP (3 * k)} (hRO : IsCL23EdgeReadOnce P)
    (hSize : (P.size : ℚ) ≤ ((2 : ℚ) ^ c)⁻¹ * (2 ^ (k - c - 2) : ℚ)) :
    (tvDist (mapDist (fun x => (cubicTraceDAE k hk x, P.eval x)) (unifDist (Assignment (3 * k))))
      (prodDist (unifDist Bool) (mapDist P.eval (unifDist (Assignment (3 * k))))) : ℝ) ≤
      18 / Real.sqrt ((2 : ℝ) ^ (c + 1)) ∧
    |(1 / 2 : ℝ) - (fnDist (cubicTraceDAE k hk) P.eval : ℝ)| ≤
      27 / Real.sqrt ((2 : ℝ) ^ (c + 1)) := by
  have hε0 : (0 : ℚ) ≤ ((2 : ℚ) ^ c)⁻¹ := by positivity
  have hd : (2 * k + c) + 2 ≤ 3 * k := by omega
  have hDAE := gpt22_thm15_cubic_trace_dae k hk c
  have hSize' : (P.size : ℚ) ≤ ((2 : ℚ) ^ c)⁻¹ * (2 ^ (3 * k - (2 * k + c) - 2) : ℚ) := by
    rwa [show 3 * k - (2 * k + c) - 2 = k - c - 2 by omega]
  have hlb := cl23_thm33_dae_rolbp_lb hε0 hd hDAE hRO hSize'
  have hsqrt_eq : Real.sqrt (((((2 : ℚ) ^ c)⁻¹ : ℚ) : ℝ) / 2) =
      1 / Real.sqrt ((2 : ℝ) ^ (c + 1)) := by
    have hinv : ((((2 : ℚ) ^ c)⁻¹ : ℚ) : ℝ) / 2 = ((2 : ℝ) ^ (c + 1))⁻¹ := by
      push_cast; rw [pow_succ]; ring
    rw [hinv, Real.sqrt_inv, one_div]
  refine ⟨?_, ?_⟩
  · have h1 := hlb.1; rw [hsqrt_eq, mul_one_div] at h1; exact h1
  · have h2 := hlb.2.2.2; rw [hsqrt_eq, mul_one_div] at h2; exact h2

/-- **Contrapositive Exponential Size Lower Bound for `cubicTraceDAE` (`CL23 Corollary 35`):**
Choosing `c = (k - 2) / 3` (`3 * c + 2 ≤ k`, so `k - 2 * c - 2 ≥ c`), every
`IsCL23EdgeReadOnce P` achieving correlation `> 27 / √(2 ^ ((k - 2) / 3 + 1))` against
`cubicTraceDAE k hk` on `3 * k` bits requires `P.size > 2 ^ ((k - 2) / 3)`. -/
theorem cl23_cor35_cubic_trace_size_gt (k : Nat) (hk : 2 ≤ k)
    {P : LinearBP (3 * k)} (hRO : IsCL23EdgeReadOnce P)
    (hAdv : 27 / Real.sqrt ((2 : ℝ) ^ ((k - 2) / 3 + 1)) <
      |(1 / 2 : ℝ) - (fnDist (cubicTraceDAE k (by omega)) P.eval : ℝ)|) :
    2 ^ ((k - 2) / 3) < P.size := by
  let c : Nat := (k - 2) / 3
  have hck : 2 * c + 2 ≤ k := by dsimp only [c]; omega
  have hc : c + 2 ≤ k := by omega
  by_contra hle
  have hps : P.size ≤ 2 ^ ((k - 2) / 3) := not_lt.mp hle
  have hSize : (P.size : ℚ) ≤ ((2 : ℚ) ^ c)⁻¹ * (2 ^ (k - c - 2) : ℚ) := by
    have hpow_le : (2 : ℚ) ^ c ≤ (2 : ℚ) ^ (k - 2 * c - 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by dsimp only [c]; omega)
    have h2c : (2 : ℚ) ^ c ≠ 0 := by positivity
    have hmul : (P.size : ℚ) ≤ (2 : ℚ) ^ (k - 2 * c - 2) := by
      exact le_trans (by exact_mod_cast hps) hpow_le
    have heq : ((2 : ℚ) ^ c)⁻¹ * (2 ^ (k - c - 2) : ℚ) = (2 : ℚ) ^ (k - 2 * c - 2) := by
      have hexp : k - c - 2 = c + (k - 2 * c - 2) := by omega
      rw [hexp, pow_add]
      field_simp [h2c]
    rwa [heq]
  have hlb := (cl23_cor35_cubic_trace_rolbp_lb k c (by omega) hc hRO hSize).2
  linarith

end DirectionalAffineLowerBounds

/-! ## Section 4: Sharp 2-Bit Non-Malleability Identity & Theorem 51 (`CL23 Appendix B`) -/

section NonMalleableAppendixB

/-- **Sharp 2-Bit Pairwise Independence Identity (`CL23 Lemma 52`, `[F-CL23-3]` repaired):**
For every distribution `D : NZDist (Bool × Bool)`,
`tvDist D (prodDist (unifDist Bool) (marginalSnd D))` equals *exactly*
`max (tvDist (marginalFst D) (unifDist Bool)) (tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool))`,
improving the naive `O(ε)` sum bound to a tight factor `1`. -/
theorem cl23_appB_lemma52_exact (D : NZDist (Bool × Bool)) :
    tvDist D (prodDist (unifDist Bool) (marginalSnd D)) =
      max (tvDist (marginalFst D) (unifDist Bool))
        (tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool)) := by
  let p00 := D.p (false, false)
  let p10 := D.p (true, false)
  let p01 := D.p (false, true)
  let p11 := D.p (true, true)
  have hsum : p00 + p10 + p01 + p11 = 1 := by
    have hs := D.sum_one
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hs
    dsimp only [p00, p10, p01, p11]
    linarith
  have hm0 : (marginalSnd D).p false = p00 + p10 := by
    rw [marginalSnd_apply, Fintype.sum_bool]; dsimp only [p00, p10]; ring
  have hm1 : (marginalSnd D).p true = p01 + p11 := by
    rw [marginalSnd_apply, Fintype.sum_bool]; dsimp only [p01, p11]; ring
  have hf0 : (marginalFst D).p false = p00 + p01 := by
    rw [marginalFst_apply, Fintype.sum_bool]; dsimp only [p00, p01]; ring
  have hf1 : (marginalFst D).p true = p10 + p11 := by
    rw [marginalFst_apply, Fintype.sum_bool]; dsimp only [p10, p11]; ring
  have hx0 : (mapDist (fun ww : Bool × Bool => xor ww.1 ww.2) D).p false = p00 + p11 := by
    dsimp only [mapDist]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only [p00, p11]; simp; ring
  have hx1 : (mapDist (fun ww : Bool × Bool => xor ww.1 ww.2) D).p true = p01 + p10 := by
    dsimp only [mapDist]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only [p01, p10]; simp; ring
  let a : ℚ := p00 - p10
  let b : ℚ := p01 - p11
  have h12 : (((2 : Nat) : ℚ)⁻¹) = (1 / 2 : ℚ) := by norm_num
  have htv_lhs : tvDist D (prodDist (unifDist Bool) (marginalSnd D)) = (|a| + |b|) / 2 := by
    unfold tvDist l1Dist
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [prodDist_apply, unifDist_apply, hm0, hm1, Fintype.card_bool, h12]
    have ha0 : p00 - 1 / 2 * (p00 + p10) = a / 2 := by dsimp only [a]; ring
    have ha1 : p10 - 1 / 2 * (p00 + p10) = -(a / 2) := by dsimp only [a]; ring
    have hb0 : p01 - 1 / 2 * (p01 + p11) = b / 2 := by dsimp only [b]; ring
    have hb1 : p11 - 1 / 2 * (p01 + p11) = -(b / 2) := by dsimp only [b]; ring
    change 1 / 2 * (|p11 - 1 / 2 * (p01 + p11)| + |p10 - 1 / 2 * (p00 + p10)| +
      (|p01 - 1 / 2 * (p01 + p11)| + |p00 - 1 / 2 * (p00 + p10)|)) = (|a| + |b|) / 2
    rw [ha0, ha1, hb0, hb1, abs_neg, abs_neg]
    have ha_div : |a / 2| = |a| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    have hb_div : |b / 2| = |b| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    rw [ha_div, hb_div]
    ring
  have htv_fst : tvDist (marginalFst D) (unifDist Bool) = |a + b| / 2 := by
    unfold tvDist l1Dist
    rw [Fintype.sum_bool]
    simp only [unifDist_apply, hf0, hf1, Fintype.card_bool, h12]
    have h0 : p00 + p01 - 1 / 2 = (a + b) / 2 := by dsimp only [a, b]; linarith
    have h1 : p10 + p11 - 1 / 2 = -((a + b) / 2) := by dsimp only [a, b]; linarith
    rw [h0, h1, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    ring
  have htv_xor : tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool) = |a - b| / 2 := by
    unfold tvDist l1Dist
    rw [Fintype.sum_bool]
    simp only [unifDist_apply, hx0, hx1, Fintype.card_bool, h12]
    have h0 : p00 + p11 - 1 / 2 = (a - b) / 2 := by dsimp only [a, b]; linarith
    have h1 : p01 + p10 - 1 / 2 = -((a - b) / 2) := by dsimp only [a, b]; linarith
    rw [h0, h1, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    ring
  rw [htv_lhs, htv_fst, htv_xor]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · refine le_trans ?_ (le_max_left _ _)
      rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith)]
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith)]
      linarith
    · refine le_trans ?_ (le_max_left _ _)
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
  · exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
  · exact div_le_div_of_nonneg_right (abs_sub a b) (by norm_num)

/-- **Sharp `1 * ε` Correlated-Bit Bound (`CL23 Lemma 52`):**
If both `W₁` and `W₁ ⊕ W₂` are `ε`-close to uniform on `Bool`, then `(W₁, W₂)` is `1 * ε`-close
to `(U_1, W₂)` (sharp factor `1`). -/
theorem cl23_appB_lemma52_sharp_bound {ε₁ ε₂ : ℚ} (D : NZDist (Bool × Bool))
    (hFst : tvDist (marginalFst D) (unifDist Bool) ≤ ε₁)
    (hXor : tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool) ≤ ε₂) :
    tvDist D (prodDist (unifDist Bool) (marginalSnd D)) ≤ max ε₁ ε₂ := by
  rw [cl23_appB_lemma52_exact D]
  exact max_le_max hFst hXor

/-- **Directional Affine Extractors Are Affine-Tampering Non-Malleable (`CL23 Theorem 51`):**
Let `DAExt` satisfy `IsDirectionalAffineExtractor n d ε DAExt` with `0 ≤ ε ≤ 1` and
`1 ≤ ε * 2 ^ d` (`d ≥ log₂(1/ε)`). For every affine subspace `s₀ + V` (`subspaceDim V ≥ d`) and
every nonzero shift `a ≠ 0`, setting `X := U_{s₀ + V}` and `X' := X ⊕ a`, the joint pair
`(DAExt X, DAExt X')` has statistical distance at most `1 * √ε` from `(U_1, DAExt X')`. -/
theorem cl23_appB_thm51_dae_nonmalleable {n d : Nat} {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlog : 1 ≤ ε * (2 ^ d : ℚ))
    {DAExt : Assignment n → Bool} (hDAE : IsDirectionalAffineExtractor n d ε DAExt)
    (V : LinearSubspace n) (hdimV : d ≤ subspaceDim V) (s₀ a : Assignment n) (ha : a ≠ vecZero n) :
    let X : NZDist (Assignment n) :=
      mapDist (fun b => vecXor s₀ b) (unifFinsetDist (subspaceFinset V) (subspaceFinset_nonempty V))
    let D : NZDist (Bool × Bool) := mapDist (fun x => (DAExt x, DAExt (vecXor x a))) X
    (tvDist D (prodDist (unifDist Bool) (marginalSnd D)) : ℝ) ≤ Real.sqrt (ε : ℝ) := by
  classical
  intro X D
  let VB_set := subspaceFinset V
  have hVB_ne := subspaceFinset_nonempty V
  let U_V : NZDist (Assignment n) := unifFinsetDist VB_set hVB_ne
  have hV_card : VB_set.card = 2 ^ subspaceDim V := subspaceFinset_card V
  have hSum_UU : SumsetDist U_V U_V = U_V := by
    ext z
    unfold SumsetDist
    dsimp only [mapDist, prodDist, U_V, unifFinsetDist]
    rw [Fintype.sum_prod_type]
    by_cases hz : z ∈ VB_set
    · have hzV : vecZMod z ∈ V := (mem_subspaceFinset V z).mp hz
      have hrow : ∀ v1 : Assignment n, (∑ v2 : Assignment n,
          if xorVec v1 v2 = z then
            (if v1 ∈ VB_set then ((VB_set.card : ℚ))⁻¹ else 0) *
              (if v2 ∈ VB_set then ((VB_set.card : ℚ))⁻¹ else 0)
          else 0) = if v1 ∈ VB_set then ((VB_set.card : ℚ))⁻¹ * ((VB_set.card : ℚ))⁻¹ else 0 := by
        intro v1
        by_cases hv1 : v1 ∈ VB_set
        · simp only [hv1, ↓reduceIte]
          have hv1V : vecZMod v1 ∈ V := (mem_subspaceFinset V v1).mp hv1
          have hxorV : vecZMod (vecXor v1 z) ∈ V := by
            rw [vecZMod_xor]; exact V.add_mem hv1V hzV
          have hxz_mem : vecXor v1 z ∈ VB_set := (mem_subspaceFinset V _).mpr hxorV
          have hr : ∀ v2 : Assignment n, (if xorVec v1 v2 = z then
              ((VB_set.card : ℚ))⁻¹ * (if v2 ∈ VB_set then ((VB_set.card : ℚ))⁻¹ else 0) else 0) =
              if v2 = vecXor v1 z then ((VB_set.card : ℚ))⁻¹ * ((VB_set.card : ℚ))⁻¹ else 0 := by
            intro v2
            by_cases hv2 : v2 = vecXor v1 z
            · subst hv2
              have hx : xorVec v1 (vecXor v1 z) = z := by
                rw [xorVec_eq_vecXor, vecXor_cancel_left]
              simp [hx, hxz_mem]
            · have hx : xorVec v1 v2 ≠ z := by
                intro h
                apply hv2
                rw [← h, xorVec_eq_vecXor, vecXor_cancel_left]
              simp [hx, hv2]
          simp_rw [hr, Finset.sum_ite_eq']; simp
        · simp [hv1]
      simp_rw [hrow, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v1 : Assignment n => v1 ∈ VB_set) = VB_set := by ext; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul]
      simp only [hz, ↓reduceIte]
      have hcard_ne : (VB_set.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hVB_ne.card_pos)
      field_simp [hcard_ne]
    · simp only [hz, ↓reduceIte]
      refine Finset.sum_eq_zero fun v1 _ => Finset.sum_eq_zero fun v2 _ => ?_
      by_cases hx : xorVec v1 v2 = z
      · have hnot : ¬ (v1 ∈ VB_set ∧ v2 ∈ VB_set) := fun ⟨h1, h2⟩ => by
          apply hz; refine (mem_subspaceFinset V z).mpr ?_
          rw [← hx, xorVec_eq_vecXor, vecZMod_xor]
          exact V.add_mem ((mem_subspaceFinset V v1).mp h1) ((mem_subspaceFinset V v2).mp h2)
        by_cases h1 : v1 ∈ VB_set <;> by_cases h2 : v2 ∈ VB_set
        · exact absurd ⟨h1, h2⟩ hnot
        · simp [h1, h2, hx]
        · simp [h1, h2, hx]
        · simp [h1, h2, hx]
      · simp [hx]
  have hXp : ∀ x : Assignment n, X.p x = U_V.p (vecXor s₀ x) := by
    intro x
    dsimp only [X, mapDist]
    change (∑ b : Assignment n, if vecXor s₀ b = x then U_V.p b else 0) = U_V.p (vecXor s₀ x)
    have hrew : ∀ b : Assignment n, (if vecXor s₀ b = x then U_V.p b else 0) =
        if b = vecXor s₀ x then U_V.p b else 0 := fun b => by
      by_cases hb : b = vecXor s₀ x
      · subst hb; simp [vecXor_cancel_left]
      · have hx : vecXor s₀ b ≠ x := fun h => hb (by rw [← h, vecXor_cancel_left])
        simp [hb, hx]
    simp_rw [hrew, Finset.sum_ite_eq']; simp
  have hSum_XU : SumsetDist X U_V = X := by
    ext z
    have hL : (SumsetDist X U_V).p z =
        ∑ v2 : Assignment n, U_V.p (vecXor s₀ (vecXor z v2)) * U_V.p v2 := by
      unfold SumsetDist
      dsimp only [mapDist, prodDist]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v2 _ => ?_
      have hrew : ∀ x : Assignment n,
          (if xorVec x v2 = z then X.p x * U_V.p v2 else 0) =
          if x = vecXor z v2 then U_V.p (vecXor s₀ (vecXor z v2)) * U_V.p v2 else 0 := by
        intro x
        by_cases hx : x = vecXor z v2
        · subst hx
          have hxv : xorVec (vecXor z v2) v2 = z := by
            rw [xorVec_eq_vecXor, vecXor_assoc, vecXor_self, vecXor_zero_right]
          simp [hxv, hXp]
        · have hxv : xorVec x v2 ≠ z := fun h => hx (by
            rw [← h, xorVec_eq_vecXor, vecXor_assoc, vecXor_self, vecXor_zero_right])
          simp [hx, hxv]
      simp_rw [hrew, Finset.sum_ite_eq']; simp
    have hR : X.p z = ∑ v2 : Assignment n, U_V.p (vecXor s₀ (vecXor z v2)) * U_V.p v2 := by
      rw [hXp z]
      nth_rw 1 [← hSum_UU]
      unfold SumsetDist
      dsimp only [mapDist, prodDist]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v2 _ => ?_
      have hrew : ∀ v1 : Assignment n,
          (if xorVec v1 v2 = vecXor s₀ z then U_V.p v1 * U_V.p v2 else 0) =
          if v1 = vecXor s₀ (vecXor z v2) then
            U_V.p (vecXor s₀ (vecXor z v2)) * U_V.p v2 else 0 := by
        intro v1
        by_cases hv : v1 = vecXor s₀ (vecXor z v2)
        · subst hv
          have hxv : xorVec (vecXor s₀ (vecXor z v2)) v2 = vecXor s₀ z := by
            rw [xorVec_eq_vecXor, vecXor_assoc, vecXor_assoc, vecXor_self, vecXor_zero_right]
          simp [hxv]
        · have hxv : xorVec v1 v2 ≠ vecXor s₀ z := fun h => hv (by
            have h1 : vecXor (xorVec v1 v2) v2 = vecXor (vecXor s₀ z) v2 := congrFun (congrArg vecXor h) _
            rw [xorVec_eq_vecXor, vecXor_assoc, vecXor_self, vecXor_zero_right] at h1
            rw [h1, vecXor_assoc])
          simp [hv, hxv]
      simp_rw [hrew, Finset.sum_ite_eq']; simp
    rw [hL, hR]
  have hX_max : HasMaxProb X ε := by
    intro x
    rw [hXp]
    have h1 := unifFinsetDist_hasMaxProb VB_set hVB_ne (vecXor s₀ x)
    rw [hV_card] at h1
    have hpow : (2 : ℚ) ^ d ≤ (2 : ℚ) ^ subspaceDim V := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hdimV
    have hinv : ((2 ^ subspaceDim V : Nat) : ℚ)⁻¹ ≤ ((2 : ℚ) ^ d)⁻¹ := by
      push_cast
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hpow
    have hinv2 : ((2 : ℚ) ^ d)⁻¹ ≤ ε := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      exact hlog
    exact h1.trans (hinv.trans hinv2)
  have hU_V_eq : U_V = mapDist (fun b => vecXor (vecZero n) b) U_V := by
    ext b; dsimp only [mapDist]
    have hrew : ∀ x : Assignment n,
        (if vecXor (vecZero n) x = b then U_V.p x else 0) = if x = b then U_V.p x else 0 :=
      fun x => by simp [vecXor_zero_left]
    simp_rw [hrew, Finset.sum_ite_eq']; simp
  have h31 := (cl23_lemma31_dae_almost_universal hε0 hDAE V hdimV (vecZero n) X hX_max).1
  rw [← hU_V_eq] at h31
  have hdp := tvDist_mapDist_le Prod.fst
    (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist X U_V))
    (prodDist (unifDist Bool) U_V)
  have hL_fst : mapDist Prod.fst
      (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist X U_V)) =
      marginalFst D := by
    have h1 : mapDist Prod.fst
        (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist X U_V)) =
        mapDist DAExt (SumsetDist X U_V) := by
      rw [mapDist_comp]
      ext c
      unfold SumsetDist
      dsimp only [mapDist, prodDist]
      rw [sum_ite_const_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      symm
      rw [Finset.sum_eq_single (xorVec ab.1 ab.2)]
      · simp [xorVec_eq_vecXor]
      · intro x _ hne
        by_cases hc : DAExt x = c <;> simp [hc, ne_comm.mp hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : marginalFst D = mapDist DAExt X := by
      ext b
      rw [marginalFst_apply, Fintype.sum_bool]
      dsimp only [D, mapDist]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : DAExt x = b
      · by_cases hxa : DAExt (vecXor x a) = true
        · simp [hx, hxa]
        · have hxaf : DAExt (vecXor x a) = false := Bool.eq_false_iff.mpr hxa
          simp [hx, hxaf]
      · by_cases hxa : DAExt (vecXor x a) = true
        · simp [hx, hxa]
        · have hxaf : DAExt (vecXor x a) = false := Bool.eq_false_iff.mpr hxa
          simp [hx, hxaf]
    rw [h1, hSum_XU, h2]
  have hR_fst : mapDist Prod.fst (prodDist (unifDist Bool) U_V) = unifDist Bool :=
    NisanZuckermanExtractorCore.marginalFst_prodDist (unifDist Bool) U_V
  rw [hL_fst, hR_fst] at hdp
  have ht1_sq : (tvDist (marginalFst D) (unifDist Bool)) ^ 2 ≤ ε := by
    have hsq : tvDist (marginalFst D) (unifDist Bool) ^ 2 ≤
        tvDist (mapDist (fun ab => (DAExt (vecXor ab.1 ab.2), ab.2)) (prodDist X U_V))
          (prodDist (unifDist Bool) U_V) ^ 2 := by
      have h0 := tvDist_nonneg (marginalFst D) (unifDist Bool)
      nlinarith [hdp, h0]
    linarith [h31, hsq]
  have ht1_real : (tvDist (marginalFst D) (unifDist Bool) : ℝ) ≤ Real.sqrt (ε : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast ht1_sq
  have ht2_q : tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool) ≤ ε / 2 := by
    have hD_xor : mapDist (fun ww : Bool × Bool => xor ww.1 ww.2) D =
        mapDist (dirDeriv a DAExt) X := by
      dsimp only [D]
      rw [mapDist_comp]
      congr 1; funext x; exact Bool.xor_comm _ _
    rw [hD_xor]
    have hsum_sign : (mapDist (dirDeriv a DAExt) X).p false -
        (mapDist (dirDeriv a DAExt) X).p true = affBias (dirDeriv a DAExt) V s₀ := by
      have hp_eq : ∀ b : Bool, (mapDist (dirDeriv a DAExt) X).p b =
          ((2 ^ subspaceDim V : ℚ))⁻¹ * ∑ u : Assignment (subspaceDim V),
            if dirDeriv a DAExt (vecXor s₀ (subspaceEmbed V u)) = b then (1 : ℚ) else 0 := by
        intro b
        dsimp only [mapDist]
        have hX_ind : ∀ x : Assignment n, X.p x =
            if vecZMod (vecXor s₀ x) ∈ V then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0 := by
          intro x
          rw [hXp x]
          dsimp only [U_V, unifFinsetDist]
          by_cases hx : vecXor s₀ x ∈ VB_set
          · have hv : vecZMod (vecXor s₀ x) ∈ V := (mem_subspaceFinset V _).mp hx
            rw [hV_card] at *
            push_cast
            simp only [hx, hv, ↓reduceIte]
          · have hv : vecZMod (vecXor s₀ x) ∉ V := fun hm =>
              hx ((mem_subspaceFinset V _).mpr hm)
            simp only [hx, hv, ↓reduceIte]
        have hrew : ∀ x : Assignment n,
            (if dirDeriv a DAExt x = b then X.p x else 0) =
            if vecZMod (vecXor s₀ x) ∈ V then
              (if dirDeriv a DAExt x = b then ((2 ^ subspaceDim V : ℚ))⁻¹ else 0)
            else 0 := fun x => by
          rw [hX_ind]
          by_cases hx : vecZMod (vecXor s₀ x) ∈ V
          · simp only [hx, ↓reduceIte]
          · simp only [hx, ↓reduceIte, ite_self]
        rw [Finset.sum_congr rfl fun x _ => hrew x, ← Finset.sum_filter]
        have hf_img : Finset.univ.filter (fun x : Assignment n => vecZMod (vecXor s₀ x) ∈ V) =
            Finset.univ.image (fun u : Assignment (subspaceDim V) =>
              vecXor s₀ (subspaceEmbed V u)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            mem_subspace_iff_exists_subspaceEmbed]
          constructor
          · rintro ⟨u, hu⟩
            refine ⟨u, ?_⟩
            rw [hu, vecXor_cancel_left]
          · rintro ⟨u, rfl⟩
            refine ⟨u, ?_⟩
            rw [vecXor_cancel_left]
        have hinj : ∀ u₁ ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
            ∀ u₂ ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
            vecXor s₀ (subspaceEmbed V u₁) = vecXor s₀ (subspaceEmbed V u₂) → u₁ = u₂ :=
          fun u₁ _ u₂ _ h => subspaceEmbed_injective V (by
            have h1 := congrArg (vecXor s₀) h
            simpa [vecXor_cancel_left] using h1)
        rw [hf_img, Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      rw [hp_eq false, hp_eq true, affBias_eq_avg, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hder : dirDeriv a DAExt (vecXor s₀ (subspaceEmbed V u)) = true
      · simp [hder, boolSign, PNP.XORCommFourierSparsityCore.walshSignF]
      · have hderf : dirDeriv a DAExt (vecXor s₀ (subspaceEmbed V u)) = false :=
          Bool.eq_false_iff.mpr hder
        simp [hderf, boolSign, PNP.XORCommFourierSparsityCore.walshSignF]
    have hsum1 : (mapDist (dirDeriv a DAExt) X).p false +
        (mapDist (dirDeriv a DAExt) X).p true = 1 := by
      have h := (mapDist (dirDeriv a DAExt) X).sum_one
      rw [Fintype.sum_bool, add_comm] at h
      exact h
    have htv_half : tvDist (mapDist (dirDeriv a DAExt) X) (unifDist Bool) =
        |affBias (dirDeriv a DAExt) V s₀| / 2 := by
      unfold tvDist l1Dist
      rw [Fintype.sum_bool]
      simp only [unifDist_apply, Fintype.card_bool]
      have h12 : (((2 : Nat) : ℚ)⁻¹) = (1 / 2 : ℚ) := by norm_num
      have h0 : (mapDist (dirDeriv a DAExt) X).p false - 1 / 2 =
          affBias (dirDeriv a DAExt) V s₀ / 2 := by linarith
      have h1 : (mapDist (dirDeriv a DAExt) X).p true - 1 / 2 =
          -(affBias (dirDeriv a DAExt) V s₀ / 2) := by linarith
      change (1 / 2 : ℚ) * (|(mapDist (dirDeriv a DAExt) X).p true - ((2 : Nat) : ℚ)⁻¹| +
        |(mapDist (dirDeriv a DAExt) X).p false - ((2 : Nat) : ℚ)⁻¹|) =
        |affBias (dirDeriv a DAExt) V s₀| / 2
      rw [h12, h0, h1, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
      ring
    rw [htv_half]
    have hba := hDAE a ha V s₀ hdimV
    linarith
  have ht2_real : (tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool) : ℝ) ≤
      Real.sqrt (ε : ℝ) := by
    have ht2_le_eps : (tvDist (mapDist (fun ww => xor ww.1 ww.2) D) (unifDist Bool) : ℝ) ≤
        (ε : ℝ) := by
      exact_mod_cast (ht2_q.trans (by linarith))
    have he_sq : (ε : ℝ) ^ 2 ≤ (ε : ℝ) := by
      have h0r : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
      have h1r : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
      nlinarith
    exact ht2_le_eps.trans (Real.le_sqrt_of_sq_le he_sq)
  have hex := congrArg ((↑) : ℚ → ℝ) (cl23_appB_lemma52_exact D)
  rw [Rat.cast_max] at hex
  rw [hex]
  exact max_le ht1_real ht2_real

end NonMalleableAppendixB

end PNP.CL23SumsetROLBPLowerBoundTheorem
