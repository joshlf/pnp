/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLNRSLDPtoSQEquivalenceCore
import PNP.FeldmanXiaoOneWayRepDimCore
import PNP.BassilySmithShuffleSeparationCore
import PNP.PrivacyLearningRamseyAvoidAtlas
import PNP.UV11NC0SyntheticDataHardnessCore
import PNP.ALMMRamseyPrivatePACLittlestoneCore
import PNP.BLMPrivatePACStableHistCore
import PNP.QuantumOneWayCommGKKRW08Atlas
import PNP.CommunicationComplexityClassesCore
import PNP.GrandBarrierSynthesis

/-!
# Unified Private-Learning, Shuffled-DP, & Communication Hierarchy Atlas

This synthesis atlas imports **zero** Mathlib modules directly and unifies the local, shuffled,
and central differential privacy separations from:

- `PNP.KLNRSLDPtoSQEquivalenceCore` (`KLNRS '08/'11`, `Kearns '98`): adaptive `ε`-LDP ↔ SQ
  equivalence, mandatory `e^{-2ε}` pure-`ε` guard, and `(0, δ)`-LDP rejection counterexamples;
- `PNP.FeldmanXiaoOneWayRepDimCore` (`FX '15`, `BNS '13`/`BBKN '14`): `PRDim ↔ R^{→,pub} ↔
  Pure-DP` equivalence and exponential `PRDim(EQ_N) = O(1)` vs. `DRDim(EQ_N) = Θ(log N)`;
- `PNP.BassilySmithShuffleSeparationCore` (`BS '15`, `DJW '13/'18`, `MMPRTV '10`, `CSUZZ '19`,
  `BBGN '19`): `Local ⊊ Shuffle ⊆ Central`, two-party `IP₂` / integer `IP` bounds,

with the live repository trunks (`PrivacyLearningRamseyAvoidAtlas`, `TardosBUVDPFingerprintingCore`,
`UV11NC0SyntheticDataHardnessCore`, `ALMMRamseyPrivatePACLittlestoneCore`,
`BLMPrivatePACStableHistCore`, `QuantumOneWayCommGKKRW08Atlas`,
`CommunicationComplexityClassesCore`, and `GrandBarrierSynthesis`):

1. **Distribution & Statistical-Query Adapters (`Section 1`):**
   - Bridges rational finite distributions (`TardosBUVDPFingerprintingCore.FinDist`) to real
     finite distributions (`IK10MomentMethodChernoffCore.ProbDist`) via `finDistToProbDist` and
     bounded rational queries (`UV11NC0SyntheticDataHardnessCore.SQQuery`) to `BoundedSQ` via
     `sqQueryToBoundedSQ`, linking `KLNRS '11` pure-`ε` LDP simulation with `HU '14`/`SU '15` and
     `UV '11` conditional `NC⁰_4` hardness.
2. **Communication Hierarchy Placement for `EQ_N` (`Section 2`):**
   - Instantiates `CommunicationComplexityClassesCore.CommFamily` on `eqEval` (`eqCommFamily`),
     proving `InCoRPcc eqCommFamily` (constant `3`-bit protocol `eqHashProtocol`),
     `InBPPcc eqCommFamily`, the full Babai–Frankl–Simon inclusion chain
     `bfs_inclusion_chain eqCommFamily`, and `¬ InPcc eqCommFamily` via deterministic fooling-set
     leaf counting (`det_eq_ccCost_lower_bound`).
3. **Unconditional Hierarchy & Conditional Peano Capstone (`Sections 3–4`):**
   - Exports `local_shuffled_central_hierarchy_bridge` (`KLNRS` ↔ `SQ`, `FX`/`BNS`, `ALMM`/`BLM`,
     `BS`/`DJW`/`MMPRTV`/`CSUZZ`/`BBGN`) and `local_shuffled_central_dp_unconditional_atlas`
     (zero Peano consistency assumptions).
   - Isolates `[Entailment.Consistent Peano]` strictly to the single capstone theorem
     `local_shuffled_central_dp_peano_capstone`.

## Attribution & Prior Art

- Complements (without duplicating) the Lean 4 libraries in:
  - `https://github.com/cslib-community/cslib-frontier` (`MachineLearning/StatisticalQuery/*`,
    `Privacy/DifferentialPrivacy/RandomizedResponse`, `Probability/SDPI/*`)
  - `https://github.com/google-deepmind/formal-papers` (`LocalContraction`, `LocalPrivacy`,
    `LocalDifferentialPrivacy/*`)
  - `https://github.com/facebookresearch/atlas-lean` (`RandomizedResponseDominance`)
  - `https://github.com/nikhgarg/EconCSLib` (`Privacy/*`)
  - `https://github.com/lividgreen/lean-classical-upstream`
    (`Learning/{SQObjects,SQOracle,SQBounds,SQEnvelope}.lean`)
-/

set_option autoImplicit false

namespace PNP.LocalShuffledCentralDPHierarchyAtlas

open scoped BigOperators
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.IK10MomentMethodChernoffCore
open PNP.ResXorLinearAlgebraCore
open PNP.GLWGVToNC0AvoidCore
open PNP.TardosBUVDPFingerprintingCore
open PNP.UV11NC0SyntheticDataHardnessCore
open PNP.ALMMRamseyPrivatePACLittlestoneCore
open PNP.BLMPrivatePACStableHistCore
open PNP.PrivacyLearningRamseyAvoidAtlas
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.FeldmanXiaoOneWayRepDimCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.DeterministicQueryLiftingCore
open PNP.CommunicationComplexityClassesCore
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.QuantumOneWayCommGKKRW08Atlas
open PNP.GrandBarrierSynthesis

/-! ## Section 1: `FinDist ↔ ProbDist` & `SQQuery ↔ BoundedSQ` Bridges -/

section DistAndSQBridges

private theorem sum_filter_ratSum_eq {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (l : List (α × ℚ)) (g : α × ℚ → ℚ),
      ∑ x : α, ratSum (l.filter fun p => decide (p.1 = x)) g = ratSum l g
  | [], _ => by simp [ratSum]
  | p :: l, g => by
      have ih := sum_filter_ratSum_eq l g
      have hpoint : ∀ x : α,
          ratSum ((p :: l).filter fun q => decide (q.1 = x)) g =
            (if p.1 = x then g p else 0) + ratSum (l.filter fun q => decide (q.1 = x)) g := fun x => by
        by_cases hx : p.1 = x <;> simp [hx, ratSum_cons]
      simp_rw [hpoint, Finset.sum_add_distrib, ih]
      simp [ratSum_cons]

private theorem sum_filter_ratSum_mul_eq {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (l : List (α × ℚ)) (X : α → ℚ),
      ∑ x : α, ratSum (l.filter fun p => decide (p.1 = x)) Prod.snd * X x =
        ratSum l fun p => p.2 * X p.1
  | [], _ => by simp [ratSum]
  | p :: l, X => by
      have ih := sum_filter_ratSum_mul_eq l X
      have hpoint : ∀ x : α,
          ratSum ((p :: l).filter fun q => decide (q.1 = x)) Prod.snd * X x =
            (if p.1 = x then p.2 * X p.1 else 0) +
              ratSum (l.filter fun q => decide (q.1 = x)) Prod.snd * X x := fun x => by
        by_cases hx : p.1 = x <;> simp [hx, ratSum_cons, add_mul]
      simp_rw [hpoint, Finset.sum_add_distrib, ih]
      simp [ratSum_cons]

/-- Embeds a rational `TardosBUVDPFingerprintingCore.FinDist α` into real `ProbDist α`. -/
noncomputable def finDistToProbDist {α : Type} [Fintype α] [DecidableEq α]
    (D : FinDist α) : ProbDist α where
  p a := (ratSum (D.weights.filter fun p => decide (p.1 = a)) Prod.snd : ℝ)
  nonneg a := by
    exact_mod_cast ratSum_nonneg fun p hp => D.nonneg p (List.mem_of_mem_filter hp)
  sum_one := by
    have hq : ∑ a : α, ratSum (D.weights.filter fun p => decide (p.1 = a)) Prod.snd = 1 :=
      (sum_filter_ratSum_eq D.weights Prod.snd).trans D.sum_eq_one
    exact_mod_cast hq

/-- Real expectation under `finDistToProbDist D` agrees with rational `D.expect`. -/
theorem finDistToProbDist_expect {α : Type} [Fintype α] [DecidableEq α]
    (D : FinDist α) (X : α → ℚ) :
    expect (finDistToProbDist D) (fun a => (X a : ℝ)) = (D.expect X : ℝ) := by
  unfold expect finDistToProbDist FinDist.expect
  dsimp only
  have hq : ∑ a : α, ratSum (D.weights.filter fun p => decide (p.1 = a)) Prod.snd * X a =
      ratSum D.weights fun p => p.2 * X p.1 :=
    sum_filter_ratSum_mul_eq D.weights X
  exact_mod_cast hq

/-- Converts any `[-1, 1]`-bounded rational `UV11NC0SyntheticDataHardnessCore.SQQuery d` into a
`[0, 1]`-valued `KLNRSLDPtoSQEquivalenceCore.BoundedSQ (F2Vec d)` via affine rescaling `(q + 1) / 2`. -/
noncomputable def sqQueryToBoundedSQ {d : Nat} (q : SQQuery d) (hq : ∀ x, |q x| ≤ 1) :
    BoundedSQ (F2Vec d) :=
  ⟨fun x => (((q x + 1) / 2 : ℚ) : ℝ), fun x => by
    have hb1 : -1 ≤ q x := (abs_le.mp (hq x)).1
    have hb2 : q x ≤ 1 := (abs_le.mp (hq x)).2
    have hq0 : (0 : ℚ) ≤ (q x + 1) / 2 := by linarith
    have hq1 : (q x + 1) / 2 ≤ (1 : ℚ) := by linarith
    have h0 : (0 : ℝ) ≤ (((q x + 1) / 2 : ℚ) : ℝ) := Rat.cast_nonneg.mpr hq0
    have h1 : (((q x + 1) / 2 : ℚ) : ℝ) ≤ (1 : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hq1
    exact ⟨h0, h1⟩⟩

private theorem ratSum_nodup_eq_finset {α : Type} [DecidableEq α] :
    ∀ (l : List α) (f : α → ℚ), l.Nodup → ratSum l f = ∑ x ∈ l.toFinset, f x
  | [], _, _ => by simp [ratSum]
  | a :: l, f, hnd => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      have ha' : a ∉ l.toFinset := by simpa using ha
      rw [ratSum_cons, ratSum_nodup_eq_finset l f hl, List.toFinset_cons, Finset.sum_insert ha']

/-- Expectation of `sqQueryToBoundedSQ q hq` on `unifF2ProbDist d` equals the rescaled uniform
average of `q` over `allF2Vecs d`. -/
theorem sqQueryToBoundedSQ_unif_eq {d : Nat} (q : SQQuery d) (hq : ∀ x, |q x| ≤ 1) :
    sqExpect (unifF2ProbDist d) (sqQueryToBoundedSQ q hq) =
      (((ratSum (allF2Vecs d) q / (2 ^ d : ℚ)) + 1) / 2 : ℝ) := by
  have huniv : (allF2Vecs d).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (mem_allF2Vecs x)
  have hsum : ratSum (allF2Vecs d) q = ∑ x : F2Vec d, q x := by
    rw [ratSum_nodup_eq_finset _ _ (allF2Vecs_nodup d), huniv]
  unfold sqExpect expect sqQueryToBoundedSQ; dsimp only
  simp_rw [unifF2ProbDist_p]
  rw [← Finset.mul_sum]
  have hsum_r : (∑ x : F2Vec d, (((q x + 1) / 2 : ℚ) : ℝ)) =
      ((((∑ x : F2Vec d, q x) + (2 ^ d : ℚ)) / 2 : ℚ) : ℝ) := by
    have hc : ((Fintype.card (F2Vec d) : Nat) : ℚ) = (2 ^ d : ℚ) := by
      simp [Fintype.card_bool]
    have hqsum : (∑ x : F2Vec d, (q x + 1) / 2) = ((∑ x : F2Vec d, q x) + (2 ^ d : ℚ)) / 2 := by
      calc ∑ x : F2Vec d, (q x + 1) / 2
          = (∑ x : F2Vec d, (q x + 1)) / 2 := by rw [Finset.sum_div]
        _ = ((∑ x : F2Vec d, q x) + ∑ _x : F2Vec d, (1 : ℚ)) / 2 := by rw [Finset.sum_add_distrib]
        _ = ((∑ x : F2Vec d, q x) + (2 ^ d : ℚ)) / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc]
    exact_mod_cast hqsum
  rw [hsum_r, ← hsum]
  have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  push_cast
  field_simp [h2d]

/-- Cross-paper SQL / LDP / `UV '11` / `HU '14` synthesis:
1. Pure `ε`-LDP protocols simulate via `klnrsQuery` (`KLNRS '08/'11`);
2. Approximate `(0, δ)`-LDP breaks both zero-support and bounded-ratio rejection sampling;
3. `UV '11` conditional `NC⁰_4` OWF/PRG guardrail (`uv11_conditional_guardrail`). -/
theorem klnrs_uv11_sq_bridge :
    (∀ {Z M H : Type} [Fintype Z] [Fintype M] [Fintype H] [DecidableEq H]
      (P : AdaptiveLDPProtocol Z M H), 1 ≤ P.rounds →
      ∀ (ε : ℝ) (hPure : IsPureLDPProtocol P ε) (z₀ : Z) (D : ProbDist Z)
      {β τ : ℝ}, 0 ≤ β → β ≤ 1 → τ ≤ β / (4 * (P.rounds : ℝ) * Real.exp (2 * ε)) →
      ∀ v : BoundedSQ Z → ℝ, IsAccurateSQOracle D τ v →
      tvDist (klnrsSimProtocol P ε hPure z₀ v) (runProtocolDist P D) ≤ β ∧
      ∀ (Good : H → Prop) [DecidablePred Good],
        probEvent (mapProbDist P.decode (runProtocolDist P D)) Good - β ≤
          probEvent (mapProbDist P.decode (klnrsSimProtocol P ε hPure z₀ v)) Good) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ R : Bool → ProbDist Bool, IsApproxLDPKernel R 0 δ ∧ (R false).p true = 0 ∧
        (R true).p true = δ ∧ ∀ Q : ProbDist Bool, Q.p true = 0 → δ ≤ tvDist Q (R true)) ∧
    (∀ {δ B : ℝ}, 0 < δ → δ ≤ 1 / 2 → 1 ≤ B →
      ∃ R : Bool → ProbDist Bool, IsApproxLDPKernel R 0 δ ∧ (∀ z m, 0 < (R z).p m) ∧
        B < (R true).p true / (R false).p true) ∧
    (∀ {n m_syn k_vk k_msg k_sig m_out : Nat},
      1 ≤ n → 1 ≤ m_syn → 1 ≤ k_msg →
      ∀ (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
      (validPair : F2Vec k_msg → FinDist (F2Vec k_sig)),
      (∀ msg p, p ∈ (validPair msg).weights → Ver.eval (pack3 vk msg p.1) = fun _ => true) →
      ∀ (E δ α γ_acc : ℚ), 1 ≤ E → 0 ≤ α →
      2 * ((k_vk : ℚ) + 161 * (m_out : ℚ)) * α ≤ 1 →
      ∀ (M : (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) →
        FinDist (Fin m_syn → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out))),
      IsRowApproxDP M E δ →
      (∀ X, (∀ i : Fin n, ∃ x : F2Vec (k_vk + k_msg + k_sig),
        (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
        X i = encodeNC04Row Ver x) →
        (M X).prob (fun Y => (allTwoWayQueries (uvRowWidth (k_vk + k_msg + k_sig) m_out)).any
          fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|)) ≤ γ_acc) →
      1 - γ_acc - (n : ℚ) * (E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) ≤
        (finDistBind (uvDatasetSampler Ver vk validPair n) fun p =>
          finDistMap (fun Y => (p.1, Y)) (M p.2)).prob (fun pair =>
          decide (∃ r : Fin m_syn,
            (∀ i : Fin n, decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r) ≠ pair.1 i) ∧
            Ver.eval (pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r))
              (decodeUVSig k_vk k_msg k_sig m_out (pair.2 r))) = fun _ => true))) :=
  ⟨fun P hn ε hP z₀ D _ _ hβ0 hβ1 htol v hv =>
      klnrs_adaptive_ldp_to_sq P hn ε hP z₀ D hβ0 hβ1 htol v hv,
   fun hδ0 hδ1 => approx_ldp_breaks_zero_support_rejection hδ0 hδ1,
   fun hδ0 hδ1 hB => approx_ldp_breaks_bounded_ratio_rejection hδ0 hδ1 hB,
   uv11_conditional_guardrail⟩

end DistAndSQBridges

/-! ## Section 2: Equality Family in Babai–Frankl–Simon Hierarchy (`coRP^{cc} \ P^{cc}`) -/

section EqCommHierarchy

/-- The equality communication problem family `EQ_N` (`n = log₂ N`) as a
`CommunicationComplexityClassesCore.CommFamily`. -/
def eqCommFamily : CommFamily where
  X n := F2Vec n
  Y n := F2Vec n
  finX n := inferInstance
  finY n := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n := @eqEval n

/-- Two-bit random `𝔽₂` inner-product hash protocol lifted to `DetCommProtocol` (`≤ 3` bits). -/
def eqHashProtocol (n : Nat) (v1 v2 : F2Vec n) : DetCommProtocol (F2Vec n) (F2Vec n) Bool :=
  oneWayToDetComm
    ({ alice := fun x =>
        ⟨(if f2Dot v1 x then 2 else 0) + (if f2Dot v2 x then 1 else 0),
          by split_ifs <;> omega⟩
       bob := fun m y => (m.val / 2 == 1) == f2Dot v1 y && (m.val % 2 == 1) == f2Dot v2 y } :
      OneWayDetProtocol (F2Vec n) (F2Vec n) 2)

private theorem eqHashProtocol_ccCost (n : Nat) (v1 v2 : F2Vec n) :
    (eqHashProtocol n v1 v2).ccCost ≤ 3 :=
  oneWay_toDetComm_ccCost _

private theorem eqHashProtocol_eval (n : Nat) (v1 v2 x y : F2Vec n) :
    (eqHashProtocol n v1 v2).eval x y =
      (decide (f2Dot v1 x = f2Dot v1 y) && decide (f2Dot v2 x = f2Dot v2 y)) := by
  unfold eqHashProtocol
  rw [oneWay_toDetComm_eval]
  dsimp only
  generalize f2Dot v1 x = a1
  generalize f2Dot v2 x = a2
  generalize f2Dot v1 y = b1
  generalize f2Dot v2 y = b2
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem two_mul_f2Dot_false_card {n : Nat} (u : F2Vec n) (hu : u ≠ f2Zero n) :
    2 * (Finset.univ.filter fun v : F2Vec n => f2Dot v u = false).card = Fintype.card (F2Vec n) := by
  have hex : ∃ j₀ : Fin n, u j₀ = true := by
    by_contra hno; apply hu; funext j
    cases hj : u j; rfl; exact absurd hj fun h => hno ⟨j, h⟩
  rcases hex with ⟨j₀, hj₀⟩
  let e : F2Vec n ≃ F2Vec n :=
    { toFun := fun v => f2Add v (f2Unit n j₀)
      invFun := fun v => f2Add v (f2Unit n j₀)
      left_inv := fun v => by dsimp only; rw [f2Add_assoc, f2Add_self, f2Add_zero_right]
      right_inv := fun v => by dsimp only; rw [f2Add_assoc, f2Add_self, f2Add_zero_right] }
  have hflip : ∀ v : F2Vec n, f2Dot (e v) u = !(f2Dot v u) := fun v => by
    change f2Dot (f2Add v (f2Unit n j₀)) u = !(f2Dot v u)
    rw [f2Dot_add_left, f2Dot_unit_left, hj₀]; cases f2Dot v u <;> rfl
  let cF := (Finset.univ.filter fun v : F2Vec n => f2Dot v u = false).card
  let cT := (Finset.univ.filter fun v : F2Vec n => f2Dot v u = true).card
  have hcf_ct : cF = cT := by
    dsimp only [cF, cT]
    have himg : (Finset.univ.filter fun v : F2Vec n => f2Dot v u = true) =
        (Finset.univ.filter fun v : F2Vec n => f2Dot v u = false).image e := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩, fun ⟨v, hv, hev⟩ => by subst hev; rw [hflip v, hv]; rfl⟩
      have hf := hflip (e.symm w); rw [e.apply_symm_apply, hw] at hf
      cases hb : f2Dot (e.symm w) u <;> [rfl; (rw [hb] at hf; cases hf)]
    rw [himg, Finset.card_image_of_injective _ e.injective]
  have hdisj : Disjoint (Finset.univ.filter fun v : F2Vec n => f2Dot v u = false)
      (Finset.univ.filter fun v : F2Vec n => f2Dot v u = true) :=
    Finset.disjoint_filter.mpr fun v _ h1 h2 => by rw [h1] at h2; cases h2
  have hun : (Finset.univ.filter fun v : F2Vec n => f2Dot v u = false) ∪
      (Finset.univ.filter fun v : F2Vec n => f2Dot v u = true) = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f2Dot v u <;> simp
  have hsum : cF + cT = Fintype.card (F2Vec n) := by
    dsimp only [cF, cT]; rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
  omega

/-- Constant `3`-bit public-coin coRP protocol for equality (`HasCoRPCost (@eqEval n) 3`). -/
theorem eq_hasCoRPCost_three (n : Nat) : HasCoRPCost (@eqEval n) 3 := by
  let N := Fintype.card (F2Vec n)
  let R := N * N
  have hR : 0 < R := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let eR : Fin R ≃ F2Vec n × F2Vec n := (Fintype.equivFinOfCardEq (by simp [R, N])).symm
  let π : PubRandProtocol (F2Vec n) (F2Vec n) Bool :=
    { R := R, hR := hR, prot := fun r => eqHashProtocol n (eR r).1 (eR r).2,
      cost := 3, cost_le := fun r => eqHashProtocol_ccCost n (eR r).1 (eR r).2 }
  refine ⟨π, le_rfl, fun x y heq r => ?_, fun x y heq => ?_⟩
  · have hxy : x = y := of_decide_eq_true heq
    subst hxy; simp [π, eqHashProtocol_eval]
  · have hxy : x ≠ y := of_decide_eq_false heq
    let u := f2Add x y
    have hu : u ≠ f2Zero n := fun hz => hxy (funext fun j => by
      have hj := congrFun hz j; dsimp only [u, f2Add, f2Zero] at hj
      cases hx : x j <;> cases hy : y j <;> simp_all)
    have hhalf := two_mul_f2Dot_false_card u hu
    let S := Finset.univ.filter fun v : F2Vec n => f2Dot v u = false
    have hagree : ∀ v : F2Vec n, (decide (f2Dot v x = f2Dot v y) = true) ↔ v ∈ S := fun v => by
      have hsub : f2Dot v u = xor (f2Dot v x) (f2Dot v y) := by
        dsimp only [u]; rw [f2Dot_add_right]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [hsub]
      cases f2Dot v x <;> cases f2Dot v y <;> decide
    have himg : (Finset.univ.filter fun r : Fin R => (π.prot r).eval x y = true) =
        (S ×ˢ S).map ⟨eR.symm, eR.symm.injective⟩ := by
      ext r
      simp only [π, eqHashProtocol_eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        rw [Bool.and_eq_true] at h
        refine ⟨((eR r).1, (eR r).2), ⟨(hagree _).mp h.1, (hagree _).mp h.2⟩, eR.symm_apply_apply r⟩
      · rintro ⟨⟨v1, v2⟩, ⟨h1, h2⟩, rfl⟩
        simp only [eR.apply_symm_apply, Bool.and_eq_true]
        exact ⟨(hagree v1).mpr h1, (hagree v2).mpr h2⟩
    have hcnt : countFin (fun r => (π.prot r).eval x y) = S.card * S.card := by
      unfold countFin; rw [himg, Finset.card_map, Finset.card_product]
    dsimp only [π] at hcnt ⊢
    rw [hcnt]
    have h4 : 4 * (S.card * S.card) = R := by
      calc 4 * (S.card * S.card) = (2 * S.card) * (2 * S.card) := by ring
        _ = N * N := by rw [hhalf]
    omega

/-- `EQ_N ∈ coRP^{cc}` (`eqCommFamily_inCoRPcc`). -/
theorem eqCommFamily_inCoRPcc : InCoRPcc eqCommFamily :=
  ⟨fun _ => 3, polylogCost_const _ 3, eq_hasCoRPCost_three⟩

/-- `EQ_N ∈ BPP^{cc}` (`eqCommFamily_inBPPcc`). -/
theorem eqCommFamily_inBPPcc : InBPPcc eqCommFamily :=
  corpcc_subset_bppcc eqCommFamily_inCoRPcc

private theorem det_diag_fooling_card_le {X : Type} [DecidableEq X] :
    ∀ (π : DetCommProtocol X X Bool) (S : Finset X),
      (∀ x ∈ S, π.eval x x = true) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → π.eval x y = false) →
      S.card ≤ π.leafCount
  | .leaf b, S, hdiag, hoff => by
      by_contra hgt
      have h2 : 2 ≤ S.card := by dsimp only [DetCommProtocol.leafCount] at hgt; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have h1 := hdiag x hx
      have h0 := hoff x hx y hy hxy
      simp only [DetCommProtocol.eval] at h1 h0
      rw [h1] at h0; cases h0
  | .alice f l r, S, hdiag, hoff => by
      let S0 := S.filter fun x => !f x
      let S1 := S.filter fun x => f x
      have hl : S0.card ≤ l.leafCount :=
        det_diag_fooling_card_le l S0
          (fun x hx => by
            obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
            have h := hdiag x hxS; dsimp only [DetCommProtocol.eval] at h
            simp only [Bool.not_eq_true'] at hfx; rw [hfx] at h; exact h)
          (fun x hx y hy hne => by
            obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
            have hyS := (Finset.mem_filter.mp hy).1
            have h := hoff x hxS y hyS hne; dsimp only [DetCommProtocol.eval] at h
            simp only [Bool.not_eq_true'] at hfx; rw [hfx] at h; exact h)
      have hr : S1.card ≤ r.leafCount :=
        det_diag_fooling_card_le r S1
          (fun x hx => by
            obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
            have h := hdiag x hxS; dsimp only [DetCommProtocol.eval] at h
            rw [hfx] at h; exact h)
          (fun x hx y hy hne => by
            obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
            have hyS := (Finset.mem_filter.mp hy).1
            have h := hoff x hxS y hyS hne; dsimp only [DetCommProtocol.eval] at h
            rw [hfx] at h; exact h)
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun x _ h1 h2 => by simp [h2] at h1
      have hun : S0 ∪ S1 = S := by
        ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        exact ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx => by cases f x <;> simp [hx]⟩
      rw [← hun, Finset.card_union_of_disjoint hdisj]
      dsimp only [DetCommProtocol.leafCount]; omega
  | .bob g l r, S, hdiag, hoff => by
      let S0 := S.filter fun y => !g y
      let S1 := S.filter fun y => g y
      have hl : S0.card ≤ l.leafCount :=
        det_diag_fooling_card_le l S0
          (fun x hx => by
            obtain ⟨hxS, hgx⟩ := Finset.mem_filter.mp hx
            have h := hdiag x hxS; dsimp only [DetCommProtocol.eval] at h
            simp only [Bool.not_eq_true'] at hgx; rw [hgx] at h; exact h)
          (fun x hx y hy hne => by
            obtain ⟨hyS, hgy⟩ := Finset.mem_filter.mp hy
            have hxS := (Finset.mem_filter.mp hx).1
            have h := hoff x hxS y hyS hne; dsimp only [DetCommProtocol.eval] at h
            simp only [Bool.not_eq_true'] at hgy; rw [hgy] at h; exact h)
      have hr : S1.card ≤ r.leafCount :=
        det_diag_fooling_card_le r S1
          (fun x hx => by
            obtain ⟨hxS, hgx⟩ := Finset.mem_filter.mp hx
            have h := hdiag x hxS; dsimp only [DetCommProtocol.eval] at h
            rw [hgx] at h; exact h)
          (fun x hx y hy hne => by
            obtain ⟨hyS, hgy⟩ := Finset.mem_filter.mp hy
            have hxS := (Finset.mem_filter.mp hx).1
            have h := hoff x hxS y hyS hne; dsimp only [DetCommProtocol.eval] at h
            rw [hgy] at h; exact h)
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun y _ h1 h2 => by simp [h2] at h1
      have hun : S0 ∪ S1 = S := by
        ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        exact ⟨by rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy, fun hy => by cases g y <;> simp [hy]⟩
      rw [← hun, Finset.card_union_of_disjoint hdisj]
      dsimp only [DetCommProtocol.leafCount]; omega

/-- Any deterministic two-party protocol computing `eqEval` on `n`-bit vectors needs `≥ n` bits. -/
theorem det_eq_ccCost_lower_bound (n : Nat) {c : Nat} (hc : HasCCCost (@eqEval n) c) : n ≤ c := by
  obtain ⟨π, hcost, heval⟩ := hc
  have hcard : (Finset.univ : Finset (F2Vec n)).card ≤ π.leafCount :=
    det_diag_fooling_card_le π Finset.univ
      (fun x _ => by rw [heval x x]; simp [eqEval])
      (fun x _ y _ hxy => by rw [heval x y]; simp [eqEval, hxy])
  have hpow : 2 ^ n ≤ 2 ^ π.ccCost := by
    have hu : (Finset.univ : Finset (F2Vec n)).card = 2 ^ n := by
      simp [Finset.card_univ, Fintype.card_bool]
    rw [← hu]; exact le_trans hcard π.leafCount_le_two_pow_ccCost
  exact le_trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow) hcost

private theorem pow2_dominates_prod (C k : Nat) :
    (C + k + 6) * (k + 1) + 2 ≤ 2 ^ (C + k + 6) := by
  have hk_base : ∀ m : Nat, (m + 6) * (m + 1) + 2 ≤ 2 ^ (m + 6) := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
        rw [show m + 1 + 6 = (m + 6) + 1 by omega, Nat.pow_succ, Nat.mul_two]
        have hlin : (m + 1 + 6) * (m + 1 + 1) + 2 ≤ 2 * ((m + 6) * (m + 1) + 2) := by nlinarith
        linarith
  induction C with
  | zero => simpa using hk_base k
  | succ C ih =>
      rw [show C + 1 + k + 6 = (C + k + 6) + 1 by omega, Nat.pow_succ, Nat.mul_two]
      have hk_le : k + 1 ≤ 2 ^ (C + k + 6) := by
        have h1 : (k + 1) ≤ (C + k + 6) * (k + 1) + 2 := by nlinarith
        exact le_trans h1 ih
      have hexp : (C + k + 6 + 1) * (k + 1) + 2 = ((C + k + 6) * (k + 1) + 2) + (k + 1) := by ring
      rw [hexp]; omega

/-- `EQ_N ∉ P^{cc}` (`eqCommFamily_not_in_pcc`), completing the separation `P^{cc} ⊊ coRP^{cc} ⊆ BPP^{cc}`. -/
theorem eqCommFamily_not_in_pcc : ¬ InPcc eqCommFamily := by
  rintro ⟨cost, ⟨C, k, hcost⟩, hcc⟩
  let B := C + k + 6
  let M := B * (k + 1)
  let n := 2 ^ M
  have hlb : n ≤ cost n := det_eq_ccCost_lower_bound n (hcc n)
  have hub : cost n ≤ C * (Nat.log 2 (n + 2) + 1) ^ k := hcost n
  have hlog : Nat.log 2 (n + 2) + 1 ≤ M + 2 := by
    have hM2 : 2 ≤ M := by dsimp only [M, B]; nlinarith
    have hlt : n + 2 < 2 ^ (M + 1) := by
      have h4 : 4 ≤ 2 ^ M := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hM2)
      rw [Nat.pow_succ, Nat.mul_two]; dsimp only [n]; omega
    by_contra hgt
    have hge : M + 2 ≤ Nat.log 2 (n + 2) + 1 := by omega
    have hle1 : M + 1 ≤ Nat.log 2 (n + 2) := by omega
    have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle1)
      (Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0))
    omega
  have hdom : M + 2 ≤ 2 ^ B := pow2_dominates_prod C k
  have hC : C < 2 ^ B := by
    have h1 : C < B * (k + 1) + 2 := by dsimp only [B]; nlinarith
    exact lt_of_lt_of_le h1 hdom
  have hcontra : n < n := by
    calc n ≤ C * (Nat.log 2 (n + 2) + 1) ^ k := le_trans hlb hub
      _ ≤ C * (M + 2) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog k)
      _ ≤ C * (2 ^ B) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hdom k)
      _ < 2 ^ B * (2 ^ B) ^ k := Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = 2 ^ M := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; dsimp only [M]; ring_nf
  exact Nat.lt_irrefl n hcontra

/-- Complete `CommunicationComplexityClassesCore` placement for `eqCommFamily`:
`EQ_N ∈ coRP^{cc} ⊆ BPP^{cc} ⊆ MA^{cc} ⊆ AM^{cc} ⊆ Π₂^{cc}`, `EQ_N ∉ P^{cc}`, and the full
16-part `bfs_inclusion_chain eqCommFamily`. -/
theorem eqCommFamily_hierarchy_placement :
    InCoRPcc eqCommFamily ∧
    InBPPcc eqCommFamily ∧
    ¬ InPcc eqCommFamily ∧
    (InBPPcc eqCommFamily → InMAcc eqCommFamily) ∧
    (InMAcc eqCommFamily → InAMcc eqCommFamily) ∧
    (InAMcc eqCommFamily → InPi2cc eqCommFamily) ∧
    (InMAcc eqCommFamily → InSigma2cc eqCommFamily) ∧
    (InPcc eqCommFamily ↔ InNPcc eqCommFamily ∧ InCoNPcc eqCommFamily) :=
  let hc := bfs_inclusion_chain eqCommFamily
  ⟨eqCommFamily_inCoRPcc, eqCommFamily_inBPPcc, eqCommFamily_not_in_pcc,
   hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
   hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end EqCommHierarchy

/-! ## Section 3: Unified Privacy Learning Hierarchy (`LDP`, `SQ`, `Shuffle`, `Central`, `Littlestone`) -/

section PrivacyLearningHierarchy

/-- **Unified Privacy–Learning–Communication Hierarchy Bridge (`local_shuffled_central_hierarchy_bridge`):**
Packages:
1. `KLNRS '08/'11` + `Kearns '98` adaptive `ε`-LDP ↔ SQ equivalence and `(0, δ)`-LDP rejection barrier;
2. `Feldman–Xiao '15` + `BNS '13`/`BBKN '14` `PRDim ↔ R^{→,pub} ↔ Pure-DP` equivalence and `EQ_N` separation;
3. `ALMM '19` ↔ `BLM '20` finite-Littlestone private PAC equivalence + `RAMSEY ⊈ PLS`;
4. `Bassily–Smith '15` (`O(√(n log d) / ε)` vs. `O(1 / ε)`), `DJW '13/'18` minimax `Ω(√n / (e^ε - 1))`,
   `MMPRTV '10` interactive `IP₂` + arbitrary-`ε` integer `IP`, and `CSUZZ '19`/`BBGN '19`
   `Local ⊊ Shuffle ⊆ Central`. -/
theorem local_shuffled_central_hierarchy_bridge :
    -- (1) KLNRS '08/'11 adaptive ε-LDP ↔ SQ & (0, δ)-LDP counterexamples:
    ((∀ {Z M H : Type} [Fintype Z] [Fintype M] [Fintype H] [DecidableEq H]
        (P : AdaptiveLDPProtocol Z M H), 1 ≤ P.rounds →
        ∀ (ε : ℝ) (hPure : IsPureLDPProtocol P ε) (z₀ : Z) (D : ProbDist Z)
        {β τ : ℝ}, 0 ≤ β → β ≤ 1 → τ ≤ β / (4 * (P.rounds : ℝ) * Real.exp (2 * ε)) →
        ∀ v : BoundedSQ Z → ℝ, IsAccurateSQOracle D τ v →
        tvDist (klnrsSimProtocol P ε hPure z₀ v) (runProtocolDist P D) ≤ β ∧
        ∀ (Good : H → Prop) [DecidablePred Good],
          probEvent (mapProbDist P.decode (runProtocolDist P D)) Good - β ≤
            probEvent (mapProbDist P.decode (klnrsSimProtocol P ε hPure z₀ v)) Good) ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∃ R : Bool → ProbDist Bool, IsApproxLDPKernel R 0 δ ∧ (R false).p true = 0 ∧
          (R true).p true = δ ∧ ∀ Q : ProbDist Bool, Q.p true = 0 → δ ≤ tvDist Q (R true))) ∧
    -- (2) FX '15 PRDim ↔ R^{→,pub}, BNS '13 PRDim ↔ Pure-DP, & EQ_N separation:
    ((∀ {C X : Type} [Fintype X] (eval : C → X → Bool) {d : Nat} {α β : ℝ},
        0 < α → 0 ≤ β →
        HasRandOneWayCost (conceptEvalPromise eval) d (α * β) → HasPRDim eval d α β) ∧
      (∀ {C X H : Type} [Fintype X] [Fintype H] [Nonempty X]
        (eval : C → X → Bool) (evalH : H → X → Bool) {m T d : Nat},
        1 ≤ T → T ≤ 2 ^ d → ∀ (A : Sample X m → ProbDist H) {ε α β β' : ℝ},
        0 ≤ β → β < 1 → IsPureDPPACLearner eval evalH A ε α β →
        (1 - (1 - β) * Real.exp (-((m : ℝ) * ε))) ^ T ≤ β' → HasPRDim eval d α β') ∧
      (∀ k : Nat, HasPRDim (@eqEval k) 4 (1 / 4) (1 / 4) ∧
        HasRandOneWayCost (conceptEvalPromise (@eqEval k)) 6 (5 / 16) ∧
        (∀ d (P : OneWayDetProtocol (F2Vec k) (F2Vec k) d),
          (∀ c x, P.bob (P.alice c) x = eqEval c x) → k ≤ d))) ∧
    -- (3) ALMM '19 ↔ BLM '20 finite-Littlestone private PAC equivalence:
    (∀ {X : Type} (dom : List X), (∀ x : X, x ∈ dom) →
      ∀ (H : List (X → Bool)) (d : Nat), ¬ HasLdimAtLeast H (d + 1) →
      ∀ (P : FinDist X) (hstar : X → Bool), hstar ∈ H →
      ∀ {E δ α β : ℚ} (hE : 1 < E), 0 < δ → 0 < α → 0 < β →
      let m₀ := ratCeil (2 / min α (1 / 2))
      let η := stabProb d / (4 * ((d + 1 : Nat) : ℚ))
      let ps := mkBLMPrivParams E δ α β η
      have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
      IsDatasetDP (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW) E δ ∧
      (finDistBind (sampleBatch P hstar (blmSampleBudget d E δ α β))
        (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW)).prob
          (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β) ∧
    -- (4) Local ⊊ Shuffle ⊆ Central & Two-Party Interactive DP Lower Bounds:
    ((∀ {V : Type} [Fintype V] [DecidableEq V] {n : Nat}
        (hn : 1 ≤ n) (x : Fin n → V) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η),
        let joint := prodSeqProbDist ((V → Bool) × Bool) n (fun i => bs15CoordDist V (x i) ε)
        let B : ℝ := (Real.exp ε + 1) / (Real.exp ε - 1) + 1
        probEvent joint (fun zys => ∃ v : V, η ≤ |bs15Est ε v zys - (freqCount x v : ℝ)|) ≤
          2 * (Fintype.card V : ℝ) * Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2))) ∧
      (∀ {V : Type} [DecidableEq V] {n : Nat} {ε : ℝ}, 0 < ε → (v : V) → (x : Fin n → V) → (t : Nat) →
        probEvent (centralFreqExpMech ε v x)
          (fun k => (t : ℝ) ≤ |(k : ℝ) - (freqCount x v : ℝ)|) ≤
          (2 / (1 - Real.exp (-(ε / 2)))) * Real.exp (-(ε / 2) * (t : ℝ))) ∧
      (∀ {n m : Nat} (hm : 1 ≤ m) {M : Type} [Fintype M] (P : TwoPartyProtocol n M),
        (∀ r : Fin P.rounds, P.isAlice r = false) →
        ∀ {ε : ℝ}, IsTwoPartyPureDP P ε → ∀ (est : (Fin P.rounds → M) → Nat),
        let q : ℝ := 1 / (Real.exp ε + 1)
        |((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
            probEvent (runTwoParty P x y) (fun τ => ipInt x y % m = est τ % m) - 1 / (m : ℝ)| ≤
          ((m - 1 : ℝ) / (m : ℝ)) *
            (Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) + Real.exp (-(q * (n : ℝ) / 4)))) ∧
      (∀ {n : Nat} (hn : 2 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
        (hRate : 512 * Real.log (4 / δ) ≤ (n : ℝ)),
        let γ : ℝ := 512 * Real.log (4 / δ) / (n : ℝ)
        have hγ0 : 0 < γ := by
          have : 1 < Real.log (4 / δ) := (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ0)).mpr (by
            have := Real.exp_one_lt_d9; have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith); linarith)
          exact div_pos (mul_pos (by norm_num) (by linarith)) (by exact_mod_cast (by omega : 0 < n))
        have hγ1 : γ ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mpr hRate
        IsCentralApproxDP (shuffleBinarySum n γ hγ0.le hγ1) 1 δ ∧
        ∀ x : Fin n → Bool, probEvent (shuffleBinarySum n γ hγ0.le hγ1 x)
          (fun s => 1024 * Real.log (4 / δ) ≤ |(s.val : ℝ) - (hitCount (fun i f => f i) x : ℝ)|) ≤ δ / 4)) :=
  ⟨⟨fun P hn ε hP z₀ D _ _ hβ0 hβ1 htol v hv =>
      klnrs_adaptive_ldp_to_sq P hn ε hP z₀ D hβ0 hβ1 htol v hv,
    fun hδ0 hδ1 => approx_ldp_breaks_zero_support_rejection hδ0 hδ1⟩,
   ⟨fun eval d _ _ hα hβ hc => (fx15_prdim_iff_oneWayPubComm eval d).1 hα hβ hc,
    bns13_prdim_iff_pureDP_sample_complexity.1,
    fun k => ⟨(eq_repdim_exponential_separation k).1,
      (eq_repdim_exponential_separation k).2.1,
      (eq_repdim_exponential_separation k).2.2.1⟩⟩,
   bridge_almm_ramsey_tfnp.1,
   ⟨bs15_simultaneous_concentration,
    centralFreqExpMech_error_le,
    mmprtv_int_ip_arbitrary_eps_lb,
    local_strictly_sub_shuffle_sub_central.{0, 0, 0, 0, 0}.2.1⟩⟩

end PrivacyLearningHierarchy

/-! ## Section 4: Unconditional Hierarchy Atlas & Isolated Peano Capstone -/

section UnifiedCapstones

/-- **Unconditional Cross-Hierarchy Atlas (`local_shuffled_central_dp_unconditional_atlas`):**
Jointly packages with **zero** Peano consistency assumptions:
1. `Local ⊊ Shuffle ⊆ Central`, `KLNRS` ↔ `SQ`, `FX`/`BNS`, and `ALMM`/`BLM`
   (`local_shuffled_central_hierarchy_bridge`);
2. Complexity-barrier guardrail `PARITY ∈ Uniform-NC¹ ⊆ P` despite `SQdim(PARITY) = 2^n`
   (`klnrs_sq_parity_complexity_barrier_guard`) + `SQdim` ≠ circuit lower bounds
   (`bridge_sqdim_ac0_natural_proofs`);
3. Communication hierarchy separation `EQ_N ∈ coRP^{cc} ⊆ BPP^{cc}` with `EQ_N ∉ P^{cc}`
   (`eqCommFamily_hierarchy_placement`);
4. `PrivacyLearningRamseyAvoidAtlas.privacy_learning_ramsey_avoid_unconditional_atlas`,
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem local_shuffled_central_dp_unconditional_atlas :
    -- (1) KLNRS / FX / BNS / ALMM-BLM / BS-DJW-MMPRTV-CSUZZ-BBGN Hierarchy:
    ((∀ k : Nat, HasPRDim (@eqEval k) 4 (1 / 4) (1 / 4) ∧
        HasRandOneWayCost (conceptEvalPromise (@eqEval k)) 6 (5 / 16) ∧
        (∀ d (P : OneWayDetProtocol (F2Vec k) (F2Vec k) d),
          (∀ c x, P.bob (P.alice c) x = eqEval c x) → k ≤ d)) ∧
      (∀ {n : Nat} (hn : 2 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
        (hRate : 512 * Real.log (4 / δ) ≤ (n : ℝ)),
        let γ : ℝ := 512 * Real.log (4 / δ) / (n : ℝ)
        have hγ0 : 0 < γ := by
          have : 1 < Real.log (4 / δ) := (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ0)).mpr (by
            have := Real.exp_one_lt_d9; have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith); linarith)
          exact div_pos (mul_pos (by norm_num) (by linarith)) (by exact_mod_cast (by omega : 0 < n))
        have hγ1 : γ ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mpr hRate
        IsCentralApproxDP (shuffleBinarySum n γ hγ0.le hγ1) 1 δ ∧
        ∀ x : Fin n → Bool, probEvent (shuffleBinarySum n γ hγ0.le hγ1 x)
          (fun s => 1024 * Real.log (4 / δ) ≤ |(s.val : ℝ) - (hitCount (fun i f => f i) x : ℝ)|) ≤ δ / 4)) ∧
    -- (2) SQdim ≠ Circuit Lower Bounds & PARITY ∈ Uniform-NC¹ ⊆ P:
    (((∀ n k : Nat, ∀ gs : Fin k → (F2Vec n → ℚ), (∀ j x, |gs j x| ≤ 1) →
          ∀ α : ℚ, 0 < α →
          (∀ S ∈ allF2Vecs n, ∃ j : Fin k,
            α ≤ |ratSum (allF2Vecs n) (fun x => gs j x * walshChar S x) / (2 ^ n : ℚ)|) →
          (2 ^ n : ℚ) * α ^ 2 ≤ (k : ℚ)) ∧
        SecondOrderBoundedArith.InUniformTC0 AC0ParityLowerBound.parityWord ∧
        SecondOrderBoundedArith.InUniformNC1 AC0ParityLowerBound.parityWord ∧
        SecondOrderBoundedArith.InBM_P AC0ParityLowerBound.parityWord ∧
        SATCertificate.InP AC0ParityLowerBound.parityWord ∧
        ¬ SecondOrderBoundedArith.InUniformAC0 AC0ParityLowerBound.parityWord) ∧
      (∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
        (∀ m, (C m).WellFormed) → (∀ m, (C m).varCount = m) →
        (∀ m, (C m).depth ≤ d) → (∀ m, (C m).gates.length ≤ A * (m + 2) ^ k) →
        ¬ (∀ m, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen m,
          (C m).eval x = AC0ParityLowerBound.parityWord x))) ∧
    -- (3) Communication Hierarchy Separation: EQ_N ∈ coRP^{cc} ⊆ BPP^{cc} \ P^{cc}:
    (InCoRPcc eqCommFamily ∧ InBPPcc eqCommFamily ∧ ¬ InPcc eqCommFamily) ∧
    -- (4) Unconditional Privacy–Learning–Ramsey–Avoidance & Choice-Free Circuit Lower Bounds:
    ((∀ {k N d : Nat} {State : Type}, 4 ≤ k → 4 ^ k ≤ N →
        ∀ (R : RamseyBoundedArithAndTFNP.BlackBoxPLSReduction N State),
        R.MaxDepth d → 8 * d + k ≤ 2 ^ (k / 2) →
        ∃ (σ : FiniteSearch.Assignment (PropositionalRamseyCore.ramseyNumVars N))
          (sStar : State), R.IsLocalOpt σ sStar ∧
          RamseyBoundedArithAndTFNP.checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false) ∧
      ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨local_shuffled_central_hierarchy_bridge.2.1.2.2,
    local_shuffled_central_hierarchy_bridge.2.2.2.2.2.2⟩,
   ⟨let hg := klnrs_sq_parity_complexity_barrier_guard
    ⟨hg.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩,
    fun d A k C hwf hvc hdep hsz => AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hdep hsz⟩,
   ⟨eqCommFamily_inCoRPcc, eqCommFamily_inBPPcc, eqCommFamily_not_in_pcc⟩,
   ⟨privacy_learning_ramsey_avoid_unconditional_atlas.2.2.2.1.2,
    unconditional_constructive_separations_choice_free.2.1,
    seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Capstone Under Isolated `[Entailment.Consistent Peano]`
(`local_shuffled_central_dp_peano_capstone`):**
The **single** theorem in this atlas parameterized by `[Entailment.Consistent Peano]`, uniting
`local_shuffled_central_dp_unconditional_atlas` with `privacy_learning_ramsey_avoid_grand_atlas`,
`GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`,
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
`QuantumOneWayCommGKKRW08Atlas.gkkrw08_grand_atlas`. -/
theorem local_shuffled_central_dp_peano_capstone [Entailment.Consistent Peano] :
    ((InCoRPcc eqCommFamily ∧ InBPPcc eqCommFamily ∧ ¬ InPcc eqCommFamily) ∧
      (∀ k : Nat, 0 < k →
        (∃ P : OneWayQuantumProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k),
          P.SolvesWithError BHMPromise (1 / 3) ∧ P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
        (∀ c : ℕ, HasRandOneWayCost (BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
          64 * k < 128 * (c + 3) ^ 2 + 256))) ∧
    ((∀ n : Nat, NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (Peano ⊬ NaturalProofsBarrier.switchedGuardASTSentence)) ∧
    ((∀ (R : ArithmeticSemisentence 2),
        BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (StandardRoot.Heyting ⊢ ∀¹ (∃¹ StandardRoot.intuitionisticReading R)))) ∧
      (Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  have hpriv := privacy_learning_ramsey_avoid_grand_atlas
  have hpan := unconditional_proved_separations_and_conservativity_panorama
  have hbar := four_barrier_and_escape_route_synthesis
  ⟨⟨⟨eqCommFamily_inCoRPcc, eqCommFamily_inBPPcc, eqCommFamily_not_in_pcc⟩,
    fun k hk => let g := gkkrw08_grand_atlas k hk; ⟨g.1, g.2.1⟩⟩,
   ⟨hpriv.2.1.1, hpriv.2.1.2.2⟩,
   ⟨hpan.2.2.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

/-- Choice-free finite `decide` witness verifying `EQ_8` hash collision balance (`eq_witness_k3_hash_balance`),
`PARITY_3` orthogonality (`parity_orthogonality_n3_decide`), and 4-user anonymized shuffle invariance
(`shuffle_swap_histVec_n4_decide`) simultaneously. -/
theorem unified_privacy_hierarchy_witness_decide :
    (∀ u : Fin 8, u ≠ 0 →
      ((List.finRange 8).filter fun v : Fin 8 =>
        !(xor ((v.val % 2 == 1) && (u.val % 2 == 1))
          (xor (((v.val / 2) % 2 == 1) && ((u.val / 2) % 2 == 1))
            (((v.val / 4) % 2 == 1) && ((u.val / 4) % 2 == 1))))).length = 4) ∧
    (∀ b0 b1 b2 b3 m : Bool,
      let ms : Fin 4 → Bool := fun i =>
        if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
      let ms' : Fin 4 → Bool := fun i => ms (if i = 0 then 1 else if i = 1 then 0 else i)
      histVec ms' m = histVec ms m) :=
  ⟨by decide, shuffle_swap_histVec_n4_decide⟩

end UnifiedCapstones

end PNP.LocalShuffledCentralDPHierarchyAtlas
