/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicPebblingSpaceCore
import PNP.NullstellensatzSpaceDegreeTradeoff
import PNP.PebblingDAGAndBWCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.ResolutionBlackboardSpaceCore
import PNP.GalesiKolodziejczykThapenPCRSpace
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.BlackboardProofSpaceCore

/-!
# Unconditional `PCR` and `NS` Size–Space Trade-Offs Over Every Field

This module establishes unconditional size–space and degree–space trade-offs for both blackboard
Polynomial Calculus Resolution (`PCRSpaceProof F`) and blackboard Nullstellensatz (`NSSpaceProof F`)
over every field `[Field F]`, following Beame–Beck–Impagliazzo (*SICOMP* 2016),
Beck–Nordström–Tang (*STOC* 2013), and de Rezende–Nordström–Risse (*FOCS* 2021):

1. **Direct length-preserving `NS` XOR-pebbling extraction (`nsSpace_to_algXORTrace` and
   `nsSpace_to_xorRefutation_len`)**: Extracts an `AlgXORTrace G` directly from any
   `NSSpaceProof F (pebXorCNF G)` with `tr.len = π.steps.length` and `tr.maxSpace ≤ 4 * nsMonomialSpace π`,
   avoiding the step-count overhead of simulating `NS` in `PCR`, and yielding an `XORRefutation G`
   with `ref.len = 2 * π.steps.length` and `ref.maxSpace ≤ 4 * nsMonomialSpace π + 3`.
2. **XOR-refutation size–space lower bound on `csTradeoffDAG` (`xorRefutation_csTradeoff_length_lb`)**:
   Proves `q * ((k - 2 * ref.maxSpace) * L - 1) < ref.len` whenever `q * (2 * ref.maxSpace) < m`
   for any `XORRefutation (csTradeoffDAG k L m hk hL hm)`.
3. **Unconditional `PCR_F` and `NS_F` size–space trade-offs over every `[Field F]`**:
   - `pcr_csTradeoff_length_space_lb_all_fields` and `ns_csTradeoff_length_space_lb_all_fields`:
     for every `q` with `q * (8 * s + 6) < m` (and unconditionally for `q = (m - 1) / (8 * s + 6)`),
     `q * ((k - (8 * s + 6)) * L - 1) < 2 * π.steps.length`.
   - `pcr_size_space_tradeoff_all_fields`: simultaneously exhibits on `pebXorCNF (csTradeoffDAG k L m)`
     (a) a linear-size constant-degree `PCR_F` refutation (`≤ 1000 * G.numVerts + 200`, degree `≤ 6`),
     (b) a constant-space constant-degree `PCR_F` refutation (monomial space `≤ 22`, degree `≤ 6`), and
     (c) the unconditional size–space trade-off lower bound over every `[Field F]`.
   - Explicit polynomial separation on `csTradeoffDAG B B (B ^ 2)`: `pebXorCNF G` has `O(B^3)` vertices
     and a degree-`6`, `O(B^3)`-size `PCR_F` refutation, yet every `PCR_F` or `NS_F` refutation of
     small monomial space `8 * s + 6 ≤ B / 2` requires length `> Ω(B^4 / (8 * s + 6))`.
   - Comparison with the Galesi–Kołodziejczyk–Thapen width-to-space barrier
     (`res_width_gt_implies_pcr_monomial_space_gt`): since `cnfWidth (pebXorCNF G) ≤ 6`, the pure
     Resolution-width lower bound yields no nontrivial monomial-space lower bound on `pebXorCNF G`,
     whereas XOR-pebbling projection establishes both `Ω(h)` degree–space separation and
     unconditional size–space trade-offs over every field.
-/

namespace PNP.PCRSizeSpaceTradeoffAllFields

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.AlgebraicPebblingSpaceCore
open PNP.NullstellensatzSpaceDegreeTradeoff


/-! ## Section 1: Direct Length-Preserving `NS` to `AlgXORTrace` and `XORRefutation` -/

private theorem nsSpaceRun_nil {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    nsSpaceRun cfg ([] : List (NSSpaceStep F n)) = cfg := by
  rfl

private theorem nsSpaceRun_cons {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (s : NSSpaceStep F n) (ss : List (NSSpaceStep F n)) :
    nsSpaceRun cfg (s :: ss) = nsSpaceRun (s.next cfg) ss := by
  rfl

private theorem nsSpaceRun_take_mem_nsSpaceTrace {F : Type} {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (steps : List (NSSpaceStep F n)) (k : Nat) :
    nsSpaceRun cfg (steps.take k) ∈ nsSpaceTrace cfg steps := by
  induction steps generalizing cfg k with
  | nil =>
      simp only [List.take_nil, nsSpaceRun_nil]
      exact List.mem_singleton_self cfg
  | cons s ss ih =>
      cases k with
      | zero =>
          simp only [List.take_zero, nsSpaceRun_nil]
          exact List.mem_cons_self
      | succ k =>
          simp only [List.take_succ_cons, nsSpaceRun_cons]
          exact List.mem_cons_of_mem cfg (ih (s.next cfg) k)

private theorem nsSpaceValid_getElem {F : Type} [CommRing F] {n : Nat}
    (cnf : CNF n) (cfg : List (SparsePoly F (2 * n)))
    (steps : List (NSSpaceStep F n)) (t : Nat) (ht : t < steps.length)
    (hv : nsSpaceValid cnf cfg steps) :
    (steps[t]).Valid cnf (nsSpaceRun cfg (steps.take t)) ∧
      nsSpaceRun cfg (steps.take (t + 1)) = (steps[t]).next (nsSpaceRun cfg (steps.take t)) := by
  induction steps generalizing cfg t with
  | nil => simp at ht
  | cons s ss ih =>
      cases t with
      | zero =>
          simp only [List.getElem_cons_zero, List.take_zero, List.take_succ_cons,
            nsSpaceRun_cons, nsSpaceRun_nil]
          exact ⟨hv.1, trivial⟩
      | succ t =>
          have ht' : t < ss.length := by simp at ht; exact ht
          simpa only [List.getElem_cons_succ, List.take_succ_cons, nsSpaceRun_cons] using
            ih (s.next cfg) t ht' hv.2

private theorem eval_pcrBoolAssign_bool {F : Type} [CommRing F] {n : Nat}
    (a : Assignment n) (v : Fin (2 * n)) :
    pcrBoolAssign F a v ^ 2 - pcrBoolAssign F a v = 0 := by
  dsimp only [pcrBoolAssign]
  split_ifs <;> ring

private theorem eval_pcrClausePoly_eq_zero_of_eval {F : Type} [CommRing F] {n : Nat}
    {c : Clause n} {a : Assignment n} (hc : c.eval a = true) :
    SparsePoly.evalHom (RingHom.id F) (pcrClausePoly F c) (pcrBoolAssign F a) = 0 := by
  dsimp only [pcrClausePoly, SparsePoly.evalHom]
  simp only [List.map_singleton, List.sum_singleton, RingHom.id_apply, one_mul, List.map_map]
  have hcAny : c.any (fun l => l.eval a) = true := hc
  obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hcAny
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨l, hl, ?_⟩
  dsimp only [Function.comp_apply, pcrTwinLitVar, pcrBoolAssign, Lit.eval] at hle ⊢
  cases hsign : l.sign
  · rw [hsign] at hle
    simp only [Bool.false_eq_true, ↓reduceIte, l.var.isLt, ↓reduceDIte]
    have hfalse : a l.var = false := by
      cases ha : a l.var
      · rfl
      · simp [ha] at hle
    simp [hfalse]
  · rw [hsign] at hle
    simp only [↓reduceIte]
    have hnot : ¬ (n + l.var.val < n) := by omega
    simp only [hnot, ↓reduceDIte]
    have htrue : a l.var = true := beq_iff_eq.mp hle
    simp [htrue]

private noncomputable def xorShadow_nsStep_step {F : Type} [Field F] {G : PebDAG}
    {cfg : List (SparsePoly F (2 * (2 * G.numVerts)))}
    {step : NSSpaceStep F (2 * G.numVerts)}
    (hv : step.Valid (pebXorCNF G) cfg)
    {st : XORShadowState G} (himp : st.implies cfg) :
    { st' : XORShadowState G //
      st'.S.card ≤ 4 * cfgPCRMonomialSpace (step.next cfg) ∧
      st'.D.length ≤ 2 * cfgPCRMonomialSpace (step.next cfg) ∧
      st'.implies (step.next cfg) ∧
      (st.P ⊆ st'.P ∨
        (∃ v, st.P ∩ { z | pebVertAx G v z } ⊆ st'.P) ∨
        st.P ∩ { z | z G.sink = false } ⊆ st'.P) } := by
  classical
  cases step with
  | zeroStep =>
      have himp' : st.implies (NSSpaceStep.zeroStep.next cfg) := by
        intro z hz a ha hDs p hp
        simp only [NSSpaceStep.next, List.mem_append, List.mem_singleton] at hp
        rcases hp with hmem | rfl
        · exact himp z hz a ha hDs p hmem
        · simp [SparsePoly.evalHom]
      have hcomp := xor_shadow_compress G st _ himp'
      let st' := Classical.choose hcomp
      have hst' := Classical.choose_spec hcomp
      exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inl hst'.1⟩
  | erase keep =>
      have himp' : st.implies ((NSSpaceStep.erase keep).next cfg) := by
        intro z hz a ha hDs p hp
        simp only [NSSpaceStep.next, List.mem_map] at hp
        obtain ⟨i, _, rfl⟩ := hp
        by_cases hi : i < cfg.length
        · have hget : cfg.getD i [] = cfg[i] := List.getD_eq_getElem cfg [] hi
          rw [hget]
          exact himp z hz a ha hDs cfg[i] (List.getElem_mem hi)
        · have hget : cfg.getD i [] = [] := by
            dsimp only [List.getD]
            rw [List.getElem?_eq_none (by omega)]
            rfl
          rw [hget]
          simp [SparsePoly.evalHom]
      have hcomp := xor_shadow_compress G st _ himp'
      let st' := Classical.choose hcomp
      have hst' := Classical.choose_spec hcomp
      exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inl hst'.1⟩
  | linCombStep a b i j p =>
      dsimp only [NSSpaceStep.Valid] at hv
      have hi : i < cfg.length := hv.1
      have hj : j < cfg.length := hv.2.1
      have hp_eq := hv.2.2
      have himp' : st.implies ((NSSpaceStep.linCombStep a b i j p).next cfg) := by
        intro z hz a' ha' hDs q hq
        simp only [NSSpaceStep.next, List.mem_append, List.mem_singleton] at hq
        rcases hq with hmem | rfl
        · exact himp z hz a' ha' hDs q hmem
        · rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq]
          simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, RingHom.id_apply,
            eval₂Hom_sparsePolyToMvPoly]
          rw [himp z hz a' ha' hDs cfg[i] (List.getElem_mem hi),
            himp z hz a' ha' hDs cfg[j] (List.getElem_mem hj), mul_zero, mul_zero, add_zero]
      have hcomp := xor_shadow_compress G st _ himp'
      let st' := Classical.choose hcomp
      have hst' := Classical.choose_spec hcomp
      exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inl hst'.1⟩
  | boolMulStep v mon p =>
      dsimp only [NSSpaceStep.Valid] at hv
      have himp' : st.implies ((NSSpaceStep.boolMulStep v mon p).next cfg) := by
        intro z hz a ha hDs q hq
        simp only [NSSpaceStep.next, List.mem_append, List.mem_singleton] at hq
        rcases hq with hmem | rfl
        · exact himp z hz a ha hDs q hmem
        · rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hv]
          simp only [map_mul, map_sub, map_pow, MvPolynomial.eval₂Hom_X']
          rw [eval_pcrBoolAssign_bool a v, mul_zero]
      have hcomp := xor_shadow_compress G st _ himp'
      let st' := Classical.choose hcomp
      have hst' := Classical.choose_spec hcomp
      exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inl hst'.1⟩
  | twinMulStep v mon p =>
      dsimp only [NSSpaceStep.Valid] at hv
      have himp' : st.implies ((NSSpaceStep.twinMulStep v mon p).next cfg) := by
        intro z hz a ha hDs q hq
        simp only [NSSpaceStep.next, List.mem_append, List.mem_singleton] at hq
        rcases hq with hmem | rfl
        · exact himp z hz a ha hDs q hmem
        · rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hv]
          simp only [map_mul, MvPolynomial.eval₂Hom_X', map_sub, map_add, map_one]
          rw [pcrBoolAssign_twin a v, mul_zero]
      have hcomp := xor_shadow_compress G st _ himp'
      let st' := Classical.choose hcomp
      have hst' := Classical.choose_spec hcomp
      exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inl hst'.1⟩
  | axiomMulStep c mon p =>
      dsimp only [NSSpaceStep.Valid] at hv
      have hc_mem : c ∈ pebXorCNF G := hv.1
      have hp_eq := hv.2
      by_cases hvert : ∃ v, c ∈ pebXorVertexClauses G v
      · let v := Classical.choose hvert
        have hcv : c ∈ pebXorVertexClauses G v := Classical.choose_spec hvert
        let preSt : XORShadowState G :=
          { S := st.S ∪ pebVertScope G v
            P := st.P ∩ { z | pebVertAx G v z }
            D := st.D
            P_local := fun z₁ z₂ hag ⟨hzP, hzAx⟩ =>
              ⟨st.P_local z₁ z₂ (fun x hx => hag x (Finset.mem_union_left _ hx)) hzP,
               pebVertAx_local (fun x hx => (hag x (Finset.mem_union_right _ hx)).symm) hzAx⟩
            D_pw := st.D_pw }
        have himp' : preSt.implies ((NSSpaceStep.axiomMulStep c mon p).next cfg) := by
          intro z ⟨hzP, hzAx⟩ a ha hDs q hq
          simp only [NSSpaceStep.next, List.mem_append, List.mem_singleton] at hq
          rcases hq with hmem | rfl
          · exact himp z hzP a ha hDs q hmem
          · have hceval := eval_pebXorVertexClauses_of_pebVertAx hzAx ha hcv
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq]
            simp only [map_mul, eval₂Hom_sparsePolyToMvPoly]
            rw [eval_pcrClausePoly_eq_zero_of_eval hceval, mul_zero]
        have hcomp := xor_shadow_compress G preSt _ himp'
        let st' := Classical.choose hcomp
        have hst' := Classical.choose_spec hcomp
        exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inr (Or.inl ⟨v, hst'.1⟩)⟩
      · have hcsink : c ∈ pebXorFalseClauses G G.sink := by
          rcases mem_pebXorCNF_cases hc_mem with h1 | h2
          · exact False.elim (hvert h1)
          · exact h2
        let preSt : XORShadowState G :=
          { S := insert G.sink st.S
            P := st.P ∩ { z | z G.sink = false }
            D := st.D
            P_local := fun z₁ z₂ hag ⟨hzP, hzS⟩ =>
              ⟨st.P_local z₁ z₂ (fun x hx => hag x (Finset.mem_insert_of_mem hx)) hzP,
               by change z₂ G.sink = false
                  rw [hag G.sink (Finset.mem_insert_self G.sink st.S)]
                  exact hzS⟩
            D_pw := st.D_pw }
        have himp' : preSt.implies ((NSSpaceStep.axiomMulStep c mon p).next cfg) := by
          intro z ⟨hzP, hzS⟩ a ha hDs q hq
          simp only [NSSpaceStep.next, List.mem_append, List.mem_singleton] at hq
          rcases hq with hmem | rfl
          · exact himp z hzP a ha hDs q hmem
          · have hceval := eval_pebXorFalseClauses_of_sink hzS ha hcsink
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq]
            simp only [map_mul, eval₂Hom_sparsePolyToMvPoly]
            rw [eval_pcrClausePoly_eq_zero_of_eval hceval, mul_zero]
        have hcomp := xor_shadow_compress G preSt _ himp'
        let st' := Classical.choose hcomp
        have hst' := Classical.choose_spec hcomp
        exact ⟨st', hst'.2.1, hst'.2.2.1, hst'.2.2.2, Or.inr (Or.inr hst'.1)⟩

private noncomputable def buildNSXORShadow {F : Type} [Field F] {G : PebDAG}
    (π : NSSpaceProof F (pebXorCNF G)) :
    ∀ (t : Nat), t ≤ π.steps.length →
      { st : XORShadowState G //
        st.S.card ≤ 4 * nsMonomialSpace π ∧
        st.D.length ≤ 2 * nsMonomialSpace π ∧
        st.implies (nsSpaceRun [] (π.steps.take t)) }
  | 0, _ =>
      ⟨{ S := ∅
         P := Set.univ
         D := []
         P_local := fun _ _ _ hz => hz
         D_pw := List.Pairwise.nil },
       by simp, by simp, by
        intro z _ a _ _ p hp
        simp only [List.take_zero, nsSpaceRun_nil, List.not_mem_nil] at hp⟩
  | t + 1, hle =>
      have ht : t < π.steps.length := by omega
      let prev := buildNSXORShadow π t (by omega)
      have hstep := nsSpaceValid_getElem (pebXorCNF G) [] π.steps t ht π.valid
      let res := xorShadow_nsStep_step hstep.1 prev.2.2.2
      have hmem_cfg : nsSpaceRun [] (π.steps.take (t + 1)) ∈ nsSpaceTrace [] π.steps :=
        nsSpaceRun_take_mem_nsSpaceTrace [] π.steps (t + 1)
      have hspace : cfgPCRMonomialSpace ((π.steps[t]).next (nsSpaceRun [] (π.steps.take t))) ≤
          nsMonomialSpace π := by
        rw [← hstep.2]
        exact cfgPCRMonomialSpace_le_nsMonomialSpace π hmem_cfg
      have hS_le : res.1.S.card ≤ 4 * nsMonomialSpace π := le_trans res.2.1 (by omega)
      have hD_le : res.1.D.length ≤ 2 * nsMonomialSpace π := le_trans res.2.2.1 (by omega)
      have himp : res.1.implies (nsSpaceRun [] (π.steps.take (t + 1))) := by
        rw [hstep.2]
        exact res.2.2.2.1
      ⟨res.1, hS_le, hD_le, himp⟩

private theorem buildNSXORShadow_step_rel {F : Type} [Field F] {G : PebDAG}
    (π : NSSpaceProof F (pebXorCNF G)) (t : Nat) (ht : t < π.steps.length) :
    (buildNSXORShadow π t (le_of_lt ht)).1.P ⊆ (buildNSXORShadow π (t + 1) ht).1.P ∨
    (∃ v, (buildNSXORShadow π t (le_of_lt ht)).1.P ∩ { z | pebVertAx G v z } ⊆
      (buildNSXORShadow π (t + 1) ht).1.P) ∨
    (buildNSXORShadow π t (le_of_lt ht)).1.P ∩ { z | z G.sink = false } ⊆
      (buildNSXORShadow π (t + 1) ht).1.P := by
  exact (xorShadow_nsStep_step (nsSpaceValid_getElem (pebXorCNF G) [] π.steps t ht π.valid).1
    (buildNSXORShadow π t (le_of_lt ht)).2.2.2).2.2.2.2

/-- Direct extraction of an `AlgXORTrace G` from any `NSSpaceProof F (pebXorCNF G)` without going
through `PCR` simulation, preserving the exact step count `tr.len = π.steps.length` and achieving
`tr.maxSpace ≤ 4 * nsMonomialSpace π`. -/
theorem nsSpace_to_algXORTrace {F : Type} [Field F] {G : PebDAG}
    (π : NSSpaceProof F (pebXorCNF G)) :
    ∃ tr : AlgXORTrace G,
      tr.len = π.steps.length ∧ tr.maxSpace ≤ 4 * nsMonomialSpace π := by
  classical
  let s := nsMonomialSpace π
  have hend_empty : (buildNSXORShadow π π.steps.length (le_refl _)).1.P = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    let stEnd := (buildNSXORShadow π π.steps.length (le_refl _)).1
    have himpEnd : stEnd.implies (nsSpaceRun [] π.steps) := by
      simpa only [List.take_length] using (buildNSXORShadow π π.steps.length (le_refl _)).2.2.2
    obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
    obtain ⟨a, ha_xor, hDs⟩ := xorBlocks_satisfiable stEnd.D stEnd.D_pw z
    have hax : xorVal a = z := funext ha_xor
    have hev := himpEnd z hz a hax hDs p_one hp_mem
    have h1 : SparsePoly.evalHom (RingHom.id F) p_one (pcrBoolAssign F a) = (1 : F) := by
      rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one]
      simp
    rw [h1] at hev
    exact one_ne_zero hev
  have hS0 : (buildNSXORShadow π 0 (Nat.zero_le _)).1.S = ∅ := rfl
  have hP0 : (buildNSXORShadow π 0 (Nat.zero_le _)).1.P = Set.univ := rfl
  let tr : AlgXORTrace G :=
    { len := π.steps.length
      maxSpace := 4 * s
      sets := fun t => if h : t ≤ π.steps.length then (buildNSXORShadow π t h).1.P else ∅
      supports := fun t => if h : t < π.steps.length then (buildNSXORShadow π t (le_of_lt h)).1.S else ∅
      start_univ := by simp only [Nat.zero_le, ↓reduceDIte, hP0]
      start_support_empty := by
        by_cases h : 0 < π.steps.length
        · simp only [h, ↓reduceDIte, hS0]
        · simp only [h, ↓reduceDIte]
      end_empty := by simp only [le_refl, ↓reduceDIte, hend_empty]
      end_support_empty := by
        have h : ¬ (π.steps.length < π.steps.length) := lt_irrefl _
        simp only [h, ↓reduceDIte]
      support_card_le := fun t _ => by
        by_cases h : t < π.steps.length
        · simp only [h, ↓reduceDIte]
          exact (buildNSXORShadow π t (le_of_lt h)).2.1
        · simp only [h, ↓reduceDIte, Finset.card_empty]
          exact Nat.zero_le _
      local_sets := fun t ht z z' hag hz => by
        by_cases h : t < π.steps.length
        · simp only [h, ↓reduceDIte] at hag
          simp only [ht, ↓reduceDIte] at hz ⊢
          exact (buildNSXORShadow π t ht).1.P_local z z' hag hz
        · have heq : t = π.steps.length := by omega
          subst heq
          simp only [le_refl, ↓reduceDIte, hend_empty, Set.mem_empty_iff_false] at hz
      step_valid := fun t ht => by
        have ht0 : t ≤ π.steps.length := le_of_lt ht
        have ht1 : t + 1 ≤ π.steps.length := ht
        simp only [ht0, ht1, ↓reduceDIte]
        exact buildNSXORShadow_step_rel π t ht }
  exact ⟨tr, rfl, le_rfl⟩

/-- Length-preserving extraction of an `XORRefutation G` from any `NSSpaceProof F (pebXorCNF G)`,
giving `ref.len = 2 * π.steps.length` and `ref.maxSpace ≤ 4 * nsMonomialSpace π + 3`. -/
theorem nsSpace_to_xorRefutation_len {F : Type} [Field F] {G : PebDAG}
    (π : NSSpaceProof F (pebXorCNF G)) :
    ∃ ref : XORRefutation G,
      ref.len = 2 * π.steps.length ∧ ref.maxSpace ≤ 4 * nsMonomialSpace π + 3 := by
  obtain ⟨tr, hlen, hspace⟩ := nsSpace_to_algXORTrace π
  obtain ⟨ref, hlen', hspace'⟩ := algXORTrace_to_xorRefutation G tr
  refine ⟨ref, ?_, ?_⟩
  · omega
  · omega


/-! ## Section 2: Unconditional `XORRefutation` Size–Space Lower Bound on `csTradeoffDAG` -/

private def csVertChain (k L : Nat) (_hk : 2 ≤ k) (hL : 1 ≤ L) (v : Nat) : Option (Fin k) :=
  if h1 : 0 < v ∧ v ≤ k * (L + 1) then
    some ⟨(v - 1) / (L + 1), by
      have hpos : v - 1 < k * (L + 1) := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < L + 1)).mpr (by simpa [Nat.mul_comm] using hpos)⟩
  else none

private def csVertSpineBlock (k L m : Nat) (hk : 2 ≤ k) (_hL : 1 ≤ L) (_hm : 1 ≤ m)
    (v : Nat) : Option (Fin m) :=
  if h1 : 1 + k * (L + 1) ≤ v ∧ v < 1 + k * (L + 1) + m * k then
    some ⟨(v - (1 + k * (L + 1))) / k, by
      have hsp : v - (1 + k * (L + 1)) < m * k := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by simpa [Nat.mul_comm] using hsp)⟩
  else none

private def csHitChains {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (U : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)) : Finset (Fin k) :=
  by
    classical
    exact U.biUnion (fun v => match csVertChain k L hk hL v.val with | some i => {i} | none => ∅)

private def csHitSpineBlocks {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (S : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)) : Finset (Fin m) :=
  by
    classical
    exact S.biUnion
      (fun v => match csVertSpineBlock k L m hk hL hm v.val with | some j => {j} | none => ∅)

private theorem not_mem_csHitChains_left {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    {A B : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)} {i : Fin k}
    (hnot : i ∉ csHitChains (A ∪ B)) : i ∉ csHitChains A := by
  classical
  intro hi
  apply hnot
  dsimp only [csHitChains] at hi ⊢
  obtain ⟨v, hv, hmem⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_left _ hv, hmem⟩

private theorem not_mem_csHitChains_right {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    {A B : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)} {i : Fin k}
    (hnot : i ∉ csHitChains (A ∪ B)) : i ∉ csHitChains B := by
  classical
  intro hi
  apply hnot
  dsimp only [csHitChains] at hi ⊢
  obtain ⟨v, hv, hmem⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hmem⟩

private theorem csHitChains_card_le {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (U : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)) :
    (csHitChains U).card ≤ U.card := by
  classical
  dsimp only [csHitChains]
  refine le_trans Finset.card_biUnion_le ?_
  calc
    ∑ v ∈ U, (match csVertChain k L hk hL v.val with | some i => ({i} : Finset (Fin k)) | none => ∅).card
        ≤ ∑ _v ∈ U, 1 := by
          apply Finset.sum_le_sum
          intro v _
          cases csVertChain k L hk hL v.val <;> simp
    _ = U.card := by simp

private theorem csHitSpineBlocks_card_le {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (S : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)) :
    (csHitSpineBlocks S).card ≤ S.card := by
  classical
  dsimp only [csHitSpineBlocks]
  refine le_trans Finset.card_biUnion_le ?_
  calc
    ∑ v ∈ S, (match csVertSpineBlock k L m hk hL hm v.val with | some j => ({j} : Finset (Fin m)) | none => ∅).card
        ≤ ∑ _v ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro v _
          cases csVertSpineBlock k L m hk hL hm v.val <;> simp
    _ = S.card := by simp

private theorem csVertChain_csChainVert {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L)
    (i : Fin k) (t : Fin (L + 1)) :
    csVertChain k L hk hL (csChainVert k L m i t).val = some i := by
  have hbnd : 0 < 1 + i.val * (L + 1) + t.val ∧ 1 + i.val * (L + 1) + t.val ≤ k * (L + 1) := by
    have hi := i.isLt
    have ht := t.isLt
    have hmul : i.val * (L + 1) + (L + 1) ≤ k * (L + 1) := by
      have : i.val + 1 ≤ k := hi
      calc
        i.val * (L + 1) + (L + 1) = (i.val + 1) * (L + 1) := by ring
        _ ≤ k * (L + 1) := Nat.mul_le_mul_right (L + 1) this
    omega
  have hsub : 1 + i.val * (L + 1) + t.val - 1 = t.val + (L + 1) * i.val := by
    rw [show 1 + i.val * (L + 1) + t.val = 1 + (t.val + (L + 1) * i.val) by ring,
      Nat.add_sub_cancel_left]
  dsimp only [csVertChain, csChainVert]
  split_ifs
  congr 1
  ext
  dsimp only
  rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < L + 1), Nat.div_eq_of_lt t.isLt, Nat.zero_add]

private theorem csVertSpineBlock_csSpineVert {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (j : Fin m) (i : Fin k) :
    csVertSpineBlock k L m hk hL hm (csSpineVert k L m j i).val = some j := by
  have hbnd : 1 + k * (L + 1) ≤ 1 + k * (L + 1) + j.val * k + i.val ∧
      1 + k * (L + 1) + j.val * k + i.val < 1 + k * (L + 1) + m * k := by
    have hj := j.isLt
    have hi := i.isLt
    have hmul : j.val * k + k ≤ m * k := by
      have : j.val + 1 ≤ m := hj
      calc
        j.val * k + k = (j.val + 1) * k := by ring
        _ ≤ m * k := Nat.mul_le_mul_right k this
    omega
  have hsub : 1 + k * (L + 1) + j.val * k + i.val - (1 + k * (L + 1)) = i.val + k * j.val := by
    rw [show 1 + k * (L + 1) + j.val * k + i.val = (1 + k * (L + 1)) + (i.val + k * j.val) by ring,
      Nat.add_sub_cancel_left]
  dsimp only [csVertSpineBlock, csSpineVert]
  split_ifs
  congr 1
  ext
  dsimp only
  rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt i.isLt, Nat.zero_add]

private theorem csChainVert_not_mem_of_not_hit {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    {U : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)}
    {i : Fin k} (hnot : i ∉ csHitChains U) (t : Fin (L + 1))
    {v : Fin (csTradeoffDAG k L m hk hL hm).numVerts} (hv : v.val = (csChainVert k L m i t).val) :
    v ∉ U := by
  intro hmem
  apply hnot
  dsimp only [csHitChains]
  refine Finset.mem_biUnion.mpr ⟨v, hmem, ?_⟩
  rw [hv, csVertChain_csChainVert hk hL]
  exact Finset.mem_singleton_self i

private theorem csSpineVert_not_mem_of_not_hit {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    {S : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)}
    {j : Fin m} (hnot : j ∉ csHitSpineBlocks S) (i : Fin k)
    {v : Fin (csTradeoffDAG k L m hk hL hm).numVerts} (hv : v.val = (csSpineVert k L m j i).val) :
    v ∉ S := by
  intro hmem
  apply hnot
  dsimp only [csHitSpineBlocks]
  refine Finset.mem_biUnion.mpr ⟨v, hmem, ?_⟩
  rw [hv, csVertSpineBlock_csSpineVert hk hL hm]
  exact Finset.mem_singleton_self j

/-- Canonical cut assignment on `csTradeoffDAG k L m` via vertex index `v : Nat`. -/
private def csZCutVal (k L m : Nat) (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat) (v : Nat) : Bool :=
  if v = 0 then true
  else if v ≤ k * (L + 1) then
    let pos := v - 1
    let i := pos / (L + 1)
    let t := pos % (L + 1)
    if i = i₀.val then decide (t < t₀) else true
  else
    let sp := v - (1 + k * (L + 1))
    decide (sp < j₀.val * k + i₀.val)

/-- Canonical cut assignment on `csTradeoffDAG k L m`: sets all vertices `true` except
chain `i₀` from height `t₀` upwards (`t ≥ t₀`) and the spine from `(j₀, i₀)` onwards. -/
private def csZCut (k L m : Nat) (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat) :
    Fin (1 + k * (L + 1) + m * k) → Bool :=
  fun v => csZCutVal k L m j₀ i₀ t₀ v.val

private theorem csZCutVal_chain_ne {k L m : Nat} (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat)
    {i : Fin k} (hne : i ≠ i₀) (t : Fin (L + 1)) :
    csZCutVal k L m j₀ i₀ t₀ (csChainVert k L m i t).val = true := by
  dsimp only [csZCutVal, csChainVert]
  have hi := i.isLt
  have ht := t.isLt
  have hne0 : ¬ (1 + i.val * (L + 1) + t.val = 0) := by omega
  have hle : 1 + i.val * (L + 1) + t.val ≤ k * (L + 1) := by
    have h1 : i.val + 1 ≤ k := hi
    calc
      1 + i.val * (L + 1) + t.val ≤ (i.val + 1) * (L + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ k * (L + 1) := Nat.mul_le_mul_right (L + 1) h1
  simp only [hne0, ↓reduceIte, hle]
  have hsub : 1 + i.val * (L + 1) + t.val - 1 = t.val + (L + 1) * i.val := by
    rw [show 1 + i.val * (L + 1) + t.val = 1 + (t.val + (L + 1) * i.val) by ring,
      Nat.add_sub_cancel_left]
  have hdiv : (1 + i.val * (L + 1) + t.val - 1) / (L + 1) = i.val := by
    rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < L + 1), Nat.div_eq_of_lt ht, Nat.zero_add]
  rw [hdiv]
  have hneVal : i.val ≠ i₀.val := fun h => hne (Fin.ext h)
  simp only [hneVal, ↓reduceIte]

private theorem csZCutVal_chain_eq {k L m : Nat} (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat)
    (t : Fin (L + 1)) :
    csZCutVal k L m j₀ i₀ t₀ (csChainVert k L m i₀ t).val = decide (t.val < t₀) := by
  dsimp only [csZCutVal, csChainVert]
  have hi := i₀.isLt
  have ht := t.isLt
  have hne0 : ¬ (1 + i₀.val * (L + 1) + t.val = 0) := by omega
  have hle : 1 + i₀.val * (L + 1) + t.val ≤ k * (L + 1) := by
    have h1 : i₀.val + 1 ≤ k := hi
    calc
      1 + i₀.val * (L + 1) + t.val ≤ (i₀.val + 1) * (L + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ k * (L + 1) := Nat.mul_le_mul_right (L + 1) h1
  simp only [hne0, ↓reduceIte, hle]
  have hsub : 1 + i₀.val * (L + 1) + t.val - 1 = t.val + (L + 1) * i₀.val := by
    rw [show 1 + i₀.val * (L + 1) + t.val = 1 + (t.val + (L + 1) * i₀.val) by ring,
      Nat.add_sub_cancel_left]
  have hdiv : (1 + i₀.val * (L + 1) + t.val - 1) / (L + 1) = i₀.val := by
    rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < L + 1), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : (1 + i₀.val * (L + 1) + t.val - 1) % (L + 1) = t.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  rw [hdiv, hmod]
  simp

private theorem csZCutVal_spine_ne {k L m : Nat} (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat)
    {j : Fin m} (hne : j ≠ j₀) (i : Fin k) :
    csZCutVal k L m j₀ i₀ t₀ (csSpineVert k L m j i).val = decide (j.val < j₀.val) := by
  dsimp only [csZCutVal, csSpineVert]
  have hne0 : ¬ (1 + k * (L + 1) + j.val * k + i.val = 0) := by omega
  have hnle : ¬ (1 + k * (L + 1) + j.val * k + i.val ≤ k * (L + 1)) := by omega
  simp only [hne0, ↓reduceIte, hnle]
  have hsub : 1 + k * (L + 1) + j.val * k + i.val - (1 + k * (L + 1)) = j.val * k + i.val := by
    rw [show 1 + k * (L + 1) + j.val * k + i.val = (1 + k * (L + 1)) + (j.val * k + i.val) by ring,
      Nat.add_sub_cancel_left]
  rw [hsub]
  have hneVal : j.val ≠ j₀.val := fun h => hne (Fin.ext h)
  by_cases hlt : j.val < j₀.val
  · have hsp : j.val * k + i.val < j₀.val * k + i₀.val := by
      have hi := i.isLt
      have h1 : j.val + 1 ≤ j₀.val := hlt
      calc
        j.val * k + i.val < (j.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ j₀.val * k := Nat.mul_le_mul_right k h1
        _ ≤ j₀.val * k + i₀.val := Nat.le_add_right _ _
    simp [hlt, hsp]
  · have hgt : j₀.val < j.val := by omega
    have hsp : ¬ (j.val * k + i.val < j₀.val * k + i₀.val) := by
      have hi0 := i₀.isLt
      have h1 : j₀.val + 1 ≤ j.val := hgt
      have h2 : j₀.val * k + i₀.val < (j₀.val + 1) * k := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : (j₀.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k h1
      omega
    simp [hlt, hsp]

private theorem csZCut_chain_eq {k L m : Nat} (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat)
    (t : Fin (L + 1)) :
    csZCut k L m j₀ i₀ t₀ (csChainVert k L m i₀ t) = decide (t.val < t₀) :=
  csZCutVal_chain_eq j₀ i₀ t₀ t

private theorem csZCut_chain_ne {k L m : Nat} (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat)
    {i : Fin k} (hne : i ≠ i₀) (t : Fin (L + 1)) :
    csZCut k L m j₀ i₀ t₀ (csChainVert k L m i t) = true :=
  csZCutVal_chain_ne j₀ i₀ t₀ hne t

private theorem csZCut_agree_on_support {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    {S : Finset (Fin (csTradeoffDAG k L m hk hL hm).numVerts)}
    {j₀ : Fin m} (hj₀ : j₀ ∉ csHitSpineBlocks S)
    {i₁ i₂ : Fin k} (hi₁ : i₁ ∉ csHitChains S) (hi₂ : i₂ ∉ csHitChains S)
    {t₁ t₂ : Nat} {v : Fin (csTradeoffDAG k L m hk hL hm).numVerts} (hv : v ∈ S) :
    csZCutVal k L m j₀ i₂ t₂ v.val = csZCutVal k L m j₀ i₁ t₁ v.val := by
  by_cases h0 : v.val = 0
  · dsimp only [csZCutVal]; simp [h0]
  · by_cases hch : v.val ≤ k * (L + 1)
    · have hpos : v.val - 1 < k * (L + 1) := by omega
      let i : Fin k := ⟨(v.val - 1) / (L + 1),
        (Nat.div_lt_iff_lt_mul (by omega : 0 < L + 1)).mpr (by simpa [Nat.mul_comm] using hpos)⟩
      let t : Fin (L + 1) := ⟨(v.val - 1) % (L + 1), Nat.mod_lt _ (by omega)⟩
      have hveq : v.val = (csChainVert k L m i t).val := by
        dsimp only [csChainVert, i, t]
        have hdm := Nat.div_add_mod (v.val - 1) (L + 1)
        rw [Nat.mul_comm (L + 1)] at hdm
        omega
      have hne1 : i ≠ i₁ := by
        intro heqi
        subst heqi
        exact csChainVert_not_mem_of_not_hit hi₁ t hveq hv
      have hne2 : i ≠ i₂ := by
        intro heqi
        subst heqi
        exact csChainVert_not_mem_of_not_hit hi₂ t hveq hv
      rw [hveq, csZCutVal_chain_ne j₀ i₂ t₂ hne2 t, csZCutVal_chain_ne j₀ i₁ t₁ hne1 t]
    · have hv_lt := v.isLt
      dsimp only [csTradeoffDAG] at hv_lt
      have hsp : v.val - (1 + k * (L + 1)) < m * k := by omega
      let j : Fin m := ⟨(v.val - (1 + k * (L + 1))) / k,
        (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by simpa [Nat.mul_comm] using hsp)⟩
      let i : Fin k := ⟨(v.val - (1 + k * (L + 1))) % k, Nat.mod_lt _ (by omega)⟩
      have hveq : v.val = (csSpineVert k L m j i).val := by
        dsimp only [csSpineVert, j, i]
        have hdm := Nat.div_add_mod (v.val - (1 + k * (L + 1))) k
        rw [Nat.mul_comm k] at hdm
        omega
      have hnej : j ≠ j₀ := by
        intro heqj
        subst heqj
        exact csSpineVert_not_mem_of_not_hit hj₀ i hveq hv
      rw [hveq, csZCutVal_spine_ne j₀ i₂ t₂ hnej i, csZCutVal_spine_ne j₀ i₁ t₁ hnej i]

private theorem csZCut_sink_false {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (j₀ : Fin m) (i₀ : Fin k) (t₀ : Nat) :
    csZCut k L m j₀ i₀ t₀ (csTradeoffDAG k L m hk hL hm).sink = false := by
  dsimp only [csTradeoffDAG, csZCut, csZCutVal, csSpineVert]
  have hne0 : ¬ (1 + k * (L + 1) + (m - 1) * k + (k - 1) = 0) := by omega
  have hnle : ¬ (1 + k * (L + 1) + (m - 1) * k + (k - 1) ≤ k * (L + 1)) := by omega
  simp only [hne0, ↓reduceIte, hnle]
  have hsub : 1 + k * (L + 1) + (m - 1) * k + (k - 1) - (1 + k * (L + 1)) =
      (m - 1) * k + (k - 1) := by
    rw [show 1 + k * (L + 1) + (m - 1) * k + (k - 1) =
        (1 + k * (L + 1)) + ((m - 1) * k + (k - 1)) by ring, Nat.add_sub_cancel_left]
  rw [hsub]
  have hle : j₀.val * k + i₀.val ≤ (m - 1) * k + (k - 1) := by
    have hj : j₀.val ≤ m - 1 := by have := j₀.isLt; omega
    have hi : i₀.val ≤ k - 1 := by have := i₀.isLt; omega
    exact Nat.add_le_add (Nat.mul_le_mul_right k hj) hi
  simp [show ¬ ((m - 1) * k + (k - 1) < j₀.val * k + i₀.val) by omega]

private theorem csZCut_pebVertAx {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (j₀ : Fin m) (i₀ : Fin k) {t₀ : Nat} (ht₀1 : 1 ≤ t₀) (ht₀L : t₀ ≤ L)
    {v : Fin (1 + k * (L + 1) + m * k)}
    (hne : v ≠ csChainVert k L m i₀ ⟨t₀, by omega⟩) :
    pebVertAx (csTradeoffDAG k L m hk hL hm) v (csZCut k L m j₀ i₀ t₀) := by
  dsimp only [pebVertAx, csTradeoffDAG, csTradeoffParents]
  by_cases h0 : v.val = 0
  · simp only [h0, ↓reduceDIte]
    dsimp only [csZCut, csZCutVal]
    simp [h0]
  · by_cases hch : v.val ≤ k * (L + 1)
    · simp only [h0, ↓reduceDIte, hch]
      let pos := v.val - 1
      let i := pos / (L + 1)
      let t := pos % (L + 1)
      have hi : i < k :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < L + 1)).mpr
          (by simpa [Nat.mul_comm] using show pos < k * (L + 1) by omega)
      have ht : t < L + 1 := Nat.mod_lt _ (by omega)
      have hv_eq : v = csChainVert k L m ⟨i, hi⟩ ⟨t, ht⟩ := by
        ext
        dsimp only [csChainVert, i, t, pos]
        have hdm := Nat.div_add_mod (v.val - 1) (L + 1)
        rw [Nat.mul_comm (L + 1)] at hdm
        omega
      by_cases ht0 : (v.val - 1) % (L + 1) = 0
      · simp only [ht0, ↓reduceDIte]
        rw [hv_eq]
        by_cases heqi : (⟨i, hi⟩ : Fin k) = i₀
        · subst heqi; rw [csZCut_chain_eq]
          have hteq0 : t = 0 := ht0
          simp [hteq0, show 0 < t₀ by omega]
        · exact csZCut_chain_ne j₀ i₀ t₀ heqi ⟨t, ht⟩
      · by_cases ht1 : (v.val - 1) % (L + 1) = 1
        · simp only [↓reduceDIte, ht1]
          intro _
          rw [hv_eq]
          by_cases heqi : (⟨i, hi⟩ : Fin k) = i₀
          · rw [heqi, csZCut_chain_eq]
            have htne : t ≠ t₀ := by
              intro hteq
              apply hne
              rw [hv_eq, heqi]
              congr 1
              exact Fin.ext hteq
            have hteq1 : t = 1 := ht1
            have hlt : t < t₀ := by omega
            simp [hlt]
          · exact csZCut_chain_ne j₀ i₀ t₀ heqi ⟨t, ht⟩
        · simp only [ht0, ↓reduceDIte, ht1]
          intro hpar
          have hpar1 : csZCut k L m j₀ i₀ t₀ (csChainVert k L m ⟨i, hi⟩ ⟨t - 1, by omega⟩) = true :=
            (Bool.and_eq_true_iff.mp hpar).1
          by_cases heqi : (⟨i, hi⟩ : Fin k) = i₀
          · rw [heqi, csZCut_chain_eq] at hpar1
            rw [hv_eq, heqi, csZCut_chain_eq]
            have hlt1 : t - 1 < t₀ := by simpa using hpar1
            have htne : t ≠ t₀ := by
              intro hteq
              apply hne
              rw [hv_eq, heqi]
              congr 1
              exact Fin.ext hteq
            have hlt : t < t₀ := by omega
            simp [hlt]
          · rw [hv_eq]
            exact csZCut_chain_ne j₀ i₀ t₀ heqi ⟨t, ht⟩
    · simp only [h0, ↓reduceDIte, hch]
      let sp := v.val - (1 + k * (L + 1))
      have hv_lt := v.isLt
      have hsp_lt : sp < m * k := by omega
      let j := sp / k
      let i := sp % k
      have hi : i < k := Nat.mod_lt _ (by omega)
      have hzv : csZCut k L m j₀ i₀ t₀ v = decide (sp < j₀.val * k + i₀.val) := by
        dsimp only [csZCut, csZCutVal, sp]; simp [h0, hch]
      by_cases hsp0 : v.val - (1 + k * (L + 1)) = 0
      · simp only [hsp0, ↓reduceDIte]
        intro hpar
        have hpar2 : csZCut k L m j₀ i₀ t₀ (csChainVert k L m ⟨0, by omega⟩ ⟨L, by omega⟩) = true :=
          (Bool.and_eq_true_iff.mp hpar).2
        rw [hzv]
        by_cases hlt : sp < j₀.val * k + i₀.val
        · simp [hlt]
        · exfalso
          have hi0 : i₀.val = 0 := by change v.val - (1 + k * (L + 1)) = 0 at hsp0; omega
          have heqi0 : (⟨0, by omega⟩ : Fin k) = i₀ := Fin.ext hi0.symm
          rw [heqi0, csZCut_chain_eq] at hpar2
          have hLlt : L < t₀ := by simpa using hpar2
          omega
      · simp only [hsp0, ↓reduceDIte]
        intro hpar
        let sp' := sp - 1
        have hsp'_lt : sp' < m * k := by omega
        let j' := sp' / k
        let i' := sp' % k
        have hj' : j' < m :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by simpa [Nat.mul_comm] using hsp'_lt)
        have hi' : i' < k := Nat.mod_lt _ (by omega)
        have hpar1 : csZCut k L m j₀ i₀ t₀ (csSpineVert k L m ⟨j', hj'⟩ ⟨i', hi'⟩) = true :=
          (Bool.and_eq_true_iff.mp hpar).1
        have hpar2 : csZCut k L m j₀ i₀ t₀ (csChainVert k L m ⟨i, hi⟩ ⟨L, by omega⟩) = true :=
          (Bool.and_eq_true_iff.mp hpar).2
        have hsp'_eq : j' * k + i' = sp' := by
          dsimp only [j', i']
          rw [Nat.mul_comm]
          exact Nat.div_add_mod sp' k
        have hzsp' : csZCut k L m j₀ i₀ t₀ (csSpineVert k L m ⟨j', hj'⟩ ⟨i', hi'⟩) =
            decide (sp' < j₀.val * k + i₀.val) := by
          dsimp only [csZCut, csZCutVal, csSpineVert]
          have ha0 : ¬ (1 + k * (L + 1) + j' * k + i' = 0) := by omega
          have hanle : ¬ (1 + k * (L + 1) + j' * k + i' ≤ k * (L + 1)) := by omega
          simp only [ha0, ↓reduceIte, hanle]
          have hsub' : 1 + k * (L + 1) + j' * k + i' - (1 + k * (L + 1)) = sp' := by
            rw [show 1 + k * (L + 1) + j' * k + i' = (1 + k * (L + 1)) + (j' * k + i') by ring,
              Nat.add_sub_cancel_left, hsp'_eq]
          rw [hsub']
        rw [hzsp'] at hpar1
        have hlt' : sp' < j₀.val * k + i₀.val := by simpa using hpar1
        rw [hzv]
        by_cases hlt : sp < j₀.val * k + i₀.val
        · simp [hlt]
        · exfalso
          have hspeq : sp = j₀.val * k + i₀.val := by omega
          have himod : i = i₀.val := by
            dsimp only [i]
            rw [hspeq, Nat.mul_comm j₀.val k, Nat.add_comm (k * j₀.val) i₀.val,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₀.isLt]
          have heqi : (⟨i, hi⟩ : Fin k) = i₀ := Fin.ext himod
          rw [heqi, csZCut_chain_eq] at hpar2
          have hLlt : L < t₀ := by simpa using hpar2
          omega

private noncomputable def xorRefStepVerts {G : PebDAG} (ref : XORRefutation G) (t : Nat) :
    Finset (Fin G.numVerts) :=
  by
    classical
    exact
      if ht : t < ref.len then
        if _h1 : ref.sets t ⊆ ref.sets (t + 1) then ∅
        else if _h2 : ref.sets t ∩ { z | z G.sink = false } ⊆ ref.sets (t + 1) then ∅
        else
          have hex : ∃ v, ref.sets t ∩ { z | pebVertAx G v z } ⊆ ref.sets (t + 1) ∧
              ref.sets (t + 1) ⊆ ref.sets t := by
            rcases ref.step_valid t ht with h1 | h2 | h3
            · exact False.elim (_h1 h1)
            · exact h2
            · exact False.elim (_h2 h3.1)
          {Classical.choose hex}
      else ∅

private theorem xorRefStepVerts_card_le {G : PebDAG} (ref : XORRefutation G) (t : Nat) :
    (xorRefStepVerts ref t).card ≤ 1 := by
  classical
  dsimp only [xorRefStepVerts]
  split_ifs <;> simp

private theorem xorRefStepVerts_preserve {G : PebDAG} (ref : XORRefutation G)
    {t : Nat} (ht : t < ref.len) {z : Fin G.numVerts → Bool}
    (hz : z ∈ ref.sets t) (hsink : z G.sink = false)
    (hax : ∀ v ∈ xorRefStepVerts ref t, pebVertAx G v z) :
    z ∈ ref.sets (t + 1) := by
  classical
  dsimp only [xorRefStepVerts] at hax
  simp only [ht, ↓reduceDIte] at hax
  split_ifs at hax with h1 h2
  · exact h1 hz
  · exact h2 ⟨hz, hsink⟩
  · have hex : ∃ v, ref.sets t ∩ { z | pebVertAx G v z } ⊆ ref.sets (t + 1) ∧
        ref.sets (t + 1) ⊆ ref.sets t := by
      rcases ref.step_valid t ht with h1' | h2' | h3'
      · exact False.elim (h1 h1')
      · exact h2'
      · exact False.elim (h2 h3'.1)
    let v := Classical.choose hex
    have hv := Classical.choose_spec hex
    exact hv.1 ⟨hz, hax v (Finset.mem_singleton_self v)⟩

private theorem xorRef_window_preserve {k L m : Nat} {hk : 2 ≤ k} {hL : 1 ≤ L} {hm : 1 ≤ m}
    (ref : XORRefutation (csTradeoffDAG k L m hk hL hm))
    (a b : Nat) (hab : a ≤ b) (hblen : b ≤ ref.len)
    (hSbound : 2 * ref.maxSpace < k)
    (hlen : b - a < (k - 2 * ref.maxSpace) * L) :
    ∃ (i₀ : Fin k) (t₀ : Nat),
      1 ≤ t₀ ∧ t₀ ≤ L ∧
      i₀ ∉ csHitChains (ref.supports a ∪ ref.supports b) ∧
      ∀ (j₀ : Fin m),
        csZCut k L m j₀ i₀ t₀ ∈ ref.sets a →
        csZCut k L m j₀ i₀ t₀ ∈ ref.sets b := by
  classical
  let G := csTradeoffDAG k L m hk hL hm
  let U := ref.supports a ∪ ref.supports b
  let goodChains := (Finset.univ : Finset (Fin k)).filter (fun i => i ∉ csHitChains U)
  have hUcard : U.card ≤ 2 * ref.maxSpace := by
    have ha := ref.support_card_le a (le_trans hab hblen)
    have hb := ref.support_card_le b hblen
    calc
      U.card ≤ (ref.supports a).card + (ref.supports b).card := Finset.card_union_le _ _
      _ ≤ 2 * ref.maxSpace := by omega
  have hgoodCard : k - 2 * ref.maxSpace ≤ goodChains.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (csHitChains U)
    have hsdiff : (Finset.univ : Finset (Fin k)) \ csHitChains U = goodChains := by
      ext i; simp [goodChains]
    have hinter : ((Finset.univ : Finset (Fin k)) ∩ csHitChains U).card ≤ (csHitChains U).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hhit := csHitChains_card_le U
    rw [hsdiff, Finset.card_univ, Fintype.card_fin] at h1
    omega
  let targetFin := goodChains ×ˢ (Finset.univ : Finset (Fin L))
  let mapVert : Fin k × Fin L → Fin G.numVerts :=
    fun p => csChainVert k L m p.1 ⟨p.2.val + 1, by omega⟩
  let goodTargets := targetFin.image mapVert
  have hinj : ∀ p₁ ∈ targetFin, ∀ p₂ ∈ targetFin, mapVert p₁ = mapVert p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ heq
    have hval : (mapVert p₁).val = (mapVert p₂).val := congrArg Fin.val heq
    dsimp only [mapVert, csChainVert] at hval
    have h1 : p₁.1.val * (L + 1) + (p₁.2.val + 1) = p₂.1.val * (L + 1) + (p₂.2.val + 1) := by
      omega
    have hdm1 : (p₁.1.val * (L + 1) + (p₁.2.val + 1)) / (L + 1) = p₁.1.val := by
      rw [Nat.add_comm, Nat.mul_comm p₁.1.val,
        Nat.add_mul_div_left _ _ (by omega : 0 < L + 1),
        Nat.div_eq_of_lt (by omega : p₁.2.val + 1 < L + 1), Nat.zero_add]
    have hdm2 : (p₂.1.val * (L + 1) + (p₂.2.val + 1)) / (L + 1) = p₂.1.val := by
      rw [Nat.add_comm, Nat.mul_comm p₂.1.val,
        Nat.add_mul_div_left _ _ (by omega : 0 < L + 1),
        Nat.div_eq_of_lt (by omega : p₂.2.val + 1 < L + 1), Nat.zero_add]
    have hi_eq : p₁.1.val = p₂.1.val := by rw [← hdm1, ← hdm2, h1]
    have ht_eq : p₁.2.val = p₂.2.val := by rw [hi_eq] at h1; omega
    ext <;> simp [hi_eq, ht_eq]
  have htargetsCard : goodChains.card * L = goodTargets.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  let touched := (Finset.Ico a b).biUnion (xorRefStepVerts ref)
  have htouchedCard : touched.card ≤ b - a := by
    refine le_trans Finset.card_biUnion_le ?_
    calc
      ∑ t ∈ Finset.Ico a b, (xorRefStepVerts ref t).card
          ≤ ∑ _t ∈ Finset.Ico a b, 1 := by
            apply Finset.sum_le_sum
            intro t _; exact xorRefStepVerts_card_le ref t
      _ = b - a := by simp
  have hlt_card : touched.card < goodTargets.card := by
    have hmul : (k - 2 * ref.maxSpace) * L ≤ goodChains.card * L := Nat.mul_le_mul_right L hgoodCard
    rw [htargetsCard] at hmul
    omega
  have hne : (goodTargets \ touched).Nonempty := Finset.card_pos.mp (by
    have h := Finset.card_sdiff_add_card_inter goodTargets touched
    have hinter : (goodTargets ∩ touched).card ≤ touched.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega)
  obtain ⟨w, hw⟩ := hne
  rw [Finset.mem_sdiff] at hw
  obtain ⟨hwT, hwNot⟩ := hw
  obtain ⟨⟨i₀, t₀'⟩, hpMem, rfl⟩ := Finset.mem_image.mp hwT
  rw [Finset.mem_product] at hpMem
  have hi₀Good : i₀ ∉ csHitChains U := (Finset.mem_filter.mp hpMem.1).2
  let t₀ := t₀'.val + 1
  have ht₀1 : 1 ≤ t₀ := by omega
  have ht₀L : t₀ ≤ L := by omega
  refine ⟨i₀, t₀, ht₀1, ht₀L, hi₀Good, ?_⟩
  intro j₀ hza
  have hstep_walk : ∀ d : Nat, a + d ≤ b → csZCut k L m j₀ i₀ t₀ ∈ ref.sets (a + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hza
    | succ d ih =>
        intro had
        have hprev := ih (by omega)
        have ht_lt : a + d < ref.len := by omega
        apply xorRefStepVerts_preserve ref ht_lt hprev (csZCut_sink_false j₀ i₀ t₀)
        intro v hv
        apply csZCut_pebVertAx j₀ i₀ ht₀1 ht₀L
        intro hveq
        apply hwNot
        refine Finset.mem_biUnion.mpr ⟨a + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [show mapVert (i₀, t₀') = v from hveq.symm]
        exact hv
  have hres := hstep_walk (b - a) (by omega)
  rwa [Nat.add_sub_cancel' hab] at hres

/-- **Unconditional `XORRefutation` Length–Space Trade-Off on `csTradeoffDAG`
(`xorRefutation_csTradeoff_length_lb`):** For all `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, any
`ref : XORRefutation (csTradeoffDAG k L m hk hL hm)`, and any `q` satisfying
`q * (2 * ref.maxSpace) < m`, we have `q * ((k - 2 * ref.maxSpace) * L - 1) < ref.len`. -/
theorem xorRefutation_csTradeoff_length_lb (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (ref : XORRefutation (csTradeoffDAG k L m hk hL hm)) (q : Nat)
    (hq : q * (2 * ref.maxSpace) < m) :
    q * ((k - 2 * ref.maxSpace) * L - 1) < ref.len := by
  have hlen_pos : 0 < ref.len := by
    by_contra h0
    have hlen0 : ref.len = 0 := by omega
    have hmem : (fun _ => false) ∈ ref.sets ref.len := by
      rw [hlen0, ref.start_univ]; exact Set.mem_univ _
    rw [ref.end_empty] at hmem
    exact hmem
  let W := (k - 2 * ref.maxSpace) * L - 1
  by_cases hq0 : q = 0
  · subst hq0; simpa using hlen_pos
  by_cases hW0 : W = 0
  · rw [show (k - 2 * ref.maxSpace) * L - 1 = W from rfl, hW0, Nat.mul_zero]
    exact hlen_pos
  have hW_pos : 1 ≤ W := by omega
  have hS_lt_k : 2 * ref.maxSpace < k := by
    by_contra hge
    have hsub0 : k - 2 * ref.maxSpace = 0 := by omega
    have hW' : W = 0 := by dsimp [W]; rw [hsub0, Nat.zero_mul]
    exact hW0 hW'
  have hW_lt : W < (k - 2 * ref.maxSpace) * L := by
    have hprod_pos : 0 < (k - 2 * ref.maxSpace) * L := Nat.mul_pos (by omega) (by omega)
    dsimp [W]
    omega
  by_contra hlen_le
  have hlen_le' : ref.len ≤ q * W := by
    change ¬ (q * W < ref.len) at hlen_le
    omega
  let t : Nat → Nat := fun r => min (r * W) ref.len
  have ht_le_len : ∀ r, t r ≤ ref.len := fun r => min_le_right _ _
  have ht_mono : ∀ r, t r ≤ t (r + 1) := by
    intro r
    dsimp only [t]
    have : r * W ≤ (r + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ r)
    exact min_le_min this (le_refl _)
  have ht_diff : ∀ r, t (r + 1) - t r ≤ W := by
    intro r
    dsimp only [t]
    have hmul : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
    omega
  let bad : Nat → Finset (Fin m) := fun r =>
    (Finset.Ico 1 r).biUnion (fun u => csHitSpineBlocks (ref.supports (t u)))
  have hbad_card : ∀ r, (bad r).card ≤ (r - 1) * ref.maxSpace := by
    intro r
    dsimp only [bad]
    refine le_trans Finset.card_biUnion_le ?_
    calc
      ∑ u ∈ Finset.Ico 1 r, (csHitSpineBlocks (ref.supports (t u))).card
          ≤ ∑ _u ∈ Finset.Ico 1 r, ref.maxSpace := by
            apply Finset.sum_le_sum
            intro u _
            exact le_trans (csHitSpineBlocks_card_le _) (ref.support_card_le (t u) (ht_le_len u))
      _ = (r - 1) * ref.maxSpace := by simp [Nat.card_Ico]
  have hbad_succ : ∀ r, 1 ≤ r → bad (r + 1) = bad r ∪ csHitSpineBlocks (ref.supports (t r)) := by
    intro r hr
    ext j
    simp only [bad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨u, ⟨hu1, hur⟩, hj⟩
      by_cases hur' : u < r
      · exact Or.inl ⟨u, ⟨hu1, hur'⟩, hj⟩
      · have hueq : u = r := by omega
        subst hueq
        exact Or.inr hj
    · rintro (⟨u, ⟨hu1, hur⟩, hj⟩ | hj)
      · exact ⟨u, ⟨hu1, by omega⟩, hj⟩
      · exact ⟨r, ⟨hr, by omega⟩, hj⟩
  have hsurv : ∀ r, 1 ≤ r → r ≤ q →
      ∃ (i₀ : Fin k) (t₀ : Nat),
        1 ≤ t₀ ∧ t₀ ≤ L ∧
        i₀ ∉ csHitChains (ref.supports (t r)) ∧
        ∀ (j₀ : Fin m), j₀ ∉ bad r → csZCut k L m j₀ i₀ t₀ ∈ ref.sets (t r) := by
    intro r hr1 hrq
    induction r with
    | zero => omega
    | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0
          have ht0 : t 0 = 0 := by simp [t]
          have hwin := xorRef_window_preserve ref (t 0) (t 1) (ht_mono 0) (ht_le_len 1)
            hS_lt_k (lt_of_le_of_lt (ht_diff 0) hW_lt)
          obtain ⟨i₀, t₀, ht₀1, ht₀L, hi₀, hpres⟩ := hwin
          refine ⟨i₀, t₀, ht₀1, ht₀L, not_mem_csHitChains_right hi₀, ?_⟩
          intro j₀ _
          apply hpres j₀
          rw [ht0, ref.start_univ]
          exact Set.mem_univ _
        · have hr1' : 1 ≤ r := by omega
          obtain ⟨i_prev, t_prev, _, _, hi_prev, hmem_prev⟩ := ih hr1' (by omega)
          have hwin := xorRef_window_preserve ref (t r) (t (r + 1)) (ht_mono r)
            (ht_le_len (r + 1)) hS_lt_k (lt_of_le_of_lt (ht_diff r) hW_lt)
          obtain ⟨i₀, t₀, ht₀1, ht₀L, hi₀, hpres⟩ := hwin
          have hi₀_r : i₀ ∉ csHitChains (ref.supports (t r)) := not_mem_csHitChains_left hi₀
          have hi₀_r1 : i₀ ∉ csHitChains (ref.supports (t (r + 1))) := not_mem_csHitChains_right hi₀
          refine ⟨i₀, t₀, ht₀1, ht₀L, hi₀_r1, ?_⟩
          intro j₀ hj₀
          rw [hbad_succ r hr1'] at hj₀
          have hj₀_bad : j₀ ∉ bad r := fun h => hj₀ (Finset.mem_union_left _ h)
          have hj₀_S : j₀ ∉ csHitSpineBlocks (ref.supports (t r)) :=
            fun h => hj₀ (Finset.mem_union_right _ h)
          have hz_prev : csZCut k L m j₀ i_prev t_prev ∈ ref.sets (t r) := hmem_prev j₀ hj₀_bad
          have hz_curr : csZCut k L m j₀ i₀ t₀ ∈ ref.sets (t r) := by
            apply ref.local_sets (t r) (ht_le_len r) (csZCut k L m j₀ i_prev t_prev)
              (csZCut k L m j₀ i₀ t₀) _ hz_prev
            intro v hv
            exact csZCut_agree_on_support hj₀_S hi_prev hi₀_r hv
          exact hpres j₀ hz_curr
  obtain ⟨i₀, t₀, _, _, _, hmem_q⟩ := hsurv q (by omega) (le_refl q)
  have hbad_q_lt : (bad q).card < m := by
    have h1 := hbad_card q
    have h2 : (q - 1) * ref.maxSpace ≤ q * (2 * ref.maxSpace) := by
      have hq1 : q - 1 ≤ q := Nat.sub_le q 1
      have hS2 : ref.maxSpace ≤ 2 * ref.maxSpace := by omega
      exact Nat.mul_le_mul hq1 hS2
    omega
  have hrem_ne : ((Finset.univ : Finset (Fin m)) \ bad q).Nonempty := by
    apply Finset.card_pos.mp
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (bad q)
    have hinter : ((Finset.univ : Finset (Fin m)) ∩ bad q).card ≤ (bad q).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨j₀, hj₀⟩ := hrem_ne
  rw [Finset.mem_sdiff] at hj₀
  have hzq := hmem_q j₀ hj₀.2
  have htq : t q = ref.len := by
    dsimp only [t]
    exact min_eq_right hlen_le'
  rw [htq, ref.end_empty] at hzq
  exact hzq


/-! ## Section 3: Unconditional `PCR_F` and `NS_F` Size–Space Trade-Offs Over Every Field -/

/-- **Parameterized `PCR_F` Size–Space Lower Bound Over Every Field
(`pcr_csTradeoff_length_space_lb_all_fields`):** For every `[Field F]`, `k ≥ 2`, `L ≥ 1`, `m ≥ 1`,
every `π : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))`, and any `q` with
`q * (8 * pcrMonomialSpace π + 6) < m`, we have
`q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length`. -/
theorem pcr_csTradeoff_length_space_lb_all_fields (F : Type) [Field F]
    (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (π : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))) (q : Nat)
    (hq : q * (8 * pcrMonomialSpace π + 6) < m) :
    q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length := by
  obtain ⟨ref, hlen, hspace⟩ := pcrSpace_to_xorRefutation π
  have h2sp : 2 * ref.maxSpace ≤ 8 * pcrMonomialSpace π + 6 := by omega
  have hq' : q * (2 * ref.maxSpace) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left q h2sp) hq
  have hlb := xorRefutation_csTradeoff_length_lb k L m hk hL hm ref q hq'
  have hsub : k - (8 * pcrMonomialSpace π + 6) ≤ k - 2 * ref.maxSpace := by omega
  have hmul : (k - (8 * pcrMonomialSpace π + 6)) * L - 1 ≤ (k - 2 * ref.maxSpace) * L - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right L hsub) 1
  have hqmul : q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) ≤
      q * ((k - 2 * ref.maxSpace) * L - 1) := Nat.mul_le_mul_left q hmul
  omega

/-- **Unconditional Quotient `PCR_F` Size–Space Lower Bound Over Every Field
(`pcr_csTradeoff_quotient_length_lb_all_fields`):** Without any side condition on `q`, every
`π : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))` over every `[Field F]` satisfies
`((m - 1) / (8 * pcrMonomialSpace π + 6)) * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length`. -/
theorem pcr_csTradeoff_quotient_length_lb_all_fields (F : Type) [Field F]
    (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (π : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))) :
    ((m - 1) / (8 * pcrMonomialSpace π + 6)) * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) <
      2 * π.steps.length := by
  let d := 8 * pcrMonomialSpace π + 6
  have hq : ((m - 1) / d) * d < m := by
    have hle : ((m - 1) / d) * d ≤ m - 1 := by
      simpa [Nat.mul_comm] using Nat.mul_div_le (m - 1) d
    omega
  exact pcr_csTradeoff_length_space_lb_all_fields F k L m hk hL hm π ((m - 1) / d) hq

/-- **Parameterized `NS_F` Size–Space Lower Bound Over Every Field
(`ns_csTradeoff_length_space_lb_all_fields`):** Using `nsSpace_to_xorRefutation_len`, every
`π : NSSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))` over every `[Field F]` satisfies
`q * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length` whenever
`q * (8 * nsMonomialSpace π + 6) < m`. -/
theorem ns_csTradeoff_length_space_lb_all_fields (F : Type) [Field F]
    (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (π : NSSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))) (q : Nat)
    (hq : q * (8 * nsMonomialSpace π + 6) < m) :
    q * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length := by
  obtain ⟨ref, hlen, hspace⟩ := nsSpace_to_xorRefutation_len π
  have h2sp : 2 * ref.maxSpace ≤ 8 * nsMonomialSpace π + 6 := by omega
  have hq' : q * (2 * ref.maxSpace) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left q h2sp) hq
  have hlb := xorRefutation_csTradeoff_length_lb k L m hk hL hm ref q hq'
  have hsub : k - (8 * nsMonomialSpace π + 6) ≤ k - 2 * ref.maxSpace := by omega
  have hmul : (k - (8 * nsMonomialSpace π + 6)) * L - 1 ≤ (k - 2 * ref.maxSpace) * L - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right L hsub) 1
  have hqmul : q * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) ≤
      q * ((k - 2 * ref.maxSpace) * L - 1) := Nat.mul_le_mul_left q hmul
  omega

/-- **Unconditional Quotient `NS_F` Size–Space Lower Bound Over Every Field
(`ns_csTradeoff_quotient_length_lb_all_fields`):** Without any side condition on `q`, every
`π : NSSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))` over every `[Field F]` satisfies
`((m - 1) / (8 * nsMonomialSpace π + 6)) * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length`. -/
theorem ns_csTradeoff_quotient_length_lb_all_fields (F : Type) [Field F]
    (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (π : NSSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm))) :
    ((m - 1) / (8 * nsMonomialSpace π + 6)) * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) <
      2 * π.steps.length := by
  let d := 8 * nsMonomialSpace π + 6
  have hq : ((m - 1) / d) * d < m := by
    have hle : ((m - 1) / d) * d ≤ m - 1 := by
      simpa [Nat.mul_comm] using Nat.mul_div_le (m - 1) d
    omega
  exact ns_csTradeoff_length_space_lb_all_fields F k L m hk hL hm π ((m - 1) / d) hq

/-- **Complete Unconditional `PCR_F` Size–Space Trade-Off Over Every Field
(`pcr_size_space_tradeoff_all_fields`):** On `pebXorCNF (csTradeoffDAG k L m hk hL hm)`, for all
`k ≥ 2`, `L ≥ 1`, `m ≥ 1` and every `[Field F]`:
1. `pebXorCNF G` has `6`-CNF width (`cnfWidth ≤ 6`) and is unsatisfiable;
2. `pebXorCNF G` admits a linear-size constant-degree `PCR_F` refutation
   (`length ≤ 1000 * G.numVerts + 200`, `maxDegree ≤ 6`);
3. `pebXorCNF G` admits a constant-space constant-degree `PCR_F` refutation
   (`pcrMonomialSpace ≤ 22`, `maxDegree ≤ 6`);
4. Every `PCR_F` refutation satisfies both the `q`-parameterized and unconditional quotient
   size–space lower bounds (`pcr_csTradeoff_length_space_lb_all_fields`,
   `pcr_csTradeoff_quotient_length_lb_all_fields`). -/
theorem pcr_size_space_tradeoff_all_fields (F : Type) [Field F]
    (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    let G := csTradeoffDAG k L m hk hL hm
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    (∃ p1 : PCRSpaceProof F (pebXorCNF G),
      p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
    (∃ p2 : PCRSpaceProof F (pebXorCNF G),
      pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
    (∀ (π : PCRSpaceProof F (pebXorCNF G)) (q : Nat),
      q * (8 * pcrMonomialSpace π + 6) < m →
      q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) ∧
    (∀ π : PCRSpaceProof F (pebXorCNF G),
      ((m - 1) / (8 * pcrMonomialSpace π + 6)) * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) <
        2 * π.steps.length) := by
  refine ⟨cnfWidth_pebXorCNF_le_6 _, pebXorCNF_unsat _,
    pcr_pebXorCNF_linear_size_const_degree F _,
    pcr_csTradeoff_const_space_const_degree F k L m hk hL hm,
    fun π q hq => pcr_csTradeoff_length_space_lb_all_fields F k L m hk hL hm π q hq,
    fun π => pcr_csTradeoff_quotient_length_lb_all_fields F k L m hk hL hm π⟩

/-- **Unified `PCR_F` and `NS_F` Size–Space Trade-Offs Over Every Field
(`ns_and_pcr_size_space_tradeoff_all_fields`):** Bundles `pcr_size_space_tradeoff_all_fields` with
the matching unconditional `NSSpaceProof F` size–space lower bounds (`ns_csTradeoff_length_space_lb_all_fields`)
over every `[Field F]`. -/
theorem ns_and_pcr_size_space_tradeoff_all_fields (F : Type) [Field F]
    (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    let G := csTradeoffDAG k L m hk hL hm
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    (∃ p1 : PCRSpaceProof F (pebXorCNF G),
      p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
    (∃ p2 : PCRSpaceProof F (pebXorCNF G),
      pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
    (∀ (π : PCRSpaceProof F (pebXorCNF G)) (q : Nat),
      q * (8 * pcrMonomialSpace π + 6) < m →
      q * ((k - (8 * pcrMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) ∧
    (∀ (π : NSSpaceProof F (pebXorCNF G)) (q : Nat),
      q * (8 * nsMonomialSpace π + 6) < m →
      q * ((k - (8 * nsMonomialSpace π + 6)) * L - 1) < 2 * π.steps.length) := by
  have hp := pcr_size_space_tradeoff_all_fields F k L m hk hL hm
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    fun π q hq => ns_csTradeoff_length_space_lb_all_fields F k L m hk hL hm π q hq⟩

/-- **Explicit Superlinear Size–Space Trade-Off Witness (`pcr_ns_explicit_superlinear_tradeoff`):**
Instantiating `csTradeoffDAG B B (B ^ 2)` for any `B ≥ 4` produces an unsatisfiable `6`-CNF
`pebXorCNF G` on `G.numVerts = 1 + B * (B + 1) + B ^ 3` vertices (admitting a linear-size
degree-`6` `PCR_F` proof and a space-`≤ 22` degree-`6` `PCR_F` proof over every `[Field F]`),
such that EVERY `PCR_F` or `NS_F` refutation with small monomial space `8 * s + 6 ≤ B / 2`
requires proof length exceeding `(B ^ 2 - 1) / (8 * s + 6) * (B ^ 2 / 2 - 1) / 2`
(scaling as `Ω(B^4 / s)` against `O(B^3)` graph size). -/
theorem pcr_ns_explicit_superlinear_tradeoff (F : Type) [Field F]
    (B : Nat) (hB : 4 ≤ B) :
    let G := csTradeoffDAG B B (B ^ 2) (by omega) (by omega) (Nat.pow_pos (by omega))
    G.numVerts = 1 + B * (B + 1) + B ^ 3 ∧
    (∃ p1 : PCRSpaceProof F (pebXorCNF G),
      p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
    (∃ p2 : PCRSpaceProof F (pebXorCNF G),
      pcrMonomialSpace p2 ≤ 22 ∧ pcrSpaceMaxDegree p2 ≤ 6) ∧
    (∀ π : PCRSpaceProof F (pebXorCNF G), 8 * pcrMonomialSpace π + 6 ≤ B / 2 →
      ((B ^ 2 - 1) / (8 * pcrMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
        2 * π.steps.length) ∧
    (∀ π : NSSpaceProof F (pebXorCNF G), 8 * nsMonomialSpace π + 6 ≤ B / 2 →
      ((B ^ 2 - 1) / (8 * nsMonomialSpace π + 6)) * ((B - B / 2) * B - 1) <
        2 * π.steps.length) := by
  have hm : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
  have htr := pcr_size_space_tradeoff_all_fields F B B (B ^ 2) (by omega) (by omega) hm
  refine ⟨rfl, htr.2.2.1, htr.2.2.2.1, ?_, ?_⟩
  · intro π hsp
    have hlb := htr.2.2.2.2.2 π
    have hsub : B - B / 2 ≤ B - (8 * pcrMonomialSpace π + 6) := by omega
    have hmul : (B - B / 2) * B - 1 ≤ (B - (8 * pcrMonomialSpace π + 6)) * B - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B hsub) 1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hmul) hlb
  · intro π hsp
    have hlb := ns_csTradeoff_quotient_length_lb_all_fields F B B (B ^ 2) (by omega) (by omega) hm π
    have hsub : B - B / 2 ≤ B - (8 * nsMonomialSpace π + 6) := by omega
    have hmul : (B - B / 2) * B - 1 ≤ (B - (8 * nsMonomialSpace π + 6)) * B - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B hsub) 1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hmul) hlb

/-- **Bypassing the GKT Width-to-Space Barrier (`pebXorCNF_bypasses_gkt_width_barrier`):**
On `pebXorCNF (treePebDAG h hh)` (`2 ≤ h`), Resolution width stays constant (`≤ 6`)—and
indeed `pebXorCNF (treePebDAG h hh)` admits a linear-size `PCR_F` proof of degree `≤ 6` and
linear-size Resolution proof of width `≤ 6`—so `res_width_gt_implies_pcr_monomial_space_gt` can
only force `s < pcrMonomialSpace π` for `s = 0` (`6 < π_res.width` fails). Nevertheless, direct
XOR-pebbling projection forces `h / 2 ≤ 4 * pcrMonomialSpace π + 4` and
`h / 2 ≤ 4 * nsMonomialSpace π + 28` over every `[Field F]`. -/
theorem pebXorCNF_bypasses_gkt_width_barrier (F : Type) [Field F]
    (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    let G := treePebDAG h hh
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
    (∃ p1 : PCRSpaceProof F (pebXorCNF G),
      p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
    (∀ π : PCRSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * pcrMonomialSpace π + 4) ∧
    (∀ π : NSSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * nsMonomialSpace π + 28) := by
  let G := treePebDAG h hh
  have hsep := pcr_monomialSpace_separates_from_degree_all_fields F h hh hh2
  obtain ⟨p_cfg, _, hwidth⟩ := pebXorCNF_linear_length_const_width G
  exact ⟨cnfWidth_pebXorCNF_le_6 G,
    ⟨resConfig_to_dagRes p_cfg, le_trans (resConfig_to_dagRes_spec p_cfg).2 hwidth⟩,
    hsep.1, hsep.2.1, hsep.2.2⟩

end PNP.PCRSizeSpaceTradeoffAllFields
