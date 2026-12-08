/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussYolcuRegularResEffSimCore
import PNP.RegularResAndROBP
import PNP.RegularVsDAGResolution
import PNP.DAGResolutionWordCore
import PNP.DAGResolutionVerifier
import PNP.EffectivePSimulationCore
import PNP.ResolutionAutomatabilityHardness

/-!
# Regular Resolution Non-Closure, Effective Simulation of `DAGRes`, and `NP`-Hardness of Automatability

Proves the three main complexity-theoretic consequences of Buss–Yolcu (*Inf. Process. Lett.*
**186** (2024), 106489, `doi:10.1016/j.ipl.2024.106489`) and Atserias–Müller (*J. ACM* **67**(5)
(2020), `doi:10.1145/3409472`):

1. **Non-Closure of Regular Resolution under Variable Substitution (Section 1):**
   On `ajpuGtCNF k`, `bussYolcuTranslate (ajpuGtCNF k) h_k` has polynomial-size Regular
   Resolution refutations, whereas substituting `byProjVar hn` back into the original `n` variables
   forces `≥ 2 ^ ((k - 4) / 6)` `RegularResProof` size via `SearchROBP` sink pruning.
2. **Concrete Clocked Regular Resolution & `DAGRes` Simulation (Section 2):**
   Constructs `CorePolyTimeFn` regularity checking via fixed-width `stepsW.length`-bitmasks
   (`checkStepsRegularOnlyW`), clean step verification (`checkRawStepsClean2`), exhaustive
   truth-table completeness (`regularResTruthTable`), and the clocked Cook–Reckhow verifier
   `regularResVerifier`, proving `dagRes_pSimulates_regularRes`.
3. **Effective Simulation `EffSimVia regularResVerifier dagResVerifier bussYolcuTransformW`
   (Section 3):**
   Constructs `CorePolyTimeFn` canonical CNF extraction (`canonExtractCNFW`), Buss–Yolcu CNF
   encoding (`encodeBussYolcuCNFW`), and `bussYolcuTransformW`, proving `EffSimVia` / `EffSim` from
   `dagResVerifier`, `wrapEffVerifier` upgrade, polynomial-boundedness preservation, and
   super-polynomial lower-bound transfer.
4. **`NP`-Hardness of Automating Regular Resolution (Section 4):**
   Defines `HasPolySizeProj`, proves black-box `EffSimVia + Proj` automatability `NP`-hardness
   transfer (`automatable_via_effSim_and_proj_is_np_hard`), and concludes
   `automating_regularRes_is_np_hard : Automatable regularResVerifier → SATCertificate.InP SATCertificate.satWord`.
-/

namespace PNP.RegularResNonClosureAndAutomHardnessTheorem

open PNP.SATCertificate
open PNP.FiniteSearch (Formula Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF PartialAssign emptyAssign assignSet DPLLTree DPLLRefutation)
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.RegularVsDAGResolution
open PNP.BussYolcuRegularResEffSimCore
open PNP.ProofAutomatabilityCore
open PNP.PolyTimeTransducerBridge (corePolyTimeFn_iff_polyTimeBlockMap)
open PNP.OptimalProofSystems
open PNP.EffectivePSimulation
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
  (core_out_len_bound unaryAddW unaryAddW_eq core_unaryAdd_of unaryMulW unaryMulW_eq core_unaryMul_of
    unary_tail_length binWordToCNFW core_binWordToCNFW binWordToCNFW_spec clog2BoundW core_clog2BoundW
    clog2BoundW_spec pairListLenW pairListLenW_encode pairListStateFoldl pairListStateFoldl_encode
    pairListStateFoldl_congr core_pairListStateFoldl pairListReverseW pairListReverseW_encode
    core_pairListReverseW_of pairListConcatW pairListConcatW_encode core_pairListConcatW_of
    pairListMapW pairListMapW_encode core_pairListMapW_of pairListFlatMapW pairListFlatMapW_encode
    core_pairListFlatMapW_of natRangeW natRangeW_eq core_natRangeW_of)
open PNP.BinarySATCodecBridge (satWordBin inP_satWordBin_iff_inP_satWord)
open PNP.RRefReflectionCore
open PNP.RRefExponentialLowerBound (rref_unsat_size_lower_bound)
open PNP.ResolutionAutomatabilityHardness
  (rrefCNFW rrefCNFW_eq core_rrefCNFW rrefVarCountW rrefVarCountW_eq core_rrefVarCountW
    liftCNF liftCNF_length encodeCNFW_liftCNF eval_liftCNF_iff unsat_liftCNF_of_not_sat
    rref_sat_poly_bound amReductionW core_amReductionW amReductionW_spec)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Non-Closure of Regular Resolution under Variable Substitution -/

section NonClosure

/-- Prune every sink of a `ROBPNode n` outside `Γ` onto a fixed fallback clause `c₀ ∈ Γ`. -/
def pruneROBPNode {n : Nat} (Γ : CNF n) (c₀ : Clause n) : ROBPNode n → ROBPNode n
  | .sink c => if decide (c ∈ Γ) then .sink c else .sink c₀
  | .branch v iF iT => .branch v iF iT

private theorem robpQueriedRun_prune {n : Nat} (Γ : CNF n) (c₀ : Clause n)
    (nds : List (ROBPNode n)) :
    ∀ prev : List (List (Fin n)),
      robpQueriedRun prev (nds.map (pruneROBPNode Γ c₀)) = robpQueriedRun prev nds := by
  induction nds with
  | nil => intro _; rfl
  | cons nd nds ih =>
      intro prev
      have hnode : robpNodeQueriedVars prev (pruneROBPNode Γ c₀ nd) =
          robpNodeQueriedVars prev nd := by
        cases nd with
        | sink _ => dsimp only [pruneROBPNode]; split_ifs <;> rfl
        | branch _ _ _ => rfl
      simp only [List.map_cons, robpQueriedRun, hnode]
      exact ih _

private theorem robpNodesValid_prune {n : Nat} (Γ Φ : CNF n) (c₀ : Clause n) (hc₀ : c₀ ∈ Γ)
    (nds : List (ROBPNode n)) :
    ∀ prev : List (List (Fin n)),
      robpNodesValid Φ prev nds = true →
      robpNodesValid Γ prev (nds.map (pruneROBPNode Γ c₀)) = true := by
  induction nds with
  | nil => intro _ _; rfl
  | cons nd nds ih =>
      intro prev hv
      simp only [List.map_cons, robpNodesValid, Bool.and_eq_true] at hv ⊢
      have hcur : robpNodeValid Γ prev (pruneROBPNode Γ c₀ nd) = true := by
        cases nd with
        | sink c =>
            dsimp only [pruneROBPNode]
            split_ifs with hc
            · exact hc
            · exact decide_eq_true hc₀
        | branch _ _ _ =>
            dsimp only [robpNodeValid, pruneROBPNode] at hv ⊢
            exact hv.1
      have hq : robpNodeQueriedVars prev (pruneROBPNode Γ c₀ nd) =
          robpNodeQueriedVars prev nd := by
        cases nd with
        | sink _ => dsimp only [pruneROBPNode]; split_ifs <;> rfl
        | branch _ _ _ => rfl
      refine ⟨hcur, ?_⟩
      rw [hq]
      exact ih (prev ++ [robpNodeQueriedVars prev nd]) hv.2

private theorem robpEvalAt_prune_eq {n : Nat} {Γ Φ : CNF n} (c₀ : Clause n) (hc₀ : c₀ ∈ Γ)
    (nds : List (ROBPNode n)) (hv : robpNodesValid Φ [] nds = true)
    (hsub : ∀ c ∈ Φ, c ∈ Γ ∨ noTautClause c = false) (a : Assignment n) :
    ∀ idx : Nat, idx < nds.length →
      Clause.eval (robpEvalAt nds a idx) a = false →
      robpEvalAt (nds.map (pruneROBPNode Γ c₀)) a idx = robpEvalAt nds a idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
      intro hlt hfal
      rcases hnd : nds[idx]? with _ | nd
      · rw [List.getElem?_eq_getElem hlt] at hnd; cases hnd
      · have hloc := robpNodesValid_at hv hnd
        have hvp : robpNodesValid Γ [] (nds.map (pruneROBPNode Γ c₀)) = true :=
          robpNodesValid_prune Γ Φ c₀ hc₀ nds [] hv
        let ndsP := nds.map (pruneROBPNode Γ c₀)
        have hgetP : ndsP[idx]? = some (pruneROBPNode Γ c₀ nd) := by
          dsimp only [ndsP]; rw [List.getElem?_map, hnd]; rfl
        cases nd with
        | sink cs =>
            rw [robpEvalAt_sink hnd a] at hfal ⊢
            have hcsΦ : cs ∈ Φ := hloc.1
            have hcsΓ : cs ∈ Γ := by
              rcases hsub cs hcsΦ with hm | htaut
              · exact hm
              · have ht := eval_true_of_noTaut_false htaut a
                rw [ht] at hfal; cases hfal
            have hpr : pruneROBPNode Γ c₀ (.sink cs) = .sink cs := by
              simp [pruneROBPNode, hcsΓ]
            rw [hpr] at hgetP
            exact robpEvalAt_sink hgetP a
        | branch v iF iT =>
            rcases hloc with ⟨hiF, hiT, _⟩
            have hbr := robpEvalAt_branch hv hnd a
            have hpr : pruneROBPNode Γ c₀ (.branch v iF iT) = .branch v iF iT := rfl
            rw [hpr] at hgetP
            have hbrP := robpEvalAt_branch hvp hgetP a
            rw [hbr] at hfal ⊢
            rw [hbrP]
            cases hav : a v
            · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hfal ⊢
              exact ih iF hiF (Nat.lt_trans hiF hlt) hfal
            · simp only [hav, ↓reduceIte] at hfal ⊢
              exact ih iT hiT (Nat.lt_trans hiT hlt) hfal

/-- **Sink Pruning for `SearchROBP`:** if every clause of `Φ : CNF n` belongs to `Γ` or is
tautological (`noTautClause c = false`), then any `SearchROBP Φ` with `c₀ ∈ Γ` prunes directly
to a `SearchROBP Γ` of exact identical size (`B.size = B'.size`). -/
def pruneSearchROBPToSubset {n : Nat} {Γ Φ : CNF n} (c₀ : Clause n) (hc₀ : c₀ ∈ Γ)
    (hsub : ∀ c ∈ Φ, c ∈ Γ ∨ noTautClause c = false) (B' : SearchROBP Φ) :
    { B : SearchROBP Γ // B.size = B'.size } :=
  let nds := B'.nodes.map (pruneROBPNode Γ c₀)
  have hlen : nds.length = B'.nodes.length := List.length_map _
  have hv := robpNodesValid_prune Γ Φ c₀ hc₀ B'.nodes [] B'.valid
  have hne : nds ≠ [] := fun h =>
    B'.nonempty (List.eq_nil_of_length_eq_zero (by rw [← hlen, h, List.length_nil]))
  have hcorr : ∀ a : Assignment n, Clause.eval (robpEvalAt nds a (nds.length - 1)) a = false := by
    intro a
    have ha := B'.correct a
    have hlt : B'.nodes.length - 1 < B'.nodes.length := by
      have hp := B'.one_le_size
      dsimp only [SearchROBP.size] at hp
      omega
    have heq := robpEvalAt_prune_eq c₀ hc₀ B'.nodes B'.valid hsub a (B'.nodes.length - 1) hlt ha
    dsimp only [nds] at *
    rw [hlen, heq]
    exact ha
  ⟨{ nodes := nds, valid := hv, nonempty := hne, correct := hcorr }, hlen⟩

private theorem ajpuGtCNF_nonempty {k : Nat} (hk : 1 ≤ k) :
    ∃ c₀ : Clause (ajpuN k * ajpuN k), c₀ ∈ ajpuGtCNF k := by
  have huns := (ajpuGtCNF_unsat k hk).1
  cases hΓ : ajpuGtCNF k with
  | nil =>
      exfalso
      have hf := huns (fun _ => false)
      rw [hΓ] at hf
      simp [PigeonholeTreeResolution.CNF.eval] at hf
  | cons c₀ _ => exact ⟨c₀, List.mem_cons_self⟩

/-- **Non-Closure of Regular Resolution under Variable Substitution
(Buss–Yolcu, *IPL* 2024, Theorem 1):**
on the ordering-principle CNF `ajpuGtCNF k` (`k ≥ 1`, `n = ajpuN k * ajpuN k`), setting
`h_k := 300000 * k ^ 3 + 1`:
1. `bussYolcuTranslate (ajpuGtCNF k) h_k` has a polynomial-size `RegularResProof` of size
   `≤ 6 * h_k * n * h_k`.
2. Substituting `byProjVar hn : Fin (h_k * n) → Fin n` collapses `bussYolcuTranslate (ajpuGtCNF k) h_k`
   back to `substCNF (byProjVar hn) _`, where every `RegularResProof` requires exponential size
   `≥ 2 ^ ((k - 4) / 6)`. -/
theorem regularRes_not_closed_under_var_subst (k : Nat) (hk : 1 ≤ k) :
    let Γ := ajpuGtCNF k
    let n := ajpuN k * ajpuN k
    let h_k := 300000 * k ^ 3 + 1
    ∃ hn : 0 < n,
      (∃ π : RegularResProof (bussYolcuTranslate Γ h_k),
        π.size ≤ 6 * h_k * n * h_k) ∧
      (∀ π' : RegularResProof (substCNF (byProjVar hn) (bussYolcuTranslate Γ h_k)),
        2 ^ ((k - 4) / 6) ≤ π'.size) := by
  intro Γ n h_k
  have hn : 0 < n := by
    dsimp only [n, ajpuN]; exact Nat.mul_pos (by omega) (by omega)
  refine ⟨hn, ?_, ?_⟩
  · obtain ⟨δ, hδ_sz⟩ := ajpuGtCNF_dagRes_poly_refutation k hk
    let ⟨D, hwf, hsz⟩ := elimTautAndWeaken δ
    have hD_le : D.size ≤ h_k := le_trans hsz (by omega)
    let LD := (canonicalDAGLevels D hwf).weakenMax hD_le
    obtain ⟨π, hπ_sz⟩ := bussYolcu_dagRes_to_regularRes_bounded hn LD
    exact ⟨π, le_trans hπ_sz (Nat.mul_le_mul_left (6 * h_k * n) hD_le)⟩
  · intro π'
    obtain ⟨c₀, hc₀⟩ := ajpuGtCNF_nonempty hk
    obtain ⟨B', hB'_le⟩ := regularRes_to_searchROBP π'
    let ⟨B, hB_eq⟩ := pruneSearchROBPToSubset c₀ hc₀
      (fun c hc => substCNF_bussYolcuTranslate_subset_or_taut hn Γ hc) B'
    have hlb := ajpuGtCNF_searchROBP_exp_lower_bound k B
    change 2 ^ ((k - 4) / 6) ≤ B.nodes.length at hlb
    change B.nodes.length = B'.nodes.length at hB_eq
    change B'.nodes.length ≤ π'.size at hB'_le
    omega

/-- **Global Non-Closure Separation across All Polynomials:**
no polynomial `(c, d)` can bound `RegularResProof (substCNF (byProjVar hn) (bussYolcuTranslate Γ h_k))`
size in terms of `RegularResProof (bussYolcuTranslate Γ h_k)` size. -/
theorem regularRes_nonClosure_under_subst_superpoly :
    ∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
      let Γ := ajpuGtCNF k
      let n := ajpuN k * ajpuN k
      let h_k := 300000 * k ^ 3 + 1
      ∃ hn : 0 < n,
        (∃ π : RegularResProof (bussYolcuTranslate Γ h_k), π.size ≤ 6 * h_k * n * h_k) ∧
        (∀ π' : RegularResProof (substCNF (byProjVar hn) (bussYolcuTranslate Γ h_k)),
          c * (6 * h_k * n * h_k + 1) ^ d < π'.size) := by
  intro c d
  obtain ⟨k, hk, _, _, _, hdom⟩ :=
    regularRes_strictly_p_dominated_by_dagRes.2 (c * 4375 ^ d) (4 * d)
  let Γ := ajpuGtCNF k
  let n := ajpuN k * ajpuN k
  let h_k := 300000 * k ^ 3 + 1
  obtain ⟨hn, hup, _⟩ := regularRes_not_closed_under_var_subst k hk
  refine ⟨k, hk, hn, hup, fun π' => ?_⟩
  obtain ⟨c₀, hc₀⟩ := ajpuGtCNF_nonempty hk
  obtain ⟨B', hB'_le⟩ := regularRes_to_searchROBP π'
  let ⟨B, hB_eq⟩ := pruneSearchROBPToSubset c₀ hc₀
    (fun c hc => substCNF_bussYolcuTranslate_subset_or_taut hn Γ hc) B'
  obtain ⟨π0, hπ0_sz⟩ := searchROBP_to_regularRes B
  have hlb := hdom π0
  have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) k
  have hk_le : k ≤ h_k := by dsimp only [h_k]; omega
  have hn_le : n ≤ 729 * h_k ^ 2 := by
    dsimp only [n, ajpuN]
    calc 27 * k * (27 * k) = 729 * (k * k) := by ring
      _ ≤ 729 * (h_k * h_k) := Nat.mul_le_mul_left 729 (Nat.mul_le_mul hk_le hk_le)
      _ = 729 * h_k ^ 2 := by rw [Nat.pow_two]
  have hhk1 : 1 ≤ h_k := by dsimp only [h_k]; omega
  have h1 : 6 * h_k * n * h_k + 1 ≤ 4375 * h_k ^ 4 := by
    have hhk4 : 1 ≤ h_k ^ 4 := Nat.one_le_pow 4 h_k hhk1
    calc 6 * h_k * n * h_k + 1
        ≤ 6 * h_k * (729 * h_k ^ 2) * h_k + 1 := by
          have := Nat.mul_le_mul_right h_k (Nat.mul_le_mul_left (6 * h_k) hn_le)
          omega
      _ = 4374 * (h_k * h_k ^ 2 * h_k) + 1 := by ring
      _ = 4374 * h_k ^ 4 + 1 := by rw [show h_k * h_k ^ 2 * h_k = h_k ^ 4 by ring]
      _ ≤ 4374 * h_k ^ 4 + h_k ^ 4 := by omega
      _ = 4375 * h_k ^ 4 := by ring
  have hpow := Nat.pow_le_pow_left h1 d
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul : c * (6 * h_k * n * h_k + 1) ^ d ≤ (c * 4375 ^ d) * h_k ^ (4 * d) := by
    calc c * (6 * h_k * n * h_k + 1) ^ d
        ≤ c * (4375 ^ d * h_k ^ (4 * d)) := Nat.mul_le_mul_left c hpow
      _ = (c * 4375 ^ d) * h_k ^ (4 * d) := (Nat.mul_assoc _ _ _).symm
  have hπ0_sz' : π0.size = B.nodes.length := hπ0_sz
  have hB_eq' : B.nodes.length = B'.nodes.length := hB_eq
  have hB'_le' : B'.nodes.length ≤ π'.size := hB'_le
  calc c * (6 * h_k * n * h_k + 1) ^ d
      ≤ (c * 4375 ^ d) * h_k ^ (4 * d) := hmul
    _ < π0.size := hlb
    _ = B.nodes.length := hπ0_sz'
    _ = B'.nodes.length := hB_eq'
    _ ≤ π'.size := hB'_le'

end NonClosure

/-! ## Section 2: Bitmask Regularity Checker, Clean Step Verifier, and Clocked Verifiers -/

section BitmaskAndRegularity

private theorem unary_inj2 {a b : Nat} (h : unary a = unary b) : a = b := by
  have := congrArg List.length h; simpa [unary_length] using this

private theorem pairWord_inj2 {a₁ b₁ a₂ b₂ : BWord}
    (h : pairWord a₁ b₁ = pairWord a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have := congrArg unpairWord h; simpa [unpairWord_pairWord] using this

private theorem isUnaryWordBool_unary2 (m : Nat) : isUnaryWordBool (unary m) = true :=
  (isUnaryWordBool_iff _).mpr ⟨m, rfl⟩

private theorem encodeStepW_clause2 {n : Nat} (s : DAGResStep n) :
    (let tag := fstWord (encodeStepW s)
     let body := sndWord (encodeStepW s)
     if tag == [false] then body
     else if tag == [true, false] then sndWord body
     else sndWord (sndWord (sndWord body))) = encodeClauseW s.clause := by
  cases s <;> simp [encodeStepW, DAGResStep.clause, fstWord_pairWord, sndWord_pairWord]

private theorem pairList_any_congr {xs ys : List BWord} (h : xs = ys) (p : BWord → Bool) :
    xs.any p = ys.any p := by rw [h]

private def pairListAllBool (p : BWord → BWord → Bool) (xsW u : BWord) : Bool :=
  (decodePairList xsW).isSome &&
    (pairListStateFoldl (fun item st u => [st == [true] && p item u]) xsW [true] u == [true])

private theorem pairListAllBool_eq (p : BWord → BWord → Bool) (xs : List BWord) (u : BWord) :
    pairListAllBool p (encodePairList xs) u = xs.all (fun x => p x u) := by
  dsimp only [pairListAllBool]
  rw [decodePairList_encode, Option.isSome_some, Bool.true_and, pairListStateFoldl_encode]
  suffices h : ∀ (b : Bool) (ys : List BWord),
      (ys.foldl (fun st item => [st == [true] && p item u]) [b] == [true]) =
        (b && ys.all (fun x => p x u)) by simpa using h true xs
  intro b ys; induction ys generalizing b with
  | nil => cases b <;> simp
  | cons y rest ih =>
      simp only [List.foldl_cons, List.all_cons]
      have heq : [([b] == [true] && p y u)] = [b && p y u] := by cases b <;> simp
      rw [heq, ih (b && p y u), Bool.and_assoc]

private theorem core_pairListAllBool_of {xsFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn) (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => [pairListAllBool p (xsFn u) u]) := by
  let step : BWord → BWord → BWord → BWord := fun item st u => [st == [true] && p item u]
  have hp_arg : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord (sndWord q))]) :=
    (core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun q => step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_andW (core_eq (core_fst_of core_snd) (core_const [true])) hp_arg).of_eq fun _ => rfl
  have hfold := core_pairListStateFoldl hxs (core_const [true]) hstep
    (fun _ st _ => st.length ≤ 1) 1 0 (fun _ => by simp)
    (fun _ _ _ _ hst => by simpa using hst) (fun _ _ _ _ _ _ _ => by dsimp only [step]; simp)
  exact (core_ite (core_isPairList_of hxs) (core_eq hfold (core_const [true]))
    (core_const [false])).of_eq fun u => by
    dsimp only [pairListAllBool]; cases (decodePairList (xsFn u)).isSome <;> rfl

private def pairListMemBoolW (xW xsW : BWord) : Bool :=
  !pairListAllBool (fun item u => !(item == u)) xsW xW

private theorem pairListMemBoolW_eq (xW : BWord) (xs : List BWord) :
    pairListMemBoolW xW (encodePairList xs) = xs.any (fun item => item == xW) := by
  dsimp only [pairListMemBoolW]; rw [pairListAllBool_eq]
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not, ih]

private theorem core_pairListMemBoolW_of {fx fxs : BWord → BWord}
    (hx : CorePolyTimeFn fx) (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun u => [pairListMemBoolW (fx u) (fxs u)]) := by
  have hp_sub : CorePolyTimeFn (fun q => [!(fstWord q == fstWord (sndWord q))]) :=
    (core_ite (core_eq core_fst (core_fst_of core_snd)) (core_const [false]) (core_const [true])).of_eq
      fun q => by cases fstWord q == fstWord (sndWord q) <;> rfl
  have hall := core_pairListAllBool_of (xsFn := sndWord)
    (p := fun item q => !(item == fstWord q)) core_snd hp_sub
  have hall' : CorePolyTimeFn (fun u => [pairListAllBool (fun item u' => !(item == u')) (fxs u) (fx u)]) :=
    (core_comp hall (core_pair hx hxs)).of_eq fun u => by
      have hfold : pairListStateFoldl (fun item st u' => [st == [true] && !(item == fstWord u')])
            (fxs u) [true] (pairWord (fx u) (fxs u)) =
          pairListStateFoldl (fun item st u' => [st == [true] && !(item == u')]) (fxs u) [true] (fx u) :=
        pairListStateFoldl_congr fun _ _ => by rw [fstWord_pairWord]
      simp only [pairListAllBool, sndWord_pairWord]; rw [hfold]
  exact (core_ite hall' (core_const [false]) (core_const [true])).of_eq fun u => by
    dsimp only [pairListMemBoolW]
    cases pairListAllBool (fun item u' => !(item == u')) (fxs u) (fx u) <;> rfl

/-- Canonical unary encoding of the bit-length `w.length` (`unary w.length`). -/
def unaryLenW (w : BWord) : BWord := List.replicate w.length true ++ [false]

@[simp] private theorem unaryLenW_eq (w : BWord) : unaryLenW w = unary w.length := rfl

private theorem core_unaryLenW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryLenW (f u)) :=
  (core_append (core_unaryLenMul hf (core_const [true])) (core_const [false])).of_eq fun u => by
    simp [unaryLenW]

/-- Fixed-width all-zero bitmask `List.replicate w.length false`. -/
def zeroMaskW (w : BWord) : BWord :=
  sndWord (w.foldl (fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: out)) (pairWord w []))

private theorem zeroMaskW_fold_spec :
    ∀ (bits rem out : BWord), bits.length = rem.length →
      sndWord (bits.foldl (fun acc _ => let r := fstWord acc; let o := sndWord acc
        if r.isEmpty then acc else pairWord r.tail (false :: o)) (pairWord rem out)) =
      List.replicate bits.length false ++ out := by
  intro bits; induction bits with
  | nil => intro rem out hl; cases rem with | nil => simp | cons _ _ => simp at hl
  | cons _ bs ih =>
      intro rem out hl; cases rem with | nil => simp at hl | cons _ rs =>
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [ih rs (false :: out) (by simp at hl; exact hl)]
        simp [List.length_cons, List.replicate_succ', List.append_assoc]

@[simp] private theorem zeroMaskW_eq (w : BWord) : zeroMaskW w = List.replicate w.length false := by
  simpa [zeroMaskW] using zeroMaskW_fold_spec w w [] rfl

private theorem core_zeroMaskW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => zeroMaskW (f u)) := by
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hf
  let stepFn : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: out)
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd; let p_rem := core_fst_of p_acc; let p_out := core_snd_of p_acc
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_tailW_of p_rem) (core_consBit_of p_out false))).of_eq fun p => by
      dsimp only [stepFn]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hfold := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ (f u).length)
    (2 * Cf + 1) Df (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, ha, hle⟩ => by
      subst ha; have hfu := hCf u; have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.pow_pos (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (2 * Cf + 1) * (u.length + 1) ^ Df := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      cases rem with | nil => exact ⟨[], out, rfl, hle⟩ | cons _ rs =>
        exact ⟨rs, false :: out, by simp [stepFn], by simp only [List.length_cons] at hle ⊢; omega⟩)
  exact core_snd_of hfold

/-- Bitwise OR of two bitmasks `a, b`, preserving `a.length` and padding shorter `b` with `false`. -/
def orBitsW (a b : BWord) : BWord :=
  (sndWord (sndWord (a.foldl (fun acc _ =>
    let rA := fstWord acc; let rB := fstWord (sndWord acc); let rev := sndWord (sndWord acc)
    if rA.isEmpty then acc
    else pairWord rA.tail (pairWord rB.tail ((rA.headD false || rB.headD false) :: rev)))
    (pairWord a (pairWord b []))))).reverse

private theorem orBitsW_fold_spec :
    ∀ (bits rA rB rev : BWord), bits.length = rA.length → rA = bits →
      (sndWord (sndWord (bits.foldl (fun acc _ =>
        let a := fstWord acc; let b := fstWord (sndWord acc); let r := sndWord (sndWord acc)
        if a.isEmpty then acc else pairWord a.tail (pairWord b.tail ((a.headD false || b.headD false) :: r)))
        (pairWord rA (pairWord rB rev))))).reverse =
      rev.reverse ++ List.zipWith (· || ·) bits (rB ++ List.replicate (bits.length - rB.length) false) := by
  intro bits; induction bits with
  | nil => intro rA rB rev _ hrA; subst hrA; simp [sndWord_pairWord]
  | cons a bs ih =>
      intro rA rB rev _ hrA; subst hrA
      rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
      rw [ih bs rB.tail ((a || rB.headD false) :: rev) rfl rfl]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; congr 1
      cases rB with
      | nil => simp [List.replicate_succ]
      | cons b bsB => simp [Nat.succ_sub_succ_eq_sub]

private theorem orBitsW_length (a b : BWord) : (orBitsW a b).length = a.length := by
  dsimp only [orBitsW]; rw [orBitsW_fold_spec a a b [] rfl rfl]; simp; omega

private theorem orBitsW_getD (a b : BWord) (i : Nat) (hi : i < a.length) :
    (orBitsW a b).getD i false = (a.getD i false || b.getD i false) := by
  dsimp only [orBitsW]; rw [orBitsW_fold_spec a a b [] rfl rfl]
  simp only [List.reverse_nil, List.nil_append, List.getD_eq_getElem?_getD]
  let pad := b ++ List.replicate (a.length - b.length) false
  have hlen_pad : a.length ≤ pad.length := by dsimp only [pad]; simp; omega
  have hzip_len : i < (List.zipWith (· || ·) a pad).length := by
    rw [List.length_zipWith]; exact Nat.lt_min.mpr ⟨hi, Nat.lt_of_lt_of_le hi hlen_pad⟩
  rw [List.getElem?_eq_getElem hzip_len, Option.getD_some, List.getElem_zipWith,
    List.getElem?_eq_getElem hi, Option.getD_some]
  by_cases hb : i < b.length
  · rw [List.getElem?_eq_getElem hb, Option.getD_some]; dsimp only [pad]; rw [List.getElem_append_left hb]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]; dsimp only [pad]
    rw [List.getElem_append_right (by omega), List.getElem_replicate, Bool.or_false]

private theorem core_orBitsW_of {fa fb : BWord → BWord} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => orBitsW (fa u) (fb u)) := by
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound ha; obtain ⟨Cb, Db, hCb⟩ := core_out_len_bound hb
  let D := max Da Db; let C := 4 * (Ca + Cb) + 4
  let stepFn : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rA := fstWord acc; let rB := fstWord (sndWord acc); let rev := sndWord (sndWord acc)
    if rA.isEmpty then acc else pairWord rA.tail (pairWord rB.tail ((rA.headD false || rB.headD false) :: rev))
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd; let p_rA := core_fst_of p_acc
    let p_rB := core_fst_of (core_snd_of p_acc); let p_rev := core_snd_of (core_snd_of p_acc)
    have hp_cons : CorePolyTimeFn (fun p =>
        ((fstWord (fstWord (sndWord p))).headD false ||
          (fstWord (sndWord (fstWord (sndWord p)))).headD false) :: sndWord (sndWord (fstWord (sndWord p)))) :=
      (core_ite (core_ite (core_headBit_of p_rA) (core_const [true]) (core_headBit_of p_rB))
        (core_consBit_of p_rev true) (core_consBit_of p_rev false)).of_eq fun p => by
        cases fstWord (fstWord (sndWord p)) with
        | nil => cases fstWord (sndWord (fstWord (sndWord p))) with
          | nil => simp | cons b _ => cases b <;> simp
        | cons a _ => cases fstWord (sndWord (fstWord (sndWord p))) with
          | nil => cases a <;> simp | cons b _ => cases a <;> cases b <;> simp
    exact (core_ite (core_isNil_of p_rA) p_acc
      (core_pair (core_tailW_of p_rA) (core_pair (core_tailW_of p_rB) hp_cons))).of_eq fun p => by
      dsimp only [stepFn, p_rA, p_rB, p_rev, p_acc]; cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded ha (core_pair ha (core_pair hb (core_const []))) hstep
    (fun u acc => ∃ rA rB rev, acc = pairWord rA (pairWord rB rev) ∧
      rA.length + rev.length ≤ (fa u).length ∧ rB.length ≤ (fb u).length) C D
    (fun u => ⟨fa u, fb u, [], rfl, by simp, Nat.le_refl _⟩)
    (fun u _ acc ⟨rA, rB, rev, ha_eq, hAr, hB⟩ => by
      subst ha_eq; have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have ha_le : (fa u).length ≤ Ca * (u.length + 1) ^ D :=
        le_trans (hCa u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hb_le : (fb u).length ≤ Cb * (u.length + 1) ^ D :=
        le_trans (hCb u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hbd : (pairWord rA (pairWord rB rev)).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]; dsimp only [C]
        have hmul : (4 * (Ca + Cb) + 4) * (u.length + 1) ^ D =
            4 * (Ca * (u.length + 1) ^ D) + 4 * (Cb * (u.length + 1) ^ D) + 4 * (u.length + 1) ^ D := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases rA with
      | nil => exact ⟨[], rB, rev, rfl, hAr, hB⟩
      | cons a as =>
          refine ⟨as, rB.tail, (a || rB.headD false) :: rev, by simp [stepFn],
            by simp only [List.length_cons] at hAr ⊢; omega, by
              cases rB with
              | nil => simp
              | cons _ _ => simp only [List.tail_cons, List.length_cons] at hB ⊢; omega⟩)
  exact core_reverse_of (core_snd_of (core_snd_of hfold))

/-- Single-bit mask of exact length `refW.length` having `true` strictly at position `idxW.tail.length`
(when `idxW = unary v` and `v < refW.length`). -/
def singletonMaskW (idxW refW : BWord) : BWord :=
  (sndWord (sndWord (sndWord (refW.foldl (fun acc _ =>
    let rRef := fstWord acc; let rIdx := fstWord (sndWord acc)
    let pa := sndWord (sndWord acc); let dn := fstWord pa; let rev := sndWord pa
    if rRef.isEmpty then acc
    else if rIdx.isEmpty then
      if dn == [true] then pairWord rRef.tail (pairWord [] (pairWord [true] (false :: rev)))
      else pairWord rRef.tail (pairWord [] (pairWord [true] (true :: rev)))
    else pairWord rRef.tail (pairWord rIdx.tail (pairWord dn (false :: rev))))
    (pairWord refW (pairWord idxW.tail (pairWord [false] []))))))).reverse

private def singletonMaskStep (acc : BWord) : BWord :=
  let rf := fstWord acc; let ri := fstWord (sndWord acc); let pa := sndWord (sndWord acc)
  let d := fstWord pa; let r := sndWord pa
  if rf.isEmpty then acc
  else if ri.isEmpty then
    if d == [true] then pairWord rf.tail (pairWord [] (pairWord [true] (false :: r)))
    else pairWord rf.tail (pairWord [] (pairWord [true] (true :: r)))
  else pairWord rf.tail (pairWord ri.tail (pairWord d (false :: r)))

private theorem singletonMaskW_fold_spec :
    ∀ (bits rRef rIdx rev : BWord) (dn : Bool), bits.length = rRef.length →
      (sndWord (sndWord (sndWord (bits.foldl (fun acc _ => singletonMaskStep acc)
        (pairWord rRef (pairWord rIdx (pairWord [dn] rev))))))).reverse.length = rev.length + bits.length ∧
      (∀ i, i < bits.length →
        ((sndWord (sndWord (sndWord (bits.foldl (fun acc _ => singletonMaskStep acc)
          (pairWord rRef (pairWord rIdx (pairWord [dn] rev))))))).reverse).getD (rev.length + i) false =
          (!dn && decide (i = rIdx.length))) ∧
      (∀ i, i < rev.length →
        ((sndWord (sndWord (sndWord (bits.foldl (fun acc _ => singletonMaskStep acc)
          (pairWord rRef (pairWord rIdx (pairWord [dn] rev))))))).reverse).getD i false =
          rev.reverse.getD i false) := by
  have push_ok : ∀ (bs rs rIs rev : BWord) (dn dn' b0 : Bool),
      (∀ f : BWord, f.length = rev.length + 1 + bs.length →
        (∀ i, i < bs.length → f.getD (rev.length + 1 + i) false = (!dn' && decide (i = rIs.length))) →
        (∀ i, i < (b0 :: rev).length → f.getD i false = (b0 :: rev).reverse.getD i false) →
        f.length = rev.length + (bs.length + 1) ∧
        (∀ i, i < bs.length + 1 →
          f.getD (rev.length + i) false = (if i = 0 then b0 else !dn' && decide (i - 1 = rIs.length))) ∧
        (∀ i, i < rev.length → f.getD i false = rev.reverse.getD i false)) := by
    intro bs rs rIs rev dn dn' b0 f hL hHi hLo
    refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero =>
          have h0 := hLo rev.length (by simp)
          simp only [List.reverse_cons, List.getD_eq_getElem?_getD, Nat.add_zero] at h0 ⊢
          rw [h0, List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]; simp
      | succ j =>
          have h1 := hHi j (by omega); rw [Nat.add_assoc, Nat.add_comm 1 j] at h1
          simpa [Nat.add_assoc] using h1
    · have h0 := hLo i (by simp; omega)
      simp only [List.reverse_cons, List.getD_eq_getElem?_getD] at h0 ⊢
      rw [h0, List.getElem?_append_left (by simp; exact hi)]
  intro bits; induction bits with
  | nil =>
      intro _ _ _ _ _
      refine ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      intro _ _; simp [sndWord_pairWord]
  | cons _ bs ih =>
      intro rRef rIdx rev dn hlen
      cases rRef with | nil => simp at hlen | cons c rs =>
        have hlen' : bs.length = rs.length := by simp at hlen; exact hlen
        cases rIdx with
        | nil =>
            have hst : singletonMaskStep (pairWord (c :: rs) (pairWord [] (pairWord [dn] rev))) =
                pairWord rs (pairWord [] (pairWord [true] ((!dn) :: rev))) := by
              dsimp only [singletonMaskStep]; cases dn <;> simp [fstWord_pairWord, sndWord_pairWord]
            rw [List.foldl_cons, hst]
            obtain ⟨hL, hHi, hLo⟩ := ih rs [] ((!dn) :: rev) true hlen'
            obtain ⟨h1, h2, h3⟩ := push_ok bs rs [] rev dn true (!dn) _
              (by simpa using hL) (by simpa using hHi) hLo
            exact ⟨h1, fun i hi => by rw [h2 i hi]; cases i <;> simp, h3⟩
        | cons d rIs =>
            have hst : singletonMaskStep (pairWord (c :: rs) (pairWord (d :: rIs) (pairWord [dn] rev))) =
                pairWord rs (pairWord rIs (pairWord [dn] (false :: rev))) := by
              dsimp only [singletonMaskStep]; simp [fstWord_pairWord, sndWord_pairWord]
            rw [List.foldl_cons, hst]
            obtain ⟨hL, hHi, hLo⟩ := ih rs rIs (false :: rev) dn hlen'
            obtain ⟨h1, h2, h3⟩ := push_ok bs rs rIs rev dn dn false _
              (by simpa using hL) (by simpa using hHi) hLo
            exact ⟨h1, fun i hi => by rw [h2 i hi]; cases i <;> simp, h3⟩

private theorem singletonMaskW_length (idxW refW : BWord) : (singletonMaskW idxW refW).length = refW.length := by
  have ⟨hL, _⟩ := singletonMaskW_fold_spec refW refW idxW.tail [] false rfl
  simpa [singletonMaskW, singletonMaskStep] using hL

private theorem singletonMaskW_getD (v : Nat) (refW : BWord) (i : Nat) (hi : i < refW.length) :
    (singletonMaskW (unary v) refW).getD i false = decide (i = v) := by
  have ⟨_, hHi, _⟩ := singletonMaskW_fold_spec refW refW (unary v).tail [] false rfl
  simpa [singletonMaskW, singletonMaskStep, unary_tail_length] using hHi i hi

private theorem core_singletonMaskW_of {fidx fref : BWord → BWord}
    (hidx : CorePolyTimeFn fidx) (href : CorePolyTimeFn fref) :
    CorePolyTimeFn (fun u => singletonMaskW (fidx u) (fref u)) := by
  obtain ⟨Ci, Di, hCi⟩ := core_out_len_bound hidx; obtain ⟨Cr, Dr, hCr⟩ := core_out_len_bound href
  let D := max Di Dr; let C := 4 * (Ci + Cr) + 12
  let stepFn : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rRef := fstWord acc; let rIdx := fstWord (sndWord acc)
    let pa := sndWord (sndWord acc); let dn := fstWord pa; let rev := sndWord pa
    if rRef.isEmpty then acc else if rIdx.isEmpty then
      if dn == [true] then pairWord rRef.tail (pairWord [] (pairWord [true] (false :: rev)))
      else pairWord rRef.tail (pairWord [] (pairWord [true] (true :: rev)))
    else pairWord rRef.tail (pairWord rIdx.tail (pairWord dn (false :: rev)))
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd; let p_rRef := core_fst_of p_acc
    let p_rIdx := core_fst_of (core_snd_of p_acc); let p_pa := core_snd_of (core_snd_of p_acc)
    let p_dn := core_fst_of p_pa; let p_rev := core_snd_of p_pa
    let mkZ (b : Bool) := core_pair (core_tailW_of p_rRef)
      (core_pair (core_const []) (core_pair (core_const [true]) (core_consBit_of p_rev b)))
    let p_zero := core_ite (core_eq p_dn (core_const [true])) (mkZ false) (mkZ true)
    let p_nz := core_pair (core_tailW_of p_rRef)
      (core_pair (core_tailW_of p_rIdx) (core_pair p_dn (core_consBit_of p_rev false)))
    exact (core_ite (core_isNil_of p_rRef) p_acc (core_ite (core_isNil_of p_rIdx) p_zero p_nz)).of_eq fun p => by
      dsimp only [stepFn]; cases fstWord (fstWord (sndWord p)) <;>
        (try cases fstWord (sndWord (fstWord (sndWord p))) <;>
          try cases fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) <;> rfl
  have hfold := core_loopBits_bounded href
    (core_pair href (core_pair (core_tailW_of hidx) (core_pair (core_const [false]) (core_const [])))) hstep
    (fun u acc => ∃ rRef rIdx dn rev, acc = pairWord rRef (pairWord rIdx (pairWord dn rev)) ∧
      dn.length ≤ 1 ∧ rRef.length + rev.length ≤ (fref u).length ∧ rIdx.length ≤ (fidx u).length) C D
    (fun u => ⟨fref u, (fidx u).tail, [false], [], rfl, by simp, by simp, by cases fidx u <;> simp⟩)
    (fun u _ acc ⟨rRef, rIdx, dn, rev, ha, hdn, hrr, hri⟩ => by
      subst ha; have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have hi_le : (fidx u).length ≤ Ci * (u.length + 1) ^ D :=
        le_trans (hCi u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hr_le : (fref u).length ≤ Cr * (u.length + 1) ^ D :=
        le_trans (hCr u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hbd : (pairWord rRef (pairWord rIdx (pairWord dn rev))).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length, pairWord_length]; dsimp only [C]
        have hmul : (4 * (Ci + Cr) + 12) * (u.length + 1) ^ D =
            4 * (Ci * (u.length + 1) ^ D) + 4 * (Cr * (u.length + 1) ^ D) + 12 * (u.length + 1) ^ D := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases rRef with | nil => exact ⟨[], rIdx, dn, rev, rfl, hdn, hrr, hri⟩ | cons _ rs =>
        dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        cases rIdx with
        | nil =>
            by_cases hdt : dn == [true]
            · simp only [List.isEmpty_nil, ↓reduceIte, hdt]
              exact ⟨rs, [], [true], false :: rev, rfl, by simp, by simp at hrr ⊢; omega, by simp⟩
            · simp only [List.isEmpty_nil, ↓reduceIte, hdt, Bool.false_eq_true]
              exact ⟨rs, [], [true], true :: rev, rfl, by simp, by simp at hrr ⊢; omega, by simp⟩
        | cons _ rIs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            exact ⟨rs, rIs, dn, false :: rev, rfl, hdn, by simp only [List.length_cons] at hrr ⊢; omega,
              by simp only [List.length_cons] at hri ⊢; omega⟩)
  exact core_reverse_of (core_snd_of (core_snd_of (core_snd_of hfold)))

/-- Look up bit `idxW.tail.length` in fixed-width bitmask `mask` (`false` if out of range). -/
def bitAtW (idxW mask : BWord) : Bool := (idxW.tail.foldl (fun acc _ => acc.tail) mask).headD false

private theorem bitAtW_unary (v : Nat) (mask : BWord) : bitAtW (unary v) mask = mask.getD v false := by
  dsimp only [bitAtW]
  have hdrop : ∀ (xs m : BWord), xs.foldl (fun acc _ => acc.tail) m = m.drop xs.length := fun xs => by
    induction xs with | nil => intro m; simp | cons _ tl ih =>
      intro m; rw [List.foldl_cons, ih]; cases m <;> simp
  rw [hdrop, unary_tail_length, List.getD_eq_getElem?_getD, List.headD_eq_head?, List.head?_drop]

private theorem core_bitAtW_of {fidx fmask : BWord → BWord}
    (hidx : CorePolyTimeFn fidx) (hmask : CorePolyTimeFn fmask) :
    CorePolyTimeFn (fun u => [bitAtW (fidx u) (fmask u)]) := by
  obtain ⟨Cm, Dm, hCm⟩ := core_out_len_bound hmask; let stepFn : Bool → BWord → BWord → BWord := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hfold := core_loopBits_bounded (core_tailW_of hidx) hmask hstep (fun u acc => acc.length ≤ (fmask u).length)
    Cm Dm (fun _ => Nat.le_refl _)
    (fun u _ acc hle => ⟨le_trans hle (hCm u), by
      dsimp only [stepFn]
      cases acc with | nil => simp | cons _ _ => simp at hle ⊢; omega⟩)
  exact (core_ite (core_headBit_of hfold) (core_const [true]) (core_const [false])).of_eq fun u => by
    dsimp only [bitAtW]; cases ((fidx u).tail.foldl (fun acc _ => acc.tail) (fmask u)) with
    | nil => rfl | cons b _ => cases b <;> rfl

/-- Single-step state update for `checkStepsRegularOnlyW`: tracks `(ok, plen, prevMasksRev)`
where every step's resolved-variable set is encoded as a fixed-width `stepsW.length`-bitmask. -/
def regStepW (stW acc stepsW : BWord) : BWord :=
  let flags := fstWord acc; let ok := fstWord flags; let plen := sndWord flags; let prev := sndWord acc
  let tag := fstWord stW; let body := sndWord stW
  if !(ok == [true]) || !(unpairWord stW).isSome then
    pairWord (pairWord [false] (true :: plen)) (pairWord (zeroMaskW stepsW) prev)
  else if tag == [false] then pairWord (pairWord [true] (true :: plen)) (pairWord (zeroMaskW stepsW) prev)
  else if tag == [true, false] then
    let idxW := fstWord body
    let ok' := (unpairWord body).isSome && isUnaryWordBool idxW &&
      isUnaryWordBool plen && decide (idxW.length < plen.length)
    pairWord (pairWord [ok'] (true :: plen)) (pairWord (orBitsW (zeroMaskW stepsW) (getRevWord plen prev idxW)) prev)
  else if tag == [true, true] then
    let vW := fstWord body; let b1 := sndWord body; let iLW := fstWord b1; let b2 := sndWord b1; let iRW := fstWord b2
    let mL := getRevWord plen prev iLW; let mR := getRevWord plen prev iRW
    let ok' := (unpairWord body).isSome && (unpairWord b1).isSome && (unpairWord b2).isSome &&
      (isUnaryWordBool vW && decide (vW.length < (unaryLenW stepsW).length)) &&
      (isUnaryWordBool iLW && isUnaryWordBool plen && decide (iLW.length < plen.length)) &&
      (isUnaryWordBool iRW && isUnaryWordBool plen && decide (iRW.length < plen.length)) &&
      !(bitAtW vW mL) && !(bitAtW vW mR)
    pairWord (pairWord [ok'] (true :: plen)) (pairWord (orBitsW (singletonMaskW vW stepsW) (orBitsW mL mR)) prev)
  else pairWord (pairWord [false] (true :: plen)) (pairWord (zeroMaskW stepsW) prev)

/-- **Pure Bitmask Regularity Checker (`checkStepsRegularOnlyW`):**
computes in `CorePolyTimeFn` whether a pair-encoded resolution step sequence `stepsW` satisfies
the syntactic Regular Resolution invariant (`dagStepsRegular`) using fixed-width `stepsW.length`
bitmasks. -/
def checkStepsRegularOnlyW (stepsW : BWord) : Bool :=
  !stepsW.isEmpty && (decodePairList stepsW).isSome &&
    (fstWord (fstWord (pairListStateFoldl regStepW stepsW (pairWord (pairWord [true] [false]) []) stepsW)) == [true])

private theorem core_regStepW :
    CorePolyTimeFn (fun q => regStepW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  let p_st := core_fst; let p_acc := core_fst_of core_snd; let p_steps := core_snd_of core_snd
  let p_flags := core_fst_of p_acc; let p_ok := core_fst_of p_flags; let p_plen := core_snd_of p_flags
  let p_prev := core_snd_of p_acc; let p_tag := core_fst_of p_st; let p_body := core_snd_of p_st
  let p_plen' := core_consBit_of p_plen true; let p_zero := core_zeroMaskW_of p_steps
  let p_fail := core_pair (core_pair (core_const [false]) p_plen') (core_pair p_zero p_prev)
  let p_ax := core_pair (core_pair (core_const [true]) p_plen') (core_pair p_zero p_prev)
  let p_idx := core_fst_of p_body
  let p_wk := core_pair (core_pair (core_andW (core_unpair_isSome_of p_body) (core_unaryLT_of p_idx p_plen)) p_plen')
    (core_pair (core_orBitsW_of p_zero (core_getRevWord_of p_plen p_prev p_idx)) p_prev)
  let p_v := core_fst_of p_body; let p_b1 := core_snd_of p_body; let p_iL := core_fst_of p_b1
  let p_b2 := core_snd_of p_b1; let p_iR := core_fst_of p_b2
  let p_mL := core_getRevWord_of p_plen p_prev p_iL; let p_mR := core_getRevWord_of p_plen p_prev p_iR
  let p_bitL : CorePolyTimeFn (fun q => [!(bitAtW (fstWord (sndWord (fstWord q)))
      (getRevWord (sndWord (fstWord (fstWord (sndWord q)))) (sndWord (fstWord (sndWord q)))
        (fstWord (sndWord (sndWord (fstWord q))))))]) :=
    (core_ite (core_bitAtW_of p_v p_mL) (core_const [false]) (core_const [true])).of_eq fun q => by
      cases bitAtW (fstWord (sndWord (fstWord q))) (getRevWord (sndWord (fstWord (fstWord (sndWord q))))
        (sndWord (fstWord (sndWord q))) (fstWord (sndWord (sndWord (fstWord q))))) <;> rfl
  let p_bitR : CorePolyTimeFn (fun q => [!(bitAtW (fstWord (sndWord (fstWord q)))
      (getRevWord (sndWord (fstWord (fstWord (sndWord q)))) (sndWord (fstWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord (fstWord q)))))))]) :=
    (core_ite (core_bitAtW_of p_v p_mR) (core_const [false]) (core_const [true])).of_eq fun q => by
      cases bitAtW (fstWord (sndWord (fstWord q))) (getRevWord (sndWord (fstWord (fstWord (sndWord q))))
        (sndWord (fstWord (sndWord q))) (fstWord (sndWord (sndWord (sndWord (fstWord q)))))) <;> rfl
  let p_res_ok := core_andW (core_andW (core_andW (core_unpair_isSome_of p_body) (core_unpair_isSome_of p_b1))
    (core_unpair_isSome_of p_b2)) (core_andW (core_andW (core_unaryLT_of p_v (core_unaryLenW_of p_steps))
    (core_andW (core_unaryLT_of p_iL p_plen) (core_unaryLT_of p_iR p_plen))) (core_andW p_bitL p_bitR))
  let p_res := core_pair (core_pair p_res_ok p_plen')
    (core_pair (core_orBitsW_of (core_singletonMaskW_of p_v p_steps) (core_orBitsW_of p_mL p_mR)) p_prev)
  let p_guard := core_andW (core_eq p_ok (core_const [true])) (core_unpair_isSome_of p_st)
  let p_br := core_ite (core_eq p_tag (core_const [false])) p_ax
    (core_ite (core_eq p_tag (core_const [true, false])) p_wk
      (core_ite (core_eq p_tag (core_const [true, true])) p_res p_fail))
  exact (core_ite p_guard p_br p_fail).of_eq fun q => by
    dsimp only [regStepW, p_guard, p_br, p_res, p_res_ok, p_wk, p_ax, p_fail, p_bitL, p_bitR,
      p_mL, p_mR, p_iL, p_iR, p_v, p_b1, p_b2, p_idx, p_plen', p_zero, p_tag, p_body, p_ok,
      p_plen, p_flags, p_prev, p_acc, p_st, p_steps]
    cases (fstWord (fstWord (fstWord (sndWord q))) == [true]) <;> cases (unpairWord (fstWord q)).isSome <;>
    cases (fstWord (fstWord q) == [false]) <;> cases (fstWord (fstWord q) == [true, false]) <;>
    cases (fstWord (fstWord q) == [true, true]) <;> simp [isUnaryWordBool_unary2, Bool.and_assoc]

/-- `checkStepsRegularOnlyW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkStepsRegularOnlyW :
    CorePolyTimeFn (fun stepsW => [checkStepsRegularOnlyW stepsW]) := by
  have hfold := core_pairListStateFoldl (xsFn := id) (initFn := fun _ => pairWord (pairWord [true] [false]) [])
    core_id (core_const _) core_regStepW
    (fun stepsW acc remLen => ∃ ok plen prev,
      acc = pairWord (pairWord [ok] plen) prev ∧ plen.length + remLen ≤ stepsW.length + 1 ∧
      prev.length + (2 * stepsW.length + 1) * remLen ≤ (2 * stepsW.length + 1) * stepsW.length)
    12 2 (fun stepsW => ⟨true, [false], [], rfl, by simp [id]; omega, by simp [id]⟩)
    (fun stepsW acc remLen hrem ⟨ok, plen, prev, ha, hpl, hpr⟩ => by
      subst ha; dsimp only [id] at hrem hpl hpr ⊢
      have h1 : 1 ≤ (stepsW.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hpl_u : plen.length ≤ stepsW.length + 1 := by omega
      have hpr_u : prev.length ≤ (2 * stepsW.length + 1) * stepsW.length := by omega
      have hmul_u : (2 * stepsW.length + 1) * stepsW.length ≤ 2 * (stepsW.length + 1) ^ 2 := by
        rw [Nat.pow_two]; nlinarith
      have hpl_sq : stepsW.length + 1 ≤ (stepsW.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      rw [pairWord_length, pairWord_length]; simp only [List.length_singleton]; omega)
    (fun stepsW item acc remLen remNext hlt hrem ⟨ok, plen, prev, ha, hpl, hpr⟩ => by
      subst ha; dsimp only [id] at hrem hpl hpr ⊢
      have hrm : remNext + 1 ≤ remLen := by omega
      have hpl' : (true :: plen).length + remNext ≤ stepsW.length + 1 := by simp only [List.length_cons]; omega
      have hmask_le : ∀ m : BWord, m.length ≤ stepsW.length →
          (pairWord m prev).length + (2 * stepsW.length + 1) * remNext ≤ (2 * stepsW.length + 1) * stepsW.length := by
        intro m hm
        have hstep_mul := Nat.mul_le_mul_left (2 * stepsW.length + 1) hrm
        calc (pairWord m prev).length + (2 * stepsW.length + 1) * remNext
            = (2 * m.length + 1) + prev.length + (2 * stepsW.length + 1) * remNext := by rw [pairWord_length]; omega
          _ ≤ (2 * stepsW.length + 1) + prev.length + (2 * stepsW.length + 1) * remNext := by omega
          _ = (2 * stepsW.length + 1) * (remNext + 1) + prev.length := by ring
          _ ≤ (2 * stepsW.length + 1) * remLen + prev.length := Nat.add_le_add_right hstep_mul _
          _ ≤ (2 * stepsW.length + 1) * stepsW.length := by omega
      dsimp only [regStepW]; simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with h1 h2 h3 h4
      · exact ⟨_, true :: plen, _, rfl, hpl', hmask_le _ (by simp)⟩
      · exact ⟨_, true :: plen, _, rfl, hpl', hmask_le _ (by simp)⟩
      · exact ⟨_, true :: plen, _, rfl, hpl', hmask_le _ (by rw [orBitsW_length, zeroMaskW_eq, List.length_replicate])⟩
      · exact ⟨_, true :: plen, _, rfl, hpl', hmask_le _ (by rw [orBitsW_length, singletonMaskW_length])⟩
      · exact ⟨_, true :: plen, _, rfl, hpl', hmask_le _ (by simp)⟩)
  have hne : CorePolyTimeFn (fun stepsW => [!stepsW.isEmpty]) :=
    (core_ite (core_isNil_of core_id) (core_const [false]) (core_const [true])).of_eq fun w => by cases w <;> rfl
  have hpl : CorePolyTimeFn (fun stepsW => [(decodePairList stepsW).isSome]) :=
    (core_isPairList_of core_id).of_eq fun w => by cases decodePairList w <;> rfl
  exact (core_andW (core_andW hne hpl) (core_eq (core_fst_of (core_fst_of hfold)) (core_const [true]))).of_eq
    fun w => by dsimp only [checkStepsRegularOnlyW]; simp [Bool.and_assoc]

private theorem encodeStepW_resolve_v_lt {n : Nat} {v : Fin n} {iL iR : Nat} {c : Clause n} :
    v.val < (encodeStepW (.resolve v iL iR c)).length := by
  dsimp only [encodeStepW]; simp only [pairWord_length, unary_length]; omega

private theorem step_mem_encodePairList_len_le {n : Nat} (st : DAGResStep n) :
    ∀ ss : List (DAGResStep n), st ∈ ss → (encodeStepW st).length ≤ (encodePairList (ss.map encodeStepW)).length
  | [], h => by cases h
  | s :: ss, h => by
      simp only [List.map_cons, encodePairList, pairWord_length]
      rcases List.mem_cons.mp h with rfl | hs
      · omega
      · have ih := step_mem_encodePairList_len_le st ss hs; omega

private theorem regMaskInv_lookup {n : Nat} (W : Nat) (masks : List BWord) (prev : List (List (Fin n)))
    (hlen : masks.length = prev.length)
    (hspec : ∀ j (hj : j < prev.length), (masks[j]'(hlen ▸ hj)).length = W ∧
      ∀ v : Fin n, (masks[j]'(hlen ▸ hj)).getD v.val false = memBool v (prev.getD j []))
    (i : Nat) (hi : i < prev.length) :
    (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary i)).length = W ∧
    ∀ v : Fin n, (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary i)).getD v.val false =
      memBool v (prev.getD i []) := by
  have hget := getRevWord_eq (xs := masks) (idx := i) (hlen ▸ hi)
  have hun : unary prev.length = unary masks.length := congrArg unary hlen.symm
  rw [hun, hget]; exact hspec i hi

private theorem regMaskInv_push {n : Nat} (W : Nat) (masks : List BWord) (prev : List (List (Fin n)))
    (hlen : masks.length = prev.length)
    (hspec : ∀ j (hj : j < prev.length), (masks[j]'(hlen ▸ hj)).length = W ∧
      ∀ v : Fin n, (masks[j]'(hlen ▸ hj)).getD v.val false = memBool v (prev.getD j []))
    (m : BWord) (vs : List (Fin n)) (hm_len : m.length = W)
    (hm_spec : ∀ v : Fin n, m.getD v.val false = memBool v vs) :
    ∃ masks' : List BWord, encodePairList masks'.reverse = pairWord m (encodePairList masks.reverse) ∧
      ∃ hlen' : masks'.length = (prev ++ [vs]).length, ∀ j (hj : j < (prev ++ [vs]).length),
        (masks'[j]'(hlen' ▸ hj)).length = W ∧
        ∀ v : Fin n, (masks'[j]'(hlen' ▸ hj)).getD v.val false = memBool v ((prev ++ [vs]).getD j []) := by
  let ms := masks ++ [m]
  have hms_len : ms.length = (prev ++ [vs]).length := by dsimp only [ms]; simp [hlen]
  refine ⟨ms, by simp [ms, List.reverse_append, encodePairList], hms_len, fun j hj => ?_⟩
  have hj' : j < prev.length + 1 := by simpa [List.length_append, List.length_singleton] using hj
  by_cases hjp : j < prev.length
  · have hget_ms : ms[j]'(hms_len ▸ hj) = masks[j]'(hlen ▸ hjp) := List.getElem_append_left (hlen ▸ hjp)
    have h2 : (prev ++ [vs]).getD j [] = prev.getD j [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjp]
    refine ⟨by rw [hget_ms]; exact (hspec j hjp).1, fun v => ?_⟩
    rw [hget_ms, h2]; exact (hspec j hjp).2 v
  · have hjeq : j = prev.length := by omega
    subst hjeq
    have hget_ms : ms[prev.length]'(hms_len ▸ hj) = m := by
      dsimp only [ms]; rw [List.getElem_append_right (Nat.le_of_eq hlen)]; simp [hlen]
    have h2 : (prev ++ [vs]).getD prev.length [] = vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    refine ⟨by rw [hget_ms]; exact hm_len, fun v => ?_⟩; rw [hget_ms, h2]; exact hm_spec v

private theorem regMaskZeroSpec {n : Nat} {W : Nat} {refW : BWord} (hW : refW.length = W) :
    (zeroMaskW refW).length = W ∧ ∀ v : Fin n, (zeroMaskW refW).getD v.val false = memBool v [] := by
  refine ⟨by rw [zeroMaskW_eq, List.length_replicate, hW], fun v => ?_⟩
  simp only [zeroMaskW_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate, memBool, List.any_nil]
  split_ifs <;> rfl

private theorem regMaskWeakenSpec {n : Nat} {W : Nat} {refW : BWord} (hW : refW.length = W)
    {masks : List BWord} {prev : List (List (Fin n))} (hlen : masks.length = prev.length)
    (hspec : ∀ j (hj : j < prev.length), (masks[j]'(hlen ▸ hj)).length = W ∧
      ∀ v : Fin n, (masks[j]'(hlen ▸ hj)).getD v.val false = memBool v (prev.getD j []))
    {idx : Nat} (hidx : idx < prev.length) :
    let m0 := orBitsW (zeroMaskW refW) (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary idx))
    m0.length = W ∧ ∀ v : Fin n, m0.getD v.val false = memBool v (prev.getD idx []) := by
  have ⟨hm0_len, hm0_spec⟩ := regMaskInv_lookup W masks prev hlen hspec idx hidx
  refine ⟨by rw [orBitsW_length, zeroMaskW_eq, List.length_replicate, hW], fun v => ?_⟩
  by_cases hvW : v.val < W
  · rw [orBitsW_getD _ _ v.val (by rw [zeroMaskW_eq, List.length_replicate, hW]; exact hvW)]
    rw [zeroMaskW_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    have hv_ref : v.val < refW.length := hW ▸ hvW
    simp only [hv_ref, ↓reduceIte, Option.getD_some, Bool.false_or, hm0_spec v]
  · let lk := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary idx)
    have hge : (orBitsW (zeroMaskW refW) lk).length ≤ v.val := by
      rw [orBitsW_length, zeroMaskW_eq, List.length_replicate, hW]; omega
    have hn1 : (orBitsW (zeroMaskW refW) lk).getD v.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    have hn2 : lk.getD v.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp only [lk]; rw [hm0_len]; omega)]; rfl
    rw [hn1, ← hm0_spec v, hn2]

private theorem regMaskResolveSpec {n : Nat} {W : Nat} {refW : BWord} (hW : refW.length = W)
    {masks : List BWord} {prev : List (List (Fin n))} (hlen : masks.length = prev.length)
    (hspec : ∀ j (hj : j < prev.length), (masks[j]'(hlen ▸ hj)).length = W ∧
      ∀ v : Fin n, (masks[j]'(hlen ▸ hj)).getD v.val false = memBool v (prev.getD j []))
    {v : Fin n} (hvW : v.val < W) {iL iR : Nat} (hiL : iL < prev.length) (hiR : iR < prev.length) :
    let mL := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iL)
    let mR := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iR)
    let mNew := orBitsW (singletonMaskW (unary v.val) refW) (orBitsW mL mR)
    mNew.length = W ∧ ∀ u : Fin n, mNew.getD u.val false =
      memBool u (v :: (prev.getD iL [] ++ prev.getD iR [])) := by
  have ⟨hmL_len, hmL_spec⟩ := regMaskInv_lookup W masks prev hlen hspec iL hiL
  have ⟨hmR_len, hmR_spec⟩ := regMaskInv_lookup W masks prev hlen hspec iR hiR
  let mL := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iL)
  let mR := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iR)
  let mNew := orBitsW (singletonMaskW (unary v.val) refW) (orBitsW mL mR)
  have hmNew_len : mNew.length = W := by dsimp only [mNew]; rw [orBitsW_length, singletonMaskW_length, hW]
  refine ⟨hmNew_len, fun u => ?_⟩
  have hmem_v : memBool u (v :: (prev.getD iL [] ++ prev.getD iR [])) =
      (decide (u = v) || (memBool u (prev.getD iL []) || memBool u (prev.getD iR []))) := by
    simp only [memBool, List.any_cons, List.any_append]
  rw [hmem_v]
  by_cases huW : u.val < W
  · rw [orBitsW_getD _ _ u.val (by rw [singletonMaskW_length, hW]; exact huW)]
    rw [singletonMaskW_getD v.val refW u.val (by rw [hW]; exact huW)]
    rw [orBitsW_getD mL mR u.val (by rw [hmL_len]; exact huW), hmL_spec u, hmR_spec u]
    have huv : decide (u = v) = decide (u.val = v.val) := by
      cases h1 : decide (u = v) <;> cases h2 : decide (u.val = v.val) <;> simp_all [Fin.ext_iff]
    rw [huv]
  · have hu_ne : u ≠ v := fun heq => by subst heq; exact huW hvW
    have hn_m : mNew.getD u.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hmNew_len]; omega)]; rfl
    have hnL : mL.getD u.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hmL_len]; omega)]; rfl
    have hnR : mR.getD u.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hmR_len]; omega)]; rfl
    rw [hn_m, decide_eq_false hu_ne, ← hmL_spec u, ← hmR_spec u, hnL, hnR]; rfl

private theorem regStepW_iff_step {n : Nat} (W : Nat) (ss : List (DAGResStep n))
    (hW : ∀ st ∈ ss, (encodeStepW st).length ≤ W) :
    ∀ (steps : List (DAGResStep n)) (prev : List (List (Fin n))) (masks : List BWord),
      (∀ st ∈ steps, st ∈ ss) → ∀ (hlen : masks.length = prev.length),
      (∀ j (hj : j < prev.length), (masks[j]'(hlen ▸ hj)).length = W ∧
        ∀ v : Fin n, (masks[j]'(hlen ▸ hj)).getD v.val false = memBool v (prev.getD j [])) →
      ∀ (refW : BWord), refW.length = W →
      (fstWord (fstWord ((steps.map encodeStepW).foldl (fun st item => regStepW item st refW)
        (pairWord (pairWord [true] (unary prev.length)) (encodePairList masks.reverse)))) == [true]) =
      dagStepsRegular prev steps := by
  have hfail_stay : ∀ (refW : BWord) (remItems : List BWord) (plen' prev' : BWord),
      fstWord (fstWord (remItems.foldl (fun st item => regStepW item st refW)
        (pairWord (pairWord [false] plen') prev'))) = [false] := by
    intro refW remItems; induction remItems with
    | nil => intro _ _; simp
    | cons it its ihi =>
        intro plen' prev'
        have hstep_f : regStepW it (pairWord (pairWord [false] plen') prev') refW =
            pairWord (pairWord [false] (true :: plen')) (pairWord (zeroMaskW refW) prev') := by
          dsimp only [regStepW]; have hne : (([false] : BWord) == [true]) = false := rfl
          simp [fstWord_pairWord, sndWord_pairWord, hne]
        rw [List.foldl_cons, hstep_f]; exact ihi _ _
  intro steps; induction steps with
  | nil => intro _ _ _ _ _ _ _; simp [dagStepsRegular]
  | cons s rest ih =>
      intro prev masks hss hlen hspec refW hW_ref
      have hs_W : (encodeStepW s).length ≤ W := hW s (hss s List.mem_cons_self)
      have hrest_mem : ∀ st ∈ rest, st ∈ ss := fun st h => hss st (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, List.foldl_cons, dagStepsRegular]
      cases hs : s with
      | axiomClause c =>
          have ⟨hm_len, hm_spec⟩ := regMaskZeroSpec (n := n) hW_ref
          obtain ⟨masks', hrev', hlen', hspec'⟩ :=
            regMaskInv_push W masks prev hlen hspec (zeroMaskW refW) [] hm_len hm_spec
          have hstep_ax : regStepW (encodeStepW (DAGResStep.axiomClause c))
              (pairWord (pairWord [true] (unary prev.length)) (encodePairList masks.reverse)) refW =
              pairWord (pairWord [true] (unary (prev ++ [[]]).length)) (encodePairList masks'.reverse) := by
            dsimp only [regStepW, encodeStepW]
            simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
              beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.or_self, Bool.false_eq_true]
            rw [← hrev', List.length_append, List.length_singleton]; rfl
          rw [hstep_ax]
          simpa [dagStepRegular, dagStepResolvedVars] using ih (prev ++ [[]]) masks' hrest_mem hlen' hspec' refW hW_ref
      | weaken idx c =>
          have hstep_wk : regStepW (encodeStepW (DAGResStep.weaken idx c))
              (pairWord (pairWord [true] (unary prev.length)) (encodePairList masks.reverse)) refW =
              pairWord (pairWord [decide (idx < prev.length)] (unary (prev.length + 1)))
                (pairWord (orBitsW (zeroMaskW refW)
                  (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary idx)))
                  (encodePairList masks.reverse)) := by
            dsimp only [regStepW, encodeStepW]; have hf1 : (([true, false] : BWord) == [false]) = false := rfl
            simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
              hf1, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.or_self, Bool.false_eq_true,
              isUnaryWordBool_unary2, unary_length, Nat.succ_lt_succ_iff, Bool.true_and]; rfl
          rw [hstep_wk]
          by_cases hidx : idx < prev.length
          · rw [decide_eq_true hidx]
            have ⟨hm_len, hm_spec⟩ := regMaskWeakenSpec hW_ref hlen hspec hidx
            let m0 := orBitsW (zeroMaskW refW)
              (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary idx))
            obtain ⟨masks', hrev', hlen', hspec'⟩ :=
              regMaskInv_push W masks prev hlen hspec m0 (prev.getD idx []) hm_len hm_spec
            have h_u1 : unary (prev.length + 1) = unary (prev ++ [prev.getD idx []]).length := by simp
            rw [h_u1, ← hrev']
            simpa [dagStepRegular, dagStepResolvedVars, hidx] using
              ih (prev ++ [prev.getD idx []]) masks' hrest_mem hlen' hspec' refW hW_ref
          · rw [decide_eq_false hidx, hfail_stay]; simp [dagStepRegular, hidx]
      | resolve v iL iR c =>
          have hvW : v.val < W := Nat.lt_of_lt_of_le (by simpa [hs] using encodeStepW_resolve_v_lt) hs_W
          have hdec_v : decide (v.val + 1 < (unaryLenW refW).length) = true := by
            apply decide_eq_true; rw [unaryLenW_eq, unary_length, hW_ref]; omega
          have hstep_res : regStepW (encodeStepW (DAGResStep.resolve v iL iR c))
              (pairWord (pairWord [true] (unary prev.length)) (encodePairList masks.reverse)) refW =
              pairWord (pairWord [decide (iL < prev.length) && decide (iR < prev.length) &&
                  !(bitAtW (unary v.val) (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iL))) &&
                  !(bitAtW (unary v.val) (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iR)))]
                  (unary (prev.length + 1)))
                (pairWord (orBitsW (singletonMaskW (unary v.val) refW)
                  (orBitsW (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iL))
                    (getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iR))))
                  (encodePairList masks.reverse)) := by
            dsimp only [regStepW, encodeStepW]
            have hf1 : (([true, true] : BWord) == [false]) = false := rfl
            have hf2 : (([true, true] : BWord) == [true, false]) = false := rfl
            simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
              hf1, hf2, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.or_self, Bool.false_eq_true,
              isUnaryWordBool_unary2, Bool.true_and, unary_length, Nat.succ_lt_succ_iff, Bool.and_assoc]
            rw [hdec_v, Bool.true_and]; rfl
          rw [hstep_res]; dsimp only [dagStepRegular]
          by_cases hiL : iL < prev.length <;> by_cases hiR : iR < prev.length
          · have ⟨_, hmL⟩ := regMaskInv_lookup W masks prev hlen hspec iL hiL
            have ⟨_, hmR⟩ := regMaskInv_lookup W masks prev hlen hspec iR hiR
            rw [bitAtW_unary, hmL v, bitAtW_unary, hmR v]; simp only [hiL, hiR, decide_true, Bool.true_and]
            cases hbL : memBool v (prev.getD iL []) <;> cases hbR : memBool v (prev.getD iR [])
            · have ⟨hmNew_len, hmNew_spec⟩ := regMaskResolveSpec hW_ref hlen hspec hvW hiL hiR
              let mL := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iL)
              let mR := getRevWord (unary prev.length) (encodePairList masks.reverse) (unary iR)
              let mNew := orBitsW (singletonMaskW (unary v.val) refW) (orBitsW mL mR)
              obtain ⟨masks', hrev', hlen', hspec'⟩ := regMaskInv_push W masks prev hlen hspec mNew
                (v :: (prev.getD iL [] ++ prev.getD iR [])) hmNew_len hmNew_spec
              have h_u1 : unary (prev.length + 1) =
                  unary (prev ++ [v :: (prev.getD iL [] ++ prev.getD iR [])]).length := by simp
              have hch : (true && true && !false && !false) = true := rfl
              change (fstWord (fstWord ((rest.map encodeStepW).foldl (fun st item => regStepW item st refW)
                (pairWord (pairWord [true && true && !false && !false] (unary (prev.length + 1)))
                  (pairWord mNew (encodePairList masks.reverse))))) == [true]) = _
              rw [hch, h_u1, ← hrev']; simpa [dagStepResolvedVars] using ih _ masks' hrest_mem hlen' hspec' refW hW_ref
            all_goals (simp [hfail_stay])
          all_goals (simp [hiL, hiR, hfail_stay])

private theorem checkStepsRegularOnlyW_sound {n : Nat} (ss : List (DAGResStep n)) (_hne : ss ≠ [])
    (hchk : checkStepsRegularOnlyW (encodePairList (ss.map encodeStepW)) = true) : dagStepsRegular [] ss = true := by
  dsimp only [checkStepsRegularOnlyW] at hchk
  simp only [decodePairList_encode, Option.isSome_some, Bool.and_eq_true, pairListStateFoldl_encode] at hchk
  rw [← regStepW_iff_step (encodePairList (ss.map encodeStepW)).length ss
    (fun st hst => step_mem_encodePairList_len_le st ss hst)
    ss [] [] (fun _ h => h) rfl (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) _ rfl]
  exact hchk.2

private theorem checkStepsRegularOnlyW_complete {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    checkStepsRegularOnlyW (encodePairList (π.steps.map encodeStepW)) = true := by
  dsimp only [checkStepsRegularOnlyW]
  have hne : (encodePairList (π.steps.map encodeStepW)).isEmpty = false := by
    cases h : π.steps with
    | nil => exact absurd h π.nonempty
    | cons s ss =>
        rw [List.map_cons, encodePairList]
        cases hp : pairWord (encodeStepW s) (encodePairList (ss.map encodeStepW)) with
        | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
        | cons _ _ => rfl
  simp only [hne, Bool.not_false, decodePairList_encode, Option.isSome_some, pairListStateFoldl_encode, Bool.true_and]
  have hinit : pairWord (pairWord [true] [false]) [] =
      pairWord (pairWord [true] (unary ([] : List (List (Fin n))).length))
        (encodePairList ([] : List BWord).reverse) := rfl
  rw [hinit, regStepW_iff_step (encodePairList (π.steps.map encodeStepW)).length π.steps
    (fun st hst => step_mem_encodePairList_len_le st π.steps hst)
    π.steps [] [] (fun _ h => h) rfl (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) _ rfl]
  exact π.regular

private theorem core_pairListAllBool2_of {xsFn uFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun x => [pairListAllBool p (xsFn x) (uFn x)]) := by
  have hp2 : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord (sndWord q))]) :=
    (core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hall := core_pairListAllBool_of (p := fun item q => p item (sndWord q)) core_fst hp2
  exact (core_comp hall (core_pair hxs hu)).of_eq fun x => by
    have hf : pairListStateFoldl (fun item st q => [st == [true] && p item (sndWord q)])
          (xsFn x) [true] (pairWord (xsFn x) (uFn x)) =
        pairListStateFoldl (fun item st u => [st == [true] && p item u])
          (xsFn x) [true] (uFn x) :=
      pairListStateFoldl_congr fun _ _ => by rw [sndWord_pairWord]
    simp only [pairListAllBool, fstWord_pairWord]
    rw [hf]

private theorem eq_pairWord_of_unpairWord_isSome {z : BWord}
    (h : (unpairWord z).isSome = true) : z = pairWord (fstWord z) (sndWord z) := by
  rcases hu : unpairWord z with _ | ⟨hd, tl⟩
  · simp [hu] at h
  · have hf : fstWord z = hd := by simp [fstWord, hu]
    have hs : sndWord z = tl := by simp [sndWord, hu]
    rw [hf, hs]
    dsimp only [unpairWord] at hu
    rcases hp : parseUnary z with _ | ⟨n, r⟩
    · simp [hp] at hu
    · simp only [hp] at hu
      split at hu
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩
        have hz := parseUnary_sound hp
        have hln : (r.take n).length = n := List.length_take_of_le hle
        simp only [pairWord, hln]
        rw [hz, List.append_assoc, List.take_append_drop]
      · simp at hu

private theorem lit_inj2 {n : Nat} {l₁ l₂ : Lit n}
    (h : encodeLitW l₁ = encodeLitW l₂) : l₁ = l₂ := by
  have hp := pairWord_inj2 (by simpa [encodeLitW] using h)
  cases l₁; cases l₂; simp only at hp
  exact congrArg₂ Lit.mk (Fin.ext (unary_inj2 hp.2)) (List.singleton_inj.mp hp.1)

private theorem clause_inj2 {n : Nat} {c₁ c₂ : Clause n}
    (h : encodeClauseW c₁ = encodeClauseW c₂) : c₁ = c₂ := by
  have h1 := congrArg decodePairList h
  simp only [encodeClauseW, decodePairList_encode, Option.some.injEq] at h1
  clear h
  induction c₁ generalizing c₂ with
  | nil =>
      cases c₂ with
      | nil => rfl
      | cons _ _ => simp at h1
  | cons l₁ r₁ ih =>
      cases c₂ with
      | nil => simp at h1
      | cons l₂ r₂ =>
          simp only [List.map_cons, List.cons.injEq] at h1
          have hl := lit_inj2 h1.1
          subst hl
          exact congrArg (List.cons l₁) (ih h1.2)

/-- Computable raw-clause checker built cleanly from `checkRawCNFW nW (pairWord cW [])`. -/
def checkRawClauseClean2 (nW cW : BWord) : Bool :=
  checkRawCNFW nW (pairWord cW [])

private theorem core_checkRawClauseClean2_of {fn fc : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun u => [checkRawClauseClean2 (fn u) (fc u)]) :=
  (core_comp core_checkRawCNFW (core_pair hn (core_pair hc (core_const [])))).of_eq fun _ => by
    simp only [checkRawClauseClean2, fstWord_pairWord, sndWord_pairWord]

private theorem checkRawClauseClean2_iff (nW cW : BWord) :
    checkRawClauseClean2 nW cW = true ↔ ∃ (n : Nat) (c : Clause n), nW = unary n ∧ cW = encodeClauseW c := by
  constructor
  · intro h
    obtain ⟨n, cs, rfl, hcs⟩ := checkRawCNFW_iff.mp h
    cases cs with
    | nil =>
        have hnil : (pairWord cW []).length = ([] : BWord).length := congrArg List.length hcs
        rw [pairWord_length] at hnil
        simp at hnil
    | cons c rest =>
        simp only [encodeCNFW, List.map_cons, encodePairList] at hcs
        exact ⟨n, c, rfl, (pairWord_inj2 hcs).1⟩
  · rintro ⟨n, c, rfl, rfl⟩
    exact checkRawCNFW_iff.mpr ⟨n, [c], rfl, rfl⟩

private theorem checkRawClauseClean2_unary {n : Nat} {cW : BWord}
    (h : checkRawClauseClean2 (unary n) cW = true) : ∃ c : Clause n, cW = encodeClauseW c := by
  obtain ⟨m, c, hu, hc⟩ := (checkRawClauseClean2_iff (unary n) cW).mp h
  have hnm : n = m := unary_inj2 hu; subst hnm; exact ⟨c, hc⟩

private def checkAxiomClean2 (nW cnfW stW : BWord) : Bool :=
  (unpairWord stW).isSome && checkRawClauseClean2 nW (sndWord stW) && pairListMemBoolW (sndWord stW) cnfW

private def checkWeakenClean2 (nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW; let idxW := fstWord body; let cW := sndWord body
  (unpairWord stW).isSome && (unpairWord body).isSome &&
    (isUnaryWordBool idxW && isUnaryWordBool prevLen && decide (idxW.length < prevLen.length)) &&
    checkRawClauseClean2 nW cW &&
    pairListAllBool (fun lt cw => pairListMemBoolW lt cw) (getRevWord prevLen prevRev idxW) cW

private def checkResolveClean2 (nW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW; let vW := fstWord body; let b1 := sndWord body; let iLW := fstWord b1
  let b2 := sndWord b1; let iRW := fstWord b2; let cW := sndWord b2
  let posV := pairWord [true] vW; let negV := pairWord [false] vW
  let cL := getRevWord prevLen prevRev iLW; let cR := getRevWord prevLen prevRev iRW
  (unpairWord stW).isSome && (unpairWord body).isSome && (unpairWord b1).isSome && (unpairWord b2).isSome &&
    (isUnaryWordBool vW && isUnaryWordBool nW && decide (vW.length < nW.length)) &&
    (isUnaryWordBool iLW && isUnaryWordBool prevLen && decide (iLW.length < prevLen.length)) &&
    (isUnaryWordBool iRW && isUnaryWordBool prevLen && decide (iRW.length < prevLen.length)) &&
    checkRawClauseClean2 nW cW && pairListMemBoolW posV cL && pairListMemBoolW negV cR &&
    pairListAllBool (fun lt q => lt == fstWord q || pairListMemBoolW lt (sndWord q)) cL (pairWord posV cW) &&
    pairListAllBool (fun lt q => lt == fstWord q || pairListMemBoolW lt (sndWord q)) cR (pairWord negV cW)

private def checkOneStepClean2 (nW cnfW prevLen prevRev stW : BWord) : Bool :=
  let tag := fstWord stW
  if tag == [false] then checkAxiomClean2 nW cnfW stW
  else if tag == [true, false] then checkWeakenClean2 nW prevLen prevRev stW
  else if tag == [true, true] then checkResolveClean2 nW prevLen prevRev stW else false

private theorem core_checkOneStepClean2 :
    CorePolyTimeFn (fun u =>
      let nW := fstWord u; let r1 := sndWord u; let cnfW := fstWord r1; let r2 := sndWord r1
      let plen := fstWord r2; let r3 := sndWord r2; let prev := fstWord r3; let stW := sndWord r3
      [checkOneStepClean2 nW cnfW plen prev stW]) := by
  let p_n := core_fst; let p_r1 := core_snd; let p_cnf := core_fst_of p_r1; let p_r2 := core_snd_of p_r1
  let p_plen := core_fst_of p_r2; let p_r3 := core_snd_of p_r2; let p_prev := core_fst_of p_r3
  let p_st := core_snd_of p_r3; let p_tag := core_fst_of p_st; let p_body := core_snd_of p_st
  have h_ax : CorePolyTimeFn (fun u =>
      [checkAxiomClean2 (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_andW (core_andW (core_unpair_isSome_of p_st) (core_checkRawClauseClean2_of p_n p_body))
      (core_pairListMemBoolW_of p_body p_cnf)).of_eq fun _ => rfl
  let p_idx := core_fst_of p_body; let p_wk_cw := core_snd_of p_body
  let p_wk_c0 := core_getRevWord_of p_plen p_prev p_idx
  have h_wk_sub := core_pairListAllBool2_of p_wk_c0 p_wk_cw (core_pairListMemBoolW_of core_fst core_snd)
  have h_wk : CorePolyTimeFn (fun u =>
      [checkWeakenClean2 (fstWord u) (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u)))) (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_andW (core_andW (core_andW (core_andW (core_unpair_isSome_of p_st) (core_unpair_isSome_of p_body))
      (core_unaryLT_of p_idx p_plen)) (core_checkRawClauseClean2_of p_n p_wk_cw)) h_wk_sub).of_eq
      fun _ => by dsimp only [checkWeakenClean2]
  let p_v := core_fst_of p_body; let p_b1 := core_snd_of p_body; let p_iL := core_fst_of p_b1
  let p_b2 := core_snd_of p_b1; let p_iR := core_fst_of p_b2; let p_cw := core_snd_of p_b2
  let p_posV := core_pair (core_const [true]) p_v; let p_negV := core_pair (core_const [false]) p_v
  let p_cL := core_getRevWord_of p_plen p_prev p_iL; let p_cR := core_getRevWord_of p_plen p_prev p_iR
  have h_res_pred : CorePolyTimeFn (fun q =>
      [fstWord q == fstWord (sndWord q) || pairListMemBoolW (fstWord q) (sndWord (sndWord q))]) :=
    (core_ite (core_eq core_fst (core_fst_of core_snd)) (core_const [true])
      (core_pairListMemBoolW_of core_fst (core_snd_of core_snd))).of_eq fun q => by
      cases fstWord q == fstWord (sndWord q) <;> rfl
  have h_subL := core_pairListAllBool2_of (p := fun lt q => lt == fstWord q || pairListMemBoolW lt (sndWord q))
    p_cL (core_pair p_posV p_cw) h_res_pred
  have h_subR := core_pairListAllBool2_of (p := fun lt q => lt == fstWord q || pairListMemBoolW lt (sndWord q))
    p_cR (core_pair p_negV p_cw) h_res_pred
  have h_res : CorePolyTimeFn (fun u =>
      [checkResolveClean2 (fstWord u) (fstWord (sndWord (sndWord u)))
        (fstWord (sndWord (sndWord (sndWord u)))) (sndWord (sndWord (sndWord (sndWord u))))]) :=
    (core_andW (core_andW (core_andW (core_andW (core_andW
      (core_andW (core_andW (core_unpair_isSome_of p_st) (core_unpair_isSome_of p_body))
        (core_unpair_isSome_of p_b1)) (core_unpair_isSome_of p_b2))
      (core_andW (core_andW (core_unaryLT_of p_v p_n) (core_unaryLT_of p_iL p_plen))
        (core_unaryLT_of p_iR p_plen)))
      (core_checkRawClauseClean2_of p_n p_cw))
      (core_andW (core_pairListMemBoolW_of p_posV p_cL) (core_pairListMemBoolW_of p_negV p_cR)))
      (core_andW h_subL h_subR)).of_eq fun _ => by dsimp only [checkResolveClean2]; simp only [Bool.and_assoc]
  exact (core_ite (core_eq p_tag (core_const [false])) h_ax
    (core_ite (core_eq p_tag (core_const [true, false])) h_wk
      (core_ite (core_eq p_tag (core_const [true, true])) h_res (core_const [false])))).of_eq fun u => by
    dsimp only [checkOneStepClean2]
    cases fstWord (sndWord (sndWord (sndWord (sndWord u)))) == [false] <;>
    cases fstWord (sndWord (sndWord (sndWord (sndWord u)))) == [true, false] <;>
    cases fstWord (sndWord (sndWord (sndWord (sndWord u)))) == [true, true] <;> simp

private theorem getRevWord_clause2 {n : Nat} {prev : List (Clause n)} {idx : Nat} (hlt : idx < prev.length) :
    getRevWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse) (unary idx) =
      encodeClauseW prev[idx] := by
  have hml : (prev.map encodeClauseW).length = prev.length := List.length_map _
  simpa [hml, List.getElem_map] using getRevWord_eq (xs := prev.map encodeClauseW) (idx := idx) (hml ▸ hlt)

private theorem checkOneStepClean2_sound {n : Nat} (cnf : CNF n) (prev : List (Clause n)) (stW : BWord)
    (h : checkOneStepClean2 (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList (prev.map encodeClauseW).reverse) stW = true) :
    ∃ st : DAGResStep n, st.isValid cnf prev = true ∧ stW = encodeStepW st := by
  dsimp only [checkOneStepClean2] at h; split_ifs at h with h1 h2 h3
  · dsimp only [checkAxiomClean2] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hup, hcW⟩, hmem⟩; obtain ⟨c, hc_eq⟩ := checkRawClauseClean2_unary hcW
    simp only [encodeCNFW, pairListMemBoolW_eq, List.any_eq_true, beq_iff_eq] at hmem
    obtain ⟨_, hitem_in, hitem_eq⟩ := hmem; obtain ⟨c', hc'_mem, rfl⟩ := List.mem_map.mp hitem_in
    have hc_eq' : c = c' := clause_inj2 (by rw [← hc_eq, hitem_eq]); subst hc_eq'
    refine ⟨.axiomClause c, decide_eq_true hc'_mem, ?_⟩
    rw [eq_pairWord_of_unpairWord_isSome hup, beq_iff_eq.mp h1, hc_eq]; rfl
  · dsimp only [checkWeakenClean2] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hup_s, hup_b⟩, ⟨⟨hidx_u, _⟩, hidx_lt⟩⟩, hcW⟩, hsub⟩
    obtain ⟨idx, hidx_eq⟩ := (isUnaryWordBool_iff _).mp hidx_u
    rw [hidx_eq, unary_length, unary_length, Nat.succ_lt_succ_iff] at hidx_lt
    obtain ⟨c, hc_eq⟩ := checkRawClauseClean2_unary hcW
    rw [hidx_eq, getRevWord_clause2 hidx_lt, hc_eq, encodeClauseW, encodeClauseW, pairListAllBool_eq,
      List.all_eq_true] at hsub
    refine ⟨.weaken idx c, ?_, ?_⟩
    · dsimp only [DAGResStep.isValid]; rw [List.getElem?_eq_getElem hidx_lt]
      refine List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_
      have hs := hsub (encodeLitW lt) (List.mem_map.mpr ⟨lt, hlt, rfl⟩)
      rw [pairListMemBoolW_eq, List.any_eq_true] at hs
      obtain ⟨_, hx_in, hx_eq⟩ := hs; obtain ⟨lt', hlt'_in, rfl⟩ := List.mem_map.mp hx_in
      exact lit_inj2 (beq_iff_eq.mp hx_eq) ▸ hlt'_in
    · rw [eq_pairWord_of_unpairWord_isSome hup_s, eq_pairWord_of_unpairWord_isSome hup_b,
        beq_iff_eq.mp h2, hidx_eq, hc_eq]; rfl
  · dsimp only [checkResolveClean2] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_s, hup_b⟩, hup_b1⟩, hup_b2⟩, ⟨⟨hv_u, _⟩, hv_lt⟩⟩,
      ⟨⟨hiL_u, _⟩, hiL_lt⟩⟩, ⟨⟨hiR_u, _⟩, hiR_lt⟩⟩, hcW⟩, hpos⟩, hneg⟩, hsubL⟩, hsubR⟩
    obtain ⟨v, hv_eq⟩ := (isUnaryWordBool_iff _).mp hv_u
    obtain ⟨iL, hiL_eq⟩ := (isUnaryWordBool_iff _).mp hiL_u
    obtain ⟨iR, hiR_eq⟩ := (isUnaryWordBool_iff _).mp hiR_u
    rw [hv_eq] at hv_lt hpos hneg hsubL hsubR
    rw [hiL_eq] at hiL_lt hpos hsubL; rw [hiR_eq] at hiR_lt hneg hsubR
    simp only [unary_length, Nat.succ_lt_succ_iff] at hv_lt hiL_lt hiR_lt
    obtain ⟨c, hc_eq⟩ := checkRawClauseClean2_unary hcW
    rw [getRevWord_clause2 hiL_lt] at hpos hsubL; rw [getRevWord_clause2 hiR_lt] at hneg hsubR
    rw [hc_eq] at hsubL hsubR
    simp only [encodeClauseW, pairListMemBoolW_eq, pairListAllBool_eq, List.any_eq_true,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq, fstWord_pairWord, sndWord_pairWord] at hpos hneg hsubL hsubR
    let vf : Fin n := ⟨v, hv_lt⟩; refine ⟨.resolve vf iL iR c, ?_, ?_⟩
    · dsimp only [DAGResStep.isValid]; rw [List.getElem?_eq_getElem hiL_lt, List.getElem?_eq_getElem hiR_lt]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · obtain ⟨_, hx_in, hx_eq⟩ := hpos; obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hx_in
        rwa [← lit_inj2 (show encodeLitW lt' = encodeLitW ⟨vf, true⟩ from hx_eq)]
      · obtain ⟨_, hx_in, hx_eq⟩ := hneg; obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hx_in
        rwa [← lit_inj2 (show encodeLitW lt' = encodeLitW ⟨vf, false⟩ from hx_eq)]
      · rcases hsubL (encodeLitW lt) (List.mem_map.mpr ⟨lt, hlt, rfl⟩) with heq | hs
        · exact Or.inl (lit_inj2 heq)
        · obtain ⟨_, hx_in, hx_eq⟩ := hs; obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hx_in
          exact Or.inr (lit_inj2 hx_eq ▸ hlt')
      · rcases hsubR (encodeLitW lt) (List.mem_map.mpr ⟨lt, hlt, rfl⟩) with heq | hs
        · exact Or.inl (lit_inj2 heq)
        · obtain ⟨_, hx_in, hx_eq⟩ := hs; obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hx_in
          exact Or.inr (lit_inj2 hx_eq ▸ hlt')
    · rw [eq_pairWord_of_unpairWord_isSome hup_s, eq_pairWord_of_unpairWord_isSome hup_b,
        eq_pairWord_of_unpairWord_isSome hup_b1, eq_pairWord_of_unpairWord_isSome hup_b2,
        beq_iff_eq.mp h3, hv_eq, hiL_eq, hiR_eq, hc_eq]; rfl

private theorem checkOneStepClean2_complete {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (st : DAGResStep n) (hv : st.isValid cnf prev = true) :
    checkOneStepClean2 (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList (prev.map encodeClauseW).reverse) (encodeStepW st) = true := by
  cases st with
  | axiomClause c =>
      have hcW := (checkRawClauseClean2_iff (unary n) (encodeClauseW c)).mpr ⟨n, c, rfl, rfl⟩
      simp only [checkOneStepClean2, encodeStepW, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, checkAxiomClean2, unpairWord_pairWord, Option.isSome_some,
        hcW, encodeCNFW, pairListMemBoolW_eq, List.any_eq_true, beq_iff_eq, Bool.true_and]
      exact ⟨encodeClauseW c, List.mem_map.mpr ⟨c, of_decide_eq_true hv, rfl⟩, rfl⟩
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv; have hlt := (List.getElem?_eq_some_iff.mp hget).1
        have hc₀ := (List.getElem?_eq_some_iff.mp hget).2
        have hcW := (checkRawClauseClean2_iff (unary n) (encodeClauseW c)).mpr ⟨n, c, rfl, rfl⟩
        have h1 : (([true, false] : BWord) == [false]) = false := rfl
        simp only [checkOneStepClean2, encodeStepW, fstWord_pairWord, h1, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, checkWeakenClean2, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
          isUnaryWordBool_unary2, unary_length, Nat.succ_lt_succ_iff, hlt, decide_true, Bool.true_and]
        rw [hcW, getRevWord_clause2 hlt, hc₀, Bool.true_and, encodeClauseW, encodeClauseW, pairListAllBool_eq,
          List.all_eq_true]
        intro x hx; obtain ⟨lt, hlt_in, rfl⟩ := List.mem_map.mp hx
        rw [pairListMemBoolW_eq, List.any_eq_true]
        exact ⟨encodeLitW lt, List.mem_map.mpr ⟨lt, of_decide_eq_true (List.all_eq_true.mp hv lt hlt_in), rfl⟩,
          beq_self_eq_true _⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;> simp [hL, hR] at hv
      rcases hv with ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩
      have hiL := (List.getElem?_eq_some_iff.mp hL).1; have hiR := (List.getElem?_eq_some_iff.mp hR).1
      have hcL := (List.getElem?_eq_some_iff.mp hL).2; have hcR := (List.getElem?_eq_some_iff.mp hR).2
      have hcW := (checkRawClauseClean2_iff (unary n) (encodeClauseW c)).mpr ⟨n, c, rfl, rfl⟩
      have h1 : (([true, true] : BWord) == [false]) = false := rfl
      have h2 : (([true, true] : BWord) == [true, false]) = false := rfl
      simp only [checkOneStepClean2, encodeStepW, fstWord_pairWord, h1, h2, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, checkResolveClean2, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        isUnaryWordBool_unary2, unary_length, Nat.succ_lt_succ_iff, v.isLt, hiL, hiR, decide_true, Bool.true_and]
      rw [hcW, getRevWord_clause2 hiL, getRevWord_clause2 hiR, hcL, hcR, Bool.true_and]
      simp only [encodeClauseW, pairListMemBoolW_eq, pairListAllBool_eq, Bool.and_eq_true,
        List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, fstWord_pairWord, sndWord_pairWord]
      refine ⟨⟨⟨⟨encodeLitW ⟨v, true⟩, List.mem_map.mpr ⟨_, hvL, rfl⟩, rfl⟩,
        ⟨encodeLitW ⟨v, false⟩, List.mem_map.mpr ⟨_, hvR, rfl⟩, rfl⟩⟩, ?_⟩, ?_⟩
      · intro x hx; obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
        rcases hsubL lt hlt with rfl | hm <;> [exact Or.inl rfl; exact Or.inr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩]
      · intro x hx; obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
        rcases hsubR lt hlt with rfl | hm <;> [exact Or.inl rfl; exact Or.inr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩]

private def stepClauseClean2 (stW : BWord) : BWord :=
  let tag := fstWord stW; let body := sndWord stW
  if tag == [false] then body else if tag == [true, false] then sndWord body else sndWord (sndWord (sndWord body))

private theorem stepClauseClean2_length_le (stW : BWord) : (stepClauseClean2 stW).length ≤ stW.length := by
  dsimp only [stepClauseClean2]; split_ifs
  · exact sndWord_length_le _
  · exact le_trans (sndWord_length_le _) (sndWord_length_le _)
  · exact le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _)))

private theorem core_stepClauseClean2_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => stepClauseClean2 (f x)) :=
  (core_ite (core_eq (core_fst_of hf) (core_const [false])) (core_snd_of hf)
    (core_ite (core_eq (core_fst_of hf) (core_const [true, false])) (core_snd_of (core_snd_of hf))
      (core_snd_of (core_snd_of (core_snd_of (core_snd_of hf)))))).of_eq fun x => by
    dsimp only [stepClauseClean2]; cases fstWord (f x) == [false] <;> cases fstWord (f x) == [true, false] <;> simp

private def clean2Step (stW acc u : BWord) : BWord :=
  let flags := fstWord acc; let ok := fstWord flags; let prevs := sndWord acc
  let plen := fstWord prevs; let prevRev := sndWord prevs; let nW := fstWord u; let cnfW := sndWord u
  let cW := stepClauseClean2 stW; let ok' := (ok == [true]) && checkOneStepClean2 nW cnfW plen prevRev stW
  pairWord (pairWord [ok'] [cW.isEmpty]) (pairWord (true :: plen) (pairWord cW prevRev))

/-- Clean self-contained `DAGResProof` step checker recovering exact `encodeStepW` lists. -/
def checkRawStepsClean2 (nW cnfW stepsW : BWord) : Bool :=
  !stepsW.isEmpty && (decodePairList stepsW).isSome &&
    let res := pairListStateFoldl clean2Step stepsW (pairWord (pairWord [true] [false]) (pairWord [false] []))
      (pairWord nW cnfW)
    let flags := fstWord res; fstWord flags == [true] && sndWord flags == [true]

private theorem core_clean2Step :
    CorePolyTimeFn (fun q => clean2Step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  let p_st := core_fst; let p_acc := core_fst_of core_snd; let p_u := core_snd_of core_snd
  let p_flags := core_fst_of p_acc; let p_ok := core_fst_of p_flags; let p_prevs := core_snd_of p_acc
  let p_plen := core_fst_of p_prevs; let p_prev := core_snd_of p_prevs
  have hchk : CorePolyTimeFn (fun q =>
      [checkOneStepClean2 (fstWord (sndWord (sndWord q))) (sndWord (sndWord (sndWord q)))
        (fstWord (sndWord (fstWord (sndWord q)))) (sndWord (sndWord (fstWord (sndWord q)))) (fstWord q)]) :=
    (core_comp core_checkOneStepClean2 (core_pair (core_fst_of p_u) (core_pair (core_snd_of p_u)
      (core_pair p_plen (core_pair p_prev p_st))))).of_eq fun q => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hok' := core_andW (core_eq p_ok (core_const [true])) hchk; have hcw := core_stepClauseClean2_of p_st
  have hcNil : CorePolyTimeFn (fun q => [(stepClauseClean2 (fstWord q)).isEmpty]) :=
    (core_ite (core_isNil_of hcw) (core_const [true]) (core_const [false])).of_eq fun q => by
      cases stepClauseClean2 (fstWord q) <;> rfl
  exact (core_pair (core_pair hok' hcNil) (core_pair (core_consBit_of p_plen true) (core_pair hcw p_prev))).of_eq
    fun q => by dsimp only [clean2Step]

/-- `checkRawStepsClean2` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRawStepsClean2 :
    CorePolyTimeFn (fun u => [checkRawStepsClean2 (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) := by
  let p_n := core_fst; let p_cnf := core_fst_of core_snd
  let p_steps := core_snd_of core_snd; let p_u := core_pair p_n p_cnf
  have hitem : CorePolyTimeFn (fun q => clean2Step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord (sndWord q)))) :=
    (core_comp core_clean2Step
      (core_pair core_fst (core_pair (core_fst_of core_snd) (core_snd_of (core_snd_of core_snd))))).of_eq
      fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hfold := core_comp (core_pairListStateFoldl (xsFn := fstWord)
      (initFn := fun _ => pairWord (pairWord [true] [false]) (pairWord [false] []))
      (itemStep := fun item st x => clean2Step item st (sndWord x)) core_fst (core_const _) hitem
      (fun x acc remLen => ∃ ok le plen prevRev, acc = pairWord (pairWord [ok] [le]) (pairWord plen prevRev) ∧
        plen.length + remLen ≤ (fstWord x).length + 1 ∧ prevRev.length + 2 * remLen ≤ 2 * (fstWord x).length) 14 1
      (fun x => ⟨true, false, [false], [], rfl, by simp; omega, by simp⟩)
      (fun x acc remLen hrem ⟨ok, le, plen, prevRev, ha, hpl, hpr⟩ => by
        subst ha; have hlen_le := fstWord_length_le x; have h1 : 1 ≤ (x.length + 1) ^ 1 := Nat.pow_pos (Nat.succ_pos _)
        simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega)
      (fun x item acc remLen remNext hlt hrem ⟨ok, le, plen, prevRev, ha, hpl, hpr⟩ => by
        subst ha; have hcw := stepClauseClean2_length_le item
        refine ⟨([ok] == [true]) && checkOneStepClean2 (fstWord (sndWord x)) (sndWord (sndWord x)) plen prevRev item,
          (stepClauseClean2 item).isEmpty, true :: plen, pairWord (stepClauseClean2 item) prevRev, ?_,
          by simp only [List.length_cons]; omega, by rw [pairWord_length]; omega⟩
        dsimp only [clean2Step]; simp only [fstWord_pairWord, sndWord_pairWord])) (core_pair p_steps p_u)
  have hfold_eq : CorePolyTimeFn (fun u => pairListStateFoldl clean2Step (sndWord (sndWord u))
      (pairWord (pairWord [true] [false]) (pairWord [false] [])) (pairWord (fstWord u) (fstWord (sndWord u)))) :=
    hfold.of_eq fun u => by
      change pairListStateFoldl (fun item st q => clean2Step item st (sndWord q))
          (fstWord (pairWord (sndWord (sndWord u)) (pairWord (fstWord u) (fstWord (sndWord u)))))
          (pairWord (pairWord [true] [false]) (pairWord [false] []))
          (pairWord (sndWord (sndWord u)) (pairWord (fstWord u) (fstWord (sndWord u)))) = _
      rw [fstWord_pairWord]; exact pairListStateFoldl_congr fun _ _ => by rw [sndWord_pairWord]
  have hp_ne : CorePolyTimeFn (fun u => [!(sndWord (sndWord u)).isEmpty]) :=
    (core_ite (core_isNil_of p_steps) (core_const [false]) (core_const [true])).of_eq fun u => by
      cases (sndWord (sndWord u)).isEmpty <;> rfl
  have hp_pl : CorePolyTimeFn (fun u => [(decodePairList (sndWord (sndWord u))).isSome]) :=
    (core_isPairList_of p_steps).of_eq fun u => by cases decodePairList (sndWord (sndWord u)) <;> rfl
  let p_flags := core_fst_of hfold_eq
  exact (core_andW (core_andW hp_ne hp_pl)
    (core_andW (core_eq (core_fst_of p_flags) (core_const [true]))
      (core_eq (core_snd_of p_flags) (core_const [true])))).of_eq
    fun u => by dsimp only [checkRawStepsClean2]

private theorem clean2_fold_sound {n : Nat} (cnf : CNF n) :
    ∀ (remWs : List BWord) (prev : List (Clause n)) (ok le : Bool), remWs ≠ [] →
      (let res := remWs.foldl (fun acc stW => clean2Step stW acc (pairWord (unary n) (encodeCNFW cnf)))
        (pairWord (pairWord [ok] [le])
          (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)));
       ((fstWord (fstWord res) == [true]) = true → (sndWord (fstWord res) == [true]) = true →
        ∃ ss : List (DAGResStep n), remWs = ss.map encodeStepW ∧ dagStepsValid cnf prev ss = true ∧
          ∃ hne : ss ≠ [], (ss.getLast hne).clause = [])) := by
  intro remWs; induction remWs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons stW rest ih =>
      intro prev ok le _ res hok hle
      have hfail : ∀ (xs : List BWord) (le' plen' prev' : BWord),
          fstWord (fstWord (xs.foldl (fun acc it => clean2Step it acc (pairWord (unary n) (encodeCNFW cnf)))
            (pairWord (pairWord [false] le') (pairWord plen' prev')))) = [false] := by
        intro xs; induction xs with
        | nil => intro _ _ _; simp [fstWord_pairWord]
        | cons x xs' ihx =>
            intro le' plen' prev'; rw [List.foldl_cons]
            have hf : clean2Step x (pairWord (pairWord [false] le') (pairWord plen' prev'))
                (pairWord (unary n) (encodeCNFW cnf)) = pairWord (pairWord [false] [(stepClauseClean2 x).isEmpty])
                  (pairWord (true :: plen') (pairWord (stepClauseClean2 x) prev')) := by
              dsimp only [clean2Step]; have hf0 : (([false] : BWord) == [true]) = false := rfl
              simp [fstWord_pairWord, sndWord_pairWord, hf0]
            rw [hf]; exact ihx [(stepClauseClean2 x).isEmpty] _ _
      have hstep : clean2Step stW (pairWord (pairWord [ok] [le])
            (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)))
          (pairWord (unary n) (encodeCNFW cnf)) =
          pairWord (pairWord [ok && checkOneStepClean2 (unary n) (encodeCNFW cnf)
              (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse) stW]
            [(stepClauseClean2 stW).isEmpty]) (pairWord (unary (prev.length + 1))
              (pairWord (stepClauseClean2 stW) (encodePairList (prev.map encodeClauseW).reverse))) := by
        dsimp only [clean2Step]; simp only [fstWord_pairWord, sndWord_pairWord]; cases ok <;> rfl
      dsimp only [res] at hok hle; rw [List.foldl_cons, hstep] at hok hle
      cases hval : ok && checkOneStepClean2 (unary n) (encodeCNFW cnf)
          (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse) stW with
      | false => rw [hval, hfail] at hok; cases hok
      | true =>
          simp only [Bool.and_eq_true] at hval
          obtain ⟨st, hst_v, hst_enc⟩ := checkOneStepClean2_sound cnf prev stW hval.2
          have hst_cl : stepClauseClean2 stW = encodeClauseW st.clause := by
            rw [hst_enc]
            cases st <;> simp [encodeStepW, stepClauseClean2, DAGResStep.clause, fstWord_pairWord, sndWord_pairWord]
          cases rest with
          | nil =>
              simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, beq_iff_eq, List.singleton_inj] at hle
              have hnil : st.clause = [] := by
                have hce : (encodeClauseW st.clause).isEmpty = true := hst_cl ▸ hle
                cases hsc : st.clause with | nil => rfl | cons _ _ =>
                    rw [hsc] at hce; simp only [encodeClauseW, List.map_cons, encodePairList] at hce
                    have hp := congrArg List.length (List.isEmpty_iff.mp hce); rw [pairWord_length] at hp; simp at hp
              exact ⟨[st], by simp [hst_enc], by simp [dagStepsValid, hst_v], List.cons_ne_nil _ _, hnil⟩
          | cons stW2 rest2 =>
              have heq_prev : pairWord (stepClauseClean2 stW) (encodePairList (prev.map encodeClauseW).reverse) =
                  encodePairList ((prev ++ [st.clause]).map encodeClauseW).reverse := by
                rw [hst_cl, List.map_append, List.map_singleton, List.reverse_append,
                  List.reverse_singleton, List.singleton_append, encodePairList]
              have heq_len : prev.length + 1 = (prev ++ [st.clause]).length := by simp
              have hok_t : (ok && checkOneStepClean2 (unary n) (encodeCNFW cnf)
                  (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse) stW) = true := by simp [hval]
              rw [heq_prev, heq_len, hok_t] at hok hle
              obtain ⟨ss', hss'_enc, hss'_v, hne', hlast'⟩ :=
                ih (prev ++ [st.clause]) true ((stepClauseClean2 stW).isEmpty) (List.cons_ne_nil _ _) hok hle
              exact ⟨st :: ss', by simp [hst_enc, hss'_enc], by simp [dagStepsValid, hst_v, hss'_v],
                List.cons_ne_nil _ _, by simpa [List.getLast_cons hne'] using hlast'⟩

/-- Soundness of `checkRawStepsClean2`: returns an exact `DAGResProof cnf` whose encoded steps
equal `stepsW` verbatim. -/
theorem checkRawStepsClean2_sound {n : Nat} (cnf : CNF n) (stepsW : BWord)
    (h : checkRawStepsClean2 (unary n) (encodeCNFW cnf) stepsW = true) :
    ∃ D : DAGResProof cnf, stepsW = encodePairList (D.steps.map encodeStepW) ∧ D.size ≤ stepsW.length := by
  dsimp only [checkRawStepsClean2] at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hne_sw, hpl⟩, ⟨hok, hle⟩⟩
  rcases hd : decodePairList stepsW with _ | remWs
  · rw [hd] at hpl; simp at hpl
  · have henc := decodePairList_sound hd
    have hrem_ne : remWs ≠ [] := by
      rintro rfl; have h0 : encodePairList [] = [] := rfl; rw [h0] at henc; subst henc; simp at hne_sw
    rw [henc, pairListStateFoldl_encode] at hok hle
    have hu0 : [false] = unary ([] : List (Clause n)).length := rfl
    have hp0 : ([] : BWord) = encodePairList (List.map encodeClauseW ([] : List (Clause n))).reverse := rfl
    rw [hu0, hp0] at hok hle
    obtain ⟨ss, hss_enc, hss_v, hne_ss, hlast⟩ := clean2_fold_sound cnf remWs [] true false hrem_ne hok hle
    refine ⟨⟨ss, hss_v, hne_ss, hlast⟩, by rw [henc, hss_enc], ?_⟩
    dsimp only [DAGResProof.size]; have h1 : ss.length = remWs.length := by rw [hss_enc, List.length_map]
    rw [h1, henc]; exact length_le_encodePairList remWs

private theorem clean2_fold_complete {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (le : Bool),
      ss ≠ [] → dagStepsValid cnf prev ss = true → (∃ hne : ss ≠ [], (ss.getLast hne).clause = []) →
      (let res := (ss.map encodeStepW).foldl (fun acc stW => clean2Step stW acc (pairWord (unary n) (encodeCNFW cnf)))
        (pairWord (pairWord [true] [le])
          (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)));
       ((fstWord (fstWord res) == [true]) = true ∧ (sndWord (fstWord res) == [true]) = true)) := by
  intro ss; induction ss with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons st rest ih =>
      intro prev le _ hv ⟨hne', hlast⟩
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hstep_ok := checkOneStepClean2_complete cnf prev st hv.1
      have hcl_eq : stepClauseClean2 (encodeStepW st) = encodeClauseW st.clause := by
        cases st <;> simp [encodeStepW, stepClauseClean2, DAGResStep.clause, fstWord_pairWord, sndWord_pairWord]
      have hstep : clean2Step (encodeStepW st) (pairWord (pairWord [true] [le])
            (pairWord (unary prev.length) (encodePairList (prev.map encodeClauseW).reverse)))
          (pairWord (unary n) (encodeCNFW cnf)) =
          pairWord (pairWord [true] [(encodeClauseW st.clause).isEmpty])
            (pairWord (unary (prev ++ [st.clause]).length)
              (encodePairList ((prev ++ [st.clause]).map encodeClauseW).reverse)) := by
        dsimp only [clean2Step]
        simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and,
          hstep_ok, hcl_eq, List.length_append, List.length_singleton, List.map_append,
          List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append, encodePairList]; rfl
      simp only [List.map_cons, List.foldl_cons]; rw [hstep]
      cases rest with
      | nil =>
          have hc : st.clause = [] := by simpa using hlast
          have he_c : (encodeClauseW st.clause).isEmpty = true := by rw [hc]; rfl
          rw [he_c]; simp [fstWord_pairWord, sndWord_pairWord]
      | cons st2 rest2 =>
          exact ih (prev ++ [st.clause]) (encodeClauseW st.clause).isEmpty (List.cons_ne_nil _ _) hv.2
            ⟨List.cons_ne_nil _ _, by simpa [List.getLast_cons hne'] using hlast⟩

/-- Completeness of `checkRawStepsClean2`: every `DAGResProof cnf` encodes to an accepted word. -/
theorem checkRawStepsClean2_complete {n : Nat} (cnf : CNF n) (D : DAGResProof cnf) :
    checkRawStepsClean2 (unary n) (encodeCNFW cnf) (encodePairList (D.steps.map encodeStepW)) = true := by
  have hne : (encodePairList (D.steps.map encodeStepW)).isEmpty = false := by
    cases h : D.steps with
    | nil => exact absurd h D.nonempty
    | cons s ss =>
        rw [List.map_cons, encodePairList]
        cases hp : pairWord (encodeStepW s) (encodePairList (ss.map encodeStepW)) with
        | nil => have := congrArg List.length hp; rw [pairWord_length] at this; simp at this
        | cons _ _ => rfl
  have hfc := clean2_fold_complete cnf D.steps [] false D.nonempty D.valid ⟨D.nonempty, D.last_nil⟩
  dsimp only [checkRawStepsClean2]
  have hu0 : (unary ([] : List (Clause n)).length) = [false] := rfl
  have hp0 : encodePairList (List.map encodeClauseW ([] : List (Clause n))).reverse = [] := rfl
  rw [hu0, hp0] at hfc
  simp only [hne, Bool.not_false, decodePairList_encode, Option.isSome_some, Bool.true_and,
    pairListStateFoldl_encode, Bool.and_eq_true]
  exact hfc

/-- Combined Regular Resolution step checker verifying both step validity (`checkRawStepsClean2`)
and syntactic regularity (`checkStepsRegularOnlyW`). -/
def checkRegularStepsW (nW cnfW stepsW : BWord) : Bool :=
  checkRawStepsClean2 nW cnfW stepsW && checkStepsRegularOnlyW stepsW

/-- `checkRegularStepsW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRegularStepsW :
    CorePolyTimeFn (fun u => [checkRegularStepsW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))]) :=
  core_andW core_checkRawStepsClean2 (core_comp core_checkStepsRegularOnlyW (core_snd_of core_snd))

/-- Soundness of `checkRegularStepsW`: extracts an exact `RegularResProof cnf` of size `≤ stepsW.length`. -/
theorem checkRegularStepsW_sound {n : Nat} (cnf : CNF n) (stepsW : BWord)
    (h : checkRegularStepsW (unary n) (encodeCNFW cnf) stepsW = true) :
    ∃ π : RegularResProof cnf, π.size ≤ stepsW.length ∧ stepsW = encodePairList (π.steps.map encodeStepW) := by
  simp only [checkRegularStepsW, Bool.and_eq_true] at h
  obtain ⟨D, henc, hsz⟩ := checkRawStepsClean2_sound cnf stepsW h.1
  have hreg : dagStepsRegular [] D.steps = true := by
    apply checkStepsRegularOnlyW_sound D.steps D.nonempty; rw [← henc]; exact h.2
  exact ⟨{ toDAGResProof := D, regular := hreg }, hsz, henc⟩

/-- Completeness of `checkRegularStepsW`: every `RegularResProof cnf` encodes to an accepted word. -/
theorem checkRegularStepsW_complete {n : Nat} (cnf : CNF n) (π : RegularResProof cnf) :
    checkRegularStepsW (unary n) (encodeCNFW cnf) (encodePairList (π.steps.map encodeStepW)) = true := by
  simp only [checkRegularStepsW, Bool.and_eq_true]
  exact ⟨checkRawStepsClean2_complete cnf (regularRes_to_dagRes π), checkStepsRegularOnlyW_complete π⟩

end BitmaskAndRegularity

/-! ### Section 2C: Truth-Table `RegularRes` Completeness, Clocked Verifier, & `p`-Simulation -/

section Verifiers

private def dpllExhaustiveAux {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    ∀ (rem : Nat), rem ≤ n → ∀ (ρ : PartialAssign n),
      (∀ i : Fin n, (i.val < n - rem → ∃ b, ρ i = some b) ∧ (n - rem ≤ i.val → ρ i = none)) →
      { d : DPLLTree n // d.isValid cnf ρ = true }
  | 0, _, ρ, hinv =>
      let a : Assignment n := fun i => (ρ i).getD false
      have ha_eq : ∀ i : Fin n, ρ i = some (a i) := fun i => by obtain ⟨b, hb⟩ := (hinv i).1 (by omega); simp [a, hb]
      match hf : cnf.find? (fun c => !c.eval a) with
      | some c =>
          ⟨.falsified c, by
            have hmem : c ∈ cnf := List.mem_of_find?_eq_some hf
            have hev_neg : (!c.eval a) = true := List.find?_some (p := fun c : Clause n => !c.eval a) hf
            have hev : c.eval a = false := Bool.eq_false_iff.mpr fun ht => by simp [ht] at hev_neg
            simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
              PigeonholeTreeResolution.Clause.falsifiedBy, List.all_eq_true,
              PigeonholeTreeResolution.Lit.falsifiedBy, beq_iff_eq]
            refine ⟨hmem, fun l hl => ?_⟩
            have hl_f : l.eval a = false := by
              cases hle : l.eval a with
              | false => rfl
              | true =>
                  have := (PigeonholeTreeResolution.Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩
                  rw [this] at hev; cases hev
            have ha_l : a l.var = !l.sign := by
              dsimp only [PigeonholeTreeResolution.Lit.eval] at hl_f
              cases hs : l.sign <;> cases hav : a l.var <;> simp_all
            rw [← ha_l]; exact ha_eq l.var⟩
      | none =>
          False.elim (by
            have hall := List.find?_eq_none.mp hf
            have hsat : cnf.eval a = true := List.all_eq_true.mpr fun c hc => by
              have hc' := hall c hc; cases hce : c.eval a <;> simp_all
            have hu := hunsat a; rw [hsat] at hu; cases hu)
  | r + 1, hr, ρ, hinv =>
      let v : Fin n := ⟨n - (r + 1), by omega⟩
      have hv_none : ρ v = none := (hinv v).2 (by dsimp only [v]; omega)
      have hset_inv : ∀ (b : Bool) (i : Fin n),
          (i.val < n - r → ∃ b', assignSet ρ v b i = some b') ∧
          (n - r ≤ i.val → assignSet ρ v b i = none) := fun b i => by
        constructor
        · intro hi; by_cases hiv : i = v
          · subst hiv; exact ⟨b, by simp⟩
          · rw [PigeonholeTreeResolution.assignSet_ne ρ hiv]
            have hlt : i.val < n - (r + 1) := by have hne : i.val ≠ n - (r + 1) := fun h => hiv (Fin.ext h); omega
            exact (hinv i).1 hlt
        · intro hi; have hiv : i ≠ v := fun h => by subst h; dsimp only [v] at hi; omega
          rw [PigeonholeTreeResolution.assignSet_ne ρ hiv]; exact (hinv i).2 (by omega)
      let tF := dpllExhaustiveAux cnf hunsat r (by omega) (assignSet ρ v false) (hset_inv false)
      let tT := dpllExhaustiveAux cnf hunsat r (by omega) (assignSet ρ v true) (hset_inv true)
      ⟨.branch v tF.1 tT.1, by
        simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]; exact ⟨⟨hv_none, tF.2⟩, tT.2⟩⟩

/-- Choice-free exhaustive truth-table `DPLLRefutation` for any unsatisfiable `CNF n`. -/
def dpllTruthTable {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) : DPLLRefutation cnf :=
  let t := dpllExhaustiveAux cnf hunsat n (Nat.le_refl n) (emptyAssign n) fun i =>
    ⟨fun h => False.elim (by omega), fun _ => rfl⟩
  { tree := t.1, valid := t.2 }

/-- Choice-free exhaustive truth-table `RegularResProof` for any unsatisfiable `CNF n`. -/
def regularResTruthTable {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) : RegularResProof cnf :=
  searchROBPToRegularRes (dpllToSearchROBP (dpllTruthTable cnf hunsat))

private theorem regEncodeCanonical_inj {n : Nat} (cnf : CNF n) {nW cnfW : BWord}
    (hchk : checkRawCNFW nW cnfW = true)
    (heq : encodeCanonicalFormulaW nW cnfW = encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) :
    nW = unary n ∧ cnfW = encodeCNFW cnf := by
  have hlit : ∀ {a b : Lit n},
      PigeonholeTreeResolution.Lit.toFormula a = PigeonholeTreeResolution.Lit.toFormula b → a = b := by
    intro a b h; cases a with | mk va sa => cases b with | mk vb sb =>
      cases sa <;> cases sb <;> simp [PigeonholeTreeResolution.Lit.toFormula] at h <;> subst h <;> rfl
  have hcl : ∀ {c₁ c₂ : Clause n},
      PigeonholeTreeResolution.Clause.toFormula c₁ = PigeonholeTreeResolution.Clause.toFormula c₂ → c₁ = c₂ := by
    intro c₁; induction c₁ with
    | nil => intro c₂ h; cases c₂ with | nil => rfl | cons _ _ =>
        simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
    | cons l₁ r₁ ih => intro c₂ h; cases c₂ with
      | nil => simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
      | cons l₂ r₂ =>
          simp only [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
          injection h with hneg; injection hneg with hl hrest; injection hl with hl'; injection hrest with hrest'
          rw [hlit hl', ih hrest']
  have hcnf : ∀ {cs₁ cs₂ : CNF n},
      PigeonholeTreeResolution.CNF.toFormula cs₁ = PigeonholeTreeResolution.CNF.toFormula cs₂ → cs₁ = cs₂ := by
    intro cs₁; induction cs₁ with
    | nil => intro cs₂ h; cases cs₂ with | nil => rfl | cons _ _ => simp [PigeonholeTreeResolution.CNF.toFormula] at h
    | cons a₁ r₁ ih => intro cs₂ h; cases cs₂ with
      | nil => simp [PigeonholeTreeResolution.CNF.toFormula] at h
      | cons a₂ r₂ =>
          simp only [PigeonholeTreeResolution.CNF.toFormula] at h; injection h with hc hr; rw [hcl hc, ih hr]
  obtain ⟨n', cnf', rfl, rfl⟩ := checkRawCNFW_iff.mp hchk; rw [encodeCanonicalFormulaW_eq] at heq
  have hinj := SATCertificate.encodeFormula_injective heq; injection hinj with hn_eq hf_heq
  subst hn_eq; rw [hcnf (eq_of_heq hf_heq)]; exact ⟨rfl, rfl⟩

/-- Computable `CorePolyTimeFn` verifier for Regular Resolution (`checkRegularProofWord`):
on `[false]`-tagged proofs, checks canonical CNF consistency and `checkRegularStepsW`; on
other tags (non-canonical formulas), delegates to `checkDAGProofWord`, which rejects non-`[false]`
tags on every canonical CNF word (`isCanonicalCNFWord x = true`) and verifies Tseitin + DAG
Resolution on non-canonical formulas. -/
def checkRegularProofWord (x pf : BWord) : Bool :=
  let tag := fstWord pf; let rest := sndWord pf
  if tag == [false] then
    let nW := fstWord rest; let r1 := sndWord rest; let cnfW := fstWord r1; let stepsW := sndWord r1
    checkRawCNFW nW cnfW && (x == encodeCanonicalFormulaW nW cnfW) && checkRegularStepsW nW cnfW stepsW
  else checkDAGProofWord x pf

/-- `checkRegularProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkRegularProofWord :
    CorePolyTimeFn (fun u => [checkRegularProofWord (fstWord u) (sndWord u)]) := by
  let p_x := core_fst; let p_pf := core_snd; let p_tag := core_fst_of p_pf; let p_rest := core_snd_of p_pf
  let p_n := core_fst_of p_rest; let p_r1 := core_snd_of p_rest
  let p_cnf := core_fst_of p_r1; let p_steps := core_snd_of p_r1
  let hraw := core_comp core_checkRawCNFW (core_pair p_n p_cnf)
  let henc := core_eq p_x (core_comp core_encodeCanonicalFormulaW (core_pair p_n p_cnf))
  let hreg := core_comp core_checkRegularStepsW (core_pair p_n (core_pair p_cnf p_steps))
  let hbranchC := core_andW (core_andW hraw henc) hreg
  exact (core_ite (core_eq p_tag (core_const [false])) hbranchC core_checkDAGProofWord).of_eq fun u => by
    dsimp only [checkRegularProofWord, hbranchC, hraw, henc, hreg, p_x, p_pf, p_tag, p_rest, p_n, p_r1, p_cnf, p_steps]
    simp only [fstWord_pairWord, sndWord_pairWord]; cases (fstWord (sndWord u) == [false]) <;> simp [Bool.and_assoc]

private theorem checkRegularProofWord_sound {x pf : BWord} (h : checkRegularProofWord x pf = true) :
    unSatWord x = true := by
  dsimp only [checkRegularProofWord] at h; split_ifs at h with htag
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hraw, hx⟩, hreg⟩
    obtain ⟨n, cnf, hnW, hcnfW⟩ := checkRawCNFW_iff.mp hraw
    rw [hnW, hcnfW] at hx hreg; rw [encodeCanonicalFormulaW_eq] at hx; rw [hx]
    obtain ⟨π, _, _⟩ := checkRegularStepsW_sound cnf _ hreg; exact regularRes_sound_unSatWord π
  · dsimp only [checkDAGProofWord] at h
    by_cases hcan : isCanonicalCNFWord x = true
    · simp only [hcan, ↓reduceIte, Bool.and_eq_true] at h; exact False.elim (htag h.1.1.1)
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      exact checkTseitinRecsW_sound x _ _ _ h.2

private theorem checkRegularProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkRegularProofWord x pf = true := by
  rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
  · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx; cases hx
  · have hxeq : x = encodeFormula φ := SATCertificate.decodeFormula_sound hdec; subst hxeq
    by_cases hcan : isCanonicalCNFWord (encodeFormula φ) = true
    · obtain ⟨cnf, rfl⟩ := isCanonicalCNFWord_sound hcan
      have hsat_f : FiniteSearch.sat cnf.toFormula = false := by
        have hx' := hx; rw [OptimalProofSystems.unSatWord_encodeFormula] at hx'
        cases h : FiniteSearch.sat cnf.toFormula <;> simp_all
      have hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable cnf := fun α => Bool.eq_false_iff.mpr fun hα => by
        have hs : FiniteSearch.sat cnf.toFormula = true :=
          (FiniteSearch.sat_iff_satisfiable _).mpr ⟨α, (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).trans hα⟩
        rw [hs] at hsat_f; cases hsat_f
      let π := regularResTruthTable cnf hunsat
      refine ⟨pairWord [false] (pairWord (unary n)
        (pairWord (encodeCNFW cnf) (encodePairList (π.steps.map encodeStepW)))), ?_⟩
      dsimp only [checkRegularProofWord]
      simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
        (encodeCanonicalFormulaW_eq cnf).symm⟩, checkRegularStepsW_complete cnf π⟩
    · obtain ⟨pf, hpf⟩ := dagResVerifier.complete (encodeFormula φ) (OptimalProofSystems.unSatWord_imp_coSatWord hx)
      have hchk : checkDAGProofWord (encodeFormula φ) pf = true :=
        (dagResVerifier_accepts_formula_iff φ pf).mp ((ClockedVerifierFor.accepts_eq_true_iff _ _ _).mpr hpf)
      have hdag_u := hchk; dsimp only [checkDAGProofWord] at hdag_u
      simp only [hcan, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hdag_u
      have htag_ne : (fstWord pf == [false]) = false := by rw [hdag_u.1]; rfl
      refine ⟨pf, ?_⟩; dsimp only [checkRegularProofWord]; rw [htag_ne]; exact hchk

private theorem core_packCheckRegularProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with | none => false | some p => checkRegularProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkRegularProofWord (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with | none => simp | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Clocked Cook–Reckhow system (`CookReckhowSystem`) for Regular Resolution. -/
noncomputable def regularResSystem : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckRegularProofWord
  { prog := hP.choose, c := hP.choose_spec.choose, k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; rw [hev] at hacc
      exact checkRegularProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkRegularProofWord_complete hx
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; dsimp only at hev; rw [hpf] at hev; exact ⟨pf, hev⟩ }

private theorem regularResSystem_accepts_iff (x pf : BWord) :
    regularResSystem.accepts x pf = true ↔ checkRegularProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]; dsimp only [regularResSystem]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckRegularProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev; rw [unpackPairProof_pairProof] at hev; rw [hev, Option.some.injEq]

/-- Clocked Cook–Reckhow verifier (`CookReckhowVerifier`) for Regular Resolution. -/
noncomputable def regularResVerifier : CookReckhowVerifier := systemToVerifier regularResSystem

/-- Exact acceptance characterization of `regularResVerifier` on encoded formulas. -/
theorem regularResVerifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    regularResVerifier.accepts (encodeFormula φ) pf = true ↔ checkRegularProofWord (encodeFormula φ) pf = true := by
  rw [regularResVerifier, OptimalProofSystems.systemToVerifier_accepts, SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]; exact regularResSystem_accepts_iff (encodeFormula φ) pf

/-- Soundness of `regularResVerifier` on canonical CNF encodings: every accepting proof word `pf`
yields a certified `RegularResProof cnf` of size at most `pf.length` (no Tseitin bypass possible on
canonical CNF words). -/
theorem regularResVerifier_accepts_cnf_sound {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : regularResVerifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : RegularResProof cnf, π.size ≤ pf.length := by
  rw [regularResVerifier_accepts_formula_iff] at h; dsimp only [checkRegularProofWord] at h; split_ifs at h with htag
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨hraw, hx⟩, hreg⟩
    obtain ⟨hnW, hcnfW⟩ := regEncodeCanonical_inj cnf hraw hx.symm; rw [hnW, hcnfW] at hreg
    obtain ⟨π, hsz, _⟩ := checkRegularStepsW_sound cnf _ hreg
    exact ⟨π, le_trans hsz (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _)))⟩
  · dsimp only [checkDAGProofWord] at h
    simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, Bool.and_eq_true] at h
    exact False.elim (htag h.1.1.1)

/-- Completeness of `regularResVerifier` on canonical CNF encodings: any `RegularResProof cnf`
yields an accepting proof word of linear bit-length in `encodePairList (π.steps.map encodeStepW)`,
`encodeCNFW cnf`, and `n`. -/
theorem regularResVerifier_complete_cnf {n : Nat} (cnf : CNF n) (π : RegularResProof cnf) :
    ∃ pf : BWord,
      pf.length ≤ 8 * (encodePairList (π.steps.map encodeStepW)).length + 8 * (encodeCNFW cnf).length + 4 * n + 32 ∧
      regularResVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  let stepsW := encodePairList (π.steps.map encodeStepW)
  let pf := pairWord [false] (pairWord (unary n) (pairWord (encodeCNFW cnf) stepsW))
  refine ⟨pf, ?_, ?_⟩
  · dsimp only [pf, stepsW]; simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]; omega
  · rw [regularResVerifier_accepts_formula_iff]; dsimp only [checkRegularProofWord, pf]
    simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩, (encodeCanonicalFormulaW_eq cnf).symm⟩,
      checkRegularStepsW_complete cnf π⟩

/-- Standard Cook–Reckhow `p`-simulation in the forward direction: general DAG Resolution
(`dagResVerifier`) `p`-simulates `regularResVerifier` via `pairSnd`. -/
theorem dagRes_pSimulates_regularRes : OptimalProofSystems.pSimulates dagResVerifier regularResVerifier := by
  refine ⟨pairSnd, (corePolyTimeFn_iff_polyTimeBlockMap pairSnd).mp core_pairSnd, fun x pf hacc => ?_⟩
  rw [pairSnd_pairProof]; rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
  · simp [dagResVerifier, OptimalProofSystems.systemToVerifier_accepts, hdec]
  · have hxeq : x = encodeFormula φ := SATCertificate.decodeFormula_sound hdec; subst hxeq
    rw [regularResVerifier_accepts_formula_iff] at hacc; rw [dagResVerifier_accepts_formula_iff]
    dsimp only [checkRegularProofWord] at hacc; split_ifs at hacc with htag
    · simp only [Bool.and_eq_true, beq_iff_eq] at hacc; rcases hacc with ⟨⟨hraw, hx⟩, hreg⟩
      obtain ⟨n', cnf', hnW, hcnfW⟩ := checkRawCNFW_iff.mp hraw
      have hcan : isCanonicalCNFWord (encodeFormula φ) = true := by
        rw [hx, hnW, hcnfW, encodeCanonicalFormulaW_eq]; exact isCanonicalCNFWord_encodeCanonical cnf'
      dsimp only [checkDAGProofWord]; simp only [hcan, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨beq_iff_eq.mp htag, hraw⟩, hx⟩, ?_⟩; rw [hnW, hcnfW] at hreg ⊢
      obtain ⟨D, henc, _⟩ := checkRawStepsClean2_sound cnf' _ (by
        simp only [checkRegularStepsW, Bool.and_eq_true] at hreg; exact hreg.1)
      rw [henc]; exact checkDAGStepsRawClean_complete cnf' D
    · exact hacc

end Verifiers

/-! ## Section 3: Effective Simulation `EffSimVia regularResVerifier dagResVerifier bussYolcuTransformW` -/

section EffectiveSimulation

private theorem core_takeConst (k : Nat) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (f u).take k) := by
  induction k generalizing f with
  | zero => exact (core_const []).of_eq fun _ => by simp
  | succ k ih =>
      exact (core_ite (core_isNil_of hf) (core_const [])
        (core_append (core_headBit_of hf) (ih (core_tailW_of hf)))).of_eq fun u => by cases f u <;> simp

private theorem core_dropConst (k : Nat) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (f u).drop k) := by
  induction k generalizing f with
  | zero => exact hf.of_eq fun _ => by simp
  | succ k ih => exact (ih (core_tailW_of hf)).of_eq fun u => by cases f u <;> simp

private theorem take_eq_iff_prefix {p w : BWord} :
    (w.take p.length == p) = true ↔ ∃ suf : BWord, w = p ++ suf := by
  rw [beq_iff_eq]; constructor
  · intro h; refine ⟨w.drop p.length, ?_⟩
    calc w = w.take p.length ++ w.drop p.length := (List.take_append_drop _ _).symm
      _ = p ++ w.drop p.length := by rw [h]
  · rintro ⟨suf, rfl⟩; rw [List.take_left]

private theorem drop_len_of_take_eq {p w : BWord} (h : (w.take p.length == p) = true) :
    (w.drop p.length).length + p.length ≤ w.length := by
  obtain ⟨suf, rfl⟩ := take_eq_iff_prefix.mp h; rw [List.drop_left, List.length_append, Nat.add_comm]

private def canonExtractStep (acc : BWord) : BWord :=
  let sr := fstWord acc; let st := fstWord sr; let rem := sndWord sr; let d1 := sndWord acc
  let us := fstWord d1; let nU := fstWord us; let sgn := sndWord us; let d2 := sndWord d1
  let cv := fstWord d2; let d3 := sndWord d2; let cls := fstWord d3; let rcls := sndWord d3
  let mk (st' rem' nU' sgn' cv' cls' rcls' : BWord) :=
    pairWord (pairWord st' rem') (pairWord (pairWord nU' sgn') (pairWord cv' (pairWord cls' rcls')))
  if rem.isEmpty then acc
  else if st == unary 0 then
    if rem.headD false then mk (unary 0) rem.tail (true :: nU) sgn cv cls rcls
    else mk (unary 1) rem.tail nU sgn cv cls rcls
  else if st == unary 1 then
    if rem == [false, true, false, false] then mk (unary 4) [] nU sgn cv cls rcls
    else if rem.take 2 == [true, false] then mk (unary 2) (rem.drop 2) nU sgn cv [] rcls
    else mk (unary 5) [] nU sgn cv cls rcls
  else if st == unary 2 then
    if rem.take 2 == [false, false] then mk (unary 1) (rem.drop 2) nU sgn cv [] (pairWord cls rcls)
    else if rem.take 9 == [false, true, true, false, false, true, true, true, true] then
      mk (unary 3) (rem.drop 9) nU [true] [false] cls rcls
    else if rem.take 11 == [false, true, true, false, false, true, false, true, true, true, true] then
      mk (unary 3) (rem.drop 11) nU [false] [false] cls rcls
    else mk (unary 5) [] nU sgn cv cls rcls
  else if st == unary 3 then
    if rem.headD false then mk (unary 3) rem.tail nU sgn (true :: cv) cls rcls
    else if rem.take 3 == [false, false, true] then
      mk (unary 2) (rem.drop 3) nU sgn [] (pairWord (pairWord sgn cv) cls) rcls
    else mk (unary 5) [] nU sgn cv cls rcls
  else mk (unary 5) [] nU sgn cv cls rcls

/-- Extract `(unary n, encodeCNFW cnf)` from canonical `encodeFormula cnf.toFormula` in linear
time (`CorePolyTimeFn`). -/
def canonExtractCNFW (x : BWord) : BWord :=
  let init := pairWord (pairWord (unary 0) x) (pairWord (pairWord [false] []) (pairWord [] (pairWord [] [])))
  let res := x.foldl (fun acc _ => canonExtractStep acc) init
  let d1 := sndWord res; let nU := fstWord (fstWord d1); let rcls := sndWord (sndWord (sndWord d1))
  let cnfW := pairListMapW (fun c _ => pairListReverseW c) (pairListReverseW rcls) []; pairWord nU cnfW

private theorem core_canonExtractStep : CorePolyTimeFn (fun p => canonExtractStep (fstWord (sndWord p))) := by
  let p_acc := core_fst_of core_snd; let p_sr := core_fst_of p_acc; let p_st := core_fst_of p_sr
  let p_rem := core_snd_of p_sr; let p_d1 := core_snd_of p_acc; let p_us := core_fst_of p_d1
  let p_nU := core_fst_of p_us; let p_sgn := core_snd_of p_us; let p_d2 := core_snd_of p_d1
  let p_cv := core_fst_of p_d2; let p_d3 := core_snd_of p_d2
  let p_cls := core_fst_of p_d3; let p_rcls := core_snd_of p_d3
  let mk {a b c d e f g : BWord → BWord} (ha : CorePolyTimeFn a) (hb : CorePolyTimeFn b)
      (hc : CorePolyTimeFn c) (hd : CorePolyTimeFn d) (he : CorePolyTimeFn e)
      (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :=
    core_pair (core_pair ha hb) (core_pair (core_pair hc hd) (core_pair he (core_pair hf hg)))
  let p_fail := mk (core_const (unary 5)) (core_const []) p_nU p_sgn p_cv p_cls p_rcls
  let p_s0 := core_ite (core_headBit_of p_rem)
    (mk (core_const (unary 0)) (core_tailW_of p_rem) (core_consBit_of p_nU true) p_sgn p_cv p_cls p_rcls)
    (mk (core_const (unary 1)) (core_tailW_of p_rem) p_nU p_sgn p_cv p_cls p_rcls)
  let p_s1 := core_ite (core_eq p_rem (core_const [false, true, false, false]))
    (mk (core_const (unary 4)) (core_const []) p_nU p_sgn p_cv p_cls p_rcls)
    (core_ite (core_eq (core_takeConst 2 p_rem) (core_const [true, false]))
      (mk (core_const (unary 2)) (core_dropConst 2 p_rem) p_nU p_sgn p_cv (core_const []) p_rcls) p_fail)
  let p_s2 := core_ite (core_eq (core_takeConst 2 p_rem) (core_const [false, false]))
    (mk (core_const (unary 1)) (core_dropConst 2 p_rem) p_nU p_sgn p_cv (core_const []) (core_pair p_cls p_rcls))
    (core_ite (core_eq (core_takeConst 9 p_rem) (core_const [false, true, true, false, false, true, true, true, true]))
      (mk (core_const (unary 3)) (core_dropConst 9 p_rem) p_nU (core_const [true]) (core_const [false]) p_cls p_rcls)
      (core_ite (core_eq (core_takeConst 11 p_rem)
          (core_const [false, true, true, false, false, true, false, true, true, true, true]))
        (mk (core_const (unary 3)) (core_dropConst 11 p_rem) p_nU
          (core_const [false]) (core_const [false]) p_cls p_rcls)
        p_fail))
  let p_s3 := core_ite (core_headBit_of p_rem)
    (mk (core_const (unary 3)) (core_tailW_of p_rem) p_nU p_sgn (core_consBit_of p_cv true) p_cls p_rcls)
    (core_ite (core_eq (core_takeConst 3 p_rem) (core_const [false, false, true]))
      (mk (core_const (unary 2)) (core_dropConst 3 p_rem) p_nU p_sgn (core_const [])
        (core_pair (core_pair p_sgn p_cv) p_cls) p_rcls) p_fail)
  refine (core_ite (core_isNil_of p_rem) p_acc
    (core_ite (core_eq p_st (core_const (unary 0))) p_s0
      (core_ite (core_eq p_st (core_const (unary 1))) p_s1
        (core_ite (core_eq p_st (core_const (unary 2))) p_s2
          (core_ite (core_eq p_st (core_const (unary 3))) p_s3 p_fail))))).of_eq fun p => ?_
  dsimp only [canonExtractStep, mk, p_fail, p_s0, p_s1, p_s2, p_s3]
  cases sndWord (fstWord (fstWord (sndWord p))) with
  | nil => simp
  | cons hd _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 0 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 1 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 2 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 3 <;>
      cases hd <;> simp

/-- `canonExtractCNFW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_canonExtractCNFW : CorePolyTimeFn canonExtractCNFW := by
  let p_init := core_pair (core_pair (core_const (unary 0)) core_id)
    (core_pair (core_pair (core_const [false]) (core_const []))
      (core_pair (core_const []) (core_pair (core_const []) (core_const []))))
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => canonExtractStep acc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_canonExtractStep
  have hfold := core_loopBits_bounded core_id p_init hstep
    (fun x acc => ∃ st rem nU sgn cv cls rcls,
      acc = pairWord (pairWord st rem) (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls rcls))) ∧
      st.length ≤ 6 ∧ sgn.length ≤ 1 ∧
      20 * rem.length + 4 * nU.length + 12 * cv.length + 3 * cls.length + rcls.length ≤ 20 * x.length + 16)
    100 1 (fun x => ⟨unary 0, x, [false], [], [], [], [], rfl, by simp [unary_length], by simp, by simp⟩)
    (fun x _ acc ⟨st, rem, nU, sgn, cv, cls, rcls, ha, hst, hsgn, hpot⟩ => by
      subst ha
      have hbd : (pairWord (pairWord st rem)
          (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls rcls)))).length ≤ 100 * (x.length + 1) ^ 1 := by
        simp only [pairWord_length, Nat.pow_one]; omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, canonExtractStep]; simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with he hs0 hhd0 hs1 he1 hp1 hs2 hp2a hp2b hp2c hs3 hhd3 hp3
      · exact ⟨st, rem, nU, sgn, cv, cls, rcls, rfl, hst, hsgn, hpot⟩
      · cases rem with | nil => simp at he | cons _ tl =>
          exact ⟨unary 0, tl, true :: nU, sgn, cv, cls, rcls, rfl,
            by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · cases rem with | nil => simp at he | cons _ tl =>
          exact ⟨unary 1, tl, nU, sgn, cv, cls, rcls, rfl, by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · exact ⟨unary 4, [], nU, sgn, cv, cls, rcls, rfl, by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · have hd := drop_len_of_take_eq (p := [true, false]) hp1
        exact ⟨unary 2, rem.drop 2, nU, sgn, cv, [], rcls, rfl,
          by simp [unary_length], hsgn, by simp at hd hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, sgn, cv, cls, rcls, rfl, by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · have hd := drop_len_of_take_eq (p := [false, false]) hp2a
        exact ⟨unary 1, rem.drop 2, nU, sgn, cv, [], pairWord cls rcls, rfl,
          by simp [unary_length], hsgn, by simp [pairWord_length] at hd hpot ⊢; omega⟩
      · have hd := drop_len_of_take_eq (p := [false, true, true, false, false, true, true, true, true]) hp2b
        exact ⟨unary 3, rem.drop 9, nU, [true], [false], cls, rcls, rfl,
          by simp [unary_length], by simp, by simp at hd hpot ⊢; omega⟩
      · have hd := drop_len_of_take_eq
          (p := [false, true, true, false, false, true, false, true, true, true, true]) hp2c
        exact ⟨unary 3, rem.drop 11, nU, [false], [false], cls, rcls, rfl,
          by simp [unary_length], by simp, by simp at hd hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, sgn, cv, cls, rcls, rfl, by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · cases rem with | nil => simp at he | cons _ tl =>
          exact ⟨unary 3, tl, nU, sgn, true :: cv, cls, rcls, rfl,
            by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · have hd := drop_len_of_take_eq (p := [false, false, true]) hp3
        exact ⟨unary 2, rem.drop 3, nU, sgn, [], pairWord (pairWord sgn cv) cls, rcls, rfl,
          by simp [unary_length], hsgn, by simp [pairWord_length] at hd hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, sgn, cv, cls, rcls, rfl, by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, sgn, cv, cls, rcls, rfl, by simp [unary_length], hsgn, by simp at hpot ⊢; omega⟩)
  let p_d1 := core_snd_of hfold; let p_nU := core_fst_of (core_fst_of p_d1)
  let p_rcls := core_snd_of (core_snd_of (core_snd_of p_d1))
  have hrev := BinarySATToCanonicalCNF.core_pairListReverseW_of p_rcls
  have hmap := core_pairListMapW_of hrev (BinarySATToCanonicalCNF.core_pairListReverseW_of core_fst) 1 0 0
    fun _ item => by simpa using BinarySATToCanonicalCNF.pairListReverseW_length_le item
  exact (core_pair p_nU hmap).of_eq fun _ => rfl

private theorem canonExtractStep_stay (st nU sgn cv cls rcls : BWord) :
    canonExtractStep (pairWord (pairWord st []) (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls rcls)))) =
    pairWord (pairWord st []) (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls rcls))) := by
  dsimp only [canonExtractStep]; simp [fstWord_pairWord, sndWord_pairWord]

private theorem canonExtractStep_foldl_stay (bits st nU sgn cv cls rcls : BWord) :
    bits.foldl (fun acc _ => canonExtractStep acc)
      (pairWord (pairWord st []) (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls rcls)))) =
    pairWord (pairWord st []) (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls rcls))) := by
  induction bits with | nil => rfl | cons _ bs ih => rw [List.foldl_cons, canonExtractStep_stay, ih]

private theorem canonExtract_varBits (suf nU sgn cls rcls : BWord) :
    ∀ (v cur : Nat) (bits : BWord), (unary v ++ [false, true] ++ suf).length ≤ bits.length →
      bits.foldl (fun acc _ => canonExtractStep acc) (pairWord (pairWord (unary 3) (unary v ++ [false, true] ++ suf))
        (pairWord (pairWord nU sgn) (pairWord (unary cur) (pairWord cls rcls)))) =
      (bits.drop (v + 1)).foldl (fun acc _ => canonExtractStep acc) (pairWord (pairWord (unary 2) suf)
        (pairWord (pairWord nU sgn)
          (pairWord [] (pairWord (pairWord (pairWord sgn (unary (cur + v))) cls) rcls)))) := by
  intro v; induction v with
  | zero =>
      intro cur bits hlen; cases bits with | nil => simp at hlen | cons _ bs =>
        have hs : canonExtractStep (pairWord (pairWord (unary 3) (unary 0 ++ [false, true] ++ suf))
            (pairWord (pairWord nU sgn) (pairWord (unary cur) (pairWord cls rcls)))) =
            pairWord (pairWord (unary 2) suf) (pairWord (pairWord nU sgn) (pairWord []
              (pairWord (pairWord (pairWord sgn (unary cur)) cls) rcls))) := by
          dsimp only [canonExtractStep, unary]; simp [fstWord_pairWord, sndWord_pairWord]
        rw [List.foldl_cons, hs]; rfl
  | succ v ih =>
      intro cur bits hlen; cases bits with | nil => simp at hlen | cons _ bs =>
        have hs' : canonExtractStep (pairWord (pairWord (unary 3) (unary (v + 1) ++ [false, true] ++ suf))
            (pairWord (pairWord nU sgn) (pairWord (unary cur) (pairWord cls rcls)))) =
            pairWord (pairWord (unary 3) (unary v ++ [false, true] ++ suf))
              (pairWord (pairWord nU sgn) (pairWord (unary (cur + 1)) (pairWord cls rcls))) := by
          dsimp only [canonExtractStep, unary]; simp [fstWord_pairWord, sndWord_pairWord, List.replicate_succ]
        rw [List.foldl_cons, hs']
        have hlen' : (unary v ++ [false, true] ++ suf).length ≤ bs.length := by
          simp only [unary_length, List.length_append, List.length_cons] at hlen ⊢; omega
        simpa [Nat.add_assoc, Nat.add_comm 1 v] using ih (cur + 1) bs hlen'

private theorem canonExtract_clause {n : Nat} (nU : BWord) :
    ∀ (c : Clause n) (suf sgn cv : BWord) (accL : List BWord) (rcls bits : BWord),
      (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++ suf).length ≤ bits.length →
      ∃ remBits sgn' cv' : BWord, remBits.length ≥ suf.length ∧
        bits.foldl (fun acc _ => canonExtractStep acc)
          (pairWord (pairWord (unary 2) (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++ suf))
            (pairWord (pairWord nU sgn) (pairWord cv (pairWord (encodePairList accL) rcls)))) =
        remBits.foldl (fun acc _ => canonExtractStep acc)
          (pairWord (pairWord (unary 1) suf) (pairWord (pairWord nU sgn')
            (pairWord cv' (pairWord [] (pairWord (encodePairList ((c.map encodeLitW).reverse ++ accL)) rcls))))) := by
  intro c; induction c with
  | nil =>
      intro suf sgn cv accL rcls bits hlen; cases bits with
      | nil => simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hs : canonExtractStep (pairWord (pairWord (unary 2)
              (encodeBody (PigeonholeTreeResolution.Clause.toFormula ([] : Clause n)) ++ suf))
              (pairWord (pairWord nU sgn) (pairWord cv (pairWord (encodePairList accL) rcls)))) =
              pairWord (pairWord (unary 1) suf)
                (pairWord (pairWord nU sgn) (pairWord cv (pairWord [] (pairWord (encodePairList accL) rcls)))) := by
            dsimp only [canonExtractStep]; have h0 : (unary 2 == unary 0) = false := by decide
            have h1 : (unary 2 == unary 1) = false := by decide
            simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody, fstWord_pairWord, sndWord_pairWord, h0, h1]
          refine ⟨bs, sgn, cv, ?_, ?_⟩
          · simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody] at hlen; omega
          · rw [List.foldl_cons, hs]; simp
  | cons l ls ih =>
      intro suf sgn cv accL rcls bits hlen; cases bits with
      | nil => simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula, encodeBody] at hlen
      | cons _ bs =>
          let suf' := encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf
          have hstep9 : canonExtractStep (pairWord (pairWord (unary 2)
              (encodeBody (PigeonholeTreeResolution.Clause.toFormula (l :: ls)) ++ suf))
              (pairWord (pairWord nU sgn) (pairWord cv (pairWord (encodePairList accL) rcls)))) =
              pairWord (pairWord (unary 3) (unary l.var.val ++ [false, true] ++ suf'))
                (pairWord (pairWord nU [l.sign]) (pairWord (unary 0) (pairWord (encodePairList accL) rcls))) := by
            dsimp only [canonExtractStep, suf']
            cases hsgn : l.sign <;> simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
              PigeonholeTreeResolution.Lit.toFormula, hsgn, encodeBody, unary, fstWord_pairWord, sndWord_pairWord,
              List.append_assoc]
          have hlen1 : (unary l.var.val ++ [false, true] ++ suf').length ≤ bs.length := by
            cases hsgn : l.sign <;> simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
              PigeonholeTreeResolution.Lit.toFormula, hsgn, encodeBody, unary_length, suf'] at hlen ⊢ <;> omega
          have hv := canonExtract_varBits suf' nU [l.sign] (encodePairList accL) rcls l.var.val 0 bs hlen1
          have hlen2 : (encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf).length ≤
              (bs.drop (l.var.val + 1)).length := by
            rw [List.length_drop, List.length_append]; simp [unary_length, suf', List.length_append] at hlen1; omega
          obtain ⟨remB, sgn', cv', hrem_len, hrec⟩ := ih suf [l.sign] [] (encodeLitW l :: accL) rcls
            (bs.drop (l.var.val + 1)) hlen2
          refine ⟨remB, sgn', cv', hrem_len, ?_⟩; rw [List.foldl_cons, hstep9, hv]; dsimp only [suf']
          simpa [Nat.zero_add, encodeLitW, List.map_cons,
            List.reverse_cons, List.append_assoc, encodePairList] using hrec

private theorem canonExtract_cnf {n : Nat} (nU : BWord) :
    ∀ (cnf : CNF n) (sgn cv cls : BWord) (accC : List BWord) (bits : BWord),
      (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤ bits.length →
      ∃ sgn' cv' cls' : BWord, bits.foldl (fun acc _ => canonExtractStep acc)
          (pairWord (pairWord (unary 1) (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)))
            (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls (encodePairList accC))))) =
        pairWord (pairWord (unary 4) []) (pairWord (pairWord nU sgn') (pairWord cv' (pairWord cls'
          (encodePairList ((cnf.map (fun c => encodePairList (c.map encodeLitW).reverse)).reverse ++ accC))))) := by
  intro cnf; induction cnf with
  | nil =>
      intro sgn cv cls accC bits hlen; cases bits with
      | nil => simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hs : canonExtractStep (pairWord (pairWord (unary 1)
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula ([] : CNF n))))
              (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls (encodePairList accC))))) =
              pairWord (pairWord (unary 4) [])
                (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls (encodePairList accC)))) := by
            dsimp only [canonExtractStep]; have h0 : (unary 1 == unary 0) = false := by decide
            simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody, fstWord_pairWord, sndWord_pairWord, h0]
          refine ⟨sgn, cv, cls, ?_⟩; rw [List.foldl_cons, hs, canonExtractStep_foldl_stay]; simp
  | cons c cs ih =>
      intro sgn cv cls accC bits hlen; cases bits with
      | nil => simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hs : canonExtractStep (pairWord (pairWord (unary 1)
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))))
              (pairWord (pairWord nU sgn) (pairWord cv (pairWord cls (encodePairList accC))))) =
              pairWord (pairWord (unary 2)
                (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
                  encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)))
                (pairWord (pairWord nU sgn) (pairWord cv (pairWord [] (encodePairList accC)))) := by
            dsimp only [canonExtractStep]; have h0 : (unary 1 == unary 0) = false := by decide
            simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody, fstWord_pairWord, sndWord_pairWord, h0]
          have hlen1 : (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
              encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)).length ≤ bs.length := by
            simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody] at hlen ⊢; omega
          obtain ⟨remB, sgn', cv', hrem_len, hcl⟩ := canonExtract_clause nU c
            (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)) sgn cv [] (encodePairList accC) bs hlen1
          obtain ⟨sgn'', cv'', cls'', hrec⟩ := ih sgn' cv' [] (encodePairList (c.map encodeLitW).reverse :: accC)
            remB hrem_len
          refine ⟨sgn'', cv'', cls'', ?_⟩
          rw [List.foldl_cons, hs, show ([] : BWord) = encodePairList [] from rfl, hcl, List.append_nil]
          have hpair_eq : pairWord (encodePairList (c.map encodeLitW).reverse) (encodePairList accC) =
              encodePairList (encodePairList (c.map encodeLitW).reverse :: accC) := rfl
          rw [hpair_eq, show encodePairList [] = ([] : BWord) from rfl]
          simpa [List.append_assoc, List.map_cons, List.reverse_cons] using hrec

/-- Exact forward correctness of `canonExtractCNFW`: extracts `(unary n, encodeCNFW cnf)` on any
canonical CNF word `encodeFormula cnf.toFormula`. -/
theorem canonExtractCNFW_encode {n : Nat} (cnf : CNF n) :
    canonExtractCNFW (encodeFormula cnf.toFormula) = pairWord (unary n) (encodeCNFW cnf) := by
  have hun : ∀ (k cur : Nat) (suf bits : BWord), (unary k ++ suf).length ≤ bits.length →
      bits.foldl (fun acc _ => canonExtractStep acc) (pairWord (pairWord (unary 0) (unary k ++ suf))
        (pairWord (pairWord (unary cur) []) (pairWord [] (pairWord [] [])))) =
      (bits.drop (k + 1)).foldl (fun acc _ => canonExtractStep acc) (pairWord (pairWord (unary 1) suf)
        (pairWord (pairWord (unary (cur + k)) []) (pairWord [] (pairWord [] [])))) := by
    intro k; induction k with
    | zero =>
        intro cur suf bits hlen; cases bits with | nil => simp at hlen | cons _ bs =>
          have hs : canonExtractStep (pairWord (pairWord (unary 0) (unary 0 ++ suf))
              (pairWord (pairWord (unary cur) []) (pairWord [] (pairWord [] [])))) =
              pairWord (pairWord (unary 1) suf)
                (pairWord (pairWord (unary cur) []) (pairWord [] (pairWord [] []))) := by
            dsimp only [canonExtractStep, unary]; simp [fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, hs]; rfl
    | succ k ih =>
        intro cur suf bits hlen; cases bits with | nil => simp at hlen | cons _ bs =>
          have hs : canonExtractStep (pairWord (pairWord (unary 0) (unary (k + 1) ++ suf))
              (pairWord (pairWord (unary cur) []) (pairWord [] (pairWord [] [])))) =
              pairWord (pairWord (unary 0) (unary k ++ suf))
                (pairWord (pairWord (unary (cur + 1)) []) (pairWord [] (pairWord [] []))) := by
            dsimp only [canonExtractStep, unary]; simp [fstWord_pairWord, sndWord_pairWord, List.replicate_succ]
          rw [List.foldl_cons, hs]
          have hlen' : (unary k ++ suf).length ≤ bs.length := by
            simp only [unary_length, List.length_append, List.length_cons] at hlen ⊢; omega
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (cur + 1) suf bs hlen'
  dsimp only [canonExtractCNFW]
  have h1 := hun n 0 (encodeBody cnf.toFormula) (encodeFormula cnf.toFormula) (le_refl _); rw [Nat.zero_add] at h1
  have h0_eq : pairWord (pairWord (unary 0) (encodeFormula cnf.toFormula))
      (pairWord (pairWord [false] []) (pairWord [] (pairWord [] []))) =
      pairWord (pairWord (unary 0) (unary n ++ encodeBody cnf.toFormula))
        (pairWord (pairWord (unary 0) []) (pairWord [] (pairWord [] []))) := rfl
  rw [h0_eq, h1]
  have hlen1 : (encodeBody cnf.toFormula).length ≤ ((encodeFormula cnf.toFormula).drop (n + 1)).length := by
    rw [List.length_drop]; simp [encodeFormula, unary_length]
  obtain ⟨sgn', cv', cls', h2⟩ :=
    canonExtract_cnf (unary n) cnf [] [] [] [] ((encodeFormula cnf.toFormula).drop (n + 1)) hlen1
  rw [show ([] : BWord) = encodePairList [] from rfl] at h2 ⊢; rw [h2]
  simp only [List.append_nil, fstWord_pairWord, sndWord_pairWord]
  rw [pairListReverseW_encode, List.reverse_reverse, pairListMapW_encode, List.map_map]; congr 1
  dsimp only [encodeCNFW]; congr 1; refine List.map_congr_left fun c _ => ?_
  dsimp only [Function.comp_def, encodeClauseW]; rw [pairListReverseW_encode, List.reverse_reverse]

private theorem core_pairListFlatMapPoly_of {xsFn : BWord → BWord} {g : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hg : CorePolyTimeFn (fun p => g (fstWord p) (sndWord p))) (Cg Dg : Nat)
    (hg_len : ∀ u item, (g item u).length ≤ Cg * (item.length + u.length + 1) ^ Dg) :
    CorePolyTimeFn (fun u => pairListFlatMapW g (xsFn u) u) := by
  let revFn := fun u => pairListReverseW (xsFn u)
  have hrev : CorePolyTimeFn revFn := core_pairListReverseW_of hxs
  obtain ⟨Cr, Dr, hCr⟩ := core_out_len_bound hrev
  let E := max (Dr * Dg) Dg; let cB := (Cg + 1) * (Cr + 2) ^ Dg; let W : BWord → Nat := fun u => cB * (u.length + 1) ^ E
  let step : BWord → BWord → BWord → BWord := fun item st u => pairListConcatW (g item u) st
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pairListConcatW_of (core_comp hg (core_pair core_fst (core_snd_of core_snd))) (core_fst_of core_snd)).of_eq
      fun p => by dsimp only [step]; simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_pairListStateFoldl hrev (core_const []) hstep
    (fun u st remLen => st.length + W u * remLen ≤ W u * (revFn u).length) (Cr * cB + 1) (Dr + E) (fun u => by simp)
    (fun u st remLen _ hst => by
      have h1 : 1 ≤ (u.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have h2 : 1 ≤ (u.length + 1) ^ E := Nat.pow_pos (Nat.succ_pos _)
      have hle := hCr u; have hst0 : st.length ≤ W u * (revFn u).length := by omega
      calc st.length ≤ cB * (u.length + 1) ^ E * (Cr * (u.length + 1) ^ Dr) :=
            le_trans hst0 (Nat.mul_le_mul_left (W u) hle)
        _ = Cr * cB * (u.length + 1) ^ (Dr + E) := by rw [Nat.pow_add]; ring
        _ ≤ (Cr * cB + 1) * (u.length + 1) ^ (Dr + E) := Nat.mul_le_mul_right _ (Nat.le_succ _))
    (fun u item st remLen remNext hlt hrem hst => by
      have hc := BinarySATToCanonicalCNF.pairListConcatW_length_le (g item u) st
      have h1 : 1 ≤ (u.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have hi_le : item.length ≤ Cr * (u.length + 1) ^ Dr := le_trans (by omega) (hCr u)
      have hmax : (u.length + 1) ^ Dr ≤ (u.length + 1) ^ (max Dr 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hlin : u.length + 1 ≤ (u.length + 1) ^ (max Dr 1) := by
        calc u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (u.length + 1) ^ (max Dr 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have hsum : item.length + u.length + 1 ≤ (Cr + 2) * (u.length + 1) ^ (max Dr 1) := by
        have hia := le_trans hi_le (Nat.mul_le_mul_left _ hmax); rw [Nat.add_mul]; omega
      have hp := Nat.pow_le_pow_left hsum Dg; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hexp : max Dr 1 * Dg ≤ E := by
        dsimp only [E]; rcases le_total Dr 1 with h | h
        · rw [Nat.max_eq_right h, Nat.one_mul]; exact le_max_right _ _
        · rw [Nat.max_eq_left h]; exact le_max_left _ _
      have hgi : (g item u).length ≤ W u := by
        have hpe := Nat.pow_le_pow_right (Nat.succ_pos u.length) hexp
        calc (g item u).length ≤ Cg * (item.length + u.length + 1) ^ Dg := hg_len u item
          _ ≤ (Cg + 1) * ((Cr + 2) ^ Dg * (u.length + 1) ^ (max Dr 1 * Dg)) := Nat.mul_le_mul (Nat.le_succ _) hp
          _ = cB * (u.length + 1) ^ (max Dr 1 * Dg) := (Nat.mul_assoc _ _ _).symm
          _ ≤ W u := Nat.mul_le_mul_left cB hpe
      have hsplit : W u * remLen = W u * (remLen - remNext) + W u * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hmul_step : W u ≤ W u * (remLen - remNext) := Nat.le_mul_of_pos_right (W u) (by omega)
      dsimp only [step] at *; omega)).of_eq fun _ => rfl

private theorem pairListFlatMapW_congr {g₁ g₂ : BWord → BWord → BWord}
    (hg : ∀ item u, g₁ item u = g₂ item u) (xsW u : BWord) :
    pairListFlatMapW g₁ xsW u = pairListFlatMapW g₂ xsW u :=
  pairListStateFoldl_congr fun item st => by rw [hg item u]

private def byEquivPairW (vW nW ℓW : BWord) : BWord :=
  let w0 := unaryAddW (unaryMulW ℓW nW) vW; let w1 := unaryAddW w0 nW
  let cPos := pairWord (pairWord [false] w0) (pairWord (pairWord [true] w1) [])
  let cNeg := pairWord (pairWord [true] w0) (pairWord (pairWord [false] w1) [])
  pairWord cPos (pairWord cNeg [])

private theorem core_byEquivPairW :
    CorePolyTimeFn (fun p => byEquivPairW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let p_v := core_fst; let p_mnℓ := core_snd; let p_n := core_fst_of p_mnℓ; let p_ℓ := core_snd_of p_mnℓ
  let p_w0 := core_unaryAdd_of (core_unaryMul_of p_ℓ p_n) p_v; let p_w1 := core_unaryAdd_of p_w0 p_n
  let mkC (b0 b1 : Bool) := core_pair (core_pair (core_const [b0]) p_w0)
    (core_pair (core_pair (core_const [b1]) p_w1) (core_const []))
  exact (core_pair (mkC false true) (core_pair (mkC true false) (core_const []))).of_eq fun _ => rfl

private theorem byEquivPairW_length_le (vW nW ℓW : BWord) :
    (byEquivPairW vW nW ℓW).length ≤ 220 * (vW.length + nW.length + ℓW.length + 1) ^ 2 := by
  let S := vW.length + nW.length + ℓW.length + 1
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S hS1
  have hadd_len : ∀ a b : BWord, (unaryAddW a b).length ≤ a.length + b.length := fun a b => by
    have ht : a.tail.length ≤ a.length := by cases a <;> simp
    dsimp only [unaryAddW]; simp
  have hmul : (unaryMulW ℓW nW).length ≤ S ^ 2 := by
    have ht1 : ℓW.tail.length ≤ S - 1 := by cases ℓW <;> (simp [S]; try omega)
    have ht2 : nW.tail.length ≤ S - 1 := by cases nW <;> (simp [S]; try omega)
    have hp := Nat.add_le_add_right (Nat.mul_le_mul ht1 ht2) 1
    have hss : (S - 1) * (S - 1) + 1 ≤ S * S := by
      calc (S - 1) * (S - 1) + 1 ≤ (S - 1) * (S - 1) + 2 * (S - 1) + 1 := by omega
        _ = ((S - 1) + 1) * ((S - 1) + 1) := by ring
        _ = S * S := by rw [Nat.sub_add_cancel hS1]
    rw [unaryMulW, List.length_append, List.length_replicate, List.length_singleton, Nat.pow_two]; omega
  have hw0 : (unaryAddW (unaryMulW ℓW nW) vW).length ≤ 2 * S ^ 2 :=
    le_trans (hadd_len _ _) (by have hv : vW.length ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS_sq; omega)
  have hw1 : (unaryAddW (unaryAddW (unaryMulW ℓW nW) vW) nW).length ≤ 3 * S ^ 2 :=
    le_trans (hadd_len _ _) (by have hn : nW.length ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS_sq; omega)
  have h1S : 1 ≤ S ^ 2 := Nat.pow_pos hS1; dsimp only [byEquivPairW, S] at *
  simp only [pairWord_length, List.length_singleton, List.length_nil] at *; omega

private def encodeBussYolcuInnerW (mnℓ : BWord) : BWord :=
  pairListFlatMapW (fun vW q => byEquivPairW vW (fstWord q) (sndWord q)) (natRangeW (fstWord mnℓ)) mnℓ

/-- Encode `bussYolcuTranslate Γ h` (`1 ≤ h`) directly on word inputs `(hW, nW, cnfW)`. -/
def encodeBussYolcuCNFW (hW nW cnfW : BWord) : BWord :=
  let equivsW := pairListFlatMapW (fun ℓW nh => encodeBussYolcuInnerW (pairWord (fstWord nh) ℓW))
    (natRangeW hW.tail) (pairWord nW hW)
  encodeCanonicalFormulaW (unaryMulW hW nW) (pairListConcatW cnfW equivsW)

private theorem core_encodeBussYolcuInnerW : CorePolyTimeFn encodeBussYolcuInnerW := by
  have hcomp := core_pairListFlatMapPoly_of (xsFn := fun q => natRangeW (fstWord q))
    (g := fun item q => byEquivPairW item (fstWord q) (sndWord q)) (core_natRangeW_of core_fst)
    (core_byEquivPairW.of_eq fun _ => rfl) 880 2 fun q item => by
      have h1 := fstWord_length_le q; have h2 := sndWord_length_le q
      have hb := byEquivPairW_length_le item (fstWord q) (sndWord q)
      have hs : item.length + (fstWord q).length + (sndWord q).length + 1 ≤ 2 * (item.length + q.length + 1) := by omega
      have hp := Nat.pow_le_pow_left hs 2; rw [Nat.mul_pow] at hp
      have hmul := Nat.mul_le_mul_left 220 hp; omega
  exact hcomp.of_eq fun _ => rfl

private theorem core_encodeBussYolcuEquivsW :
    CorePolyTimeFn (fun nh =>
      pairListFlatMapW (fun ℓW nh' => encodeBussYolcuInnerW (pairWord (fstWord nh') ℓW))
        (natRangeW (sndWord nh).tail) nh) := by
  obtain ⟨Ci, Di, hCi⟩ := core_out_len_bound core_encodeBussYolcuInnerW
  have houter_g : CorePolyTimeFn (fun p => encodeBussYolcuInnerW (pairWord (fstWord (sndWord p)) (fstWord p))) :=
    (core_comp core_encodeBussYolcuInnerW (core_pair (core_fst_of core_snd) core_fst)).of_eq fun _ => rfl
  exact core_pairListFlatMapPoly_of (xsFn := fun nh => natRangeW (sndWord nh).tail)
    (g := fun ℓW nh' => encodeBussYolcuInnerW (pairWord (fstWord nh') ℓW))
    (core_natRangeW_of (core_tailW_of core_snd)) houter_g (Ci * 2 ^ Di + 1) Di fun nh item => by
      have hb := hCi (pairWord (fstWord nh) item)
      have hlen : (pairWord (fstWord nh) item).length + 1 ≤ 2 * (item.length + nh.length + 1) := by
        rw [pairWord_length]; have := fstWord_length_le nh; omega
      have hp := Nat.pow_le_pow_left hlen Di; rw [Nat.mul_pow] at hp
      exact le_trans hb (le_trans (Nat.mul_le_mul_left Ci hp)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)))

private theorem core_encodeBussYolcuCNFW :
    CorePolyTimeFn (fun u => encodeBussYolcuCNFW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) := by
  let p_h := core_fst; let p_n := core_fst_of core_snd; let p_cnf := core_snd_of core_snd
  have heq : CorePolyTimeFn (fun u =>
      pairListFlatMapW (fun ℓW nh' => encodeBussYolcuInnerW (pairWord (fstWord nh') ℓW))
        (natRangeW (fstWord u).tail) (pairWord (fstWord (sndWord u)) (fstWord u))) :=
    (core_comp core_encodeBussYolcuEquivsW (core_pair p_n p_h)).of_eq fun u => by simp only [sndWord_pairWord]
  exact (core_comp core_encodeCanonicalFormulaW
    (core_pair (core_unaryMul_of p_h p_n) (core_pairListConcatW_of p_cnf heq))).of_eq fun u => by
    dsimp only [encodeBussYolcuCNFW]; simp only [fstWord_pairWord, sndWord_pairWord]

private theorem pairListFlatMapW_encode_at (g : BWord → BWord → BWord) (gs : BWord → List BWord)
    (xs : List BWord) (u : BWord) (hg : ∀ item ∈ xs, g item u = encodePairList (gs item)) :
    pairListFlatMapW g (encodePairList xs) u = encodePairList (xs.flatMap gs) := by
  dsimp only [pairListFlatMapW]; rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord), (∀ a ∈ as, g a u = encodePairList (gs a)) →
      as.foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList (as.reverse.flatMap gs ++ bs) := by
    intro as; induction as with
    | nil => intro bs _; rfl
    | cons a rest ih =>
        intro bs ha
        simp only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [ha a List.mem_cons_self, pairListConcatW_encode]
        exact ih (gs a ++ bs) fun y hy => ha y (List.mem_cons_of_mem a hy)
  rw [show ([] : BWord) = encodePairList [] from rfl,
    hgen xs.reverse [] fun a ha => hg a (List.mem_reverse.mp ha), List.reverse_reverse, List.append_nil]

private theorem encodeBussYolcuCNFW_eq {n h : Nat} (hh : 1 ≤ h) (Γ : CNF n) :
    encodeBussYolcuCNFW (unary h) (unary n) (encodeCNFW Γ) =
      encodeFormula (bussYolcuTranslate Γ h).toFormula := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  have htail : (unary (h' + 1)).tail = unary h' := by simp [unary, List.replicate_succ]
  have hbase_map : Γ.map encodeClauseW = (liftCNFBase (h' + 1) Γ).map encodeClauseW := by
    dsimp only [liftCNFBase]; simp only [List.map_map]; refine List.map_congr_left fun c _ => ?_
    dsimp only [Function.comp_def, encodeClauseW, liftClauseAt]; congr 1; simp only [List.map_map]
    refine List.map_congr_left fun lt _ => by simp [encodeLitW, liftLitAt, byVar]
  dsimp only [encodeBussYolcuCNFW]; rw [htail, natRangeW_eq h']
  have h_outer := pairListFlatMapW_encode_at
    (fun ℓW nh => encodeBussYolcuInnerW (pairWord (fstWord nh) ℓW))
    (fun ℓW => (List.range n).flatMap fun v =>
      let ℓ := ℓW.tail.length; let w0 := unary (ℓ * n + v); let w1 := unary ((ℓ + 1) * n + v)
      [pairWord (pairWord [false] w0) (pairWord (pairWord [true] w1) []),
       pairWord (pairWord [true] w0) (pairWord (pairWord [false] w1) [])])
    ((List.range h').map unary) (pairWord (unary n) (unary (h' + 1))) fun ℓW hℓW => by
      obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hℓW
      dsimp only [encodeBussYolcuInnerW]; rw [fstWord_pairWord, fstWord_pairWord, natRangeW_eq n]
      have h_in := pairListFlatMapW_encode_at
        (fun vW mnℓ => byEquivPairW vW (fstWord mnℓ) (sndWord mnℓ))
        (fun vW =>
          let v := vW.tail.length; let w0 := unary (ℓ * n + v); let w1 := unary ((ℓ + 1) * n + v)
          [pairWord (pairWord [false] w0) (pairWord (pairWord [true] w1) []),
           pairWord (pairWord [true] w0) (pairWord (pairWord [false] w1) [])])
        ((List.range n).map unary) (pairWord (unary n) (unary ℓ)) fun vW hvW => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hvW; dsimp only [byEquivPairW]
          rw [fstWord_pairWord, sndWord_pairWord, unaryMulW_eq, unaryAddW_eq, unaryAddW_eq,
            unary_tail_length, show ℓ * n + v + n = (ℓ + 1) * n + v by ring]; rfl
      rw [h_in, List.flatMap_map]; congr 1
      exact congrArg List.flatten (List.map_congr_left fun v _ => by simp)
  rw [h_outer]
  have heq_list : ((List.range h').map unary).flatMap (fun ℓW =>
      (List.range n).flatMap fun v =>
        let ℓ := ℓW.tail.length; let w0 := unary (ℓ * n + v); let w1 := unary ((ℓ + 1) * n + v)
        [pairWord (pairWord [false] w0) (pairWord (pairWord [true] w1) []),
         pairWord (pairWord [true] w0) (pairWord (pairWord [false] w1) [])]) =
      (bussYolcuEquivClauses n (h' + 1)).map encodeClauseW := by
    have hfr : ∀ {α : Type} (m : Nat) (f : Nat → List α),
        (List.finRange m).flatMap (fun i => f i.val) = (List.range m).flatMap f := by
      intro α m f; induction m with | zero => rfl | succ m ih =>
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.range_succ, List.flatMap_append]
        simp [ih]
    let pw : Nat → Nat → List BWord := fun ℓ v =>
      let w0 := unary (ℓ * n + v); let w1 := unary ((ℓ + 1) * n + v)
      [pairWord (pairWord [false] w0) (pairWord (pairWord [true] w1) []),
       pairWord (pairWord [true] w0) (pairWord (pairWord [false] w1) [])]
    have hlhs : ((List.range h').map unary).flatMap (fun ℓW =>
        (List.range n).flatMap fun v => pw ℓW.tail.length v) =
        (List.range h').flatMap fun ℓ => (List.range n).flatMap (pw ℓ) := by
      rw [List.flatMap_map]; exact congrArg List.flatten (List.map_congr_left fun _ _ => by simp)
    have hrhs : (bussYolcuEquivClauses n (h' + 1)).map encodeClauseW =
        (List.range h').flatMap fun ℓ => (List.range n).flatMap (pw ℓ) := by
      dsimp only [bussYolcuEquivClauses]
      rw [List.map_flatMap, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlast : (if hℓ : (Fin.last h').val + 1 < h' + 1 then
          (List.finRange n).flatMap fun v =>
            [equivPosClause (h' + 1) (Fin.last h').val hℓ v,
             equivNegClause (h' + 1) (Fin.last h').val hℓ v] else []).map encodeClauseW = [] := by simp
      rw [hlast, List.append_nil, ← hfr h' (fun ℓ => (List.range n).flatMap (pw ℓ)), List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left fun ℓ _ => ?_)
      simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, ℓ.isLt, ↓reduceDIte]
      rw [List.map_flatMap, ← hfr n (pw ℓ.val), List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left fun v _ => ?_)
      simp only [List.map_cons, List.map_nil, equivPosClause, equivNegClause, equivStepClause,
        encodeClauseW, encodeLitW, byVar, pw]; rfl
    exact hlhs.trans hrhs.symm
  rw [heq_list]; dsimp only [encodeCNFW]
  rw [pairListConcatW_encode, hbase_map, ← List.map_append, ← encodeCNFW, ← bussYolcuTranslate,
    unaryMulW_eq, encodeCanonicalFormulaW_eq]

private theorem core_canonCheckCNFW :
    CorePolyTimeFn (fun x =>
      [checkRawCNFW (fstWord (canonExtractCNFW x)) (sndWord (canonExtractCNFW x)) &&
        (x == encodeCanonicalFormulaW (fstWord (canonExtractCNFW x)) (sndWord (canonExtractCNFW x)))]) := by
  let p_n := core_fst_of core_canonExtractCNFW; let p_cnf := core_snd_of core_canonExtractCNFW
  have hraw : CorePolyTimeFn (fun x => [checkRawCNFW (fstWord (canonExtractCNFW x)) (sndWord (canonExtractCNFW x))]) :=
    (core_comp core_checkRawCNFW (core_pair p_n p_cnf)).of_eq fun x => by simp only [fstWord_pairWord, sndWord_pairWord]
  have henc : CorePolyTimeFn (fun x =>
      [x == encodeCanonicalFormulaW (fstWord (canonExtractCNFW x)) (sndWord (canonExtractCNFW x))]) :=
    core_eq core_id ((core_comp core_encodeCanonicalFormulaW (core_pair p_n p_cnf)).of_eq fun x => by
      simp only [fstWord_pairWord, sndWord_pairWord])
  exact core_andW hraw henc

/-- Pitassi–Santhanam size-parameterized Buss–Yolcu formula transformation `bussYolcuTransformW`:
unpacks `z = pairProof x u`, extracts `(nW, cnfW)` via `canonExtractCNFW x`, verifies canonical
consistency `checkRawCNFW nW cnfW && (x == encodeCanonicalFormulaW nW cnfW)`, and emits
`encodeBussYolcuCNFW (unary (max 1 u.length)) nW cnfW` (passing non-canonical words `x` through
verbatim). -/
def bussYolcuTransformW (z : BWord) : BWord :=
  let x := pairFst z; let u := pairSnd z
  let hW := if u.isEmpty then [true, false] else unaryLenW u
  let ext := canonExtractCNFW x; let nW := fstWord ext; let cnfW := sndWord ext
  if checkRawCNFW nW cnfW && (x == encodeCanonicalFormulaW nW cnfW) then encodeBussYolcuCNFW hW nW cnfW else x

/-- `bussYolcuTransformW` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_bussYolcuTransformW : CorePolyTimeFn bussYolcuTransformW := by
  let p_x := core_pairFst; let p_u := core_pairSnd
  let p_h := core_ite (core_isNil_of p_u) (core_const [true, false]) (core_unaryLenW_of p_u)
  let p_ext := core_comp core_canonExtractCNFW p_x; let hcond := core_comp core_canonCheckCNFW p_x
  let hthen := core_comp core_encodeBussYolcuCNFW (core_pair p_h (core_pair (core_fst_of p_ext) (core_snd_of p_ext)))
  exact (core_ite hcond hthen p_x).of_eq fun z => by
    dsimp only [bussYolcuTransformW, hcond, hthen]; simp only [fstWord_pairWord, sndWord_pairWord]
    cases checkRawCNFW (fstWord (canonExtractCNFW (pairFst z))) (sndWord (canonExtractCNFW (pairFst z))) &&
      (pairFst z == encodeCanonicalFormulaW (fstWord (canonExtractCNFW (pairFst z)))
        (sndWord (canonExtractCNFW (pairFst z)))) <;> cases (pairSnd z).isEmpty <;> rfl

/-- Exact canonical CNF specification of `bussYolcuTransformW`: on any `cnf : CNF n` and budget
`u`, outputs `encodeFormula (bussYolcuTranslate cnf (max 1 u.length)).toFormula`. -/
theorem bussYolcuTransformW_encode_cnf {n : Nat} (cnf : CNF n) (u : BWord) :
    bussYolcuTransformW (pairProof (encodeFormula cnf.toFormula) u) =
      encodeFormula (bussYolcuTranslate cnf (max 1 u.length)).toFormula := by
  have hh_eq : (if u.isEmpty then ([true, false] : BWord) else unaryLenW u) = unary (max 1 u.length) := by
    cases u with | nil => rfl | cons _ tl => simp [unaryLenW_eq]
  dsimp only [bussYolcuTransformW]
  simp only [pairFst_pairProof, pairSnd_pairProof, hh_eq, canonExtractCNFW_encode, fstWord_pairWord, sndWord_pairWord]
  rw [checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩, ← encodeCanonicalFormulaW_eq cnf]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact encodeBussYolcuCNFW_eq (Nat.le_max_left 1 u.length) cnf

/-- `bussYolcuTransformW` strictly preserves `coSatWord` across all inputs `(x, u)`. -/
theorem bussYolcuTransformW_preserves_coSatWord (x u : BWord) :
    coSatWord x = coSatWord (bussYolcuTransformW (pairProof x u)) := by
  dsimp only [bussYolcuTransformW]; simp only [pairFst_pairProof, pairSnd_pairProof]
  by_cases hguard : (checkRawCNFW (fstWord (canonExtractCNFW x)) (sndWord (canonExtractCNFW x)) &&
      (x == encodeCanonicalFormulaW (fstWord (canonExtractCNFW x)) (sndWord (canonExtractCNFW x)))) = true
  · simp only [hguard, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hguard
    obtain ⟨n, cnf, hnW, hcnfW⟩ := checkRawCNFW_iff.mp hguard.1
    have hx : x = encodeFormula cnf.toFormula := by rw [hguard.2, hnW, hcnfW, encodeCanonicalFormulaW_eq]
    have hh_eq : (if u.isEmpty then ([true, false] : BWord) else unaryLenW u) = unary (max 1 u.length) := by
      cases u with | nil => rfl | cons _ tl => simp [unaryLenW_eq]
    rw [hnW, hcnfW, hh_eq, encodeBussYolcuCNFW_eq (Nat.le_max_left 1 u.length) cnf, hx]
    apply Bool.eq_iff_iff.mpr
    rw [← unSatWord_eq_coSatWord_of_encodeFormula, ← unSatWord_eq_coSatWord_of_encodeFormula,
      ← PigeonholeTreeResolution.CNF.unsat_iff_unSatWord, ← PigeonholeTreeResolution.CNF.unsat_iff_unSatWord,
      bussYolcuTranslate_unsat_iff (Nat.le_max_left 1 u.length) cnf]
  · simp [hguard]

private def dedupDAGStep {M : Nat} : DAGResStep M → DAGResStep M
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken idx c.dedup
  | .resolve v iL iR c => .resolve v iL iR c.dedup

private theorem dedupDAGSteps_valid {M : Nat} (cnf : CNF M) :
    ∀ (steps : List (DAGResStep M)) (prev prev' : List (Clause M)) (hlen : prev.length = prev'.length),
      (∀ k (hk : k < prev.length) lt, lt ∈ prev[k]'hk ↔ lt ∈ prev'[k]'(hlen ▸ hk)) →
      dagStepsValid cnf prev steps = true → dagStepsValid cnf prev' (steps.map dedupDAGStep) = true
  | [], _, _, _, _, _ => rfl
  | st :: rest, prev, prev', hlen, hmem, hv => by
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      have hmem_st : ∀ lt, lt ∈ st.clause ↔ lt ∈ (dedupDAGStep st).clause := by
        cases st <;> simp [dedupDAGStep, DAGResStep.clause, List.mem_dedup]
      have hst' : (dedupDAGStep st).isValid cnf prev' = true := by
        cases st with
        | axiomClause c => exact hv.1
        | weaken idx c =>
            dsimp only [dedupDAGStep, DAGResStep.isValid] at hv ⊢
            rcases hg : prev[idx]? with _ | c₀
            · rw [hg] at hv; cases hv.1
            · have hi := (List.getElem?_eq_some_iff.mp hg).1; have hc₀ := (List.getElem?_eq_some_iff.mp hg).2
              rw [hg] at hv; rw [List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩]
              simp only [List.all_eq_true, decide_eq_true_eq, List.mem_dedup] at hv ⊢
              intro lt hlt; exact hv.1 lt (hc₀ ▸ (hmem idx hi lt).mpr hlt)
        | resolve v iL iR c =>
            dsimp only [dedupDAGStep, DAGResStep.isValid] at hv ⊢
            rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;> simp [hL, hR] at hv
            have hiL := (List.getElem?_eq_some_iff.mp hL).1; have hiR := (List.getElem?_eq_some_iff.mp hR).1
            have hcL := (List.getElem?_eq_some_iff.mp hL).2; have hcR := (List.getElem?_eq_some_iff.mp hR).2
            rw [List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.mem_dedup] at hv ⊢
            refine ⟨⟨⟨(hmem iL hiL _).mp (hcL ▸ hv.1.1.1.1), (hmem iR hiR _).mp (hcR ▸ hv.1.1.1.2)⟩,
              fun lt hlt => hv.1.1.2 lt (hcL ▸ (hmem iL hiL lt).mpr hlt)⟩,
              fun lt hlt => hv.1.2 lt (hcR ▸ (hmem iR hiR lt).mpr hlt)⟩
      refine ⟨hst', dedupDAGSteps_valid cnf rest (prev ++ [st.clause]) (prev' ++ [(dedupDAGStep st).clause])
        (by simp [hlen]) (fun k hk lt => ?_) hv.2⟩
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hk1 : k < prev.length
      · rw [List.getElem_append_left hk1, List.getElem_append_left (by omega)]; exact hmem k hk1 lt
      · have hke : k = prev.length := by omega
        subst hke
        rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by omega)]; simp [hlen, hmem_st]

private def dedupDAGProof {M : Nat} {cnf : CNF M} (D : DAGResProof cnf) : DAGResProof cnf where
  steps := D.steps.map dedupDAGStep
  valid := dedupDAGSteps_valid cnf D.steps [] [] rfl (fun k hk => by simp at hk) D.valid
  nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    have hne : D.steps.map dedupDAGStep ≠ [] := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    rw [List.getLast_map hne]; have hc := D.last_nil
    cases h : D.steps.getLast D.nonempty <;> simp [dedupDAGStep, DAGResStep.clause] <;>
      simp [h, DAGResStep.clause] at hc <;> simp [hc]

private theorem dedupDAGSteps_regular {M : Nat} :
    ∀ (steps : List (DAGResStep M)) (prev : List (List (Fin M))),
      dagStepsRegular prev steps = true → dagStepsRegular prev (steps.map dedupDAGStep) = true
  | [], _, h => h
  | st :: rest, prev, h => by
      simp only [List.map_cons, dagStepsRegular, Bool.and_eq_true] at h ⊢
      have hst : dagStepRegular prev (dedupDAGStep st) = dagStepRegular prev st := by cases st <;> rfl
      have hrv : dagStepResolvedVars prev (dedupDAGStep st) = dagStepResolvedVars prev st := by cases st <;> rfl
      rw [hst, hrv]; exact ⟨h.1, dedupDAGSteps_regular rest _ h.2⟩

/-- Deduplicate all non-axiom clause literals of a `RegularResProof cnf`, preserving size and
regularity while bounding every intermediate clause length by `2 * M`. -/
def dedupRegularProof {M : Nat} {cnf : CNF M} (π : RegularResProof cnf) : RegularResProof cnf where
  toDAGResProof := dedupDAGProof π.toDAGResProof
  regular := dedupDAGSteps_regular π.steps [] π.regular

private theorem dedupDAGProof_encode_length_le {M : Nat} {cnf : CNF M} (D : DAGResProof cnf) :
    (encodePairList ((dedupDAGProof D).steps.map encodeStepW)).length ≤
      3 * D.size * (4 * D.size + (encodeCNFW cnf).length + 2 * M * (3 * M + 10) + 2 * M + 20) + D.size := by
  let univLits : List (Lit M) := (List.finRange M).flatMap fun v => [(⟨v, false⟩ : Lit M), ⟨v, true⟩]
  have huniv_len : univLits.length = 2 * M := by
    dsimp only [univLits]
    have hl : ∀ vs : List (Fin M), (vs.flatMap fun v => [(⟨v, false⟩ : Lit M), ⟨v, true⟩]).length = 2 * vs.length := by
      intro vs; induction vs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    rw [hl, List.length_finRange]
  have hcl_dedup : ∀ c : Clause M, c.dedup.length ≤ 2 * M := fun c => by
    rw [← huniv_len]
    apply PigeonholeTreeResolution.nodup_length_le_of_subset c.dedup univLits (List.nodup_dedup c)
    intro lt _; refine List.mem_flatMap.mpr ⟨lt.var, List.mem_finRange lt.var, ?_⟩
    rcases lt with ⟨v, s⟩; cases s <;> simp
  have henc_cl : ∀ c : Clause M, (encodeClauseW c).length ≤ c.length * (3 * M + 10) := fun c => by
    have hsum : ((c.map encodeLitW).map List.length).sum ≤ c.length * (M + 3) := by
      induction c with | nil => simp | cons lt rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have : (encodeLitW lt).length ≤ M + 3 := by
          simp only [encodeLitW, pairWord_length, List.length_singleton, unary_length]
          have := lt.var.isLt; omega
        omega
    have hl := encodePairList_length_le (c.map encodeLitW); rw [List.length_map] at hl
    calc (encodeClauseW c).length ≤ 3 * ((c.map encodeLitW).map List.length).sum + c.length := hl
      _ ≤ 3 * (c.length * (M + 3)) + c.length := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hsum) _
      _ = c.length * (3 * M + 10) := by ring
  have hmem_len : ∀ {x : BWord} {xs : List BWord}, x ∈ xs → x.length ≤ (encodePairList xs).length := by
    intro x xs hx; induction xs with | nil => cases hx | cons y ys ih =>
      simp only [encodePairList, pairWord_length, List.mem_cons] at hx ⊢
      rcases hx with rfl | hy
      · omega
      · have := ih hy; omega
  have hidx_bnd : ∀ (ss : List (DAGResStep M)) (prev : List (Clause M)),
      dagStepsValid cnf prev ss = true → ∀ st ∈ ss, match st with
        | .axiomClause c => c ∈ cnf | .weaken idx _ => idx < prev.length + ss.length
        | .resolve _ iL iR _ => iL < prev.length + ss.length ∧ iR < prev.length + ss.length := by
    intro ss; induction ss with
    | nil => intro _ _ _ h; cases h
    | cons st rest ih =>
        intro prev hv x hx; simp only [dagStepsValid, Bool.and_eq_true] at hv
        rcases List.mem_cons.mp hx with rfl | hm
        · cases x with
          | axiomClause c => exact of_decide_eq_true hv.1
          | weaken idx _ =>
              dsimp only [DAGResStep.isValid] at hv; rcases hg : prev[idx]? with _ | c₀
              · simp [hg] at hv
              · have := (List.getElem?_eq_some_iff.mp hg).1; simp only [List.length_cons]; omega
          | resolve v iL iR _ =>
              dsimp only [DAGResStep.isValid] at hv
              rcases hL : prev[iL]? with _ | cL <;> rcases hR : prev[iR]? with _ | cR <;> simp [hL, hR] at hv
              have := (List.getElem?_eq_some_iff.mp hL).1; have := (List.getElem?_eq_some_iff.mp hR).1
              simp only [List.length_cons]; omega
        · have hr := ih (prev ++ [st.clause]) hv.2 x hm
          simp only [List.length_append, List.length_cons, List.length_nil] at hr ⊢
          cases x <;> simp_all <;> omega
  let W_step := 2 * M * (3 * M + 10); let B := 4 * D.size + (encodeCNFW cnf).length + W_step + 2 * M + 20
  have hall : ∀ st ∈ (dedupDAGProof D).steps, (encodeStepW st).length ≤ B := fun st hst => by
    obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
    have hi := hidx_bnd D.steps [] D.valid st₀ hst₀; simp only [List.length_nil, Nat.zero_add] at hi
    cases st₀ with
    | axiomClause c =>
        have hcl := hmem_len (List.mem_map_of_mem hi : encodeClauseW c ∈ cnf.map encodeClauseW)
        dsimp only [dedupDAGStep, encodeStepW]; rw [pairWord_length, List.length_singleton]
        change 2 * 1 + (encodeClauseW c).length + 1 ≤ B; dsimp only [B, encodeCNFW] at *; omega
    | weaken idx c =>
        have hcl : (encodeClauseW c.dedup).length ≤ W_step :=
          le_trans (henc_cl c.dedup) (Nat.mul_le_mul_right (3 * M + 10) (hcl_dedup c))
        dsimp only [dedupDAGStep, encodeStepW]
        rw [pairWord_length, pairWord_length, List.length_cons, List.length_singleton, unary_length]
        have : idx < D.size := hi; dsimp only [B]; omega
    | resolve v iL iR c =>
        have hcl : (encodeClauseW c.dedup).length ≤ W_step :=
          le_trans (henc_cl c.dedup) (Nat.mul_le_mul_right (3 * M + 10) (hcl_dedup c))
        dsimp only [dedupDAGStep, encodeStepW]
        simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
        have hsz_eq : D.steps.length = D.size := rfl; have := v.isLt; have := hi.1; have := hi.2
        dsimp only [W_step] at hcl ⊢; dsimp only [B]; omega
  have hlen := encodePairList_length_le ((dedupDAGProof D).steps.map encodeStepW)
  have hsum : (((dedupDAGProof D).steps.map encodeStepW).map List.length).sum ≤ D.size * B := by
    have haux : ∀ ss : List (DAGResStep M), (∀ x ∈ ss, (encodeStepW x).length ≤ B) →
        ((ss.map encodeStepW).map List.length).sum ≤ ss.length * B := fun ss hs => by
      induction ss with | nil => simp | cons st rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have := hs st List.mem_cons_self; have := ih fun x hx => hs x (List.mem_cons_of_mem st hx); omega
    simpa [dedupDAGProof, DAGResProof.size] using haux (dedupDAGProof D).steps hall
  have hsz : ((dedupDAGProof D).steps.map encodeStepW).length = D.size := by simp [dedupDAGProof, DAGResProof.size]
  rw [hsz] at hlen; have h3 := Nat.mul_le_mul_left 3 hsum; rw [← Nat.mul_assoc] at h3
  dsimp only [B, W_step] at h3; omega

private theorem encodeCNFW_length_le_encodeFormula {n : Nat} (cnf : CNF n) :
    (encodeCNFW cnf).length ≤ 5 * (encodeFormula cnf.toFormula).length := by
  have hcl : ∀ c : Clause n,
      (encodeClauseW c).length ≤ 2 * (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length := by
    intro c; induction c with
    | nil => simp [encodeClauseW, encodePairList, PigeonholeTreeResolution.Clause.toFormula, encodeBody]
    | cons lt rest ih =>
        have hlt_len : 2 * (encodeLitW lt).length + 2 ≤ 2 * (encodeBody lt.toFormula).length + 4 := by
          cases hs : lt.sign <;>
            simp [encodeLitW, pairWord_length, PigeonholeTreeResolution.Lit.toFormula, hs, encodeBody] <;> omega
        have hbody : (encodeBody (PigeonholeTreeResolution.Clause.toFormula (lt :: rest))).length =
            8 + (encodeBody lt.toFormula).length +
              (encodeBody (PigeonholeTreeResolution.Clause.toFormula rest)).length := by
          simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula, encodeBody]; omega
        simp only [encodeClauseW, List.map_cons, encodePairList, pairWord_length]
        dsimp only [encodeClauseW] at ih; omega
  have hcnf : ∀ cs : CNF n,
      (encodeCNFW cs).length ≤ 5 * (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)).length := by
    intro cs; induction cs with
    | nil => simp [encodeCNFW, encodePairList, PigeonholeTreeResolution.CNF.toFormula, encodeBody]
    | cons c rest ih =>
        have hc := hcl c; have hge : 2 ≤ (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length :=
          SATCertificate.encodeBody_length_ge_two _
        have hfb : (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: rest))).length =
            2 + (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length +
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula rest)).length := by
          simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody]; omega
        simp only [encodeCNFW, List.map_cons, encodePairList, pairWord_length] at ih ⊢; omega
  have := hcnf cnf; simp only [encodeFormula, List.length_append]; omega

private theorem encodeCNFW_bussYolcuTranslate_length_le {n h : Nat} (cnf : CNF n) :
    (encodeCNFW (bussYolcuTranslate cnf h)).length ≤
      5 * (encodeFormula cnf.toFormula).length + 100 * (h * max 1 n) ^ 2 := by
  have happ : ∀ xs ys : List BWord,
      (encodePairList (xs ++ ys)).length = (encodePairList xs).length + (encodePairList ys).length := by
    intro xs ys
    induction xs with
    | nil => simp [encodePairList]
    | cons x _ ih => simp [encodePairList, pairWord_length, ih]; omega
  have hbase_le : (encodeCNFW (liftCNFBase h cnf)).length ≤ 5 * (encodeFormula cnf.toFormula).length := by
    cases h with
    | zero => simp [liftCNFBase, encodeCNFW, encodePairList]
    | succ h' =>
        have heq : encodeCNFW (liftCNFBase (h' + 1) cnf) = encodeCNFW cnf := by
          dsimp only [encodeCNFW, liftCNFBase]; congr 1; simp only [List.map_map]
          refine List.map_congr_left fun c _ => ?_
          dsimp only [Function.comp_def, encodeClauseW, liftClauseAt]; congr 1; simp only [List.map_map]
          refine List.map_congr_left fun lt _ => by simp [encodeLitW, liftLitAt, byVar]
        rw [heq]; exact encodeCNFW_length_le_encodeFormula cnf
  have heqv_len : (bussYolcuEquivClauses n h).length ≤ 2 * (h * max 1 n) := by
    have hfm : ∀ {α β : Type} (f : α → List β) (k : Nat) (xs : List α),
        (∀ x ∈ xs, (f x).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k := by
      intro α β f k xs hx; induction xs with
      | nil => simp
      | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := hx x List.mem_cons_self; have := ih fun y hy => hx y (List.mem_cons_of_mem x hy); omega
    dsimp only [bussYolcuEquivClauses]
    have h1 := hfm (fun ℓ : Fin h =>
      if hℓ : ℓ.val + 1 < h then
        (List.finRange n).flatMap fun v => [equivPosClause h ℓ.val hℓ v, equivNegClause h ℓ.val hℓ v]
      else []) (2 * max 1 n) (List.finRange h) fun ℓ _ => by
      split_ifs with hℓ
      · have h2 := hfm (fun v : Fin n => [equivPosClause h ℓ.val hℓ v, equivNegClause h ℓ.val hℓ v])
          2 (List.finRange n) fun _ _ => by simp
        rw [List.length_finRange] at h2; have hn : n * 2 ≤ 2 * max 1 n := by have := Nat.le_max_right 1 n; omega
        exact le_trans h2 hn
      · simp
    rw [List.length_finRange] at h1; have h2m : h * (2 * max 1 n) = 2 * (h * max 1 n) := by ring
    omega
  have heqv_cl : ∀ c ∈ bussYolcuEquivClauses n h, (encodeClauseW c).length ≤ 4 * (h * max 1 n) + 20 := by
    intro c hc; dsimp only [bussYolcuEquivClauses] at hc; obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hc
    split_ifs at hℓ with hlt
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hℓ
      have hvar_lt : ∀ w : Fin (h * n), w.val < h * max 1 n := fun w =>
        Nat.lt_of_lt_of_le w.isLt (Nat.mul_le_mul_left h (Nat.le_max_right _ _))
      have h2l : ∀ l1 l2 : Lit (h * n), (encodeClauseW [l1, l2]).length ≤ 4 * (h * max 1 n) + 20 := fun l1 l2 => by
        have h1 := hvar_lt l1.var; have h2 := hvar_lt l2.var
        simp only [encodeClauseW, List.map_cons, List.map_nil, encodePairList, pairWord_length,
          encodeLitW, List.length_singleton, List.length_nil, unary_length]; omega
      rcases List.mem_cons.mp hv with rfl | hv2
      · exact h2l _ _
      · obtain rfl := List.mem_singleton.mp hv2; exact h2l _ _
    · cases hℓ
  have hpl_bnd : ∀ (cs : CNF (h * n)) (B : Nat), (∀ c ∈ cs, (encodeClauseW c).length ≤ B) →
      (encodeCNFW cs).length ≤ cs.length * (2 * B + 2) := fun cs B hB => by
    induction cs with | nil => simp [encodeCNFW, encodePairList] | cons c rest ih =>
      have h1 := hB c List.mem_cons_self; have h2 := ih fun x hx => hB x (List.mem_cons_of_mem c hx)
      simp only [encodeCNFW, List.map_cons, encodePairList, pairWord_length, List.length_cons,
        Nat.mul_add, Nat.add_mul, Nat.one_mul] at h2 ⊢; omega
  have heqv_enc := hpl_bnd (bussYolcuEquivClauses n h) (4 * (h * max 1 n) + 20) heqv_cl
  have hM1 : h * max 1 n ≤ (h * max 1 n) ^ 2 := by
    rcases Nat.eq_zero_or_pos (h * max 1 n) with hm | hm
    · simp [hm]
    · rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hm
  have heqv_le : (encodeCNFW (bussYolcuEquivClauses n h)).length ≤ 100 * (h * max 1 n) ^ 2 := by
    let M := h * max 1 n
    have hmul : (bussYolcuEquivClauses n h).length * (2 * (4 * M + 20) + 2) ≤ (2 * M) * (2 * (4 * M + 20) + 2) :=
      Nat.mul_le_mul_right _ heqv_len
    have heq : (2 * M) * (2 * (4 * M + 20) + 2) = 16 * M ^ 2 + 84 * M := by rw [Nat.pow_two]; ring
    have h1 := le_trans heqv_enc (heq ▸ hmul); dsimp only [M] at h1; omega
  have hsplit : (encodeCNFW (bussYolcuTranslate cnf h)).length =
      (encodeCNFW (liftCNFBase h cnf)).length + (encodeCNFW (bussYolcuEquivClauses n h)).length := by
    simp only [encodeCNFW, bussYolcuTranslate, List.map_append]; exact happ _ _
  rw [hsplit]; exact Nat.add_le_add hbase_le heqv_le

/-- **Buss–Yolcu (*IPL* 2024) Uniform Effective Simulation (`bussYolcu_effSimVia_regularRes`):**
`regularResVerifier` effectively simulates `dagResVerifier` via the single deterministic
polynomial-time transformation `bussYolcuTransformW` (`EffSimVia regularResVerifier dagResVerifier
bussYolcuTransformW`). -/
theorem bussYolcu_effSimVia_regularRes :
    EffSimVia regularResVerifier dagResVerifier bussYolcuTransformW := by
  refine ⟨core_bussYolcuTransformW, bussYolcuTransformW_preserves_coSatWord, 60000, 7, ?_⟩
  intro x u ⟨pf, hpf_len, hpf_acc⟩
  have hnoncan_passthrough : ∀ y : BWord,
      (∀ n' (cnf' : CNF n'), y ≠ encodeFormula cnf'.toFormula) →
      bussYolcuTransformW (pairProof y u) = y := fun y hy => by
    dsimp only [bussYolcuTransformW]; simp only [pairFst_pairProof, pairSnd_pairProof]
    by_cases hguard : (checkRawCNFW (fstWord (canonExtractCNFW y)) (sndWord (canonExtractCNFW y)) &&
        (y == encodeCanonicalFormulaW (fstWord (canonExtractCNFW y)) (sndWord (canonExtractCNFW y)))) = true
    · simp only [hguard, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hguard
      obtain ⟨n', cnf', hnW, hcnfW⟩ := checkRawCNFW_iff.mp hguard.1
      have hye : y = encodeFormula cnf'.toFormula := by rw [hguard.2, hnW, hcnfW, encodeCanonicalFormulaW_eq]
      exact False.elim (hy n' cnf' hye)
    · simp [hguard]
  rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
  · have hx_pt : bussYolcuTransformW (pairProof x u) = x :=
      hnoncan_passthrough x fun n' cnf' heq => by
        rw [heq, SATCertificate.decodeFormula_encodeFormula] at hdec; cases hdec
    refine ⟨pf, ?_, ?_⟩
    · have hN : u.length ≤ (x.length + u.length + 1) ^ 7 := by
        calc u.length ≤ x.length + u.length + 1 := by omega
          _ = (x.length + u.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have h1 : 1 ≤ (x.length + u.length + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos _); omega
    · rw [hx_pt]; simp [regularResVerifier, OptimalProofSystems.systemToVerifier_accepts, hdec]
  · have hxeq : x = encodeFormula φ := SATCertificate.decodeFormula_sound hdec; subst hxeq
    by_cases hcan : isCanonicalCNFWord (encodeFormula φ) = true
    · obtain ⟨cnf, rfl⟩ := isCanonicalCNFWord_sound hcan; rw [bussYolcuTransformW_encode_cnf cnf u]
      obtain ⟨D₀, hD₀_sz⟩ := dagResVerifier_accepts_cnf_sound hpf_acc
      obtain ⟨D, hwf, hD_sz⟩ := elimTautAndWeaken D₀; let h := max 1 u.length
      have hD_le_h : D.size ≤ h := le_trans hD_sz (le_trans hD₀_sz (le_trans hpf_len (Nat.le_max_right _ _)))
      let LD := (canonicalDAGLevels D hwf).weakenMax hD_le_h
      obtain ⟨π₀, hπ₀_sz⟩ := bussYolcu_dagRes_to_regularRes_anyN LD; let π := dedupRegularProof π₀
      obtain ⟨pf', hpf'_len, hpf'_acc⟩ := regularResVerifier_complete_cnf (bussYolcuTranslate cnf h) π
      refine ⟨pf', ?_, hpf'_acc⟩
      have henc_step := dedupDAGProof_encode_length_le π₀.toDAGResProof
      have hπ₀_eq : (dedupDAGProof π₀.toDAGResProof).steps = π.steps := rfl; rw [hπ₀_eq] at henc_step
      let N := (encodeFormula cnf.toFormula).length + u.length + 1; have hN1 : 1 ≤ N := by omega
      have hNp : ∀ {a b : Nat}, a ≤ b → N ^ a ≤ N ^ b := fun hab => Nat.pow_le_pow_right hN1 hab
      have hNp1 : ∀ {b : Nat}, 1 ≤ b → N ≤ N ^ b := fun hb => le_trans (Nat.pow_one N).symm.le (hNp hb)
      have hn_N : n ≤ N := by simp [N, encodeFormula, unary_length]; omega
      have hh_N : h ≤ N := by dsimp only [h, N]; omega
      have hmax_n : max 1 n ≤ N := by cases le_total 1 n <;> simp_all
      have hhn : h * n ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hh_N hn_N
      have hhm : h * max 1 n ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hh_N hmax_n
      have hhm2 : (h * max 1 n) ^ 2 ≤ N ^ 4 := by have := Nat.pow_le_pow_left hhm 2; rwa [← Nat.pow_mul] at this
      have hM_sq : (h * n) * (3 * (h * n) + 10) ≤ 13 * N ^ 4 := by
        have h1 : 1 ≤ N ^ 2 := Nat.pow_pos hN1; have h3 : 3 * (h * n) + 10 ≤ 13 * N ^ 2 := by omega
        calc (h * n) * (3 * (h * n) + 10) ≤ N ^ 2 * (13 * N ^ 2) := Nat.mul_le_mul hhn h3
          _ = 13 * N ^ 4 := by ring
      have hπ_sz : π.size ≤ 6 * N ^ 3 := by
        have h0 : π.size ≤ 6 * h * max 1 n * h := by
          simpa [π, dedupRegularProof, dedupDAGProof, RegularResProof.size, DAGResProof.size] using
            le_trans hπ₀_sz (Nat.mul_le_mul_left _ hD_le_h)
        calc π.size ≤ 6 * h * max 1 n * h := h0
          _ ≤ 6 * N * N * N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hh_N) hmax_n) hh_N
          _ = 6 * N ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]; ring
      have hπ0_sz : π₀.toDAGResProof.size ≤ 6 * N ^ 3 := by
        simpa [π, dedupRegularProof, dedupDAGProof, RegularResProof.size, DAGResProof.size] using hπ_sz
      have hcnfh : (encodeCNFW (bussYolcuTranslate cnf h)).length ≤ 105 * N ^ 4 := by
        have htr := encodeCNFW_bussYolcuTranslate_length_le (h := h) cnf
        have h1N4 : N ≤ N ^ 4 := hNp1 (by decide)
        have hNlen : (encodeFormula cnf.toFormula).length ≤ N := by omega
        omega
      have hB : 4 * π₀.toDAGResProof.size + (encodeCNFW (bussYolcuTranslate cnf h)).length +
          2 * (h * n) * (3 * (h * n) + 10) + 2 * (h * n) + 20 ≤ 180 * N ^ 4 := by
        have hM2 : 2 * (h * n) * (3 * (h * n) + 10) ≤ 26 * N ^ 4 := by
          rw [Nat.mul_assoc]; have := Nat.mul_le_mul_left 2 hM_sq; omega
        have hN34 : N ^ 3 ≤ N ^ 4 := hNp (by decide); have hN24 : N ^ 2 ≤ N ^ 4 := hNp (by decide)
        have h14 : 1 ≤ N ^ 4 := Nat.pow_pos hN1; omega
      have henc_steps : (encodePairList (π.steps.map encodeStepW)).length ≤ 3250 * N ^ 7 := by
        have hmul : 3 * π₀.toDAGResProof.size * (4 * π₀.toDAGResProof.size +
            (encodeCNFW (bussYolcuTranslate cnf h)).length + 2 * (h * n) * (3 * (h * n) + 10) +
            2 * (h * n) + 20) ≤ (3 * (6 * N ^ 3)) * (180 * N ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hπ0_sz) hB
        have hpow34 : (3 * (6 * N ^ 3)) * (180 * N ^ 4) = 3240 * N ^ 7 := by
          rw [show (7 : Nat) = 3 + 4 from rfl, Nat.pow_add]; ring
        have h37 : N ^ 3 ≤ N ^ 7 := hNp (by decide); omega
      have h47 : N ^ 4 ≤ N ^ 7 := hNp (by decide); have h27 : N ^ 2 ≤ N ^ 7 := hNp (by decide)
      have h17 : 1 ≤ N ^ 7 := Nat.pow_pos hN1; change pf'.length ≤ 60000 * N ^ 7; omega
    · have hf_eq : bussYolcuTransformW (pairProof (encodeFormula φ) u) = encodeFormula φ :=
        hnoncan_passthrough (encodeFormula φ) fun n' cnf' heq => by
          rw [heq, isCanonicalCNFWord_encodeCanonical] at hcan; exact absurd rfl hcan
      refine ⟨pf, ?_, ?_⟩
      · have hN : u.length ≤ ((encodeFormula φ).length + u.length + 1) ^ 7 := by
          calc u.length ≤ (encodeFormula φ).length + u.length + 1 := by omega
            _ = ((encodeFormula φ).length + u.length + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
        have h1 : 1 ≤ ((encodeFormula φ).length + u.length + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos _); omega
      · rw [hf_eq, regularResVerifier_accepts_formula_iff]; rw [dagResVerifier_accepts_formula_iff] at hpf_acc
        dsimp only [checkRegularProofWord]; have hdag_u := hpf_acc; dsimp only [checkDAGProofWord] at hdag_u
        simp only [hcan, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hdag_u
        have htag_ne : (fstWord pf == [false]) = false := by rw [hdag_u.1]; rfl
        rw [htag_ne]; exact hpf_acc

/-- Existential effective simulation `EffSim regularResVerifier dagResVerifier`. -/
theorem bussYolcu_effSim_regularRes : EffSim regularResVerifier dagResVerifier :=
  ⟨bussYolcuTransformW, bussYolcu_effSimVia_regularRes⟩

/-- Wrapping `regularResVerifier` with `bussYolcuTransformW` standardly simulates `dagResVerifier`
(`optimalSimulates`). -/
theorem bussYolcu_wrap_optimalSimulates_dagRes :
    optimalSimulates
      (wrapEffVerifier regularResVerifier bussYolcuTransformW core_bussYolcuTransformW
        bussYolcuTransformW_preserves_coSatWord) dagResVerifier :=
  effSimVia_implies_wrap_optimalSimulates core_bussYolcuTransformW
    bussYolcuTransformW_preserves_coSatWord bussYolcu_effSimVia_regularRes

/-- Polynomial-boundedness transfer across `bussYolcu_effSimVia_regularRes`: if `dagResVerifier` is
polynomially bounded, then `wrapEffVerifier regularResVerifier ...` is polynomially bounded, `coSatWord`
is in `NP`, and `regularResVerifier` admits polynomial-size proofs on `bussYolcuTransformW` images. -/
theorem bussYolcu_effSim_preserves_polyBounded (hDAG : PolyBoundedProofs dagResVerifier) :
    PolyBoundedProofs (wrapEffVerifier regularResVerifier bussYolcuTransformW
      core_bussYolcuTransformW bussYolcuTransformW_preserves_coSatWord) ∧
    (∃ W : CookReckhowVerifier, PolyBoundedProofs W) ∧
    (∃ (cp kp cU kU : Nat), ∀ x : BWord, coSatWord x = true →
      ∃ π' : BWord, π'.length ≤ cU * (x.length + 1) ^ kU ∧
        regularResVerifier.accepts
          (bussYolcuTransformW (pairProof x (unaryOnes (cp * (x.length + 1) ^ kp)))) π' = true) :=
  effSim_preserves_polyBounded core_bussYolcuTransformW bussYolcuTransformW_preserves_coSatWord
    bussYolcu_effSimVia_regularRes hDAG

/-- Lower-bound transfer across `bussYolcu_effSimVia_regularRes` for any formula family `F`. -/
theorem bussYolcu_effPSim_transfers_superpoly_lb (F : Nat → BWord) :
    ((∃ cV kV : Nat, ∀ n : Nat,
        ∃ π : BWord, π.length ≤ cV * ((F n).length + 1) ^ kV ∧ dagResVerifier.accepts (F n) π = true) →
      ∃ cV kV cU kU : Nat, ∀ n : Nat,
        let G := bussYolcuTransformW (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))
        coSatWord G = coSatWord (F n) ∧
        ∃ π' : BWord, π'.length ≤ cU * ((F n).length + 1) ^ kU ∧
          regularResVerifier.accepts G π' = true) ∧
    ((∀ cV kV cU kU : Nat, ∃ n : Nat,
        ∀ π' : BWord, π'.length ≤ cU * ((F n).length + 1) ^ kU →
          regularResVerifier.accepts
            (bussYolcuTransformW (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))) π' =
            false) →
      ∀ cV kV : Nat, ∃ n : Nat,
        ∀ π : BWord, π.length ≤ cV * ((F n).length + 1) ^ kV → dagResVerifier.accepts (F n) π = false) :=
  effPSim_transfers_superpoly_lb bussYolcu_effSimVia_regularRes F

end EffectiveSimulation

/-! ## Section 4: `NP`-Hardness of Automating Regular Resolution (`Automatable regularResVerifier → P = NP`) -/

section AutomatabilityHardness

/-- Polynomial-size projection back from `U`-proofs of `f (pairProof Γ u)` to `DAGResProof Γ`. -/
def HasPolySizeProj (U : CookReckhowVerifier) (f : BWord → BWord) : Prop :=
  ∃ C D : Nat, ∀ {n : Nat} (Γ : CNF n) (u pf : BWord),
    U.accepts (f (pairProof (encodeFormula Γ.toFormula) u)) pf = true →
    ∃ π : DAGResProof Γ, π.size ≤ C * ((encodeFormula Γ.toFormula).length + u.length + pf.length + 1) ^ D

/-- Regular Resolution equipped with `bussYolcuTransformW` admits linear-size projection back to
`DAGResProof Γ` via `bussYolcu_project_to_dagRes`. -/
theorem regularRes_hasPolySizeProj : HasPolySizeProj regularResVerifier bussYolcuTransformW := by
  refine ⟨1, 1, fun {n} Γ u pf hacc => ?_⟩; rw [bussYolcuTransformW_encode_cnf Γ u] at hacc
  obtain ⟨π₀, hπ₀_sz⟩ := regularResVerifier_accepts_cnf_sound hacc
  by_cases hn : 0 < n
  · obtain ⟨D, hD_sz⟩ := bussYolcu_project_to_dagRes hn π₀.toDAGResProof
    refine ⟨D, le_trans hD_sz (le_trans hπ₀_sz ?_)⟩; simp; omega
  · have hn0 : n = 0 := by omega
    subst hn0
    have hunsat : Γ.Unsatisfiable :=
      (bussYolcuTranslate_unsat_iff (Nat.le_max_left 1 u.length) Γ).mp (dagRes_sound π₀.toDAGResProof)
    cases Γ with
    | nil => exfalso; have hf := hunsat Fin.elim0; simp [CNF.eval] at hf
    | cons c cs =>
        have hc : c = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt _ => Fin.elim0 lt.var
        refine ⟨{ steps := [.axiomClause []], valid := by simp [dagStepsValid, DAGResStep.isValid, hc]
                  nonempty := List.cons_ne_nil _ _, last_nil := rfl }, by simp [DAGResProof.size]⟩

/-- Exponential gap helper: `2 ^ (2 * M) * 3 ^ w ≤ 4 ^ w` whenever `5 * M ≤ w`. -/
theorem am_four_pow_ge {w M : Nat} (hw : 5 * M ≤ w) : 2 ^ (2 * M) * 3 ^ w ≤ 4 ^ w := by
  have hm : 2 ^ (2 * M) * 3 ^ (5 * M) ≤ 4 ^ (5 * M) := by
    have hb : 4 * 3 ^ 5 ≤ 4 ^ 5 := by decide
    have hs : 4 ^ M * (3 ^ 5) ^ M ≤ (4 ^ 5) ^ M := by
      clear hw; induction M with
      | zero => simp
      | succ m ih =>
          calc 4 ^ (m + 1) * (3 ^ 5) ^ (m + 1)
              = (4 * 3 ^ 5) * (4 ^ m * (3 ^ 5) ^ m) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
            _ ≤ 4 ^ 5 * (4 ^ 5) ^ m := Nat.mul_le_mul hb ih
            _ = (4 ^ 5) ^ (m + 1) := by rw [Nat.pow_succ]; ring
    have h4 : 2 ^ (2 * M) = 4 ^ M := by rw [Nat.pow_mul]
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hs; rwa [h4]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hw
  calc 2 ^ (2 * M) * 3 ^ (5 * M + r) = (2 ^ (2 * M) * 3 ^ (5 * M)) * 3 ^ r := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ 4 ^ (5 * M) * 4 ^ r := Nat.mul_le_mul hm (Nat.pow_le_pow_left (by decide) r)
    _ = 4 ^ (5 * M + r) := (Nat.pow_add ..).symm

/-- Exponential dominance helper: for every `(B, D)`, there exists `m ≥ 1` with `B * m ^ D < 2 ^ m`. -/
theorem am_exp_beats_poly (B D : Nat) : ∃ m : Nat, 1 ≤ m ∧ B * m ^ D < 2 ^ m := by
  have h2pow : ∀ x : Nat, x + 1 ≤ 2 ^ x := fun x => by
    induction x with | zero => decide | succ k ih => rw [Nat.pow_succ']; omega
  let k := B + 2 * D + 6; let m := 2 ^ k
  have hk_lt : 6 * (B + 1) * (D + 1) ^ 2 < m := by
    have hm_eq : m = 2 ^ 6 * 2 ^ B * 2 ^ D * 2 ^ D := by dsimp only [m, k]; simp only [Nat.pow_add]; ring
    have hmul : (B + 1) * (D + 1) ^ 2 ≤ 2 ^ B * (2 ^ D * 2 ^ D) := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (h2pow B) (Nat.mul_le_mul (h2pow D) (h2pow D))
    rw [hm_eq, Nat.mul_assoc 6, Nat.mul_assoc (2 ^ 6 * 2 ^ B), Nat.mul_assoc (2 ^ 6)]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide : 6 < 2 ^ 6) hmul
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  have hk_le : k ≤ 6 * (B + 1) * (D + 1) := by
    have h1 : 6 * (B + 1) * (D + 1) = 6 * B * D + 6 * B + 6 * D + 6 := by ring
    dsimp only [k]; omega
  have hsum_lt : B + D * k < m := by
    have hdk : B + D * k ≤ (D + 1) * k := by
      have : B ≤ k := by dsimp only [k]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (D + 1) * k ≤ 6 * (B + 1) * (D + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (D + 1) hk_le
      have hsq : (D + 1) * (6 * (B + 1) * (D + 1)) = 6 * (B + 1) * (D + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_left_comm (D + 1), Nat.mul_assoc]
      omega
    exact lt_of_le_of_lt (le_trans hdk hle) hk_lt
  refine ⟨m, Nat.pow_pos (by decide : 0 < 2), ?_⟩
  have hp : m ^ D = 2 ^ (D * k) := by dsimp only [m]; rw [← Nat.pow_mul, Nat.mul_comm]
  have h1 : B * m ^ D < 2 ^ B * m ^ D := Nat.mul_lt_mul_of_pos_right (h2pow B) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hmD : B * m ^ D < 2 ^ (B + D * k) := by
    calc B * m ^ D < 2 ^ B * m ^ D := h1
      _ = 2 ^ B * 2 ^ (D * k) := by rw [hp]
      _ = 2 ^ (B + D * k) := (Nat.pow_add 2 B (D * k)).symm
  exact lt_of_lt_of_le hmD (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) hsum_lt))

/-- Universal polynomial length and satisfiable `dagResVerifier` proof-size upper bounds for
`amReductionW Cw xs` in `P = (xs.length + 2) * (w + 1)`. -/
theorem amReductionW_poly_upper_bound :
    ∃ C_amp D_amp : Nat, 1 ≤ D_amp ∧ ∀ (Cw : Nat) (xs : BWord),
      ∀ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
        n₀ ≤ xs.length + 1 → F₀.length ≤ xs.length + 2 →
        binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) →
        clog2BoundW xs = unary kLog → 1 ≤ kLog →
        ∀ (hn : n₀ ≤ n₀ + ((Cw + 1) * kLog + (Cw + 1) * kLog + 20)),
          let w := (Cw + 1) * kLog; let n := n₀ + (w + w + 20); let F := liftCNF n hn F₀
          let P := (xs.length + 2) * (w + 1)
          (amReductionW Cw xs).length ≤ C_amp * P ^ D_amp ∧
          ((∃ α : Fin n → Bool, F.eval α = true) →
            ∃ pf : BWord, pf.length ≤ C_amp * P ^ D_amp ∧ dagResVerifier.accepts (amReductionW Cw xs) pf = true) := by
  obtain ⟨C_b, D_b, hCb⟩ := core_out_len_bound core_binWordToCNFW
  obtain ⟨C_r, D_r, hCr⟩ := core_out_len_bound (core_rrefCNFW core_fst (core_fst_of core_snd) (core_snd_of core_snd))
  obtain ⟨C_e, D_e, hCe⟩ := core_out_len_bound core_encodeCanonicalFormulaW
  let E_arg := max D_b 2; let D_rc := max (E_arg * D_r) 4; let E_mid := max D_rc 8
  let D_amp := max (D_e * D_rc + 1) (6 + E_mid)
  let C_M := 2 * 528 * 22 + 528 * 23 + 528 * 2 + 2 * 528 * 529 + 528
  let C_S := 14 * 529 ^ 2 * 23 ^ 2 + 3 * 529 * 2 + 20 * 529
  let C_rc := (C_r + 1) * (1500 + C_b) ^ D_r; let C_x := (C_e + 1) * (2 * C_M + C_rc + 10) ^ D_e
  let C_mid := 4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20
  let C_pf := 24 * C_S * C_mid + 8 * C_S + 8 * C_rc + 4 * C_M + 32; let C_amp := max C_x C_pf
  refine ⟨C_amp, D_amp, by omega, fun Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn => ?_⟩
  let w := (Cw + 1) * kLog; let n := n₀ + (w + w + 20); let s := 24 * n * w
  let F := liftCNF n hn F₀; let P := (xs.length + 2) * (w + 1); have hw1 : 1 ≤ w := Nat.mul_pos (Nat.succ_pos _) hkLog1
  have hP4 : 4 ≤ P := by dsimp only [P]; exact le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
  have hP1 : 1 ≤ P := by omega
  have hP_pow : ∀ {a b : Nat}, a ≤ b → P ^ a ≤ P ^ b := fun hab => Nat.pow_le_pow_right hP1 hab
  have hxs_le : xs.length + 1 ≤ P := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  have hw_le : w ≤ P := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  have hn_le : n ≤ 22 * P := by dsimp only [n]; omega
  have hm_le : F.length ≤ P := by rw [liftCNF_length]; exact le_trans hF₀len (Nat.le_mul_of_pos_right _ (by omega))
  have hs_le : s ≤ 528 * P ^ 2 := by
    calc s = 24 * n * w := rfl
      _ ≤ 24 * (22 * P) * P := Nat.mul_le_mul (Nat.mul_le_mul_left 24 hn_le) hw_le
      _ = 528 * P ^ 2 := by rw [Nat.pow_two]; ring
  have hM_le : rrefVarCount n F.length s ≤ C_M * P ^ 4 := by
    dsimp only [rrefVarCount, refVarCount]
    have hP12 : P ≤ P ^ 2 := Nat.le_self_pow (by omega) P; have hP2p : 1 ≤ P ^ 2 := Nat.pow_pos hP1
    have hP24 : P ^ 2 ≤ P ^ 4 := hP_pow (by omega)
    have hmul4 : ∀ {a A b B : Nat}, a ≤ A * P ^ 2 → b ≤ B * P ^ 2 → a * b ≤ A * B * P ^ 4 := by
      intro a A b B ha hb
      calc _ ≤ (A * P ^ 2) * (B * P ^ 2) := Nat.mul_le_mul ha hb
        _ = A * B * P ^ 4 := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]; ring
    have hs1 : s + 1 ≤ 529 * P ^ 2 := by omega
    have hsn := Nat.mul_le_mul_left 2 (hmul4 hs_le (le_trans hn_le (Nat.mul_le_mul_left 22 hP12)))
    have hsm := hmul4 hs_le (show F.length ≤ 1 * P ^ 2 by have := le_trans hm_le hP12; omega)
    have hss := Nat.mul_le_mul_left 2 (hmul4 hs_le hs1)
    have hsn1 := hmul4 hs_le (show n + 1 ≤ 23 * P ^ 2 by have := Nat.mul_le_mul_left 22 hP12; omega)
    have hsm1 := hmul4 hs_le (show F.length + 1 ≤ 2 * P ^ 2 by omega)
    have hs4 : s ≤ 528 * P ^ 4 := le_trans hs_le (Nat.mul_le_mul_left _ hP24)
    have hdist : C_M * P ^ 4 = 2 * (528 * 22 * P ^ 4) + 528 * 23 * P ^ 4 + 528 * 2 * P ^ 4 +
        2 * (528 * 529 * P ^ 4) + 528 * P ^ 4 := by dsimp only [C_M]; ring
    omega
  have hcnf0_le : (encodeCNFW F₀).length ≤ C_b * P ^ D_b := by
    have h1 : (encodeCNFW F₀).length ≤ (binWordToCNFW xs).length := by rw [hbc, pairWord_length]; omega
    exact le_trans h1 (le_trans (hCb xs) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxs_le _)))
  have hrc_len_le : (encodeCNFW (rrefCNF F s)).length ≤ C_rc * P ^ D_rc := by
    rw [← rrefCNFW_eq F s]; have h1 := hCr (pairWord (unary n) (pairWord (unary s) (encodeCNFW F)))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, unary_length] at h1
    have hP2 : P ^ 2 ≤ P ^ E_arg := hP_pow (le_max_right _ _)
    have hP1E : P ≤ P ^ E_arg := le_trans (Nat.le_self_pow (by omega) P) hP2
    have hPE : 1 ≤ P ^ E_arg := Nat.pow_pos hP1
    have hF_enc_len : (encodeCNFW F).length ≤ C_b * P ^ E_arg := by
      have hfeq : encodeCNFW F = encodeCNFW F₀ := encodeCNFW_liftCNF hn F₀; rw [hfeq]
      exact le_trans hcnf0_le (Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _)))
    have harg : 2 * (n + 1) + (2 * (s + 1) + (encodeCNFW F).length + 1) + 1 + 1 ≤ (1500 + C_b) * P ^ E_arg := by
      have := Nat.mul_le_mul_left 23 hP1E; have := Nat.mul_le_mul_left 529 hP2; rw [Nat.add_mul]; omega
    have hpow := Nat.pow_le_pow_left harg D_r; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hpow' : (2 * (n + 1) + (2 * (s + 1) + (encodeCNFW F).length + 1) + 1 + 1) ^ D_r ≤
        (1500 + C_b) ^ D_r * P ^ D_rc := le_trans hpow (Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _)))
    have h2 : C_r * ((1500 + C_b) ^ D_r * P ^ D_rc) ≤ C_rc * P ^ D_rc := by
      dsimp only [C_rc]; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (P ^ D_rc) (Nat.mul_le_mul_right _ (Nat.le_succ C_r))
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left C_r hpow')) h2
  have ham_canon : amReductionW Cw xs =
      encodeCanonicalFormulaW (unary (rrefVarCount n F.length s)) (encodeCNFW (rrefCNF F s)) := by
    dsimp only [amReductionW]; rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, unaryMulW_eq]
    have hnW : unaryAddW (unary n₀) (unaryAddW (unaryAddW (unary w) (unary w)) (unary 20)) = unary n := by
      simp only [unaryAddW_eq]; rfl
    have hsW : unaryMulW (unary 24) (unaryMulW (unary n) (unary w)) = unary s := by
      rw [unaryMulW_eq, unaryMulW_eq, ← Nat.mul_assoc]
    rw [hnW, hsW, ← encodeCNFW_liftCNF hn F₀]
    have hfl : pairListLenW (encodeCNFW F) = unary F.length := by
      dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
    rw [hfl, rrefVarCountW_eq, rrefCNFW_eq F s]
  have ham_eq : amReductionW Cw xs = encodeFormula (rrefCNF F s).toFormula := by
    rw [ham_canon, encodeCanonicalFormulaW_eq (rrefCNF F s)]
  constructor
  · rw [ham_canon]
    have h1 := hCe (pairWord (unary (rrefVarCount n F.length s)) (encodeCNFW (rrefCNF F s)))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, unary_length] at h1
    have hM_rc : rrefVarCount n F.length s ≤ C_M * P ^ D_rc :=
      le_trans hM_le (Nat.mul_le_mul_left _ (hP_pow (le_max_right _ _)))
    have hP_rc : 1 ≤ P ^ D_rc := Nat.pow_pos hP1
    have harg : 2 * (rrefVarCount n F.length s + 1) + (encodeCNFW (rrefCNF F s)).length + 1 + 1 ≤
        (2 * C_M + C_rc + 10) * P ^ D_rc := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]; omega
    have hpow := Nat.pow_le_pow_left harg D_e; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hDe : D_rc * D_e ≤ D_amp := by rw [Nat.mul_comm]; exact le_trans (Nat.le_add_right _ 1) (le_max_left _ _)
    have hx_le : (encodeCanonicalFormulaW (unary (rrefVarCount n F.length s))
          (encodeCNFW (rrefCNF F s))).length ≤ C_x * P ^ D_amp :=
      le_trans (le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) hpow))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left C_x (hP_pow hDe))
    exact le_trans hx_le (Nat.mul_le_mul_right _ (le_max_left _ _))
  · rintro ⟨α, hα⟩; obtain ⟨pf, hpf_len, hpf_acc⟩ := rref_sat_poly_bound F α hα s
    let S_pi := 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)
    have hSpi : S_pi ≤ C_S * P ^ 6 := by
      have hs1 : s + 1 ≤ 529 * P ^ 2 := by have : 1 ≤ P ^ 2 := Nat.pow_pos hP1; omega
      have hn1 : n + 1 ≤ 23 * P := by omega
      have hm1 : F.length + 1 ≤ 2 * P := by omega
      have ht1 : (s + 1) ^ 2 * (n + 1) ^ 2 ≤ (529 ^ 2 * 23 ^ 2) * P ^ 6 := by
        have hp1 := Nat.pow_le_pow_left hs1 2; rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
        have hp2 := Nat.pow_le_pow_left hn1 2; rw [Nat.mul_pow] at hp2; have hmul := Nat.mul_le_mul hp1 hp2
        rwa [Nat.mul_assoc (529 ^ 2), Nat.mul_left_comm (P ^ 4) (23 ^ 2),
          ← Nat.mul_assoc (529 ^ 2), ← Nat.pow_add] at hmul
      have ht2 : (s + 1) * (F.length + 1) ≤ (529 * 2) * P ^ 6 := by
        have ht := Nat.mul_le_mul hs1 hm1
        rw [Nat.mul_assoc 529, Nat.mul_left_comm (P ^ 2) 2, ← Nat.pow_succ, ← Nat.mul_assoc 529] at ht
        exact le_trans ht (Nat.mul_le_mul_left _ (hP_pow (show 3 ≤ 6 by decide)))
      have ht3 : s + 1 ≤ 529 * P ^ 6 := le_trans hs1 (Nat.mul_le_mul_left _ (hP_pow (show 2 ≤ 6 by decide)))
      have h1 : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 ≤ 14 * (529 ^ 2 * 23 ^ 2) * P ^ 6 := by
        rw [Nat.mul_assoc, Nat.mul_assoc 14]; exact Nat.mul_le_mul_left 14 ht1
      have h2 : 3 * (s + 1) * (F.length + 1) ≤ 3 * (529 * 2) * P ^ 6 := by
        rw [Nat.mul_assoc, Nat.mul_assoc 3]; exact Nat.mul_le_mul_left 3 ht2
      have h3 : 20 * (s + 1) ≤ 20 * 529 * P ^ 6 := by rw [Nat.mul_assoc 20]; exact Nat.mul_le_mul_left 20 ht3
      have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc 14, ← Nat.mul_assoc 3] at hsum; exact hsum
    have hM8 : rrefVarCount n F.length s * (3 * rrefVarCount n F.length s + 10) ≤ C_M * (3 * C_M + 10) * P ^ 8 := by
      have h3M : 3 * rrefVarCount n F.length s + 10 ≤ (3 * C_M + 10) * P ^ 4 := by
        have : 1 ≤ P ^ 4 := Nat.pow_pos hP1; rw [Nat.add_mul, Nat.mul_assoc]; omega
      have hmul := Nat.mul_le_mul hM_le h3M
      rwa [Nat.mul_assoc C_M, Nat.mul_left_comm (P ^ 4) (3 * C_M + 10), ← Nat.mul_assoc C_M, ← Nat.pow_add] at hmul
    have hPmid : 1 ≤ P ^ E_mid := Nat.pow_pos hP1
    have h6_emid : 6 ≤ E_mid := le_trans (by decide) (le_max_right _ _)
    have h4_emid : 4 ≤ E_mid := le_trans (by decide) (le_max_right _ _)
    have hmid : 4 * S_pi + (encodeCNFW (rrefCNF F s)).length +
        2 * rrefVarCount n F.length s * (3 * rrefVarCount n F.length s + 10) +
        2 * rrefVarCount n F.length s + 20 ≤ C_mid * P ^ E_mid := by
      have hm1 := le_trans hSpi (Nat.mul_le_mul_left _ (hP_pow h6_emid))
      have hm2 : (encodeCNFW (rrefCNF F s)).length ≤ C_rc * P ^ E_mid :=
        le_trans hrc_len_le (Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _)))
      have hm3 : 2 * rrefVarCount n F.length s * (3 * rrefVarCount n F.length s + 10) ≤
          2 * (C_M * (3 * C_M + 10) * P ^ E_mid) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (le_trans hM8 (Nat.mul_le_mul_left _ (hP_pow (le_max_right _ _))))
      have hm4 := le_trans hM_le (Nat.mul_le_mul_left _ (hP_pow h4_emid))
      have hd : C_mid * P ^ E_mid = 4 * (C_S * P ^ E_mid) + C_rc * P ^ E_mid +
          2 * (C_M * (3 * C_M + 10) * P ^ E_mid) + 2 * (C_M * P ^ E_mid) + 20 * P ^ E_mid := by dsimp only [C_mid]; ring
      omega
    have hprod : 3 * S_pi * (4 * S_pi + (encodeCNFW (rrefCNF F s)).length +
          2 * rrefVarCount n F.length s * (3 * rrefVarCount n F.length s + 10) +
          2 * rrefVarCount n F.length s + 20) ≤ 3 * C_S * C_mid * P ^ D_amp := by
      have h3S : 3 * S_pi ≤ 3 * C_S * P ^ 6 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hSpi
      calc _ ≤ (3 * C_S * P ^ 6) * (C_mid * P ^ E_mid) := Nat.mul_le_mul h3S hmid
        _ = 3 * C_S * C_mid * P ^ (6 + E_mid) := by rw [Nat.pow_add]; ring
        _ ≤ 3 * C_S * C_mid * P ^ D_amp := Nat.mul_le_mul_left _ (hP_pow (le_max_right _ _))
    have hPamp : 1 ≤ P ^ D_amp := Nat.pow_pos hP1
    have h6_amp : 6 ≤ D_amp := le_trans (Nat.le_add_right 6 E_mid) (le_max_right _ _)
    have hrc_amp : D_rc ≤ D_amp := le_trans (le_max_left _ _) (le_trans (Nat.le_add_left E_mid 6) (le_max_right _ _))
    have h4_amp : 4 ≤ D_amp := le_trans (le_max_right _ _) hrc_amp
    have hSa := le_trans hSpi (Nat.mul_le_mul_left _ (hP_pow h6_amp))
    have hrca := le_trans hrc_len_le (Nat.mul_le_mul_left _ (hP_pow hrc_amp))
    have hMa := le_trans hM_le (Nat.mul_le_mul_left _ (hP_pow h4_amp))
    have hdist : C_pf * P ^ D_amp = 8 * (3 * C_S * C_mid * P ^ D_amp) + 8 * (C_S * P ^ D_amp) +
        8 * (C_rc * P ^ D_amp) + 4 * (C_M * P ^ D_amp) + 32 * P ^ D_amp := by dsimp only [C_pf]; ring
    change pf.length ≤ _ at hpf_len; dsimp only [S_pi] at hprod hSa
    have hle_pf : pf.length ≤ C_pf * P ^ D_amp := by omega
    exact ⟨pf, le_trans hle_pf (Nat.mul_le_mul_right _ (le_max_right _ _)), ham_eq ▸ hpf_acc⟩

private theorem core_pBudget (C E Cw : Nat) :
    CorePolyTimeFn (fun xs => List.replicate (C * ((xs.length + 2) *
        ((unaryMulW (unary (Cw + 1)) (clog2BoundW xs)).tail.length + 1)) ^ E) true) := by
  have hbX : CorePolyTimeFn (fun xs => List.replicate (C * ((true :: xs).length + 1) ^ E) true) :=
    core_comp (core_polyBudget C E) (core_consBit_of core_id true)
  have hhw : CorePolyTimeFn (fun xs => unaryMulW (unary (Cw + 1)) (clog2BoundW xs)) :=
    core_unaryMul_of (core_const (unary (Cw + 1))) core_clog2BoundW
  have hbW : CorePolyTimeFn (fun xs =>
      List.replicate (1 * ((unaryMulW (unary (Cw + 1)) (clog2BoundW xs)).tail.length + 1) ^ E) true) :=
    core_comp (core_polyBudget 1 E) (core_tailW_of hhw)
  refine (core_unaryLenMul hbX hbW).of_eq fun xs => ?_
  simp only [List.length_replicate, Nat.one_mul, List.length_cons, Nat.mul_assoc, ← Nat.mul_pow]

/-- **Black-Box Effective Simulation + Projection Automatability Hardness Theorem
(`automatable_via_effSim_and_proj_is_np_hard`):**
any Cook–Reckhow verifier `U` that effectively simulates `dagResVerifier` via `f` (`EffSimVia U
dagResVerifier f`), admits polynomial-size projection back to `DAGResProof` (`HasPolySizeProj U f`),
and is `Automatable U` collapses `P = NP` (`SATCertificate.InP SATCertificate.satWord`). -/
theorem automatable_via_effSim_and_proj_is_np_hard {U : CookReckhowVerifier} {f : BWord → BWord}
    (hEff : EffSimVia U dagResVerifier f) (hProj : HasPolySizeProj U f) (hAuto : Automatable U) :
    SATCertificate.InP SATCertificate.satWord := by
  apply inP_satWordBin_iff_inP_satWord.mp
  obtain ⟨hf, _, c_e, k_e, hsim⟩ := hEff; obtain ⟨C_f, D_f, hCf⟩ := core_out_len_bound hf
  obtain ⟨C_p, D_p, hProj_spec⟩ := hProj; obtain ⟨prog, c_a, k_a, hauto⟩ := hAuto
  obtain ⟨C_am, D_am, _, h_amp⟩ := amReductionW_poly_upper_bound
  let E₁ := max D_am 1; let C_pf := c_e * (2 * C_am + 1) ^ k_e; let E_pf := k_e * E₁
  let C_y := C_f * (4 * C_am + 2) ^ D_f; let E_y := D_f * E₁; let E_arg := max E_y (max E_pf E₁)
  let C_tot := c_a * (C_y + C_pf + 1) ^ k_a + 1; let E_tr := max (k_a * E_arg) E_arg
  let D_T := max (D_p * E_tr) 1; let C_fin := C_p * (2 * C_am + C_y + C_tot + 3) ^ D_p
  let B_c := 2 * C_fin * (10 * D_T + 11) ^ D_T
  obtain ⟨m₀, hm₀1, hm₀_pow⟩ := am_exp_beats_poly B_c D_T
  let C_mult := 2 * D_T + m₀ + 1; let Cw := 5 * C_mult - 1
  have hCw_succ : Cw + 1 = 5 * C_mult := by dsimp only [Cw, C_mult]; omega
  let uW : BWord → BWord := fun xs => List.replicate (C_am * ((xs.length + 2) *
    ((unaryMulW (unary (Cw + 1)) (clog2BoundW xs)).tail.length + 1)) ^ E₁) true
  let xFn : BWord → BWord := amReductionW Cw; let yFn : BWord → BWord := fun xs => f (pairProof (xFn xs) (uW xs))
  let budW : BWord → BWord := fun xs => List.replicate (C_tot * ((xs.length + 2) *
    ((unaryMulW (unary (Cw + 1)) (clog2BoundW xs)).tail.length + 1)) ^ E_tr) true
  let pfRun : BWord → BWord := fun xs => (evalTransducer prog (yFn xs) ((budW xs).length + 1)).getD []
  let D_dec : BWord → Bool := fun xs => U.accepts (yFn xs) (pfRun xs)
  have huW : CorePolyTimeFn uW := core_pBudget C_am E₁ Cw
  have hyFn : CorePolyTimeFn yFn := core_comp hf (core_pairProof_of (core_amReductionW Cw) huW)
  have hbud : CorePolyTimeFn budW := core_pBudget C_tot E_tr Cw
  have hpfRun : CorePolyTimeFn pfRun := core_evalTransducerBounded hbud hyFn prog
  have hD_core : CorePolyTimeFn (fun xs => [D_dec xs]) :=
    (core_runTotalBMProgBool U.total (core_pairProof_of hyFn hpfRun)).of_eq fun xs => by
      dsimp only [D_dec, ClockedVerifierFor.accepts]
      cases BinaryMachine.evaluate U.prog (pairProof (yFn xs) (pfRun xs))
        (U.c * ((pairProof (yFn xs) (pfRun xs)).length + 1) ^ U.k) with
      | none => rfl | some b => cases b <;> rfl
  have hD_inP : SATCertificate.InP D_dec := corePolyTimeFn_bool_to_inP hD_core
  suffices heq : D_dec = satWordBin by rwa [← heq]
  funext xs
  obtain ⟨n₀, F₀, kLog, hn₀1, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, _, hkLog_pow,
    hn_le, hw1, hn1, hs1, hs2, ham_eq, hsat_iff⟩ := amReductionW_spec Cw xs
  let w := (Cw + 1) * kLog; let n := n₀ + (w + w + 20); let s := 24 * n * w
  let F := liftCNF n hn_le F₀; let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hP_pow : ∀ {a b : Nat}, a ≤ b → P ^ a ≤ P ^ b := fun hab => Nat.pow_le_pow_right hP1 hab
  have hhw_eq : unaryMulW (unary (Cw + 1)) (clog2BoundW xs) = unary w := by rw [hkLogW, unaryMulW_eq]
  have hu_len : (uW xs).length = C_am * P ^ E₁ := by
    dsimp only [uW]; rw [List.length_replicate, hhw_eq, unary_tail_length]
  have hbud_len : (budW xs).length = C_tot * P ^ E_tr := by
    dsimp only [budW]; rw [List.length_replicate, hhw_eq, unary_tail_length]
  obtain ⟨hx_len, hsat_pf⟩ := h_amp Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn_le
  change (xFn xs).length ≤ C_am * P ^ D_am at hx_len
  have hx_E1 : (xFn xs).length ≤ C_am * P ^ E₁ := le_trans hx_len (Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _)))
  have hy_len : (yFn xs).length ≤ C_y * P ^ E_y := by
    have h1 := hCf (pairProof (xFn xs) (uW xs))
    have h2 : (pairProof (xFn xs) (uW xs)).length + 1 ≤ (4 * C_am + 2) * P ^ E₁ := by
      have hp := pairProof_length_add_one_le (xFn xs) (uW xs); have hPE1 : 1 ≤ P ^ E₁ := Nat.pow_pos hP1
      have h4 : (4 * C_am + 2) * P ^ E₁ = 2 * (C_am * P ^ E₁ + C_am * P ^ E₁ + P ^ E₁) := by ring
      rw [hu_len] at hp; omega
    have hpw := Nat.pow_le_pow_left h2 D_f; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E₁ D_f] at hpw
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left C_f hpw)) (by dsimp only [C_y, E_y]; rw [← Nat.mul_assoc])
  by_cases hsat : satWordBin xs = true
  · rw [hsat]; obtain ⟨β, hβ⟩ := hsat_iff.mp hsat; obtain ⟨pf_d, hpf_d_len, hpf_d_acc⟩ := hsat_pf ⟨β, hβ⟩
    change pf_d.length ≤ C_am * P ^ D_am at hpf_d_len
    have hpf_d_u : pf_d.length ≤ (uW xs).length := by
      rw [hu_len]; exact le_trans hpf_d_len (Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _)))
    obtain ⟨π', hπ'_len, hπ'_acc⟩ := hsim (xFn xs) (uW xs) ⟨pf_d, hpf_d_u, hpf_d_acc⟩
    have hπ'_bd : π'.length ≤ C_pf * P ^ E_pf := by
      have hPE1 : 1 ≤ P ^ E₁ := Nat.pow_pos hP1
      have hsum : (xFn xs).length + (uW xs).length + 1 ≤ (2 * C_am + 1) * P ^ E₁ := by
        have hs : (2 * C_am + 1) * P ^ E₁ = C_am * P ^ E₁ + C_am * P ^ E₁ + P ^ E₁ := by ring
        rw [hu_len]; omega
      have hpw := Nat.pow_le_pow_left hsum k_e; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E₁ k_e] at hpw
      exact le_trans hπ'_len (by dsimp only [C_pf, E_pf]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c_e hpw)
    obtain ⟨pf_out, hpf_out_acc, hpf_out_ev⟩ := hauto (yFn xs) π' hπ'_acc
    have hbud_le : c_a * ((yFn xs).length + π'.length + 1) ^ k_a ≤ (budW xs).length + 1 := by
      have hy_a : (yFn xs).length ≤ C_y * P ^ E_arg :=
        le_trans hy_len (Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _)))
      have hpi_a : π'.length ≤ C_pf * P ^ E_arg :=
        le_trans hπ'_bd (Nat.mul_le_mul_left _ (hP_pow (le_trans (le_max_left _ _) (le_max_right _ _))))
      have hPa : 1 ≤ P ^ E_arg := Nat.pow_pos hP1
      have hsum : (yFn xs).length + π'.length + 1 ≤ (C_y + C_pf + 1) * P ^ E_arg := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hpw := Nat.pow_le_pow_left hsum k_a; rw [Nat.mul_pow, ← Nat.pow_mul] at hpw
      have htr_le : k_a * E_arg ≤ E_tr := le_max_left _ _
      have hc1 : c_a * ((C_y + C_pf + 1) ^ k_a * P ^ (E_arg * k_a)) ≤ C_tot * P ^ E_tr := by
        rw [Nat.mul_comm E_arg k_a, ← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.le_succ _) (hP_pow htr_le)
      rw [hbud_len]; exact le_trans (Nat.mul_le_mul_left c_a hpw) (le_trans hc1 (Nat.le_succ _))
    have hev : evalTransducer prog (yFn xs) ((budW xs).length + 1) = some pf_out := by
      rw [evalTransducer_spec] at hpf_out_ev ⊢; obtain ⟨t, ht, fin, hex, ho⟩ := hpf_out_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    dsimp only [D_dec, pfRun]; rw [hev]; exact hpf_out_acc
  · have hnsat : satWordBin xs = false := Bool.eq_false_iff.mpr hsat; rw [hnsat]; by_contra hD_true
    have hD_t : D_dec xs = true := Bool.eq_true_of_not_eq_false hD_true
    have hunsat0 : ¬ ∃ α : Fin n₀ → Bool, F₀.eval α = true := fun h => by rw [hsat₀.mpr h] at hnsat; cases hnsat
    have hunsat : CNF.Unsatisfiable F := unsat_liftCNF_of_not_sat hn_le hunsat0
    have hacc_r : U.accepts (f (pairProof (encodeFormula (rrefCNF F s).toFormula) (uW xs))) (pfRun xs) = true := by
      simpa [D_dec, yFn, xFn, ham_eq] using hD_t
    obtain ⟨π, hπ_sz⟩ := hProj_spec (rrefCNF F s) (uW xs) (pfRun xs) hacc_r
    have hpf_len : (pfRun xs).length ≤ (yFn xs).length + ((budW xs).length + 1) + 1 := by
      dsimp only [pfRun]; cases hev : evalTransducer prog (yFn xs) ((budW xs).length + 1) with
      | none => simp | some out => exact evalTransducer_output_length_le hev
    have hpi_ub : π.size ≤ C_fin * P ^ D_T := by
      have hx_tr : (xFn xs).length ≤ C_am * P ^ E_tr := le_trans hx_E1 (Nat.mul_le_mul_left _
        (hP_pow (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))))
      have hu_tr : (uW xs).length ≤ C_am * P ^ E_tr := by
        rw [hu_len]; exact Nat.mul_le_mul_left _
          (hP_pow (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
      have hy_tr : (yFn xs).length ≤ C_y * P ^ E_tr :=
        le_trans hy_len (Nat.mul_le_mul_left _ (hP_pow (le_trans (le_max_left _ _) (le_max_right _ _))))
      have hP_tr : 1 ≤ P ^ E_tr := Nat.pow_pos hP1
      have harg : (encodeFormula (rrefCNF F s).toFormula).length + (uW xs).length + (pfRun xs).length + 1 ≤
          (2 * C_am + C_y + C_tot + 3) * P ^ E_tr := by
        have hx' : (encodeFormula (rrefCNF F s).toFormula).length ≤ C_am * P ^ E_tr := by
          simpa [xFn, ham_eq] using hx_tr
        have hdist_arg : (2 * C_am + C_y + C_tot + 3) * P ^ E_tr =
            C_am * P ^ E_tr + C_am * P ^ E_tr + C_y * P ^ E_tr + C_tot * P ^ E_tr + 3 * P ^ E_tr := by ring
        rw [hbud_len] at hpf_len; omega
      have hpw := Nat.pow_le_pow_left harg D_p; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E_tr D_p] at hpw
      exact le_trans hπ_sz (le_trans (Nat.mul_le_mul_left C_p hpw) (by
        dsimp only [C_fin]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hP_pow (le_max_left _ _))))
    have hlb := rref_unsat_size_lower_bound hn1 hw1 hs1 hs2 F hunsat π
    let M_exp := (2 * D_T + m₀) * kLog
    have hw_sub : 5 * M_exp ≤ w - 1 := by
      have h5k : 1 ≤ 5 * kLog := by omega
      have hweq : w = 5 * M_exp + 5 * kLog := by dsimp only [w, M_exp, C_mult]; rw [hCw_succ]; ring
      omega
    have hpow4 := am_four_pow_ge hw_sub
    have hexp_ge : m₀ + 2 * D_T * kLog ≤ 2 * M_exp := by
      have hm_k : m₀ ≤ m₀ * kLog := Nat.le_mul_of_pos_right m₀ hkLog1
      have hM_eq : 2 * M_exp = 2 * (2 * D_T * kLog) + 2 * (m₀ * kLog) := by dsimp only [M_exp]; ring
      omega
    have hX_pow : (xs.length + 2) ^ D_T ≤ 2 ^ (D_T * kLog) := by
      have h := Nat.pow_le_pow_left (le_of_lt hkLog_pow) D_T; rwa [← Nat.pow_mul, Nat.mul_comm] at h
    have hW_pow : (w + 1) ^ D_T ≤ (10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (D_T * kLog) := by
      have hw1_le : w + 1 ≤ ((10 * D_T + 11) * m₀) * kLog := by
        have h5 : 5 * (2 * D_T + m₀ + 1) = 10 * D_T + 5 * m₀ + 5 := by omega
        have hweq : w + 1 = (10 * D_T + 5 * m₀ + 5) * kLog + 1 := by
          dsimp only [w]; rw [hCw_succ]; dsimp only [C_mult]; rw [h5]
        have h10 : 10 * D_T ≤ 10 * D_T * m₀ := Nat.le_mul_of_pos_right _ hm₀1
        have h11 : 10 * D_T * m₀ + 11 * m₀ = (10 * D_T + 11) * m₀ := by rw [Nat.add_mul]
        have hcoeff : 10 * D_T + 5 * m₀ + 6 ≤ (10 * D_T + 11) * m₀ := by omega
        have hadd : (10 * D_T + 5 * m₀ + 5) * kLog + 1 ≤ (10 * D_T + 5 * m₀ + 6) * kLog :=
          le_trans (Nat.add_le_add_left hkLog1 _) (Nat.add_one_mul _ kLog).symm.le
        exact hweq ▸ le_trans hadd (Nat.mul_le_mul_right kLog hcoeff)
      have hk_2 : kLog ≤ 2 ^ kLog := by
        have : ∀ x : Nat, x + 1 ≤ 2 ^ x := fun x => by
          induction x with | zero => decide | succ y ih => rw [Nat.pow_succ']; omega
        exact le_trans (Nat.le_succ _) (this kLog)
      have hw_p := Nat.pow_le_pow_left (le_trans hw1_le (Nat.mul_le_mul_left _ hk_2)) D_T
      rwa [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kLog D_T] at hw_p
    have hP_pow_ub : P ^ D_T ≤ (10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog) := by
      dsimp only [P]; rw [Nat.mul_pow]; have h := Nat.mul_le_mul hX_pow hW_pow
      rwa [Nat.mul_left_comm (2 ^ (D_T * kLog)), ← Nat.pow_add, ← Nat.two_mul, ← Nat.mul_assoc 2 D_T kLog] at h
    have h2Cpi : 2 * π.size < 2 ^ (2 * M_exp) := by
      have h1 : 2 * π.size ≤ (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by
        have ha := Nat.mul_le_mul_left 2 (le_trans hpi_ub (Nat.mul_le_mul_left C_fin hP_pow_ub))
        have heq : 2 * (C_fin * ((10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog))) =
            (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by dsimp only [B_c]; simp only [Nat.mul_assoc]
        exact heq ▸ ha
      have h2 := Nat.mul_lt_mul_of_pos_right (k := 2 ^ (2 * D_T * kLog)) hm₀_pow (Nat.pow_pos (by decide))
      have h3 : 2 ^ m₀ * 2 ^ (2 * D_T * kLog) ≤ 2 ^ (2 * M_exp) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hexp_ge
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have hcontra : 2 * 3 ^ (w - 1) * π.size < 4 ^ (w - 1) := by
      rw [Nat.mul_right_comm]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2Cpi (Nat.pow_pos (by decide))) hpow4
    change 4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size at hlb; omega

/-- **Buss–Yolcu (*IPL* 2024) + Atserias–Müller (2020) Main Theorem (`automating_regularRes_is_np_hard`):**
if `regularResVerifier` is `Automatable`, then `P = NP` (`SATCertificate.InP SATCertificate.satWord`). -/
theorem automating_regularRes_is_np_hard (hAuto : Automatable regularResVerifier) :
    SATCertificate.InP SATCertificate.satWord :=
  automatable_via_effSim_and_proj_is_np_hard bussYolcu_effSimVia_regularRes regularRes_hasPolySizeProj hAuto

end AutomatabilityHardness

end PNP.RegularResNonClosureAndAutomHardnessTheorem
