/-
Copyright (c) 2026 PNP Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.PebblingDAGAndBWCore

/-!
# Pebbling Substitution Resolution Time–Space Trade-Offs and Clause-Space Separation

Builds on `PNP.PebblingDAGAndBWCore` to prove:
1. Bottom-up linear-length constant-width Resolution refutations of `pebXorCNF G`
   (`pebXorCNF_linear_length_const_width`).
2. Finite Hall locality (`satXOR_hall_local`) and semantic XOR refutation extraction
   (`resConfig_to_xorRefutation`) for `ResConfigProof (pebXorCNF G)`.
3. Unconditional clause-space vs. width separation on `pebXorCNF (treePebDAG h)`
   (`clauseSpace_strictly_exceeds_width`).
4. Explicit time–space trade-offs on `csTradeoffDAG` (`csTradeoff_xor_length_lb`,
   `csTradeoff_const_space`, `pebbling_resolution_time_space_tradeoff`).

Credit: prior propositional resolution clause-space formalizations include `cslib-frontier`
(`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,PigeonholeSpace,TseitinSpace}.lean`).
-/

namespace PNP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.TreeCPDensityCore

/-! ## Section 2: Linear-Length Constant-Width Refutations of `pebXorCNF` -/

private def clauseEqv {n : Nat} (c d : Clause n) : Prop :=
  ∀ l, l ∈ c ↔ l ∈ d

private theorem clauseWidth_le_of_subset {n : Nat} {c d : Clause n}
    (hsub : ∀ l ∈ c, l ∈ d) : clauseWidth c ≤ clauseWidth d :=
  clauseWidth_subset_le hsub

private theorem clauseWidth_le_of_eqv_len {n : Nat} {c target : Clause n}
    (heqv : clauseEqv c target) (hlen : target.length ≤ 6) : clauseWidth c ≤ 6 :=
  le_trans (clauseWidth_le_of_subset (fun l hl => (heqv l).mp hl))
    (le_trans (clauseWidth_le_length target) hlen)

private theorem exactResolvent_clauseEqv_spec {n : Nat} {cL cR target : Clause n} {v : Fin n}
    (hL_mem : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ target)
    (hR_mem : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ target)
    (h_target : ∀ l ∈ target, (l ∈ cL ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨v, false⟩)) :
    clauseEqv (exactResolvent cL cR v) target := by
  intro l
  rw [mem_exactResolvent]
  constructor
  · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
    · rcases hL_mem l hl with rfl | ht
      · exact False.elim (hne rfl)
      · exact ht
    · rcases hR_mem l hl with rfl | ht
      · exact False.elim (hne rfl)
      · exact ht
  · exact h_target l

private theorem getD_eq_of_getElem? {α : Type} {xs : List α} {i : Nat} {a d : α}
    (h : xs[i]? = some a) : xs.getD i d = a := by
  simp only [List.getD]
  rw [h]
  rfl

private theorem foldl_max_cfgMaxWidth_le {n : Nat} (m : List (Clause n))
    (hw : ∀ c ∈ m, clauseWidth c ≤ 6) : cfgMaxWidth m ≤ 6 := by
  dsimp only [cfgMaxWidth]
  have hgen : ∀ (xs : List (Clause n)) (init : Nat),
      init ≤ 6 → (∀ c ∈ xs, clauseWidth c ≤ 6) →
      xs.foldl (fun acc c => max acc (clauseWidth c)) init ≤ 6 := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hall
        apply ih (max init (clauseWidth x))
        · exact Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩
        · exact fun c hc => hall c (List.mem_cons_of_mem _ hc)
  exact hgen m 0 (Nat.zero_le 6) hw

private structure DerState (G : PebDAG) where
  cfg : List (Clause (2 * G.numVerts))
  steps : List (ResConfigStep (2 * G.numVerts))
  hrun : resConfigRun [] steps = cfg
  hvalid : resConfigValid (pebXorCNF G) [] steps = true
  hwidth : ∀ m ∈ resConfigTrace [] steps, ∀ c ∈ m, clauseWidth c ≤ 6

private def DerState.init (G : PebDAG) : DerState G where
  cfg := []
  steps := []
  hrun := rfl
  hvalid := rfl
  hwidth := by
    intro m hm c hc
    simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    cases hc

private def DerState.pushDownload {G : PebDAG} (st : DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6) :
    DerState G where
  cfg := st.cfg ++ [c]
  steps := st.steps ++ [.download c]
  hrun := by
    rw [resConfigRun_append, st.hrun]
    rfl
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp [resConfigValid, ResConfigStep.isValid, hc]
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hOld | rfl
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hOld
        · exact hw

private def DerState.pushResolve {G : PebDAG} (st : DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6) :
    DerState G where
  cfg := st.cfg ++ [exactResolvent cL cR v]
  steps := st.steps ++ [.resolve v iL iR]
  hrun := by
    rw [resConfigRun_append, st.hrun]
    simp only [resConfigRun, ResConfigStep.next,
      getD_eq_of_getElem? hL, getD_eq_of_getElem? hR]
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp [resConfigValid, ResConfigStep.isValid, hL, hR, hvL, hvR]
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next,
        getD_eq_of_getElem? hL, getD_eq_of_getElem? hR,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hOld | rfl
        · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hOld
        · exact hw

private def DerState.pushErase {G : PebDAG} (st : DerState G) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length) : DerState G where
  cfg := keep.map (fun i => st.cfg.getD i [])
  steps := st.steps ++ [.erase keep]
  hrun := by rw [resConfigRun_append, st.hrun]; rfl
  hvalid := by
    rw [resConfigValid_append, st.hvalid, st.hrun]
    simp only [resConfigValid, ResConfigStep.isValid, hnd, decide_true, Bool.true_and,
      Bool.and_true, List.all_eq_true, decide_eq_true_eq]
    exact hlt
  hwidth := by
    intro m hm c' hc'
    rcases mem_resConfigTrace_append [] st.steps [.erase keep] hm with h1 | h2
    · exact st.hwidth m h1 c' hc'
    · rw [st.hrun] at h2
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) c' hc'
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        have hi_lt := hlt i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
        exact st.hwidth st.cfg (st.hrun ▸ resConfigRun_mem_trace [] st.steps) _ (List.getElem_mem hi_lt)

private theorem pushDownload_trace_le {G : PebDAG} (st : DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6)
    {m : List (Clause (2 * G.numVerts))}
    (hm : m ∈ resConfigTrace [] (st.pushDownload c hc hw).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 1 := by
  rcases mem_resConfigTrace_append [] st.steps [.download c] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2; simp only [resConfigTrace, ResConfigStep.next, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem pushResolve_trace_le {G : PebDAG} (st : DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6)
    {m : List (Clause (2 * G.numVerts))}
    (hm : m ∈ resConfigTrace [] (st.pushResolve v iL iR hL hR hvL hvR hw).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ st.cfg.length + 1 := by
  rcases mem_resConfigTrace_append [] st.steps [.resolve v iL iR] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2; simp only [resConfigTrace, ResConfigStep.next, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem pushErase_trace_le {G : PebDAG} (st : DerState G) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length)
    {m : List (Clause (2 * G.numVerts))}
    (hm : m ∈ resConfigTrace [] (st.pushErase keep hnd hlt).steps) :
    m ∈ resConfigTrace [] st.steps ∨ m.length ≤ keep.length := by
  rcases mem_resConfigTrace_append [] st.steps [.erase keep] hm with h1 | h2
  · exact Or.inl h1
  · rw [st.hrun] at h2; simp only [resConfigTrace, ResConfigStep.next, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (st.hrun ▸ resConfigRun_mem_trace [] st.steps)
    · exact Or.inr (by simp)

private theorem mem_pebXorCNF_of_trueClauses {G : PebDAG} {v : Fin G.numVerts}
    (hp : G.parents v = none) {c : Clause (2 * G.numVerts)} (hc : c ∈ pebXorTrueClauses G v) :
    c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap]
  left
  refine ⟨v, List.mem_finRange v, ?_⟩
  simp [pebXorVertexClauses, hp, hc]

private theorem mem_pebXorCNF_of_internalClauses {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorInternalClauses G u w v) :
    c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap]
  left
  refine ⟨v, List.mem_finRange v, ?_⟩
  simp [pebXorVertexClauses, hp, hc]

private theorem mem_pebXorCNF_of_falseClauses {G : PebDAG} {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorFalseClauses G G.sink) : c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append]
  exact Or.inr hc

private theorem pebXorPropClause_mem_internal (G : PebDAG) (u w v : Fin G.numVerts)
    (au aw av : Bool) :
    pebXorPropClause G u w v au aw av ∈ pebXorInternalClauses G u w v := by
  simp only [pebXorInternalClauses, List.mem_map]
  refine ⟨(au, aw, av), ?_, rfl⟩
  cases au <;> cases aw <;> cases av <;> simp

private theorem lit_var_ne {n : Nat} {a b : Fin n} (hab : a ≠ b) (pa pb : Bool) :
    (⟨a, pa⟩ : Lit n) ≠ ⟨b, pb⟩ := by
  intro h
  exact hab (congrArg Lit.var h)

private theorem lit_pol_ne {n : Nat} (a : Fin n) {pa pb : Bool} (hp : pa ≠ pb) :
    (⟨a, pa⟩ : Lit n) ≠ ⟨a, pb⟩ := by
  intro h
  exact hp (congrArg Lit.sign h)

private theorem lit_ne_of_var_ne {n : Nat} {l : Lit n} {v : Fin n} (hv : l.var ≠ v) (s : Bool) :
    l ≠ ⟨v, s⟩ := fun h => hv (by subst h; rfl)

private theorem pushDownload_len {G : PebDAG} (st : DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6) :
    (st.pushDownload c hc hw).cfg.length = st.cfg.length + 1 := by
  simp [DerState.pushDownload]

private theorem pushDownload_steps_len {G : PebDAG} (st : DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6) :
    (st.pushDownload c hc hw).steps.length = st.steps.length + 1 := by
  simp [DerState.pushDownload]

private theorem pushDownload_pres {G : PebDAG} (st : DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6)
    {i : Nat} (hi : i < st.cfg.length) :
    (st.pushDownload c hc hw).cfg[i]? = st.cfg[i]? := by
  simp [DerState.pushDownload, List.getElem?_append_left hi]

private theorem pushDownload_self {G : PebDAG} (st : DerState G)
    (c : Clause (2 * G.numVerts)) (hc : c ∈ pebXorCNF G) (hw : clauseWidth c ≤ 6) :
    (st.pushDownload c hc hw).cfg[st.cfg.length]? = some c := by
  simp [DerState.pushDownload]

private theorem pushResolve_len {G : PebDAG} (st : DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6) :
    (st.pushResolve v iL iR hL hR hvL hvR hw).cfg.length = st.cfg.length + 1 := by
  simp [DerState.pushResolve]

private theorem pushResolve_steps_len {G : PebDAG} (st : DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6) :
    (st.pushResolve v iL iR hL hR hvL hvR hw).steps.length = st.steps.length + 1 := by
  simp [DerState.pushResolve]

private theorem pushResolve_pres {G : PebDAG} (st : DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6)
    {i : Nat} (hi : i < st.cfg.length) :
    (st.pushResolve v iL iR hL hR hvL hvR hw).cfg[i]? = st.cfg[i]? := by
  simp [DerState.pushResolve, List.getElem?_append_left hi]

private theorem pushResolve_self {G : PebDAG} (st : DerState G)
    (v : Fin (2 * G.numVerts)) (iL iR : Nat) {cL cR : Clause (2 * G.numVerts)}
    (hL : st.cfg[iL]? = some cL) (hR : st.cfg[iR]? = some cR)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hw : clauseWidth (exactResolvent cL cR v) ≤ 6) :
    (st.pushResolve v iL iR hL hR hvL hvR hw).cfg[st.cfg.length]? =
      some (exactResolvent cL cR v) := by
  simp [DerState.pushResolve]

private structure StepResult (G : PebDAG) (st0 : DerState G)
    (target : Clause (2 * G.numVerts)) (delta : Nat) where
  st : DerState G
  idx : Nat
  out : Clause (2 * G.numVerts)
  hget : st.cfg[idx]? = some out
  heqv : clauseEqv out target
  hpres : ∀ i < st0.cfg.length, st.cfg[i]? = st0.cfg[i]?
  hlen_le : st0.cfg.length ≤ st.cfg.length
  hidx_ge : st0.cfg.length ≤ idx
  hlen_upper : st.cfg.length ≤ st0.cfg.length + delta
  htrace : ∀ m ∈ resConfigTrace [] st.steps,
    m ∈ resConfigTrace [] st0.steps ∨ m.length ≤ st0.cfg.length + delta
  hsteps : st.steps.length = st0.steps.length + delta

private theorem eqv_exactResolvent_stepL {G : PebDAG} {t : Fin G.numVerts}
    {rest cP c0 : Clause (2 * G.numVerts)}
    (hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX t)
    (heqvP : clauseEqv cP [⟨xorVarX t, true⟩, ⟨xorVarY t, true⟩])
    (heqv0 : clauseEqv c0 (⟨xorVarX t, false⟩ :: ⟨xorVarY t, true⟩ :: rest)) :
    clauseEqv (exactResolvent cP c0 (xorVarX t)) (⟨xorVarY t, true⟩ :: rest) := by
  have hxy : xorVarX t ≠ xorVarY t := xorVarX_ne_xorVarY t t
  apply exactResolvent_clauseEqv_spec
  · intro l hl
    rcases List.mem_cons.mp ((heqvP l).mp hl) with rfl | hrest
    · exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      subst hrest
      exact Or.inr List.mem_cons_self
  · intro l hl
    rcases List.mem_cons.mp ((heqv0 l).mp hl) with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr hrest
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact Or.inl ⟨(heqvP _).mpr (by simp), lit_var_ne hxy.symm _ _⟩
    · exact Or.inr ⟨(heqv0 _).mpr (by simp [hmem]), lit_ne_of_var_ne (hdisjX l hmem) false⟩

private theorem eqv_exactResolvent_stepR {G : PebDAG} {t : Fin G.numVerts}
    {rest c1 cN : Clause (2 * G.numVerts)}
    (hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX t)
    (heqv1 : clauseEqv c1 (⟨xorVarX t, true⟩ :: ⟨xorVarY t, false⟩ :: rest))
    (heqvN : clauseEqv cN [⟨xorVarX t, false⟩, ⟨xorVarY t, false⟩]) :
    clauseEqv (exactResolvent c1 cN (xorVarX t)) (⟨xorVarY t, false⟩ :: rest) := by
  have hxy : xorVarX t ≠ xorVarY t := xorVarX_ne_xorVarY t t
  apply exactResolvent_clauseEqv_spec
  · intro l hl
    rcases List.mem_cons.mp ((heqv1 l).mp hl) with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr hrest
  · intro l hl
    rcases List.mem_cons.mp ((heqvN l).mp hl) with rfl | hrest
    · exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      subst hrest
      exact Or.inr List.mem_cons_self
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact Or.inr ⟨(heqvN _).mpr (by simp), lit_var_ne hxy.symm _ _⟩
    · exact Or.inl ⟨(heqv1 _).mpr (by simp [hmem]), lit_ne_of_var_ne (hdisjX l hmem) true⟩

private theorem eqv_exactResolvent_stepY {G : PebDAG} {t : Fin G.numVerts}
    {rest d0 d1 : Clause (2 * G.numVerts)}
    (hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY t)
    (heqvD0 : clauseEqv d0 (⟨xorVarY t, true⟩ :: rest))
    (heqvD1 : clauseEqv d1 (⟨xorVarY t, false⟩ :: rest)) :
    clauseEqv (exactResolvent d0 d1 (xorVarY t)) rest := by
  apply exactResolvent_clauseEqv_spec
  · intro l hl
    rcases List.mem_cons.mp ((heqvD0 l).mp hl) with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr hrest
  · intro l hl
    rcases List.mem_cons.mp ((heqvD1 l).mp hl) with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr hrest
  · intro l hl
    exact Or.inl ⟨(heqvD0 _).mpr (List.mem_cons_of_mem _ hl),
      lit_ne_of_var_ne (hdisjY l hl) true⟩

private def resolveXorVarPair (G : PebDAG) (t : Fin G.numVerts)
    (rest : Clause (2 * G.numVerts)) (hrestLen : rest.length ≤ 4)
    (hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX t)
    (hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY t)
    (st : DerState G) (iP iN i0 i1 : Nat)
    {cP cN c0 c1 : Clause (2 * G.numVerts)}
    (hP : st.cfg[iP]? = some cP) (hN : st.cfg[iN]? = some cN)
    (h0 : st.cfg[i0]? = some c0) (h1 : st.cfg[i1]? = some c1)
    (heqvP : clauseEqv cP [⟨xorVarX t, true⟩, ⟨xorVarY t, true⟩])
    (heqvN : clauseEqv cN [⟨xorVarX t, false⟩, ⟨xorVarY t, false⟩])
    (heqv0 : clauseEqv c0 (⟨xorVarX t, false⟩ :: ⟨xorVarY t, true⟩ :: rest))
    (heqv1 : clauseEqv c1 (⟨xorVarX t, true⟩ :: ⟨xorVarY t, false⟩ :: rest)) :
    StepResult G st rest 3 :=
  let tgt0 : Clause (2 * G.numVerts) := ⟨xorVarY t, true⟩ :: rest
  let d0 := exactResolvent cP c0 (xorVarX t)
  have heqv_d0 : clauseEqv d0 tgt0 := eqv_exactResolvent_stepL hdisjX heqvP heqv0
  have hw0 : clauseWidth d0 ≤ 6 := by
    apply clauseWidth_le_of_eqv_len heqv_d0
    simp only [tgt0, List.length_cons]
    omega
  let st1 := st.pushResolve (xorVarX t) iP i0 hP h0
    ((heqvP _).mpr (by simp)) ((heqv0 _).mpr (by simp)) hw0
  have h1_lt : i1 < st.cfg.length := (List.getElem?_eq_some_iff.mp h1).1
  have hN_lt : iN < st.cfg.length := (List.getElem?_eq_some_iff.mp hN).1
  have h1_st1 : st1.cfg[i1]? = some c1 := by
    rw [pushResolve_pres st _ _ _ hP h0 _ _ hw0 h1_lt]; exact h1
  have hN_st1 : st1.cfg[iN]? = some cN := by
    rw [pushResolve_pres st _ _ _ hP h0 _ _ hw0 hN_lt]; exact hN
  let tgt1 : Clause (2 * G.numVerts) := ⟨xorVarY t, false⟩ :: rest
  let d1 := exactResolvent c1 cN (xorVarX t)
  have heqv_d1 : clauseEqv d1 tgt1 := eqv_exactResolvent_stepR hdisjX heqv1 heqvN
  have hw1 : clauseWidth d1 ≤ 6 := by
    apply clauseWidth_le_of_eqv_len heqv_d1
    simp only [tgt1, List.length_cons]
    omega
  let st2 := st1.pushResolve (xorVarX t) i1 iN h1_st1 hN_st1
    ((heqv1 _).mpr (by simp)) ((heqvN _).mpr (by simp)) hw1
  have hd0_st1 : st1.cfg[st.cfg.length]? = some d0 :=
    pushResolve_self st _ _ _ hP h0 _ _ hw0
  have hlen1 : st1.cfg.length = st.cfg.length + 1 := pushResolve_len st _ _ _ hP h0 _ _ hw0
  have hd0_st2 : st2.cfg[st.cfg.length]? = some d0 := by
    rw [pushResolve_pres st1 _ _ _ h1_st1 hN_st1 _ _ hw1 (by omega)]; exact hd0_st1
  have hd1_st2 : st2.cfg[st1.cfg.length]? = some d1 :=
    pushResolve_self st1 _ _ _ h1_st1 hN_st1 _ _ hw1
  let out := exactResolvent d0 d1 (xorVarY t)
  have heqv_out : clauseEqv out rest := eqv_exactResolvent_stepY hdisjY heqv_d0 heqv_d1
  have hwOut : clauseWidth out ≤ 6 := clauseWidth_le_of_eqv_len heqv_out (by omega)
  let st3 := st2.pushResolve (xorVarY t) st.cfg.length st1.cfg.length hd0_st2 hd1_st2
    ((heqv_d0 _).mpr (by simp [tgt0])) ((heqv_d1 _).mpr (by simp [tgt1])) hwOut
  { st := st3
    idx := st2.cfg.length
    out := out
    hget := pushResolve_self st2 _ _ _ hd0_st2 hd1_st2 _ _ hwOut
    heqv := heqv_out
    hpres := fun i hi => by
      have hi1 : i < st1.cfg.length := by omega
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 :=
        pushResolve_len st1 _ _ _ h1_st1 hN_st1 _ _ hw1
      have hi2 : i < st2.cfg.length := by omega
      rw [pushResolve_pres st2 _ _ _ hd0_st2 hd1_st2 _ _ hwOut hi2,
        pushResolve_pres st1 _ _ _ h1_st1 hN_st1 _ _ hw1 hi1,
        pushResolve_pres st _ _ _ hP h0 _ _ hw0 hi]
    hlen_le := by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 :=
        pushResolve_len st1 _ _ _ h1_st1 hN_st1 _ _ hw1
      have hlen3 : st3.cfg.length = st2.cfg.length + 1 :=
        pushResolve_len st2 _ _ _ hd0_st2 hd1_st2 _ _ hwOut
      omega
    hidx_ge := by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 :=
        pushResolve_len st1 _ _ _ h1_st1 hN_st1 _ _ hw1
      omega
    hlen_upper := by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 :=
        pushResolve_len st1 _ _ _ h1_st1 hN_st1 _ _ hw1
      have hlen3 : st3.cfg.length = st2.cfg.length + 1 :=
        pushResolve_len st2 _ _ _ hd0_st2 hd1_st2 _ _ hwOut
      omega
    htrace := fun m hm => by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 :=
        pushResolve_len st1 _ _ _ h1_st1 hN_st1 _ _ hw1
      rcases pushResolve_trace_le st2 _ _ _ hd0_st2 hd1_st2 _ _ hwOut hm with h2 | h2
      · rcases pushResolve_trace_le st1 _ _ _ h1_st1 hN_st1 _ _ hw1 h2 with h1 | h1
        · rcases pushResolve_trace_le st _ _ _ hP h0 _ _ hw0 h1 with h0' | h0'
          · exact Or.inl h0'
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    hsteps := by
      have hs1 : st1.steps.length = st.steps.length + 1 := by simp [st1, DerState.pushResolve]
      have hs2 : st2.steps.length = st1.steps.length + 1 := by simp [st2, DerState.pushResolve]
      have hs3 : st3.steps.length = st2.steps.length + 1 := by simp [st3, DerState.pushResolve]
      omega }

private def deriveXorElimU (G : PebDAG) (u w v : Fin G.numVerts)
    (hp : G.parents v = some (u, w)) (aw av : Bool)
    (st : DerState G) (iPu iNu : Nat)
    {cPu cNu : Clause (2 * G.numVerts)}
    (hPu : st.cfg[iPu]? = some cPu) (hNu : st.cfg[iNu]? = some cNu)
    (heqvPu : clauseEqv cPu [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (heqvNu : clauseEqv cNu [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩]) :
    StepResult G st [⟨xorVarX w, aw⟩, ⟨xorVarY w, !aw⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩] 5 :=
  let rest : Clause (2 * G.numVerts) :=
    [⟨xorVarX w, aw⟩, ⟨xorVarY w, !aw⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  have huw_ne : u ≠ w := G.distinct_parents v u w hp
  have huv_ne : u ≠ v := fun h => by have := (G.acyclic v u w hp).1; subst h; omega
  have hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX u := by
    intro l hl
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact fun h => huw_ne (xorVarX_inj h).symm
    · exact (xorVarX_ne_xorVarY u w).symm
    · exact fun h => huv_ne (xorVarX_inj h).symm
    · exact (xorVarX_ne_xorVarY u v).symm
  have hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY u := by
    intro l hl
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact xorVarX_ne_xorVarY w u
    · exact fun h => huw_ne (xorVarY_inj h).symm
    · exact xorVarX_ne_xorVarY v u
    · exact fun h => huv_ne (xorVarY_inj h).symm
  let c0 := pebXorPropClause G u w v false aw av
  let c1 := pebXorPropClause G u w v true aw av
  have hc0 : c0 ∈ pebXorCNF G :=
    mem_pebXorCNF_of_internalClauses hp (pebXorPropClause_mem_internal G u w v false aw av)
  have hc1 : c1 ∈ pebXorCNF G :=
    mem_pebXorCNF_of_internalClauses hp (pebXorPropClause_mem_internal G u w v true aw av)
  have hw0 : clauseWidth c0 ≤ 6 :=
    le_trans (clauseWidth_le_length c0) (by simp [c0, pebXorPropClause])
  have hw1 : clauseWidth c1 ≤ 6 :=
    le_trans (clauseWidth_le_length c1) (by simp [c1, pebXorPropClause])
  let st1 := st.pushDownload c0 hc0 hw0
  let st2 := st1.pushDownload c1 hc1 hw1
  have hiPu_lt : iPu < st.cfg.length := (List.getElem?_eq_some_iff.mp hPu).1
  have hiNu_lt : iNu < st.cfg.length := (List.getElem?_eq_some_iff.mp hNu).1
  have hlen1 : st1.cfg.length = st.cfg.length + 1 := pushDownload_len st c0 hc0 hw0
  have hPu2 : st2.cfg[iPu]? = some cPu := by
    rw [pushDownload_pres st1 c1 hc1 hw1 (by omega), pushDownload_pres st c0 hc0 hw0 hiPu_lt]; exact hPu
  have hNu2 : st2.cfg[iNu]? = some cNu := by
    rw [pushDownload_pres st1 c1 hc1 hw1 (by omega), pushDownload_pres st c0 hc0 hw0 hiNu_lt]; exact hNu
  have hc0_st2 : st2.cfg[st.cfg.length]? = some c0 := by
    rw [pushDownload_pres st1 c1 hc1 hw1 (by omega)]
    exact pushDownload_self st c0 hc0 hw0
  have hc1_st2 : st2.cfg[st1.cfg.length]? = some c1 := pushDownload_self st1 c1 hc1 hw1
  let res := resolveXorVarPair G u rest (by simp [rest]) hdisjX hdisjY st2
    iPu iNu st.cfg.length st1.cfg.length hPu2 hNu2 hc0_st2 hc1_st2
    heqvPu heqvNu (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  { st := res.st
    idx := res.idx
    out := res.out
    hget := res.hget
    heqv := res.heqv
    hpres := fun i hi => by
      have hi1 : i < st1.cfg.length := by omega
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 := pushDownload_len st1 c1 hc1 hw1
      rw [res.hpres i (by omega),
        pushDownload_pres st1 c1 hc1 hw1 hi1,
        pushDownload_pres st c0 hc0 hw0 hi]
    hlen_le := by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 := pushDownload_len st1 c1 hc1 hw1
      have hlenR := res.hlen_le
      omega
    hidx_ge := by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 := pushDownload_len st1 c1 hc1 hw1
      have hidxR := res.hidx_ge
      omega
    hlen_upper := by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 := pushDownload_len st1 c1 hc1 hw1
      have hlenR := res.hlen_upper
      omega
    htrace := fun m hm => by
      have hlen2 : st2.cfg.length = st1.cfg.length + 1 := pushDownload_len st1 c1 hc1 hw1
      rcases res.htrace m hm with h2 | h2
      · rcases pushDownload_trace_le st1 c1 hc1 hw1 h2 with h1 | h1
        · rcases pushDownload_trace_le st c0 hc0 hw0 h1 with h0' | h0'
          · exact Or.inl h0'
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    hsteps := by
      have hs1 : st1.steps.length = st.steps.length + 1 := by simp [st1, DerState.pushDownload]
      have hs2 : st2.steps.length = st1.steps.length + 1 := by simp [st2, DerState.pushDownload]
      have hsR := res.hsteps
      omega }

private def deriveOneClause (G : PebDAG) (u w v : Fin G.numVerts)
    (hp : G.parents v = some (u, w)) (av : Bool)
    (st : DerState G) (iPu iNu iPw iNw : Nat)
    {cPu cNu cPw cNw : Clause (2 * G.numVerts)}
    (hPu : st.cfg[iPu]? = some cPu) (hNu : st.cfg[iNu]? = some cNu)
    (hPw : st.cfg[iPw]? = some cPw) (hNw : st.cfg[iNw]? = some cNw)
    (heqvPu : clauseEqv cPu [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (heqvNu : clauseEqv cNu [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩])
    (heqvPw : clauseEqv cPw [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩])
    (heqvNw : clauseEqv cNw [⟨xorVarX w, false⟩, ⟨xorVarY w, false⟩]) :
    StepResult G st [⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩] 13 :=
  let r0 := deriveXorElimU G u w v hp false av st iPu iNu hPu hNu heqvPu heqvNu
  have hPu_lt : iPu < st.cfg.length := (List.getElem?_eq_some_iff.mp hPu).1
  have hNu_lt : iNu < st.cfg.length := (List.getElem?_eq_some_iff.mp hNu).1
  have hPw_lt : iPw < st.cfg.length := (List.getElem?_eq_some_iff.mp hPw).1
  have hNw_lt : iNw < st.cfg.length := (List.getElem?_eq_some_iff.mp hNw).1
  have hPu1 : r0.st.cfg[iPu]? = some cPu := by rw [r0.hpres _ hPu_lt]; exact hPu
  have hNu1 : r0.st.cfg[iNu]? = some cNu := by rw [r0.hpres _ hNu_lt]; exact hNu
  let r1 := deriveXorElimU G u w v hp true av r0.st iPu iNu hPu1 hNu1 heqvPu heqvNu
  have hr0_lt : r0.idx < r0.st.cfg.length := (List.getElem?_eq_some_iff.mp r0.hget).1
  have hPw2 : r1.st.cfg[iPw]? = some cPw := by
    rw [r1.hpres _ (Nat.lt_of_lt_of_le hPw_lt r0.hlen_le), r0.hpres _ hPw_lt]; exact hPw
  have hNw2 : r1.st.cfg[iNw]? = some cNw := by
    rw [r1.hpres _ (Nat.lt_of_lt_of_le hNw_lt r0.hlen_le), r0.hpres _ hNw_lt]; exact hNw
  have h0_2 : r1.st.cfg[r0.idx]? = some r0.out := by
    rw [r1.hpres _ hr0_lt]; exact r0.hget
  let rest : Clause (2 * G.numVerts) := [⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  have hwv_ne : w ≠ v := fun h => by have := (G.acyclic v u w hp).2; subst h; omega
  have hdisjX : ∀ l ∈ rest, l.var ≠ xorVarX w := by
    intro l hl
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact fun h => hwv_ne (xorVarX_inj h).symm
    · exact (xorVarX_ne_xorVarY w v).symm
  have hdisjY : ∀ l ∈ rest, l.var ≠ xorVarY w := by
    intro l hl
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact xorVarX_ne_xorVarY v w
    · exact fun h => hwv_ne (xorVarY_inj h).symm
  let r2 := resolveXorVarPair G w rest (by simp [rest]) hdisjX hdisjY r1.st
    iPw iNw r0.idx r1.idx hPw2 hNw2 h0_2 r1.hget heqvPw heqvNw r0.heqv r1.heqv
  { st := r2.st
    idx := r2.idx
    out := r2.out
    hget := r2.hget
    heqv := r2.heqv
    hpres := fun i hi => by
      have hi1 : i < r0.st.cfg.length := Nat.lt_of_lt_of_le hi r0.hlen_le
      have hi2 : i < r1.st.cfg.length := Nat.lt_of_lt_of_le hi1 r1.hlen_le
      rw [r2.hpres i hi2, r1.hpres i hi1, r0.hpres i hi]
    hlen_le := Nat.le_trans r0.hlen_le (Nat.le_trans r1.hlen_le r2.hlen_le)
    hidx_ge := Nat.le_trans r0.hlen_le (Nat.le_trans r1.hlen_le r2.hidx_ge)
    hlen_upper := by
      have h0 := r0.hlen_upper; have h1 := r1.hlen_upper; have h2 := r2.hlen_upper; omega
    htrace := fun m hm => by
      have h0 := r0.hlen_upper; have h1 := r1.hlen_upper
      rcases r2.htrace m hm with h2 | h2
      · rcases r1.htrace m h2 with h1' | h1'
        · rcases r0.htrace m h1' with h0' | h0'
          · exact Or.inl h0'
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    hsteps := by
      have hs0 := r0.hsteps
      have hs1 := r1.hsteps
      have hs2 := r2.hsteps
      omega }

private structure VertSlots (G : PebDAG) (k : Nat) where
  st : DerState G
  posIdx : Fin G.numVerts → Nat
  negIdx : Fin G.numVerts → Nat
  posClause : Fin G.numVerts → Clause (2 * G.numVerts)
  negClause : Fin G.numVerts → Clause (2 * G.numVerts)
  hpos : ∀ v : Fin G.numVerts, v.val < k →
    st.cfg[posIdx v]? = some (posClause v) ∧
    clauseEqv (posClause v) [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
  hneg : ∀ v : Fin G.numVerts, v.val < k →
    st.cfg[negIdx v]? = some (negClause v) ∧
    clauseEqv (negClause v) [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩]
  hlen : st.steps.length ≤ 26 * k

private def buildVertSlots (G : PebDAG) :
    ∀ k : Nat, k ≤ G.numVerts → VertSlots G k
  | 0, _ =>
      { st := DerState.init G
        posIdx := fun _ => 0
        negIdx := fun _ => 0
        posClause := fun _ => []
        negClause := fun _ => []
        hpos := fun _ hv => by cases hv
        hneg := fun _ hv => by cases hv
        hlen := by simp [DerState.init] }
  | k + 1, hk =>
      let prev := buildVertSlots G k (by omega)
      let v : Fin G.numVerts := ⟨k, hk⟩
      match hp : G.parents v with
      | none =>
          let cP : Clause (2 * G.numVerts) := [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
          let cN : Clause (2 * G.numVerts) := [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩]
          have hcP : cP ∈ pebXorCNF G :=
            mem_pebXorCNF_of_trueClauses hp (by simp [pebXorTrueClauses, cP])
          have hcN : cN ∈ pebXorCNF G :=
            mem_pebXorCNF_of_trueClauses hp (by simp [pebXorTrueClauses, cN])
          have hwP : clauseWidth cP ≤ 6 := le_trans (clauseWidth_le_length cP) (by simp [cP])
          have hwN : clauseWidth cN ≤ 6 := le_trans (clauseWidth_le_length cN) (by simp [cN])
          let st1 := prev.st.pushDownload cP hcP hwP
          let st2 := st1.pushDownload cN hcN hwN
          have hlen1 : st1.cfg.length = prev.st.cfg.length + 1 := pushDownload_len prev.st cP hcP hwP
          { st := st2
            posIdx := fun x => if x = v then prev.st.cfg.length else prev.posIdx x
            negIdx := fun x => if x = v then st1.cfg.length else prev.negIdx x
            posClause := fun x => if x = v then cP else prev.posClause x
            negClause := fun x => if x = v then cN else prev.negClause x
            hpos := fun x hx => by
              by_cases hxv : x = v
              · subst hxv
                simp only [↓reduceIte]
                refine ⟨?_, fun _ => Iff.rfl⟩
                rw [pushDownload_pres st1 cN hcN hwN (by omega)]
                exact pushDownload_self prev.st cP hcP hwP
              · simp only [hxv, ↓reduceIte]
                have hxlt : x.val < k := by
                  have hne : x.val ≠ k := fun h => hxv (Fin.ext h)
                  omega
                rcases prev.hpos x hxlt with ⟨hget, heqv⟩
                have hlt : prev.posIdx x < prev.st.cfg.length :=
                  (List.getElem?_eq_some_iff.mp hget).1
                refine ⟨?_, heqv⟩
                rw [pushDownload_pres st1 cN hcN hwN (by omega),
                  pushDownload_pres prev.st cP hcP hwP hlt]
                exact hget
            hneg := fun x hx => by
              by_cases hxv : x = v
              · subst hxv
                simp only [↓reduceIte]
                exact ⟨pushDownload_self st1 cN hcN hwN, fun _ => Iff.rfl⟩
              · simp only [hxv, ↓reduceIte]
                have hxlt : x.val < k := by
                  have hne : x.val ≠ k := fun h => hxv (Fin.ext h)
                  omega
                rcases prev.hneg x hxlt with ⟨hget, heqv⟩
                have hlt : prev.negIdx x < prev.st.cfg.length :=
                  (List.getElem?_eq_some_iff.mp hget).1
                refine ⟨?_, heqv⟩
                rw [pushDownload_pres st1 cN hcN hwN (by omega),
                  pushDownload_pres prev.st cP hcP hwP hlt]
                exact hget
            hlen := by
              have h0 := prev.hlen
              have hs1 : st1.steps.length = prev.st.steps.length + 1 := by
                simp [st1, DerState.pushDownload]
              have hs2 : st2.steps.length = st1.steps.length + 1 := by
                simp [st2, DerState.pushDownload]
              omega }
      | some (u, w) =>
          have huv : u.val < k := by
            have h := (G.acyclic v u w hp).1
            simpa [v] using h
          have hwv : w.val < k := by
            have h := (G.acyclic v u w hp).2
            simpa [v] using h
          let hPu := prev.hpos u huv
          let hNu := prev.hneg u huv
          let hPw := prev.hpos w hwv
          let hNw := prev.hneg w hwv
          let rP := deriveOneClause G u w v hp true prev.st
            (prev.posIdx u) (prev.negIdx u) (prev.posIdx w) (prev.negIdx w)
            hPu.1 hNu.1 hPw.1 hNw.1 hPu.2 hNu.2 hPw.2 hNw.2
          have hPu' : rP.st.cfg[prev.posIdx u]? = some (prev.posClause u) := by
            rw [rP.hpres _ (List.getElem?_eq_some_iff.mp hPu.1).1]; exact hPu.1
          have hNu' : rP.st.cfg[prev.negIdx u]? = some (prev.negClause u) := by
            rw [rP.hpres _ (List.getElem?_eq_some_iff.mp hNu.1).1]; exact hNu.1
          have hPw' : rP.st.cfg[prev.posIdx w]? = some (prev.posClause w) := by
            rw [rP.hpres _ (List.getElem?_eq_some_iff.mp hPw.1).1]; exact hPw.1
          have hNw' : rP.st.cfg[prev.negIdx w]? = some (prev.negClause w) := by
            rw [rP.hpres _ (List.getElem?_eq_some_iff.mp hNw.1).1]; exact hNw.1
          let rN := deriveOneClause G u w v hp false rP.st
            (prev.posIdx u) (prev.negIdx u) (prev.posIdx w) (prev.negIdx w)
            hPu' hNu' hPw' hNw' hPu.2 hNu.2 hPw.2 hNw.2
          { st := rN.st
            posIdx := fun x => if x = v then rP.idx else prev.posIdx x
            negIdx := fun x => if x = v then rN.idx else prev.negIdx x
            posClause := fun x => if x = v then rP.out else prev.posClause x
            negClause := fun x => if x = v then rN.out else prev.negClause x
            hpos := fun x hx => by
              by_cases hxv : x = v
              · subst hxv
                simp only [↓reduceIte]
                have hltP : rP.idx < rP.st.cfg.length := (List.getElem?_eq_some_iff.mp rP.hget).1
                exact ⟨by rw [rN.hpres _ hltP]; exact rP.hget, rP.heqv⟩
              · simp only [hxv, ↓reduceIte]
                have hxlt : x.val < k := by
                  have hne : x.val ≠ k := fun h => hxv (Fin.ext h)
                  omega
                rcases prev.hpos x hxlt with ⟨hget, heqv⟩
                have hlt1 : prev.posIdx x < prev.st.cfg.length :=
                  (List.getElem?_eq_some_iff.mp hget).1
                have hlt2 : prev.posIdx x < rP.st.cfg.length :=
                  Nat.lt_of_lt_of_le hlt1 rP.hlen_le
                exact ⟨by rw [rN.hpres _ hlt2, rP.hpres _ hlt1]; exact hget, heqv⟩
            hneg := fun x hx => by
              by_cases hxv : x = v
              · subst hxv
                simp only [↓reduceIte]
                exact ⟨rN.hget, rN.heqv⟩
              · simp only [hxv, ↓reduceIte]
                have hxlt : x.val < k := by
                  have hne : x.val ≠ k := fun h => hxv (Fin.ext h)
                  omega
                rcases prev.hneg x hxlt with ⟨hget, heqv⟩
                have hlt1 : prev.negIdx x < prev.st.cfg.length :=
                  (List.getElem?_eq_some_iff.mp hget).1
                have hlt2 : prev.negIdx x < rP.st.cfg.length :=
                  Nat.lt_of_lt_of_le hlt1 rP.hlen_le
                exact ⟨by rw [rN.hpres _ hlt2, rP.hpres _ hlt1]; exact hget, heqv⟩
            hlen := by
              have h0 := prev.hlen
              have hsP := rP.hsteps
              have hsN := rN.hsteps
              omega }

/-- Bottom-up linear-length constant-width Resolution refutation of `pebXorCNF G`:
every pebbling DAG `G` admits a weakening-free `ResConfigProof (pebXorCNF G)` of length at most
`26 * G.numVerts + 5` and maximum clause width at most `6`. -/
theorem pebXorCNF_linear_length_const_width (G : PebDAG) :
    ∃ π : ResConfigProof (pebXorCNF G),
      π.length ≤ 26 * G.numVerts + 5 ∧ π.maxWidth ≤ 6 := by
  let slots := buildVertSlots G G.numVerts (Nat.le_refl G.numVerts)
  obtain ⟨hPs_get, heqvPs⟩ := slots.hpos G.sink G.sink.isLt
  obtain ⟨hNs_get, heqvNs⟩ := slots.hneg G.sink G.sink.isLt
  let fP : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, true⟩, ⟨xorVarY G.sink, false⟩]
  let fN : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, false⟩, ⟨xorVarY G.sink, true⟩]
  have hfP : fP ∈ pebXorCNF G :=
    mem_pebXorCNF_of_falseClauses (by simp [pebXorFalseClauses, fP])
  have hfN : fN ∈ pebXorCNF G :=
    mem_pebXorCNF_of_falseClauses (by simp [pebXorFalseClauses, fN])
  have hwP : clauseWidth fP ≤ 6 := le_trans (clauseWidth_le_length fP) (by simp [fP])
  have hwN : clauseWidth fN ≤ 6 := le_trans (clauseWidth_le_length fN) (by simp [fN])
  let st1 := slots.st.pushDownload fN hfN hwN
  let st2 := st1.pushDownload fP hfP hwP
  have hlen1 : st1.cfg.length = slots.st.cfg.length + 1 := pushDownload_len slots.st fN hfN hwN
  have hPs_lt : slots.posIdx G.sink < slots.st.cfg.length :=
    (List.getElem?_eq_some_iff.mp hPs_get).1
  have hNs_lt : slots.negIdx G.sink < slots.st.cfg.length :=
    (List.getElem?_eq_some_iff.mp hNs_get).1
  have hPs2 : st2.cfg[slots.posIdx G.sink]? = some (slots.posClause G.sink) := by
    rw [pushDownload_pres st1 fP hfP hwP (by omega),
      pushDownload_pres slots.st fN hfN hwN hPs_lt]
    exact hPs_get
  have hNs2 : st2.cfg[slots.negIdx G.sink]? = some (slots.negClause G.sink) := by
    rw [pushDownload_pres st1 fP hfP hwP (by omega),
      pushDownload_pres slots.st fN hfN hwN hNs_lt]
    exact hNs_get
  have hfN2 : st2.cfg[slots.st.cfg.length]? = some fN := by
    rw [pushDownload_pres st1 fP hfP hwP (by omega)]
    exact pushDownload_self slots.st fN hfN hwN
  have hfP2 : st2.cfg[st1.cfg.length]? = some fP := pushDownload_self st1 fP hfP hwP
  let rBot := resolveXorVarPair G G.sink [] (by simp)
    (fun _ h => by cases h) (fun _ h => by cases h)
    st2 (slots.posIdx G.sink) (slots.negIdx G.sink) slots.st.cfg.length st1.cfg.length
    hPs2 hNs2 hfN2 hfP2 heqvPs heqvNs (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hbot_nil : rBot.out = [] := by
    by_contra hne
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil rBot.out hne
    have := (rBot.heqv l).mp hl
    cases this
  let π : ResConfigProof (pebXorCNF G) :=
    { steps := rBot.st.steps
      valid := rBot.st.hvalid
      derives_nil := by
        rw [rBot.st.hrun]
        have hmem : rBot.out ∈ rBot.st.cfg := List.mem_of_getElem? rBot.hget
        rwa [hbot_nil] at hmem }
  refine ⟨π, ?_, ?_⟩
  · have h0 := slots.hlen
    have hs1 : st1.steps.length = slots.st.steps.length + 1 := by
      simp [st1, DerState.pushDownload]
    have hs2 : st2.steps.length = st1.steps.length + 1 := by
      simp [st2, DerState.pushDownload]
    have hsR := rBot.hsteps
    change rBot.st.steps.length ≤ 26 * G.numVerts + 5
    omega
  · change resConfigTraceMaxWidth [] rBot.st.steps ≤ 6
    apply resConfigTraceMaxWidth_le
    intro m hm
    exact foldl_max_cfgMaxWidth_le m (rBot.st.hwidth m hm)


/-! ## Section 4: Hall Locality, `XORRefutation`, and Clause-Space vs. Width Separation -/

section Section4

open PNP.BlackboardProofSpaceCore (cfgResClauseSpace clauseSet)

/-- Finite Hall Marriage Theorem: if every `J ⊆ A` satisfies `J.card ≤ (J.biUnion N).card`,
there exists `f : α → β` mapping every `a ∈ A` injectively into `N a`. -/
private theorem hall_matching_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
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
            rw [← hn]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJA, hJneA⟩)
          obtain ⟨f₁, hf₁m, hf₁i⟩ := ih J.card hJ_lt J N (fun L hL => hhall L (hL.trans hJA)) rfl
          let U := J.biUnion N
          let N₂ : α → Finset β := fun a => N a \ U
          have hAJ_lt : (A \ J).card < m := by
            rw [← hn, Finset.card_sdiff_of_subset hJA]
            have := hJne.card_pos
            omega
          have hhall₂ : ∀ K ⊆ A \ J, K.card ≤ (K.biUnion N₂).card := by
            intro K hK
            have hKA : K ⊆ A := hK.trans Finset.sdiff_subset
            have hJK_disj : Disjoint J K := Finset.disjoint_sdiff.mono_right hK
            have hU_disj : Disjoint U (K.biUnion N₂) := by
              rw [Finset.disjoint_left]
              intro b hbU hbK
              rw [Finset.mem_biUnion] at hbK
              obtain ⟨k, _, hbk⟩ := hbK
              exact (Finset.mem_sdiff.mp hbk).2 hbU
            have hbi : (J ∪ K).biUnion N = U ∪ (K.biUnion N₂) := by
              ext b
              simp only [Finset.mem_biUnion, Finset.mem_union, U, N₂, Finset.mem_sdiff]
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
          refine ⟨fun a => if a ∈ J then f₁ a else f₂ a, ?_, ?_⟩
          · intro a ha
            by_cases haJ : a ∈ J
            · simp [haJ, hf₁m a haJ]
            · simp [haJ, (Finset.mem_sdiff.mp (hf₂m a (Finset.mem_sdiff.mpr ⟨ha, haJ⟩))).1]
          · intro a₁ ha₁ a₂ ha₂ heq
            by_cases h1 : a₁ ∈ J <;> by_cases h2 : a₂ ∈ J
            · simp only [h1, h2, ↓reduceIte] at heq; exact hf₁i a₁ h1 a₂ h2 heq
            · simp only [h1, h2, ↓reduceIte] at heq
              have hbU : f₁ a₁ ∈ U := Finset.mem_biUnion.mpr ⟨a₁, h1, hf₁m a₁ h1⟩
              have hbN : f₂ a₂ ∈ N₂ a₂ := hf₂m a₂ (Finset.mem_sdiff.mpr ⟨ha₂, h2⟩)
              exact absurd (heq ▸ hbU) (Finset.mem_sdiff.mp hbN).2
            · simp only [h1, h2, ↓reduceIte] at heq
              have hbU : f₁ a₂ ∈ U := Finset.mem_biUnion.mpr ⟨a₂, h2, hf₁m a₂ h2⟩
              have hbN : f₂ a₁ ∈ N₂ a₁ := hf₂m a₁ (Finset.mem_sdiff.mpr ⟨ha₁, h1⟩)
              exact absurd (heq.symm ▸ hbU) (Finset.mem_sdiff.mp hbN).2
            · simp only [h1, h2, ↓reduceIte] at heq
              exact hf₂i a₁ (Finset.mem_sdiff.mpr ⟨ha₁, h1⟩)
                a₂ (Finset.mem_sdiff.mpr ⟨ha₂, h2⟩) heq
        · push Not at htight
          obtain ⟨a₀, ha₀⟩ := hne
          have ha₀_non : (({a₀} : Finset α).biUnion N).Nonempty := by
            rw [← Finset.card_pos]
            have := hhall {a₀} (Finset.singleton_subset_iff.mpr ha₀)
            simp at this ⊢; exact this
          simp only [Finset.singleton_biUnion] at ha₀_non
          obtain ⟨b₀, hb₀⟩ := ha₀_non
          let A' := A.erase a₀
          let N' : α → Finset β := fun a => (N a).erase b₀
          have hA'_lt : A'.card < m := by
            rw [← hn]; exact Finset.card_erase_lt_of_mem ha₀
          have hhall' : ∀ K ⊆ A', K.card ≤ (K.biUnion N').card := by
            intro K hK
            by_cases hKne : K.Nonempty
            · have hKA : K ⊆ A := hK.trans (Finset.erase_subset _ _)
              have hKneA : K ≠ A := fun h =>
                Finset.notMem_erase a₀ A (hK (h ▸ ha₀))
              have hstrict := htight K hKA hKne hKneA
              have hsub : (K.biUnion N).erase b₀ ⊆ K.biUnion N' := by
                intro b hb
                obtain ⟨hne_b, hbU⟩ := Finset.mem_erase.mp hb
                rw [Finset.mem_biUnion] at hbU ⊢
                obtain ⟨k, hk, hbk⟩ := hbU
                exact ⟨k, hk, Finset.mem_erase.mpr ⟨hne_b, hbk⟩⟩
              have hcard := Finset.card_le_card hsub
              by_cases hb₀mem : b₀ ∈ K.biUnion N
              · rw [Finset.card_erase_of_mem hb₀mem] at hcard; omega
              · rw [Finset.erase_eq_of_notMem hb₀mem] at hcard; omega
            · rw [Finset.not_nonempty_iff_eq_empty.mp hKne]; simp
          obtain ⟨f', hf'm, hf'i⟩ := ih A'.card hA'_lt A' N' hhall' rfl
          refine ⟨fun a => if a = a₀ then b₀ else f' a, ?_, ?_⟩
          · intro a ha
            by_cases ha0 : a = a₀
            · subst ha0; simp [hb₀]
            · simp [ha0, Finset.mem_of_mem_erase (hf'm a (Finset.mem_erase.mpr ⟨ha0, ha⟩))]
          · intro a₁ ha₁ a₂ ha₂ heq
            by_cases h1 : a₁ = a₀ <;> by_cases h2 : a₂ = a₀
            · exact h1.trans h2.symm
            · simp only [h1, h2, ↓reduceIte] at heq
              exact absurd heq.symm
                (Finset.ne_of_mem_erase (hf'm a₂ (Finset.mem_erase.mpr ⟨h2, ha₂⟩)))
            · simp only [h1, h2, ↓reduceIte] at heq
              exact absurd heq
                (Finset.ne_of_mem_erase (hf'm a₁ (Finset.mem_erase.mpr ⟨h1, ha₁⟩)))
            · simp only [h1, h2, ↓reduceIte] at heq
              exact hf'i a₁ (Finset.mem_erase.mpr ⟨h1, ha₁⟩)
                a₂ (Finset.mem_erase.mpr ⟨h2, ha₂⟩) heq

/-- DAG vertex index `u.val / 2` corresponding to XOR-pair variable `u : Fin (2 * G.numVerts)`. -/
def xorVertOf {G : PebDAG} (u : Fin (2 * G.numVerts)) : Fin G.numVerts :=
  ⟨u.val / 2, by omega⟩

/-- `xorVertOf` recovers `v` from the first XOR variable `xorVarX v`. -/
@[simp] theorem xorVertOf_xorVarX {G : PebDAG} (v : Fin G.numVerts) :
    xorVertOf (xorVarX v) = v := by
  ext; simp [xorVertOf, xorVarX]

/-- `xorVertOf` recovers `v` from the second XOR variable `xorVarY v`. -/
@[simp] theorem xorVertOf_xorVarY {G : PebDAG} (v : Fin G.numVerts) :
    xorVertOf (xorVarY v) = v := by
  ext; simp [xorVertOf, xorVarY]; omega

/-- Partner variable (`y_v` if `u = x_v`, `x_v` if `u = y_v`) sharing DAG vertex `xorVertOf u`. -/
def xorPartner {G : PebDAG} (u : Fin (2 * G.numVerts)) : Fin (2 * G.numVerts) :=
  if u.val % 2 = 0 then xorVarY (xorVertOf u) else xorVarX (xorVertOf u)

/-- `xorPartner u` maps to the same DAG vertex as `u`. -/
@[simp] theorem xorVertOf_xorPartner {G : PebDAG} (u : Fin (2 * G.numVerts)) :
    xorVertOf (xorPartner u) = xorVertOf u := by
  unfold xorPartner; split_ifs <;> simp

/-- Every XOR variable is distinct from its partner variable. -/
theorem xorPartner_ne {G : PebDAG} (u : Fin (2 * G.numVerts)) : xorPartner u ≠ u := by
  intro h
  have hval := congrArg Fin.val h
  unfold xorPartner at hval
  split_ifs at hval
  · simp [xorVarY, xorVertOf] at hval; omega
  · simp [xorVarX, xorVertOf] at hval; omega

/-- Setting `u` to `b₁` and its partner to `b₁ ^^ b₂` sets `xorVal` at `xorVertOf u` to `b₂`. -/
theorem xorVal_eq_of_partner {G : PebDAG} (α : Assignment (2 * G.numVerts))
    (u : Fin (2 * G.numVerts)) (b₁ b₂ : Bool)
    (h1 : α u = b₁) (h2 : α (xorPartner u) = Bool.xor b₁ b₂) :
    xorVal α (xorVertOf u) = b₂ := by
  unfold xorVal xorPartner at *
  by_cases hmod : u.val % 2 = 0
  · have hu : u = xorVarX (xorVertOf u) := by
      ext; simp [xorVarX, xorVertOf]; omega
    simp only [hmod, ↓reduceIte] at h2
    rw [← hu, h1, h2]
    cases b₁ <;> cases b₂ <;> rfl
  · have hu : u = xorVarY (xorVertOf u) := by
      ext; simp [xorVarY, xorVertOf]; omega
    simp only [hmod, ↓reduceIte] at h2
    rw [← hu, h1, h2]
    cases b₁ <;> cases b₂ <;> rfl

/-- Set of DAG vertices mentioned by literals of a clause `c : Clause (2 * G.numVerts)`. -/
def clauseVerts {G : PebDAG} (c : Clause (2 * G.numVerts)) : Finset (Fin G.numVerts) :=
  (c.map (fun lt => xorVertOf lt.var)).toFinset

/-- Semantic XOR projection of a clause list `M`: vertex assignments `z : Fin G.numVerts → Bool`
realizable by some `2 * G.numVerts`-assignment `α` satisfying all clauses in `M`. -/
def SatXOR {G : PebDAG} (M : List (Clause (2 * G.numVerts))) :
    Set (Fin G.numVerts → Bool) :=
  { z | ∃ α : Assignment (2 * G.numVerts),
      (∀ v, xorVal α v = z v) ∧ ∀ c ∈ M, Clause.eval c α = true }

/-- Vertex set of a deduplicated `Finset (Lit ...)` clause. -/
def clauseSetVerts {G : PebDAG} (s : Finset (Lit (2 * G.numVerts))) :
    Finset (Fin G.numVerts) :=
  s.image (fun lt => xorVertOf lt.var)

/-- **Hall Locality Lemma for `SatXOR` (`satXOR_hall_local`):**
for any clause list `M`, there exists a vertex support `S` of size `≤ cfgResClauseSpace M`
such that membership in `SatXOR M` depends only on the coordinates in `S`. -/
theorem satXOR_hall_local {G : PebDAG} (M : List (Clause (2 * G.numVerts))) :
    ∃ S : Finset (Fin G.numVerts), S.card ≤ cfgResClauseSpace M ∧
      ∀ z z' : Fin G.numVerts → Bool, (∀ v ∈ S, z' v = z v) → z ∈ SatXOR M → z' ∈ SatXOR M := by
  classical
  let F : Finset (Finset (Lit (2 * G.numVerts))) := (M.map clauseSet).toFinset
  by_cases hnil : (∅ : Finset (Lit (2 * G.numVerts))) ∈ F
  · refine ⟨∅, by simp, fun z z' _ hz => ?_⟩
    obtain ⟨α, _, hαM⟩ := hz
    simp only [F, List.mem_toFinset, List.mem_map] at hnil
    obtain ⟨c, hcM, hce⟩ := hnil
    have hfalse := hαM c hcM
    rw [Clause.eval_eq_true_iff] at hfalse
    obtain ⟨lt, hlt, _⟩ := hfalse
    have : lt ∈ (∅ : Finset (Lit (2 * G.numVerts))) := hce ▸ (List.mem_toFinset.mpr hlt)
    cases this
  · let _ : Nonempty (Fin G.numVerts) := ⟨⟨0, G.hasVert⟩⟩
    let surp : Finset (Finset (Lit (2 * G.numVerts))) → Int :=
      fun K => (K.card : Int) - ((K.biUnion clauseSetVerts).card : Int)
    have hpow_ne : F.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset F)⟩
    obtain ⟨K, hKpow, hKmax⟩ := Finset.exists_max_image F.powerset surp hpow_ne
    have hKF : K ⊆ F := Finset.mem_powerset.mp hKpow
    let S : Finset (Fin G.numVerts) := K.biUnion clauseSetVerts
    have hS_eq : S.card = (K.biUnion clauseSetVerts).card := rfl
    have hS_le_K : S.card ≤ K.card := by
      have h0 := hKmax ∅ (Finset.mem_powerset.mpr (Finset.empty_subset F))
      simp only [surp, Finset.card_empty, Finset.biUnion_empty, Int.ofNat_zero, sub_self] at h0
      rw [hS_eq]; omega
    have hS_le_M : S.card ≤ cfgResClauseSpace M :=
      le_trans hS_le_K (Finset.card_le_card hKF)
    let A := F \ K
    let N' : Finset (Lit (2 * G.numVerts)) → Finset (Fin G.numVerts) :=
      fun c => clauseSetVerts c \ S
    have hhall : ∀ J ⊆ A, J.card ≤ (J.biUnion N').card := by
      intro J hJ
      have hJF : J ⊆ F := hJ.trans Finset.sdiff_subset
      have hKJ_disj : Disjoint K J := Finset.disjoint_sdiff.mono_right hJ
      have hS_disj : Disjoint S (J.biUnion N') := by
        rw [Finset.disjoint_left]
        intro v hvS hvJ
        rw [Finset.mem_biUnion] at hvJ
        obtain ⟨c, _, hvc⟩ := hvJ
        exact (Finset.mem_sdiff.mp hvc).2 hvS
      have hbi : (K ∪ J).biUnion clauseSetVerts = S ∪ J.biUnion N' := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_union, S, N', Finset.mem_sdiff]
        constructor
        · rintro ⟨c, hc | hc, hvc⟩
          · exact Or.inl ⟨c, hc, hvc⟩
          · by_cases hvS : ∃ k ∈ K, v ∈ clauseSetVerts k
            · exact Or.inl hvS
            · exact Or.inr ⟨c, hc, hvc, hvS⟩
        · rintro (⟨c, hc, hvc⟩ | ⟨c, hc, hvc, _⟩)
          · exact ⟨c, Or.inl hc, hvc⟩
          · exact ⟨c, Or.inr hc, hvc⟩
      have hmax := hKmax (K ∪ J) (Finset.mem_powerset.mpr (Finset.union_subset hKF hJF))
      dsimp only [surp] at hmax
      rw [Finset.card_union_of_disjoint hKJ_disj, hbi,
        Finset.card_union_of_disjoint hS_disj, hS_eq] at hmax
      omega
    obtain ⟨f, hfm, hfi⟩ := hall_matching_finset A N' hhall
    refine ⟨S, hS_le_M, fun z z' hagree hz => ?_⟩
    obtain ⟨α, hαz, hαM⟩ := hz
    let α' : Assignment (2 * G.numVerts) := fun u =>
      let v := xorVertOf u
      if hvS : v ∈ S then α u
      else if hEx : ∃ c ∈ A, f c = v then
        let c := Classical.choose hEx
        have hcA : c ∈ A := (Classical.choose_spec hEx).1
        have hfc : f c = v := (Classical.choose_spec hEx).2
        have hlit : ∃ lt ∈ c, xorVertOf lt.var = v := by
          have hvc : v ∈ clauseSetVerts c := hfc ▸ (Finset.mem_sdiff.mp (hfm c hcA)).1
          simpa [clauseSetVerts] using hvc
        let lt := Classical.choose hlit
        if u = lt.var then lt.sign else Bool.xor lt.sign (z' v)
      else if u = xorVarX v then z' v else false
    refine ⟨α', fun v => ?_, fun cl hclM => ?_⟩
    · by_cases hvS : v ∈ S
      · have hx : α' (xorVarX v) = α (xorVarX v) := by simp [α', hvS]
        have hy : α' (xorVarY v) = α (xorVarY v) := by simp [α', hvS]
        rw [xorVal, hx, hy]; exact (hαz v).trans (hagree v hvS).symm
      · by_cases hEx : ∃ c ∈ A, f c = v
        · let c := Classical.choose hEx
          have hcA : c ∈ A := (Classical.choose_spec hEx).1
          have hfc : f c = v := (Classical.choose_spec hEx).2
          have hlit : ∃ lt ∈ c, xorVertOf lt.var = v := by
            have hvc : v ∈ clauseSetVerts c := hfc ▸ (Finset.mem_sdiff.mp (hfm c hcA)).1
            simpa [clauseSetVerts] using hvc
          let lt := Classical.choose hlit
          have hlt_v : xorVertOf lt.var = v := (Classical.choose_spec hlit).2
          have h1 : α' lt.var = lt.sign := by
            simp [α', hlt_v, hvS, hEx, c, lt]
          have h2 : α' (xorPartner lt.var) = Bool.xor lt.sign (z' v) := by
            have hne := xorPartner_ne lt.var
            simp [α', hlt_v, hvS, hEx, hne, c, lt]
          simpa [hlt_v] using xorVal_eq_of_partner α' lt.var lt.sign (z' v) h1 h2
        · have hx : α' (xorVarX v) = z' v := by simp [α', hvS, hEx]
          have hy : α' (xorVarY v) = false := by
            have hne : xorVarY v ≠ xorVarX v := xorVarY_ne_xorVarX v v
            simp [α', hvS, hEx, hne]
          simp [xorVal, hx, hy]
    · let c := clauseSet cl
      have hcF : c ∈ F := by
        simp only [F, List.mem_toFinset, List.mem_map]
        exact ⟨cl, hclM, rfl⟩
      by_cases hcK : c ∈ K
      · rw [Clause.eval_eq_true_iff]
        obtain ⟨lt, hlt_mem, hlt_eq⟩ := (Clause.eval_eq_true_iff cl α).mp (hαM cl hclM)
        refine ⟨lt, hlt_mem, ?_⟩
        have hvS : xorVertOf lt.var ∈ S := Finset.mem_biUnion.mpr
          ⟨c, hcK, by simp [clauseSetVerts]; exact ⟨lt, List.mem_toFinset.mpr hlt_mem, rfl⟩⟩
        simpa [Lit.eval, α', hvS] using hlt_eq
      · have hcA : c ∈ A := Finset.mem_sdiff.mpr ⟨hcF, hcK⟩
        have hfcS : f c ∉ S := (Finset.mem_sdiff.mp (hfm c hcA)).2
        have hEx : ∃ c' ∈ A, f c' = f c := ⟨c, hcA, rfl⟩
        let c' := Classical.choose hEx
        have hc'A : c' ∈ A := (Classical.choose_spec hEx).1
        have hfc' : f c' = f c := (Classical.choose_spec hEx).2
        have hcc' : c' = c := hfi c' hc'A c hcA hfc'
        have hlit : ∃ lt ∈ c', xorVertOf lt.var = f c := by
          have hvc : f c ∈ clauseSetVerts c' := hfc' ▸ (Finset.mem_sdiff.mp (hfm c' hc'A)).1
          simpa [clauseSetVerts] using hvc
        let lt := Classical.choose hlit
        have hlt_c : lt ∈ c := hcc' ▸ (Classical.choose_spec hlit).1
        have hlt_mem : lt ∈ cl := List.mem_toFinset.mp hlt_c
        have hlt_v : xorVertOf lt.var = f c := (Classical.choose_spec hlit).2
        rw [Clause.eval_eq_true_iff]
        refine ⟨lt, hlt_mem, ?_⟩
        have h1 : α' lt.var = lt.sign := by
          simp [α', hlt_v, hfcS, hEx, c', lt]
        simp [Lit.eval, h1]

/-- Semantic constraint at DAG vertex `v` in `pebXorCNF G`: `z v = true` for a source, or
`(z u && z w) = true → z v = true` for an internal vertex with parents `(u, w)`. -/
def pebVertAx (G : PebDAG) (v : Fin G.numVerts) (z : Fin G.numVerts → Bool) : Prop :=
  match G.parents v with
  | none => z v = true
  | some (u, w) => (z u && z w) = true → z v = true

/-- Semantic XOR-refutation sequence `(sets t, supports t)` for `0 ≤ t ≤ len`. -/
structure XORRefutation (G : PebDAG) where
  len : Nat
  maxSpace : Nat
  sets : Nat → Set (Fin G.numVerts → Bool)
  supports : Nat → Finset (Fin G.numVerts)
  start_univ : sets 0 = Set.univ
  end_empty : sets len = ∅
  support_card_le : ∀ t, t ≤ len → (supports t).card ≤ maxSpace
  local_sets : ∀ t, t ≤ len → ∀ z z' : Fin G.numVerts → Bool,
    (∀ v ∈ supports t, z' v = z v) → z ∈ sets t → z' ∈ sets t
  step_valid : ∀ t, t < len →
    (sets t ⊆ sets (t + 1)) ∨
    (∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1) ∧ sets (t + 1) ⊆ sets t) ∨
    (sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1) ∧ sets (t + 1) ⊆ sets t)

private theorem satXOR_nil (G : PebDAG) : SatXOR (G := G) [] = Set.univ := by
  ext z
  simp only [SatXOR, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨fun u => if u.val % 2 = 0 then z (xorVertOf u) else false, fun v => ?_, fun _ h => by cases h⟩
  have h1 : (xorVarX v).val % 2 = 0 := by simp [xorVarX]
  have h2 : (xorVarY v).val % 2 ≠ 0 := by simp [xorVarY]
  simp [xorVal, h1, h2]

private theorem resConfigRun_take_mem_trace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (t : Nat) :
    resConfigRun cfg (ss.take t) ∈ resConfigTrace cfg ss := by
  induction ss generalizing cfg t with
  | nil => simp [resConfigRun, resConfigTrace]
  | cons s ss ih =>
      cases t with
      | zero => simp [resConfigRun, resConfigTrace]
      | succ k => exact List.mem_cons_of_mem _ (ih (s.next cfg) k)

private theorem resConfigValid_take_step {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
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

/-- **Reduction from `ResConfigProof (pebXorCNF G)` to `XORRefutation G`:**
every blackboard resolution refutation of `pebXorCNF G` produces an `XORRefutation G`
of the same step length `π.length` and support size `≤ π.clauseSpace`. -/
theorem resConfig_to_xorRefutation {G : PebDAG} (π : ResConfigProof (pebXorCNF G)) :
    ∃ ref : XORRefutation G, ref.len = π.length ∧ ref.maxSpace = π.clauseSpace := by
  classical
  let cfgAt : Nat → List (Clause (2 * G.numVerts)) := fun t => resConfigRun [] (π.steps.take t)
  have hsup : ∀ t, ∃ S : Finset (Fin G.numVerts), S.card ≤ cfgResClauseSpace (cfgAt t) ∧
      ∀ z z' : Fin G.numVerts → Bool, (∀ v ∈ S, z' v = z v) →
        z ∈ SatXOR (cfgAt t) → z' ∈ SatXOR (cfgAt t) :=
    fun t => satXOR_hall_local (cfgAt t)
  let supports : Nat → Finset (Fin G.numVerts) := fun t => Classical.choose (hsup t)
  let ref : XORRefutation G := {
    len := π.steps.length
    maxSpace := π.clauseSpace
    sets := fun t => SatXOR (cfgAt t)
    supports := supports
    start_univ := by simp only [cfgAt, List.take_zero, resConfigRun]; exact satXOR_nil G
    end_empty := by
      ext z
      simp only [SatXOR, cfgAt, List.take_length, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro α _ hall
      have hfalse := hall [] π.derives_nil
      simp [Clause.eval] at hfalse
    support_card_le := fun t _ => by
      have h1 := (Classical.choose_spec (hsup t)).1
      have hmem : cfgAt t ∈ resConfigTrace [] π.steps := resConfigRun_take_mem_trace [] π.steps t
      exact le_trans h1 (cfgResClauseSpace_le_resConfig_clauseSpace π hmem)
    local_sets := fun t _ => (Classical.choose_spec (hsup t)).2
    step_valid := fun t ht => by
      obtain ⟨hval, hnext⟩ := resConfigValid_take_step (pebXorCNF G) [] π.steps t ht π.valid
      change cfgAt (t + 1) = (π.steps[t]'ht).next (cfgAt t) at hnext
      cases hs : π.steps[t]'ht with
      | download c =>
          rw [hs] at hval hnext
          simp only [ResConfigStep.isValid, decide_eq_true_eq] at hval
          simp only [ResConfigStep.next] at hnext
          have hsub : SatXOR (cfgAt (t + 1)) ⊆ SatXOR (cfgAt t) := by
            intro z ⟨α, hαz, hαM⟩
            exact ⟨α, hαz, fun cl hcl => hαM cl (hnext ▸ List.mem_append_left _ hcl)⟩
          simp only [pebXorCNF, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and] at hval
          rcases hval with ⟨v, hv⟩ | hsink
          · right; left; refine ⟨v, ?_, hsub⟩
            rintro z ⟨⟨α, hαz, hαM⟩, hvz⟩
            refine ⟨α, hαz, fun cl hcl => ?_⟩
            rw [hnext, List.mem_append, List.mem_singleton] at hcl
            rcases hcl with hcl | rfl
            · exact hαM cl hcl
            · dsimp only [pebXorVertexClauses] at hv
              dsimp only [pebVertAx] at hvz
              cases hp : G.parents v with
              | none =>
                  rw [hp] at hv hvz
                  exact (pebXorTrueClauses_eval_iff α v).mpr (by rw [hαz v]; exact hvz) cl hv
              | some uw =>
                  rw [hp] at hv hvz
                  exact (pebXorInternalClauses_eval_iff α uw.1 uw.2 v).mpr
                    (fun h => by rw [hαz v]; exact hvz (by rw [← hαz uw.1, ← hαz uw.2]; exact h))
                    cl hv
          · right; right; refine ⟨?_, hsub⟩
            rintro z ⟨⟨α, hαz, hαM⟩, hsz⟩
            refine ⟨α, hαz, fun cl hcl => ?_⟩
            rw [hnext, List.mem_append, List.mem_singleton] at hcl
            rcases hcl with hcl | rfl
            · exact hαM cl hcl
            · exact (pebXorFalseClauses_eval_iff α G.sink).mpr
                (by rw [hαz G.sink]; exact hsz) cl hsink
      | resolve v iL iR =>
          rw [hs] at hval hnext
          simp only [ResConfigStep.next] at hnext
          left
          intro z ⟨α, hαz, hαM⟩
          refine ⟨α, hαz, fun cl hcl => ?_⟩
          rw [hnext, List.mem_append, List.mem_singleton] at hcl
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
                      rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiL
                    have hcR : (cfgAt t).getD iR [] = cR := by
                      rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiR
                    rw [hcL, hcR]
                    exact exactResolvent_eval_true
                      (hαM cL (List.mem_of_getElem? hiL))
                      (hαM cR (List.mem_of_getElem? hiR))
      | erase keep =>
          rw [hs] at hval hnext
          simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at hval
          simp only [ResConfigStep.next] at hnext
          left
          intro z ⟨α, hαz, hαM⟩
          refine ⟨α, hαz, fun cl hcl => ?_⟩
          rw [hnext, List.mem_map] at hcl
          obtain ⟨i, hi, rfl⟩ := hcl
          have hi_lt : i < (cfgAt t).length := hval.2 i hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
          exact hαM _ (List.getElem_mem hi_lt)
  }
  exact ⟨ref, rfl, rfl⟩

end Section4

/-! ## Section 5: Resolution Time–Space Trade-Offs via Pebbling Substitution -/

section Section5

/-- Base dummy source vertex (`index 0`) in `csTradeoffDAG k L m`. -/
def csBaseVert (k L m : Nat) : Fin (1 + k * (L + 1) + m * k) :=
  ⟨0, by omega⟩

/-- Chain vertex `(i, t)` (`0 ≤ i < k`, `0 ≤ t ≤ L`) at index `1 + i * (L + 1) + t`
in `csTradeoffDAG k L m`. -/
def csChainVert (k L m : Nat) (i : Fin k) (t : Fin (L + 1)) :
    Fin (1 + k * (L + 1) + m * k) :=
  ⟨1 + i.val * (L + 1) + t.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have ht : t.val < L + 1 := t.isLt
    have hmul : i.val * (L + 1) + (L + 1) ≤ k * (L + 1) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (L + 1) hi
    omega⟩

/-- Spine vertex `sp(j, i)` (`0 ≤ j < m`, `0 ≤ i < k`) at index `1 + k * (L + 1) + j * k + i`
in `csTradeoffDAG k L m`. -/
def csSpineVert (k L m : Nat) (j : Fin m) (i : Fin k) :
    Fin (1 + k * (L + 1) + m * k) :=
  ⟨1 + k * (L + 1) + j.val * k + i.val, by
    have hj : j.val + 1 ≤ m := j.isLt
    have hi : i.val < k := i.isLt
    have hmul : j.val * k + k ≤ m * k := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hj
    omega⟩

/-- Predecessor assignment for `csTradeoffDAG k L m`: `k` parallel chains of length `L + 1`
feeding into `m` spine blocks of length `k` each. -/
def csTradeoffParents (k L m : Nat) (_hk : 2 ≤ k) (hL : 1 ≤ L) (_hm : 1 ≤ m)
    (v : Fin (1 + k * (L + 1) + m * k)) :
    Option (Fin (1 + k * (L + 1) + m * k) × Fin (1 + k * (L + 1) + m * k)) :=
  if h0 : v.val = 0 then none
  else if hch : v.val ≤ k * (L + 1) then
    let pos := v.val - 1
    let i := pos / (L + 1)
    let t := pos % (L + 1)
    have hi : i < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have ht : t < L + 1 := Nat.mod_lt _ (by omega)
    if ht0 : t = 0 then none
    else if ht1 : t = 1 then
      some (csChainVert k L m ⟨i, hi⟩ ⟨0, by omega⟩, csBaseVert k L m)
    else
      some (csChainVert k L m ⟨i, hi⟩ ⟨t - 1, by omega⟩,
        csChainVert k L m ⟨i, hi⟩ ⟨0, by omega⟩)
  else
    let sp := v.val - (1 + k * (L + 1))
    have hsp : sp < m * k := by omega
    let j := sp / k
    let i := sp % k
    have hj : j < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsp)
    have hi : i < k := Nat.mod_lt _ (by omega)
    if hsp0 : sp = 0 then
      some (csBaseVert k L m, csChainVert k L m ⟨0, by omega⟩ ⟨L, by omega⟩)
    else
      let sp' := sp - 1
      let j' := sp' / k
      let i' := sp' % k
      have hj' : j' < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hi' : i' < k := Nat.mod_lt _ (by omega)
      some (csSpineVert k L m ⟨j', hj'⟩ ⟨i', hi'⟩, csChainVert k L m ⟨i, hi⟩ ⟨L, by omega⟩)

/-- **Time–Space Trade-Off Pebbling DAG (`csTradeoffDAG k L m`):**
`k ≥ 2` disjoint chains of length `L + 1` linked across `m ≥ 1` spine blocks of size `k`. -/
def csTradeoffDAG (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) : PebDAG where
  numVerts := 1 + k * (L + 1) + m * k
  hasVert := by omega
  sink := csSpineVert k L m ⟨m - 1, by omega⟩ ⟨k - 1, by omega⟩
  parents := csTradeoffParents k L m hk hL hm
  acyclic := by
    intro v u w hp; dsimp only [csTradeoffParents] at hp
    by_cases h0 : v.val = 0
    · simp [h0] at hp
    · by_cases hch : v.val ≤ k * (L + 1)
      · simp only [h0, hch, ↓reduceDIte] at hp
        by_cases ht0 : (v.val - 1) % (L + 1) = 0
        · simp [ht0] at hp
        · by_cases ht1 : (v.val - 1) % (L + 1) = 1 <;>
            · simp only [ht0, ht1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩
              dsimp only [csChainVert, csBaseVert]
              have hdiv := Nat.div_add_mod (v.val - 1) (L + 1)
              rw [Nat.mul_comm (L + 1) _] at hdiv; omega
      · simp only [h0, hch, ↓reduceDIte] at hp
        by_cases hsp0 : v.val - (1 + k * (L + 1)) = 0
        · simp only [hsp0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩; dsimp only [csBaseVert, csChainVert]
          have hmul : 1 * (L + 1) ≤ k * (L + 1) := Nat.mul_le_mul_right (L + 1) (by omega)
          omega
        · simp only [hsp0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩; dsimp only [csSpineVert, csChainVert]
          have hsp1 := Nat.div_add_mod (v.val - (1 + k * (L + 1)) - 1) k
          rw [Nat.mul_comm k _] at hsp1
          have hi : (v.val - (1 + k * (L + 1))) % k + 1 ≤ k := Nat.mod_lt _ (by omega)
          have hmul : ((v.val - (1 + k * (L + 1))) % k) * (L + 1) + (L + 1) ≤ k * (L + 1) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (L + 1) hi
          omega
  distinct_parents := by
    intro v u w hp; dsimp only [csTradeoffParents] at hp
    by_cases h0 : v.val = 0
    · simp [h0] at hp
    · by_cases hch : v.val ≤ k * (L + 1)
      · simp only [h0, hch, ↓reduceDIte] at hp
        by_cases ht0 : (v.val - 1) % (L + 1) = 0
        · simp [ht0] at hp
        · by_cases ht1 : (v.val - 1) % (L + 1) = 1 <;>
            · simp only [ht0, ht1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩; intro heq; have hval := congrArg Fin.val heq
              dsimp only [csChainVert, csBaseVert] at hval; omega
      · simp only [h0, hch, ↓reduceDIte] at hp
        by_cases hsp0 : v.val - (1 + k * (L + 1)) = 0
        · simp only [hsp0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩; intro heq; have hval := congrArg Fin.val heq
          dsimp only [csBaseVert, csChainVert] at hval; omega
        · simp only [hsp0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩; intro heq; have hval := congrArg Fin.val heq
          dsimp only [csSpineVert, csChainVert] at hval
          have hi : (v.val - (1 + k * (L + 1))) % k + 1 ≤ k := Nat.mod_lt _ (by omega)
          have hmul : ((v.val - (1 + k * (L + 1))) % k) * (L + 1) + (L + 1) ≤ k * (L + 1) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (L + 1) hi
          omega

private theorem csChainVert_sub_eq {k L m : Nat} (i : Fin k) (t : Fin (L + 1)) :
    (csChainVert k L m i t).val - 1 = t.val + (L + 1) * i.val := by
  dsimp only [csChainVert]; rw [Nat.mul_comm i.val (L + 1)]; omega

private theorem csChainVert_div_mod {k L m : Nat} (i : Fin k) (t : Fin (L + 1)) :
    ((csChainVert k L m i t).val - 1) / (L + 1) = i.val ∧
    ((csChainVert k L m i t).val - 1) % (L + 1) = t.val := by
  rw [csChainVert_sub_eq]
  exact ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt t.isLt, Nat.zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]⟩

private theorem csSpineVert_div_mod {k L m : Nat} (j : Fin m) (i : Fin k) :
    ((csSpineVert k L m j i).val - (1 + k * (L + 1))) / k = j.val ∧
    ((csSpineVert k L m j i).val - (1 + k * (L + 1))) % k = i.val := by
  have hsub : (csSpineVert k L m j i).val - (1 + k * (L + 1)) = i.val + k * j.val := by
    dsimp only [csSpineVert]; rw [Nat.mul_comm j.val k]; omega
  rw [hsub]
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  exact ⟨by rw [Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt i.isLt, Nat.zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]⟩

/-- Canonical block assignment `w_j` (`0 ≤ j ≤ m`): sets `base` and all chains `true`,
spine blocks `< j` to `true`, and spine blocks `≥ j` to `false`. -/
private def csWAssign (k L m j : Nat) (v : Fin (1 + k * (L + 1) + m * k)) : Bool :=
  if v.val ≤ k * (L + 1) then true
  else decide ((v.val - (1 + k * (L + 1))) / k < j)

/-- Cut assignment `zCut k L m j iStar ell`: like `csWAssign j`, except chain `iStar`
becomes `false` from level `ell` upward and spine block `j` is `true` on positions `< iStar`. -/
private def csZCut (k L m j iStar ell : Nat) (v : Fin (1 + k * (L + 1) + m * k)) : Bool :=
  if v.val = 0 then true
  else if v.val ≤ k * (L + 1) then
    let pos := v.val - 1
    let i := pos / (L + 1)
    let t := pos % (L + 1)
    if i = iStar ∧ ell ≤ t then false else true
  else
    let sp := v.val - (1 + k * (L + 1))
    let bj := sp / k
    let bi := sp % k
    if bj < j then true else if bj = j ∧ bi < iStar then true else false

private def csChainPos (k L m : Nat) (i : Fin k) :
    Finset (Fin (1 + k * (L + 1) + m * k)) :=
  (Finset.univ : Finset (Fin L)).image (fun d => csChainVert k L m i ⟨d.val + 1, by omega⟩)

private def csSpineBlock (k L m : Nat) (j : Fin m) :
    Finset (Fin (1 + k * (L + 1) + m * k)) :=
  (Finset.univ : Finset (Fin k)).image (fun i => csSpineVert k L m j i)

private theorem csChainPos_disjoint {k L m : Nat} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    Disjoint (csChainPos k L m i₁) (csChainPos k L m i₂) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  simp only [csChainPos, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨d₁, rfl⟩ := h1; obtain ⟨d₂, heq⟩ := h2
  have hd1 := d₁.isLt; have hd2 := d₂.isLt
  have h1 := (csChainVert_div_mod (L := L) (m := m) i₁ ⟨d₁.val + 1, by omega⟩).1
  have h2 := (csChainVert_div_mod (L := L) (m := m) i₂ ⟨d₂.val + 1, by omega⟩).1
  rw [heq] at h2; exact hne (Fin.ext (by omega))

private theorem csSpineBlock_disjoint {k L m : Nat} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    Disjoint (csSpineBlock k L m j₁) (csSpineBlock k L m j₂) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  simp only [csSpineBlock, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨i₁, rfl⟩ := h1; obtain ⟨i₂, heq⟩ := h2
  have h1 := csSpineVert_div_mod (L := L) j₁ i₁
  have h2 := csSpineVert_div_mod (L := L) j₂ i₂
  rw [heq] at h2; exact hne (Fin.ext (by omega))

private theorem csZCut_agree {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (_hm : 1 ≤ m)
    (j : Fin m) (iStar : Fin k) {ell : Nat} (hell1 : 1 ≤ ell) (_hellL : ell ≤ L)
    {v : Fin (1 + k * (L + 1) + m * k)}
    (hv1 : v ∉ csChainPos k L m iStar) (hv2 : v ∉ csSpineBlock k L m j) :
    csZCut k L m j.val iStar.val ell v = csWAssign k L m j.val v := by
  dsimp only [csZCut, csWAssign]
  by_cases h0 : v.val = 0
  · simp [h0]
  · by_cases hch : v.val ≤ k * (L + 1)
    · simp only [h0, hch, ↓reduceIte]
      split_ifs with hcond
      · exfalso; apply hv1; simp only [csChainPos, Finset.mem_image, Finset.mem_univ, true_and]
        have ht : (v.val - 1) % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
        refine ⟨⟨(v.val - 1) % (L + 1) - 1, by omega⟩, ?_⟩; ext; dsimp only [csChainVert]
        have hdiv := Nat.div_add_mod (v.val - 1) (L + 1)
        rw [Nat.mul_comm (L + 1) _, hcond.1] at hdiv; omega
      · rfl
    · simp only [h0, hch, ↓reduceIte]
      have hbj_ne : (v.val - (1 + k * (L + 1))) / k ≠ j.val := by
        intro heq; apply hv2; simp only [csSpineBlock, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨(v.val - (1 + k * (L + 1))) % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
        ext; dsimp only [csSpineVert]
        have hdiv := Nat.div_add_mod (v.val - (1 + k * (L + 1))) k
        rw [Nat.mul_comm k _, heq] at hdiv; omega
      split_ifs with h1 h2
      · simp [h1]
      · exact absurd h2.1 hbj_ne
      · simp [h1]

@[simp] private theorem csZCut_base (k L m j iStar ell : Nat) :
    csZCut k L m j iStar ell (csBaseVert k L m) = true := by
  simp [csZCut, csBaseVert]

@[simp] private theorem csZCut_chain {k L m : Nat} (j iStar ell : Nat) (i : Fin k)
    (t : Fin (L + 1)) :
    csZCut k L m j iStar ell (csChainVert k L m i t) =
      if i.val = iStar ∧ ell ≤ t.val then false else true := by
  dsimp only [csZCut, csChainVert]
  have hi : i.val + 1 ≤ k := i.isLt
  have hmul : i.val * (L + 1) + (L + 1) ≤ k * (L + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (L + 1) hi
  have ht : t.val < L + 1 := t.isLt
  have h0 : ¬ (1 + i.val * (L + 1) + t.val = 0) := by omega
  have hch : 1 + i.val * (L + 1) + t.val ≤ k * (L + 1) := by omega
  have hdm := csChainVert_div_mod (m := m) i t
  dsimp only [csChainVert] at hdm
  simp only [h0, hch, ↓reduceIte, hdm.1, hdm.2]

@[simp] private theorem csZCut_spine {k L m : Nat} (j iStar ell : Nat)
    (bj : Fin m) (bi : Fin k) :
    csZCut k L m j iStar ell (csSpineVert k L m bj bi) =
      if bj.val < j then true else if bj.val = j ∧ bi.val < iStar then true else false := by
  dsimp only [csZCut, csSpineVert]
  have h0 : ¬ (1 + k * (L + 1) + bj.val * k + bi.val = 0) := by omega
  have hch : ¬ (1 + k * (L + 1) + bj.val * k + bi.val ≤ k * (L + 1)) := by omega
  have hdm := csSpineVert_div_mod (L := L) bj bi
  dsimp only [csSpineVert] at hdm
  simp only [h0, hch, ↓reduceIte, hdm.1, hdm.2]

private theorem csZCut_sink {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (j : Fin m) (iStar : Fin k) (ell : Nat) :
    csZCut k L m j.val iStar.val ell (csTradeoffDAG k L m hk hL hm).sink = false := by
  dsimp only [csTradeoffDAG]
  rw [csZCut_spine]
  have hj := j.isLt
  have hi := iStar.isLt
  dsimp only
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem csZCut_pebVertAx {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (j : Fin m) (iStar : Fin k) {ell : Nat} (hell1 : 1 ≤ ell) (hellL : ell ≤ L)
    (v : Fin (1 + k * (L + 1) + m * k))
    (hne : v ≠ csChainVert k L m iStar ⟨ell, by omega⟩) :
    pebVertAx (csTradeoffDAG k L m hk hL hm) v (csZCut k L m j.val iStar.val ell) := by
  dsimp only [pebVertAx, csTradeoffDAG, csTradeoffParents]
  by_cases h0 : v.val = 0
  · simp [csZCut, h0]
  · by_cases hch : v.val ≤ k * (L + 1)
    · simp only [h0, hch, ↓reduceDIte]
      by_cases ht0 : (v.val - 1) % (L + 1) = 0
      · simp [csZCut, h0, hch, ht0]; right; omega
      · by_cases ht1 : (v.val - 1) % (L + 1) = 1
        · simp only [ht1, ↓reduceDIte, Bool.and_eq_true]
          intro _
          conv_lhs => dsimp only [csZCut]
          simp only [h0, hch, ↓reduceIte]
          by_cases hi : (v.val - 1) / (L + 1) = iStar.val
          · have hne1 : ell ≠ 1 := fun h1 => hne (by
              ext; dsimp only [csChainVert]; have := Nat.div_add_mod (v.val - 1) (L + 1)
              rw [h1, ← hi, ← ht1, Nat.mul_comm (L + 1) _] at *; omega)
            have : ¬ (ell ≤ 1) := by omega
            simp [hi, ht1, this]
          · simp [hi]
        · simp only [ht0, ht1, ↓reduceDIte, Bool.and_eq_true, csZCut_chain]
          intro ⟨hL_true, _⟩
          conv_lhs => dsimp only [csZCut]
          simp only [h0, hch, ↓reduceIte]
          split_ifs with hc
          · have hlt : ell < (v.val - 1) % (L + 1) := by
              rcases Nat.eq_or_lt_of_le hc.2 with hEq | hLt
              · exfalso; apply hne; ext; dsimp only [csChainVert]
                have := Nat.div_add_mod (v.val - 1) (L + 1)
                rw [← hc.1, ← hEq, Nat.mul_comm (L + 1) _] at *; omega
              · exact hLt
            have hfail : (v.val - 1) / (L + 1) = iStar.val ∧ ell ≤ (v.val - 1) % (L + 1) - 1 :=
              ⟨hc.1, by omega⟩
            simp [hfail] at hL_true
          · rfl
    · simp only [h0, hch, ↓reduceDIte]
      by_cases hsp0 : v.val - (1 + k * (L + 1)) = 0
      · simp only [hsp0, ↓reduceDIte, Bool.and_eq_true, csZCut_base, csZCut_chain]
        intro ⟨_, hR_true⟩
        conv_lhs => dsimp only [csZCut]
        simp only [h0, hch, ↓reduceIte]
        simp only [hsp0, Nat.zero_div, Nat.zero_mod]
        split_ifs with h1 h2
        · rfl
        · rfl
        · have hi0 : iStar.val = 0 := by omega
          simp [hi0, hellL] at hR_true
      · simp only [hsp0, ↓reduceDIte, Bool.and_eq_true, csZCut_spine, csZCut_chain]
        intro ⟨hL_true, hR_true⟩; conv_lhs => dsimp only [csZCut]
        simp only [h0, hch, ↓reduceIte]
        let sp := v.val - (1 + k * (L + 1))
        by_cases heq : sp / k = j.val ∧ sp % k = iStar.val
        · have hcR : (v.val - (1 + k * (L + 1))) % k = iStar.val ∧ ell ≤ L := ⟨heq.2, hellL⟩
          simp [hcR] at hR_true
        · have hsp_pos : 0 < sp := Nat.pos_of_ne_zero hsp0
          have hdiv_div := Nat.div_add_mod sp k; rw [Nat.mul_comm k (sp / k)] at hdiv_div
          have h1_mod := Nat.div_add_mod (sp - 1) k; rw [Nat.mul_comm k ((sp - 1) / k)] at h1_mod
          have hm_lt : sp % k < k := Nat.mod_lt _ (by omega)
          have hm'_lt : (sp - 1) % k < k := Nat.mod_lt _ (by omega)
          have hdiv_succ : sp % k = 0 → (sp - 1) / k + 1 = sp / k := fun hm0 => by
            have hlt : (sp - 1) / k < sp / k := by
              by_contra hge; have := Nat.mul_le_mul_right k (by omega : sp / k ≤ (sp - 1) / k); omega
            have hle : sp / k ≤ (sp - 1) / k + 1 := by
              by_contra hgt
              have h2m := Nat.mul_le_mul_right k (by omega : (sp - 1) / k + 2 ≤ sp / k)
              rw [Nat.add_mul] at h2m; omega
            omega
          have hrel : (sp % k = 0 ∧ (sp - 1) / k + 1 = sp / k ∧ (sp - 1) % k = k - 1) ∨
              (sp % k ≠ 0 ∧ (sp - 1) / k = sp / k ∧ (sp - 1) % k + 1 = sp % k) := by
            by_cases hm0 : sp % k = 0
            · have hs := hdiv_succ hm0
              have hadd : ((sp - 1) / k + 1) * k = (sp - 1) / k * k + k := by rw [Nat.add_mul, Nat.one_mul]
              refine Or.inl ⟨hm0, hs, by rw [← hs, hadd] at hdiv_div; omega⟩
            · have hdiv_eq : (sp - 1) / k = sp / k := by
                have hle1 : (sp - 1) / k ≤ sp / k := by
                  by_contra hgt
                  have h1m := Nat.mul_le_mul_right k (by omega : sp / k + 1 ≤ (sp - 1) / k)
                  rw [Nat.add_mul, Nat.one_mul] at h1m; omega
                have hle2 : sp / k ≤ (sp - 1) / k := by
                  by_contra hgt
                  have h1m := Nat.mul_le_mul_right k (by omega : (sp - 1) / k + 1 ≤ sp / k)
                  rw [Nat.add_mul, Nat.one_mul] at h1m; omega
                omega
              exact Or.inr ⟨hm0, hdiv_eq, by rw [hdiv_eq] at h1_mod; omega⟩
          have hi_lt := iStar.isLt
          change (if (sp - 1) / k < j.val then true
            else if (sp - 1) / k = j.val ∧ (sp - 1) % k < iStar.val then true else false) = true at hL_true
          change (if sp / k < j.val then true
            else if sp / k = j.val ∧ sp % k < iStar.val then true else false) = true
          rcases hrel with ⟨hm0, hd, hmod⟩ | ⟨hm0, hd, hmod⟩ <;> split_ifs at hL_true <;> split_ifs <;> omega

private theorem cs_disjoint_hit_le {V α : Type} [DecidableEq V] [DecidableEq α]
    (U : Finset V) (B : α → Finset V) (bad : Finset α)
    (hbad_hit : ∀ a ∈ bad, ¬ Disjoint (B a) U)
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (B a₁) (B a₂)) :
    bad.card ≤ U.card := by
  classical
  have hpick : ∀ a ∈ bad, ∃ v ∈ U, v ∈ B a := by
    intro a ha
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hbad_hit a ha)
    exact ⟨v, hv2, hv1⟩
  by_cases hbad : bad = ∅
  · rw [hbad]; simp
  · obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hbad
    obtain ⟨v0, _⟩ := hpick a0 ha0
    exact Finset.card_le_card_of_injOn
      (fun a => if ha : a ∈ bad then Classical.choose (hpick a ha) else v0)
      (fun a ha => by
        have ha' : a ∈ bad := Finset.mem_coe.mp ha
        rw [Finset.mem_coe]; simp only [ha', ↓reduceDIte]
        exact (Classical.choose_spec (hpick a ha')).1)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 : a₁ ∈ bad := Finset.mem_coe.mp ha₁
        have h2 : a₂ ∈ bad := Finset.mem_coe.mp ha₂
        simp only [h1, h2, ↓reduceDIte] at heq
        by_contra hne
        have hv1 := (Classical.choose_spec (hpick a₁ h1)).2
        have hv2 := (Classical.choose_spec (hpick a₂ h2)).2
        rw [heq] at hv1
        exact Finset.disjoint_left.mp (hdisj _ _ hne) hv1 hv2)

private theorem csTradeoff_xor_length_lb {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (ref : XORRefutation (csTradeoffDAG k L m hk hL hm)) (q : Nat)
    (hq : q * (2 * ref.maxSpace) < m) :
    q * ((k - 2 * ref.maxSpace) * L - 1) < ref.len := by
  classical
  have hlen_pos : 0 < ref.len := by
    by_contra h0; have hlen0 : ref.len = 0 := by omega
    have hbad : (Set.univ : Set (Fin (csTradeoffDAG k L m hk hL hm).numVerts → Bool)) = ∅ := by
      rw [← ref.start_univ, ← hlen0, ref.end_empty]
    have hmem : (fun (_ : Fin (csTradeoffDAG k L m hk hL hm).numVerts) => false) ∈
        (∅ : Set (Fin (csTradeoffDAG k L m hk hL hm).numVerts → Bool)) := by
      rw [← hbad]; exact Set.mem_univ _
    exact Set.notMem_empty _ hmem
  by_cases hstep : (k - 2 * ref.maxSpace) * L ≤ 1
  · have hz : (k - 2 * ref.maxSpace) * L - 1 = 0 := by omega
    rw [hz, Nat.mul_zero]; exact hlen_pos
  · let W := (k - 2 * ref.maxSpace) * L - 1
    have hwin : ∀ a b, a ≤ b → b ≤ ref.len → b - a < (k - 2 * ref.maxSpace) * L →
        ∀ j : Fin m, Disjoint (csSpineBlock k L m j) (ref.supports a ∪ ref.supports b) →
          csWAssign k L m j.val ∈ ref.sets a → csWAssign k L m j.val ∈ ref.sets b := by
      intro a b hab hblen hlen_ab j hj_disj ha
      let U := ref.supports a ∪ ref.supports b
      have hU_card : U.card ≤ 2 * ref.maxSpace := le_trans (Finset.card_union_le _ _)
        (by have := ref.support_card_le a (by omega); have := ref.support_card_le b hblen; omega)
      let badI : Finset (Fin k) := Finset.univ.filter (fun i => ¬ Disjoint (csChainPos k L m i) U)
      have hbadI_le : badI.card ≤ U.card :=
        cs_disjoint_hit_le U (csChainPos k L m) badI
          (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ _ h => csChainPos_disjoint h)
      let goodI : Finset (Fin k) := Finset.univ \ badI
      have hgoodI_ge : k - 2 * ref.maxSpace ≤ goodI.card := by
        have hsub : goodI.card = k - badI.card := by
          simp [goodI, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
        omega
      let verts := goodI.biUnion (fun i => csChainPos k L m i)
      have hverts_card : (k - 2 * ref.maxSpace) * L ≤ verts.card := by
        rw [Finset.card_biUnion (fun _ _ _ _ hne => csChainPos_disjoint hne)]
        have heach : ∀ i ∈ goodI, (csChainPos k L m i).card = L := fun i _ => by
          rw [csChainPos, Finset.card_image_of_injOn (fun d₁ _ d₂ _ heq => by
            have hv := congrArg Fin.val heq; dsimp only [csChainVert] at hv
            exact Fin.ext (by omega))]
          simp
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right L hgoodI_ge
      let dlVert : Nat → Fin (1 + k * (L + 1) + m * k) := fun t =>
        if ht : t < ref.len then
          if h2 : ∃ v, ref.sets t ∩ { z | pebVertAx _ v z } ⊆ ref.sets (t + 1) ∧
              ref.sets (t + 1) ⊆ ref.sets t then Classical.choose h2 else csBaseVert k L m
        else csBaseVert k L m
      have hlt_card : ((Finset.Ico a b).image dlVert).card < verts.card :=
        lt_of_le_of_lt (le_trans Finset.card_image_le (by rw [Nat.card_Ico])) (by omega)
      obtain ⟨vStar, hvStar_verts, hvStar_ndl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      simp only [verts, Finset.mem_biUnion, csChainPos, Finset.mem_image, Finset.mem_univ,
        true_and] at hvStar_verts
      obtain ⟨iStar, hiStar_good, dStar, rfl⟩ := hvStar_verts
      have hdStar : dStar.val < L := dStar.isLt
      have hiStar_disj : Disjoint (csChainPos k L m iStar) U := by
        by_contra hnd; apply (Finset.mem_sdiff.mp hiStar_good).2; simp [badI, hnd]
      have ha_cut : csZCut k L m j.val iStar.val (dStar.val + 1) ∈ ref.sets a := by
        apply ref.local_sets a (by omega) (csWAssign k L m j.val) _ _ ha; intro v hv
        exact csZCut_agree hk hL hm j iStar (by omega) (by omega)
          (Finset.disjoint_right.mp hiStar_disj (Finset.mem_union_left _ hv))
          (Finset.disjoint_right.mp hj_disj (Finset.mem_union_left _ hv))
      have hstep_cut : ∀ t, a ≤ t → t ≤ b → csZCut k L m j.val iStar.val (dStar.val + 1) ∈ ref.sets t := by
        intro t hat
        induction t with
        | zero =>
            intro _
            have ha0 : a = 0 := by omega
            rw [← ha0]; exact ha_cut
        | succ t ih =>
            intro htb; by_cases hta : a = t + 1
            · rw [← hta]; exact ha_cut
            · have ht_mem := ih (by omega) (by omega); have ht_lt : t < ref.len := by omega
              rcases ref.step_valid t ht_lt with h1 | h2 | h3
              · exact h1 ht_mem
              · have hne : Classical.choose h2 ≠ csChainVert k L m iStar ⟨dStar.val + 1, by omega⟩ := by
                  intro heq; apply hvStar_ndl
                  simp only [Finset.mem_image, Finset.mem_Ico]
                  exact ⟨t, ⟨by omega, by omega⟩, by simp only [dlVert, ht_lt, h2, ↓reduceDIte]; exact heq⟩
                exact (Classical.choose_spec h2).1
                  ⟨ht_mem, csZCut_pebVertAx hk hL hm j iStar (by omega) (by omega) _ hne⟩
              · exact h3.1 ⟨ht_mem, csZCut_sink hk hL hm j iStar (dStar.val + 1)⟩
      exact ref.local_sets b hblen _ _ (fun v hv => (csZCut_agree hk hL hm j iStar (by omega)
        (by omega) (Finset.disjoint_right.mp hiStar_disj (Finset.mem_union_right _ hv))
        (Finset.disjoint_right.mp hj_disj (Finset.mem_union_right _ hv))).symm) (hstep_cut b hab le_rfl)
    let killed : Nat → Finset (Fin m) := fun t =>
      Finset.univ.filter (fun j => csWAssign k L m j.val ∉ ref.sets t)
    have hkill_step : ∀ a b, a ≤ b → b ≤ ref.len → b - a < (k - 2 * ref.maxSpace) * L →
        (killed b).card ≤ (killed a).card + 2 * ref.maxSpace := by
      intro a b hab hblen hlen_ab
      let U := ref.supports a ∪ ref.supports b
      let badJ : Finset (Fin m) := Finset.univ.filter (fun j => ¬ Disjoint (csSpineBlock k L m j) U)
      have hsub : killed b ⊆ killed a ∪ badJ := fun j hj => by
        simp only [killed, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases hja : csWAssign k L m j.val ∈ ref.sets a
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, fun hd => hj (hwin a b hab hblen hlen_ab j hd hja)⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja⟩))
      have hU_le : U.card ≤ 2 * ref.maxSpace := by
        have h1 := Finset.card_union_le (ref.supports a) (ref.supports b)
        have h2 := ref.support_card_le a (by omega)
        have h3 := ref.support_card_le b hblen
        dsimp only [U]; omega
      have hbadJ_le : badJ.card ≤ 2 * ref.maxSpace :=
        le_trans (cs_disjoint_hit_le U (csSpineBlock k L m) badJ
          (fun _ hj => (Finset.mem_filter.mp hj).2) (fun _ _ h => csSpineBlock_disjoint h)) hU_le
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hW_eq : W + 1 = (k - 2 * ref.maxSpace) * L := by dsimp only [W]; omega
    have hkill_ind : ∀ r, (killed (min (r * W) ref.len)).card ≤ r * (2 * ref.maxSpace) := by
      intro r; induction r with
      | zero => simp [killed, ref.start_univ]; exact fun _ => Set.mem_univ _
      | succ r ih =>
          have hab : min (r * W) ref.len ≤ min ((r + 1) * W) ref.len :=
            min_le_min (Nat.mul_le_mul_right W (Nat.le_succ r)) le_rfl
          have hba : min ((r + 1) * W) ref.len - min (r * W) ref.len < (k - 2 * ref.maxSpace) * L := by
            have hadd : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hstep' := hkill_step _ _ hab (min_le_right _ _) hba
          have hsm : (r + 1) * (2 * ref.maxSpace) = r * (2 * ref.maxSpace) + 2 * ref.maxSpace :=
            Nat.succ_mul r (2 * ref.maxSpace)
          omega
    by_contra hle
    have hle' : ref.len ≤ q * W := by dsimp only [W]; omega
    have hfull : killed ref.len = Finset.univ := by ext j; simp [killed, ref.end_empty]
    have hk_le := hkill_ind q; rw [min_eq_right hle', hfull, Finset.card_univ, Fintype.card_fin] at hk_le
    omega

private theorem cfgResClauseSpace_le_len {n : Nat} (m : List (Clause n)) :
    cfgResClauseSpace m ≤ m.length := by
  simpa [cfgResClauseSpace] using List.toFinset_card_le (m.map clauseSet)

private theorem resConfigTraceClauseSpace_le_of_len {n : Nat} {ss : List (ResConfigStep n)}
    {B : Nat} (hB : ∀ m ∈ resConfigTrace [] ss, m.length ≤ B) :
    resConfigTraceClauseSpace [] ss ≤ B := by
  have hfold : ∀ (xs : List (List (Clause n))) acc, acc ≤ B → (∀ m ∈ xs, m.length ≤ B) →
      xs.foldl (fun a m => max a (cfgResClauseSpace m)) acc ≤ B := by
    intro xs; induction xs with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
        intro acc ha hxs; apply ih
        · exact max_le ha (le_trans (cfgResClauseSpace_le_len x) (hxs x (by simp)))
        · intro m hm; exact hxs m (List.mem_cons_of_mem _ hm)
  exact hfold _ 0 (Nat.zero_le B) hB

private structure VertPairRes (G : PebDAG) (st0 : DerState G) (v : Fin G.numVerts) where
  st : DerState G
  iP : Nat
  iN : Nat
  cP : Clause (2 * G.numVerts)
  cN : Clause (2 * G.numVerts)
  hP : st.cfg[iP]? = some cP
  hN : st.cfg[iN]? = some cN
  heP : clauseEqv cP [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
  heN : clauseEqv cN [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩]
  hiP_ge : st0.cfg.length ≤ iP
  hiP_lt : iP < iN
  hiN_lt : iN < st.cfg.length
  hpres : ∀ i < st0.cfg.length, st.cfg[i]? = st0.cfg[i]?
  htrace : ∀ m ∈ resConfigTrace [] st.steps,
    m ∈ resConfigTrace [] st0.steps ∨ m.length ≤ st0.cfg.length + 26

private def deriveVertPair {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) (st : DerState G) (iPu iNu iPw iNw : Nat)
    {cPu cNu cPw cNw : Clause (2 * G.numVerts)}
    (hPu : st.cfg[iPu]? = some cPu) (hNu : st.cfg[iNu]? = some cNu)
    (hPw : st.cfg[iPw]? = some cPw) (hNw : st.cfg[iNw]? = some cNw)
    (heqvPu : clauseEqv cPu [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (heqvNu : clauseEqv cNu [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩])
    (heqvPw : clauseEqv cPw [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩])
    (heqvNw : clauseEqv cNw [⟨xorVarX w, false⟩, ⟨xorVarY w, false⟩]) :
    VertPairRes G st v :=
  let rP := deriveOneClause G u w v hp true st iPu iNu iPw iNw hPu hNu hPw hNw
    heqvPu heqvNu heqvPw heqvNw
  have hPu_lt : iPu < st.cfg.length := (List.getElem?_eq_some_iff.mp hPu).1
  have hNu_lt : iNu < st.cfg.length := (List.getElem?_eq_some_iff.mp hNu).1
  have hPw_lt : iPw < st.cfg.length := (List.getElem?_eq_some_iff.mp hPw).1
  have hNw_lt : iNw < st.cfg.length := (List.getElem?_eq_some_iff.mp hNw).1
  let rN := deriveOneClause G u w v hp false rP.st iPu iNu iPw iNw
    (by rw [rP.hpres _ hPu_lt]; exact hPu) (by rw [rP.hpres _ hNu_lt]; exact hNu)
    (by rw [rP.hpres _ hPw_lt]; exact hPw) (by rw [rP.hpres _ hNw_lt]; exact hNw)
    heqvPu heqvNu heqvPw heqvNw
  have hrP_lt : rP.idx < rP.st.cfg.length := (List.getElem?_eq_some_iff.mp rP.hget).1
  have hrN_lt : rN.idx < rN.st.cfg.length := (List.getElem?_eq_some_iff.mp rN.hget).1
  { st := rN.st, iP := rP.idx, iN := rN.idx, cP := rP.out, cN := rN.out
    hP := by rw [rN.hpres _ hrP_lt]; exact rP.hget
    hN := rN.hget, heP := rP.heqv, heN := rN.heqv
    hiP_ge := rP.hidx_ge, hiP_lt := Nat.lt_of_lt_of_le hrP_lt rN.hidx_ge, hiN_lt := hrN_lt
    hpres := fun i hi => by rw [rN.hpres _ (lt_of_lt_of_le hi rP.hlen_le), rP.hpres _ hi]
    htrace := fun m hm => by
      have hup := rP.hlen_upper
      rcases rN.htrace m hm with h1 | h1
      · rcases rP.htrace m h1 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (by omega)
      · exact Or.inr (by omega) }

private theorem pushErase_getElem? {G : PebDAG} (st : DerState G) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < st.cfg.length)
    {r i : Nat} {c : Clause (2 * G.numVerts)}
    (hr : keep[r]? = some i) (hc : st.cfg[i]? = some c) :
    (st.pushErase keep hnd hlt).cfg[r]? = some c := by
  simp only [DerState.pushErase, List.getElem?_map, hr, Option.map_some]
  exact congrArg some (getD_eq_of_getElem? hc)

private def csSpineAt (k L m : Nat) (hk : 2 ≤ k) (_hL : 1 ≤ L) (_hm : 1 ≤ m)
    (sp : Nat) (hsp : sp < m * k) : Fin (1 + k * (L + 1) + m * k) :=
  csSpineVert k L m
    ⟨sp / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsp)⟩
    ⟨sp % k, Nat.mod_lt _ (by omega)⟩

private theorem csTradeoffParents_chain {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : Fin k) (t : Fin (L + 1)) :
    (t.val = 0 → (csTradeoffDAG k L m hk hL hm).parents (csChainVert k L m i t) = none) ∧
    (t.val = 1 → (csTradeoffDAG k L m hk hL hm).parents (csChainVert k L m i t) =
      some (csChainVert k L m i ⟨0, by omega⟩, csBaseVert k L m)) ∧
    (2 ≤ t.val → (csTradeoffDAG k L m hk hL hm).parents (csChainVert k L m i t) =
      some (csChainVert k L m i ⟨t.val - 1, by omega⟩, csChainVert k L m i ⟨0, by omega⟩)) := by
  have hi : i.val + 1 ≤ k := i.isLt
  have hmul : i.val * (L + 1) + (L + 1) ≤ k * (L + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (L + 1) hi
  have ht : t.val < L + 1 := t.isLt
  have h0 : ¬ (csChainVert k L m i t).val = 0 := by dsimp [csChainVert]; omega
  have hch : (csChainVert k L m i t).val ≤ k * (L + 1) := by dsimp [csChainVert]; omega
  have hdm := csChainVert_div_mod (m := m) i t
  refine ⟨fun ht0 => ?_, fun ht1 => ?_, fun ht2 => ?_⟩ <;>
    (dsimp only [csTradeoffDAG, csTradeoffParents]; simp only [h0, hch, ↓reduceDIte, hdm.1, hdm.2])
  · simp [ht0]
  · simp [ht1]
  · have h1 : ¬ (t.val = 0) := by omega
    have h2 : ¬ (t.val = 1) := by omega
    simp [h1, h2]

private theorem csTradeoffParents_spine {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (sp : Nat) (hsp : sp < m * k) :
    (sp = 0 → (csTradeoffDAG k L m hk hL hm).parents (csSpineAt k L m hk hL hm sp hsp) =
      some (csBaseVert k L m, csChainVert k L m ⟨0, by omega⟩ ⟨L, by omega⟩)) ∧
    (∀ hpos : 0 < sp, (csTradeoffDAG k L m hk hL hm).parents (csSpineAt k L m hk hL hm sp hsp) =
      some (csSpineAt k L m hk hL hm (sp - 1) (by omega),
        csChainVert k L m ⟨sp % k, Nat.mod_lt _ (by omega)⟩ ⟨L, by omega⟩)) := by
  have hval : (csSpineAt k L m hk hL hm sp hsp).val = 1 + k * (L + 1) + sp := by
    dsimp only [csSpineAt, csSpineVert]
    have hdiv := Nat.div_add_mod sp k; rw [Nat.mul_comm k _] at hdiv; omega
  have h0 : ¬ (csSpineAt k L m hk hL hm sp hsp).val = 0 := by omega
  have hch : ¬ (csSpineAt k L m hk hL hm sp hsp).val ≤ k * (L + 1) := by omega
  have hsub : (csSpineAt k L m hk hL hm sp hsp).val - (1 + k * (L + 1)) = sp := by omega
  refine ⟨fun hsp0 => ?_, fun hpos => ?_⟩ <;>
    (dsimp only [csTradeoffDAG, csTradeoffParents]; simp only [h0, hch, ↓reduceDIte, hsub])
  · simp [hsp0]
  · have hne : ¬ (sp = 0) := by omega
    simp [hne, csSpineAt]

private theorem cs_range_append_spec (n : Nat) (xs : List Nat) (hnd : xs.Nodup)
    (hge : ∀ x ∈ xs, n ≤ x) :
    let l := List.range n ++ xs
    l.Nodup ∧ (∀ r < n, l[r]? = some r) ∧ (∀ j < xs.length, l[n + j]? = xs[j]?) := by
  refine ⟨List.nodup_append.mpr ⟨List.nodup_range, hnd, fun a ha b hb heq => by
      have := List.mem_range.mp ha; have := hge b hb; omega⟩,
    fun r hr => by rw [List.getElem?_append_left (by simp [hr]), List.getElem?_range hr],
    fun j _ => by rw [List.getElem?_append_right (by simp), List.length_range, Nat.add_sub_cancel_left]⟩

private structure ChainStepRes {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : Fin k) (st0 : DerState (csTradeoffDAG k L m hk hL hm)) (n t : Nat) (ht : t ≤ L) where
  st : DerState (csTradeoffDAG k L m hk hL hm)
  cP : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)
  cN : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)
  hlen : st.cfg.length = n + 4
  hpres : ∀ idx < n, st.cfg[idx]? = st0.cfg[idx]?
  h0P : st.cfg[n]? = some [⟨xorVarX (csChainVert k L m i ⟨0, by omega⟩), true⟩,
    ⟨xorVarY (csChainVert k L m i ⟨0, by omega⟩), true⟩]
  h0N : st.cfg[n + 1]? = some [⟨xorVarX (csChainVert k L m i ⟨0, by omega⟩), false⟩,
    ⟨xorVarY (csChainVert k L m i ⟨0, by omega⟩), false⟩]
  hP : st.cfg[n + 2]? = some cP
  hN : st.cfg[n + 3]? = some cN
  heP : clauseEqv cP [⟨xorVarX (csChainVert k L m i ⟨t, by omega⟩), true⟩,
    ⟨xorVarY (csChainVert k L m i ⟨t, by omega⟩), true⟩]
  heN : clauseEqv cN [⟨xorVarX (csChainVert k L m i ⟨t, by omega⟩), false⟩,
    ⟨xorVarY (csChainVert k L m i ⟨t, by omega⟩), false⟩]
  htr : ∀ cl ∈ resConfigTrace [] st.steps, cl.length ≤ 34

private structure ChainTopRes {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : Fin k) (st0 : DerState (csTradeoffDAG k L m hk hL hm)) (n : Nat) where
  st : DerState (csTradeoffDAG k L m hk hL hm)
  cP : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)
  cN : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)
  hlen : st.cfg.length = n + 2
  hpres : ∀ idx < n, st.cfg[idx]? = st0.cfg[idx]?
  hP : st.cfg[n]? = some cP
  hN : st.cfg[n + 1]? = some cN
  heP : clauseEqv cP [⟨xorVarX (csChainVert k L m i ⟨L, by omega⟩), true⟩,
    ⟨xorVarY (csChainVert k L m i ⟨L, by omega⟩), true⟩]
  heN : clauseEqv cN [⟨xorVarX (csChainVert k L m i ⟨L, by omega⟩), false⟩,
    ⟨xorVarY (csChainVert k L m i ⟨L, by omega⟩), false⟩]
  htr : ∀ cl ∈ resConfigTrace [] st.steps, cl.length ≤ 34

private def csBuildChainLoop {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : Fin k) (st : DerState (csTradeoffDAG k L m hk hL hm)) (n : Nat)
    (hn : st.cfg.length = n) (hn4 : n ≤ 4)
    (initRes : ChainStepRes hk hL hm i st n 1 hL) :
    (d : Nat) → (hd : d + 1 ≤ L) → ChainStepRes hk hL hm i st n (d + 1) hd
  | 0, _ => initRes
  | d + 1, hd =>
      let prev := csBuildChainLoop hk hL hm i st n hn hn4 initRes d (by omega)
      let rS := deriveVertPair ((csTradeoffParents_chain hk hL hm i ⟨d + 2, by omega⟩).2.2 (by dsimp; omega))
        prev.st (n + 2) (n + 3) n (n + 1)
        prev.hP prev.hN prev.h0P prev.h0N prev.heP prev.heN (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      let kS := List.range n ++ [n, n + 1, rS.iP, rS.iN]
      have hkS_spec := cs_range_append_spec n [n, n + 1, rS.iP, rS.iN]
        (by have := rS.hiP_ge; have := rS.hiP_lt; have := prev.hlen; simp; omega)
        (by intro x hx; have := rS.hiP_ge; have := rS.hiP_lt; have := prev.hlen; simp at hx; omega)
      have hkS_lt : ∀ x ∈ kS, x < rS.st.cfg.length := fun x hx => by
        have := prev.hlen; have := rS.hiP_ge; have := rS.hiP_lt; have := rS.hiN_lt
        simp only [kS, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      let stS := rS.st.pushErase kS hkS_spec.1 hkS_lt
      { st := stS, cP := rS.cP, cN := rS.cN
        hlen := by simp [stS, DerState.pushErase, kS]
        hpres := fun idx hidx => by
          have hidx_st : idx < st.cfg.length := by omega
          have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
          have hget := pushErase_getElem? rS.st kS hkS_spec.1 hkS_lt (hkS_spec.2.1 idx hidx)
            (by rw [rS.hpres idx (by have := prev.hlen; omega), prev.hpres idx hidx]; exact hst_some)
          rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
        h0P := pushErase_getElem? rS.st kS hkS_spec.1 hkS_lt (hkS_spec.2.2 0 (by simp))
          (by rw [rS.hpres n (by have := prev.hlen; omega)]; exact prev.h0P)
        h0N := pushErase_getElem? rS.st kS hkS_spec.1 hkS_lt (hkS_spec.2.2 1 (by simp))
          (by rw [rS.hpres (n + 1) (by have := prev.hlen; omega)]; exact prev.h0N)
        hP := pushErase_getElem? rS.st kS hkS_spec.1 hkS_lt (hkS_spec.2.2 2 (by simp)) rS.hP
        hN := pushErase_getElem? rS.st kS hkS_spec.1 hkS_lt (hkS_spec.2.2 3 (by simp)) rS.hN
        heP := rS.heP, heN := rS.heN
        htr := fun cl hcl => by
          rcases pushErase_trace_le rS.st kS hkS_spec.1 hkS_lt hcl with h1 | h1
          · rcases rS.htrace cl h1 with h0 | h0
            · exact prev.htr cl h0
            · have := prev.hlen; omega
          · simp only [kS, List.length_append, List.length_range, List.length_cons, List.length_nil] at h1
            omega }

private def csDeriveChainTop {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : Fin k) (st : DerState (csTradeoffDAG k L m hk hL hm)) (n : Nat)
    (hn : st.cfg.length = n) (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (htr : ∀ cl ∈ resConfigTrace [] st.steps, cl.length ≤ 34)
    {cBP cBN : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)}
    (hBP : st.cfg[0]? = some cBP) (hBN : st.cfg[1]? = some cBN)
    (heBP : clauseEqv cBP [⟨xorVarX (csBaseVert k L m), true⟩, ⟨xorVarY (csBaseVert k L m), true⟩])
    (heBN : clauseEqv cBN [⟨xorVarX (csBaseVert k L m), false⟩, ⟨xorVarY (csBaseVert k L m), false⟩]) :
    ChainTopRes hk hL hm i st n :=
  let G := csTradeoffDAG k L m hk hL hm
  let v0 := csChainVert k L m i ⟨0, by omega⟩
  let c0P : Clause (2 * G.numVerts) := [⟨xorVarX v0, true⟩, ⟨xorVarY v0, true⟩]
  let c0N : Clause (2 * G.numVerts) := [⟨xorVarX v0, false⟩, ⟨xorVarY v0, false⟩]
  have hv0p : G.parents v0 = none := (csTradeoffParents_chain hk hL hm i ⟨0, by omega⟩).1 rfl
  have hc0P : c0P ∈ pebXorCNF G := mem_pebXorCNF_of_trueClauses hv0p (by simp [pebXorTrueClauses, c0P])
  have hc0N : c0N ∈ pebXorCNF G := mem_pebXorCNF_of_trueClauses hv0p (by simp [pebXorTrueClauses, c0N])
  have hw0P : clauseWidth c0P ≤ 6 := le_trans (clauseWidth_le_length c0P) (by simp [c0P])
  have hw0N : clauseWidth c0N ≤ 6 := le_trans (clauseWidth_le_length c0N) (by simp [c0N])
  let st1 := st.pushDownload c0P hc0P hw0P
  let st2 := st1.pushDownload c0N hc0N hw0N
  have hlen1 : st1.cfg.length = n + 1 := by rw [pushDownload_len, hn]
  have hlen2 : st2.cfg.length = n + 2 := by rw [pushDownload_len, hlen1]
  have hpres2 : ∀ idx < n, st2.cfg[idx]? = st.cfg[idx]? := fun idx hidx => by
    rw [pushDownload_pres st1 _ _ _ (by omega), pushDownload_pres st _ _ _ (by omega)]
  have htr2 : ∀ cl ∈ resConfigTrace [] st2.steps, cl.length ≤ 34 := fun cl hcl => by
    rcases pushDownload_trace_le st1 _ _ _ hcl with h1 | h1
    · rcases pushDownload_trace_le st _ _ _ h1 with h0 | h0
      · exact htr cl h0
      · omega
    · omega
  let r1 := deriveVertPair ((csTradeoffParents_chain hk hL hm i ⟨1, by omega⟩).2.1 rfl)
    st2 n (n + 1) 0 1
    (by rw [pushDownload_pres st1 _ _ _ (by omega), ← hn]; exact pushDownload_self st _ _ _)
    (by rw [← hlen1]; exact pushDownload_self st1 _ _ _)
    (by rw [hpres2 0 (by omega)]; exact hBP) (by rw [hpres2 1 (by omega)]; exact hBN)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) heBP heBN
  let k1 := List.range n ++ [n, n + 1, r1.iP, r1.iN]
  have hk1_spec := cs_range_append_spec n [n, n + 1, r1.iP, r1.iN]
    (by have := r1.hiP_ge; have := r1.hiP_lt; simp; omega)
    (by intro x hx; have := r1.hiP_ge; have := r1.hiP_lt; simp at hx; omega)
  have hk1_lt : ∀ x ∈ k1, x < r1.st.cfg.length := fun x hx => by
    have := r1.hiP_ge; have := r1.hiP_lt; have := r1.hiN_lt
    simp only [k1, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  let stInit := r1.st.pushErase k1 hk1_spec.1 hk1_lt
  let initRes : ChainStepRes hk hL hm i st n 1 hL :=
    { st := stInit, cP := r1.cP, cN := r1.cN
      hlen := by simp [stInit, DerState.pushErase, k1]
      hpres := fun idx hidx => by
        have hidx_st : idx < st.cfg.length := by omega
        have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
        have hget := pushErase_getElem? r1.st k1 hk1_spec.1 hk1_lt (hk1_spec.2.1 idx hidx)
          (by rw [r1.hpres idx (by omega), hpres2 idx hidx]; exact hst_some)
        rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
      h0P := pushErase_getElem? r1.st k1 hk1_spec.1 hk1_lt (hk1_spec.2.2 0 (by simp))
        (by rw [r1.hpres n (by omega), pushDownload_pres st1 _ _ _ (by omega), ← hn]
            exact pushDownload_self st _ _ _)
      h0N := pushErase_getElem? r1.st k1 hk1_spec.1 hk1_lt (hk1_spec.2.2 1 (by simp))
        (by rw [r1.hpres (n + 1) (by omega), ← hlen1]; exact pushDownload_self st1 _ _ _)
      hP := pushErase_getElem? r1.st k1 hk1_spec.1 hk1_lt (hk1_spec.2.2 2 (by simp)) r1.hP
      hN := pushErase_getElem? r1.st k1 hk1_spec.1 hk1_lt (hk1_spec.2.2 3 (by simp)) r1.hN
      heP := r1.heP, heN := r1.heN
      htr := fun cl hcl => by
        rcases pushErase_trace_le r1.st k1 hk1_spec.1 hk1_lt hcl with h1 | h1
        · rcases r1.htrace cl h1 with h0 | h0
          · exact htr2 cl h0
          · omega
        · simp only [k1, List.length_append, List.length_range, List.length_cons, List.length_nil] at h1
          omega }
  let qL_raw := csBuildChainLoop hk hL hm i st n hn hn4 initRes (L - 1) (by omega)
  have hL_eq : L - 1 + 1 = L := Nat.sub_add_cancel hL
  let qL : ChainStepRes hk hL hm i st n L le_rfl :=
    { st := qL_raw.st, cP := qL_raw.cP, cN := qL_raw.cN
      hlen := qL_raw.hlen, hpres := qL_raw.hpres
      h0P := qL_raw.h0P, h0N := qL_raw.h0N, hP := qL_raw.hP, hN := qL_raw.hN
      heP := by simpa [hL_eq] using qL_raw.heP
      heN := by simpa [hL_eq] using qL_raw.heN
      htr := qL_raw.htr }
  let kF := List.range n ++ [n + 2, n + 3]
  have hkF_spec := cs_range_append_spec n [n + 2, n + 3] (by simp) (by intro x hx; simp at hx; omega)
  have hkF_lt : ∀ x ∈ kF, x < qL.st.cfg.length := fun x hx => by
    have := qL.hlen
    simp only [kF, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  let stF := qL.st.pushErase kF hkF_spec.1 hkF_lt
  { st := stF, cP := qL.cP, cN := qL.cN
    hlen := by simp [stF, DerState.pushErase, kF]
    hpres := fun idx hidx => by
      have hidx_st : idx < st.cfg.length := by omega
      have hst_some : st.cfg[idx]? = some (st.cfg.getD idx []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
      have hget := pushErase_getElem? qL.st kF hkF_spec.1 hkF_lt (hkF_spec.2.1 idx hidx)
        (by rw [qL.hpres idx hidx]; exact hst_some)
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_st]; rfl
    hP := pushErase_getElem? qL.st kF hkF_spec.1 hkF_lt (hkF_spec.2.2 0 (by simp)) qL.hP
    hN := pushErase_getElem? qL.st kF hkF_spec.1 hkF_lt (hkF_spec.2.2 1 (by simp)) qL.hN
    heP := qL.heP, heN := qL.heN
    htr := fun cl hcl => by
      rcases pushErase_trace_le qL.st kF hkF_spec.1 hkF_lt hcl with h1 | h1
      · exact qL.htr cl h1
      · simp only [kF, List.length_append, List.length_range, List.length_cons, List.length_nil] at h1
        omega }

private structure SpineStepRes {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (sp : Nat) (hsp : sp < m * k) where
  st : DerState (csTradeoffDAG k L m hk hL hm)
  cP : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)
  cN : Clause (2 * (csTradeoffDAG k L m hk hL hm).numVerts)
  hlen : st.cfg.length = 4
  hBP : st.cfg[0]? = some [⟨xorVarX (csBaseVert k L m), true⟩, ⟨xorVarY (csBaseVert k L m), true⟩]
  hBN : st.cfg[1]? = some [⟨xorVarX (csBaseVert k L m), false⟩, ⟨xorVarY (csBaseVert k L m), false⟩]
  hP : st.cfg[2]? = some cP
  hN : st.cfg[3]? = some cN
  heP : clauseEqv cP [⟨xorVarX (csSpineAt k L m hk hL hm sp hsp), true⟩,
    ⟨xorVarY (csSpineAt k L m hk hL hm sp hsp), true⟩]
  heN : clauseEqv cN [⟨xorVarX (csSpineAt k L m hk hL hm sp hsp), false⟩,
    ⟨xorVarY (csSpineAt k L m hk hL hm sp hsp), false⟩]
  htr : ∀ cl ∈ resConfigTrace [] st.steps, cl.length ≤ 34

private def csBuildSpine {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (sp : Nat) → (hsp : sp < m * k) → SpineStepRes hk hL hm sp hsp
  | 0, hsp =>
      let G := csTradeoffDAG k L m hk hL hm
      let cBP : Clause (2 * G.numVerts) := [⟨xorVarX (csBaseVert k L m), true⟩, ⟨xorVarY (csBaseVert k L m), true⟩]
      let cBN : Clause (2 * G.numVerts) := [⟨xorVarX (csBaseVert k L m), false⟩, ⟨xorVarY (csBaseVert k L m), false⟩]
      have hbp : G.parents (csBaseVert k L m) = none := by simp [G, csTradeoffDAG, csTradeoffParents, csBaseVert]
      have hcBP : cBP ∈ pebXorCNF G := mem_pebXorCNF_of_trueClauses hbp (by simp [pebXorTrueClauses, cBP])
      have hcBN : cBN ∈ pebXorCNF G := mem_pebXorCNF_of_trueClauses hbp (by simp [pebXorTrueClauses, cBN])
      let st1 := (DerState.init G).pushDownload cBP hcBP (le_trans (clauseWidth_le_length _) (by simp [cBP]))
      let st2 := st1.pushDownload cBN hcBN (le_trans (clauseWidth_le_length _) (by simp [cBN]))
      have htr2 : ∀ cl ∈ resConfigTrace [] st2.steps, cl.length ≤ 34 := fun cl hcl => by
        rcases pushDownload_trace_le st1 _ _ _ hcl with h1 | h1
        · rcases pushDownload_trace_le (DerState.init G) _ _ _ h1 with h0 | h0
          · simp [DerState.init, resConfigTrace] at h0; subst h0; simp
          · simp [DerState.init] at h0; omega
        · simp [st1, DerState.pushDownload, DerState.init] at h1; omega
      have hst2_0 : st2.cfg[0]? = some cBP := by
        simp only [st2, st1, DerState.pushDownload, DerState.init, List.nil_append, List.cons_append]; rfl
      have hst2_1 : st2.cfg[1]? = some cBN := by
        simp only [st2, st1, DerState.pushDownload, DerState.init, List.nil_append, List.cons_append]; rfl
      let q0 := csDeriveChainTop hk hL hm ⟨0, by omega⟩ st2 2 (by simp [st2, st1, DerState.pushDownload, DerState.init])
        le_rfl (by omega) htr2 hst2_0 hst2_1 (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      let r0 := deriveVertPair ((csTradeoffParents_spine hk hL hm 0 hsp).1 rfl) q0.st 0 1 2 3
        (by rw [q0.hpres 0 (by omega)]; exact hst2_0)
        (by rw [q0.hpres 1 (by omega)]; exact hst2_1)
        q0.hP q0.hN (fun _ => Iff.rfl) (fun _ => Iff.rfl) q0.heP q0.heN
      let keep := [0, 1, r0.iP, r0.iN]
      have hnd : keep.Nodup := by have := r0.hiP_ge; have := r0.hiP_lt; have := q0.hlen; simp [keep]; omega
      have hlt : ∀ x ∈ keep, x < r0.st.cfg.length := fun x hx => by
        have := r0.hiP_ge; have := r0.hiP_lt; have := r0.hiN_lt; have := q0.hlen; simp [keep] at hx; omega
      let stF := r0.st.pushErase keep hnd hlt
      { st := stF, cP := r0.cP, cN := r0.cN, hlen := by simp [stF, DerState.pushErase, keep]
        hBP := pushErase_getElem? r0.st keep hnd hlt (r := 0) rfl
          (by rw [r0.hpres 0 (by have := q0.hlen; omega), q0.hpres 0 (by omega)]; exact hst2_0)
        hBN := pushErase_getElem? r0.st keep hnd hlt (r := 1) rfl
          (by rw [r0.hpres 1 (by have := q0.hlen; omega), q0.hpres 1 (by omega)]; exact hst2_1)
        hP := pushErase_getElem? r0.st keep hnd hlt (r := 2) rfl r0.hP
        hN := pushErase_getElem? r0.st keep hnd hlt (r := 3) rfl r0.hN
        heP := r0.heP, heN := r0.heN
        htr := fun cl hcl => by
          rcases pushErase_trace_le r0.st keep hnd hlt hcl with h1 | h1
          · rcases r0.htrace cl h1 with h0 | h0
            · exact q0.htr cl h0
            · have := q0.hlen; omega
          · simp [keep] at h1; omega }
  | sp + 1, hsp =>
      let prev := csBuildSpine hk hL hm sp (by omega)
      let i : Fin k := ⟨(sp + 1) % k, Nat.mod_lt _ (by omega)⟩
      let q := csDeriveChainTop hk hL hm i prev.st 4 prev.hlen (by omega) le_rfl prev.htr
        prev.hBP prev.hBN (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      let r := deriveVertPair ((csTradeoffParents_spine hk hL hm (sp + 1) hsp).2 (by omega))
        q.st 2 3 4 5
        (by rw [q.hpres 2 (by omega)]; exact prev.hP) (by rw [q.hpres 3 (by omega)]; exact prev.hN)
        q.hP q.hN prev.heP prev.heN q.heP q.heN
      let keep := [0, 1, r.iP, r.iN]
      have hnd : keep.Nodup := by have := r.hiP_ge; have := r.hiP_lt; have := q.hlen; simp [keep]; omega
      have hlt : ∀ x ∈ keep, x < r.st.cfg.length := fun x hx => by
        have := r.hiP_ge; have := r.hiP_lt; have := r.hiN_lt; have := q.hlen; simp [keep] at hx; omega
      let stF := r.st.pushErase keep hnd hlt
      { st := stF, cP := r.cP, cN := r.cN, hlen := by simp [stF, DerState.pushErase, keep]
        hBP := pushErase_getElem? r.st keep hnd hlt rfl
          (by rw [r.hpres 0 (by have := q.hlen; omega), q.hpres 0 (by omega)]; exact prev.hBP)
        hBN := pushErase_getElem? r.st keep hnd hlt rfl
          (by rw [r.hpres 1 (by have := q.hlen; omega), q.hpres 1 (by omega)]; exact prev.hBN)
        hP := pushErase_getElem? r.st keep hnd hlt rfl r.hP
        hN := pushErase_getElem? r.st keep hnd hlt rfl r.hN
        heP := r.heP, heN := r.heN
        htr := fun cl hcl => by
          rcases pushErase_trace_le r.st keep hnd hlt hcl with h1 | h1
          · rcases r.htrace cl h1 with h0 | h0
            · exact q.htr cl h0
            · have := q.hlen; omega
          · simp [keep] at h1; omega }

/-- **Constant-Space Refutation of `pebXorCNF (csTradeoffDAG k L m)`:**
for every `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, the trade-off pebbling XOR formula admits a weakening-free
`ResConfigProof` with constant clause space `≤ 34` and maximum clause width `≤ 6`. -/
theorem csTradeoff_const_space (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    ∃ π : ResConfigProof (pebXorCNF (csTradeoffDAG k L m hk hL hm)),
      π.clauseSpace ≤ 34 ∧ π.maxWidth ≤ 6 := by
  let G := csTradeoffDAG k L m hk hL hm
  have hmk : 0 < m * k := Nat.mul_pos (by omega) (by omega)
  let finSp := csBuildSpine hk hL hm (m * k - 1) (by omega)
  have hsink_eq : csSpineAt k L m hk hL hm (m * k - 1) (by omega) = G.sink := by
    ext; dsimp only [G, csTradeoffDAG, csSpineAt, csSpineVert]
    have hsub : m * k - 1 = (k - 1) + k * (m - 1) := by
      have hm1 : (m - 1) * k + k = m * k := by
        simpa [Nat.succ_mul, Nat.sub_add_cancel hm] using (Nat.succ_mul (m - 1) k).symm
      rw [Nat.mul_comm k (m - 1)]; omega
    have hdiv : (m * k - 1) / k = m - 1 := by
      rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (m * k - 1) % k = k - 1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
  let fN : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, false⟩, ⟨xorVarY G.sink, true⟩]
  let fP : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, true⟩, ⟨xorVarY G.sink, false⟩]
  have hfN : fN ∈ pebXorCNF G := mem_pebXorCNF_of_falseClauses (by simp [pebXorFalseClauses, fN])
  have hfP : fP ∈ pebXorCNF G := mem_pebXorCNF_of_falseClauses (by simp [pebXorFalseClauses, fP])
  let st1 := finSp.st.pushDownload fN hfN (le_trans (clauseWidth_le_length _) (by simp [fN]))
  let st2 := st1.pushDownload fP hfP (le_trans (clauseWidth_le_length _) (by simp [fP]))
  have hlen1 : st1.cfg.length = 5 := by rw [pushDownload_len, finSp.hlen]
  have hlen2 : st2.cfg.length = 6 := by rw [pushDownload_len, hlen1]
  let rBot := resolveXorVarPair G G.sink [] (by simp)
    (fun _ h => by cases h) (fun _ h => by cases h) st2 2 3 4 5
    (by have := finSp.hlen
        rw [pushDownload_pres st1 _ _ _ (by omega), pushDownload_pres finSp.st _ _ _ (by omega)]
        exact finSp.hP)
    (by have := finSp.hlen
        rw [pushDownload_pres st1 _ _ _ (by omega), pushDownload_pres finSp.st _ _ _ (by omega)]
        exact finSp.hN)
    (by rw [pushDownload_pres st1 _ _ _ (by omega), ← finSp.hlen]; exact pushDownload_self finSp.st _ _ _)
    (by rw [← hlen1]; exact pushDownload_self st1 _ _ _)
    (by simpa [hsink_eq] using finSp.heP) (by simpa [hsink_eq] using finSp.heN)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hbot_nil : rBot.out = [] := by
    by_contra hne; obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil rBot.out hne
    cases (rBot.heqv l).mp hl
  let π : ResConfigProof (pebXorCNF G) :=
    { steps := rBot.st.steps, valid := rBot.st.hvalid
      derives_nil := by
        rw [rBot.st.hrun]
        have hmem := List.mem_of_getElem? rBot.hget
        rwa [hbot_nil] at hmem }
  refine ⟨π, resConfigTraceClauseSpace_le_of_len (fun cl hcl => ?_), ?_⟩
  · rcases rBot.htrace cl hcl with h2 | h2
    · rcases pushDownload_trace_le st1 _ _ _ h2 with h1 | h1
      · rcases pushDownload_trace_le finSp.st _ _ _ h1 with h0 | h0
        · exact finSp.htr cl h0
        · have := finSp.hlen; omega
      · omega
    · omega
  · change resConfigTraceMaxWidth [] rBot.st.steps ≤ 6
    apply resConfigTraceMaxWidth_le
    intro cl hcl
    exact foldl_max_cfgMaxWidth_le cl (rBot.st.hwidth cl hcl)

/-- **Unconditional Resolution Time–Space Trade-Off (`pebbling_resolution_time_space_tradeoff`):**
for every `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, `pebXorCNF (csTradeoffDAG k L m)` is an unsatisfiable
`6`-CNF on `2 * (1 + k * (L + 1) + m * k)` variables that simultaneously admits:
1. a linear-length constant-width refutation (`length ≤ 26 * N + 5`, `width ≤ 6`),
2. a constant-space constant-width refutation (`clauseSpace ≤ 34`, `width ≤ 6`), and
3. a strict length–space trade-off: every refutation `π` with `q * (2 * π.clauseSpace) < m`
   must have length strictly exceeding `q * ((k - 2 * π.clauseSpace) * L - 1)`. -/
theorem pebbling_resolution_time_space_tradeoff (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    let G := csTradeoffDAG k L m hk hL hm;
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
    (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
    (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) := by
  intro G
  refine ⟨cnfWidth_pebXorCNF_le_6 G, pebXorCNF_unsat G,
    pebXorCNF_linear_length_const_width G, csTradeoff_const_space k L m hk hL hm, ?_⟩
  intro π q hq
  obtain ⟨ref, hlen, hsp⟩ := resConfig_to_xorRefutation π
  rw [← hlen, ← hsp]
  exact csTradeoff_xor_length_lb hk hL hm ref q (by rwa [hsp])

end Section5

/-! ## Section 6: Clause-Space vs. Width Separation on Binary-Tree Pebbling XOR Formulas -/

section Section6

private def treeCutAssign (h : Nat) (w u : Fin (2 ^ h - 1)) : Bool :=
  !(inHeapSubBool (2 ^ h - 1 - u.val) (2 ^ h - 1 - w.val))

private theorem inHeapSubBool_one {m : Nat} (hm : 1 ≤ m) : inHeapSubBool 1 m = true := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => omega
      | succ m' =>
          unfold inHeapSubBool
          by_cases h1 : m' + 1 == 1
          · simp [h1]
          · have hgt : 2 ≤ m' + 1 := by
              have : m' + 1 ≠ 1 := fun h => h1 (beq_iff_eq.mpr h); omega
            have hnlt : ¬ (m' + 1 < 1) := by omega
            simp only [h1, Bool.false_eq_true, ↓reduceIte, hnlt]
            exact ih ((m' + 1) / 2) (by omega) (by omega)

private theorem inHeapSubBool_step_child {k m : Nat} (hk : 1 ≤ k) (hmem : inHeapSubBool k m = true)
    (hne : m ≠ k) :
    inHeapSubBool (2 * k) m = true ∨ inHeapSubBool (2 * k + 1) m = true := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      obtain ⟨hle, hm1⟩ := inHeapSubBool_le hmem
      cases m with
      | zero => omega
      | succ m' =>
          have hgt : k < m' + 1 := by omega
          have hdiv_mem : inHeapSubBool k ((m' + 1) / 2) = true := by
            unfold inHeapSubBool at hmem
            have hbeq : (m' + 1 == k) = false := beq_false_of_ne (by omega)
            have hnlt : ¬ (m' + 1 < k) := by omega
            simpa [hbeq, hnlt] using hmem
          by_cases hpar : (m' + 1) / 2 = k
          · have h2 : m' + 1 = 2 * k ∨ m' + 1 = 2 * k + 1 := by omega
            rcases h2 with h2 | h2
            · left; rw [h2]; exact inHeapSubBool_self (by omega)
            · right; rw [h2]; exact inHeapSubBool_self (by omega)
          · have hrec := ih ((m' + 1) / 2) (by omega) hdiv_mem hpar
            have hlt_le := (inHeapSubBool_le hdiv_mem).1
            rcases hrec with hL | hR
            · left; unfold inHeapSubBool
              have hbeq : (m' + 1 == 2 * k) = false := beq_false_of_ne (by omega)
              have hnlt : ¬ (m' + 1 < 2 * k) := by omega
              simpa [hbeq, hnlt] using hL
            · right; unfold inHeapSubBool
              have hbeq : (m' + 1 == 2 * k + 1) = false := beq_false_of_ne (by omega)
              have hnlt : ¬ (m' + 1 < 2 * k + 1) := by omega
              simpa [hbeq, hnlt] using hR

private theorem inHeapSubBool_div2_eq {ky ku : Nat} (hku : 2 ≤ ku) (hne : ky ≠ ku) :
    inHeapSubBool ky ku = inHeapSubBool ky (ku / 2) := by
  cases ku with
  | zero => omega
  | succ m =>
      conv_lhs => unfold inHeapSubBool
      have hbeq : (m + 1 == ky) = false := beq_false_of_ne (by omega)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : m + 1 < ky
      · simp only [hlt, ↓reduceIte]
        cases hc : inHeapSubBool ky ((m + 1) / 2)
        · rfl
        · exfalso; have := (inHeapSubBool_le hc).1; omega
      · simp only [hlt, ↓reduceIte]

private theorem treeCutAssign_sink {h : Nat} (hh : 1 ≤ h) (w : Fin (2 ^ h - 1)) :
    treeCutAssign h w (treePebDAG h hh).sink = false := by
  dsimp only [treeCutAssign, treePebDAG]
  have h1 : 2 ^ h - 1 - (2 ^ h - 2) = 1 := by
    have : 2 ≤ 2 ^ h := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hh
    omega
  rw [h1, inHeapSubBool_one (by omega)]; rfl

private theorem treeCutAssign_pebVertAx {h : Nat} (hh : 1 ≤ h) (w v : Fin (2 ^ h - 1))
    (hne : v ≠ w) : pebVertAx (treePebDAG h hh) v (treeCutAssign h w) := by
  dsimp only [pebVertAx, treePebDAG, treeParents]
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    cases h with | zero => omega | succ h' => simp [Nat.pow_succ]; omega
  have hkv_ne : 2 ^ h - 1 - w.val ≠ 2 ^ h - 1 - v.val := fun hEq => hne (Fin.ext (by omega))
  split_ifs with hlt
  · simp only [Bool.and_eq_true, treeCutAssign, Bool.not_eq_true']
    intro ⟨hL, hR⟩
    have hL' : 2 ^ h - 1 - ((2 ^ h - 1) - 2 * (2 ^ h - 1 - v.val)) = 2 * (2 ^ h - 1 - v.val) := by omega
    have hR' : 2 ^ h - 1 - ((2 ^ h - 1) - (2 * (2 ^ h - 1 - v.val) + 1)) =
        2 * (2 ^ h - 1 - v.val) + 1 := by omega
    rw [hL'] at hL; rw [hR'] at hR
    by_contra hnt
    have ht : inHeapSubBool (2 ^ h - 1 - v.val) (2 ^ h - 1 - w.val) = true := by
      cases hc : inHeapSubBool (2 ^ h - 1 - v.val) (2 ^ h - 1 - w.val) <;> simp_all
    rcases inHeapSubBool_step_child (by omega) ht hkv_ne with h1 | h2 <;> simp_all
  · simp only [treeCutAssign, Bool.not_eq_true']
    by_contra hnt
    have ht : inHeapSubBool (2 ^ h - 1 - v.val) (2 ^ h - 1 - w.val) = true := by
      cases hc : inHeapSubBool (2 ^ h - 1 - v.val) (2 ^ h - 1 - w.val) <;> simp_all
    rcases inHeapSubBool_step_child (by omega) ht hkv_ne with h1 | h2 <;>
      [have := (inHeapSubBool_le h1).1; have := (inHeapSubBool_le h2).1] <;> omega

private def treeParentVert (h : Nat) (u : Fin (2 ^ h - 1)) : Fin (2 ^ h - 1) :=
  let ku := 2 ^ h - 1 - u.val
  if h2 : 2 ≤ ku then ⟨2 ^ h - 1 - ku / 2, by omega⟩ else u

private theorem treeCutAssign_agree_parent {h : Nat} (u y : Fin (2 ^ h - 1))
    (hku : 2 ≤ 2 ^ h - 1 - u.val) (hne : y ≠ u) :
    treeCutAssign h u y = treeCutAssign h (treeParentVert h u) y := by
  dsimp only [treeCutAssign, treeParentVert]
  simp only [hku, ↓reduceDIte]
  have hpv : 2 ^ h - 1 - (2 ^ h - 1 - (2 ^ h - 1 - u.val) / 2) = (2 ^ h - 1 - u.val) / 2 := by omega
  rw [hpv]
  have hky_ne : 2 ^ h - 1 - y.val ≠ 2 ^ h - 1 - u.val := fun hEq => hne (Fin.ext (by omega))
  exact congrArg Bool.not (inHeapSubBool_div2_eq hku hky_ne)

private def treeIntBdry (h k : Nat) (X : Finset (Fin (2 ^ h - 1))) : Finset (Fin (2 ^ h - 1)) :=
  (treeSub h k).filter (fun u =>
    2 ^ h - 1 - u.val ≠ k ∧ decide (u ∈ X) ≠ decide (treeParentVert h u ∈ X))

private theorem treeWalk_bdry {h k : Nat} (X S : Finset (Fin (2 ^ h - 1)))
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ h - 1)
    (hS_sub : S ⊆ treeSub h k)
    (hS_up : ∀ u ∈ S, 2 ^ h - 1 - u.val ≠ k → treeParentVert h u ∈ S)
    (w : Fin (2 ^ h - 1)) (hw : w ∈ S)
    (hdiff : decide (w ∈ X) ≠ decide (heapVert h k hk1 hk2 ∈ X)) :
    ∃ u ∈ S, u ∈ treeIntBdry h k X := by
  have haux : ∀ d (w : Fin (2 ^ h - 1)), 2 ^ h - 1 - w.val = d → w ∈ S →
      decide (w ∈ X) ≠ decide (heapVert h k hk1 hk2 ∈ X) →
      ∃ u ∈ S, u ∈ treeIntBdry h k X := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro w hd hwS hdw
        have hwk : 2 ^ h - 1 - w.val ≠ k := by
          intro heq; apply hdw; congr 2; ext; dsimp only [heapVert]; omega
        have hwk_ge : k ≤ 2 ^ h - 1 - w.val := (inHeapSubBool_le (mem_treeSub_iff.mp (hS_sub hwS))).1
        have hku2 : 2 ≤ 2 ^ h - 1 - w.val := by omega
        let p := treeParentVert h w
        have hpS : p ∈ S := hS_up w hwS hwk
        by_cases hwp : decide (w ∈ X) ≠ decide (p ∈ X)
        · exact ⟨w, hwS, Finset.mem_filter.mpr ⟨hS_sub hwS, hwk, hwp⟩⟩
        · have hdp : decide (p ∈ X) ≠ decide (heapVert h k hk1 hk2 ∈ X) := by
            intro heq; apply hdw; rw [← heq]; exact not_not.mp hwp
          have hp_val : 2 ^ h - 1 - p.val = d / 2 := by
            dsimp only [p, treeParentVert]; simp only [hku2, ↓reduceDIte]; omega
          exact ih (d / 2) (by omega) p hp_val hpS hdp
  exact haux (2 ^ h - 1 - w.val) w rfl hw hdiff

private theorem treeIntBdry_lb {h T : Nat} (A : Nat → Finset (Fin (2 ^ h - 1)))
    (hstep : ∀ t < T, A t ⊆ A (t + 1) ∨ ∃ v, A t \ {v} ⊆ A (t + 1)) :
    ∀ d k, 1 ≤ k → (k + 1) * 2 ^ (d - 1) ≤ 2 ^ h → 1 ≤ d →
      ∀ a b, a ≤ b → b ≤ T → treeSub h k ⊆ A a → Disjoint (treeSub h k) (A b) →
        ∃ t, a ≤ t ∧ t ≤ b ∧ d / 2 ≤ (treeIntBdry h k (A t)).card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro k hk1 hkd hd1 a b hab hbT hfull hemp
      have hpow_ge : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      have hk1_le : k + 1 ≤ 2 ^ h :=
        le_trans (by simpa using Nat.mul_le_mul_left (k + 1) hpow_ge) hkd
      have hk_le : k ≤ 2 ^ h - 1 := by omega
      by_cases hd2 : d ≤ 1
      · exact ⟨a, le_rfl, hab, by omega⟩
      · have h2k_le : 2 * k + 1 ≤ 2 ^ h - 1 := by
          have hpow2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
            cases d with | zero => omega | succ d' =>
              cases d' with | zero => omega | succ d'' => simp [Nat.pow_succ]; omega
          have hp2 : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by omega)
          have h2le : (k + 1) * 2 ≤ 2 ^ h :=
            le_trans (Nat.mul_le_mul_left (k + 1) (by rw [hpow2]; omega)) hkd
          omega
        have hup_all : ∀ u ∈ treeSub h k, 2 ^ h - 1 - u.val ≠ k →
            treeParentVert h u ∈ treeSub h k := fun u hu hne => by
          have hle := (inHeapSubBool_le (mem_treeSub_iff.mp hu)).1
          have hku2 : 2 ≤ 2 ^ h - 1 - u.val := by omega
          rw [mem_treeSub_iff]; dsimp only [treeParentVert]; simp only [hku2, ↓reduceDIte]
          have hsub : 2 ^ h - 1 - (2 ^ h - 1 - (2 ^ h - 1 - u.val) / 2) =
              (2 ^ h - 1 - u.val) / 2 := by omega
          rw [hsub]; have hmem := mem_treeSub_iff.mp hu
          cases hm : 2 ^ h - 1 - u.val with
          | zero => omega
          | succ m' =>
              rw [hm] at hmem; unfold inHeapSubBool at hmem
              have hb1 : (m' + 1 == k) = false := beq_false_of_ne (by omega)
              have hn1 : ¬ (m' + 1 < k) := by omega
              simpa [hb1, hn1] using hmem
        by_cases hd4 : d < 4
        · have hne_full : ∃ t, a ≤ t ∧ t ≤ b ∧ ¬ (treeSub h k ⊆ A t) :=
            ⟨b, hab, le_rfl, fun hsub => Finset.disjoint_left.mp hemp
              (heapVert_mem_treeSub hk1 hk_le) (hsub (heapVert_mem_treeSub hk1 hk_le))⟩
          classical
          let tb := Nat.find hne_full
          obtain ⟨hatb, htbb, htb_nf⟩ := Nat.find_spec hne_full
          have htb_gt : a < tb := lt_of_le_of_ne hatb (fun heq => by
            have h1 : treeSub h k ⊆ A tb := by rw [← heq]; exact hfull
            exact htb_nf h1)
          have hprev : treeSub h k ⊆ A (tb - 1) := by
            by_contra hnf; exact Nat.find_min hne_full (by omega) ⟨by omega, by omega, hnf⟩
          have h3 : 3 ≤ (treeSub h k).card := by
            have hsub3 : ({heapVert h k hk1 hk_le, heapVert h (2 * k) (by omega) (by omega),
                heapVert h (2 * k + 1) (by omega) h2k_le} : Finset _) ⊆ treeSub h k := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact heapVert_mem_treeSub hk1 hk_le
              · exact treeSub_childL_sub h k hk1 (heapVert_mem_treeSub (by omega) (by omega))
              · exact treeSub_childR_sub h k hk1 (heapVert_mem_treeSub (by omega) h2k_le)
            have hc3 : ({heapVert h k hk1 hk_le, heapVert h (2 * k) (by omega) (by omega),
                heapVert h (2 * k + 1) (by omega) h2k_le} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [heapVert, Fin.ext_iff]; omega
              · simp [heapVert, Fin.ext_iff]; omega
            exact hc3 ▸ Finset.card_le_card hsub3
          have hnonemp : (treeSub h k ∩ A tb).Nonempty := by
            rcases hstep (tb - 1) (by omega) with hgrow | ⟨v, hdrop⟩
            · exfalso
              exact htb_nf (Finset.Subset.trans hprev
                (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ tb)] using hgrow))
            · have hlt_card : ({v} : Finset _).card < (treeSub h k).card := by simp; omega
              obtain ⟨x, hxT, hxv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
              have hx_mem : x ∈ A tb := by
                have := hdrop (Finset.mem_sdiff.mpr ⟨hprev hxT, hxv⟩)
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ tb)] at this
              exact ⟨x, Finset.mem_inter.mpr ⟨hxT, hx_mem⟩⟩
          obtain ⟨xIn, hxIn⟩ := hnonemp
          obtain ⟨xInT, hxInA⟩ := Finset.mem_inter.mp hxIn
          obtain ⟨xOut, hxOutT, hxOutA⟩ := Finset.not_subset.mp htb_nf
          have hpick : ∃ w ∈ treeSub h k,
              decide (w ∈ A tb) ≠ decide (heapVert h k hk1 hk_le ∈ A tb) := by
            by_cases hr : heapVert h k hk1 hk_le ∈ A tb
            · exact ⟨xOut, hxOutT, by rw [decide_eq_false hxOutA, decide_eq_true hr]; decide⟩
            · exact ⟨xIn, xInT, by rw [decide_eq_true hxInA, decide_eq_false hr]; decide⟩
          obtain ⟨w, hwT, hdw⟩ := hpick
          obtain ⟨u, _, huB⟩ := treeWalk_bdry (A tb) (treeSub h k) hk1 hk_le (fun _ h => h) hup_all w hwT hdw
          have hpos : 1 ≤ (treeIntBdry h k (A tb)).card := Finset.one_le_card.mpr ⟨u, huB⟩
          exact ⟨tb, hatb, htbb, by omega⟩
        · have hd4' : 4 ≤ d := by omega
          have hpow4 : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
            have : d = (d - 3) + 3 := by omega
            rw [this]; simp [Nat.pow_succ]; ring
          let G : Fin 4 → Finset (Fin (2 ^ h - 1)) := fun r => treeSub h (4 * k + r.val)
          have hG0 : G 0 = treeSub h (2 * (2 * k)) := by dsimp only [G]; congr 1; omega
          have hG1 : G 1 = treeSub h (2 * (2 * k) + 1) := by dsimp only [G]; congr 1; omega
          have hG2 : G 2 = treeSub h (2 * (2 * k + 1)) := by dsimp only [G]; congr 1; omega
          have hG3 : G 3 = treeSub h (2 * (2 * k + 1) + 1) := by dsimp only [G]; congr 1; omega
          have hG_subL0 : G 0 ⊆ treeSub h (2 * k) := hG0 ▸ treeSub_childL_sub h (2 * k) (by omega)
          have hG_subL1 : G 1 ⊆ treeSub h (2 * k) := hG1 ▸ treeSub_childR_sub h (2 * k) (by omega)
          have hG_subR2 : G 2 ⊆ treeSub h (2 * k + 1) := hG2 ▸ treeSub_childL_sub h (2 * k + 1) (by omega)
          have hG_subR3 : G 3 ⊆ treeSub h (2 * k + 1) := hG3 ▸ treeSub_childR_sub h (2 * k + 1) (by omega)
          have hG_sub : ∀ r : Fin 4, G r ⊆ treeSub h k := fun r => by
            fin_cases r
            · exact Finset.Subset.trans hG_subL0 (treeSub_childL_sub h k hk1)
            · exact Finset.Subset.trans hG_subL1 (treeSub_childL_sub h k hk1)
            · exact Finset.Subset.trans hG_subR2 (treeSub_childR_sub h k hk1)
            · exact Finset.Subset.trans hG_subR3 (treeSub_childR_sub h k hk1)
          have hG_disj : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → Disjoint (G r₁) (G r₂) := fun r₁ r₂ hne => by
            have h01 : Disjoint (G 0) (G 1) := hG0 ▸ hG1 ▸ treeSub_disj_children h (2 * k) (by omega)
            have h23 : Disjoint (G 2) (G 3) := hG2 ▸ hG3 ▸ treeSub_disj_children h (2 * k + 1) (by omega)
            have hLR := treeSub_disj_children h k hk1
            fin_cases r₁ <;> fin_cases r₂
            · exact absurd rfl hne
            · exact h01
            · exact Disjoint.mono hG_subL0 hG_subR2 hLR
            · exact Disjoint.mono hG_subL0 hG_subR3 hLR
            · exact h01.symm
            · exact absurd rfl hne
            · exact Disjoint.mono hG_subL1 hG_subR2 hLR
            · exact Disjoint.mono hG_subL1 hG_subR3 hLR
            · exact (Disjoint.mono hG_subL0 hG_subR2 hLR).symm
            · exact (Disjoint.mono hG_subL1 hG_subR2 hLR).symm
            · exact absurd rfl hne
            · exact h23
            · exact (Disjoint.mono hG_subL0 hG_subR3 hLR).symm
            · exact (Disjoint.mono hG_subL1 hG_subR3 hLR).symm
            · exact h23.symm
            · exact absurd rfl hne
          have hG_ge2 : ∀ r : Fin 4, 2 ≤ (G r).card := fun r => by
            have hkr_le : 2 * (4 * k + r.val) ≤ 2 ^ h - 1 := by
              have hp3 : 2 ≤ 2 ^ (d - 3) := by
                have : 1 ≤ d - 3 := by omega
                simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) this
              have hr4 := r.isLt
              have hm8 : (k + 1) * (4 * 2) ≤ (k + 1) * (4 * 2 ^ (d - 3)) :=
                Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left 4 hp3)
              rw [← hpow4] at hm8; omega
            have hsub2 : ({heapVert h (4 * k + r.val) (by omega) (by omega),
                heapVert h (2 * (4 * k + r.val)) (by omega) hkr_le} : Finset _) ⊆ G r := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact heapVert_mem_treeSub (by omega) (by omega)
              · exact treeSub_childL_sub h (4 * k + r.val) (by omega) (heapVert_mem_treeSub (by omega) hkr_le)
            have hc2 : ({heapVert h (4 * k + r.val) (by omega) (by omega),
                heapVert h (2 * (4 * k + r.val)) (by omega) hkr_le} : Finset _).card = 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_singleton]
              simp [heapVert, Fin.ext_iff]; omega
            calc 2 = ({heapVert h (4 * k + r.val) (by omega) (by omega),
                    heapVert h (2 * (4 * k + r.val)) (by omega) hkr_le} : Finset _).card := hc2.symm
              _ ≤ (G r).card := Finset.card_le_card hsub2
          let nearFull : Nat → Prop := fun t => ∃ r : Fin 4, treeSub h k \ G r ⊆ A t
          let nearEmpty : Nat → Prop := fun t => ∃ r : Fin 4, Disjoint (treeSub h k \ G r) (A t)
          have hpick_j : ∀ r₁ r₂ : Fin 4, ∃ j : Fin 4, j ≠ r₁ ∧ j ≠ r₂ := fun r₁ r₂ => by
            fin_cases r₁ <;> fin_cases r₂ <;> first
              | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
              | exact ⟨2, by decide, by decide⟩
          have hNF_a : nearFull a := ⟨0, Finset.Subset.trans Finset.sdiff_subset hfull⟩
          have hNE_b : nearEmpty b := ⟨0, Finset.disjoint_of_subset_left Finset.sdiff_subset hemp⟩
          have hNF_not_NE : ∀ t, nearFull t → ¬ nearEmpty t := fun t ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => by
            obtain ⟨j, hj1, hj2⟩ := hpick_j r₁ r₂
            have hGj_sub1 : G j ⊆ treeSub h k \ G r₁ := Finset.subset_sdiff.mpr ⟨hG_sub j, hG_disj j r₁ hj1⟩
            have hGj_sub2 : G j ⊆ treeSub h k \ G r₂ := Finset.subset_sdiff.mpr ⟨hG_sub j, hG_disj j r₂ hj2⟩
            obtain ⟨x, hx⟩ := (@Finset.card_pos _ (G j)).mp (by have := hG_ge2 j; omega)
            exact Finset.disjoint_left.mp hr₂ (hGj_sub2 hx) (hr₁ (hGj_sub1 hx))
          classical
          let tb := Nat.find (⟨b, hab, le_rfl, hNE_b⟩ : ∃ t, a ≤ t ∧ t ≤ b ∧ nearEmpty t)
          obtain ⟨hatb, htbb, hNE_tb⟩ := Nat.find_spec (⟨b, hab, le_rfl, hNE_b⟩ : ∃ t, a ≤ t ∧ t ≤ b ∧ nearEmpty t)
          have htb_ne_a : a < tb :=
            lt_of_le_of_ne hatb (fun heq => hNF_not_NE a hNF_a (heq ▸ hNE_tb))
          have hNF_ex : ∃ u, u ≤ tb - a ∧ nearFull (tb - u) :=
            ⟨tb - a, le_rfl, by rw [Nat.sub_sub_self hatb]; exact hNF_a⟩
          let uMin := Nat.find hNF_ex
          obtain ⟨huMin_le, hNF_ta⟩ := Nat.find_spec hNF_ex
          let ta := tb - uMin
          have hta_ge_a : a ≤ ta := by omega
          have hta_lt_tb : ta < tb := by
            have hu_pos : 0 < uMin := by
              by_contra h0; have hu0 : uMin = 0 := by omega
              have hnf_tb : nearFull tb := by
                have htmp : nearFull (tb - uMin) := hNF_ta
                rw [hu0, Nat.sub_zero] at htmp; exact htmp
              exact hNF_not_NE tb hnf_tb hNE_tb
            omega
          obtain ⟨ra, hra⟩ := hNF_ta
          obtain ⟨rb, hrb⟩ := hNE_tb
          obtain ⟨j, hj1, hj2⟩ := hpick_j ra rb
          have hGj_full : G j ⊆ A ta := Finset.Subset.trans (Finset.subset_sdiff.mpr ⟨hG_sub j, hG_disj j ra hj1⟩) hra
          have hGj_emp : Disjoint (G j) (A tb) := Finset.disjoint_of_subset_left
            (Finset.subset_sdiff.mpr ⟨hG_sub j, hG_disj j rb hj2⟩) hrb
          have hkj_bound : ((4 * k + j.val) + 1) * 2 ^ ((d - 2) - 1) ≤ 2 ^ h := by
            have hjlt := j.isLt
            have heq : (d - 2) - 1 = d - 3 := by omega
            rw [heq]; nlinarith
          obtain ⟨tStar, hta_tS, htS_tb, hbdry_j⟩ := ih (d - 2) (by omega) (4 * k + j.val) (by omega)
            hkj_bound (by omega) ta tb (by omega) (by omega) hGj_full hGj_emp
          have hj_pos : 1 ≤ (treeIntBdry h (4 * k + j.val) (A tStar)).card := by omega
          have htS_gt_ta : ta < tStar := by
            rcases Nat.eq_or_lt_of_le hta_tS with rfl | hlt
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp hj_pos
              simp only [treeIntBdry, Finset.mem_filter] at hu
              have huA : u ∈ A ta := hGj_full hu.1
              have hp_in_G : treeParentVert h u ∈ G j := by
                have hle := (inHeapSubBool_le (mem_treeSub_iff.mp hu.1)).1
                have hku2 : 2 ≤ 2 ^ h - 1 - u.val := by omega
                rw [mem_treeSub_iff]; dsimp only [treeParentVert]; simp only [hku2, ↓reduceDIte]
                have hsub : 2 ^ h - 1 - (2 ^ h - 1 - (2 ^ h - 1 - u.val) / 2) = (2 ^ h - 1 - u.val) / 2 := by omega
                rw [hsub]; have hmem := mem_treeSub_iff.mp hu.1
                cases hm : 2 ^ h - 1 - u.val with
                | zero => omega
                | succ m' =>
                    rw [hm] at hmem; unfold inHeapSubBool at hmem
                    have hb1 : (m' + 1 == 4 * k + j.val) = false := beq_false_of_ne (by omega)
                    have hn1 : ¬ (m' + 1 < 4 * k + j.val) := by omega
                    simpa [hb1, hn1] using hmem
              have hpA : treeParentVert h u ∈ A ta := hGj_full hp_in_G
              exact absurd (by simp [huA, hpA]) hu.2.2
            · exact hlt
          have htS_lt_tb : tStar < tb := by
            rcases Nat.eq_or_lt_of_le htS_tb with rfl | hlt
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp hj_pos
              simp only [treeIntBdry, Finset.mem_filter] at hu
              have huA : u ∉ A tb := Finset.disjoint_left.mp hGj_emp hu.1
              have hp_in_G : treeParentVert h u ∈ G j := by
                have hle := (inHeapSubBool_le (mem_treeSub_iff.mp hu.1)).1
                have hku2 : 2 ≤ 2 ^ h - 1 - u.val := by omega
                rw [mem_treeSub_iff]; dsimp only [treeParentVert]; simp only [hku2, ↓reduceDIte]
                have hsub : 2 ^ h - 1 - (2 ^ h - 1 - (2 ^ h - 1 - u.val) / 2) = (2 ^ h - 1 - u.val) / 2 := by omega
                rw [hsub]; have hmem := mem_treeSub_iff.mp hu.1
                cases hm : 2 ^ h - 1 - u.val with
                | zero => omega
                | succ m' =>
                    rw [hm] at hmem; unfold inHeapSubBool at hmem
                    have hb1 : (m' + 1 == 4 * k + j.val) = false := beq_false_of_ne (by omega)
                    have hn1 : ¬ (m' + 1 < 4 * k + j.val) := by omega
                    simpa [hb1, hn1] using hmem
              have hpA : treeParentVert h u ∉ A tb := Finset.disjoint_left.mp hGj_emp hp_in_G
              exact absurd (by simp [huA, hpA]) hu.2.2
            · exact hlt
          have hnot_NF : ¬ nearFull tStar := fun hnf =>
            Nat.find_min hNF_ex (by omega : tb - tStar < uMin)
              ⟨by omega, by simpa [Nat.sub_sub_self (le_of_lt htS_lt_tb)] using hnf⟩
          have hnot_NE : ¬ nearEmpty tStar := fun hne =>
            Nat.find_min (⟨b, hab, le_rfl, hNE_b⟩ : ∃ t, a ≤ t ∧ t ≤ b ∧ nearEmpty t)
              htS_lt_tb ⟨by omega, by omega, hne⟩
          have hnot_sub : ¬ (treeSub h k \ G j ⊆ A tStar) := fun h => hnot_NF ⟨j, h⟩
          have hnot_disj : ¬ Disjoint (treeSub h k \ G j) (A tStar) := fun h => hnot_NE ⟨j, h⟩
          obtain ⟨yOut, hyOutS, hyOutA⟩ := Finset.not_subset.mp hnot_sub
          obtain ⟨yIn, hyInS, hyInA⟩ := Finset.not_disjoint_iff.mp hnot_disj
          have hS_up : ∀ u ∈ treeSub h k \ G j, 2 ^ h - 1 - u.val ≠ k →
              treeParentVert h u ∈ treeSub h k \ G j := fun u hu hne => by
            obtain ⟨huT, huG⟩ := Finset.mem_sdiff.mp hu
            refine Finset.mem_sdiff.mpr ⟨hup_all u huT hne, fun hpG => huG ?_⟩
            have hle := (inHeapSubBool_le (mem_treeSub_iff.mp huT)).1
            have hku2 : 2 ≤ 2 ^ h - 1 - u.val := by omega
            have hp_mem := mem_treeSub_iff.mp hpG
            dsimp only [treeParentVert] at hp_mem; simp only [hku2, ↓reduceDIte] at hp_mem
            have hsub : 2 ^ h - 1 - (2 ^ h - 1 - (2 ^ h - 1 - u.val) / 2) = (2 ^ h - 1 - u.val) / 2 := by omega
            rw [hsub] at hp_mem
            have hle_p := (inHeapSubBool_le hp_mem).1
            rw [mem_treeSub_iff]
            cases hm : 2 ^ h - 1 - u.val with
            | zero => omega
            | succ m' =>
                rw [hm] at hle_p hp_mem
                unfold inHeapSubBool
                have hb1 : (m' + 1 == 4 * k + j.val) = false := beq_false_of_ne (by omega)
                have hn1 : ¬ (m' + 1 < 4 * k + j.val) := by omega
                simp only [hb1, Bool.false_eq_true, ↓reduceIte, hn1]
                exact hp_mem
          have hpick_w : ∃ w ∈ treeSub h k \ G j,
              decide (w ∈ A tStar) ≠ decide (heapVert h k hk1 hk_le ∈ A tStar) := by
            by_cases hr : heapVert h k hk1 hk_le ∈ A tStar
            · exact ⟨yOut, hyOutS, by rw [decide_eq_false hyOutA, decide_eq_true hr]; decide⟩
            · exact ⟨yIn, hyInS, by rw [decide_eq_true hyInA, decide_eq_false hr]; decide⟩
          obtain ⟨w, hwS, hdw⟩ := hpick_w
          obtain ⟨uExt, huExtS, huExtB⟩ := treeWalk_bdry (A tStar) (treeSub h k \ G j) hk1 hk_le
            Finset.sdiff_subset hS_up w hwS hdw
          have hsubB : treeIntBdry h (4 * k + j.val) (A tStar) ⊆ treeIntBdry h k (A tStar) := by
            intro x hx; simp only [treeIntBdry, Finset.mem_filter] at hx ⊢
            have hxk : 2 ^ h - 1 - x.val ≠ k := by
              have := (inHeapSubBool_le (mem_treeSub_iff.mp hx.1)).1; omega
            exact ⟨hG_sub j hx.1, hxk, hx.2.2⟩
          have huExt_nmem : uExt ∉ treeIntBdry h (4 * k + j.val) (A tStar) := fun hm =>
            (Finset.mem_sdiff.mp huExtS).2 (Finset.mem_filter.mp hm).1
          have hins : insert uExt (treeIntBdry h (4 * k + j.val) (A tStar)) ⊆
              treeIntBdry h k (A tStar) := Finset.insert_subset huExtB hsubB
          have hcard := Finset.card_le_card hins
          rw [Finset.card_insert_of_notMem huExt_nmem] at hcard
          exact ⟨tStar, by omega, by omega, by omega⟩

/-- **Binary-Tree Clause-Space Lower Bound for `pebXorCNF (treePebDAG h)`:**
every weakening-free blackboard Resolution refutation `π` of `pebXorCNF (treePebDAG h hh)`
requires clause space at least `h / 2`. -/
theorem pebXorCNF_tree_clauseSpace_lb (h : Nat) (hh : 1 ≤ h)
    (π : ResConfigProof (pebXorCNF (treePebDAG h hh))) :
    h / 2 ≤ π.clauseSpace := by
  classical
  obtain ⟨ref, _, hsp⟩ := resConfig_to_xorRefutation π
  rw [← hsp]
  let A : Nat → Finset (Fin (2 ^ h - 1)) := fun t =>
    Finset.univ.filter (fun w => treeCutAssign h w ∈ ref.sets t)
  have hstep : ∀ t < ref.len, A t ⊆ A (t + 1) ∨ ∃ v, A t \ {v} ⊆ A (t + 1) := by
    intro t ht
    rcases ref.step_valid t ht with h1 | ⟨v, hvsub, _⟩ | ⟨hssub, _⟩
    · left; intro w hw; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact h1 hw
    · right; refine ⟨v, fun w hw => ?_⟩
      obtain ⟨hwA, hne⟩ := Finset.mem_sdiff.mp hw
      have hne' : w ≠ v := fun h => hne (Finset.mem_singleton.mpr h)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hwA ⊢
      exact hvsub ⟨hwA, treeCutAssign_pebVertAx hh w v (Ne.symm hne')⟩
    · left; intro w hw; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hssub ⟨hw, treeCutAssign_sink hh w⟩
  have hfull : treeSub h 1 ⊆ A 0 := fun w _ => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ref.start_univ]
    exact Set.mem_univ _
  have hemp : Disjoint (treeSub h 1) (A ref.len) := Finset.disjoint_left.mpr fun w _ hw => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ref.end_empty] at hw
    exact Set.notMem_empty _ hw
  have hkd : (1 + 1) * 2 ^ (h - 1) ≤ 2 ^ h := by
    cases h with | zero => omega | succ h' => simp [Nat.pow_succ]; omega
  obtain ⟨t, _, ht_le, hbdry⟩ := treeIntBdry_lb A hstep h 1 le_rfl hkd hh 0 ref.len
    (Nat.zero_le _) le_rfl hfull hemp
  have hsub_sup : treeIntBdry h 1 (A t) ⊆ ref.supports t := by
    intro u hu
    simp only [treeIntBdry, Finset.mem_filter] at hu
    by_contra hns
    have hku2 : 2 ≤ 2 ^ h - 1 - u.val := by
      have := (inHeapSubBool_le (mem_treeSub_iff.mp hu.1)).1; omega
    have hiff : treeCutAssign h u ∈ ref.sets t ↔ treeCutAssign h (treeParentVert h u) ∈ ref.sets t :=
      ⟨fun h1 => ref.local_sets t ht_le _ _ (fun y hy => (treeCutAssign_agree_parent u y hku2
          (fun heq => hns (heq ▸ hy))).symm) h1,
       fun h2 => ref.local_sets t ht_le _ _ (fun y hy => treeCutAssign_agree_parent u y hku2
          (fun heq => hns (heq ▸ hy))) h2⟩
    apply hu.2.2; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  exact le_trans hbdry (le_trans (Finset.card_le_card hsub_sup) (ref.support_card_le t ht_le))

/-- **Clause Space Strictly Exceeds Width in Resolution:**
for every target space bound `W`, there exists an unsatisfiable `6`-CNF formula whose
every weakening-free blackboard Resolution refutation requires clause space strictly greater than `W`. -/
theorem clauseSpace_strictly_exceeds_width (W : Nat) :
    ∃ (n : Nat) (cnf : CNF n),
      cnfWidth cnf ≤ 6 ∧
      CNF.Unsatisfiable cnf ∧
      ∀ π : ResConfigProof cnf, W < π.clauseSpace := by
  let h := 2 * W + 2
  have hh : 1 ≤ h := by omega
  refine ⟨2 * (treePebDAG h hh).numVerts, pebXorCNF (treePebDAG h hh),
    cnfWidth_pebXorCNF_le_6 _, pebXorCNF_unsat _, fun π => ?_⟩
  have hlb := pebXorCNF_tree_clauseSpace_lb h hh π
  omega

end Section6

end PNP
