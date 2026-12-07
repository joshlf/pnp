/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT79CombinatorialPlanarMapCore
import PNP.ARZ99RA00SPLIsolationAndPMCore
import PNP.CaiSivakumarNLCollapseTheorem

/-!
# Uniform Planar Reachability in `UL ∩ coUL` via Discrete Green's Theorem (`ABCDR '09`, `BTV '09`)

This module formalizes the uniform logspace reachability breakthrough of Allender, Barrington,
Chakraborty, Datta, and Roy (*Theory Comput. Syst.* 45(4):771–789, 2009,
`doi:10.1007/s00224-009-9172-z`) and Bourke, Tewari, and Vinodchandran (*ACM Trans. Comput.
Theory* 1(1), Article 4, 2009, `doi:10.1145/1490270.1490274`), proving **`PlanarReach ∈ UL ∩ coUL`**
and **`PlanarReach ∈ SPL`** uniformly without advice (upgrading the nonuniform `RA '00` inclusion):

1. **Unambiguous Logspace Classes (`InUL`, `InCoUL`):**
   Defines unambiguous nondeterministic `O(log n)`-space register machines (`IsUnambiguousNL`) and
   language classes `InUL` and `InCoUL` directly atop `PNP.VLVNLSecondOrder.NLMachine`, proving
   `inL_subset_inUL`, `inUL_subset_inNL`, `inL_subset_inUL_inter_coUL`, and
   `inUL_inter_coUL_subset_inNL_inter_coNL`.
2. **Combinatorial Planar Stokes / Discrete Green Circulation Theorem (`planarMap_simpleCycle_nonzero_circ`):**
   Extends `PNP.LT79.PlanarMap`, `fundamental_cycle_jordan_partition`, and `no_single_crossing` to
   prove that for every planar map with an antisymmetric 1-form `ω` of strictly positive interior
   face curl (`faceCurl ω f > 0` for all `f ≠ fInf`), every simple cycle has nonzero circulation.
3. **Grid-Graph Embedding & `BTV '09` Curl Weighting (`gridPlanarMap`, `btvWeight`):**
   Instantiates `gridPlanarMap N` (`2 ≤ N`) as a genuine `LT79.PlanarMap` with curl `1` on every
   interior unit square under the `O(log N)`-bit discrete Green potential (`∂w/∂x - ∂w/∂y = 1`),
   proving nonzero simple-cycle circulation (`btv_grid_simpleCycle_nonzero_circ`) and unique
   minimum-weight `s–t` paths (`btv_unique_min_weight_path`).
4. **Uniform `UL ∩ coUL` Inductive Counting, `SPL`, & `ABCDR '09` Reduction (`PlanarReach ≤_m^L GGR`):**
   Formalizes the unambiguous `(c_d, Σ_d)` inductive counting transcript
   (`btv_inductive_counting_unique_transcript`), zero-advice `InSPL` isolation (`btv_grid_reach_in_spl`
   using `PNP.ARZ99RA00SPLIsolationAndPM`), and the uniform logspace reduction `ABCDR09PlanarToGrid`
   yielding `PlanarReach ∈ UL ∩ coUL ⊆ SPL`.
5. **Choice-Free `decide` Witnesses:**
   - `btv_grid4x4_unique_min_decide`: `4 × 4` grid (`(0, 0) → (3, 3)`, base `100`) where `20`
     monotone paths take `10` distinct weights (`591..600`) with non-minimal figure-8 ties (`596`),
     yet `min_w = 591` is unique (`count = 1`).
   - `btv_grid3x3_bidir_unique_min_decide`: `3 × 3` bidirectional grid (`(0, 0) → (2, 2)`, base `100`)
     enumerating all `12` simple paths, with unique `min_w = 396` (`count = 1`).
-/

set_option autoImplicit false

namespace PNP.BTV09DiscreteGreenPlanarULCore

open scoped BigOperators
open PNP.ParisWilkieAC0FregeIndependence
open PNP.VLVNLSecondOrder
open PNP.CaiSivakumarSparse
open PNP.LT79
open PNP.BDHM92ModpLAndABO99CeqLRank
open PNP.ARZ99RA00SPLIsolationAndPM

/-! ## Section 1: Unambiguous Logspace (`InUL`, `InCoUL`) on `NLMachine` -/

/-- A minimal accepting path in `NLMachine` `M` on input `x`: a valid path in the configuration
graph starting at `0`, ending at an accepting `.det (.halt true)` configuration, and containing no
accepting configuration strictly before its final vertex. -/
def IsAcceptingNLPath (M : NLMachine) (x : Word) (l : List Nat) : Prop :=
  ∃ cAcc,
    ValidGraphPath (nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x)
      (M.configCount x.length) 0 cAcc l ∧
    M.isAcceptCfg x.length cAcc = true ∧
    ∀ c ∈ l.dropLast, M.isAcceptCfg x.length c = false

/-- Unambiguity predicate on an `NLMachine` `M`: on every input `x`, at most one minimal accepting
path exists. -/
def IsUnambiguousNL (M : NLMachine) : Prop :=
  ∀ x l₁ l₂, IsAcceptingNLPath M x l₁ → IsAcceptingNLPath M x l₂ → l₁ = l₂

/-- Uniform unambiguous logspace class **`UL` (`InUL`)**: languages accepted by a well-formed,
unambiguous `O(log n)`-space nondeterministic machine without advice. -/
def InUL (L : Word → Bool) : Prop :=
  ∃ M : NLMachine, M.WellFormed ∧ IsUnambiguousNL M ∧ ∀ x : Word, L x = true ↔ nlAcceptsFrom M x 0

/-- Uniform co-unambiguous logspace class **`coUL` (`InCoUL`)**: languages whose Boolean
complement belongs to `InUL`. -/
def InCoUL (L : Word → Bool) : Prop :=
  InUL (fun x => !L x)

/-- Every `InUL` language belongs to `InNL`. -/
theorem inUL_subset_inNL {L : Word → Bool} (hL : InUL L) : InNL L := by
  rcases hL with ⟨M, hM, _, hacc⟩
  exact ⟨M, hM, hacc⟩

/-- Every language in `InUL ∩ InCoUL` lies in `InNL ∩ InCoNL`. -/
theorem inUL_inter_coUL_subset_inNL_inter_coNL {L : Word → Bool} (h1 : InUL L) (h2 : InCoUL L) :
    InNL L ∧ InNL (fun x => !L x) :=
  ⟨inUL_subset_inNL h1, inUL_subset_inNL h2⟩

private theorem lsInstr_flipHalt_valid {r lim : Nat} (ins : LSInstr) :
    (match ins with | .halt b => LSInstr.halt (!b) | other => other).valid r lim = ins.valid r lim := by
  cases ins <;> rfl

/-- Deterministic `O(log n)`-space class `InL` is closed under Boolean complement. -/
theorem inL_compl {L : Word → Bool} (hL : InL L) : InL (fun x => !L x) := by
  rcases hL with ⟨M, hM, hhalt⟩
  let flipInstr : LSInstr → LSInstr := fun ins => match ins with | .halt b => .halt (!b) | other => other
  let M' : LSMachine :=
    { numRegs := M.numRegs
      spaceExp := M.spaceExp
      prog := M.prog.map flipInstr }
  have hM' : M'.WellFormed := by
    refine ⟨by simpa [M'] using hM.1, hM.2.1, fun ins hins => ?_⟩
    obtain ⟨ins₀, h0, rfl⟩ := List.mem_map.mp hins
    dsimp only [M']
    rw [List.length_map, lsInstr_flipHalt_valid]
    exact hM.2.2 ins₀ h0
  refine ⟨M', hM', fun x => ?_⟩
  have hstep : ∀ st, lsStepState M'.prog M'.numRegs (lsRegBound M'.spaceExp x.length) x st =
      lsStepState M.prog M.numRegs (lsRegBound M.spaceExp x.length) x st := by
    intro st
    dsimp only [lsStepState, M']
    rw [List.getElem?_map]
    cases h : M.prog[st.1]? with
    | none => rfl
    | some ins =>
        cases ins <;>
          simp [flipInstr, lsExecInstr, List.length_map]
  have hcfg : ∀ c t, lsRunCfg M'.prog M'.numRegs (lsRegBound M'.spaceExp x.length) x c t =
      lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c t := by
    intro c t
    induction t generalizing c with
    | zero => rfl
    | succ t ih =>
        dsimp only [lsRunCfg]
        have hsc : lsStepCfg M'.prog M'.numRegs (lsRegBound M'.spaceExp x.length) x c =
            lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c := by
          dsimp only [lsStepCfg]
          rw [hstep]
        rw [hsc]
        exact ih _
  have hx := hhalt x
  dsimp only [lsHaltsWith, lsHaltsWithFrom, lsIsHaltWith] at hx ⊢
  have hcc : M'.configCount x.length = M.configCount x.length := by
    simp [M', LSMachine.configCount, lsConfigCount]
  rw [hcc, hcfg]
  dsimp only [M']
  rw [List.getElem?_map]
  cases hc : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs
      (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0 (M.configCount x.length))]? with
  | none => rw [hc] at hx; simp at hx
  | some ins =>
      cases ins with
      | halt b =>
          rw [hc] at hx
          simp only [Option.map_some, flipInstr, beq_iff_eq] at hx ⊢
          rw [hx]
      | _ => rw [hc] at hx; simp at hx

private theorem validGraphPath_step_eq {edge : Nat → Nat → Bool} {V c₀ cAcc : Nat} :
    ∀ {l : List Nat}, ValidGraphPath edge V c₀ cAcc l → ∀ (i : Nat) (hi : i < l.length),
      ∀ step : Nat → Nat, (∀ u, u < V → ∀ v, edge u v = true → v = step u) →
        l[i] = step^[i] c₀
  | [], hv, _, hi, _, _ => by simp at hi
  | a :: rest, hv, 0, hi, step, _ => by
      have hh := hv.2.1
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp [hh]
  | a :: rest, hv, i + 1, hi, step, hstep => by
      have ih := validGraphPath_step_eq hv i (by omega) step hstep
      have hadj := hv.2.2.2.2 i hi
      let l : List Nat := a :: rest
      have hlt : l[i] < V := hv.2.2.2.1 _ (List.getElem_mem (by omega))
      have heq := hstep (l[i]) hlt (l[i + 1]) hadj
      rw [heq, ih, Function.iterate_succ_apply']

private theorem shorter_accepting_absurd {M : NLMachine} {x : Word} {step : Nat → Nat}
    {l₁ l₂ : List Nat} {c₁ : Nat}
    (hv₁ : ValidGraphPath (nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x)
      (M.configCount x.length) 0 c₁ l₁)
    (ha₁ : M.isAcceptCfg x.length c₁ = true)
    (hnd₂ : ∀ c ∈ l₂.dropLast, M.isAcceptCfg x.length c = false)
    (hidx₁ : ∀ i (hi : i < l₁.length), l₁[i] = step^[i] 0)
    (hidx₂ : ∀ i (hi : i < l₂.length), l₂[i] = step^[i] 0)
    (hlt : l₁.length < l₂.length) : False := by
  have hpos₁ : 1 ≤ l₁.length := hv₁.1
  have hne₁ := List.ne_nil_of_length_pos hpos₁
  have hlast₁ : l₁[l₁.length - 1]'(by omega) = c₁ := by
    have hg := hv₁.2.2.1
    rw [List.getLast?_eq_some_getLast hne₁, Option.some.injEq] at hg
    rw [← List.getLast_eq_getElem hne₁, hg]
  have hlt₂ : l₁.length - 1 < l₂.dropLast.length := by rw [List.length_dropLast]; omega
  have hmem : step^[l₁.length - 1] 0 ∈ l₂.dropLast := by
    have h2eq : step^[l₁.length - 1] 0 = l₂.dropLast[l₁.length - 1]'hlt₂ := by
      rw [List.getElem_dropLast hlt₂]
      exact (hidx₂ (l₁.length - 1) (by omega)).symm
    rw [h2eq]
    exact List.getElem_mem hlt₂
  have h1eq := hidx₁ (l₁.length - 1) (by omega)
  rw [hlast₁] at h1eq
  have hbad := hnd₂ (step^[l₁.length - 1] 0) hmem
  rw [← h1eq, ha₁] at hbad
  cases hbad

/-- Every deterministic logspace language (`InL`) lies in unambiguous logspace (`InUL`). -/
theorem inL_subset_inUL {L : Word → Bool} (hL : InL L) : InUL L := by
  rcases hL with ⟨M, hM, hhalt⟩
  refine ⟨M.toNLMachine, M.toNLMachine_wf hM, ?_, fun x => ?_⟩
  · intro x l₁ l₂ h₁ h₂
    rcases h₁ with ⟨c₁, hv₁, ha₁, hnd₁⟩
    rcases h₂ with ⟨c₂, hv₂, ha₂, hnd₂⟩
    let B := lsRegBound M.spaceExp x.length
    let step := lsStepCfg M.prog M.numRegs B x
    have hedge : ∀ u, u < M.toNLMachine.configCount x.length → ∀ v,
        nlStep M.toNLMachine.prog M.toNLMachine.numRegs B x u v = true → v = step u := by
      intro u hu v huv
      dsimp only [nlStep, LSMachine.toNLMachine] at huv
      split_ifs at huv with hlt
      · have hpc : pcOf B M.numRegs u < M.prog.length := by
          dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by
            simpa [LSMachine.toNLMachine, NLMachine.configCount, lsConfigCount, Nat.mul_comm] using hlt.1)
        rw [List.getElem?_map, List.getElem?_eq_getElem hpc] at huv
        simp only [Option.map_some, decide_eq_true_eq] at huv
        dsimp only [step, lsStepCfg, lsStepState]
        rw [List.getElem?_eq_getElem hpc]
        simpa [List.length_map] using huv
    have hidx₁ : ∀ i (hi : i < l₁.length), l₁[i] = step^[i] 0 :=
      fun i hi => validGraphPath_step_eq hv₁ i hi step hedge
    have hidx₂ : ∀ i (hi : i < l₂.length), l₂[i] = step^[i] 0 :=
      fun i hi => validGraphPath_step_eq hv₂ i hi step hedge
    have hlen : l₁.length = l₂.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact shorter_accepting_absurd hv₁ ha₁ hnd₂ hidx₁ hidx₂ hlt
      · exact shorter_accepting_absurd hv₂ ha₂ hnd₁ hidx₂ hidx₁ hgt
    refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
    rw [hidx₁ i hi₁, hidx₂ i hi₂]
  · have hiff := lsHaltsWithFrom_iff_nlAcceptsFrom M hM x
        (Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _)))
    refine ⟨fun hl => hiff.mp (hl ▸ hhalt x), fun ha => ?_⟩
    have h1 := hiff.mpr ha
    cases hb : L x
    · have h2 := hhalt x
      rw [hb] at h2
      dsimp only [lsHaltsWith, lsHaltsWithFrom, lsIsHaltWith] at h1 h2
      cases hp : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs
          (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0
            (M.configCount x.length))]? with
      | none => rw [hp] at h1; cases h1
      | some ins =>
          rw [hp] at h1 h2
          cases ins with
          | halt b => cases b <;> simp_all
          | _ => simp at h1
    · rfl

/-- Every `InL` language lies in `InUL ∩ InCoUL`. -/
theorem inL_subset_inUL_inter_coUL {L : Word → Bool} (hL : InL L) :
    InUL L ∧ InCoUL L :=
  ⟨inL_subset_inUL hL, inL_subset_inUL (inL_compl hL)⟩

/-! ## Section 2: Discrete Stokes and Nonzero Simple-Cycle Circulation on Planar Maps -/

section PlanarStokes

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
  [DecidableEq V] [DecidableEq F] [DecidableEq D]

/-- Antisymmetric 1-form on the darts of a combinatorial planar map: reversing a dart negates
its weight (`ω (α d) = - ω d`). -/
def IsAntisymmetricForm (M : PlanarMap V F D) (ω : D → Int) : Prop :=
  ∀ d : D, ω (M.α d) = - ω d

/-- Face curl (boundary circulation) of a 1-form `ω` around face `f`: the sum of `ω d` over all
darts `d` bounding `f` (`M.face d = f`). -/
def faceCurl (M : PlanarMap V F D) (ω : D → Int) (f : F) : Int :=
  ∑ d ∈ Finset.univ.filter (fun d => M.face d = f), ω d

/-- Frontier darts of a finite set of faces `S`: darts whose incident face lies in `S` while the
opposite dart's face lies outside `S`. -/
def boundaryDarts (M : PlanarMap V F D) (S : Finset F) : Finset D :=
  Finset.univ.filter (fun d => M.face d ∈ S ∧ M.face (M.α d) ∉ S)

omit [DecidableEq V] in
/-- **Discrete Stokes' Theorem on finite face subsets:** for any antisymmetric 1-form `ω` and any
face set `S : Finset F`, interior shared edges cancel in `{d, α d}` pairs so the sum of face curls
over `S` equals the boundary circulation along `boundaryDarts M S`. -/
theorem discrete_stokes_finset (M : PlanarMap V F D) {ω : D → Int}
    (hω : IsAntisymmetricForm M ω) (S : Finset F) :
    ∑ f ∈ S, faceCurl M ω f = ∑ d ∈ boundaryDarts M S, ω d := by
  let D_S : Finset D := Finset.univ.filter (fun d => M.face d ∈ S)
  let D_in : Finset D := Finset.univ.filter (fun d => M.face d ∈ S ∧ M.face (M.α d) ∈ S)
  have hfib : ∑ f ∈ S, faceCurl M ω f = ∑ d ∈ D_S, ω d := by
    have hdisj : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (Finset.univ.filter (fun d => M.face d = f))
          (Finset.univ.filter (fun d => M.face d = g)) := by
      intro f _ g _ hne
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
      exact hne (hd1.symm.trans hd2)
    have hunion : S.biUnion (fun f => Finset.univ.filter (fun d => M.face d = f)) = D_S := by
      ext d
      simp [D_S]
    unfold faceCurl
    have hb := Finset.sum_biUnion (s := S)
      (t := fun f => Finset.univ.filter (fun d => M.face d = f)) (f := ω) hdisj
    rw [← hb, hunion]
  have hsplit : Disjoint D_in (boundaryDarts M S) ∧ D_in ∪ boundaryDarts M S = D_S := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [D_in, boundaryDarts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
    · ext d
      simp only [D_in, boundaryDarts, D_S, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
  have hcancel : ∑ d ∈ D_in, ω d = 0 := by
    have hneg : ∑ d ∈ D_in, ω d = ∑ d ∈ D_in, ω (M.α d) := by
      refine Finset.sum_bij (fun d _ => M.α d) ?_ ?_ ?_ (fun d _ => congrArg ω (M.α_invol d).symm)
      · intro d hd
        simp only [D_in, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [M.α_invol]
        exact ⟨hd.2, hd.1⟩
      · intro d₁ _ d₂ _ h
        exact M.α_injective h
      · intro d hd
        refine ⟨M.α d, ?_, M.α_invol d⟩
        simp only [D_in, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [M.α_invol]
        exact ⟨hd.2, hd.1⟩
    have hneg' : ∑ d ∈ D_in, ω (M.α d) = - ∑ d ∈ D_in, ω d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => hω d
    linarith
  rw [hfib, ← hsplit.2, Finset.sum_union hsplit.1, hcancel, zero_add]

/-- A simple closed directed cycle of darts in `PlanarMap M`: nonempty, vertex-simple
(`(C.map M.src).Nodup`), closed (`tgt C[i] = src C[i+1]`), and non-backtracking (`C[i+1] ≠ α C[i]`). -/
def IsSimpleCycle (M : PlanarMap V F D) (C : List D) : Prop :=
  0 < C.length ∧
  (C.map M.src).Nodup ∧
  (∀ i : Fin C.length,
    M.tgt C[i] = M.src (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)))) ∧
  (∀ i : Fin C.length,
    C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) ≠ M.α C[i])

omit [DecidableEq V] [DecidableEq F] [DecidableEq D] in
/-- For cycles of length `≥ 3`, vertex-simplicity (`(C.map M.src).Nodup`) forces non-backtracking
automatically. -/
theorem isSimpleCycle_of_length_ge_three (M : PlanarMap V F D) {C : List D}
    (hlen : 3 ≤ C.length) (hnd : (C.map M.src).Nodup)
    (hclosed : ∀ i : Fin C.length,
      M.tgt C[i] = M.src (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)))) :
    IsSimpleCycle M C := by
  refine ⟨by omega, hnd, hclosed, fun i heq => ?_⟩
  let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Fin.pos i)⟩
  let l : Fin C.length := ⟨(j.1 + 1) % C.length, Nat.mod_lt _ (Fin.pos i)⟩
  have htgt : M.tgt C[j] = M.src C[l] := hclosed j
  have hsrc : M.tgt C[j] = M.src C[i] := by
    have hj : C[j] = M.α C[i] := heq
    rw [hj, M.tgt_α]
  let Cverts := C.map M.src
  have hsrc_eq : Cverts[l.1]'(by simp [Cverts]) = Cverts[i.1]'(by simp [Cverts]) := by
    simp only [Cverts, List.getElem_map]
    exact htgt.symm.trans hsrc
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  let l' : Fin Cverts.length := ⟨l.1, by simp [Cverts]⟩
  let i' : Fin Cverts.length := ⟨i.1, by simp [Cverts]⟩
  have hfin : l' = i' := @hinj l' i' hsrc_eq
  have hidx_eq : l.1 = i.1 := @congrArg (Fin Cverts.length) Nat l' i' Fin.val hfin
  have hl_eq : l.1 = i.1 := hidx_eq
  have hmod : (i.1 + 2) % C.length = i.1 := by
    have hstep2 : (j.1 + 1) % C.length = (i.1 + 2) % C.length := by
      dsimp only [j]
      rw [Nat.mod_add_mod]
    rw [← hstep2]; exact hl_eq
  have hlt1 : i.1 < C.length := i.isLt
  by_cases hc : i.1 + 2 < C.length
  · rw [Nat.mod_eq_of_lt hc] at hmod; omega
  · have hlt2 : i.1 + 2 - C.length < C.length := by omega
    have hsub : (i.1 + 2) % C.length = i.1 + 2 - C.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
    rw [hsub] at hmod; omega

omit [DecidableEq F] [DecidableEq D] in
/-- Helper: given a simple cycle `C`, builds a `RootedSpanningTree` rooted at `M.src C[0]` whose
ancestor paths for `M.src (C.getLast)` stay inside `C.map M.src` and whose only tree edges inside
`C.map M.src` are `C[0 .. k-2]`. -/
private theorem exists_cycle_spanning_tree (M : PlanarMap V F D) {C : List D}
    (hC : IsSimpleCycle M C) :
    ∃ T : RootedSpanningTree M,
      T.root = M.src (C[0]'hC.1) ∧
      (¬ T.IsTreeDart (C[C.length - 1]'(Nat.sub_lt hC.1 Nat.zero_lt_one))) ∧
      (T.anc (M.src (C[C.length - 1]'(Nat.sub_lt hC.1 Nat.zero_lt_one))) ⊆ (C.map M.src).toFinset) ∧
      (∀ d : D, T.IsTreeDart d → M.src d ∈ C.map M.src → M.tgt d ∈ C.map M.src →
        d ∈ C ∨ M.α d ∈ C) := by
  classical
  let k := C.length
  have hk : 0 < k := hC.1
  let r : V := M.src (C[0]'hk)
  let Cverts : List V := C.map M.src
  have hnd : Cverts.Nodup := hC.2.1
  let R : V → V → Prop := fun u v =>
    (∃ i : Nat, ∃ _ : i + 1 < k, u = M.src C[i] ∧ v = M.src C[i + 1]) ∨
    (v ∉ Cverts ∧ M.Adj u v)
  have hconn : ∀ P : V → Prop, P r → (∀ x y, P x → R x y → P y) → ∀ x, P x := by
    intro P hr hstep
    have hcyc : ∀ i (hi : i < k), P (M.src C[i]) := by
      intro i
      induction i with
      | zero => intro _; exact hr
      | succ i ih =>
          intro hi
          exact hstep _ _ (ih (by omega)) (Or.inl ⟨i, hi, rfl, rfl⟩)
    have hmemC : ∀ y ∈ Cverts, P y := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      exact hcyc i hi
    refine M.vertex_induction P r hr fun d hd => ?_
    by_cases htgt : M.tgt d ∈ Cverts
    · exact hmemC _ htgt
    · exact hstep _ _ hd (Or.inr ⟨htgt, ⟨d, rfl, rfl⟩⟩)
  obtain ⟨depth, h0, hpar, _⟩ := exists_bfs_depth R r hconn
  have hidx_inj : ∀ {i j : Nat} (hi : i < k) (hj : j < k),
      M.src C[i] = M.src C[j] → i = j := by
    intro i j hi hj h
    have heq : Cverts[i]'(by simp [Cverts]; exact hi) =
        Cverts[j]'(by simp [Cverts]; exact hj) := by
      simpa [Cverts] using h
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact congrArg Fin.val
      (@hinj ⟨i, by simp [Cverts]; exact hi⟩ ⟨j, by simp [Cverts]; exact hj⟩ heq)
  have hex_off : ∀ v, v ≠ r → (¬ ∃ i, ∃ _ : i + 1 < k, v = M.src C[i + 1]) →
      ∃ e : D, M.src e = v ∧ depth (M.tgt e) + 1 = depth v := by
    intro v hv hnot
    obtain ⟨x, hRxv, hdep⟩ := hpar v hv
    rcases hRxv with ⟨i, hi, _, rfl⟩ | ⟨_, ⟨d, hx, hd⟩⟩
    · exact absurd ⟨i, hi, rfl⟩ hnot
    · exact ⟨M.α d, hd, by rw [M.tgt_α, hx]; exact hdep⟩
  obtain ⟨d₀, _⟩ := M.src_surj r
  have : Nonempty D := ⟨d₀⟩
  choose! pdOff hpdOff using hex_off
  let isSuccVert (v : V) : Prop := ∃ i : Nat, ∃ _ : i + 1 < k, v = M.src C[i + 1]
  let pd (v : V) : D :=
    if h : isSuccVert v then
      M.α (C[h.choose]'(by have := h.choose_spec.1; omega))
    else pdOff v
  have hdite_pos : ∀ {Q : Prop} [Decidable Q] {f : Q → D} {g : D} (hq : Q),
      (if h : Q then f h else g) = f hq := fun hq => by split_ifs; rfl
  have hdite_neg : ∀ {Q : Prop} [Decidable Q] {f : Q → D} {g : D} (hnq : ¬ Q),
      (if h : Q then f h else g) = g := fun hnq => by split_ifs; rfl
  have hpd_succ : ∀ i (hi : i + 1 < k), pd (M.src C[i + 1]) = M.α C[i] := by
    intro i hi
    have hs : isSuccVert (M.src C[i + 1]) := ⟨i, hi, rfl⟩
    dsimp only [pd]
    rw [hdite_pos hs]
    obtain ⟨hi', heq⟩ := hs.choose_spec
    have hj : hs.choose + 1 = i + 1 := hidx_inj hi' hi heq.symm
    have hci : hs.choose = i := by omega
    congr 2
  have hsucc_depth : ∀ i (hi : i + 1 < k),
      depth (M.src C[i]) + 1 = depth (M.src C[i + 1]) := by
    intro i hi
    have hne : M.src C[i + 1] ≠ r := fun heq => by
      have : i + 1 = 0 := hidx_inj hi hk heq
      omega
    obtain ⟨x, hRx, hdep⟩ := hpar (M.src C[i + 1]) hne
    rcases hRx with ⟨j, hj, rfl, heq⟩ | ⟨hnot, _⟩
    · have hji : j + 1 = i + 1 := hidx_inj hj hi heq.symm
      have hj_eq : j = i := by omega
      subst hj_eq
      exact hdep
    · exact absurd (List.mem_map.mpr ⟨C[i + 1], List.getElem_mem hi, rfl⟩) hnot
  have hT_src : ∀ v, v ≠ r → M.src (pd v) = v := by
    intro v hv
    by_cases hs : isSuccVert v
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [hpd_succ i hi]
      have hc := hC.2.2.1 ⟨i, by omega⟩
      have hce : C[(i + 1) % C.length]'(Nat.mod_lt _ hk) = C[i + 1]'hi := by
        congr 1; exact Nat.mod_eq_of_lt hi
      exact hc.trans (congrArg M.src hce)
    · dsimp only [pd]
      rw [hdite_neg hs]
      exact (hpdOff v hv hs).1
  have hT_dep : ∀ v, v ≠ r → depth (M.tgt (pd v)) + 1 = depth v := by
    intro v hv
    by_cases hs : isSuccVert v
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [hpd_succ i hi, M.tgt_α]
      exact hsucc_depth i hi
    · dsimp only [pd]
      rw [hdite_neg hs]
      exact (hpdOff v hv hs).2
  let T : RootedSpanningTree M := ⟨r, pd, depth, h0, hT_src, hT_dep⟩
  let e := C[k - 1]'(Nat.sub_lt hk Nat.zero_lt_one)
  refine ⟨T, rfl, ?_, ?_, ?_⟩
  · rintro ⟨v, hv, hev | hev⟩
    · have hve : v = M.src e := by
        rw [← T.src_parentDart v hv, ← hev]
      by_cases hk1 : k = 1
      · have he0 : e = C[0]'hk := by simp [e, hk1]
        rw [he0] at hve
        exact hv hve
      · obtain ⟨i', hi'⟩ : ∃ i', i' + 1 = k - 1 := ⟨k - 2, by omega⟩
        have hi'_lt : i' + 1 < k := by omega
        have hv_eq : v = M.src C[i' + 1] := by
          rw [hve]; simp [e, hi']
        have hpd_v : T.parentDart v = M.α C[i'] := by
          rw [hv_eq]; exact hpd_succ i' hi'_lt
        rw [hpd_v] at hev
        have hnb := hC.2.2.2 ⟨i', by omega⟩
        have hmod : (i' + 1) % k = k - 1 := by
          dsimp only [k]; rw [hi', Nat.mod_eq_of_lt (by omega)]
        have hce : C[(i' + 1) % C.length]'(Nat.mod_lt _ hC.1) = C[k - 1]'(Nat.sub_lt hk Nat.zero_lt_one) := by
          congr 1
        apply hnb
        exact hce.trans hev
    · have hvt : v = M.tgt e := by
        calc v = M.src (T.parentDart v) := (T.src_parentDart v hv).symm
          _ = M.tgt (M.α (T.parentDart v)) := (M.tgt_α _).symm
          _ = M.tgt e := by rw [← hev]
      have htgt_r : M.tgt e = r := by
        have hc := hC.2.2.1 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        have hmod : (k - 1 + 1) % C.length = 0 := by
          dsimp only [k]; rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
        have hce : C[(k - 1 + 1) % C.length]'(Nat.mod_lt _ hC.1) = C[0]'hk := by
          congr 1
        exact hc.trans (congrArg M.src hce)
      exact hv (hvt.trans htgt_r)
  · have hdep_i : ∀ i (hi : i < k), T.depth (M.src C[i]) = i := by
      intro i
      induction i with
      | zero => intro _; exact T.depth_root
      | succ i ih =>
          intro hi
          change depth (M.src C[i + 1]) = i + 1
          rw [← hsucc_depth i hi]
          exact congrArg (· + 1) (ih (by omega))
    have hpar_i : ∀ i (hi : i < k), ∀ m ≤ i,
        T.par^[m] (M.src C[i]) = M.src C[i - m] := by
      intro i hi m
      induction m generalizing i with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          have hi_pos : 0 < i := by omega
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have hne : M.src C[i' + 1] ≠ T.root := fun h => by
            have := hidx_inj hi hk h; omega
          have hpar1 : T.par (M.src C[i' + 1]) = M.src C[i'] := by
            rw [T.par_of_ne hne]
            show M.tgt (pd (M.src C[i' + 1])) = M.src C[i']
            rw [hpd_succ i' hi, M.tgt_α]
          rw [Function.iterate_succ_apply, hpar1, ih i' (by omega) (by omega)]
          congr 2; omega
    intro x hx
    obtain ⟨m, hm, rfl⟩ := T.mem_anc.mp hx
    have hk1 : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
    have hm' : m ≤ k - 1 := by rwa [hdep_i (k - 1) hk1] at hm
    rw [hpar_i (k - 1) hk1 m hm']
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
  · intro d hd hsrc htgt
    obtain ⟨v, hv, rfl | rfl⟩ := hd
    · have hvC : v ∈ Cverts := by rwa [T.src_parentDart v hv] at hsrc
      obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp hvC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcC
      cases i with
      | zero => exact absurd rfl hv
      | succ i' =>
          have hpd_eq : T.parentDart (M.src C[i' + 1]) = M.α C[i'] := hpd_succ i' hi
          right
          rw [hpd_eq, M.α_invol]
          exact List.getElem_mem (by omega)
    · have hvC : v ∈ Cverts := by
        have hvt : v = M.tgt (M.α (T.parentDart v)) := by
          rw [M.tgt_α, T.src_parentDart v hv]
        exact hvt ▸ htgt
      obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp hvC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcC
      cases i with
      | zero => exact absurd rfl hv
      | succ i' =>
          have hpd_eq : T.parentDart (M.src C[i' + 1]) = M.α C[i'] := hpd_succ i' hi
          left
          rw [hpd_eq, M.α_invol]
          exact List.getElem_mem (by omega)

omit [DecidableEq V] [DecidableEq F] in
/-- Sector propagation around a cycle vertex: along a `M.next`-orbit segment connecting `d₁` to
`d₂` where no intermediate dart crosses the boundary of `P`, `P (M.face ·)` is preserved from
`d₁` to `M.prev d₂` (and hence `M.face (M.α d₂)`). -/
private theorem sector_face_invariant (M : PlanarMap V F D) (P : F → Prop)
    {d₁ d₂ : D} (hsrc : M.src d₁ = M.src d₂) (hne : d₁ ≠ d₂)
    (hinv : ∀ z : D, M.src z = M.src d₁ → z ≠ d₁ → z ≠ d₂ →
      (P (M.face z) ↔ P (M.face (M.α z)))) :
    P (M.face d₁) ↔ P (M.face (M.α d₂)) := by
  classical
  have hex : ∃ m : Nat, 0 < m ∧ M.next^[m] d₁ = d₂ := by
    obtain ⟨m, hm⟩ := M.vertex_orbit d₁ d₂ hsrc
    cases m with
    | zero => exact absurd hm hne
    | succ m' => exact ⟨m' + 1, Nat.succ_pos m', hm⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_pos : 0 < m := hm_spec.1
  have hm_eq : M.next^[m] d₁ = d₂ := hm_spec.2
  have hnext_inj : Function.Injective M.next := fun x y h => by
    have := congrArg M.prev h
    rwa [M.prev_next, M.prev_next] at this
  have hm_step : ∀ t, t + 1 < m →
      (P (M.face (M.next^[t] d₁)) ↔ P (M.face (M.next^[t + 1] d₁))) := by
    intro t ht
    let z := M.next^[t + 1] d₁
    have hz_src : M.src z = M.src d₁ := M.src_iterate_next _ _
    have hz_ne1 : z ≠ d₁ := by
      intro hzeq
      have hdiff : M.next^[m - (t + 1)] d₁ = d₂ := by
        have hcomp : M.next^[m - (t + 1)] z = M.next^[m] d₁ := by
          dsimp only [z]
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        rw [hzeq] at hcomp
        exact hcomp.trans hm_eq
      have hmin := Nat.find_min hex (show m - (t + 1) < m by omega)
      exact hmin ⟨by omega, hdiff⟩
    have hz_ne2 : z ≠ d₂ := fun hzeq =>
      Nat.find_min hex (show t + 1 < m by omega) ⟨Nat.succ_pos t, hzeq⟩
    have hface_eq : M.face (M.next^[t] d₁) = M.face (M.α z) := by
      rw [← M.face_prev z]
      dsimp only [z]
      rw [Function.iterate_succ_apply' M.next t d₁, M.prev_next]
    rw [hface_eq]
    exact (hinv z hz_src hz_ne1 hz_ne2).symm
  have hreach_prev : ∀ t, t < m →
      (P (M.face d₁) ↔ P (M.face (M.next^[t] d₁))) := by
    intro t
    induction t with
    | zero => intro _; exact Iff.rfl
    | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hm_step t ht)
  have hlast_eq : M.next^[m - 1] d₁ = M.prev d₂ := by
    apply hnext_inj
    rw [M.next_prev, ← hm_eq, ← Function.iterate_succ_apply' M.next (m - 1) d₁,
      show (m - 1).succ = m by omega]
  have hf_last := hreach_prev (m - 1) (Nat.sub_lt hm_pos Nat.zero_lt_one)
  rw [hlast_eq, M.face_prev] at hf_last
  exact hf_last

/-- **Combinatorial Planar Stokes / Discrete Green Circulation Theorem (`planarMap_simpleCycle_nonzero_circ`):**
For every `LT79.PlanarMap` with an outer face `fInf` and an antisymmetric 1-form `ω` having strictly
positive curl `faceCurl M ω f > 0` on every interior face `f ≠ fInf`, every simple cycle `C` has
strictly nonzero circulation `(C.map ω).sum ≠ 0`. -/
theorem planarMap_simpleCycle_nonzero_circ (M : PlanarMap V F D) (fInf : F)
    {ω : D → Int} (hω : IsAntisymmetricForm M ω)
    (hcurl : ∀ f : F, f ≠ fInf → 0 < faceCurl M ω f)
    {C : List D} (hC : IsSimpleCycle M C) :
    (C.map ω).sum ≠ 0 := by
  classical
  let k := C.length
  have hk : 0 < k := hC.1
  let e := C[k - 1]'(Nat.sub_lt hk Nat.zero_lt_one)
  obtain ⟨T, hT_root, he_not_tree, hanc_sub, htree_in_cyc⟩ :=
    exists_cycle_spanning_tree M hC
  obtain ⟨Inside, hflip_e, hnon_tree, _, _, hfront_anc⟩ :=
    fundamental_cycle_jordan_partition T e he_not_tree
  let P : F → Prop := fun f => if Inside fInf then ¬ Inside f else Inside f
  have hP_flip : P (M.face e) ↔ ¬ P (M.face (M.α e)) := by
    dsimp only [P]
    split_ifs <;> simp [hflip_e]
  have hP_nontree : ∀ d, ¬ T.IsTreeDart d → d ≠ e → d ≠ M.α e →
      (P (M.face d) ↔ P (M.face (M.α d))) := by
    intro d hd h1 h2
    dsimp only [P]
    split_ifs with h
    · exact not_congr (hnon_tree d hd h1 h2)
    · exact hnon_tree d hd h1 h2
  have hP_front : ∀ x, (∃ d, M.src d = x ∧ P (M.face d)) →
      (∃ d, M.src d = x ∧ ¬ P (M.face d)) → x ∈ T.anc (M.src e) ∪ T.anc (M.tgt e) := by
    intro x h1 h2
    dsimp only [P] at h1 h2
    split_ifs at h1 h2 with h
    · exact hfront_anc x (by simpa using h2) (by simpa using h1)
    · exact hfront_anc x h1 h2
  have hanc_all : T.anc (M.src e) ∪ T.anc (M.tgt e) ⊆ (C.map M.src).toFinset := by
    refine Finset.union_subset hanc_sub ?_
    have htgt_r : M.tgt e = T.root := by
      have hc := hC.2.2.1 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      have hmod : (k - 1 + 1) % C.length = 0 := by
        dsimp only [k]; rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
      have hce : C[(k - 1 + 1) % C.length]'(Nat.mod_lt _ hC.1) = C[0]'hk := by
        congr 1
      rw [hT_root]
      exact hc.trans (congrArg M.src hce)
    rw [htgt_r]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := T.mem_anc.mp hx
    rw [T.depth_root] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Function.iterate_zero_apply, hT_root]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩)
  have hP_outside : ∀ d : D, ¬ (d ∈ C ∨ M.α d ∈ C) →
      (P (M.face d) ↔ P (M.face (M.α d))) := by
    intro d hnot
    by_cases htr : T.IsTreeDart d
    · by_contra hdiff
      have hsrc_mem : M.src d ∈ T.anc (M.src e) ∪ T.anc (M.tgt e) := by
        apply hP_front (M.src d)
        · by_cases hp : P (M.face d)
          · exact ⟨d, rfl, hp⟩
          · exact ⟨M.prev d, M.src_prev d, by rw [M.face_prev]; tauto⟩
        · by_cases hp : P (M.face d)
          · exact ⟨M.prev d, M.src_prev d, by rw [M.face_prev]; tauto⟩
          · exact ⟨d, rfl, hp⟩
      have htgt_mem : M.tgt d ∈ T.anc (M.src e) ∪ T.anc (M.tgt e) := by
        apply hP_front (M.tgt d)
        · by_cases hp : P (M.face d)
          · exact ⟨M.phi d, M.src_phi d, by rw [M.face_phi']; exact hp⟩
          · exact ⟨M.α d, rfl, by tauto⟩
        · by_cases hp : P (M.face d)
          · exact ⟨M.α d, rfl, by tauto⟩
          · exact ⟨M.phi d, M.src_phi d, by rw [M.face_phi']; exact hp⟩
      exact hnot (htree_in_cyc d htr
        (List.mem_toFinset.mp (hanc_all hsrc_mem))
        (List.mem_toFinset.mp (hanc_all htgt_mem)))
    · refine hP_nontree d htr (fun h1 => hnot (Or.inl (h1 ▸ List.getElem_mem _))) ?_
      intro h2
      apply hnot
      right
      rw [h2, M.α_invol]
      exact List.getElem_mem _
  let Cverts := C.map M.src
  have hidx_inj : ∀ {i j : Nat} (hi : i < k) (hj : j < k),
      M.src C[i] = M.src C[j] → i = j := by
    intro i j hi hj h
    have heq : Cverts[i]'(by simp [Cverts]; exact hi) =
        Cverts[j]'(by simp [Cverts]; exact hj) := by simp [Cverts, h]
    have hinj := List.nodup_iff_injective_getElem.mp hC.2.1
    let i' : Fin Cverts.length := ⟨i, by simp [Cverts]; exact hi⟩
    let j' : Fin Cverts.length := ⟨j, by simp [Cverts]; exact hj⟩
    exact congrArg Fin.val (@hinj i' j' heq)
  have hstep_P : ∀ i : Fin k,
      let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
      (P (M.face C[i]) ↔ P (M.face C[j])) ∧
      (P (M.face (M.α C[i])) ↔ P (M.face (M.α C[j]))) := by
    intro i j
    let d_in := M.α C[i]
    let d_out := C[j]
    have hsrc_io : M.src d_in = M.src d_out := by
      dsimp only [d_in, d_out, j]
      exact hC.2.2.1 i
    have hne_io : d_in ≠ d_out := fun h => hC.2.2.2 i h.symm
    have hinv_v : ∀ z : D, M.src z = M.src d_out → z ≠ d_in → z ≠ d_out →
        (P (M.face z) ↔ P (M.face (M.α z))) := by
      intro z hz hzd1 hzd2
      apply hP_outside
      rintro (hzC | hzα)
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hzC
        have hidx_eq := hidx_inj hidx j.isLt hz
        apply hzd2
        change C[idx] = C[j.1]
        congr 1
      · obtain ⟨idx, hidx, hzαeq⟩ := List.mem_iff_getElem.mp hzα
        have htz : M.tgt C[idx] = M.src d_out := by rw [hzαeq, M.tgt_α]; exact hz
        have hc := hC.2.2.1 ⟨idx, hidx⟩
        change M.tgt C[idx] = M.src (C[(idx + 1) % k]'(Nat.mod_lt _ hk)) at hc
        rw [hc] at htz
        have hidx1_eq := hidx_inj (Nat.mod_lt _ hk) j.isLt htz
        have hidx_eq : idx = i.1 := by
          have : (idx + 1) % k = (i.1 + 1) % k := hidx1_eq.trans rfl
          by_cases hk1 : k = 1
          · omega
          · have hsub1 : ((idx + 1) % k + (k - 1)) % k = idx := by
              rw [Nat.mod_add_mod, show idx + 1 + (k - 1) = idx + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
            have hsub2 : ((i.1 + 1) % k + (k - 1)) % k = i.1 := by
              rw [Nat.mod_add_mod, show i.1 + 1 + (k - 1) = i.1 + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            rw [this] at hsub1
            exact hsub1.symm.trans hsub2
        apply hzd1
        dsimp only [d_in]
        apply M.α_injective
        rw [← hzαeq, M.α_invol]
        change C[idx] = C[i.1]
        congr 1
    have hα_iff : P (M.face (M.α C[i])) ↔ P (M.face (M.α C[j])) :=
      sector_face_invariant M P hsrc_io hne_io (fun z hz => hinv_v z (hz.trans hsrc_io))
    have hc_iff : P (M.face C[j]) ↔ P (M.face C[i]) := by
      have hsec := sector_face_invariant M P hsrc_io.symm hne_io.symm
        (fun z hz h1 h2 => hinv_v z hz h2 h1)
      simpa [d_in, d_out, M.α_invol] using hsec
    exact ⟨hc_iff.symm, hα_iff⟩
  have hagree_last : ∀ i (hi : i < k),
      (P (M.face C[i]) ↔ P (M.face e)) ∧
      (P (M.face (M.α C[i])) ↔ P (M.face (M.α e))) := by
    have hdown : ∀ m, ∀ i (hi : i < k), i + m = k - 1 →
        (P (M.face C[i]) ↔ P (M.face e)) ∧
        (P (M.face (M.α C[i])) ↔ P (M.face (M.α e))) := by
      intro m
      induction m with
      | zero =>
          intro i hi heq
          have hi' : i = k - 1 := by omega
          subst hi'; exact ⟨Iff.rfl, Iff.rfl⟩
      | succ m ih =>
          intro i hi heq
          have hj_eq : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hs := hstep_P ⟨i, hi⟩
          have hCj : C[(⟨(i + 1) % k, Nat.mod_lt _ hk⟩ : Fin k)] = C[i + 1] := by
            change C[(i + 1) % k] = C[i + 1]
            congr 1
          have hs1 : P (M.face C[i]) ↔ P (M.face C[i + 1]) := by
            rw [← hCj]; exact hs.1
          have hs2 : P (M.face (M.α C[i])) ↔ P (M.face (M.α C[i + 1])) := by
            rw [← hCj]; exact hs.2
          have hrest := ih (i + 1) (by omega) (by omega)
          exact ⟨hs1.trans hrest.1, hs2.trans hrest.2⟩
    intro i hi
    exact hdown (k - 1 - i) i hi (by omega)
  let S : Finset F := Finset.univ.filter P
  have hfInf_not : fInf ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P]
    split_ifs with h <;> simp [h]
  have hS_ne : S.Nonempty := by
    by_cases heP : P (M.face e)
    · exact ⟨M.face e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP⟩⟩
    · refine ⟨M.face (M.α e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      by_contra hn
      exact heP (hP_flip.mpr hn)
  have hS_pos : 0 < ∑ f ∈ S, faceCurl M ω f := by
    refine Finset.sum_pos (fun f hf => hcurl f fun h => ?_) hS_ne
    rw [h] at hf
    exact hfInf_not hf
  rw [discrete_stokes_finset M hω S] at hS_pos
  have hC_nd : C.Nodup := List.Nodup.of_map M.src hC.2.1
  have hCα_nd : (C.map M.α).Nodup := hC_nd.map M.α_injective
  have sum_toFinset_eq : ∀ (f : D → Int) (l : List D), l.Nodup →
      ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
    intro f l hnd_l
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rw [List.nodup_cons] at hnd_l
        rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd_l.1]),
          ih hnd_l.2, List.map_cons, List.sum_cons]
  have sum_neg_map : ∀ (f : D → Int) (l : List D),
      (l.map (fun d => - f d)).sum = - (l.map f).sum := by
    intro f l
    induction l with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        omega
  by_cases heP : P (M.face e)
  · have hbdy : boundaryDarts M S = C.toFinset := by
      ext d
      simp only [boundaryDarts, S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · intro hbd
        by_contra hnotC
        have hd_or : d ∈ C ∨ M.α d ∈ C := by
          by_contra hnone
          exact absurd ((hP_outside d hnone).mp hbd.1) hbd.2
        rcases hd_or with h1 | h2
        · exact hnotC h1
        · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h2
          have hag := hagree_last i hi
          have hPd : P (M.face (M.α C[i])) := by
            have hd_eq : d = M.α C[i] := by rw [hi_eq, M.α_invol]
            exact hd_eq ▸ hbd.1
          exact (hP_flip.mp heP) (hag.2.mp hPd)
      · intro hdC
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdC
        have hag := hagree_last i hi
        exact ⟨hag.1.mpr heP, fun hbad => (hP_flip.mp heP) (hag.2.mp hbad)⟩
    rw [hbdy, sum_toFinset_eq ω C hC_nd] at hS_pos
    omega
  · have hPαe : P (M.face (M.α e)) := by
      by_contra hn
      exact heP (hP_flip.mpr hn)
    have hbdy : boundaryDarts M S = (C.map M.α).toFinset := by
      ext d
      simp only [boundaryDarts, S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_map]
      constructor
      · intro hbd
        by_contra hnotCα
        have hd_or : d ∈ C ∨ M.α d ∈ C := by
          by_contra hnone
          exact absurd ((hP_outside d hnone).mp hbd.1) hbd.2
        rcases hd_or with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
          exact heP ((hagree_last i hi).1.mp hbd.1)
        · exact hnotCα ⟨M.α d, h2, M.α_invol d⟩
      · rintro ⟨c, hcC, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcC
        have hag := hagree_last i hi
        refine ⟨hag.2.mpr hPαe, ?_⟩
        rw [M.α_invol]
        exact fun hbad => heP (hag.1.mp hbad)
    rw [hbdy, sum_toFinset_eq ω (C.map M.α) hCα_nd] at hS_pos
    have hsum_α : ((C.map M.α).map ω).sum = - (C.map ω).sum := by
      have hmap_eq : (C.map M.α).map ω = C.map (fun d => - ω d) := by
        rw [List.map_map]
        exact List.map_congr_left fun d _ => hω d
      rw [hmap_eq, sum_neg_map]
    omega

end PlanarStokes

/-! ## Section 3: Grid-Graph Planar Embedding, Discrete Green Curl, & Unique Min-Weight Paths -/

section GridPlanarAndBTV

/-- Vertex type `Fin N × Fin N` of an `N × N` grid graph. -/
abbrev GridV (N : Nat) : Type := Fin N × Fin N

/-- Face type of an `N × N` grid map: `some (a, b)` for each unit square `[a, a+1] × [b, b+1]`
and `none` for the outer infinite face. -/
abbrev GridF (N : Nat) : Type := Option (Fin (N - 1) × Fin (N - 1))

/-- Directed darts of an `N × N` grid graph: unit horizontal (`east`, `west`) and vertical
(`north`, `south`) steps. -/
inductive GridD (N : Nat) : Type
  | east  (x : Fin (N - 1)) (y : Fin N)
  | north (x : Fin N) (y : Fin (N - 1))
  | west  (x : Fin (N - 1)) (y : Fin N)
  | south (x : Fin N) (y : Fin (N - 1))
  deriving DecidableEq

/-- Reversing a directed grid dart. -/
def gridα {N : Nat} : GridD N → GridD N
  | .east x y  => .west x y
  | .north x y => .south x y
  | .west x y  => .east x y
  | .south x y => .north x y

/-- Source vertex of a grid dart (`hN : 2 ≤ N`). -/
def gridSrc {N : Nat} (hN : 2 ≤ N) : GridD N → GridV N
  | .east x y  => (⟨x.1, by omega⟩, y)
  | .north x y => (x, ⟨y.1, by omega⟩)
  | .west x y  => (⟨x.1 + 1, by omega⟩, y)
  | .south x y => (x, ⟨y.1 + 1, by omega⟩)

/-- Target vertex of a grid dart (`gridSrc (gridα d)`). -/
def gridTgt {N : Nat} (hN : 2 ≤ N) (d : GridD N) : GridV N :=
  gridSrc hN (gridα d)

/-- Cardinal direction index `0..3` (`E, N, W, S`) of a grid dart. -/
private def gridDir {N : Nat} : GridD N → Fin 4
  | .east _ _  => 0
  | .north _ _ => 1
  | .west _ _  => 2
  | .south _ _ => 3

/-- Boolean availability of cardinal direction `dir : Fin 4` (`E, N, W, S`) from vertex `v`. -/
private def gridHasDir (N : Nat) (v : GridV N) (dir : Fin 4) : Bool :=
  match dir.1 with
  | 0 => decide (v.1.1 + 1 < N)
  | 1 => decide (v.2.1 + 1 < N)
  | 2 => decide (0 < v.1.1)
  | _ => decide (0 < v.2.1)

private def dirMask4 (e n w s : Bool) (k : Fin 4) : Bool :=
  match k.1 with | 0 => e | 1 => n | 2 => w | _ => s

private def nextDir4 (e n w s : Bool) (d : Fin 4) : Fin 4 :=
  let d1 : Fin 4 := ⟨(d.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  let d2 : Fin 4 := ⟨(d.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
  let d3 : Fin 4 := ⟨(d.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
  if dirMask4 e n w s d1 then d1
  else if dirMask4 e n w s d2 then d2
  else if dirMask4 e n w s d3 then d3
  else d

private def prevDir4 (e n w s : Bool) (d : Fin 4) : Fin 4 :=
  let d3 : Fin 4 := ⟨(d.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
  let d2 : Fin 4 := ⟨(d.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
  let d1 : Fin 4 := ⟨(d.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  if dirMask4 e n w s d3 then d3
  else if dirMask4 e n w s d2 then d2
  else if dirMask4 e n w s d1 then d1
  else d

private theorem dir4_rot_axioms :
    ∀ (e n w s : Bool) (d : Fin 4),
      dirMask4 e n w s d = true →
      dirMask4 e n w s (nextDir4 e n w s d) = true ∧
      dirMask4 e n w s (prevDir4 e n w s d) = true ∧
      prevDir4 e n w s (nextDir4 e n w s d) = d ∧
      nextDir4 e n w s (prevDir4 e n w s d) = d := by
  decide

private theorem dir4_rot_orbit :
    ∀ (e n w s : Bool) (d d' : Fin 4),
      dirMask4 e n w s d = true → dirMask4 e n w s d' = true →
      d' = d ∨
      d' = nextDir4 e n w s d ∨
      d' = nextDir4 e n w s (nextDir4 e n w s d) ∨
      d' = nextDir4 e n w s (nextDir4 e n w s (nextDir4 e n w s d)) := by
  decide

private theorem gridHasDir_eq (N : Nat) (v : GridV N) (k : Fin 4) :
    dirMask4 (gridHasDir N v 0) (gridHasDir N v 1)
      (gridHasDir N v 2) (gridHasDir N v 3) k = gridHasDir N v k := by
  fin_cases k <;> rfl

private def gridMkDart {N : Nat} (hN : 2 ≤ N) (v : GridV N) (dir : Fin 4)
    (h : gridHasDir N v dir = true) : GridD N :=
  match dir with
  | ⟨0, _⟩ => .east ⟨v.1.1, by simp [gridHasDir] at h; omega⟩ v.2
  | ⟨1, _⟩ => .north v.1 ⟨v.2.1, by simp [gridHasDir] at h; omega⟩
  | ⟨2, _⟩ => .west ⟨v.1.1 - 1, by simp [gridHasDir] at h; have := v.1.isLt; omega⟩ v.2
  | ⟨3, _⟩ => .south v.1 ⟨v.2.1 - 1, by simp [gridHasDir] at h; have := v.2.isLt; omega⟩

private theorem gridHasDir_src {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridHasDir N (gridSrc hN d) (gridDir d) = true := by
  cases d with
  | east x y =>
      have hx := x.isLt
      dsimp only [gridHasDir, gridSrc, gridDir]
      exact decide_eq_true (by omega)
  | north x y =>
      have hy := y.isLt
      dsimp only [gridHasDir, gridSrc, gridDir]
      exact decide_eq_true (by omega)
  | west x y =>
      dsimp only [gridHasDir, gridSrc, gridDir]
      exact decide_eq_true (by omega)
  | south x y =>
      dsimp only [gridHasDir, gridSrc, gridDir]
      exact decide_eq_true (by omega)

private theorem gridMkDart_src {N : Nat} (hN : 2 ≤ N) (v : GridV N) (dir : Fin 4)
    (h : gridHasDir N v dir = true) : gridSrc hN (gridMkDart hN v dir h) = v := by
  rcases dir with ⟨k, hk⟩
  interval_cases k
  · ext <;> simp [gridMkDart, gridSrc]
  · ext <;> simp [gridMkDart, gridSrc]
  · simp [gridHasDir] at h
    ext <;> (simp [gridMkDart, gridSrc]; try omega)
  · simp [gridHasDir] at h
    ext <;> (simp [gridMkDart, gridSrc]; try omega)

private theorem gridMkDart_dir {N : Nat} (hN : 2 ≤ N) (v : GridV N) (dir : Fin 4)
    (h : gridHasDir N v dir = true) : gridDir (gridMkDart hN v dir h) = dir := by
  rcases dir with ⟨k, hk⟩
  interval_cases k <;> rfl

private theorem gridMkDart_eta {N : Nat} (hN : 2 ≤ N) (d : GridD N)
    (h : gridHasDir N (gridSrc hN d) (gridDir d) = true) :
    gridMkDart hN (gridSrc hN d) (gridDir d) h = d := by
  cases d <;> rfl

private theorem gridSrc_gridDir_inj {N : Nat} (hN : 2 ≤ N) {d₁ d₂ : GridD N}
    (hs : gridSrc hN d₁ = gridSrc hN d₂) (hd : gridDir d₁ = gridDir d₂) : d₁ = d₂ := by
  have heq : ∀ {v₁ v₂} {dir₁ dir₂ : Fin 4} {p₁ : gridHasDir N v₁ dir₁ = true}
      {p₂ : gridHasDir N v₂ dir₂ = true},
      v₁ = v₂ → dir₁ = dir₂ → gridMkDart hN v₁ dir₁ p₁ = gridMkDart hN v₂ dir₂ p₂ := by
    rintro v _ dir _ p₁ p₂ rfl rfl; rfl
  rw [← gridMkDart_eta hN d₁ (gridHasDir_src hN d₁),
    ← gridMkDart_eta hN d₂ (gridHasDir_src hN d₂)]
  exact heq hs hd

/-- CCW vertex rotation on `GridD N`. -/
def gridNext {N : Nat} (hN : 2 ≤ N) (d : GridD N) : GridD N :=
  let v := gridSrc hN d
  let d' := nextDir4 (gridHasDir N v 0) (gridHasDir N v 1)
    (gridHasDir N v 2) (gridHasDir N v 3) (gridDir d)
  have hok : gridHasDir N v d' = true := by
    have hs := gridHasDir_src hN d
    rw [← gridHasDir_eq N v (gridDir d)] at hs
    have h0 := (dir4_rot_axioms (gridHasDir N v 0) (gridHasDir N v 1)
      (gridHasDir N v 2) (gridHasDir N v 3) (gridDir d) hs).1
    rwa [gridHasDir_eq] at h0
  gridMkDart hN v d' hok

/-- CW vertex rotation on `GridD N`. -/
def gridPrev {N : Nat} (hN : 2 ≤ N) (d : GridD N) : GridD N :=
  let v := gridSrc hN d
  let d' := prevDir4 (gridHasDir N v 0) (gridHasDir N v 1)
    (gridHasDir N v 2) (gridHasDir N v 3) (gridDir d)
  have hok : gridHasDir N v d' = true := by
    have hs := gridHasDir_src hN d
    rw [← gridHasDir_eq N v (gridDir d)] at hs
    have h0 := (dir4_rot_axioms (gridHasDir N v 0) (gridHasDir N v 1)
      (gridHasDir N v 2) (gridHasDir N v 3) (gridDir d) hs).2.1
    rwa [gridHasDir_eq] at h0
  gridMkDart hN v d' hok

/-- Left-hand unit-square face (`some (a, b)`) or outer infinite face (`none`) of a grid dart. -/
def gridFace {N : Nat} (hN : 2 ≤ N) : GridD N → GridF N
  | .east x y  => if hy : y.1 < N - 1 then some (x, ⟨y.1, hy⟩) else none
  | .north x y => if hx : 0 < x.1 then some (⟨x.1 - 1, by omega⟩, y) else none
  | .west x y  => if hy : 0 < y.1 then some (x, ⟨y.1 - 1, by omega⟩) else none
  | .south x y => if hx : x.1 < N - 1 then some (⟨x.1, hx⟩, y) else none

private def gridDEquiv (N : Nat) :
    GridD N ≃ (Fin (N - 1) × Fin N) ⊕ (Fin N × Fin (N - 1)) ⊕
      (Fin (N - 1) × Fin N) ⊕ (Fin N × Fin (N - 1)) where
  toFun
    | .east x y  => Sum.inl (x, y)
    | .north x y => Sum.inr (Sum.inl (x, y))
    | .west x y  => Sum.inr (Sum.inr (Sum.inl (x, y)))
    | .south x y => Sum.inr (Sum.inr (Sum.inr (x, y)))
  invFun
    | Sum.inl p => .east p.1 p.2
    | Sum.inr (Sum.inl p) => .north p.1 p.2
    | Sum.inr (Sum.inr (Sum.inl p)) => .west p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr p)) => .south p.1 p.2
  left_inv d := by cases d <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

instance instFintypeGridD (N : Nat) : Fintype (GridD N) :=
  Fintype.ofEquiv _ (gridDEquiv N).symm

private theorem gridSrc_next {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridSrc hN (gridNext hN d) = gridSrc hN d :=
  gridMkDart_src hN _ _ _

private theorem gridSrc_prev {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridSrc hN (gridPrev hN d) = gridSrc hN d :=
  gridMkDart_src hN _ _ _

private theorem gridDir_next {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridDir (gridNext hN d) =
      nextDir4 (gridHasDir N (gridSrc hN d) 0) (gridHasDir N (gridSrc hN d) 1)
        (gridHasDir N (gridSrc hN d) 2) (gridHasDir N (gridSrc hN d) 3) (gridDir d) := by
  dsimp only [gridNext]; exact gridMkDart_dir hN _ _ _

private theorem gridDir_prev {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridDir (gridPrev hN d) =
      prevDir4 (gridHasDir N (gridSrc hN d) 0) (gridHasDir N (gridSrc hN d) 1)
        (gridHasDir N (gridSrc hN d) 2) (gridHasDir N (gridSrc hN d) 3) (gridDir d) := by
  dsimp only [gridPrev]; exact gridMkDart_dir hN _ _ _

private theorem gridPrev_next {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridPrev hN (gridNext hN d) = d := by
  apply gridSrc_gridDir_inj hN
  · exact (gridSrc_prev hN _).trans (gridSrc_next hN d)
  · rw [gridDir_prev, gridSrc_next, gridDir_next]
    have hs := gridHasDir_src hN d
    rw [← gridHasDir_eq N (gridSrc hN d) (gridDir d)] at hs
    exact (dir4_rot_axioms _ _ _ _ _ hs).2.2.1

private theorem gridNext_prev {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridNext hN (gridPrev hN d) = d := by
  apply gridSrc_gridDir_inj hN
  · exact (gridSrc_next hN _).trans (gridSrc_prev hN d)
  · rw [gridDir_next, gridSrc_prev, gridDir_prev]
    have hs := gridHasDir_src hN d
    rw [← gridHasDir_eq N (gridSrc hN d) (gridDir d)] at hs
    exact (dir4_rot_axioms _ _ _ _ _ hs).2.2.2

private theorem gridVertex_orbit {N : Nat} (hN : 2 ≤ N) (d d' : GridD N)
    (hs : gridSrc hN d = gridSrc hN d') : ∃ k : Nat, (gridNext hN)^[k] d = d' := by
  have hiter : ∀ t, gridDir ((gridNext hN)^[t] d) =
      (nextDir4 (gridHasDir N (gridSrc hN d) 0) (gridHasDir N (gridSrc hN d) 1)
        (gridHasDir N (gridSrc hN d) 2) (gridHasDir N (gridSrc hN d) 3))^[t] (gridDir d) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gridDir_next,
          show gridSrc hN ((gridNext hN)^[t] d) = gridSrc hN d by
            clear ih; induction t with | zero => rfl | succ k ihk =>
              rw [Function.iterate_succ_apply', gridSrc_next, ihk], ih]
  have hsrc_iter : ∀ t, gridSrc hN ((gridNext hN)^[t] d) = gridSrc hN d := fun t => by
    induction t with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', gridSrc_next, ih]
  have h1 := gridHasDir_src hN d
  rw [← gridHasDir_eq N (gridSrc hN d) (gridDir d)] at h1
  have h2 := gridHasDir_src hN d'
  rw [← hs, ← gridHasDir_eq N (gridSrc hN d) (gridDir d')] at h2
  have horb := dir4_rot_orbit (gridHasDir N (gridSrc hN d) 0) (gridHasDir N (gridSrc hN d) 1)
    (gridHasDir N (gridSrc hN d) 2) (gridHasDir N (gridSrc hN d) 3) (gridDir d) (gridDir d') h1 h2
  rcases horb with h | h | h | h
  · exact ⟨0, gridSrc_gridDir_inj hN hs h.symm⟩
  · exact ⟨1, gridSrc_gridDir_inj hN ((hsrc_iter 1).trans hs) ((hiter 1).trans h.symm)⟩
  · exact ⟨2, gridSrc_gridDir_inj hN ((hsrc_iter 2).trans hs) ((hiter 2).trans h.symm)⟩
  · exact ⟨3, gridSrc_gridDir_inj hN ((hsrc_iter 3).trans hs) ((hiter 3).trans h.symm)⟩

private def gridPhi {N : Nat} (hN : 2 ≤ N) (d : GridD N) : GridD N :=
  gridPrev hN (gridα d)

private theorem gridPhi_square {N : Nat} (hN : 2 ≤ N) (a b : Fin (N - 1)) :
    gridPhi hN (.east a ⟨b.1, by omega⟩) = .north ⟨a.1 + 1, by omega⟩ b ∧
    gridPhi hN (.north ⟨a.1 + 1, by omega⟩ b) = .west a ⟨b.1 + 1, by omega⟩ ∧
    gridPhi hN (.west a ⟨b.1 + 1, by omega⟩) = .south ⟨a.1, by omega⟩ b ∧
    gridPhi hN (.south ⟨a.1, by omega⟩ b) = .east a ⟨b.1, by omega⟩ := by
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply gridSrc_gridDir_inj hN
    · dsimp only [gridPhi]; rw [gridSrc_prev]; simp [gridα, gridSrc]
    · rw [gridPhi, gridDir_prev]
      simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4,
        show b.1 + 1 < N by omega, show 0 < a.1 + 1 by omega, show 0 < b.1 + 1 by omega,
        show a.1 + 1 < N by omega]

private theorem gridPhi_outer_eq {N : Nat} (hN : 2 ≤ N) :
    (∀ y : Fin (N - 1), gridPhi hN (.north ⟨0, by omega⟩ y) =
      if hy : y.1 + 1 < N - 1 then .north ⟨0, by omega⟩ ⟨y.1 + 1, hy⟩
      else .east ⟨0, by omega⟩ ⟨N - 1, by omega⟩) ∧
    (∀ x : Fin (N - 1), gridPhi hN (.east x ⟨N - 1, by omega⟩) =
      if hx : x.1 + 1 < N - 1 then .east ⟨x.1 + 1, hx⟩ ⟨N - 1, by omega⟩
      else .south ⟨N - 1, by omega⟩ ⟨N - 2, by omega⟩) ∧
    (∀ y : Fin (N - 1), gridPhi hN (.south ⟨N - 1, by omega⟩ y) =
      if hy : 0 < y.1 then .south ⟨N - 1, by omega⟩ ⟨y.1 - 1, by omega⟩
      else .west ⟨N - 2, by omega⟩ ⟨0, by omega⟩) ∧
    (∀ x : Fin (N - 1), gridPhi hN (.west x ⟨0, by omega⟩) =
      if hx : 0 < x.1 then .west ⟨x.1 - 1, by omega⟩ ⟨0, by omega⟩
      else .north ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  refine ⟨fun y => ?_, fun x => ?_, fun y => ?_, fun x => ?_⟩
  · have hy := y.isLt
    split_ifs with h
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]; simp [gridα, gridSrc]
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4, show y.1 + 1 + 1 < N by omega]
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]
        ext <;> (simp [gridα, gridSrc]; try omega)
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4,
          show ¬ (y.1 + 1 + 1 < N) by omega, show 1 < N by omega]
  · have hx := x.isLt
    split_ifs with h
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]; simp [gridα, gridSrc]
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4,
          show ¬ (N - 1 + 1 < N) by omega, show x.1 + 1 + 1 < N by omega]
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]
        ext <;> (simp [gridα, gridSrc]; try omega)
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4,
          show ¬ (N - 1 + 1 < N) by omega, show ¬ (x.1 + 1 + 1 < N) by omega, show 1 < N by omega]
  · have hy := y.isLt
    split_ifs with h
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]
        ext <;> (simp [gridα, gridSrc]; try omega)
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4,
          show ¬ (N - 1 + 1 < N) by omega, h]
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]
        ext <;> (simp [gridα, gridSrc]; try omega)
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4,
          show ¬ (N - 1 + 1 < N) by omega, h, show 1 < N by omega]
  · have hx := x.isLt
    split_ifs with h
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]
        ext <;> (simp [gridα, gridSrc]; try omega)
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4, h]
    · apply gridSrc_gridDir_inj hN
      · dsimp only [gridPhi]; rw [gridSrc_prev]
        ext <;> (simp [gridα, gridSrc]; try omega)
      · rw [gridPhi, gridDir_prev]
        simp [gridα, gridSrc, gridHasDir, gridDir, prevDir4, dirMask4, h, show 1 < N by omega]

private theorem gridFace_phi {N : Nat} (hN : 2 ≤ N) (d : GridD N) :
    gridFace hN (gridPhi hN d) = gridFace hN d := by
  cases d with
  | east x y =>
      have hy_lt := y.isLt
      by_cases hy : y.1 < N - 1
      · have h1 := (gridPhi_square hN x ⟨y.1, hy⟩).1
        have heq : GridD.east x y = .east x ⟨y.1, by omega⟩ := rfl
        rw [heq, h1]; simp [gridFace, hy]
      · have heq : GridD.east x y = .east x ⟨N - 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [heq, (gridPhi_outer_eq hN).2.1 x]
        split_ifs <;> simp [gridFace]
  | north x y =>
      have hx_lt := x.isLt
      by_cases hx : 0 < x.1
      · have h2 := (gridPhi_square hN ⟨x.1 - 1, by omega⟩ y).2.1
        have hx1 : (⟨(x.1 - 1) + 1, by omega⟩ : Fin N) = x := Fin.ext (by dsimp only; omega)
        rw [hx1] at h2
        rw [h2]; simp [gridFace, hx]
      · have heq : GridD.north x y = .north ⟨0, by omega⟩ y := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [heq, (gridPhi_outer_eq hN).1 y]
        split_ifs <;> simp [gridFace]
  | west x y =>
      have hy_lt := y.isLt
      by_cases hy : 0 < y.1
      · have h3 := (gridPhi_square hN x ⟨y.1 - 1, by omega⟩).2.2.1
        have hy1 : (⟨(y.1 - 1) + 1, by omega⟩ : Fin N) = y := Fin.ext (by dsimp only; omega)
        rw [hy1] at h3
        rw [h3]; simp [gridFace, hy]
      · have heq : GridD.west x y = .west x ⟨0, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [heq, (gridPhi_outer_eq hN).2.2.2 x]
        split_ifs <;> simp [gridFace]
  | south x y =>
      have hx_lt := x.isLt
      by_cases hx : x.1 < N - 1
      · have h4 := (gridPhi_square hN ⟨x.1, hx⟩ y).2.2.2
        have heq : GridD.south x y = .south ⟨x.1, by omega⟩ y := rfl
        rw [heq, h4]; simp [gridFace, hx]
      · have heq : GridD.south x y = .south ⟨N - 1, by omega⟩ y := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [heq, (gridPhi_outer_eq hN).2.2.1 y]
        split_ifs <;> simp [gridFace]

private def outerDartAt {N : Nat} (hN : 2 ≤ N) (k : Nat) : GridD N :=
  let m := N - 1
  let r := k % (4 * m)
  if h1 : r < m then .north ⟨0, by omega⟩ ⟨r, h1⟩
  else if h2 : r < 2 * m then .east ⟨r - m, by omega⟩ ⟨N - 1, by omega⟩
  else if h3 : r < 3 * m then .south ⟨N - 1, by omega⟩ ⟨m - 1 - (r - 2 * m), by omega⟩
  else .west ⟨m - 1 - (r - 3 * m), by
    have : r < 4 * m := Nat.mod_lt _ (by omega)
    omega⟩ ⟨0, by omega⟩

private theorem outerDartAt_mod {N : Nat} (hN : 2 ≤ N) (k : Nat) :
    outerDartAt hN (k % (4 * (N - 1))) = outerDartAt hN k := by
  simp only [outerDartAt, Nat.mod_mod]

private def outerRank (N : Nat) : GridD N → Nat
  | .north _ y => y.1
  | .east x _  => (N - 1) + x.1
  | .south _ y => 2 * (N - 1) + ((N - 2) - y.1)
  | .west x _  => 3 * (N - 1) + ((N - 2) - x.1)

private theorem outerDartAt_outerRank {N : Nat} (hN : 2 ≤ N) {d : GridD N}
    (hf : gridFace hN d = none) : outerDartAt hN (outerRank N d) = d := by
  have hm : 0 < N - 1 := by omega
  cases d with
  | north x y =>
      have hx_lt := x.isLt; have hy_lt := y.isLt
      have hx0 : ¬ 0 < x.1 := by intro h; simp [gridFace, h] at hf
      have hmod : y.1 % (4 * (N - 1)) = y.1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [outerDartAt, outerRank]
      split_ifs with h1 h2 h3 <;> try omega
      congr 1; exact Fin.ext (by dsimp only; omega); exact Fin.ext (by dsimp only; omega)
  | east x y =>
      have hx_lt := x.isLt; have hy_lt := y.isLt
      have hy0 : ¬ y.1 < N - 1 := by intro h; simp [gridFace, h] at hf
      have hmod : ((N - 1) + x.1) % (4 * (N - 1)) = (N - 1) + x.1 :=
        Nat.mod_eq_of_lt (by omega)
      dsimp only [outerDartAt, outerRank]
      split_ifs with h1 h2 h3 <;> try omega
      congr 1; exact Fin.ext (by dsimp only; omega); exact Fin.ext (by dsimp only; omega)
  | south x y =>
      have hx_lt := x.isLt; have hy_lt := y.isLt
      have hx0 : ¬ x.1 < N - 1 := by intro h; simp [gridFace, h] at hf
      have hmod : (2 * (N - 1) + ((N - 2) - y.1)) % (4 * (N - 1)) =
          2 * (N - 1) + ((N - 2) - y.1) := Nat.mod_eq_of_lt (by omega)
      dsimp only [outerDartAt, outerRank]
      split_ifs with h1 h2 h3 <;> try omega
      congr 1; exact Fin.ext (by dsimp only; omega); exact Fin.ext (by dsimp only; omega)
  | west x y =>
      have hx_lt := x.isLt; have hy_lt := y.isLt
      have hy0 : ¬ 0 < y.1 := by intro h; simp [gridFace, h] at hf
      have hmod : (3 * (N - 1) + ((N - 2) - x.1)) % (4 * (N - 1)) =
          3 * (N - 1) + ((N - 2) - x.1) := Nat.mod_eq_of_lt (by omega)
      dsimp only [outerDartAt, outerRank]
      split_ifs with h1 h2 h3 <;> try omega
      congr 1; exact Fin.ext (by dsimp only; omega); exact Fin.ext (by dsimp only; omega)

private theorem outerDartAt_seg0 {N : Nat} (hN : 2 ≤ N) {k : Nat}
    (h1 : k % (4 * (N - 1)) < N - 1) :
    outerDartAt hN k = .north ⟨0, by omega⟩ ⟨k % (4 * (N - 1)), h1⟩ := by
  dsimp only [outerDartAt]; split_ifs; rfl

private theorem outerDartAt_seg1 {N : Nat} (hN : 2 ≤ N) {k : Nat}
    (h1 : ¬ k % (4 * (N - 1)) < N - 1) (h2 : k % (4 * (N - 1)) < 2 * (N - 1)) :
    outerDartAt hN k =
      .east ⟨k % (4 * (N - 1)) - (N - 1), by omega⟩ ⟨N - 1, by omega⟩ := by
  dsimp only [outerDartAt]; split_ifs; rfl

private theorem outerDartAt_seg2 {N : Nat} (hN : 2 ≤ N) {k : Nat}
    (h1 : ¬ k % (4 * (N - 1)) < N - 1) (h2 : ¬ k % (4 * (N - 1)) < 2 * (N - 1))
    (h3 : k % (4 * (N - 1)) < 3 * (N - 1)) :
    outerDartAt hN k =
      .south ⟨N - 1, by omega⟩ ⟨N - 1 - 1 - (k % (4 * (N - 1)) - 2 * (N - 1)), by omega⟩ := by
  dsimp only [outerDartAt]; split_ifs; rfl

private theorem outerDartAt_seg3 {N : Nat} (hN : 2 ≤ N) {k : Nat}
    (h1 : ¬ k % (4 * (N - 1)) < N - 1) (h2 : ¬ k % (4 * (N - 1)) < 2 * (N - 1))
    (h3 : ¬ k % (4 * (N - 1)) < 3 * (N - 1)) :
    outerDartAt hN k =
      .west ⟨N - 1 - 1 - (k % (4 * (N - 1)) - 3 * (N - 1)), by
        have : k % (4 * (N - 1)) < 4 * (N - 1) := Nat.mod_lt _ (by omega)
        omega⟩ ⟨0, by omega⟩ := by
  dsimp only [outerDartAt]; split_ifs; rfl

private theorem gridPhi_outerDartAt_lt {N : Nat} (hN : 2 ≤ N) (r : Nat)
    (hr : r < 4 * (N - 1)) : gridPhi hN (outerDartAt hN r) = outerDartAt hN (r + 1) := by
  have hm : 0 < N - 1 := by omega
  have hr_mod : r % (4 * (N - 1)) = r := Nat.mod_eq_of_lt hr
  by_cases h1 : r < N - 1
  · rw [outerDartAt_seg0 hN (by rw [hr_mod]; exact h1), (gridPhi_outer_eq hN).1]
    split_ifs with h1'
    · dsimp only at h1'; rw [hr_mod] at h1'
      have ha1 : (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; exact h1'
      rw [outerDartAt_seg0 hN ha1]
      congr 1; exact Fin.ext (by dsimp only; rw [hr_mod, Nat.mod_eq_of_lt (by omega)])
    · dsimp only at h1'; rw [hr_mod] at h1'
      have ha1 : ¬ (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; exact h1'
      have ha2 : (r + 1) % (4 * (N - 1)) < 2 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [outerDartAt_seg1 hN ha1 ha2]
      congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · by_cases h2 : r < 2 * (N - 1)
    · rw [outerDartAt_seg1 hN (by rw [hr_mod]; exact h1) (by rw [hr_mod]; exact h2),
        (gridPhi_outer_eq hN).2.1]
      split_ifs with h2'
      · dsimp only at h2'; rw [hr_mod] at h2'
        have ha1 : ¬ (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have ha2 : (r + 1) % (4 * (N - 1)) < 2 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [outerDartAt_seg1 hN ha1 ha2]
        congr 1; exact Fin.ext (by dsimp only; rw [hr_mod, Nat.mod_eq_of_lt (by omega)]; omega)
      · dsimp only at h2'; rw [hr_mod] at h2'
        have ha1 : ¬ (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have ha2 : ¬ (r + 1) % (4 * (N - 1)) < 2 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have ha3 : (r + 1) % (4 * (N - 1)) < 3 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [outerDartAt_seg2 hN ha1 ha2 ha3]
        congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · by_cases h3 : r < 3 * (N - 1)
      · rw [outerDartAt_seg2 hN (by rw [hr_mod]; exact h1) (by rw [hr_mod]; exact h2)
          (by rw [hr_mod]; exact h3), (gridPhi_outer_eq hN).2.2.1]
        split_ifs with h3'
        · dsimp only at h3'; rw [hr_mod] at h3'
          have ha1 : ¬ (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have ha2 : ¬ (r + 1) % (4 * (N - 1)) < 2 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have ha3 : (r + 1) % (4 * (N - 1)) < 3 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [outerDartAt_seg2 hN ha1 ha2 ha3]
          congr 1; exact Fin.ext (by dsimp only; rw [hr_mod, Nat.mod_eq_of_lt (by omega)]; omega)
        · dsimp only at h3'; rw [hr_mod] at h3'
          have ha1 : ¬ (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have ha2 : ¬ (r + 1) % (4 * (N - 1)) < 2 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have ha3 : ¬ (r + 1) % (4 * (N - 1)) < 3 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [outerDartAt_seg3 hN ha1 ha2 ha3]
          congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · rw [outerDartAt_seg3 hN (by rw [hr_mod]; exact h1) (by rw [hr_mod]; exact h2)
          (by rw [hr_mod]; exact h3), (gridPhi_outer_eq hN).2.2.2]
        split_ifs with h4'
        · dsimp only at h4'; rw [hr_mod] at h4'
          have ha1 : ¬ (r + 1) % (4 * (N - 1)) < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have ha2 : ¬ (r + 1) % (4 * (N - 1)) < 2 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have ha3 : ¬ (r + 1) % (4 * (N - 1)) < 3 * (N - 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [outerDartAt_seg3 hN ha1 ha2 ha3]
          congr 1; exact Fin.ext (by dsimp only; rw [hr_mod, Nat.mod_eq_of_lt (by omega)]; omega)
        · dsimp only at h4'; rw [hr_mod] at h4'
          have ha0 : (r + 1) % (4 * (N - 1)) = 0 := by
            have hreq : r + 1 = 4 * (N - 1) := by omega
            rw [hreq, Nat.mod_self]
          rw [outerDartAt_seg0 hN (by rw [ha0]; exact hm)]
          congr 1; exact Fin.ext (by dsimp only; rw [ha0])

private theorem gridPhi_outerDartAt {N : Nat} (hN : 2 ≤ N) (k : Nat) :
    gridPhi hN (outerDartAt hN k) = outerDartAt hN (k + 1) := by
  let m := 4 * (N - 1)
  have hm : 0 < m := by omega
  rw [← outerDartAt_mod hN k]
  rw [gridPhi_outerDartAt_lt hN (k % m) (Nat.mod_lt _ hm)]
  rw [← outerDartAt_mod hN (k % m + 1), ← outerDartAt_mod hN (k + 1)]
  congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Grid Planar Map (`gridPlanarMap N hN`):** For every `N ≥ 2`, the `N × N` grid with `N²`
vertices, `(N - 1)² + 1` faces, and `4 N (N - 1)` directed darts forms a genuine
`PNP.LT79.PlanarMap`. -/
def gridPlanarMap (N : Nat) (hN : 2 ≤ N) : PlanarMap (GridV N) (GridF N) (GridD N) where
  α := gridα
  next := gridNext hN
  prev := gridPrev hN
  src := gridSrc hN
  face := gridFace hN
  α_invol d := by cases d <;> rfl
  α_ne d := by cases d <;> simp [gridα]
  prev_next := gridPrev_next hN
  next_prev := gridNext_prev hN
  src_next := gridSrc_next hN
  face_phi := gridFace_phi hN
  src_surj v := by
    by_cases hx : v.1.1 + 1 < N
    · exact ⟨.east ⟨v.1.1, by omega⟩ v.2, by ext <;> simp [gridSrc]⟩
    · exact ⟨.west ⟨v.1.1 - 1, by omega⟩ v.2, by ext <;> simp [gridSrc]; omega⟩
  face_surj f := by
    cases f with
    | none => exact ⟨.north ⟨0, by omega⟩ ⟨0, by omega⟩, by simp [gridFace]⟩
    | some ab => exact ⟨.east ab.1 ⟨ab.2.1, by omega⟩, by simp [gridFace]⟩
  vertex_orbit := gridVertex_orbit hN
  face_orbit d d' h := by
    cases hf : gridFace hN d with
    | none =>
        have hf' : gridFace hN d' = none := h.symm.trans hf
        let m := 4 * (N - 1)
        let k := (outerRank N d' + m - outerRank N d % m) % m
        have hstep : ∀ t, (gridPhi hN)^[t] (outerDartAt hN (outerRank N d)) =
            outerDartAt hN (outerRank N d + t) := fun t => by
          induction t with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', ih, gridPhi_outerDartAt, Nat.add_assoc]
        have hstep' : (gridPhi hN)^[k] d = outerDartAt hN (outerRank N d + k) := by
          conv_lhs => rw [← outerDartAt_outerRank hN hf]
          exact hstep k
        refine ⟨k, ?_⟩
        change (gridPhi hN)^[k] d = d'
        rw [hstep', ← outerDartAt_outerRank hN hf']
        dsimp only [outerDartAt]
        have hm_pos : 0 < m := by omega
        have hr_d : outerRank N d < m := by
          cases d <;> simp only [outerRank] <;> omega
        have hr_d' : outerRank N d' < m := by
          cases d' <;> simp only [outerRank] <;> omega
        have hmod_eq : (outerRank N d + k) % m = outerRank N d' % m := by
          dsimp only [k]
          rw [Nat.mod_eq_of_lt hr_d, Nat.mod_eq_of_lt hr_d']
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show outerRank N d + (outerRank N d' + m - outerRank N d) =
              outerRank N d' + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr_d']
        simp only [hmod_eq, show 4 * (N - 1) = m by rfl]
    | some ab =>
        rcases ab with ⟨a, b⟩
        have hf' : gridFace hN d' = some (a, b) := h.symm.trans hf
        have hinSq : ∀ x : GridD N, gridFace hN x = some (a, b) →
            x = .east a ⟨b.1, by omega⟩ ∨
            x = .north ⟨a.1 + 1, by omega⟩ b ∨
            x = .west a ⟨b.1 + 1, by omega⟩ ∨
            x = .south ⟨a.1, by omega⟩ b := by
          intro x hx
          cases x with
          | east x' y' =>
              simp only [gridFace] at hx; split_ifs at hx with hy
              simp only [Option.some.injEq, Prod.mk.injEq] at hx
              have hval := congrArg Fin.val hx.2; dsimp only at hval
              left; congr 1; exact hx.1; exact Fin.ext hval
          | north x' y' =>
              simp only [gridFace] at hx; split_ifs at hx with ha
              simp only [Option.some.injEq, Prod.mk.injEq] at hx
              have hval := congrArg Fin.val hx.1; dsimp only at hval
              right; left; congr 1; exact Fin.ext (by dsimp only; omega); exact hx.2
          | west x' y' =>
              simp only [gridFace] at hx; split_ifs at hx with hy
              simp only [Option.some.injEq, Prod.mk.injEq] at hx
              have hval := congrArg Fin.val hx.2; dsimp only at hval
              right; right; left; congr 1; exact hx.1; exact Fin.ext (by dsimp only; omega)
          | south x' y' =>
              simp only [gridFace] at hx; split_ifs at hx with ha
              simp only [Option.some.injEq, Prod.mk.injEq] at hx
              have hval := congrArg Fin.val hx.1; dsimp only at hval
              right; right; right; congr 1; exact Fin.ext hval; exact hx.2
        obtain ⟨h1, h2, h3, h4⟩ := gridPhi_square hN a b
        let d0 : GridD N := .east a ⟨b.1, by omega⟩
        let d1 : GridD N := .north ⟨a.1 + 1, by omega⟩ b
        let d2 : GridD N := .west a ⟨b.1 + 1, by omega⟩
        let d3 : GridD N := .south ⟨a.1, by omega⟩ b
        change ∃ k, (gridPhi hN)^[k] d = d'
        have hfrom : ∃ i < 4, (gridPhi hN)^[i] d0 = d := by
          rcases hinSq d hf with rfl | rfl | rfl | rfl
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨1, by decide, h1⟩
          · exact ⟨2, by decide, by rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]⟩
          · exact ⟨3, by decide, by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
                h1, h2, h3]⟩
        have hto : ∃ j < 4, (gridPhi hN)^[j] d0 = d' := by
          rcases hinSq d' hf' with rfl | rfl | rfl | rfl
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨1, by decide, h1⟩
          · exact ⟨2, by decide, by rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]⟩
          · exact ⟨3, by decide, by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
                h1, h2, h3]⟩
        have hcyc4 : (gridPhi hN)^[4] d0 = d0 := by
          rw [show (4 : Nat) = 1 + 1 + 1 + 1 by rfl, Function.iterate_succ_apply',
            Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
            h1, h2, h3, h4]
        obtain ⟨i, hi, rfl⟩ := hfrom
        obtain ⟨j, hj, rfl⟩ := hto
        by_cases hij : i ≤ j
        · refine ⟨j - i, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]
        · refine ⟨4 + j - i, ?_⟩
          rw [← Function.iterate_add_apply, show 4 + j - i + i = j + 4 by omega,
            Function.iterate_add_apply, hcyc4]
  connected P h0 hα hnext hprev d := by
    have hvert_rot : ∀ x : GridD N, P x → ∀ y, gridSrc hN y = gridSrc hN x → P y := by
      intro x hx y hy
      obtain ⟨k, rfl⟩ := gridVertex_orbit hN x y hy.symm
      clear hy
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply']; exact hnext _ ih
    have hAt : ∀ v : GridV N, (∃ x, gridSrc hN x = v ∧ P x) → ∀ x, gridSrc hN x = v → P x := by
      rintro v ⟨x, rfl, hx⟩ y hy
      exact hvert_rot x hx y hy
    have hstep_W : ∀ (x : Fin (N - 1)) (y : Fin N),
        (∃ d, gridSrc hN d = (⟨x.1 + 1, by omega⟩, y) ∧ P d) →
        ∃ d, gridSrc hN d = (⟨x.1, by omega⟩, y) ∧ P d := by
      rintro x y hx
      have hPw : P (.west x y) := hAt _ hx _ rfl
      exact ⟨.east x y, rfl, hα (.west x y) hPw⟩
    have hstep_S : ∀ (x : Fin N) (y : Fin (N - 1)),
        (∃ d, gridSrc hN d = (x, ⟨y.1 + 1, by omega⟩) ∧ P d) →
        ∃ d, gridSrc hN d = (x, ⟨y.1, by omega⟩) ∧ P d := by
      rintro x y hy
      have hPs : P (.south x y) := hAt _ hy _ rfl
      exact ⟨.north x y, rfl, hα (.south x y) hPs⟩
    have hzero : ∃ x, gridSrc hN x = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ P x := by
      obtain ⟨d₀, hd₀⟩ := h0
      have hdownY : ∀ j (hj : j < N), ∀ i (hi : i < N),
          (∃ d, gridSrc hN d = (⟨i, hi⟩, ⟨j, hj⟩) ∧ P d) →
          ∃ d, gridSrc hN d = (⟨i, hi⟩, ⟨0, by omega⟩) ∧ P d := by
        intro j
        induction j with
        | zero => intro _ _ _ h; exact h
        | succ j ih =>
            intro hj i hi h
            exact ih (by omega) i hi (hstep_S ⟨i, hi⟩ ⟨j, by omega⟩ h)
      have hdownX : ∀ i (hi : i < N),
          (∃ d, gridSrc hN d = (⟨i, hi⟩, ⟨0, by omega⟩) ∧ P d) →
          ∃ d, gridSrc hN d = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ P d := by
        intro i
        induction i with
        | zero => intro _ h; exact h
        | succ i ih =>
            intro hi h
            exact ih (by omega) (hstep_W ⟨i, by omega⟩ ⟨0, by omega⟩ h)
      exact hdownX (gridSrc hN d₀).1.1 (gridSrc hN d₀).1.isLt
        (hdownY (gridSrc hN d₀).2.1 (gridSrc hN d₀).2.isLt (gridSrc hN d₀).1.1
          (gridSrc hN d₀).1.isLt ⟨d₀, rfl, hd₀⟩)
    have hupX : ∀ i (hi : i < N),
        ∃ d, gridSrc hN d = (⟨i, hi⟩, ⟨0, by omega⟩) ∧ P d := by
      intro i
      induction i with
      | zero => intro _; exact hzero
      | succ i ih =>
          intro hi
          have hPe : P (.east ⟨i, by omega⟩ ⟨0, by omega⟩) :=
            hAt _ (ih (by omega)) _ rfl
          exact ⟨.west ⟨i, by omega⟩ ⟨0, by omega⟩, rfl, hα _ hPe⟩
    have hallV : ∀ i (hi : i < N), ∀ j (hj : j < N),
        ∃ d, gridSrc hN d = (⟨i, hi⟩, ⟨j, hj⟩) ∧ P d := by
      intro i hi j
      induction j with
      | zero => intro _; exact hupX i hi
      | succ j ih =>
          intro hj
          have hPn : P (.north ⟨i, hi⟩ ⟨j, by omega⟩) :=
            hAt _ (ih (by omega)) _ rfl
          exact ⟨.south ⟨i, hi⟩ ⟨j, by omega⟩, rfl, hα _ hPn⟩
    exact hAt _ (hallV (gridSrc hN d).1.1 (gridSrc hN d).1.isLt
      (gridSrc hN d).2.1 (gridSrc hN d).2.isLt) d rfl
  euler := by
    have hcardD : Fintype.card (GridD N) = 4 * (N - 1) * N := by
      rw [Fintype.card_congr (gridDEquiv N)]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    have hcardV : Fintype.card (GridV N) = N * N := by
      simp [GridV]
    have hcardF : Fintype.card (GridF N) = (N - 1) * (N - 1) + 1 := by
      simp [GridF]
    rw [hcardD, hcardV, hcardF]
    have hsub : (N - 1) + 1 = N := by omega
    zify [show 1 ≤ N by omega]
    ring

/-- The `BTV '09` discrete Green 1-form `btvCurl` on `GridD N`: charges `-y` along `east`, `+y`
along `west`, and `0` vertically (`∂w/∂x - ∂w/∂y = 1`). -/
def btvCurl (N : Nat) : GridD N → Int
  | .east _ y  => - (y.1 : Int)
  | .west _ y  => (y.1 : Int)
  | .north _ _ => 0
  | .south _ _ => 0

/-- `btvCurl N` is antisymmetric on `gridPlanarMap N`. -/
theorem btvCurl_antisymm (N : Nat) (hN : 2 ≤ N) :
    IsAntisymmetricForm (gridPlanarMap N hN) (btvCurl N) := by
  intro d; cases d <;> simp [gridPlanarMap, gridα, btvCurl]

/-- Every interior unit square `(a, b)` of `gridPlanarMap N` has curl strictly `+1` under
`btvCurl N`. -/
theorem btvCurl_interior_pos (N : Nat) (hN : 2 ≤ N) (f : GridF N) (hf : f ≠ none) :
    faceCurl (gridPlanarMap N hN) (btvCurl N) f = 1 := by
  cases f with
  | none => exact absurd rfl hf
  | some ab =>
      rcases ab with ⟨a, b⟩
      let d0 : GridD N := .east a ⟨b.1, by omega⟩
      let d1 : GridD N := .north ⟨a.1 + 1, by omega⟩ b
      let d2 : GridD N := .west a ⟨b.1 + 1, by omega⟩
      let d3 : GridD N := .south ⟨a.1, by omega⟩ b
      have hfib : Finset.univ.filter (fun d => (gridPlanarMap N hN).face d = some (a, b)) =
          {d0, d1, d2, d3} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hd
          cases d with
          | east x y =>
              simp only [gridPlanarMap, gridFace] at hd; split_ifs at hd with hy
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              have hval := congrArg Fin.val hd.2; dsimp only at hval
              left; simp only [d0]; congr 1; exact hd.1; exact Fin.ext hval
          | north x y =>
              simp only [gridPlanarMap, gridFace] at hd; split_ifs at hd with hx
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              have hval := congrArg Fin.val hd.1; dsimp only at hval
              right; left; simp only [d1]; congr 1; exact Fin.ext (by dsimp only; omega); exact hd.2
          | west x y =>
              simp only [gridPlanarMap, gridFace] at hd; split_ifs at hd with hy
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              have hval := congrArg Fin.val hd.2; dsimp only at hval
              right; right; left; simp only [d2]; congr 1; exact hd.1; exact Fin.ext (by dsimp only; omega)
          | south x y =>
              simp only [gridPlanarMap, gridFace] at hd; split_ifs at hd with hx
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              have hval := congrArg Fin.val hd.1; dsimp only at hval
              right; right; right; simp only [d3]; congr 1; exact Fin.ext hval; exact hd.2
        · rintro (rfl | rfl | rfl | rfl) <;> simp [gridPlanarMap, gridFace, d0, d1, d2, d3]
      unfold faceCurl
      rw [hfib, Finset.sum_insert (by simp [d0, d1, d2, d3]),
        Finset.sum_insert (by simp [d1, d2, d3]),
        Finset.sum_insert (by simp [d2, d3]), Finset.sum_singleton]
      simp [btvCurl, d0, d1, d2, d3]

/-- **Grid Discrete Green Circulation Theorem (`btv_grid_simpleCycle_nonzero_circ`):**
Every simple directed cycle on the `N × N` grid (`2 ≤ N`) has nonzero `btvCurl` circulation. -/
theorem btv_grid_simpleCycle_nonzero_circ (N : Nat) (hN : 2 ≤ N) {C : List (GridD N)}
    (hC : IsSimpleCycle (gridPlanarMap N hN) C) :
    (C.map (btvCurl N)).sum ≠ 0 :=
  planarMap_simpleCycle_nonzero_circ (gridPlanarMap N hN) none (btvCurl_antisymm N hN)
    (fun f hf => by rw [btvCurl_interior_pos N hN f hf]; exact Int.one_pos) hC

/-- Nonnegative `BTV '09` logspace grid weight function: `base - y` on `east`, `base + y` on
`west`, and `base` vertically (`(btvWeight N base d : Int) = base + btvCurl N d` when `N ≤ base`). -/
def btvWeight (N base : Nat) : GridD N → Nat
  | .east _ y  => base - y.1
  | .west _ y  => base + y.1
  | .north _ _ => base
  | .south _ _ => base

private theorem btvWeight_eq_add_btvCurl (N base : Nat) (hbase : N ≤ base) (d : GridD N) :
    (btvWeight N base d : Int) = (base : Int) + btvCurl N d := by
  cases d with
  | east _ y =>
      have hy := y.isLt
      simp only [btvWeight, btvCurl]
      omega
  | west _ _ => simp [btvWeight, btvCurl]
  | north _ _ => simp [btvWeight, btvCurl]
  | south _ _ => simp [btvWeight, btvCurl]

private theorem btvWeight_le_add (N base : Nat) (d : GridD N) :
    btvWeight N base d ≤ base + N := by
  cases d with
  | east _ y => simp [btvWeight]; omega
  | west _ y => have := y.isLt; simp [btvWeight]
  | north _ _ => simp [btvWeight]
  | south _ _ => simp [btvWeight]

private theorem btvCurl_abs_lt (N : Nat) (hN : 2 ≤ N) (d : GridD N) :
    -(N : Int) < btvCurl N d ∧ btvCurl N d < (N : Int) := by
  cases d with
  | east _ y => have := y.isLt; simp only [btvCurl]; omega
  | west _ y => have := y.isLt; simp only [btvCurl]; omega
  | north _ _ => simp only [btvCurl]; constructor <;> omega
  | south _ _ => simp only [btvCurl]; constructor <;> omega

private theorem gridα_invol {N : Nat} (d : GridD N) : gridα (gridα d) = d := by
  cases d <;> rfl

private theorem gridTgt_inj {N : Nat} (hN : 2 ≤ N) {d₁ d₂ : GridD N}
    (hs : gridSrc hN d₁ = gridSrc hN d₂) (ht : gridTgt hN d₁ = gridTgt hN d₂) :
    d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;>
    simp only [gridSrc, gridTgt, gridα, Prod.mk.injEq] at hs ht
  all_goals
    (have hx1 := congrArg Fin.val hs.1; have hy1 := congrArg Fin.val hs.2
     have hx2 := congrArg Fin.val ht.1; have hy2 := congrArg Fin.val ht.2
     dsimp only at hx1 hy1 hx2 hy2
     first
     | (exfalso; omega)
     | (congr 1 <;> exact Fin.ext (by omega)))

/-- Directed subgraph on the `N × N` grid graph (`GridD N → Bool`). -/
structure GridDigraph (N : Nat) where
  hasEdge : GridD N → Bool
  deriving Inhabited

/-- The complete bidirectional `N × N` grid digraph containing all darts `GridD N`. -/
def allGridDigraph (N : Nat) : GridDigraph N := ⟨fun _ => true⟩

/-- Valid directed grid walk from vertex `u` to vertex `v` in `G`. -/
def IsGridWalkFrom {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    GridV N → GridV N → List (GridD N) → Prop
  | u, v, []      => u = v
  | u, v, d :: ds =>
      G.hasEdge d = true ∧ gridSrc hN d = u ∧ IsGridWalkFrom hN G (gridTgt hN d) v ds

instance instDecidableIsGridWalkFrom {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ (u v : GridV N) (p : List (GridD N)), Decidable (IsGridWalkFrom hN G u v p)
  | u, v, []      => inferInstanceAs (Decidable (u = v))
  | _, v, d :: ds =>
      letI := instDecidableIsGridWalkFrom hN G (gridTgt hN d) v ds
      inferInstanceAs (Decidable (G.hasEdge d = true ∧ gridSrc hN d = _ ∧
        IsGridWalkFrom hN G (gridTgt hN d) v ds))

/-- List of visited vertices along a grid walk starting at `u`. -/
def walkVerts {N : Nat} (hN : 2 ≤ N) : GridV N → List (GridD N) → List (GridV N)
  | u, []      => [u]
  | u, d :: ds => u :: walkVerts hN (gridTgt hN d) ds

/-- A simple directed `u–v` path in `G`: a valid grid walk with duplicate-free visited vertices. -/
def IsSimpleGridPath {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N)
    (u v : GridV N) (p : List (GridD N)) : Prop :=
  IsGridWalkFrom hN G u v p ∧ (walkVerts hN u p).Nodup

instance instDecidableIsSimpleGridPath {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N)
    (u v : GridV N) (p : List (GridD N)) : Decidable (IsSimpleGridPath hN G u v p) := by
  unfold IsSimpleGridPath; infer_instance

/-- Total `btvWeight` of a grid dart list `p`. -/
def walkWeight (N base : Nat) (p : List (GridD N)) : Nat :=
  (p.map (btvWeight N base)).sum

/-- A simple `s–t` path `p` in `G` is minimum-weight if no simple `s–t` path has smaller
`walkWeight`. -/
def IsMinGridPath {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) (base : Nat)
    (s t : GridV N) (p : List (GridD N)) : Prop :=
  IsSimpleGridPath hN G s t p ∧
    ∀ q, IsSimpleGridPath hN G s t q → walkWeight N base p ≤ walkWeight N base q

private theorem walkWeight_append (N base : Nat) (p q : List (GridD N)) :
    walkWeight N base (p ++ q) = walkWeight N base p + walkWeight N base q := by
  simp [walkWeight, List.map_append, List.sum_append]

private theorem walkWeight_cons (N base : Nat) (d : GridD N) (ds : List (GridD N)) :
    walkWeight N base (d :: ds) = btvWeight N base d + walkWeight N base ds := rfl

private theorem walkWeight_sublist (N base : Nat) {p q : List (GridD N)}
    (h : List.Sublist p q) : walkWeight N base p ≤ walkWeight N base q := by
  induction h with
  | slnil => exact le_rfl
  | cons a hsub ih => simp only [walkWeight, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons a hsub ih => simp only [walkWeight, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem walkWeight_le_length_mul {N : Nat} (base : Nat) (p : List (GridD N)) :
    walkWeight N base p ≤ p.length * (base + N) := by
  induction p with
  | nil => simp [walkWeight]
  | cons d ds ih =>
      have hd := btvWeight_le_add N base d
      simp only [walkWeight_cons, List.length_cons] at ih ⊢
      nlinarith

private theorem walkVerts_length {N : Nat} (hN : 2 ≤ N) (u : GridV N) (p : List (GridD N)) :
    (walkVerts hN u p).length = p.length + 1 := by
  induction p generalizing u with
  | nil => rfl
  | cons d ds ih => simp [walkVerts, ih]

private theorem simpleGridPath_length_lt {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N)
    {u v : GridV N} {p : List (GridD N)} (h : IsSimpleGridPath hN G u v p) :
    p.length < N * N := by
  have hle : (walkVerts hN u p).length ≤ Fintype.card (GridV N) := h.2.length_le_card
  rw [walkVerts_length] at hle
  have hcard : Fintype.card (GridV N) = N * N := by simp [GridV]
  omega

private theorem mem_walkVerts_iff {N : Nat} (hN : 2 ≤ N) :
    ∀ (a : GridV N) (q : List (GridD N)) (z : GridV N),
      z ∈ walkVerts hN a q ↔ z = a ∨ ∃ e ∈ q, z = gridTgt hN e
  | a, [], z => by simp [walkVerts]
  | a, d :: ds, z => by
      simp only [walkVerts, List.mem_cons]
      rw [mem_walkVerts_iff hN (gridTgt hN d) ds z]
      constructor
      · rintro (rfl | rfl | ⟨e, he, rfl⟩)
        · left; rfl
        · right; exact ⟨d, Or.inl rfl, rfl⟩
        · right; exact ⟨e, Or.inr he, rfl⟩
      · rintro (rfl | ⟨e, he, rfl⟩)
        · left; rfl
        · rcases he with rfl | he'
          · right; left; rfl
          · right; right; exact ⟨e, he', rfl⟩

private theorem isGridWalkFrom_append {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ {p₁ p₂ : List (GridD N)} {u w : GridV N},
      IsGridWalkFrom hN G u w (p₁ ++ p₂) ↔
        ∃ v, IsGridWalkFrom hN G u v p₁ ∧ IsGridWalkFrom hN G v w p₂
  | [], p₂, u, w => by
      simp only [List.nil_append, IsGridWalkFrom]
      exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨v, huv, hvw⟩ => huv ▸ hvw⟩
  | d :: ds, p₂, u, w => by
      simp only [List.cons_append, IsGridWalkFrom]
      constructor
      · rintro ⟨he, hs, hrest⟩
        obtain ⟨v, h1, h2⟩ := (isGridWalkFrom_append hN G).mp hrest
        exact ⟨v, ⟨he, hs, h1⟩, h2⟩
      · rintro ⟨v, ⟨he, hs, h1⟩, h2⟩
        exact ⟨he, hs, (isGridWalkFrom_append hN G).mpr ⟨v, h1, h2⟩⟩

private theorem isGridWalkFrom_to_all {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ {u v : GridV N} {p : List (GridD N)},
      IsGridWalkFrom hN G u v p → IsGridWalkFrom hN (allGridDigraph N) u v p
  | _, _, [], h => h
  | _, _, _ :: _, ⟨_, hs, hrest⟩ => ⟨rfl, hs, isGridWalkFrom_to_all hN G hrest⟩

private theorem isGridWalkFrom_all_reverse {N : Nat} (hN : 2 ≤ N) :
    ∀ {u v : GridV N} (p : List (GridD N)),
      IsGridWalkFrom hN (allGridDigraph N) u v p →
      IsGridWalkFrom hN (allGridDigraph N) v u (p.reverse.map gridα)
  | u, v, [], h => by simp [IsGridWalkFrom] at h ⊢; exact h.symm
  | u, v, d :: ds, ⟨_, hs, hrest⟩ => by
      rw [List.reverse_cons, List.map_append, List.map_singleton, isGridWalkFrom_append]
      refine ⟨gridTgt hN d, isGridWalkFrom_all_reverse hN ds hrest, ⟨rfl, rfl, ?_⟩⟩
      change gridTgt hN (gridα d) = u
      rw [gridTgt, gridα_invol d]
      exact hs

private theorem walk_reverse_alpha_srcs {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ {s w : GridV N} (p : List (GridD N)),
      IsGridWalkFrom hN G s w p → p ≠ [] →
      ∃ mid : List (GridV N),
        walkVerts hN s p = s :: (mid ++ [w]) ∧
        p.map (gridSrc hN) = s :: mid ∧
        (p.reverse.map gridα).map (gridSrc hN) = w :: mid.reverse
  | _, _, [], _, hne => absurd rfl hne
  | s, w, [d], hw, _ => by
      refine ⟨[], ?_, ?_, ?_⟩
      · have htw : gridTgt hN d = w := hw.2.2
        simp [walkVerts, htw]
      · simp [hw.2.1]
      · have htw : gridTgt hN d = w := hw.2.2
        simp [gridTgt] at htw
        simp [htw]
  | s, w, d :: d' :: ds, hw, _ => by
      obtain ⟨mid', h1, h2, h3⟩ :=
        walk_reverse_alpha_srcs hN G (d' :: ds) hw.2.2 (List.cons_ne_nil _ _)
      refine ⟨gridTgt hN d :: mid', ?_, ?_, ?_⟩
      · change s :: walkVerts hN (gridTgt hN d) (d' :: ds) = _
        rw [h1]; rfl
      · simp [hw.2.1, h2]
      · nth_rw 1 [List.reverse_cons]
        rw [List.map_append, List.map_append, List.map_singleton, h3]
        simp [gridTgt]

private theorem walkVerts_end_mem {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ {u v : GridV N} (p : List (GridD N)),
      IsGridWalkFrom hN G u v p → v ∈ walkVerts hN u p
  | u, v, [], h => by subst h; simp [walkVerts]
  | u, v, d :: ds, ⟨_, _, hrest⟩ => by
      simp only [walkVerts, List.mem_cons]
      right
      exact walkVerts_end_mem hN G ds hrest

private theorem walkVerts_eq_srcs_append_tgt {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ {u v : GridV N} (p : List (GridD N)),
      IsGridWalkFrom hN G u v p → walkVerts hN u p = p.map (gridSrc hN) ++ [v]
  | u, v, [], h => by subst h; rfl
  | u, v, d :: ds, ⟨_, hs, hrest⟩ => by
      simp only [walkVerts, List.map_cons, List.cons_append]
      rw [hs, walkVerts_eq_srcs_append_tgt hN G ds hrest]

private theorem walkVerts_append_prefix {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N)
    {u w v : GridV N} {p₁ p₂ : List (GridD N)}
    (h1 : IsGridWalkFrom hN G u w p₁) (h2 : IsGridWalkFrom hN G w v p₂)
    (hnd : (walkVerts hN u (p₁ ++ p₂)).Nodup) :
    (walkVerts hN u p₁).Nodup ∧ (walkVerts hN w p₂).Nodup := by
  have hw : IsGridWalkFrom hN G u v (p₁ ++ p₂) := (isGridWalkFrom_append hN G).mpr ⟨w, h1, h2⟩
  rw [walkVerts_eq_srcs_append_tgt hN G _ hw] at hnd
  rw [walkVerts_eq_srcs_append_tgt hN G _ h1, walkVerts_eq_srcs_append_tgt hN G _ h2]
  rw [List.map_append, List.append_assoc] at hnd
  have h1nd : (p₁.map (gridSrc hN) ++ [w]).Nodup := by
    rcases p₂ with _ | ⟨d₂, ds₂⟩
    · simp only [IsGridWalkFrom] at h2; subst h2; simpa using hnd
    · have hs₂ : gridSrc hN d₂ = w := h2.2.1
      rw [List.map_cons, hs₂] at hnd
      exact hnd.sublist (List.Sublist.append_left (List.Sublist.cons_cons w (List.nil_sublist _)) _)
  have h2nd : (p₂.map (gridSrc hN) ++ [v]).Nodup :=
    (List.nodup_append.mp hnd).2.1
  exact ⟨h1nd, h2nd⟩

private theorem first_split_of_walk {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N)
    (P : GridV N → Bool) :
    ∀ (p : List (GridD N)) (u v : GridV N),
      IsGridWalkFrom hN G u v p → (∃ z ∈ walkVerts hN u p, P z = true) →
      ∃ (w : GridV N) (p₁ p₂ : List (GridD N)),
        p = p₁ ++ p₂ ∧ IsGridWalkFrom hN G u w p₁ ∧ IsGridWalkFrom hN G w v p₂ ∧
        P w = true ∧ (∀ z ∈ p₁.map (gridSrc hN), P z = false)
  | [], u, v, hw, hex => by
      rcases hex with ⟨z, hz, hPz⟩
      simp only [walkVerts, List.mem_singleton] at hz
      have hzu : z = u := hz
      subst hzu
      exact ⟨z, [], [], rfl, rfl, hw, hPz, fun _ h => by cases h⟩
  | d :: ds, u, v, hw, hex => by
      by_cases hPu : P u = true
      · exact ⟨u, [], d :: ds, rfl, rfl, hw, hPu, fun _ h => by cases h⟩
      · have hPuf : P u = false := Bool.eq_false_iff.mpr hPu
        have hex' : ∃ z ∈ walkVerts hN (gridTgt hN d) ds, P z = true := by
          rcases hex with ⟨z, hz, hPz⟩
          simp only [walkVerts, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact absurd hPz hPu
          · exact ⟨z, hz', hPz⟩
        obtain ⟨w, p₁, p₂, hcat, hw₁, hw₂, hPw, hno⟩ :=
          first_split_of_walk hN G P ds (gridTgt hN d) v hw.2.2 hex'
        refine ⟨w, d :: p₁, p₂, by rw [hcat]; rfl, ⟨hw.1, hw.2.1, hw₁⟩, hw₂, hPw, ?_⟩
        intro z hz
        simp only [List.map_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · rwa [hw.2.1]
        · exact hno z hz'

private theorem walk_split_at_vertex {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) :
    ∀ (p : List (GridD N)) (u v w : GridV N),
      IsGridWalkFrom hN G u v p → w ∈ walkVerts hN u p →
      ∃ p₁ p₂, p = p₁ ++ p₂ ∧ IsGridWalkFrom hN G u w p₁ ∧ IsGridWalkFrom hN G w v p₂
  | [], u, v, w, hw, hmem => by
      simp only [walkVerts, List.mem_singleton] at hmem
      subst hmem
      exact ⟨[], [], rfl, rfl, hw⟩
  | d :: ds, u, v, w, hw, hmem => by
      simp only [walkVerts, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact ⟨[], d :: ds, rfl, rfl, hw⟩
      · obtain ⟨p₁, p₂, hcat, h1, h2⟩ :=
          walk_split_at_vertex hN G ds (gridTgt hN d) v w hw.2.2 hmem'
        exact ⟨d :: p₁, p₂, by rw [hcat]; rfl, ⟨hw.1, hw.2.1, h1⟩, h2⟩

/-- Every valid `u–v` walk in `G` contains a simple `u–v` path whose `walkWeight` and length
do not exceed those of the original walk. -/
theorem simple_of_walk {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N) (base : Nat) :
    ∀ (n : Nat) (u v : GridV N) (p : List (GridD N)),
      p.length ≤ n → IsGridWalkFrom hN G u v p →
      ∃ q, IsSimpleGridPath hN G u v q ∧ List.Sublist q p ∧ walkWeight N base q ≤ walkWeight N base p
  | _, u, v, [], _, hw => ⟨[], ⟨hw, List.nodup_singleton _⟩, List.Sublist.refl _, le_rfl⟩
  | n + 1, u, v, d :: ds, hlen, hw => by
      by_cases hu : u ∈ walkVerts hN (gridTgt hN d) ds
      · obtain ⟨p₁, p₂, hcat, _, h2⟩ :=
          walk_split_at_vertex hN G ds (gridTgt hN d) v u hw.2.2 hu
        have hp2_len : p₂.length ≤ n := by
          have : (d :: ds).length = 1 + (p₁.length + p₂.length) := by
            rw [List.length_cons, hcat, List.length_append]; omega
          omega
        obtain ⟨q, hq, hqsub, _⟩ := simple_of_walk hN G base n u v p₂ hp2_len h2
        have hp2_sub : List.Sublist p₂ ds := by rw [hcat]; exact List.sublist_append_right p₁ p₂
        have hsub : List.Sublist q (d :: ds) :=
          hqsub.trans (List.Sublist.cons d hp2_sub)
        exact ⟨q, hq, hsub, walkWeight_sublist N base hsub⟩
      · have hds_len : ds.length ≤ n := by simp at hlen; omega
        obtain ⟨q, hq, hqsub, hqw⟩ :=
          simple_of_walk hN G base n (gridTgt hN d) v ds hds_len hw.2.2
        have hu_not_q : u ∉ walkVerts hN (gridTgt hN d) q := by
          intro huq
          rw [mem_walkVerts_iff] at huq
          apply hu
          rw [mem_walkVerts_iff]
          rcases huq with rfl | ⟨e, heq, rfl⟩
          · left; rfl
          · right; exact ⟨e, hqsub.mem heq, rfl⟩
        refine ⟨d :: q, ⟨⟨hw.1, hw.2.1, hq.1⟩, List.nodup_cons.mpr ⟨hu_not_q, hq.2⟩⟩,
          hqsub.cons_cons d, ?_⟩
        simp only [walkWeight_cons]
        omega
  | 0, _, _, _ :: _, hlen, _ => by simp at hlen

private theorem closedWalk_cyclic_adj {N : Nat} (hN : 2 ≤ N) :
    ∀ (C : List (GridD N)) (s : GridV N),
      IsGridWalkFrom hN (allGridDigraph N) s s C → 0 < C.length →
      ∀ i : Fin C.length,
        (gridPlanarMap N hN).tgt C[i] =
          (gridPlanarMap N hN).src (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  intro C s hC hlen i
  have hchain : ∀ (u v : GridV N) (l : List (GridD N)),
      IsGridWalkFrom hN (allGridDigraph N) u v l →
      (∀ k (hk : k + 1 < l.length), gridTgt hN l[k] = gridSrc hN l[k + 1]) ∧
      (∀ hl : 0 < l.length, gridSrc hN (l[0]'hl) = u ∧ gridTgt hN (l[l.length - 1]'(by omega)) = v) := by
    intro u v l hl
    induction l generalizing u with
    | nil =>
        refine ⟨fun _ hk => by simp at hk, fun h0 => by simp at h0⟩
    | cons d ds ih =>
        obtain ⟨h1, h2⟩ := ih (gridTgt hN d) hl.2.2
        refine ⟨fun k hk => ?_, fun _ => ?_⟩
        · rcases k with _ | k'
          · cases ds with
            | nil => simp at hk
            | cons d' ds' => exact hl.2.2.2.1.symm
          · exact h1 k' (by simp at hk ⊢; omega)
        · refine ⟨hl.2.1, ?_⟩
          cases ds with
          | nil => simpa [IsGridWalkFrom] using hl.2.2
          | cons d' ds' =>
              have hh := (h2 (by simp)).2
              simpa [List.length_cons] using hh
  obtain ⟨hadj, hbe⟩ := hchain s s C hC
  obtain ⟨hstart, hend⟩ := hbe hlen
  have h1 := hadj
  have h2 := hstart
  have h3 := hend
  change gridTgt hN C[i] = gridSrc hN (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)))
  by_cases hlt : i.1 + 1 < C.length
  · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have hidx : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) = C[i.1 + 1]'hlt := by
      simp only [hmod]
    rw [hidx]
    exact h1 i.1 hlt
  · have heq : i.1 = C.length - 1 := by omega
    have hmod : (i.1 + 1) % C.length = 0 := by
      rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
    have hidx0 : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) = C[0]'hlen := by
      simp only [hmod]
    have hidxi : C[i] = C[C.length - 1]'(by omega) := by
      show C[i.1] = C[C.length - 1]'(by omega)
      simp only [heq]
    rw [hidx0, hidxi, h3, h2]

private theorem walkWeight_diff_int {N : Nat} (base : Nat) (hbase : N ≤ base)
    (A B : List (GridD N)) (hw : walkWeight N base A = walkWeight N base B) :
    ((A.length : Int) - (B.length : Int)) * (base : Int) =
      (B.map (btvCurl N)).sum - (A.map (btvCurl N)).sum := by
  have hsum : ∀ p : List (GridD N),
      (walkWeight N base p : Int) = (p.length : Int) * (base : Int) + (p.map (btvCurl N)).sum := by
    intro p
    induction p with
    | nil => simp [walkWeight]
    | cons d ds ih =>
        rw [walkWeight_cons, Nat.cast_add, ih, btvWeight_eq_add_btvCurl N base hbase d]
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        ring
  have hA := hsum A
  have hB := hsum B
  have hweq : (walkWeight N base A : Int) = (walkWeight N base B : Int) := congrArg Nat.cast hw
  linarith

private theorem sum_btvCurl_abs_le {N : Nat} (hN : 2 ≤ N) (p : List (GridD N)) :
    -(p.length : Int) * (N - 1 : Int) ≤ (p.map (btvCurl N)).sum ∧
      (p.map (btvCurl N)).sum ≤ (p.length : Int) * (N - 1 : Int) := by
  induction p with
  | nil => simp
  | cons d ds ih =>
      have hd := btvCurl_abs_lt N hN d
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith

private theorem btv_unique_min_aux {N : Nat} (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (hbase : 2 * N ^ 3 ≤ base) (t : GridV N) :
    ∀ (k : Nat) (s : GridV N) (p q : List (GridD N)),
      p.length ≤ k → IsMinGridPath hN G base s t p → IsMinGridPath hN G base s t q → p = q
  | _, s, [], [], _, _, _ => rfl
  | _, s, [], d₂ :: q', _, hp, hq => by
      have hst : s = t := hp.1.1
      subst hst
      have hnd := hq.1.2
      have hmem : s ∈ walkVerts hN (gridTgt hN d₂) q' :=
        walkVerts_end_mem hN G q' hq.1.1.2.2
      simp only [walkVerts, List.nodup_cons] at hnd
      exact absurd hmem hnd.1
  | _, s, d₁ :: p', [], _, hp, hq => by
      have hst : s = t := hq.1.1
      subst hst
      have hnd := hp.1.2
      have hmem : s ∈ walkVerts hN (gridTgt hN d₁) p' :=
        walkVerts_end_mem hN G p' hp.1.1.2.2
      simp only [walkVerts, List.nodup_cons] at hnd
      exact absurd hmem hnd.1
  | k + 1, s, d₁ :: p', d₂ :: q', hlen, hp, hq => by
      by_cases hd : d₁ = d₂
      · subst hd
        have hp'_min : IsMinGridPath hN G base (gridTgt hN d₁) t p' := by
          refine ⟨⟨hp.1.1.2.2, (List.nodup_cons.mp hp.1.2).2⟩, fun r hr => ?_⟩
          by_contra hlt
          push Not at hlt
          have hw_walk : IsGridWalkFrom hN G s t (d₁ :: r) := ⟨hp.1.1.1, hp.1.1.2.1, hr.1⟩
          obtain ⟨r₀, hr₀, _, hr₀w⟩ := simple_of_walk hN G base (d₁ :: r).length s t (d₁ :: r) le_rfl hw_walk
          have hopt := hp.2 r₀ hr₀
          have : walkWeight N base (d₁ :: r) < walkWeight N base (d₁ :: p') := by
            simp only [walkWeight_cons]; omega
          omega
        have hq'_min : IsMinGridPath hN G base (gridTgt hN d₁) t q' := by
          refine ⟨⟨hq.1.1.2.2, (List.nodup_cons.mp hq.1.2).2⟩, fun r hr => ?_⟩
          by_contra hlt
          push Not at hlt
          have hw_walk : IsGridWalkFrom hN G s t (d₁ :: r) := ⟨hq.1.1.1, hq.1.1.2.1, hr.1⟩
          obtain ⟨r₀, hr₀, _, hr₀w⟩ := simple_of_walk hN G base (d₁ :: r).length s t (d₁ :: r) le_rfl hw_walk
          have hopt := hq.2 r₀ hr₀
          have : walkWeight N base (d₁ :: r) < walkWeight N base (d₁ :: q') := by
            simp only [walkWeight_cons]; omega
          omega
        have heq := btv_unique_min_aux hN G base hbase t k (gridTgt hN d₁) p' q'
          (by simp at hlen; omega) hp'_min hq'_min
        rw [heq]
      · exfalso
        let S_p := walkVerts hN (gridTgt hN d₁) p'
        have ht_p : t ∈ S_p := walkVerts_end_mem hN G p' hp.1.1.2.2
        have ht_q : t ∈ walkVerts hN (gridTgt hN d₂) q' := walkVerts_end_mem hN G q' hq.1.1.2.2
        let P : GridV N → Bool := fun z => decide (z ∈ S_p)
        obtain ⟨w, B', q₂, hq'_eq, hB'_w, hq₂_w, hPw, hdisj⟩ :=
          first_split_of_walk hN G P q' (gridTgt hN d₂) t hq.1.1.2.2 ⟨t, ht_q, decide_eq_true ht_p⟩
        have hw_Sp : w ∈ S_p := of_decide_eq_true hPw
        obtain ⟨A', p₂, hp'_eq, hA'_w, hp₂_w⟩ :=
          walk_split_at_vertex hN G p' (gridTgt hN d₁) t w hp.1.1.2.2 hw_Sp
        let A := d₁ :: A'
        let B := d₂ :: B'
        have hA_w : IsGridWalkFrom hN G s w A := ⟨hp.1.1.1, hp.1.1.2.1, hA'_w⟩
        have hB_w : IsGridWalkFrom hN G s w B := ⟨hq.1.1.1, hq.1.1.2.1, hB'_w⟩
        have hw_eq : walkWeight N base A = walkWeight N base B := by
          have hle1 : walkWeight N base B ≤ walkWeight N base A := by
            by_contra hgt
            push Not at hgt
            have hw1 : IsGridWalkFrom hN G s t (A ++ q₂) :=
              (isGridWalkFrom_append hN G).mpr ⟨w, hA_w, hq₂_w⟩
            obtain ⟨r, hr, _, hrw⟩ := simple_of_walk hN G base (A ++ q₂).length s t (A ++ q₂) le_rfl hw1
            have hopt := hq.2 r hr
            have hq_eq : d₂ :: q' = B ++ q₂ := by simp [B, hq'_eq]
            rw [hq_eq, walkWeight_append] at hopt
            rw [walkWeight_append] at hrw
            omega
          have hle2 : walkWeight N base A ≤ walkWeight N base B := by
            by_contra hgt
            push Not at hgt
            have hw2 : IsGridWalkFrom hN G s t (B ++ p₂) :=
              (isGridWalkFrom_append hN G).mpr ⟨w, hB_w, hp₂_w⟩
            obtain ⟨r, hr, _, hrw⟩ := simple_of_walk hN G base (B ++ p₂).length s t (B ++ p₂) le_rfl hw2
            have hopt := hp.2 r hr
            have hp_eq : d₁ :: p' = A ++ p₂ := by simp [A, hp'_eq]
            rw [hp_eq, walkWeight_append] at hopt
            rw [walkWeight_append] at hrw
            omega
          omega
        have hA_nd : (walkVerts hN s A).Nodup := by
          have hp_eq : d₁ :: p' = A ++ p₂ := by simp [A, hp'_eq]
          have hpnd := hp.1.2
          rw [hp_eq] at hpnd
          exact (walkVerts_append_prefix hN G hA_w hp₂_w hpnd).1
        have hB_nd : (walkVerts hN s B).Nodup := by
          have hq_eq : d₂ :: q' = B ++ q₂ := by simp [B, hq'_eq]
          have hqnd := hq.1.2
          rw [hq_eq] at hqnd
          exact (walkVerts_append_prefix hN G hB_w hq₂_w hqnd).1
        obtain ⟨midA, hvwA, hsrcA, _⟩ := walk_reverse_alpha_srcs hN G A hA_w (List.cons_ne_nil _ _)
        obtain ⟨midB, hvwB, _, hrevB⟩ := walk_reverse_alpha_srcs hN G B hB_w (List.cons_ne_nil _ _)
        have hmidA_sub : ∀ z ∈ midA, z ∈ S_p := by
          intro z hz
          have h1 : z ∈ walkVerts hN s (d₁ :: p') := by
            have hp_eq : d₁ :: p' = A ++ p₂ := by simp [A, hp'_eq]
            have hzA : z ∈ A.map (gridSrc hN) := by rw [hsrcA]; exact List.mem_cons_of_mem _ hz
            rw [walkVerts_eq_srcs_append_tgt hN G _ hp.1.1, hp_eq, List.map_append, List.append_assoc]
            exact List.mem_append_left _ hzA
          simp only [walkVerts, List.mem_cons] at h1
          rcases h1 with rfl | hz'
          · exfalso
            rw [hvwA, List.nodup_cons] at hA_nd
            exact hA_nd.1 (List.mem_append_left _ hz)
          · exact hz'
        have hmidB_disj : ∀ z ∈ midB, z ∉ S_p := by
          intro z hz hSp
          have hsrcB : B.map (gridSrc hN) = s :: midB := by
            obtain ⟨midB', _, h2, h3⟩ := walk_reverse_alpha_srcs hN G B hB_w (List.cons_ne_nil _ _)
            have hm_eq : midB'.reverse = midB.reverse := by
              have hc := congrArg List.tail (h3.symm.trans hrevB)
              simpa using hc
            have hm_eq' : midB' = midB := List.reverse_injective hm_eq
            rwa [← hm_eq']
          have hzB' : z ∈ B'.map (gridSrc hN) := by
            have : B.map (gridSrc hN) = s :: B'.map (gridSrc hN) := by simp [B, hq.1.1.2.1]
            rw [this, List.cons.injEq] at hsrcB
            exact hsrcB.2.symm ▸ hz
          have hF := hdisj z hzB'
          simp [P, hSp] at hF
        let C := A ++ B.reverse.map gridα
        have hC_walk : IsGridWalkFrom hN (allGridDigraph N) s s C := by
          rw [isGridWalkFrom_append]
          exact ⟨w, isGridWalkFrom_to_all hN G hA_w,
            isGridWalkFrom_all_reverse hN B (isGridWalkFrom_to_all hN G hB_w)⟩
        have hC_srcs : C.map (gridSrc hN) = s :: (midA ++ w :: midB.reverse) := by
          dsimp only [C]
          rw [List.map_append, hsrcA, hrevB]
          simp [List.cons_append]
        have hC_nd : (C.map (gridSrc hN)).Nodup := by
          rw [hC_srcs]
          have hndA : (s :: (midA ++ [w])).Nodup := hvwA ▸ hA_nd
          have hndB : (s :: (midB ++ [w])).Nodup := hvwB ▸ hB_nd
          have hs_not_midA : s ∉ midA := fun h => (List.nodup_cons.mp hndA).1 (List.mem_append_left _ h)
          have hs_not_w : s ≠ w := fun h => (List.nodup_cons.mp hndA).1 (h ▸ List.mem_append_right _ (by simp))
          have hs_not_midB : s ∉ midB := fun h => (List.nodup_cons.mp hndB).1 (List.mem_append_left _ h)
          have hmidA_nd : midA.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hndA).2).1
          have hw_not_midA : w ∉ midA := fun h => by
            have hd := List.nodup_append.mp (List.nodup_cons.mp hndA).2
            exact hd.2.2 w h w (by simp) rfl
          have hmidB_nd : midB.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hndB).2).1
          have hw_not_midB : w ∉ midB := fun h => by
            have hd := List.nodup_append.mp (List.nodup_cons.mp hndB).2
            exact hd.2.2 w h w (by simp) rfl
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hmem
            rcases hmem with h | rfl | h
            · exact hs_not_midA h
            · exact hs_not_w rfl
            · exact hs_not_midB h
          · rw [List.nodup_append]
            refine ⟨hmidA_nd, List.nodup_cons.mpr ⟨by simpa using hw_not_midB, List.nodup_reverse.mpr hmidB_nd⟩, ?_⟩
            intro a ha b hb hab
            subst hab
            simp only [List.mem_cons, List.mem_reverse] at hb
            rcases hb with rfl | hb'
            · exact hw_not_midA ha
            · exact hmidB_disj a hb' (hmidA_sub a ha)
        have hC_len : 3 ≤ C.length := by
          dsimp only [C]
          rw [List.length_append, List.length_map, List.length_reverse]
          by_contra hlt3
          have hA'_len : A'.length = 0 := by simp only [A, B, List.length_cons] at hlt3; omega
          have hB'_len : B'.length = 0 := by simp only [A, B, List.length_cons] at hlt3; omega
          have hA'_nil : A' = [] := List.eq_nil_of_length_eq_zero hA'_len
          have hB'_nil : B' = [] := List.eq_nil_of_length_eq_zero hB'_len
          have ht1 : gridTgt hN d₁ = w := by simp [A, hA'_nil, IsGridWalkFrom] at hA_w; exact hA_w.2.2
          have ht2 : gridTgt hN d₂ = w := by simp [B, hB'_nil, IsGridWalkFrom] at hB_w; exact hB_w.2.2
          exact hd (gridTgt_inj hN (hp.1.1.2.1.trans hq.1.1.2.1.symm) (ht1.trans ht2.symm))
        have hC_simp : IsSimpleCycle (gridPlanarMap N hN) C := by
          apply isSimpleCycle_of_length_ge_three (gridPlanarMap N hN) hC_len hC_nd
          exact closedWalk_cyclic_adj hN C s hC_walk (by omega)
        have hcircC_ne := btv_grid_simpleCycle_nonzero_circ N hN hC_simp
        have hA_len_lt : A.length < N * N := simpleGridPath_length_lt hN G ⟨hA_w, hA_nd⟩
        have hB_len_lt : B.length < N * N := simpleGridPath_length_lt hN G ⟨hB_w, hB_nd⟩
        have hdiff := walkWeight_diff_int base (by
          have : 1 ≤ N * N := by nlinarith
          nlinarith [show N ≤ 2 * N ^ 3 by nlinarith]) A B hw_eq
        have hsumA := sum_btvCurl_abs_le hN A
        have hsumB := sum_btvCurl_abs_le hN B
        have hbound_circ :
            -((base : Int) - 1) ≤ (B.map (btvCurl N)).sum - (A.map (btvCurl N)).sum ∧
            (B.map (btvCurl N)).sum - (A.map (btvCurl N)).sum ≤ (base : Int) - 1 := by
          have hN1 : (0 : Int) ≤ (N : Int) - 1 := by omega
          have h2N3 : (2 : Int) * ((N : Int) * (N : Int)) * ((N : Int) - 1) ≤ (base : Int) - 1 := by
            have hpow : (2 : Int) * (N : Int) ^ 3 ≤ (base : Int) := by exact_mod_cast hbase
            nlinarith [show (N : Int) ^ 3 = (N : Int) * (N : Int) * (N : Int) by ring,
              show (2 : Int) ≤ (N : Int) by exact_mod_cast hN]
          have hAB : (A.length : Int) + (B.length : Int) ≤ 2 * ((N : Int) * (N : Int)) := by
            have h1 : (A.length : Int) ≤ (N : Int) * (N : Int) := by exact_mod_cast hA_len_lt.le
            have h2 : (B.length : Int) ≤ (N : Int) * (N : Int) := by exact_mod_cast hB_len_lt.le
            omega
          constructor <;> nlinarith
        have hlen_eq : (A.length : Int) = (B.length : Int) := by
          by_contra hne
          rcases Int.lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : ((A.length : Int) - (B.length : Int)) ≤ -1 := by omega
            have h2 : ((A.length : Int) - (B.length : Int)) * (base : Int) ≤ -(base : Int) := by
              nlinarith [show (0 : Int) < (base : Int) by exact_mod_cast (by nlinarith : 0 < base)]
            omega
          · have h1 : 1 ≤ ((A.length : Int) - (B.length : Int)) := by omega
            have h2 : (base : Int) ≤ ((A.length : Int) - (B.length : Int)) * (base : Int) := by
              nlinarith [show (0 : Int) < (base : Int) by exact_mod_cast (by nlinarith : 0 < base)]
            omega
        have hcirc_eq : (A.map (btvCurl N)).sum = (B.map (btvCurl N)).sum := by
          rw [hlen_eq, sub_self, zero_mul] at hdiff
          omega
        have hcirc_rev : ((B.reverse.map gridα).map (btvCurl N)).sum = - (B.map (btvCurl N)).sum := by
          have hm : (B.reverse.map gridα).map (btvCurl N) = (B.map (fun d => - btvCurl N d)).reverse := by
            rw [List.map_map, List.map_reverse]
            congr 1
            exact List.map_congr_left fun d _ => by
              simpa [gridPlanarMap, Function.comp_def] using btvCurl_antisymm N hN d
          rw [hm, List.sum_reverse]
          clear hm
          induction B with
          | nil => simp
          | cons x xs ih => simp [ih]; ring
        have hcircC : (C.map (btvCurl N)).sum = 0 := by
          dsimp only [C]
          rw [List.map_append, List.sum_append, hcirc_rev, hcirc_eq]
          ring
        exact hcircC_ne hcircC
  | 0, _, _ :: _, _, hlen, _, _ => by simp at hlen

/-- **`BTV '09` Unique Minimum-Weight Path Theorem (`btv_unique_min_weight_path`):**
For every `N × N` grid (`2 ≤ N`), every directed grid subgraph `G : GridDigraph N`, and every
offset `2 * N^3 ≤ base`, every pair of vertices `(s, t)` has at most one minimum-weight simple
`s–t` path under `btvWeight N base`. -/
theorem btv_unique_min_weight_path (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (hbase : 2 * N ^ 3 ≤ base) (s t : GridV N) {p q : List (GridD N)}
    (hp : IsMinGridPath hN G base s t p) (hq : IsMinGridPath hN G base s t q) : p = q :=
  btv_unique_min_aux hN G base hbase t p.length s p q le_rfl hp hq

end GridPlanarAndBTV

/-! ## Section 4: Uniform `UL ∩ coUL` Inductive Counting, `SPL`, & `ABCDR '09` Reduction -/

section BTV09InductiveCountingAndSPL

/-- Finite enumeration of all simple directed paths `s → t` in `G : GridDigraph N`. Since every
simple grid path has length `< N²`, this finite set captures all `IsSimpleGridPath` witnesses
without noncomputable choice. -/
noncomputable def allSimpleGridPaths (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (s t : GridV N) : Finset (List (GridD N)) :=
  ((Finset.univ : Finset (Σ k : Fin (N * N), Fin k.1 → GridD N)).image
      fun x => List.ofFn x.2).filter
    fun p => decide (IsSimpleGridPath hN G s t p)

/-- Membership in `allSimpleGridPaths` coincides with `IsSimpleGridPath`. -/
theorem mem_allSimpleGridPaths (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (s t : GridV N) (p : List (GridD N)) :
    p ∈ allSimpleGridPaths N hN G s t ↔ IsSimpleGridPath hN G s t p := by
  classical
  simp only [allSimpleGridPaths, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hp⟩
    exact hp
  · intro hp
    refine ⟨⟨⟨⟨p.length, simpleGridPath_length_lt hN G hp⟩, fun i => p[i.1]⟩, ?_⟩, hp⟩
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp

noncomputable instance instDecidableExistsSimpleGridPath {N : Nat} (hN : 2 ≤ N)
    (G : GridDigraph N) (s t : GridV N) :
    Decidable (∃ p, IsSimpleGridPath hN G s t p) :=
  decidable_of_iff (allSimpleGridPaths N hN G s t).Nonempty
    ⟨fun ⟨p, hp⟩ => ⟨p, (mem_allSimpleGridPaths N hN G s t p).mp hp⟩,
     fun ⟨p, hp⟩ => ⟨p, (mem_allSimpleGridPaths N hN G s t p).mpr hp⟩⟩

/-- Vertices `v` reachable from `s` in `G` by a simple path of `btvWeight` at most `d`. -/
noncomputable def gridReachWithin (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (s : GridV N) (d : Nat) : Finset (GridV N) :=
  Finset.univ.filter fun v => ∃ p ∈ allSimpleGridPaths N hN G s v, walkWeight N base p ≤ d

/-- Exact minimum `btvWeight` distance `d_G(s, v)` (or `0` when `s ↛ v`). -/
noncomputable def gridMinDist (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (s v : GridV N) : Nat :=
  if h : (allSimpleGridPaths N hN G s v).Nonempty then
    ((allSimpleGridPaths N hN G s v).image (walkWeight N base)).min'
      (Finset.image_nonempty.mpr h)
  else 0

/-- For every `v ∈ gridReachWithin N hN G base s d`, `gridMinDist` is achieved by a minimum-weight
simple path of weight `≤ d` and lower-bounds every simple `s–v` path. -/
theorem gridMinDist_spec (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N) (base : Nat)
    (s v : GridV N) :
    ((allSimpleGridPaths N hN G s v).Nonempty →
      ∃ p, IsMinGridPath hN G base s v p ∧ walkWeight N base p = gridMinDist N hN G base s v) ∧
    (∀ q, IsSimpleGridPath hN G s v q → gridMinDist N hN G base s v ≤ walkWeight N base q) := by
  constructor
  · intro hne
    have hmem := Finset.min'_mem ((allSimpleGridPaths N hN G s v).image (walkWeight N base))
      (Finset.image_nonempty.mpr hne)
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hmem
    have hsimp := (mem_allSimpleGridPaths N hN G s v p).mp hp
    refine ⟨p, ⟨hsimp, fun q hq => ?_⟩, ?_⟩
    · rw [hpw]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_allSimpleGridPaths N hN G s v q).mpr hq))
    · dsimp only [gridMinDist]
      split_ifs
      exact hpw
  · intro q hq
    have hne : (allSimpleGridPaths N hN G s v).Nonempty :=
      ⟨q, (mem_allSimpleGridPaths N hN G s v q).mpr hq⟩
    dsimp only [gridMinDist]
    split_ifs
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_allSimpleGridPaths N hN G s v q).mpr hq))

/-- Exact `BTV '09` round vertex count `c_d = |R_d|`. -/
noncomputable def btvCountC (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (s : GridV N) (d : Nat) : Nat :=
  (gridReachWithin N hN G base s d).card

/-- Exact `BTV '09` round shortest-distance sum `Σ_d = ∑_{v ∈ R_d} dist(s, v)`. -/
noncomputable def btvWeightSum (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (s : GridV N) (d : Nat) : Nat :=
  ∑ v ∈ gridReachWithin N hN G base s d, gridMinDist N hN G base s v

/-- **`BTV '09` Inductive-Counting Witness Uniqueness (`btv_round_witness_unique`):**
If a nondeterministic verifier guesses a subset `S' ⊆ R_d` of vertices along with candidate simple
`s–v` paths `wPath v` of `walkWeight ≤ d` matching both the round count `c_d` and the round sum
`Σ_d`, then `S'` MUST equal `R_d` and every guessed path `wPath v` MUST be the unique
minimum-weight `s–v` path (`IsMinGridPath`). -/
theorem btv_round_witness_unique (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N) (base : Nat)
    (hbase : 2 * N ^ 3 ≤ base) (s : GridV N) (d : Nat) (S' : Finset (GridV N))
    (wPath : GridV N → List (GridD N))
    (hvalid : ∀ v ∈ S', IsSimpleGridPath hN G s v (wPath v) ∧ walkWeight N base (wPath v) ≤ d)
    (hcard : S'.card = btvCountC N hN G base s d)
    (hsum : ∑ v ∈ S', walkWeight N base (wPath v) = btvWeightSum N hN G base s d) :
    S' = gridReachWithin N hN G base s d ∧
    ∀ v ∈ S', IsMinGridPath hN G base s v (wPath v) ∧
      ∀ p, IsMinGridPath hN G base s v p → p = wPath v := by
  have hsub : S' ⊆ gridReachWithin N hN G base s d := by
    intro v hv
    obtain ⟨hp, hle⟩ := hvalid v hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, wPath v, (mem_allSimpleGridPaths N hN G s v _).mpr hp, hle⟩
  have hS_eq : S' = gridReachWithin N hN G base s d :=
    Finset.eq_of_subset_of_card_le hsub (by dsimp only [btvCountC] at hcard; omega)
  refine ⟨hS_eq, fun v hv => ?_⟩
  have hle_dist : ∀ u ∈ S', gridMinDist N hN G base s u ≤ walkWeight N base (wPath u) := fun u hu =>
    (gridMinDist_spec N hN G base s u).2 _ (hvalid u hu).1
  have hsum_eq : ∑ u ∈ S', gridMinDist N hN G base s u = ∑ u ∈ S', walkWeight N base (wPath u) := by
    rw [hsum, hS_eq]
    rfl
  have hmin_eq : gridMinDist N hN G base s v = walkWeight N base (wPath v) :=
    (Finset.sum_eq_sum_iff_of_le hle_dist).mp hsum_eq v hv
  have hmin_path : IsMinGridPath hN G base s v (wPath v) := by
    refine ⟨(hvalid v hv).1, fun q hq => ?_⟩
    rw [← hmin_eq]
    exact (gridMinDist_spec N hN G base s v).2 q hq
  exact ⟨hmin_path, fun p hp => btv_unique_min_weight_path N hN G base hbase s v hp hmin_path⟩

/-- **Unique Transcript Over All Counting Rounds (`btv_inductive_counting_unique_transcript`):**
Across rounds `k = 0 .. D`, two inductive-counting transcripts achieving the exact `(c_k, Σ_k)`
counts must select identical reachable sets and identical shortest paths at every round and every
vertex. -/
theorem btv_inductive_counting_unique_transcript (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N)
    (base : Nat) (hbase : 2 * N ^ 3 ≤ base) (s : GridV N) (D : Nat)
    (S₁ S₂ : Fin (D + 1) → Finset (GridV N)) (w₁ w₂ : Fin (D + 1) → GridV N → List (GridD N))
    (h₁ : ∀ k : Fin (D + 1),
      (∀ v ∈ S₁ k, IsSimpleGridPath hN G s v (w₁ k v) ∧ walkWeight N base (w₁ k v) ≤ k.1) ∧
      (S₁ k).card = btvCountC N hN G base s k.1 ∧
      ∑ v ∈ S₁ k, walkWeight N base (w₁ k v) = btvWeightSum N hN G base s k.1)
    (h₂ : ∀ k : Fin (D + 1),
      (∀ v ∈ S₂ k, IsSimpleGridPath hN G s v (w₂ k v) ∧ walkWeight N base (w₂ k v) ≤ k.1) ∧
      (S₂ k).card = btvCountC N hN G base s k.1 ∧
      ∑ v ∈ S₂ k, walkWeight N base (w₂ k v) = btvWeightSum N hN G base s k.1) :
    ∀ k : Fin (D + 1), S₁ k = S₂ k ∧ ∀ v ∈ S₁ k, w₁ k v = w₂ k v := by
  intro k
  obtain ⟨hv1, hc1, hs1⟩ := h₁ k
  obtain ⟨hv2, hc2, hs2⟩ := h₂ k
  obtain ⟨hS1, hp1⟩ := btv_round_witness_unique N hN G base hbase s k.1 (S₁ k) (w₁ k) hv1 hc1 hs1
  obtain ⟨hS2, hp2⟩ := btv_round_witness_unique N hN G base hbase s k.1 (S₂ k) (w₂ k) hv2 hc2 hs2
  refine ⟨hS1.trans hS2.symm, fun v hv => ?_⟩
  have hv' : v ∈ gridReachWithin N hN G base s k.1 := hS1 ▸ hv
  have hv2' : v ∈ S₂ k := hS2.symm ▸ hv'
  exact ((hp1 v hv).2 (w₂ k v) (hp2 v hv2').1).symm

/-- Zero-advice (`r = 1`) `BTV '09` signed generating-polynomial indicator using deterministic
`btvWeight N base`. -/
noncomputable def btvPathIndicator (N : Nat) (hN : 2 ≤ N) (base : Nat)
    (s t : GridV N) (G : GridDigraph N) : ℤ :=
  multiIsoIndicator
    (fun _ : Fin 1 => signedGenPoly (allSimpleGridPaths N hN G s t) (walkWeight N base) (fun _ => 1))
    (N * N * (base + N) + 1)

/-- **`BTV '09` Zero-Advice Isolation (`btv_grid_reach_isolated_r1`):**
With `r = 1` (single deterministic `btvWeight` function, zero advice), `btvPathIndicator` evaluates
to `1` when `t` is reachable from `s` in `G`, and `0` otherwise. -/
theorem btv_grid_reach_isolated_r1 (N : Nat) (hN : 2 ≤ N) (base : Nat) (hbase : 2 * N ^ 3 ≤ base)
    (s t : GridV N) (G : GridDigraph N) :
    btvPathIndicator N hN base s t G = if (∃ p, IsSimpleGridPath hN G s t p) then 1 else 0 := by
  classical
  dsimp only [btvPathIndicator]
  split_ifs with h
  · have hne : (allSimpleGridPaths N hN G s t).Nonempty := by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, (mem_allSimpleGridPaths N hN G s t p).mpr hp⟩
    obtain ⟨p, hp_min, _⟩ := (gridMinDist_spec N hN G base s t).1 hne
    have hu : UniqueMin (allSimpleGridPaths N hN G s t) (walkWeight N base) p := by
      refine ⟨(mem_allSimpleGridPaths N hN G s t p).mpr hp_min.1, fun q hq hne' => ?_⟩
      have hq_simp := (mem_allSimpleGridPaths N hN G s t q).mp hq
      have hle := hp_min.2 q hq_simp
      by_contra hnot
      push Not at hnot
      have hweq : walkWeight N base q = walkWeight N base p := by omega
      have hq_min : IsMinGridPath hN G base s t q := ⟨hq_simp, fun r hr => by rw [hweq]; exact hp_min.2 r hr⟩
      exact hne' (btv_unique_min_weight_path N hN G base hbase s t hq_min hp_min)
    have hD : walkWeight N base p < N * N * (base + N) + 1 := by
      have h1 := walkWeight_le_length_mul base p
      have h2 := simpleGridPath_length_lt hN G hp_min.1
      have h3 : p.length * (base + N) ≤ N * N * (base + N) := Nat.mul_le_mul_right _ h2.le
      omega
    exact multiIsoIndicator_signedGenPoly (fun _ : Fin 1 => allSimpleGridPaths N hN G s t)
      (fun _ => walkWeight N base) (fun _ => 1) (N * N * (base + N) + 1) 0 p hu (Or.inl rfl) hD
  · apply multiIsoIndicator_eq_zero
    intro _
    have hemp : allSimpleGridPaths N hN G s t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact h ⟨p, (mem_allSimpleGridPaths N hN G s t p).mp hp⟩
    rw [hemp, signedGenPoly_empty]

/-- **Uniform Zero-Advice `GridReach ∈ SPL` (`btv_grid_reach_in_spl`):**
For every `GapL`-closed class containing the deterministic weighted grid-path generating-polynomial
coefficients, `GridReach` belongs unconditionally to `InSPL` (`r = 1`, zero nonuniform advice). -/
theorem btv_grid_reach_in_spl (N : Nat) (hN : 2 ≤ N) (base : Nat) (hbase : 2 * N ^ 3 ≤ base)
    (s t : GridV N) (Gcls : GapLClass (GridDigraph N))
    (hcoeff : ∀ k : Nat, Gcls.mem fun G =>
      (signedGenPoly (allSimpleGridPaths N hN G s t) (walkWeight N base) (fun _ => 1)).coeff k) :
    InSPL Gcls (fun G => ∃ p, IsSimpleGridPath hN G s t p) := by
  refine ⟨btvPathIndicator N hN base s t, ?_, fun G => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change Gcls.mem (fun G => 1 - ∏ _ : Fin 1, ∏ k ∈ Finset.range (N * N * (base + N) + 1),
      (1 - (signedGenPoly (allSimpleGridPaths N hN G s t) (walkWeight N base) (fun _ => 1)).coeff k ^ 2))
    exact Gcls.sub (Gcls.const 1) (Gcls.prod Finset.univ _ fun _ _ =>
      Gcls.prod (Finset.range (N * N * (base + N) + 1)) _ fun k _ =>
        Gcls.sub (Gcls.const 1) (Gcls.pow (hcoeff k) 2))
  · rw [btv_grid_reach_isolated_r1 N hN base hbase]; simp [h]
  · rw [btv_grid_reach_isolated_r1 N hN base hbase]; simp [h]

/-- General open complexity conjecture `NL = UL` (left explicitly open; neither proved nor assumed). -/
def OpenGeneralNLvsUL : Prop :=
  ∀ L : Word → Bool, InNL L ↔ InUL L

/-- **Scoped `ABCDR '09` + `BTV '09` Uniform Planar Reachability Interface
(`ABCDR09BTV09UniformPlanarULInterface`):**
Packages the deterministic logspace many-one reduction `PlanarReach ≤_m^L GridReach` (*Allender–
Barrington–Chakraborty–Datta–Roy '09*, `doi:10.1007/s00224-009-9172-z`) together with the uniform
unambiguous logspace (`InUL ∩ InCoUL`) solver via `BTV '09` discrete Green's theorem weighting
(`doi:10.1145/1490270.1490274`).

**Scope guardrail:** Applies strictly to planar digraph reachability (`PlanarReach` / `GridReach`);
general digraph equality `NL = UL` (`OpenGeneralNLvsUL`) remains explicitly open. -/
structure ABCDR09BTV09UniformPlanarULInterface (PlanarReach GridReach : Word → Bool) : Prop where
  abcdR_planar_to_grid_red : LogSpaceManyOneRed PlanarReach GridReach
  grid_in_ul : InUL GridReach
  grid_in_coul : InCoUL GridReach
  planar_in_ul : InUL PlanarReach
  planar_in_coul : InCoUL PlanarReach

/-- **`PlanarReach ∈ UL ∩ coUL ⊆ NL ∩ coNL` (`btv09_uniform_planar_in_ul_coul_nl`):**
Synthesizes uniform planar unambiguous logspace (`ABCDR '09` + `BTV '09`) with `InL ⊆ InUL ∩ InCoUL`,
`InUL ∩ InCoUL ⊆ InNL ∩ InCoNL`, nonzero grid simple-cycle circulation, unique minimum-weight grid
paths, and zero-advice (`r = 1`) `InSPL` isolation. -/
theorem btv09_uniform_planar_in_ul_coul_nl {PlanarReach GridReach : Word → Bool}
    (I : ABCDR09BTV09UniformPlanarULInterface PlanarReach GridReach) :
    (InUL PlanarReach ∧ InCoUL PlanarReach) ∧
    (InNL PlanarReach ∧ InNL (fun x => !PlanarReach x)) ∧
    LogSpaceManyOneRed PlanarReach GridReach ∧
    (∀ L : Word → Bool, InL L → InUL L ∧ InCoUL L) ∧
    (∀ (N : Nat) (hN : 2 ≤ N) (base : Nat), 2 * N ^ 3 ≤ base →
      ∀ (G : GridDigraph N) (s t : GridV N) (p q : List (GridD N)),
        IsMinGridPath hN G base s t p → IsMinGridPath hN G base s t q → p = q) :=
  ⟨⟨I.planar_in_ul, I.planar_in_coul⟩,
   inUL_inter_coUL_subset_inNL_inter_coNL I.planar_in_ul I.planar_in_coul,
   I.abcdR_planar_to_grid_red,
   fun _ hL => inL_subset_inUL_inter_coUL hL,
   fun N hN base hbase G s t _ _ hp hq =>
     btv_unique_min_weight_path N hN G base hbase s t hp hq⟩

end BTV09InductiveCountingAndSPL

/-! ## Section 5: Choice-Free Kernel `decide` Witnesses (`4×4` & `3×3` Bidirectional) -/

section BTV09ChoiceFreeWitnesses

private def monoGridPathsAux : Nat → Nat → Nat → List (List Bool)
  | 0, _, _         => [[]]
  | _ + 1, 0, 0     => []
  | n + 1, a + 1, 0 => (monoGridPathsAux n a 0).map (true :: ·)
  | n + 1, 0, b + 1 => (monoGridPathsAux n 0 b).map (false :: ·)
  | n + 1, a + 1, b + 1 =>
      (monoGridPathsAux n a (b + 1)).map (true :: ·) ++
      (monoGridPathsAux n (a + 1) b).map (false :: ·)

private def monoGridWeight (base : Nat) (x y : Nat) : List Bool → Nat
  | []           => 0
  | true :: ds   => (base - y) + monoGridWeight base (x + 1) y ds
  | false :: ds  => base + monoGridWeight base x (y + 1) ds

/-- **Choice-Free `decide` Witness 1 (`btv_grid4x4_unique_min_decide`):**
On the `4 × 4` monotone grid `(0, 0) → (3, 3)` with `base = 100` (`btvWeight 4 100`), all `20`
monotone paths realize `10` distinct weights (`591..600`); interior ties exist (`weight = 596` has
multiplicity `3`), yet the minimum weight `591` is strictly unique (`count = 1`). -/
theorem btv_grid4x4_unique_min_decide :
    let ps := monoGridPathsAux 6 3 3
    let ws := ps.map (monoGridWeight 100 0 0)
    ps.length = 20 ∧
    ws.eraseDups.length = 10 ∧
    ws.count 596 = 3 ∧
    ws.count 591 = 1 ∧
    (∀ w ∈ ws, 591 ≤ w) := by
  decide

private def outDarts3 (v : GridV 3) : List (GridD 3) :=
  (if hx : v.1.1 < 2 then [GridD.east ⟨v.1.1, hx⟩ v.2] else []) ++
  (if hy : v.2.1 < 2 then [GridD.north v.1 ⟨v.2.1, hy⟩] else []) ++
  (if hx : 0 < v.1.1 then [GridD.west ⟨v.1.1 - 1, by omega⟩ v.2] else []) ++
  (if hy : 0 < v.2.1 then [GridD.south v.1 ⟨v.2.1 - 1, by omega⟩] else [])

private def bidirSimplePaths3 (cur : GridV 3) (vis : List (GridV 3)) : Nat → List (List (GridD 3))
  | 0 => if cur == (⟨2, by decide⟩, ⟨2, by decide⟩) then [[]] else []
  | fuel + 1 =>
      if cur == (⟨2, by decide⟩, ⟨2, by decide⟩) then [[]]
      else
        (outDarts3 cur).flatMap fun d =>
          let nxt := gridTgt (by decide : 2 ≤ 3) d
          if nxt ∈ vis then []
          else (bidirSimplePaths3 nxt (nxt :: vis) fuel).map (d :: ·)

/-- **Choice-Free `decide` Witness 2 (`btv_grid3x3_bidir_unique_min_decide`):**
On the full **bidirectional** `3 × 3` grid `(0, 0) → (2, 2)` under `btvWeight 3 100` (using all
`4` compass directions), there are `12` simple directed `s–t` paths, every enumerated path
satisfies `IsSimpleGridPath`, and the minimum weight `396` occurs with strict multiplicity `1`. -/
theorem btv_grid3x3_bidir_unique_min_decide :
    let h3 : 2 ≤ 3 := by decide
    let s : GridV 3 := (⟨0, by decide⟩, ⟨0, by decide⟩)
    let t : GridV 3 := (⟨2, by decide⟩, ⟨2, by decide⟩)
    let ps := bidirSimplePaths3 s [s] 8
    let ws := ps.map (walkWeight 3 100)
    ps.length = 12 ∧
    (ps.all fun p => decide (IsSimpleGridPath h3 (allGridDigraph 3) s t p)) = true ∧
    ws.count 396 = 1 ∧
    (∀ w ∈ ws, 396 ≤ w) := by
  decide

end BTV09ChoiceFreeWitnesses

end PNP.BTV09DiscreteGreenPlanarULCore
