/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.Hall.Finite
import PNP.NordstromClauseSpaceProjectionEngine
import PNP.BSNSubstitutionPebblingCore

/-!
# Universal Ben-Sasson–Nordström Clause-Space-to-Black–White Pebbling Projection

Formalizes the universal clause-space projection theorem of Ben-Sasson and Nordström (*FOCS 2008*,
`doi:10.1109/focs.2008.42`; Nordström, *LMCS 2013*, `doi:10.2168/lmcs-9(3:15)2013`): for EVERY
fan-in-2 DAG `G : PebDAG` and EVERY non-authoritarian Boolean gadget `f : (Fin k → Bool) → Bool`
(`IsNonAuthoritarian f`, equivalently `IsNonForcing 1 f`), any blackboard resolution refutation of
the generalized substituted pebbling formula `pebSubstCNF G f` using `s` clauses of blackboard space
projects to a valid Black–White pebbling trace of `G` with peak pebble count at most `s + 3`.

## Main Results

- `SatSubst`, `satSubst_nil`, `satSubst_empty_of_mem_nil`: semantic projection of blackboard clause
  configurations over `k * G.numVerts` variables onto DAG vertex truth assignments `Fin G.numVerts → Bool`.
- `satSubst_hall_local`: Hall's Marriage Theorem locality lemma for arbitrary `IsNonAuthoritarian f`
  and arbitrary clause lists `M`, yielding a vertex support `S` of cardinality at most
  `cfgResClauseSpace M` on which `SatSubst G k f M` depends.
- `resConfig_pebSubst_step_sound` & `pebSubstCNF_clauseSpace_to_bwPebble_of_support`: step-soundness
  and Horn-closure inner-approximation compilation through `HornSupportRefutation G`.
- `bsn_nonAuth_bwPebTrace`, `bsn_nonAuth_clauseSpace_ge_bwPeb`, `bsn_nonAuth_resSpace_ge_bwPeb`,
  `bsn_nonAuth_dagRes_size_ge_bwPeb`: universal lower bounds `bwPebCost G ≤ space + 3` for all
  `IsNonAuthoritarian f`, instantiated concretely for `xorGadget`, `xnorGadget`, `eq2Gadget`, and
  `maj3Gadget`.
- `idGadget_const_clauseSpace`, `singleCubeGadget_const_clauseSpace`, `and2Gadget_const_clauseSpace`,
  `dictator2Gadget_const_clauseSpace`, and `authoritarian_collapses_space`: tightness and contrast
  showing concrete authoritarian gadgets collapse `pebSubstCNF G f` to `O(1)` clause space on EVERY
  `PebDAG`, while noting that `or2Gadget` (`pebOR2CNF`) remains hard in clause space.
-/

namespace PNP.BSNUniversalSpaceProjectionCore

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.ResolutionBlackboardSpaceCore
open PNP.NordstromClauseSpaceProjectionEngine
open PNP.BSNSubstitutionPebblingCore

/-! ## Section 1: Semantic Projection `SatSubst` and General Hall Locality -/

/-- Set of DAG vertices mentioned by literals in a deduplicated clause `s` over `k * G.numVerts`. -/
def clauseSetVertsSubst {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (s : Finset (Lit (k * G.numVerts))) : Finset (Fin G.numVerts) :=
  s.image (fun lt => substVertOf hk lt.var)

/-- Semantic `f`-substituted projection of a clause list `M` over `k * G.numVerts` variables:
vertex truth vectors `z : Fin G.numVerts → Bool` realizable by some `α` satisfying every clause
in `M` with `substVal f α v = z v` at every vertex `v`. -/
def SatSubst {G : PebDAG} {k : Nat} (f : (Fin k → Bool) → Bool)
    (M : List (Clause (k * G.numVerts))) : Set (Fin G.numVerts → Bool) :=
  { z | ∃ α : Assignment (k * G.numVerts),
      (∀ v, substVal f α v = z v) ∧ ∀ c ∈ M, Clause.eval c α = true }

/-- Under any surjective Boolean gadget `f` (`1 ≤ k`), the empty blackboard imposes no semantic
constraint under `SatSubst`. -/
theorem satSubst_nil_of_surj {G : PebDAG} {k : Nat} (hk : 1 ≤ k) {f : (Fin k → Bool) → Bool}
    (hsurj : ∀ y : Bool, ∃ σ : Fin k → Bool, f σ = y) :
    SatSubst (G := G) f ([] : List (Clause (k * G.numVerts))) = Set.univ := by
  classical
  ext z
  simp only [SatSubst, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  let σFor : Bool → Fin k → Bool := fun b => Classical.choose (hsurj b)
  let α : Assignment (k * G.numVerts) :=
    fun u => σFor (z (substVertOf hk u)) (substCoordOf hk u)
  refine ⟨α, fun v => ?_, fun _ h => by cases h⟩
  unfold substVal
  have hfun : (fun j : Fin k => α (substVar k v j)) = σFor (z v) := by
    funext j
    simp [α, substVertOf_substVar hk v j, substCoordOf_substVar hk v j]
  rw [hfun]
  exact Classical.choose_spec (hsurj (z v))

/-- For any non-authoritarian Boolean gadget `f`, the empty blackboard projects to `Set.univ`. -/
theorem satSubst_nil (G : PebDAG) {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) :
    SatSubst (G := G) f ([] : List (Clause (k * G.numVerts))) = Set.univ :=
  satSubst_nil_of_surj (le_trans (by decide : 1 ≤ 2) (two_le_of_isNonAuthoritarian hf))
    (isNonAuthoritarian_surj hf)

/-- Any blackboard containing the empty clause `[]` has empty `SatSubst` projection. -/
theorem satSubst_empty_of_mem_nil {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    {M : List (Clause (k * G.numVerts))} (hmem : ([] : Clause (k * G.numVerts)) ∈ M) :
    SatSubst (G := G) f M = ∅ := by
  ext z
  simp only [SatSubst, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro α _ hall
  have hfalse := hall [] hmem
  simp [Clause.eval] at hfalse

/-- **Universal Hall Locality Lemma for `SatSubst` (`satSubst_hall_local`):**
for EVERY fan-in-2 DAG `G`, EVERY arity `k`, EVERY non-authoritarian gadget `f`, and EVERY clause
configuration `M`, there exists a vertex support `S` of cardinality at most `cfgResClauseSpace M`
such that membership in `SatSubst G k f M` depends only on the coordinates in `S`. -/
theorem satSubst_hall_local {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (M : List (Clause (k * G.numVerts))) :
    ∃ S : Finset (Fin G.numVerts), S.card ≤ cfgResClauseSpace M ∧
      ∀ z z' : Fin G.numVerts → Bool,
        (∀ v ∈ S, z' v = z v) → z ∈ SatSubst (G := G) f M → z' ∈ SatSubst (G := G) f M := by
  classical
  have hk : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (two_le_of_isNonAuthoritarian hf)
  let F : Finset (Finset (Lit (k * G.numVerts))) := (M.map clauseSet).toFinset
  by_cases hnil : (∅ : Finset (Lit (k * G.numVerts))) ∈ F
  · refine ⟨∅, by simp, fun z z' _ hz => ?_⟩
    obtain ⟨α, _, hαM⟩ := hz
    simp only [F, List.mem_toFinset, List.mem_map] at hnil
    obtain ⟨c, hcM, hce⟩ := hnil
    have hfalse := hαM c hcM
    rw [Clause.eval_eq_true_iff] at hfalse
    obtain ⟨lt, hlt, _⟩ := hfalse
    have : lt ∈ (∅ : Finset (Lit (k * G.numVerts))) := hce ▸ (List.mem_toFinset.mpr hlt)
    cases this
  · let surp : Finset (Finset (Lit (k * G.numVerts))) → Int :=
      fun K => (K.card : Int) - ((K.biUnion (clauseSetVertsSubst hk)).card : Int)
    have hpow_ne : F.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset F)⟩
    obtain ⟨K, hKpow, hKmax⟩ := Finset.exists_max_image F.powerset surp hpow_ne
    have hKF : K ⊆ F := Finset.mem_powerset.mp hKpow
    let S : Finset (Fin G.numVerts) := K.biUnion (clauseSetVertsSubst hk)
    have hS_eq : S.card = (K.biUnion (clauseSetVertsSubst hk)).card := rfl
    have hS_le_K : S.card ≤ K.card := by
      have h0 := hKmax ∅ (Finset.mem_powerset.mpr (Finset.empty_subset F))
      simp only [surp, Finset.card_empty, Finset.biUnion_empty, Int.ofNat_zero, sub_self] at h0
      rw [hS_eq]
      omega
    have hS_le_M : S.card ≤ cfgResClauseSpace M :=
      le_trans hS_le_K (Finset.card_le_card hKF)
    let A : Finset (Finset (Lit (k * G.numVerts))) := F \ K
    let N' : { c : Finset (Lit (k * G.numVerts)) // c ∈ A } → Finset (Fin G.numVerts) :=
      fun c => clauseSetVertsSubst hk c.1 \ S
    have hhall : ∀ s : Finset { c // c ∈ A }, s.card ≤ (s.biUnion N').card := by
      intro s
      let J : Finset (Finset (Lit (k * G.numVerts))) := s.image Subtype.val
      have hJs : s.card = J.card :=
        (Finset.card_image_of_injective s Subtype.coe_injective).symm
      have hJA : J ⊆ A := by
        intro c hc
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
        exact x.2
      have hJF : J ⊆ F := hJA.trans Finset.sdiff_subset
      have hKJ_disj : Disjoint K J := Finset.disjoint_sdiff.mono_right hJA
      have hbi_eq : s.biUnion N' = J.biUnion (fun c => clauseSetVertsSubst hk c \ S) := by
        ext v
        simp only [Finset.mem_biUnion, N', J, Finset.mem_image]
        constructor
        · rintro ⟨⟨c, hc⟩, hmem, hv⟩
          exact ⟨c, ⟨⟨c, hc⟩, hmem, rfl⟩, hv⟩
        · rintro ⟨c, ⟨⟨d, hd⟩, hmem, rfl⟩, hv⟩
          exact ⟨⟨d, hd⟩, hmem, hv⟩
      have hS_disj : Disjoint S (s.biUnion N') := by
        rw [Finset.disjoint_left]
        intro v hvS hvJ
        rw [Finset.mem_biUnion] at hvJ
        obtain ⟨c, _, hvc⟩ := hvJ
        exact (Finset.mem_sdiff.mp hvc).2 hvS
      have hbi : (K ∪ J).biUnion (clauseSetVertsSubst hk) = S ∪ s.biUnion N' := by
        rw [hbi_eq]
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_union, S, Finset.mem_sdiff]
        constructor
        · rintro ⟨c, hc | hc, hvc⟩
          · exact Or.inl ⟨c, hc, hvc⟩
          · by_cases hvS : ∃ m ∈ K, v ∈ clauseSetVertsSubst hk m
            · exact Or.inl hvS
            · exact Or.inr ⟨c, hc, hvc, hvS⟩
        · rintro (⟨c, hc, hvc⟩ | ⟨c, hc, hvc, _⟩)
          · exact ⟨c, Or.inl hc, hvc⟩
          · exact ⟨c, Or.inr hc, hvc⟩
      have hmax := hKmax (K ∪ J) (Finset.mem_powerset.mpr (Finset.union_subset hKF hJF))
      dsimp only [surp] at hmax
      rw [Finset.card_union_of_disjoint hKJ_disj, hbi,
        Finset.card_union_of_disjoint hS_disj, hS_eq] at hmax
      rw [hJs]
      omega
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' N').mp hhall
    refine ⟨S, hS_le_M, fun z z' hagree hz => ?_⟩
    obtain ⟨α, hαz, hαM⟩ := hz
    let σForVert : Fin G.numVerts → Fin k → Bool := fun v =>
      if _hvS : v ∈ S then
        fun j => α (substVar k v j)
      else if hEx : ∃ c : { c // c ∈ A }, g c = v then
        let c := Classical.choose hEx
        have hvc : v ∈ clauseSetVertsSubst hk c.1 :=
          (Finset.mem_sdiff.mp ((Classical.choose_spec hEx) ▸ hg_mem c)).1
        have hlit : ∃ lt ∈ c.1, substVertOf hk lt.var = v := by
          simpa [clauseSetVertsSubst] using hvc
        let lt := Classical.choose hlit
        Classical.choose (isNonAuthoritarian_single hf (substCoordOf hk lt.var) lt.sign (z' v))
      else
        Classical.choose (isNonAuthoritarian_surj hf (z' v))
    let α' : Assignment (k * G.numVerts) :=
      fun u => σForVert (substVertOf hk u) (substCoordOf hk u)
    refine ⟨α', fun v => ?_, fun cl hcl => ?_⟩
    · unfold substVal
      have hblock : (fun j : Fin k => α' (substVar k v j)) = σForVert v := by
        funext j
        simp [α', substVertOf_substVar hk v j, substCoordOf_substVar hk v j]
      rw [hblock]
      dsimp only [σForVert]
      split_ifs with hvS hEx
      · exact (hαz v).trans (hagree v hvS).symm
      · let c := Classical.choose hEx
        have hvc : v ∈ clauseSetVertsSubst hk c.1 :=
          (Finset.mem_sdiff.mp ((Classical.choose_spec hEx) ▸ hg_mem c)).1
        have hlit : ∃ lt ∈ c.1, substVertOf hk lt.var = v := by
          simpa [clauseSetVertsSubst] using hvc
        let lt := Classical.choose hlit
        exact (Classical.choose_spec
          (isNonAuthoritarian_single hf (substCoordOf hk lt.var) lt.sign (z' v))).2
      · exact Classical.choose_spec (isNonAuthoritarian_surj hf (z' v))
    · have hsF : clauseSet cl ∈ F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
      by_cases hsK : clauseSet cl ∈ K
      · have hcl_agree : ∀ lt ∈ cl, α' lt.var = α lt.var := by
          intro lt hlt
          have hltS : substVertOf hk lt.var ∈ S := by
            refine Finset.mem_biUnion.mpr ⟨clauseSet cl, hsK, ?_⟩
            exact Finset.mem_image.mpr ⟨lt, List.mem_toFinset.mpr hlt, rfl⟩
          dsimp only [α', σForVert]
          simp only [hltS, ↓reduceDIte]
          rw [substVar_vert_coord hk lt.var]
        exact (Clause.eval_eq_true_iff cl α').mpr <| by
          obtain ⟨lt, hlt, hlt_ev⟩ := (Clause.eval_eq_true_iff cl α).mp (hαM cl hcl)
          refine ⟨lt, hlt, ?_⟩
          simpa [Lit.eval, hcl_agree lt hlt] using hlt_ev
      · have hsA : clauseSet cl ∈ A := Finset.mem_sdiff.mpr ⟨hsF, hsK⟩
        let c₀ : { c // c ∈ A } := ⟨clauseSet cl, hsA⟩
        let v : Fin G.numVerts := g c₀
        have hv_diff : v ∈ N' c₀ := hg_mem c₀
        have hvnotS : v ∉ S := (Finset.mem_sdiff.mp hv_diff).2
        have hEx : ∃ c : { c // c ∈ A }, g c = v := ⟨c₀, rfl⟩
        have hc_eq : Classical.choose hEx = c₀ := hg_inj (Classical.choose_spec hEx)
        have hvc : v ∈ clauseSetVertsSubst hk (Classical.choose hEx).1 :=
          (Finset.mem_sdiff.mp ((Classical.choose_spec hEx) ▸ hg_mem (Classical.choose hEx))).1
        have hlit : ∃ lt ∈ (Classical.choose hEx).1, substVertOf hk lt.var = v := by
          simpa [clauseSetVertsSubst] using hvc
        let lt := Classical.choose hlit
        have hlt_mem_ch : lt ∈ (Classical.choose hEx).1 := (Classical.choose_spec hlit).1
        have hlt_vert : substVertOf hk lt.var = v := (Classical.choose_spec hlit).2
        have hlt_mem_cl : lt ∈ cl := by
          rw [hc_eq] at hlt_mem_ch
          exact List.mem_toFinset.mp hlt_mem_ch
        have hbit : σForVert v (substCoordOf hk lt.var) = lt.sign := by
          dsimp only [σForVert]
          simp only [hvnotS, hEx, ↓reduceDIte]
          exact (Classical.choose_spec
            (isNonAuthoritarian_single hf (substCoordOf hk lt.var) lt.sign (z' v))).1
        have hval_lt : α' lt.var = lt.sign := by
          dsimp only [α']
          rw [hlt_vert]
          exact hbit
        exact (Clause.eval_eq_true_iff cl α').mpr
          ⟨lt, hlt_mem_cl, by simp [Lit.eval, hval_lt]⟩

/-! ## Section 2: Step Soundness and Universal `bwPebCost` Projection -/

/-- **Step Soundness for `SatSubst` on `pebSubstCNF G f`:**
for every `G : PebDAG` and every Boolean gadget `f : (Fin k → Bool) → Bool`, every valid
`ResConfigStep` advances `SatSubst` by weakening (`resolve`/`erase`), vertex-axiom intersection
(`pebVertAx G v`), or sink-axiom intersection (`z G.sink = false`). -/
theorem resConfig_pebSubst_step_sound {G : PebDAG} {k : Nat} (f : (Fin k → Bool) → Bool)
    {cfg : List (Clause (k * G.numVerts))} {s : ResConfigStep (k * G.numVerts)}
    (hval : s.isValid (pebSubstCNF G f) cfg = true) :
    (SatSubst (G := G) f cfg ⊆ SatSubst (G := G) f (s.next cfg)) ∨
    (∃ v : Fin G.numVerts,
      SatSubst (G := G) f cfg ∩ { z | pebVertAx G v z } ⊆ SatSubst (G := G) f (s.next cfg)) ∨
    (SatSubst (G := G) f cfg ∩ { z | z G.sink = false } ⊆ SatSubst (G := G) f (s.next cfg)) := by
  cases s with
  | download c =>
    simp only [ResConfigStep.isValid, decide_eq_true_eq] at hval
    simp only [ResConfigStep.next]
    simp only [pebSubstCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hval
    rcases hval with ⟨v, hv⟩ | hsink
    · right; left; refine ⟨v, ?_⟩
      rintro z ⟨⟨α, hαz, hαM⟩, hvz⟩
      refine ⟨α, hαz, fun cl hcl => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hcl
      rcases hcl with hcl | rfl
      · exact hαM cl hcl
      · unfold pebSubstVertexClauses at hv
        dsimp only [pebVertAx] at hvz
        cases hp : G.parents v with
        | none =>
          rw [hp] at hv hvz
          exact (pebSubstSourceClauses_eval_iff α v).mpr (by rw [hαz v]; exact hvz) cl hv
        | some uw =>
          rw [hp] at hv hvz
          exact (pebSubstInternalClauses_eval_iff α uw.1 uw.2 v).mpr
            (fun hu hw => by
              rw [hαz v]
              exact hvz ((Bool.and_eq_true _ _).mpr
                ⟨by rw [← hαz uw.1]; exact hu, by rw [← hαz uw.2]; exact hw⟩))
            cl hv
    · right; right
      rintro z ⟨⟨α, hαz, hαM⟩, hsz⟩
      refine ⟨α, hαz, fun cl hcl => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hcl
      rcases hcl with hcl | rfl
      · exact hαM cl hcl
      · exact (pebSubstSinkClauses_eval_iff α).mpr (by rw [hαz G.sink]; exact hsz) cl hsink
  | resolve v iL iR =>
    left
    intro z ⟨α, hαz, hαM⟩
    refine ⟨α, hαz, fun cl hcl => ?_⟩
    simp only [ResConfigStep.next, List.mem_append, List.mem_singleton] at hcl
    rcases hcl with hcl | rfl
    · exact hαM cl hcl
    · dsimp only [ResConfigStep.isValid] at hval
      cases hiL : cfg[iL]? with
      | none => rw [hiL] at hval; cases hval
      | some cL =>
        cases hiR : cfg[iR]? with
        | none => rw [hiL, hiR] at hval; cases hval
        | some cR =>
          have hcL : cfg.getD iL [] = cL := by
            rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiL
          have hcR : cfg.getD iR [] = cR := by
            rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiR
          rw [hcL, hcR]
          exact exactResolvent_eval_true
            (hαM cL (List.mem_of_getElem? hiL))
            (hαM cR (List.mem_of_getElem? hiR))
  | erase keep =>
    left
    simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hval
    intro z ⟨α, hαz, hαM⟩
    refine ⟨α, hαz, fun cl hcl => ?_⟩
    simp only [ResConfigStep.next, List.mem_map] at hcl
    obtain ⟨idx, hidx, rfl⟩ := hcl
    have hlt := hval.2 idx hidx
    have hget : cfg.getD idx [] = cfg[idx]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hget]
    exact hαM _ (List.getElem_mem hlt)

/-- A support-size witness for a blackboard resolution refutation
`π : ResConfigProof (pebSubstCNF G f)`: a family of vertex supports `supports t`
(`|supports t| ≤ maxSupport`) on which `SatSubst G k f` of the time-`t` blackboard depends. -/
structure SubstSupportWitness {G : PebDAG} {k : Nat} (f : (Fin k → Bool) → Bool)
    (π : ResConfigProof (pebSubstCNF G f)) (maxSupport : Nat) where
  supports : Nat → Finset (Fin G.numVerts)
  support_card_le : ∀ t, t ≤ π.length → (supports t).card ≤ maxSupport
  local_sets : ∀ t, t ≤ π.length → ∀ z z' : Fin G.numVerts → Bool,
    (∀ v ∈ supports t, z' v = z v) →
    z ∈ SatSubst (G := G) f (resConfigRun [] (π.steps.take t)) →
    z' ∈ SatSubst (G := G) f (resConfigRun [] (π.steps.take t))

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

private theorem projSet_subset_of_local' {n : Nat} {H S : Set (Fin n → Bool)}
    {U : Finset (Fin n)} (hHS : H ⊆ S)
    (hLoc : ∀ z z' : Fin n → Bool, (∀ v ∈ U, z' v = z v) → z ∈ S → z' ∈ S) :
    projSet H U ⊆ S := by
  intro z ⟨y, hyH, hagree⟩
  exact hLoc y z hagree (hHS hyH)

/-- **Support-Bounded `pebSubstCNF` Projection to Black–White Pebbling:**
for any surjective Boolean gadget `f` (`1 ≤ k`), any blackboard refutation
`π : ResConfigProof (pebSubstCNF G f)` equipped with a `SubstSupportWitness f π s` compiles
through `HornSupportRefutation G` to a valid Black–White pebbling trace of peak `≤ s + 3`, giving
`bwPebCost G ≤ s + 3`. -/
theorem pebSubstCNF_clauseSpace_to_bwPebble_of_support {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    {f : (Fin k → Bool) → Bool} (hsurj : ∀ y : Bool, ∃ σ : Fin k → Bool, f σ = y)
    {π : ResConfigProof (pebSubstCNF G f)} {s : Nat} (W : SubstSupportWitness f π s) :
    (∃ tr : BWPebTrace G, tr.peak ≤ s + 3) ∧ bwPebCost G ≤ s + 3 := by
  classical
  let cfgAt : Nat → List (Clause (k * G.numVerts)) := fun t => resConfigRun [] (π.steps.take t)
  let sets : Nat → Set (Fin G.numVerts → Bool) := fun t => SatSubst (G := G) f (cfgAt t)
  let nextH : Nat → Set (Fin G.numVerts → Bool) → Set (Fin G.numVerts → Bool) := fun t cur =>
    if sets t ⊆ sets (t + 1) then
      projSet cur (W.supports (t + 1))
    else if h : ∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1) then
      projSet (cur ∩ { z | pebVertAx G (Classical.choose h) z }) (W.supports (t + 1))
    else
      projSet (cur ∩ { z | z G.sink = false }) (W.supports (t + 1))
  let H : Nat → Set (Fin G.numVerts → Bool) := Nat.rec Set.univ (fun t cur => nextH t cur)
  have hH_zero : H 0 = Set.univ := rfl
  have hH_succ : ∀ t, H (t + 1) = nextH t (H t) := fun _ => rfl
  have hstep : ∀ t, t < π.length →
      (sets t ⊆ sets (t + 1)) ∨
      (∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1)) ∨
      (sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1)) := by
    intro t ht
    obtain ⟨hval, hnext⟩ := resConfigValid_take_step (pebSubstCNF G f) [] π.steps t ht π.valid
    have hstep' := resConfig_pebSubst_step_sound (G := G) f hval
    have hcfg : cfgAt (t + 1) = (π.steps[t]'ht).next (cfgAt t) := hnext
    simpa only [sets, hcfg] using hstep'
  have hH_inv : ∀ t, t ≤ π.length → IsHornClosed (H t) ∧ H t ⊆ sets t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨isHornClosed_univ _, ?_⟩
      rw [hH_zero]
      simp only [sets, cfgAt, List.take_zero, resConfigRun]
      rw [satSubst_nil_of_surj hk hsurj]
    | succ t ih =>
      intro htle
      have htlt : t < π.length := Nat.lt_of_succ_le htle
      obtain ⟨hHorn, hSub⟩ := ih (Nat.le_of_lt htlt)
      rw [hH_succ]
      dsimp only [nextH]
      split_ifs with hweak hvert
      · exact ⟨isHornClosed_projSet hHorn _,
          projSet_subset_of_local' (hSub.trans hweak) (W.local_sets (t + 1) htle)⟩
      · have hv := Classical.choose_spec hvert
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_pebVertAx G _)) _, ?_⟩
        exact projSet_subset_of_local' (fun z hz => hv ⟨hSub hz.1, hz.2⟩)
          (W.local_sets (t + 1) htle)
      · have hsink : sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1) := by
          rcases hstep t htlt with h1 | h2 | h3
          · exact absurd h1 hweak
          · exact absurd h2 hvert
          · exact h3
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_sinkFalse G)) _, ?_⟩
        exact projSet_subset_of_local' (fun z hz => hsink ⟨hSub hz.1, hz.2⟩)
          (W.local_sets (t + 1) htle)
  let href : HornSupportRefutation G := {
    len := π.length
    maxSpace := s
    sets := H
    supports := W.supports
    start_univ := hH_zero
    end_empty := by
      have hsub := (hH_inv π.length le_rfl).2
      have hemp : sets π.length = ∅ := by
        simp only [sets, cfgAt, ResConfigProof.length, List.take_length]
        exact satSubst_empty_of_mem_nil π.derives_nil
      rw [hemp] at hsub
      exact Set.subset_empty_iff.mp hsub
    horn_closed := fun t ht => (hH_inv t ht).1
    support_card_le := W.support_card_le
    local_sets := fun t _ z z' hagree hz => by
      cases t with
      | zero => exact Set.mem_univ _
      | succ k =>
        rw [hH_succ] at hz ⊢
        dsimp only [nextH] at hz ⊢
        split_ifs at hz ⊢
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
    step_valid := fun t _ => by
      rw [hH_succ]
      dsimp only [nextH]
      split_ifs with hweak hvert
      · left; exact subset_projSet _ _
      · right; left; exact ⟨Classical.choose hvert, subset_projSet _ _⟩
      · right; right; exact subset_projSet _ _
  }
  exact ⟨hornSupportRefutation_to_bwPebTrace href, bwPebCost_le_hornSupportRefutation href⟩

private theorem cfgAt_mem_resConfigTrace {n : Nat} (cfg : List (Clause n))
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

private theorem cfgResClauseSpace_take_le_clauseSpace {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) (t : Nat) (ht : t ≤ π.length) :
    cfgResClauseSpace (resConfigRun [] (π.steps.take t)) ≤ π.clauseSpace := by
  have hmem := cfgAt_mem_resConfigTrace [] π.steps t ht
  have hgen : ∀ (ys : List (List (Clause n))) (a : Nat),
      (∀ z ∈ ys, cfgResClauseSpace z ≤ ys.foldl (fun acc y => max acc (cfgResClauseSpace y)) a) ∧
      a ≤ ys.foldl (fun acc y => max acc (cfgResClauseSpace y)) a := by
    intro ys
    induction ys with
    | nil => intro a; refine ⟨?_, Nat.le_refl a⟩; intro _ h; cases h
    | cons y ys ih =>
      intro a
      obtain ⟨ih1, ih2⟩ := ih (max a (cfgResClauseSpace y))
      refine ⟨fun z hz => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 z hz'
  exact (hgen (resConfigTrace [] π.steps) 0).1 _ hmem

/-- **Universal Ben-Sasson–Nordström Black–White Pebbling Trace Projection (`ResConfigProof`):**
for EVERY fan-in-2 DAG `G : PebDAG`, EVERY arity `k`, EVERY non-authoritarian gadget
`f : (Fin k → Bool) → Bool`, and EVERY blackboard resolution refutation
`π : ResConfigProof (pebSubstCNF G f)`, there exists a valid Black–White pebbling trace of `G`
with peak pebble count at most `π.clauseSpace + 3`. -/
theorem bsn_nonAuth_bwPebTrace {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (π : ResConfigProof (pebSubstCNF G f)) :
    ∃ tr : BWPebTrace G, tr.peak ≤ π.clauseSpace + 3 := by
  classical
  have hk : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (two_le_of_isNonAuthoritarian hf)
  let supFn : Nat → Finset (Fin G.numVerts) := fun t =>
    Classical.choose (satSubst_hall_local (G := G) hf (resConfigRun [] (π.steps.take t)))
  let W : SubstSupportWitness f π π.clauseSpace := {
    supports := supFn
    support_card_le := fun t ht => by
      have hcard :=
        (Classical.choose_spec
          (satSubst_hall_local (G := G) hf (resConfigRun [] (π.steps.take t)))).1
      exact le_trans hcard (cfgResClauseSpace_take_le_clauseSpace π t ht)
    local_sets := fun t _ =>
      (Classical.choose_spec
        (satSubst_hall_local (G := G) hf (resConfigRun [] (π.steps.take t)))).2
  }
  exact (pebSubstCNF_clauseSpace_to_bwPebble_of_support hk (isNonAuthoritarian_surj hf) W).1

/-- **Universal Ben-Sasson–Nordström Clause-Space Lower Bound (`ResConfigProof`):**
for EVERY fan-in-2 DAG `G : PebDAG`, EVERY non-authoritarian gadget `f`, and EVERY blackboard
refutation `π : ResConfigProof (pebSubstCNF G f)`, `bwPebCost G ≤ π.clauseSpace + 3`. -/
theorem bsn_nonAuth_clauseSpace_ge_bwPeb {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (π : ResConfigProof (pebSubstCNF G f)) :
    bwPebCost G ≤ π.clauseSpace + 3 := by
  obtain ⟨tr, htr⟩ := bsn_nonAuth_bwPebTrace hf π
  exact le_trans (Nat.sInf_le ⟨tr, le_rfl⟩) htr

/-- **Universal Ben-Sasson–Nordström Clause-Space Lower Bound (`ResSpaceProof`):**
for EVERY fan-in-2 DAG `G : PebDAG`, EVERY non-authoritarian gadget `f`, and EVERY weakening-allowed
blackboard refutation `π : ResSpaceProof (pebSubstCNF G f)`,
`(∃ tr : BWPebTrace G, tr.peak ≤ resClauseSpace π + 3) ∧ bwPebCost G ≤ resClauseSpace π + 3`. -/
theorem bsn_nonAuth_resSpace_ge_bwPeb {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (π : ResSpaceProof (pebSubstCNF G f)) :
    (∃ tr : BWPebTrace G, tr.peak ≤ resClauseSpace π + 3) ∧
    bwPebCost G ≤ resClauseSpace π + 3 := by
  have hpres := resSpace_to_resConfig_preserves π
  obtain ⟨tr, htr⟩ := bsn_nonAuth_bwPebTrace hf (resSpace_to_resConfig π)
  have hcost : bwPebCost G ≤ tr.peak := Nat.sInf_le ⟨tr, le_rfl⟩
  refine ⟨⟨tr, le_trans htr (Nat.add_le_add_right hpres.2.1 3)⟩,
    le_trans hcost (le_trans htr (Nat.add_le_add_right hpres.2.1 3))⟩

/-- **DAG-Resolution Size Corollary for Non-Authoritarian Substitution:**
every `DAGResProof (pebSubstCNF G f)` has size at least `bwPebCost G - 3`. -/
theorem bsn_nonAuth_dagRes_size_ge_bwPeb {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (π : DAGResProof (pebSubstCNF G f)) :
    bwPebCost G ≤ π.size + 3 := by
  have hspec := dagRes_to_resConfig_spec π
  exact le_trans (bsn_nonAuth_clauseSpace_ge_bwPeb hf (dagRes_to_resConfig π))
    (Nat.add_le_add_right hspec.2.1 3)

/-- Universal `bwPebCost` lower bound instantiated for `xorGadget k` (`2 ≤ k`). -/
theorem bsn_xor_clauseSpace_ge_bwPeb {G : PebDAG} {k : Nat} (hk : 2 ≤ k)
    (π : ResConfigProof (pebSubstCNF G (xorGadget k))) :
    bwPebCost G ≤ π.clauseSpace + 3 :=
  bsn_nonAuth_clauseSpace_ge_bwPeb (xorGadget_isNonAuthoritarian hk) π

/-- Universal `bwPebCost` lower bound instantiated for `xnorGadget k` (`2 ≤ k`). -/
theorem bsn_xnor_clauseSpace_ge_bwPeb {G : PebDAG} {k : Nat} (hk : 2 ≤ k)
    (π : ResConfigProof (pebSubstCNF G (xnorGadget k))) :
    bwPebCost G ≤ π.clauseSpace + 3 :=
  bsn_nonAuth_clauseSpace_ge_bwPeb
    (isNonForcing_mono (by omega) (xnorGadget_isNonForcing_pred (by omega))) π

/-- Universal `bwPebCost` lower bound instantiated for binary equivalence `eq2Gadget`. -/
theorem bsn_eq2_clauseSpace_ge_bwPeb {G : PebDAG}
    (π : ResConfigProof (pebSubstCNF G eq2Gadget)) :
    bwPebCost G ≤ π.clauseSpace + 3 :=
  bsn_nonAuth_clauseSpace_ge_bwPeb eq2Gadget_isNonAuthoritarian π

/-- Universal `bwPebCost` lower bound instantiated for 3-majority `maj3Gadget`. -/
theorem bsn_maj3_clauseSpace_ge_bwPeb {G : PebDAG}
    (π : ResConfigProof (pebSubstCNF G maj3Gadget)) :
    bwPebCost G ≤ π.clauseSpace + 3 :=
  bsn_nonAuth_clauseSpace_ge_bwPeb maj3Gadget_isNonAuthoritarian π

/-! ## Section 3: Authoritarian Gadget Space Collapse and Tightness Contrast -/

private theorem mem_pebSubstCNF_vertex {G : PebDAG} {k : Nat} (f : (Fin k → Bool) → Bool)
    {v : Fin G.numVerts} {c : Clause (k * G.numVerts)}
    (hc : c ∈ pebSubstVertexClauses G f v) : c ∈ pebSubstCNF G f := by
  unfold pebSubstCNF
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩)

private theorem mem_pebSubstCNF_sink {G : PebDAG} {k : Nat} (f : (Fin k → Bool) → Bool)
    {c : Clause (k * G.numVerts)} (hc : c ∈ pebSubstSinkClauses G f) :
    c ∈ pebSubstCNF G f := by
  unfold pebSubstCNF
  exact List.mem_append_right _ hc

private theorem idGadget_shrink_frontier (G : PebDAG) :
    ∀ (m : Nat), m ≤ G.numVerts →
      ∀ (c : Clause (1 * G.numVerts)),
        (∀ lt ∈ c, lt.sign = false ∧ (substVertOf (by decide : 1 ≤ 1) lt.var).val < m) →
        ∃ ss : List (ResConfigStep (1 * G.numVerts)),
          ss.length ≤ 3 * m ∧
          resConfigValid (pebSubstCNF G idGadget) [c] ss = true ∧
          resConfigTraceClauseSpace [c] ss ≤ 3 ∧
          resConfigRun [c] ss = [[]] := by
  intro m
  induction m with
  | zero =>
    intro _ c hc
    have hnil : c = [] := by
      cases c with
      | nil => rfl
      | cons lt _ => exfalso; have := (hc lt List.mem_cons_self).2; omega
    subst hnil
    refine ⟨[], Nat.zero_le _, rfl, ?_, rfl⟩
    simp only [resConfigTraceClauseSpace, resConfigTrace, List.foldl]
    have h1 := cfgResClauseSpace_le_length ([[]] : List (Clause (1 * G.numVerts)))
    simp only [List.length_singleton] at h1
    omega
  | succ m ih =>
    intro hm c hc
    let v : Fin G.numVerts := ⟨m, Nat.lt_of_succ_le hm⟩
    let vx : Fin (1 * G.numVerts) := substVar 1 v ⟨0, by decide⟩
    let negLit : Lit (1 * G.numVerts) := ⟨vx, false⟩
    by_cases hmem : negLit ∈ c
    · let vc : Clause (1 * G.numVerts) :=
        match G.parents v with
        | none => forbidBlockClause (substVar 1 v) (fun _ => false)
        | some (u, w) =>
          forbidBlockClause (substVar 1 u) (fun _ => true) ++
          forbidBlockClause (substVar 1 w) (fun _ => true) ++
          forbidBlockClause (substVar 1 v) (fun _ => false)
      have hvc_mem : vc ∈ pebSubstCNF G idGadget := by
        apply mem_pebSubstCNF_vertex
        unfold pebSubstVertexClauses
        dsimp only [vc]
        cases hp : G.parents v with
        | none =>
          simp only [pebSubstSourceClauses, List.mem_map, List.mem_filter, Bool.not_eq_true']
          exact ⟨fun _ => false, ⟨mem_allBoolAssigns 1 _, rfl⟩, rfl⟩
        | some uw =>
          simp only [pebSubstInternalClauses, List.mem_flatMap, List.mem_map,
            List.mem_filter, Bool.not_eq_true']
          exact ⟨fun _ => true, ⟨mem_allBoolAssigns 1 _, rfl⟩,
            fun _ => true, ⟨mem_allBoolAssigns 1 _, rfl⟩,
            fun _ => false, ⟨mem_allBoolAssigns 1 _, rfl⟩, rfl⟩
      have hvc_pos : (⟨vx, true⟩ : Lit (1 * G.numVerts)) ∈ vc := by
        dsimp only [vc, vx]
        cases G.parents v with
        | none => simp [forbidBlockClause]
        | some uw => simp [forbidBlockClause]
      let c' := exactResolvent vc c vx
      have hc'_lt : ∀ lt ∈ c',
          lt.sign = false ∧ (substVertOf (by decide : 1 ≤ 1) lt.var).val < m := by
        intro lt hlt
        rcases (mem_exactResolvent vc c vx lt).mp hlt with ⟨hvc, hne⟩ | ⟨hc_m, hne⟩
        · dsimp only [vc] at hvc
          cases hpar : G.parents v with
          | none =>
            rw [hpar] at hvc
            simp only [forbidBlockClause, List.finRange_succ, List.finRange_zero,
              List.map_cons, List.map_nil, List.mem_singleton] at hvc
            exact absurd hvc hne
          | some uw =>
            rw [hpar] at hvc
            obtain ⟨hu, hw⟩ := G.acyclic v uw.1 uw.2 hpar
            have huv : uw.1.val < m := Fin.lt_def.mp hu
            have hwv : uw.2.val < m := Fin.lt_def.mp hw
            simp only [forbidBlockClause, List.finRange_succ, List.finRange_zero,
              List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hvc
            rcases hvc with rfl | rfl | rfl
            · exact ⟨rfl, by simpa [substVertOf_substVar] using huv⟩
            · exact ⟨rfl, by simpa [substVertOf_substVar] using hwv⟩
            · exact absurd rfl hne
        · obtain ⟨hpol, hval⟩ := hc lt hc_m
          refine ⟨hpol, ?_⟩
          by_contra hge
          have heq_val : (substVertOf (by decide : 1 ≤ 1) lt.var).val = m := by omega
          have heq_vert : substVertOf (by decide : 1 ≤ 1) lt.var = v :=
            Fin.ext (show (substVertOf (by decide : 1 ≤ 1) lt.var).val = v.val from heq_val)
          have heq_coord : substCoordOf (by decide : 1 ≤ 1) lt.var = ⟨0, by decide⟩ :=
            Fin.ext (by omega)
          have hvar : lt.var = vx := by
            dsimp only [vx]
            rw [← heq_vert, ← heq_coord, substVar_vert_coord]
          have hlt_eq : lt = negLit := by
            cases lt; simp only at hpol hvar; subst hpol; subst hvar; rfl
          exact hne hlt_eq
      obtain ⟨ss2, hlen2, hval2, hsp2, hrun2⟩ := ih (Nat.le_of_lt hm) c' hc'_lt
      let ss1 : List (ResConfigStep (1 * G.numVerts)) := [.download vc, .resolve vx 1 0, .erase [2]]
      have hlen1 : ss1.length = 3 := rfl
      have hrun1 : resConfigRun [c] ss1 = [c'] := by
        simp [ss1, resConfigRun, ResConfigStep.next, c']
      have hval1 : resConfigValid (pebSubstCNF G idGadget) [c] ss1 = true := by
        simp only [ss1, resConfigValid, ResConfigStep.isValid, ResConfigStep.next,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hvc_mem, ?_, ?_, trivial⟩
        · simp [hvc_pos, hmem, negLit]
        · exact ⟨List.nodup_singleton _, fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; simp⟩
      have hsp1 : resConfigTraceClauseSpace [c] ss1 ≤ 3 := by
        apply resConfigTraceClauseSpace_le
        intro cfg hcfg
        simp only [ss1, resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
          or_false, List.map_cons, List.map_nil] at hcfg
        rcases hcfg with rfl | rfl | rfl | rfl
        · exact le_trans (cfgResClauseSpace_le_length _) (by simp only [List.length_singleton]; omega)
        · exact le_trans (cfgResClauseSpace_le_length _)
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        · exact le_trans (cfgResClauseSpace_le_length _)
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        · exact le_trans (cfgResClauseSpace_le_length _) (by simp only [List.length_singleton]; omega)
      refine ⟨ss1 ++ ss2, by rw [List.length_append, hlen1]; omega, ?_, ?_, ?_⟩
      · rw [resConfigValid_append, hval1, hrun1, hval2]; rfl
      · exact resConfigTraceClauseSpace_append_le [c] ss1 ss2 hsp1 (by rw [hrun1]; exact hsp2)
      · rw [resConfigRun_append, hrun1, hrun2]
    · have hc_lt : ∀ lt ∈ c,
          lt.sign = false ∧ (substVertOf (by decide : 1 ≤ 1) lt.var).val < m := by
        intro lt hlt
        obtain ⟨hpol, hval⟩ := hc lt hlt
        refine ⟨hpol, ?_⟩
        by_contra hge
        have heq_val : (substVertOf (by decide : 1 ≤ 1) lt.var).val = m := by omega
        have heq_vert : substVertOf (by decide : 1 ≤ 1) lt.var = v :=
          Fin.ext (show (substVertOf (by decide : 1 ≤ 1) lt.var).val = v.val from heq_val)
        have heq_coord : substCoordOf (by decide : 1 ≤ 1) lt.var = ⟨0, by decide⟩ :=
          Fin.ext (by omega)
        have hvar : lt.var = vx := by
          dsimp only [vx]
          rw [← heq_vert, ← heq_coord, substVar_vert_coord]
        have hlt_eq : lt = negLit := by
          cases lt; simp only at hpol hvar; subst hpol; subst hvar; rfl
        exact hmem (hlt_eq ▸ hlt)
      obtain ⟨ss, hlen, hval, hsp, hrun⟩ := ih (Nat.le_of_lt hm) c hc_lt
      exact ⟨ss, Nat.le_trans hlen (by omega), hval, hsp, hrun⟩

/-- **Sharp Constant Clause-Space Collapse for `idGadget` (`clauseSpace ≤ 3`):**
on EVERY fan-in-2 DAG `G : PebDAG`, `pebSubstCNF G idGadget` admits a `ResConfigProof` of
clause space at most `3` and step count at most `3 * G.numVerts + 1`. -/
theorem idGadget_const_clauseSpace (G : PebDAG) :
    ∃ π : ResConfigProof (pebSubstCNF G idGadget),
      π.clauseSpace ≤ 3 ∧ π.length ≤ 3 * G.numVerts + 1 := by
  let csink : Clause (1 * G.numVerts) := forbidBlockClause (substVar 1 G.sink) (fun _ => true)
  have hsink_mem : csink ∈ pebSubstCNF G idGadget := by
    apply mem_pebSubstCNF_sink
    simp only [pebSubstSinkClauses, List.mem_map, List.mem_filter]
    exact ⟨fun _ => true, ⟨mem_allBoolAssigns 1 _, rfl⟩, rfl⟩
  have hsink_lt : ∀ lt ∈ csink,
      lt.sign = false ∧ (substVertOf (by decide : 1 ≤ 1) lt.var).val < G.numVerts := by
    intro lt hlt
    simp only [csink, forbidBlockClause, List.mem_map, List.mem_finRange, true_and] at hlt
    obtain ⟨j, rfl⟩ := hlt
    exact ⟨rfl, by simp [substVertOf_substVar]⟩
  obtain ⟨ss, hlen, hval, hsp, hrun⟩ := idGadget_shrink_frontier G G.numVerts le_rfl csink hsink_lt
  let steps := ResConfigStep.download csink :: ss
  have hvalid : resConfigValid (pebSubstCNF G idGadget) [] steps = true := by
    simp only [steps, resConfigValid, ResConfigStep.isValid, ResConfigStep.next, List.nil_append,
      decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨hsink_mem, hval⟩
  have hnil : ([] : Clause (1 * G.numVerts)) ∈ resConfigRun [] steps := by
    simp only [steps, resConfigRun, ResConfigStep.next, List.nil_append]
    rw [hrun]
    exact List.mem_singleton_self _
  let π : ResConfigProof (pebSubstCNF G idGadget) := {
    steps := steps
    valid := hvalid
    derives_nil := hnil
  }
  have hspπ : π.clauseSpace ≤ 3 := by
    dsimp only [ResConfigProof.clauseSpace]
    refine resConfigTraceClauseSpace_le [] steps 3 fun m hm => ?_
    simp only [steps, resConfigTrace, ResConfigStep.next, List.nil_append, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact le_trans (cfgResClauseSpace_le_length _) (by simp)
    · have hgen : ∀ (ys : List (List (Clause (1 * G.numVerts)))) (a : Nat),
          (∀ z ∈ ys, cfgResClauseSpace z ≤
            ys.foldl (fun acc y => max acc (cfgResClauseSpace y)) a) ∧
          a ≤ ys.foldl (fun acc y => max acc (cfgResClauseSpace y)) a := by
        intro ys
        induction ys with
        | nil => intro a; refine ⟨?_, Nat.le_refl a⟩; intro _ h; cases h
        | cons y ys ih =>
          intro a
          obtain ⟨ih1, ih2⟩ := ih (max a (cfgResClauseSpace y))
          refine ⟨fun z hz => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Nat.le_trans (Nat.le_max_right _ _) ih2
          · exact ih1 z hz'
      exact le_trans ((hgen (resConfigTrace [csink] ss) 0).1 m hm') hsp
  exact ⟨π, hspπ, by dsimp only [ResConfigProof.length, steps]; rw [List.length_cons]; omega⟩

/-- A Boolean gadget `f : (Fin k → Bool) → Bool` is a single positive cube if `f σ = true` holds
if and only if `σ` agrees with a partial specification `ρ : Fin k → Option Bool`. -/
def IsSingleCube {k : Nat} (f : (Fin k → Bool) → Bool) (ρ : Fin k → Option Bool) : Prop :=
  ∀ σ : Fin k → Bool, f σ = true ↔ ∀ j b, ρ j = some b → σ j = b

private def cubeForbid {G : PebDAG} {k : Nat} (ρ : Fin k → Option Bool)
    (v : Fin G.numVerts) : Clause (k * G.numVerts) :=
  (List.finRange k).filterMap (fun j => (ρ j).map (fun b => ⟨substVar k v j, !b⟩))

private theorem mem_cubeForbid_iff {G : PebDAG} {k : Nat} (ρ : Fin k → Option Bool)
    (v : Fin G.numVerts) (lt : Lit (k * G.numVerts)) :
    lt ∈ cubeForbid ρ v ↔ ∃ j b, ρ j = some b ∧ lt = ⟨substVar k v j, !b⟩ := by
  simp only [cubeForbid, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, b, hρ, rfl⟩; exact ⟨j, b, hρ, rfl⟩
  · rintro ⟨j, b, hρ, rfl⟩; exact ⟨j, b, hρ, rfl⟩

private def padAssignS {m k : Nat} (_hm : m ≤ k) (σ : Fin m → Bool) : Fin k → Bool :=
  fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false

private theorem padAssignS_snoc_lt {m k : Nat} (hm : m + 1 ≤ k) (σ : Fin m → Bool) (b : Bool)
    {j : Fin k} (hj : j.val < m) :
    padAssignS hm (snocBool σ b) j = padAssignS (Nat.le_of_lt hm) σ j := by
  have hj1 : j.val < m + 1 := Nat.lt_succ_of_lt hj
  simp [padAssignS, hj, hj1, snocBool]

private theorem padAssignS_snoc_eq {m k : Nat} (hm : m + 1 ≤ k) (σ : Fin m → Bool) (b : Bool) :
    padAssignS hm (snocBool σ b) ⟨m, hm⟩ = b := by
  have hlt : m < m + 1 := Nat.lt_succ_self m
  simp [padAssignS, hlt, snocBool]

private theorem mem_partialForbid_succ_iff' {n k : Nat} {vars : Fin k → Fin n}
    {m : Nat} (hm : m + 1 ≤ k) (σ : Fin m → Bool) (b : Bool) (lt : Lit n) :
    lt ∈ partialForbidClause vars (m + 1) (padAssignS hm (snocBool σ b)) ↔
      lt = ⟨vars ⟨m, hm⟩, !b⟩ ∨
      lt ∈ partialForbidClause vars m (padAssignS (Nat.le_of_lt hm) σ) := by
  simp only [partialForbidClause, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj_lt, rfl⟩
    by_cases hj : j.val < m
    · right
      refine ⟨j, hj, ?_⟩
      simp only [Lit.mk.injEq, true_and]
      exact congrArg Bool.not (padAssignS_snoc_lt hm σ b hj).symm
    · left
      have hjeq : j.val = m := by omega
      have hjfin : j = ⟨m, hm⟩ := Fin.ext hjeq
      subst hjfin
      rw [padAssignS_snoc_eq hm σ b]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨⟨m, hm⟩, Nat.lt_succ_self m, ?_⟩
      rw [padAssignS_snoc_eq hm σ b]
    · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
      simp only [Lit.mk.injEq, true_and]
      exact congrArg Bool.not (padAssignS_snoc_lt hm σ b hj)

private theorem getD_append_left' {α : Type*} (xs ys : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem getD_append_self' {α : Type*} (xs : List α) (x : α) (ys : List α) (d : α) :
    ((xs ++ [x]) ++ ys).getD xs.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem getElem_eq_getD' {α : Type*} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs[i] = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private def dlAssignSpace {n k : Nat} (xs : List (Fin k → Bool))
    (cfg : List (Clause n)) (spec : (Fin k → Bool) → Sum Nat (Clause n)) :
    List (ResConfigStep n) × ((Fin k → Bool) → Nat) :=
  match xs with
  | [] => ([], fun _ => 0)
  | σ :: xs' =>
    match spec σ with
    | .inl idx =>
      let (ss, slot) := dlAssignSpace xs' cfg spec
      (ss, fun τ => if τ = σ then idx else slot τ)
    | .inr ax =>
      let cfg' := cfg ++ [ax]
      let newIdx := cfg.length
      let (ss, slot) := dlAssignSpace xs' cfg' spec
      (.download ax :: ss, fun τ => if τ = σ then newIdx else slot τ)

private theorem dlAssignSpace_spec {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (pref : Clause n) (xs : List (Fin k → Bool)) (cfg : List (Clause n))
    (spec : (Fin k → Bool) → Sum Nat (Clause n))
    (hspec : ∀ σ,
      (∀ i, spec σ = .inl i →
        i < cfg.length ∧ ∀ lt ∈ cfg.getD i [], lt ∈ pref ++ forbidBlockClause vars σ) ∧
      (∀ ax, spec σ = .inr ax →
        ax ∈ cnf ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars σ)) :
    (dlAssignSpace xs cfg spec).1.length ≤ xs.length ∧
    resConfigValid cnf cfg (dlAssignSpace xs cfg spec).1 = true ∧
    (∃ ext : List (Clause n), resConfigRun cfg (dlAssignSpace xs cfg spec).1 = cfg ++ ext) ∧
    (∀ s ∈ (dlAssignSpace xs cfg spec).1, ∀ keep, s ≠ .erase keep) ∧
    ∀ σ ∈ xs, (dlAssignSpace xs cfg spec).2 σ <
        (resConfigRun cfg (dlAssignSpace xs cfg spec).1).length ∧
      ∀ lt ∈ (resConfigRun cfg (dlAssignSpace xs cfg spec).1).getD
          ((dlAssignSpace xs cfg spec).2 σ) [],
        lt ∈ pref ++ forbidBlockClause vars σ := by
  induction xs generalizing cfg with
  | nil =>
    refine ⟨Nat.le_refl 0, rfl, ⟨[], by simp [dlAssignSpace, resConfigRun]⟩, ?_, ?_⟩ <;>
      intro _ h <;> cases h
  | cons σ xs' ih =>
    dsimp only [dlAssignSpace]
    cases hsp : spec σ with
    | inl idx =>
      dsimp only
      obtain ⟨hlen, hval, ⟨ext, hrun⟩, hne, hslot⟩ := ih cfg hspec
      refine ⟨Nat.le_trans hlen (Nat.le_succ _), hval, ⟨ext, hrun⟩, hne, ?_⟩
      intro τ hτ
      have hidx := (hspec σ).1 idx hsp
      by_cases hEq : τ = σ
      · subst hEq
        simp only [↓reduceIte]
        rw [hrun]
        refine ⟨Nat.lt_of_lt_of_le hidx.1 (by simp), ?_⟩
        rw [getD_append_left' cfg ext idx [] hidx.1]
        exact hidx.2
      · simp only [hEq, ↓reduceIte]
        rcases List.mem_cons.mp hτ with rfl | hmem
        · exact absurd rfl hEq
        · exact hslot τ hmem
    | inr ax =>
      dsimp only
      have hax := (hspec σ).2 ax hsp
      have hspec' : ∀ τ,
          (∀ i, spec τ = .inl i →
            i < (cfg ++ [ax]).length ∧
            ∀ lt ∈ (cfg ++ [ax]).getD i [], lt ∈ pref ++ forbidBlockClause vars τ) ∧
          (∀ ax', spec τ = .inr ax' →
            ax' ∈ cnf ∧ ∀ lt ∈ ax', lt ∈ pref ++ forbidBlockClause vars τ) := by
        intro τ
        refine ⟨fun i hi => ?_, (hspec τ).2⟩
        have h0 := (hspec τ).1 i hi
        refine ⟨Nat.lt_of_lt_of_le h0.1 (by simp), ?_⟩
        rw [getD_append_left' cfg [ax] i [] h0.1]
        exact h0.2
      obtain ⟨hlen, hval, ⟨ext, hrun⟩, hne, hslot⟩ := ih (cfg ++ [ax]) hspec'
      refine ⟨by simp only [List.length_cons]; omega, ?_, ⟨ax :: ext, ?_⟩, ?_, ?_⟩
      · simp only [resConfigValid, ResConfigStep.isValid, ResConfigStep.next, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hax.1, hval⟩
      · simpa only [resConfigRun, ResConfigStep.next, List.append_assoc,
          List.cons_append, List.nil_append] using hrun
      · intro s hs keep
        rcases List.mem_cons.mp hs with rfl | hmem
        · intro h; cases h
        · exact hne s hmem keep
      · intro τ hτ
        simp only [resConfigRun, ResConfigStep.next]
        by_cases hEq : τ = σ
        · subst hEq
          simp only [↓reduceIte]
          have hrun' : resConfigRun (cfg ++ [ax]) (dlAssignSpace xs' (cfg ++ [ax]) spec).1 =
              (cfg ++ [ax]) ++ ext := hrun
          rw [show resConfigRun (cfg ++ [ax]) _ = (cfg ++ [ax]) ++ ext from hrun']
          refine ⟨by simp, ?_⟩
          rw [getD_append_self' cfg ax ext []]
          exact hax.2
        · simp only [hEq, ↓reduceIte]
          rcases List.mem_cons.mp hτ with rfl | hmem
          · exact absurd rfl hEq
          · exact hslot τ hmem

private def resLayerSpace {n k : Nat} (vars : Fin k → Fin n) (m : Nat) (hm : m + 1 ≤ k)
    (xs : List (Fin m → Bool)) (cfg : List (Clause n)) (idx : (Fin (m + 1) → Bool) → Nat) :
    List (ResConfigStep n) × ((Fin m → Bool) → Nat) :=
  match xs with
  | [] => ([], fun _ => 0)
  | x :: xs' =>
    let p : Fin n := vars ⟨m, hm⟩
    let iL := idx (snocBool x false)
    let iR := idx (snocBool x true)
    let cL := cfg.getD iL []
    let cR := cfg.getD iR []
    if decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR) then
      let cNew := exactResolvent cL cR p
      let (ss, slot) := resLayerSpace vars m hm xs' (cfg ++ [cNew]) idx
      (.resolve p iL iR :: ss, fun σ => if σ = x then cfg.length else slot σ)
    else if decide (⟨p, true⟩ ∈ cL) then
      let (ss, slot) := resLayerSpace vars m hm xs' cfg idx
      (ss, fun σ => if σ = x then iR else slot σ)
    else
      let (ss, slot) := resLayerSpace vars m hm xs' cfg idx
      (ss, fun σ => if σ = x then iL else slot σ)

private theorem resLayerSpace_spec {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (pref : Clause n) (m : Nat) (hm1 : m + 1 ≤ k)
    (xs : List (Fin m → Bool)) (cfg : List (Clause n))
    (idx : (Fin (m + 1) → Bool) → Nat)
    (hidx : ∀ τ : Fin (m + 1) → Bool, idx τ < cfg.length ∧
      ∀ lt ∈ cfg.getD (idx τ) [],
        lt ∈ pref ++ partialForbidClause vars (m + 1) (padAssignS hm1 τ)) :
    (resLayerSpace vars m hm1 xs cfg idx).1.length ≤ xs.length ∧
    resConfigValid cnf cfg (resLayerSpace vars m hm1 xs cfg idx).1 = true ∧
    (∃ ext : List (Clause n),
      resConfigRun cfg (resLayerSpace vars m hm1 xs cfg idx).1 = cfg ++ ext) ∧
    (∀ s ∈ (resLayerSpace vars m hm1 xs cfg idx).1, ∀ keep, s ≠ .erase keep) ∧
    ∀ σ ∈ xs,
      (resLayerSpace vars m hm1 xs cfg idx).2 σ <
        (resConfigRun cfg (resLayerSpace vars m hm1 xs cfg idx).1).length ∧
      ∀ lt ∈ (resConfigRun cfg (resLayerSpace vars m hm1 xs cfg idx).1).getD
          ((resLayerSpace vars m hm1 xs cfg idx).2 σ) [],
        lt ∈ pref ++ partialForbidClause vars m (padAssignS (Nat.le_of_lt hm1) σ) := by
  induction xs generalizing cfg with
  | nil =>
    refine ⟨Nat.le_refl 0, rfl, ⟨[], by simp [resLayerSpace, resConfigRun]⟩, ?_, ?_⟩ <;>
      intro _ h <;> cases h
  | cons x xs' ih =>
    dsimp only [resLayerSpace]
    let p : Fin n := vars ⟨m, hm1⟩
    let iL := idx (snocBool x false)
    let iR := idx (snocBool x true)
    let cL := cfg.getD iL []
    let cR := cfg.getD iR []
    have hL := hidx (snocBool x false)
    have hR := hidx (snocBool x true)
    have hL_mem : ∀ lt ∈ cL,
        lt = ⟨p, true⟩ ∨ lt ∈ pref ++ partialForbidClause vars m (padAssignS (Nat.le_of_lt hm1) x) := by
      intro lt hlt
      rcases List.mem_append.mp (hL.2 lt hlt) with hpre | hpart
      · exact Or.inr (List.mem_append_left _ hpre)
      · rcases (mem_partialForbid_succ_iff' hm1 x false lt).mp hpart with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_right _ hrest)
    have hR_mem : ∀ lt ∈ cR,
        lt = ⟨p, false⟩ ∨ lt ∈ pref ++ partialForbidClause vars m (padAssignS (Nat.le_of_lt hm1) x) := by
      intro lt hlt
      rcases List.mem_append.mp (hR.2 lt hlt) with hpre | hpart
      · exact Or.inr (List.mem_append_left _ hpre)
      · rcases (mem_partialForbid_succ_iff' hm1 x true lt).mp hpart with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_right _ hrest)
    by_cases hpL : (⟨p, true⟩ : Lit n) ∈ cL
    · by_cases hpR : (⟨p, false⟩ : Lit n) ∈ cR
      · have hcond : (decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR)) = true := by
          simp [hpL, hpR]
        split_ifs with hif1
        · let cNew := exactResolvent cL cR p
          have hcNew_sub : ∀ lt ∈ cNew,
              lt ∈ pref ++ partialForbidClause vars m (padAssignS (Nat.le_of_lt hm1) x) := by
            intro lt hlt
            rcases (mem_exactResolvent cL cR p lt).mp hlt with ⟨hl, hne⟩ | ⟨hr, hne⟩
            · rcases hL_mem lt hl with rfl | hkeep
              · exact absurd rfl hne
              · exact hkeep
            · rcases hR_mem lt hr with rfl | hkeep
              · exact absurd rfl hne
              · exact hkeep
          have hidx' : ∀ τ : Fin (m + 1) → Bool, idx τ < (cfg ++ [cNew]).length ∧
              ∀ lt ∈ (cfg ++ [cNew]).getD (idx τ) [],
                lt ∈ pref ++ partialForbidClause vars (m + 1) (padAssignS hm1 τ) := by
            intro τ
            have hτ := hidx τ
            refine ⟨Nat.lt_trans hτ.1 (by simp), ?_⟩
            rw [getD_append_left' cfg [cNew] (idx τ) [] hτ.1]
            exact hτ.2
          obtain ⟨hlen, hval, ⟨ext, hrun⟩, hne, hslot⟩ := ih (cfg ++ [cNew]) hidx'
          have hresValid : (ResConfigStep.resolve p iL iR).isValid cnf cfg = true := by
            simp only [ResConfigStep.isValid]
            rw [List.getElem?_eq_getElem hL.1, List.getElem?_eq_getElem hR.1]
            have hL_eq : cfg[iL] = cL := getElem_eq_getD' cfg hL.1 []
            have hR_eq : cfg[iR] = cR := getElem_eq_getD' cfg hR.1 []
            rw [hL_eq, hR_eq]
            simp [hpL, hpR]
          have hlen' : (resLayerSpace vars m hm1 xs' (cfg ++ [cNew]) idx).1.length ≤
              xs'.length := hlen
          have hlen'' : (resLayerSpace vars m hm1 xs'
              (cfg ++ [exactResolvent (cfg.getD (idx (snocBool x false)) [])
                (cfg.getD (idx (snocBool x true)) []) (vars ⟨m, hm1⟩)]) idx).1.length ≤
              xs'.length := hlen'
          refine ⟨by simp only [List.length_cons]; omega, ?_, ⟨cNew :: ext, ?_⟩, ?_, ?_⟩
          · simp only [resConfigValid, ResConfigStep.next, Bool.and_eq_true]
            exact ⟨hresValid, by simpa [cNew, cL, cR] using hval⟩
          · simpa only [resConfigRun, ResConfigStep.next, List.append_assoc, List.cons_append,
              List.nil_append, cNew, cL, cR] using hrun
          · intro s hs keep
            rcases List.mem_cons.mp hs with rfl | hmem
            · intro h; cases h
            · exact hne s hmem keep
          · intro σ hσ
            simp only [resConfigRun, ResConfigStep.next]
            by_cases hEq : σ = x
            · subst hEq
              simp only [↓reduceIte]
              have hrun' : resConfigRun (cfg ++ [cNew])
                  (resLayerSpace vars m hm1 xs' (cfg ++ [cNew]) idx).1 = (cfg ++ [cNew]) ++ ext :=
                hrun
              rw [show resConfigRun (cfg ++ [exactResolvent cL cR p]) _ = (cfg ++ [cNew]) ++ ext from
                hrun']
              refine ⟨by simp, ?_⟩
              rw [getD_append_self' cfg cNew ext []]
              exact hcNew_sub
            · simp only [hEq, ↓reduceIte]
              rcases List.mem_cons.mp hσ with rfl | hmem
              · exact absurd rfl hEq
              · exact hslot σ hmem
        · exact absurd hcond hif1
      · have hcond : ¬ (decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR)) = true := by
          simp [hpR]
        split_ifs with hif1 hif2
        · exact absurd hif1 hcond
        · obtain ⟨hlen, hval, ⟨ext, hrun⟩, hne, hslot⟩ := ih cfg hidx
          refine ⟨Nat.le_trans hlen (Nat.le_succ _), hval, ⟨ext, hrun⟩, hne, ?_⟩
          intro σ hσ
          by_cases hEq : σ = x
          · subst hEq
            simp only [↓reduceIte]
            rw [hrun]
            refine ⟨Nat.lt_of_lt_of_le hR.1 (by simp), ?_⟩
            rw [getD_append_left' cfg ext iR [] hR.1]
            intro lt hlt
            have hlt' : lt ∈ cR := hlt
            rcases hR_mem lt hlt' with rfl | hkeep
            · exact absurd hlt' hpR
            · exact hkeep
          · simp only [hEq, ↓reduceIte]
            rcases List.mem_cons.mp hσ with rfl | hmem
            · exact absurd rfl hEq
            · exact hslot σ hmem
        · exact absurd (decide_eq_true hpL) hif2
    · have hcond : ¬ (decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR)) = true := by
        simp [hpL]
      split_ifs with hif1 hif2
      · exact absurd hif1 hcond
      · exact absurd hif2 (by simpa [cL, iL] using hpL)
      · obtain ⟨hlen, hval, ⟨ext, hrun⟩, hne, hslot⟩ := ih cfg hidx
        refine ⟨Nat.le_trans hlen (Nat.le_succ _), hval, ⟨ext, hrun⟩, hne, ?_⟩
        intro σ hσ
        by_cases hEq : σ = x
        · subst hEq
          simp only [↓reduceIte]
          rw [hrun]
          refine ⟨Nat.lt_of_lt_of_le hL.1 (by simp), ?_⟩
          rw [getD_append_left' cfg ext iL [] hL.1]
          intro lt hlt
          have hlt' : lt ∈ cL := hlt
          rcases hL_mem lt hlt' with rfl | hkeep
          · exact absurd hlt' hpL
          · exact hkeep
        · simp only [hEq, ↓reduceIte]
          rcases List.mem_cons.mp hσ with rfl | hmem
          · exact absurd rfl hEq
          · exact hslot σ hmem

private def resDownSpace {n k : Nat} (vars : Fin k → Fin n) :
    (m : Nat) → m ≤ k → List (Clause n) → ((Fin m → Bool) → Nat) →
    List (ResConfigStep n) × Nat
  | 0, _, _, idx => ([], idx (fun i => Fin.elim0 i))
  | m + 1, hm1, cfg, idx =>
    let (ss1, slot) := resLayerSpace vars m hm1 (allBoolAssigns m) cfg idx
    let (ss2, outIdx) := resDownSpace vars m (Nat.le_of_lt hm1) (resConfigRun cfg ss1) slot
    (ss1 ++ ss2, outIdx)

private theorem resDownSpace_spec {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (pref : Clause n) (m : Nat) (hm : m ≤ k) (cfg : List (Clause n))
    (idx : (Fin m → Bool) → Nat)
    (hidx : ∀ σ : Fin m → Bool, idx σ < cfg.length ∧
      ∀ lt ∈ cfg.getD (idx σ) [],
        lt ∈ pref ++ partialForbidClause vars m (padAssignS hm σ)) :
    let (ss, outIdx) := resDownSpace vars m hm cfg idx
    ss.length + 1 ≤ 2 ^ m ∧
    resConfigValid cnf cfg ss = true ∧
    (∃ ext : List (Clause n), resConfigRun cfg ss = cfg ++ ext) ∧
    (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
    outIdx < (resConfigRun cfg ss).length ∧
    ∀ lt ∈ (resConfigRun cfg ss).getD outIdx [], lt ∈ pref := by
  induction m generalizing cfg with
  | zero =>
    dsimp only [resDownSpace]
    have h0 := hidx (fun i => Fin.elim0 i)
    refine ⟨by simp, rfl, ⟨[], by simp [resConfigRun]⟩, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · simpa [resConfigRun] using h0.1
    · intro lt hlt
      have := h0.2 lt (by simpa [resConfigRun] using hlt)
      simpa using this
  | succ m ih =>
    dsimp only [resDownSpace]
    obtain ⟨hlen1, hval1, ⟨ext1, hrun1⟩, hne1, hslot1⟩ :=
      resLayerSpace_spec cnf vars pref m hm (allBoolAssigns m) cfg idx hidx
    let ss1 := (resLayerSpace vars m hm (allBoolAssigns m) cfg idx).1
    let slot1 := (resLayerSpace vars m hm (allBoolAssigns m) cfg idx).2
    let cfg1 := resConfigRun cfg ss1
    have hidx1 : ∀ σ : Fin m → Bool, slot1 σ < cfg1.length ∧
        ∀ lt ∈ cfg1.getD (slot1 σ) [],
          lt ∈ pref ++ partialForbidClause vars m (padAssignS (Nat.le_of_lt hm) σ) :=
      fun σ => hslot1 σ (mem_allBoolAssigns m σ)
    obtain ⟨hlen2, hval2, ⟨ext2, hrun2⟩, hne2, hout, hprefOut⟩ := ih (Nat.le_of_lt hm) cfg1 slot1 hidx1
    have hlen1' : ss1.length ≤ 2 ^ m := by
      simpa [ss1, length_allBoolAssigns] using hlen1
    have hlen2' : (resDownSpace vars m (Nat.le_of_lt hm) cfg1 slot1).1.length + 1 ≤ 2 ^ m := hlen2
    refine ⟨?_, ?_, ⟨ext1 ++ ext2, ?_⟩, ?_, ?_, ?_⟩
    · rw [List.length_append]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      change ss1.length + (resDownSpace vars m (Nat.le_of_lt hm) cfg1 slot1).1.length + 1 ≤ 2 ^ (m + 1)
      omega
    · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
    · rw [resConfigRun_append]
      change resConfigRun cfg1 (resDownSpace vars m (Nat.le_of_lt hm) cfg1 slot1).1 =
        cfg ++ (ext1 ++ ext2)
      rw [hrun2]
      dsimp only [cfg1]
      rw [hrun1, List.append_assoc]
    · intro s hs keep
      rcases List.mem_append.mp hs with h1 | h2
      · exact hne1 s h1 keep
      · exact hne2 s h2 keep
    · simpa [resConfigRun_append] using hout
    · simpa [resConfigRun_append] using hprefOut

private theorem elim_block_space {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (pref : Clause n) (cfg : List (Clause n))
    (spec : (Fin k → Bool) → Sum Nat (Clause n))
    (hspec : ∀ σ,
      (∀ i, spec σ = .inl i →
        i < cfg.length ∧ ∀ lt ∈ cfg.getD i [], lt ∈ pref ++ forbidBlockClause vars σ) ∧
      (∀ ax, spec σ = .inr ax →
        ax ∈ cnf ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars σ)) :
    ∃ (ss : List (ResConfigStep n)) (outIdx : Nat),
      ss.length ≤ 2 ^ (k + 1) ∧
      resConfigValid cnf cfg ss = true ∧
      (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
      outIdx < (resConfigRun cfg ss).length ∧
      ∀ lt ∈ (resConfigRun cfg ss).getD outIdx [], lt ∈ pref := by
  obtain ⟨hlen1, hval1, _, hne1, hslot1⟩ :=
    dlAssignSpace_spec cnf vars pref (allBoolAssigns k) cfg spec hspec
  let ss1 := (dlAssignSpace (allBoolAssigns k) cfg spec).1
  let slot1 := (dlAssignSpace (allBoolAssigns k) cfg spec).2
  let cfg1 := resConfigRun cfg ss1
  have hidx1 : ∀ σ : Fin k → Bool, slot1 σ < cfg1.length ∧
      ∀ lt ∈ cfg1.getD (slot1 σ) [],
        lt ∈ pref ++ partialForbidClause vars k (padAssignS le_rfl σ) := by
    intro σ
    have hσ := hslot1 σ (mem_allBoolAssigns k σ)
    refine ⟨hσ.1, fun lt hlt => ?_⟩
    have hmem := hσ.2 lt hlt
    have hpad : padAssignS le_rfl σ = σ := by
      funext j
      simp [padAssignS, j.isLt]
    rw [hpad, partialForbidClause_k]
    exact hmem
  obtain ⟨hlen2, hval2, _, hne2, hout, hpref⟩ :=
    resDownSpace_spec cnf vars pref k le_rfl cfg1 slot1 hidx1
  let ss2 := (resDownSpace vars k le_rfl cfg1 slot1).1
  let outIdx := (resDownSpace vars k le_rfl cfg1 slot1).2
  have hlen1' : ss1.length ≤ 2 ^ k := by
    simpa [ss1, length_allBoolAssigns] using hlen1
  have hlen2' : ss2.length + 1 ≤ 2 ^ k := hlen2
  refine ⟨ss1 ++ ss2, outIdx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    change ss1.length + ss2.length ≤ 2 ^ (k + 1)
    omega
  · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
  · intro s hs keep
    rcases List.mem_append.mp hs with h1 | h2
    · exact hne1 s h1 keep
    · exact hne2 s h2 keep
  · simpa [resConfigRun_append] using hout
  · simpa [resConfigRun_append] using hpref

private theorem resConfigTrace_length_le_of_no_erase {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (hne : ∀ s ∈ ss, ∀ keep, s ≠ .erase keep) :
    ∀ m ∈ resConfigTrace cfg ss, m.length ≤ cfg.length + ss.length := by
  induction ss generalizing cfg with
  | nil =>
    intro m hm
    rw [resConfigTrace, List.mem_singleton] at hm
    subst hm
    exact Nat.le_refl _
  | cons s ss ih =>
    intro m hm
    simp only [resConfigTrace, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact Nat.le_add_right _ _
    · have hs_ne : ∀ keep, s ≠ .erase keep := hne s List.mem_cons_self
      have hss_ne : ∀ t ∈ ss, ∀ keep, t ≠ .erase keep :=
        fun t ht => hne t (List.mem_cons_of_mem _ ht)
      have hnext_len : (s.next cfg).length = cfg.length + 1 := by
        cases s with
        | download c => simp [ResConfigStep.next]
        | resolve v iL iR => simp [ResConfigStep.next]
        | erase keep => exact absurd rfl (hs_ne keep)
      have h1 := ih (s.next cfg) hss_ne m hrest
      rw [hnext_len] at h1
      rw [List.length_cons]
      omega

private theorem resConfigTraceClauseSpace_le_of_no_erase {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (hne : ∀ s ∈ ss, ∀ keep, s ≠ .erase keep)
    {B : Nat} (hB : cfg.length + ss.length ≤ B) :
    resConfigTraceClauseSpace cfg ss ≤ B :=
  resConfigTraceClauseSpace_le cfg ss B fun m hm =>
    le_trans (cfgResClauseSpace_le_length m)
      (le_trans (resConfigTrace_length_le_of_no_erase cfg ss hne m hm) hB)

private theorem elim_and_compress {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (pref : Clause n) (cfg : List (Clause n)) (hcfg1 : cfg.length ≤ 1)
    (spec : (Fin k → Bool) → Sum Nat (Clause n))
    (hspec : ∀ σ,
      (∀ i, spec σ = .inl i →
        i < cfg.length ∧ ∀ lt ∈ cfg.getD i [], lt ∈ pref ++ forbidBlockClause vars σ) ∧
      (∀ ax, spec σ = .inr ax →
        ax ∈ cnf ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars σ))
    {B : Nat} (hB : 1 + 2 ^ (k + 1) ≤ B) :
    ∃ (ss : List (ResConfigStep n)) (cOut : Clause n),
      resConfigValid cnf cfg ss = true ∧
      resConfigTraceClauseSpace cfg ss ≤ B ∧
      resConfigRun cfg ss = [cOut] ∧
      ∀ lt ∈ cOut, lt ∈ pref := by
  obtain ⟨ss0, outIdx, hlen, hval0, hne, hout, hpref⟩ :=
    elim_block_space cnf vars pref cfg spec hspec
  let cOut := (resConfigRun cfg ss0).getD outIdx []
  refine ⟨ss0 ++ [.erase [outIdx]], cOut, ?_, ?_, ?_, hpref⟩
  · rw [resConfigValid_append, hval0]
    simp [resConfigValid, ResConfigStep.isValid, hout]
  · apply resConfigTraceClauseSpace_append_le cfg ss0 [.erase [outIdx]]
    · exact resConfigTraceClauseSpace_le_of_no_erase cfg ss0 hne (by omega)
    · apply resConfigTraceClauseSpace_le
      intro m hm
      simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
        or_false, List.map_cons, List.map_nil] at hm
      rcases hm with rfl | rfl
      · exact le_trans (cfgResClauseSpace_le_length _)
          (le_trans (resConfigTrace_length_le_of_no_erase cfg ss0 hne _ (resConfigRun_mem_trace cfg ss0))
            (by omega))
      · exact le_trans (cfgResClauseSpace_le_length _) (by simp only [List.length_singleton]; omega)
  · simp only [resConfigRun_append, resConfigRun, ResConfigStep.next, List.map_cons, List.map_nil,
      cOut]

private def freeCoords {k : Nat} (ρ : Fin k → Option Bool) : List (Fin k) :=
  (List.finRange k).filter (fun j => (ρ j).isNone)

private theorem freeCoords_length_le {k : Nat} (ρ : Fin k → Option Bool) :
    (freeCoords ρ).length ≤ k := by
  unfold freeCoords
  exact le_trans (List.length_filter_le ..) (by simp)

private theorem mem_freeCoords_iff {k : Nat} (ρ : Fin k → Option Bool) (j : Fin k) :
    j ∈ freeCoords ρ ↔ ρ j = none := by
  simp [freeCoords, Option.isNone_iff_eq_none]

private theorem cube_assign_of_free {k : Nat} (ρ : Fin k → Option Bool)
    (τ : Fin (freeCoords ρ).length → Bool) :
    ∃ σ : Fin k → Bool,
      (∀ j b, ρ j = some b → σ j = b) ∧
      ∀ idx : Fin (freeCoords ρ).length, σ ((freeCoords ρ).get idx) = τ idx := by
  classical
  let fc := freeCoords ρ
  let σ : Fin k → Bool := fun j =>
    match ρ j with
    | some b => b
    | none =>
      if h : ∃ idx : Fin fc.length, fc[idx.val] = j then
        τ (Classical.choose h)
      else
        false
  refine ⟨σ, fun j b hj => ?_, fun idx => ?_⟩
  · simp [σ, hj]
  · have hmem : fc[idx.val] ∈ fc := List.getElem_mem idx.isLt
    have hnone : ρ fc[idx.val] = none := (mem_freeCoords_iff ρ _).mp hmem
    have hEx : ∃ i : Fin fc.length, fc[i.val] = fc[idx.val] := ⟨idx, rfl⟩
    have hnd : fc.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
    rw [List.get_eq_getElem]
    dsimp only [σ]
    rw [hnone]
    dsimp only
    split_ifs with h'
    · exact congrArg τ
        (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Classical.choose_spec h')))
    · exact absurd hEx h'

private theorem singleCube_shrink_frontier {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    {f : (Fin k → Bool) → Bool} {ρ : Fin k → Option Bool} (hf : IsSingleCube f ρ) :
    ∀ (m : Nat), m ≤ G.numVerts →
      ∀ (c : Clause (k * G.numVerts)),
        (∀ lt ∈ c, ∃ y : Fin G.numVerts, y.val < m ∧ lt ∈ cubeForbid ρ y) →
        ∃ ss : List (ResConfigStep (k * G.numVerts)),
          resConfigValid (pebSubstCNF G f) [c] ss = true ∧
          resConfigTraceClauseSpace [c] ss ≤ 1 + 2 ^ (k + 2 * (freeCoords ρ).length + 1) ∧
          resConfigRun [c] ss = [[]] := by
  intro m
  induction m with
  | zero =>
    intro _ c hc
    have hnil : c = [] := by
      cases c with
      | nil => rfl
      | cons lt _ => exfalso; obtain ⟨y, hy, _⟩ := hc lt List.mem_cons_self; omega
    subst hnil
    refine ⟨[], rfl, ?_, rfl⟩
    simp only [resConfigTraceClauseSpace, resConfigTrace, List.foldl]
    exact le_trans (cfgResClauseSpace_le_length _) (by
      simp only [List.length_singleton]; exact Nat.le_add_right 1 _)
  | succ m ih =>
    intro hm c hc
    let v : Fin G.numVerts := ⟨m, Nat.lt_of_succ_le hm⟩
    let pref : Clause (k * G.numVerts) :=
      c.filter (fun lt => decide (substVertOf hk lt.var ≠ v))
    have hc_decomp : ∀ lt ∈ c, lt ∈ pref ∨ lt ∈ cubeForbid ρ v := by
      intro lt hlt
      obtain ⟨y, hy_lt, hy_mem⟩ := hc lt hlt
      by_cases hy_eq : y = v
      · subst hy_eq
        exact Or.inr hy_mem
      · left
        obtain ⟨j, b, _, hlt_eq⟩ := (mem_cubeForbid_iff ρ y lt).mp hy_mem
        have hvne : substVertOf hk lt.var ≠ v := by
          rw [hlt_eq]
          simpa [substVertOf_substVar] using hy_eq
        exact List.mem_filter.mpr ⟨hlt, decide_eq_true hvne⟩
    have hc_pref_v : ∀ lt ∈ c, lt ∈ pref ∨ lt ∈ cubeForbid ρ v := hc_decomp
    have hpref_lt : ∀ lt ∈ pref, ∃ y : Fin G.numVerts, y.val < m ∧ lt ∈ cubeForbid ρ y := by
      intro lt hlt
      have hfilt := List.mem_filter.mp hlt
      obtain ⟨y, hy_lt, hy_mem⟩ := hc lt hfilt.1
      obtain ⟨j, b, hρ, hlt_eq⟩ := (mem_cubeForbid_iff ρ y lt).mp hy_mem
      have hne : substVertOf hk lt.var ≠ v := of_decide_eq_true hfilt.2
      have hy_ne : y ≠ v := by
        intro hyeq
        subst hyeq
        rw [hlt_eq, substVertOf_substVar] at hne
        exact hne rfl
      have hy_m : y.val < m := by
        by_contra hge
        have hyeq_val : y.val = m := by omega
        exact hy_ne (Fin.ext (show y.val = v.val from hyeq_val))
      exact ⟨y, hy_m, hy_mem⟩
    cases hpar : G.parents v with
    | none =>
      let vars : Fin k → Fin (k * G.numVerts) := substVar k v
      let spec : (Fin k → Bool) → Sum Nat (Clause (k * G.numVerts)) := fun σ =>
        if f σ then .inl 0 else .inr (forbidBlockClause vars σ)
      have hspec : ∀ σ,
          (∀ i, spec σ = .inl i →
            i < [c].length ∧ ∀ lt ∈ ([c] : List (Clause (k * G.numVerts))).getD i [],
              lt ∈ pref ++ forbidBlockClause vars σ) ∧
          (∀ ax, spec σ = .inr ax →
            ax ∈ pebSubstCNF G f ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars σ) := by
        intro σ
        constructor
        · intro i hi
          dsimp only [spec] at hi
          cases hfσ : f σ with
          | true =>
            simp only [hfσ, ↓reduceIte, Sum.inl.injEq] at hi
            subst hi
            refine ⟨by simp, fun lt hlt => ?_⟩
            simp only [List.getD_cons_zero] at hlt
            rcases hc_pref_v lt hlt with hpre | hv
            · exact List.mem_append_left _ hpre
            · refine List.mem_append_right _ ?_
              obtain ⟨j, b, hρ, rfl⟩ := (mem_cubeForbid_iff ρ v lt).mp hv
              have hσj : σ j = b := (hf σ).mp hfσ j b hρ
              simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and]
              exact ⟨j, by rw [hσj]⟩
          | false => simp only [hfσ, Bool.false_eq_true, ↓reduceIte] at hi; cases hi
        · intro ax ha
          dsimp only [spec] at ha
          cases hfσ : f σ with
          | true => simp only [hfσ, ↓reduceIte] at ha; cases ha
          | false =>
            simp only [hfσ, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at ha
            subst ha
            refine ⟨?_, fun lt hlt => List.mem_append_right _ hlt⟩
            apply mem_pebSubstCNF_vertex
            unfold pebSubstVertexClauses
            rw [hpar]
            simp only [pebSubstSourceClauses, List.mem_map, List.mem_filter, Bool.not_eq_true']
            exact ⟨σ, ⟨mem_allBoolAssigns k σ, hfσ⟩, rfl⟩
      have hB : 1 + 2 ^ (k + 1) ≤ 1 + 2 ^ (k + 2 * (freeCoords ρ).length + 1) := by
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) 1
      obtain ⟨ss1, cOut, hval1, hsp1, hrun1, hsub1⟩ :=
        elim_and_compress (pebSubstCNF G f) vars pref [c] le_rfl spec hspec hB
      have hcOut_lt : ∀ lt ∈ cOut, ∃ y : Fin G.numVerts, y.val < m ∧ lt ∈ cubeForbid ρ y :=
        fun lt hlt => hpref_lt lt (hsub1 lt hlt)
      obtain ⟨ss2, hval2, hsp2, hrun2⟩ := ih (Nat.le_of_lt hm) cOut hcOut_lt
      refine ⟨ss1 ++ ss2, ?_, ?_, ?_⟩
      · rw [resConfigValid_append, hval1, hrun1, hval2]; rfl
      · exact resConfigTraceClauseSpace_append_le [c] ss1 ss2 hsp1 (by rw [hrun1]; exact hsp2)
      · rw [resConfigRun_append, hrun1, hrun2]
    | some uw =>
      let u := uw.1
      let w := uw.2
      obtain ⟨hu_lt, hw_lt⟩ := G.acyclic v u w hpar
      let fc := freeCoords ρ
      let r := fc.length
      let pref' := pref ++ cubeForbid ρ u ++ cubeForbid ρ w
      let vars : Fin (k + 2 * r) → Fin (k * G.numVerts) := fun i =>
        if h1 : i.val < k then
          substVar k v ⟨i.val, h1⟩
        else if h2 : i.val < k + r then
          substVar k u fc[i.val - k]
        else
          substVar k w fc[i.val - (k + r)]
      let splitAssign : (Fin (k + 2 * r) → Bool) →
          (Fin k → Bool) × (Fin r → Bool) × (Fin r → Bool) := fun τ =>
        (fun j => τ ⟨j.val, by omega⟩,
         fun i => τ ⟨k + i.val, by omega⟩,
         fun i => τ ⟨k + r + i.val, by omega⟩)
      let spec : (Fin (k + 2 * r) → Bool) → Sum Nat (Clause (k * G.numVerts)) := fun τ =>
        let (σv, τu, τw) := splitAssign τ
        if f σv then
          .inl 0
        else
          let σu := Classical.choose (cube_assign_of_free ρ τu)
          let σw := Classical.choose (cube_assign_of_free ρ τw)
          .inr (forbidBlockClause (substVar k u) σu ++
            forbidBlockClause (substVar k w) σw ++
            forbidBlockClause (substVar k v) σv)
      have hspec : ∀ τ,
          (∀ i, spec τ = .inl i →
            i < [c].length ∧ ∀ lt ∈ ([c] : List (Clause (k * G.numVerts))).getD i [],
              lt ∈ pref' ++ forbidBlockClause vars τ) ∧
          (∀ ax, spec τ = .inr ax →
            ax ∈ pebSubstCNF G f ∧ ∀ lt ∈ ax, lt ∈ pref' ++ forbidBlockClause vars τ) := by
        intro τ
        dsimp only [spec]
        let σv := (splitAssign τ).1
        let τu := (splitAssign τ).2.1
        let τw := (splitAssign τ).2.2
        have hτv : ∀ j : Fin k, σv j = τ ⟨j.val, by omega⟩ := fun _ => rfl
        have hτu : ∀ idx : Fin r, τu idx = τ ⟨k + idx.val, by omega⟩ := fun _ => rfl
        have hτw : ∀ idx : Fin r, τw idx = τ ⟨k + r + idx.val, by omega⟩ := fun _ => rfl
        constructor
        · intro i hi
          cases hfσ : f (splitAssign τ).1 with
          | true =>
            simp only [hfσ, ↓reduceIte, Sum.inl.injEq] at hi
            subst hi
            refine ⟨by simp, fun lt hlt => ?_⟩
            simp only [List.getD_cons_zero] at hlt
            rcases hc_pref_v lt hlt with hpre | hv
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hpre))
            · refine List.mem_append_right _ ?_
              obtain ⟨j, b, hρ, rfl⟩ := (mem_cubeForbid_iff ρ v lt).mp hv
              have hσj : σv j = b := (hf σv).mp hfσ j b hρ
              simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and]
              refine ⟨⟨j.val, by omega⟩, ?_⟩
              have hjlt : j.val < k := j.isLt
              dsimp only [vars]
              simp only [hjlt, ↓reduceDIte]
              have hfin : (⟨j.val, hjlt⟩ : Fin k) = j := Fin.ext rfl
              rw [hfin, ← hτv j, hσj]
          | false => simp only [hfσ, Bool.false_eq_true, ↓reduceIte] at hi; cases hi
        · intro ax ha
          cases hfσ : f (splitAssign τ).1 with
          | true => simp only [hfσ, ↓reduceIte] at ha; cases ha
          | false =>
            simp only [hfσ, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at ha
            subst ha
            have hσu_spec := Classical.choose_spec (cube_assign_of_free ρ τu)
            have hσw_spec := Classical.choose_spec (cube_assign_of_free ρ τw)
            have hfu : f (Classical.choose (cube_assign_of_free ρ τu)) = true :=
              (hf (Classical.choose (cube_assign_of_free ρ τu))).mpr hσu_spec.1
            have hfw : f (Classical.choose (cube_assign_of_free ρ τw)) = true :=
              (hf (Classical.choose (cube_assign_of_free ρ τw))).mpr hσw_spec.1
            refine ⟨?_, fun lt hlt => ?_⟩
            · apply mem_pebSubstCNF_vertex
              unfold pebSubstVertexClauses
              rw [hpar]
              simp only [pebSubstInternalClauses, List.mem_flatMap, List.mem_map,
                List.mem_filter, Bool.not_eq_true']
              exact ⟨Classical.choose (cube_assign_of_free ρ τu), ⟨mem_allBoolAssigns k _, hfu⟩,
                Classical.choose (cube_assign_of_free ρ τw), ⟨mem_allBoolAssigns k _, hfw⟩,
                σv, ⟨mem_allBoolAssigns k σv, hfσ⟩, rfl⟩
            · simp only [List.mem_append] at hlt
              rcases hlt with (hu | hw) | hv
              · simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and] at hu
                obtain ⟨j, rfl⟩ := hu
                cases hρj : ρ j with
                | some b =>
                  have hσjb : Classical.choose (cube_assign_of_free ρ τu) j = b := hσu_spec.1 j b hρj
                  rw [hσjb]
                  exact List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ ((mem_cubeForbid_iff ρ u _).mpr ⟨j, b, hρj, rfl⟩)))
                | none =>
                  have hj_mem : j ∈ fc := (mem_freeCoords_iff ρ j).mpr hρj
                  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hj_mem
                  have hσj : Classical.choose (cube_assign_of_free ρ τu) j = τu ⟨idx, hidx_lt⟩ := by
                    rw [← hidx_eq]
                    simpa [fc, List.get_eq_getElem] using hσu_spec.2 ⟨idx, hidx_lt⟩
                  refine List.mem_append_right _ ?_
                  simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and]
                  refine ⟨⟨k + idx, by omega⟩, ?_⟩
                  have hnot1 : ¬ k + idx < k := by omega
                  have hlt2 : k + idx < k + r := by omega
                  dsimp only [vars]
                  simp only [hnot1, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
                  rw [hidx_eq, hσj, ← hτu ⟨idx, hidx_lt⟩]
              · simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and] at hw
                obtain ⟨j, rfl⟩ := hw
                cases hρj : ρ j with
                | some b =>
                  have hσjb : Classical.choose (cube_assign_of_free ρ τw) j = b := hσw_spec.1 j b hρj
                  rw [hσjb]
                  exact List.mem_append_left _
                    (List.mem_append_right _ ((mem_cubeForbid_iff ρ w _).mpr ⟨j, b, hρj, rfl⟩))
                | none =>
                  have hj_mem : j ∈ fc := (mem_freeCoords_iff ρ j).mpr hρj
                  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hj_mem
                  have hσj : Classical.choose (cube_assign_of_free ρ τw) j = τw ⟨idx, hidx_lt⟩ := by
                    rw [← hidx_eq]
                    simpa [fc, List.get_eq_getElem] using hσw_spec.2 ⟨idx, hidx_lt⟩
                  refine List.mem_append_right _ ?_
                  simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and]
                  refine ⟨⟨k + r + idx, by omega⟩, ?_⟩
                  have hnot1 : ¬ k + r + idx < k := by omega
                  have hnot2 : ¬ k + r + idx < k + r := by omega
                  dsimp only [vars]
                  simp only [hnot1, hnot2, ↓reduceDIte, Nat.add_sub_cancel_left]
                  rw [hidx_eq, hσj, ← hτw ⟨idx, hidx_lt⟩]
              · simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and] at hv
                obtain ⟨j, rfl⟩ := hv
                refine List.mem_append_right _ ?_
                simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and]
                refine ⟨⟨j.val, by omega⟩, ?_⟩
                have hjlt : j.val < k := j.isLt
                dsimp only [vars]
                simp only [hjlt, ↓reduceDIte]
                have hfin : (⟨j.val, hjlt⟩ : Fin k) = j := Fin.ext rfl
                rw [hfin, ← hτv j]
      have hB : 1 + 2 ^ (k + 2 * r + 1) ≤ 1 + 2 ^ (k + 2 * (freeCoords ρ).length + 1) :=
        le_refl _
      obtain ⟨ss1, cOut, hval1, hsp1, hrun1, hsub1⟩ :=
        elim_and_compress (pebSubstCNF G f) vars pref' [c] le_rfl spec hspec hB
      have hcOut_lt : ∀ lt ∈ cOut, ∃ y : Fin G.numVerts, y.val < m ∧ lt ∈ cubeForbid ρ y := by
        intro lt hlt
        have hm' := hsub1 lt hlt
        simp only [pref', List.mem_append] at hm'
        rcases hm' with (hpre | hu) | hw
        · exact hpref_lt lt hpre
        · exact ⟨u, Fin.lt_def.mp hu_lt, hu⟩
        · exact ⟨w, Fin.lt_def.mp hw_lt, hw⟩
      obtain ⟨ss2, hval2, hsp2, hrun2⟩ := ih (Nat.le_of_lt hm) cOut hcOut_lt
      refine ⟨ss1 ++ ss2, ?_, ?_, ?_⟩
      · rw [resConfigValid_append, hval1, hrun1, hval2]; rfl
      · exact resConfigTraceClauseSpace_append_le [c] ss1 ss2 hsp1 (by rw [hrun1]; exact hsp2)
      · rw [resConfigRun_append, hrun1, hrun2]

/-- **Universal Constant-Space Collapse for Single-Cube Authoritarian Gadgets:**
for EVERY arity `1 ≤ k`, EVERY Boolean gadget `f` whose positive set `{σ | f σ = true}` is a
single partial cube `ρ` (`IsSingleCube f ρ`), and EVERY fan-in-2 DAG `G : PebDAG`,
`pebSubstCNF G f` has a `ResConfigProof` of clause space at most `1 + 2 ^ (k + 2 * r + 1)`
where `r = (freeCoords ρ).length ≤ k` (hence constant `O(1)` independent of `G`). -/
theorem singleCubeGadget_const_clauseSpace {k : Nat} (hk : 1 ≤ k)
    {f : (Fin k → Bool) → Bool} (ρ : Fin k → Option Bool) (hf : IsSingleCube f ρ)
    (G : PebDAG) :
    ∃ π : ResConfigProof (pebSubstCNF G f),
      π.clauseSpace ≤ 1 + 2 ^ (k + 2 * (freeCoords ρ).length + 1) := by
  let fc := freeCoords ρ
  let r := fc.length
  let vars : Fin r → Fin (k * G.numVerts) := fun idx => substVar k G.sink fc[idx.val]
  let pref : Clause (k * G.numVerts) := cubeForbid ρ G.sink
  let spec : (Fin r → Bool) → Sum Nat (Clause (k * G.numVerts)) := fun τ =>
    let σ := Classical.choose (cube_assign_of_free ρ τ)
    .inr (forbidBlockClause (substVar k G.sink) σ)
  have hspec : ∀ τ,
      (∀ i, spec τ = .inl i →
        i < ([] : List (Clause (k * G.numVerts))).length ∧
        ∀ lt ∈ ([] : List (Clause (k * G.numVerts))).getD i [],
          lt ∈ pref ++ forbidBlockClause vars τ) ∧
      (∀ ax, spec τ = .inr ax →
        ax ∈ pebSubstCNF G f ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars τ) := by
    intro τ
    constructor
    · intro i hi; simp [spec] at hi
    · intro ax ha
      simp only [spec, Sum.inr.injEq] at ha
      subst ha
      have hσ_spec := Classical.choose_spec (cube_assign_of_free ρ τ)
      have hfσ : f (Classical.choose (cube_assign_of_free ρ τ)) = true :=
        (hf (Classical.choose (cube_assign_of_free ρ τ))).mpr hσ_spec.1
      refine ⟨?_, fun lt hlt => ?_⟩
      · apply mem_pebSubstCNF_sink
        simp only [pebSubstSinkClauses, List.mem_map, List.mem_filter]
        exact ⟨Classical.choose (cube_assign_of_free ρ τ),
          ⟨mem_allBoolAssigns k _, hfσ⟩, rfl⟩
      · simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and] at hlt
        obtain ⟨j, rfl⟩ := hlt
        cases hρj : ρ j with
        | some b =>
          have hσjb : Classical.choose (cube_assign_of_free ρ τ) j = b := hσ_spec.1 j b hρj
          rw [hσjb]
          exact List.mem_append_left _ ((mem_cubeForbid_iff ρ G.sink _).mpr ⟨j, b, hρj, rfl⟩)
        | none =>
          have hj_mem : j ∈ fc := (mem_freeCoords_iff ρ j).mpr hρj
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hj_mem
          have hσj : Classical.choose (cube_assign_of_free ρ τ) j = τ ⟨idx, hidx_lt⟩ := by
            rw [← hidx_eq]
            simpa [fc, List.get_eq_getElem] using hσ_spec.2 ⟨idx, hidx_lt⟩
          refine List.mem_append_right _ ?_
          simp only [forbidBlockClause, List.mem_map, List.mem_finRange, true_and]
          refine ⟨⟨idx, hidx_lt⟩, ?_⟩
          dsimp only [vars]
          rw [hidx_eq, hσj]
  have hr_le : r ≤ k := freeCoords_length_le ρ
  have hB0 : 1 + 2 ^ (r + 1) ≤ 1 + 2 ^ (k + 2 * r + 1) :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) 1
  obtain ⟨ss0, c0, hval0, hsp0, hrun0, hsub0⟩ :=
    elim_and_compress (pebSubstCNF G f) vars pref [] (Nat.zero_le 1) spec hspec hB0
  have hc0_lt : ∀ lt ∈ c0, ∃ y : Fin G.numVerts, y.val < G.numVerts ∧ lt ∈ cubeForbid ρ y :=
    fun lt hlt => ⟨G.sink, G.sink.isLt, hsub0 lt hlt⟩
  obtain ⟨ss1, hval1, hsp1, hrun1⟩ :=
    singleCube_shrink_frontier hk hf G.numVerts le_rfl c0 hc0_lt
  let π : ResConfigProof (pebSubstCNF G f) := {
    steps := ss0 ++ ss1
    valid := by rw [resConfigValid_append, hval0, hrun0, hval1]; rfl
    derives_nil := by rw [resConfigRun_append, hrun0, hrun1]; exact List.mem_singleton_self _
  }
  refine ⟨π, resConfigTraceClauseSpace_append_le [] ss0 ss1 hsp0 (by rw [hrun0]; exact hsp1)⟩

/-- Binary dictator gadget `f(x₀, x₁) = x₀`. -/
def dictator2Gadget : (Fin 2 → Bool) → Bool :=
  fun σ => σ ⟨0, by decide⟩

/-- `dictator2Gadget` is authoritarian: coordinate `0` determines the output. -/
theorem dictator2Gadget_isAuthoritarian : IsAuthoritarian dictator2Gadget := by
  intro hf
  obtain ⟨σ, h0, hval⟩ := isNonAuthoritarian_single hf ⟨0, by decide⟩ false true
  have hd : dictator2Gadget σ = false := by simpa [dictator2Gadget] using h0
  rw [hd] at hval
  cases hval

/-- Universal `O(1)` clause-space collapse (`≤ 9`) for `and2Gadget` across ALL `PebDAG`s. -/
theorem and2Gadget_const_clauseSpace (G : PebDAG) :
    ∃ π : ResConfigProof (pebSubstCNF G and2Gadget), π.clauseSpace ≤ 9 := by
  let ρ : Fin 2 → Option Bool := fun _ => some true
  have hfree : freeCoords ρ = [] := by
    simp [freeCoords, ρ]
  have hcube : IsSingleCube and2Gadget ρ := by
    intro σ
    simp only [and2Gadget, Bool.and_eq_true, ρ]
    constructor
    · rintro ⟨h0, h1⟩ j b hjb
      cases hjb
      fin_cases j <;> assumption
    · intro h
      exact ⟨h ⟨0, by decide⟩ true rfl, h ⟨1, by decide⟩ true rfl⟩
  obtain ⟨π, hsp⟩ := singleCubeGadget_const_clauseSpace (by decide : 1 ≤ 2) ρ hcube G
  rw [hfree, List.length_nil] at hsp
  exact ⟨π, le_trans hsp (by decide)⟩

/-- Universal `O(1)` clause-space collapse (`≤ 33`) for `dictator2Gadget` across ALL `PebDAG`s. -/
theorem dictator2Gadget_const_clauseSpace (G : PebDAG) :
    ∃ π : ResConfigProof (pebSubstCNF G dictator2Gadget), π.clauseSpace ≤ 33 := by
  let ρ : Fin 2 → Option Bool := fun j => if j = ⟨0, by decide⟩ then some true else none
  have hfree : freeCoords ρ = [⟨1, by decide⟩] := by decide
  have hcube : IsSingleCube dictator2Gadget ρ := by
    intro σ
    simp only [dictator2Gadget, ρ]
    constructor
    · intro h0 j b hjb
      fin_cases j
      · simp at hjb; subst hjb; exact h0
      · simp at hjb
    · intro h
      exact h ⟨0, by decide⟩ true rfl
  obtain ⟨π, hsp⟩ := singleCubeGadget_const_clauseSpace (by decide : 1 ≤ 2) ρ hcube G
  rw [hfree, List.length_singleton] at hsp
  exact ⟨π, le_trans hsp (by decide)⟩

/-- **Tightness / Authoritarian Collapse Theorem (`authoritarian_collapses_space`):**
while non-authoritarian gadgets force `bwPebCost G ≤ clauseSpace + 3` universally (`bsn_nonAuth_clauseSpace_ge_bwPeb`),
concrete authoritarian gadgets such as `idGadget` (`≤ 3`), `and2Gadget` (`≤ 9`), and
`dictator2Gadget` (`≤ 33`) collapse `pebSubstCNF G f` to `O(1)` clause space across EVERY
fan-in-2 DAG `G : PebDAG`. (Non-authoritarianism is sufficient rather than strictly necessary, as
`or2Gadget` is authoritarian yet `pebOR2CNF` still captures `bwPebCost` up to `+ 3`.) -/
theorem authoritarian_collapses_space :
    (IsAuthoritarian idGadget ∧ ∀ G : PebDAG,
      ∃ π : ResConfigProof (pebSubstCNF G idGadget), π.clauseSpace ≤ 3) ∧
    (IsAuthoritarian and2Gadget ∧ ∀ G : PebDAG,
      ∃ π : ResConfigProof (pebSubstCNF G and2Gadget), π.clauseSpace ≤ 9) ∧
    (IsAuthoritarian dictator2Gadget ∧ ∀ G : PebDAG,
      ∃ π : ResConfigProof (pebSubstCNF G dictator2Gadget), π.clauseSpace ≤ 33) ∧
    IsAuthoritarian or2Gadget :=
  ⟨⟨idGadget_isAuthoritarian, fun G =>
      let ⟨π, hsp, _⟩ := idGadget_const_clauseSpace G; ⟨π, hsp⟩⟩,
   ⟨and2Gadget_isAuthoritarian, and2Gadget_const_clauseSpace⟩,
   ⟨dictator2Gadget_isAuthoritarian, dictator2Gadget_const_clauseSpace⟩,
   or2Gadget_isAuthoritarian⟩

end PNP.BSNUniversalSpaceProjectionCore
