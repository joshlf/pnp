/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import PNP.ABSRWGeneratorLowerBounds
import PNP.BlackboardSpaceSimulations
import PNP.GalesiPudlakThapenCPSpace
import PNP.PCRShadowLocalityAndMatching

/-!
# Algebraic vs. Semi-Algebraic Blackboard Proof-Space Atlas

Combines our semi-algebraic Cutting Planes line-space completeness and tradeoffs
(`PNP.GalesiPudlakThapenCPSpace`), `PCR` term/monomial-space-to-width and quadratic
Resolution total-space lower bounds (`PNP.GalesiKolodziejczykThapenPCRSpace`), and shadow-locality
`(s, 2)`-online-matching and `PHP` linear `PCR` monomial-space lower bounds
(`PNP.PCRShadowLocalityAndMatching`) with our explicit `8`-regular `(n / 604, 2)` boundary
expander (`PNP.ABSRWBoundaryExpansion`, `PNP.ABSRWGeneratorLowerBounds`) to prove:

1. **Atserias–Dalmau Resolution Clause-Space Bridge (`resClauseSpace_bounds_dagWidth`):**
   Every `ResSpaceProof cnf` of clause space `s` yields a `DAGResProof cnf` of width
   `≤ s + cnfWidth cnf` via `ADFamily`.
2. **Size–Degree vs. Space Decoupling on `3`-CNF Expander `Tseitin` over `𝔽₂`
   (`tseitin_pcr_f2_poly_size_yet_superconst_space`):**
   Constructs the explicit `3`-CNF Tseitin encoding `expanderTseitin3CNF (explicitExpanderMat m) b`
   over the `(m / 604, 2)` boundary expander, proving:
   - Over `𝔽₂` (`ZMod 2`), it admits a **linear-size (`O(m)` steps), bounded-degree (`≤ 3`)**
     `PCRSpaceProof (ZMod 2)` refutation (and `PCRProof (ZMod 2)` refutation) via constructive
     Gaussian elimination (`f2_inconsistent_has_dual_cert`);
   - YET every `DAGResProof` requires linear width (`≥ m / 4832`), every `PCR_{F}` blackboard
     refutation over *every* field `[Field F]` (including `𝔽₂`!) requires `Ω(√m)` monomial and term
     space, every `ResSpaceProof` requires `Ω(m)` clause space and `Ω(m^2)` total literal space,
     and `CPSpaceProof` solves it in constant line space `≤ 5`.
3. **Master Semi-Algebraic vs. Algebraic Space Separation & Grand Atlas
   (`cp_const_space_strictly_separates_from_pcr_and_res_space`,
   `blackboard_proof_space_grand_atlas`):**
   Unconditional `O(1)` (`≤ 5` / `≤ 4`) Cutting Planes line space vs. `Ω(n)` `PCR_F` monomial
   space (on `PHP_n`, `(s, 2)`-online-matching CNFs, and `(2s, 2 + δ)`-bipartite expanders),
   vs. `Ω(√n)` `PCR_F` monomial space on `O(m)`-refutable `3`-CNF `Tseitin` over `𝔽₂`, and vs.
   `Ω(n)` Resolution clause space and `Ω(n^2)` Resolution total literal space.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.GalesiPudlakThapenCPSpace
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.PCRShadowLocalityAndMatching

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem sum_finRange_eq_univ_sum {M : Nat} {α : Type} [AddCommMonoid α]
    (f : Fin M → α) : ((List.finRange M).map f).sum = ∑ i : Fin M, f i := by
  induction M with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      exact congrArg (f 0 + ·) (ih fun j => f j.succ)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier
  (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff
   f2LinearSystem_unsat_of_dual_cert f2_left_kernel_exists)
open PNP.ABSRWGenerator
  (explicitExpanderMat explicitExpanderMat_exactRowWeight explicitExpanderMat_rowWeight_le_8
   explicitExpanderMat_boundary_expander IsBoundaryExpander HasExactRowWeight
   boundaryExpander_subsys_sat flipBit f2Dot_flipBit f2Dot_eq_xorList
   RowBlockSystem rowBlockSystem_dagRes_width_lb
   absrw_f2LinearSystem_dagRes_exp_lower_bound f2_inconsistent_has_dual_cert)

/-! ## Section 1: Atserias–Dalmau Clause Space & Quadratic Total Space Bridge -/

/-- Any `ResSpaceProof cnf` has `1 ≤ resClauseSpace π`. -/
theorem one_le_resClauseSpace {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    1 ≤ resClauseSpace π := by
  have hmem : [] ∈ resSpaceRun [] π.steps := π.derives_nil
  have hcfg : 1 ≤ cfgResClauseSpace (resSpaceRun [] π.steps) := by
    dsimp only [cfgResClauseSpace]
    exact Finset.card_pos.mpr ⟨clauseSet [], List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨[], hmem, rfl⟩)⟩
  have htrace : resSpaceRun [] π.steps ∈ resSpaceTrace [] π.steps := by
    clear hcfg hmem
    suffices h : ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n)),
        resSpaceRun cfg ss ∈ resSpaceTrace cfg ss from h [] π.steps
    intro cfg ss
    induction ss generalizing cfg with
    | nil => exact List.mem_cons_self
    | cons s ss ih => exact List.mem_cons_of_mem _ (ih (ResSpaceStep.next cfg s))
  have hle : cfgResClauseSpace (resSpaceRun [] π.steps) ≤ resClauseSpace π := by
    dsimp only [resClauseSpace, resTraceClauseSpace]
    clear hcfg hmem
    suffices h : ∀ (xs : List (List (Clause n))) (m : List (Clause n)) (init : Nat),
        m ∈ xs → cfgResClauseSpace m ≤ xs.foldl (fun acc cfg => max acc (cfgResClauseSpace cfg)) init from
      h (resSpaceTrace [] π.steps) (resSpaceRun [] π.steps) 0 htrace
    intro xs m init hm
    induction xs generalizing init with
    | nil => cases hm
    | cons y ys ih =>
        have hinit : ∀ (zs : List (List (Clause n))) (z0 : Nat),
            z0 ≤ zs.foldl (fun acc cfg => max acc (cfgResClauseSpace cfg)) z0 := by
          intro zs z0
          induction zs generalizing z0 with
          | nil => exact le_refl _
          | cons z zs' ihz => exact le_trans (le_max_left z0 _) (ihz _)
        rcases List.mem_cons.mp hm with rfl | htail
        · exact le_trans (le_max_right init _) (hinit ys _)
        · exact ih (max init (cfgResClauseSpace y)) htail
  exact le_trans hcfg hle

private def paSatisfiesClause {n : Nat} (α : PartialAssign n) (c : Clause n) : Prop :=
  ∃ l ∈ c, α l.var = some l.sign

private theorem paSatisfiesClause_mono {n : Nat} {α β : PartialAssign n} (hsub : paSub α β)
    {c : Clause n} (h : paSatisfiesClause α c) : paSatisfiesClause β c := by
  obtain ⟨l, hl, hval⟩ := h
  exact ⟨l, hl, hsub l.var l.sign hval⟩

private theorem paSatisfiesClause_of_clauseSet_eq {n : Nat} {α : PartialAssign n}
    {c₁ c₂ : Clause n} (heq : clauseSet c₁ = clauseSet c₂) (h : paSatisfiesClause α c₁) :
    paSatisfiesClause α c₂ := by
  obtain ⟨l, hl, hval⟩ := h
  have hmem : l ∈ clauseSet c₂ := heq ▸ List.mem_toFinset.mpr hl
  exact ⟨l, List.mem_toFinset.mp hmem, hval⟩

private theorem cfgResClauseSpace_append_fresh {n : Nat} (cfg : List (Clause n)) (c : Clause n)
    (hfresh : ∀ c₀ ∈ cfg, clauseSet c₀ ≠ clauseSet c) :
    cfgResClauseSpace (cfg ++ [c]) = cfgResClauseSpace cfg + 1 := by
  dsimp only [cfgResClauseSpace]
  have hset : ((cfg ++ [c]).map clauseSet).toFinset =
      insert (clauseSet c) (cfg.map clauseSet).toFinset := by
    ext s
    simp only [List.map_append, List.map_singleton, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hnin : clauseSet c ∉ (cfg.map clauseSet).toFinset := by
    intro hmem
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨c₀, hc₀, heq⟩ := hmem
    exact hfresh c₀ hc₀ heq
  rw [hset, Finset.card_insert_of_notMem hnin]

private theorem cfgResClauseSpace_mono_append {n : Nat} (cfg : List (Clause n)) (c : Clause n) :
    cfgResClauseSpace cfg ≤ cfgResClauseSpace (cfg ++ [c]) :=
  cfgResClauseSpace_le_of_subset fun _ hx => List.mem_append_left [c] hx

/-- **Atserias–Dalmau Resolution Clause-Space Bridge (`resClauseSpace_bounds_dagWidth`):**
If `cnfWidth cnf ≤ k` and `π : ResSpaceProof cnf`, then `cnf` admits a `DAGResProof cnf` of
width at most `resClauseSpace π + k`. -/
theorem resClauseSpace_bounds_dagWidth {n : Nat} {cnf : CNF n} (k : Nat)
    (hk : cnfWidth cnf ≤ k) (π : ResSpaceProof cnf) :
    ∃ π_dag : DAGResProof cnf, π_dag.width ≤ resClauseSpace π + k := by
  classical
  let s := resClauseSpace π
  let W := s + k
  have hkW : cnfWidth cnf ≤ W := le_trans hk (Nat.le_add_left k s)
  rcases ad_or_dagRes_of_cnfWidth_le hkW with hres | hfam
  · exact hres
  · obtain ⟨ℋ⟩ := hfam
    exfalso
    have htrace_le : ∀ m ∈ resSpaceTrace [] π.steps, cfgResClauseSpace m ≤ s := by
      intro m hm
      dsimp only [s, resClauseSpace, resTraceClauseSpace]
      suffices h : ∀ (xs : List (List (Clause n))) (init : Nat),
          m ∈ xs → cfgResClauseSpace m ≤ xs.foldl (fun acc cfg => max acc (cfgResClauseSpace cfg)) init from
        h (resSpaceTrace [] π.steps) 0 hm
      intro xs init hm'
      induction xs generalizing init with
      | nil => cases hm'
      | cons y ys ih =>
          have hinit : ∀ (zs : List (List (Clause n))) (z0 : Nat),
              z0 ≤ zs.foldl (fun acc cfg => max acc (cfgResClauseSpace cfg)) z0 := by
            intro zs z0
            induction zs generalizing z0 with
            | nil => exact le_refl _
            | cons z zs' ihz => exact le_trans (le_max_left z0 _) (ihz _)
          rcases List.mem_cons.mp hm' with rfl | htail
          · exact le_trans (le_max_right init _) (hinit ys _)
          · exact ih (max init (cfgResClauseSpace y)) htail
    have hinv : ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n)) (α : PartialAssign n),
        resSpaceValid cnf cfg ss = true →
        (∀ m ∈ resSpaceTrace cfg ss, cfgResClauseSpace m ≤ s) →
        ℋ.mem α →
        paCard α ≤ cfgResClauseSpace cfg →
        (∀ c ∈ cfg, paSatisfiesClause α c) →
        ∃ α_end : PartialAssign n, ℋ.mem α_end ∧ ∀ c ∈ resSpaceRun cfg ss, paSatisfiesClause α_end c := by
      intro cfg ss
      induction ss generalizing cfg with
      | nil =>
          intro α _ _ hα _ hsat
          exact ⟨α, hα, hsat⟩
      | cons st rest ih =>
          intro α hval htr hα hcard hsat
          rw [resSpaceValid, Bool.and_eq_true] at hval
          have htr_rest : ∀ m ∈ resSpaceTrace (ResSpaceStep.next cfg st) rest,
              cfgResClauseSpace m ≤ s :=
            fun m hm => htr m (List.mem_cons_of_mem _ hm)
          have hnext_le : cfgResClauseSpace (ResSpaceStep.next cfg st) ≤ s := by
            apply htr_rest
            cases rest <;> simp [resSpaceTrace]
          cases st with
          | axiomClause c =>
              have hc : c ∈ cnf := of_decide_eq_true hval.1
              by_cases hsat_c : paSatisfiesClause α c
              · refine ih (cfg ++ [c]) α hval.2 htr_rest hα
                  (le_trans hcard (cfgResClauseSpace_mono_append cfg c)) fun d hd => ?_
                rcases List.mem_append.mp hd with h1 | h2
                · exact hsat d h1
                · obtain rfl := List.mem_singleton.mp h2; exact hsat_c
              · have hfresh : ∀ c₀ ∈ cfg, clauseSet c₀ ≠ clauseSet c := by
                  intro c₀ hc₀ heq
                  exact hsat_c (paSatisfiesClause_of_clauseSet_eq heq (hsat c₀ hc₀))
                have hadd : cfgResClauseSpace (cfg ++ [c]) = cfgResClauseSpace cfg + 1 :=
                  cfgResClauseSpace_append_fresh cfg c hfresh
                have hcard_lt : paCard α + clauseWidth c ≤ W + 1 := by
                  have hcw := clauseWidth_le_cnfWidth hc
                  have hs1 : cfgResClauseSpace cfg + 1 ≤ s := by rw [← hadd]; exact hnext_le
                  dsimp only [W]; omega
                obtain ⟨l, hl, β, hβ, hsub, hcardβ, hlβ⟩ :=
                  ℋ.extend_satisfies_clause hα hc hcard_lt
                refine ih (cfg ++ [c]) β hval.2 htr_rest hβ (by omega) fun d hd => ?_
                rcases List.mem_append.mp hd with h1 | h2
                · exact paSatisfiesClause_mono hsub (hsat d h1)
                · obtain rfl := List.mem_singleton.mp h2; exact ⟨l, hl, hlβ⟩
          | weaken idx c =>
              have hs_val := hval.1
              dsimp only [ResSpaceStep.isValid] at hs_val
              rcases hget : cfg[idx]? with _ | c₀
              · rw [hget] at hs_val; cases hs_val
              · rw [hget] at hs_val
                have hc₀ : c₀ ∈ cfg := List.mem_of_getElem? hget
                have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                  of_decide_eq_true (List.all_eq_true.mp hs_val lt hlt)
                obtain ⟨l, hl, hlα⟩ := hsat c₀ hc₀
                have hsat_c : paSatisfiesClause α c := ⟨l, hsub l hl, hlα⟩
                refine ih (cfg ++ [c]) α hval.2 htr_rest hα
                  (le_trans hcard (cfgResClauseSpace_mono_append cfg c)) fun d hd => ?_
                rcases List.mem_append.mp hd with h1 | h2
                · exact hsat d h1
                · obtain rfl := List.mem_singleton.mp h2; exact hsat_c
          | resolve v iL iR c =>
              have hs_val := hval.1
              dsimp only [ResSpaceStep.isValid] at hs_val
              rcases hL : cfg[iL]? with _ | cL
              · rw [hL] at hs_val; cases hs_val
              · rcases hR : cfg[iR]? with _ | cR
                · rw [hL, hR] at hs_val; cases hs_val
                · rw [hL, hR] at hs_val
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hs_val
                  obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hs_val
                  obtain ⟨lL, hlL, hvL⟩ := hsat cL (List.mem_of_getElem? hL)
                  obtain ⟨lR, hlR, hvR⟩ := hsat cR (List.mem_of_getElem? hR)
                  have hsat_c : paSatisfiesClause α c := by
                    rcases hsubL lL hlL with rfl | hinL
                    · rcases hsubR lR hlR with rfl | hinR
                      · dsimp only at hvL hvR; rw [hvL] at hvR; cases hvR
                      · exact ⟨lR, hinR, hvR⟩
                    · exact ⟨lL, hinL, hvL⟩
                  refine ih (cfg ++ [c]) α hval.2 htr_rest hα
                    (le_trans hcard (cfgResClauseSpace_mono_append cfg c)) fun d hd => ?_
                  rcases List.mem_append.mp hd with h1 | h2
                  · exact hsat d h1
                  · obtain rfl := List.mem_singleton.mp h2; exact hsat_c
          | erase keep =>
              have hs_val := hval.1
              simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hs_val
              let cfg' := keep.map fun i => cfg.getD i []
              have hsat' : ∀ c ∈ cfg', paSatisfiesClause α c := by
                intro c hc
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
                have hilt := hs_val.2 i hi
                rw [bbGetD_eq_getElem cfg hilt []]
                exact hsat _ (List.getElem_mem hilt)
              let S := (cfg'.map clauseSet).toFinset
              have hexS : ∀ s0 ∈ S, ∃ l ∈ s0, α l.var = some l.sign := by
                intro s0 hs0
                rw [List.mem_toFinset, List.mem_map] at hs0
                obtain ⟨c, hc, rfl⟩ := hs0
                obtain ⟨l, hl, hval_l⟩ := hsat' c hc
                exact ⟨l, List.mem_toFinset.mpr hl, hval_l⟩
              let pickLit : { s0 // s0 ∈ S } → Lit n := fun x => Classical.choose (hexS x.1 x.2)
              let vs : List (Fin n) := S.attach.toList.map fun x => (pickLit x).var
              let α' := restrictToVars α vs
              have hcard_vs : vs.length = cfgResClauseSpace cfg' := by
                dsimp only [vs, cfgResClauseSpace, S]
                rw [List.length_map, Finset.length_toList, Finset.card_attach]
              have hα' : ℋ.mem α' := ℋ.sub_closed hα (restrictToVars_paSub α vs)
              have hcard' : paCard α' ≤ cfgResClauseSpace cfg' := by
                rw [← hcard_vs]; exact paCard_restrictToVars_le α vs
              have hsat_α' : ∀ c ∈ cfg', paSatisfiesClause α' c := by
                intro c hc
                have hcS : clauseSet c ∈ S :=
                  List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
                let x : { s0 // s0 ∈ S } := ⟨clauseSet c, hcS⟩
                have hl_spec := Classical.choose_spec (hexS x.1 x.2)
                have hl_mem : pickLit x ∈ c := List.mem_toFinset.mp hl_spec.1
                have hv_mem : (pickLit x).var ∈ vs := by
                  apply List.mem_map.mpr
                  exact ⟨x, Finset.mem_toList.mpr (Finset.mem_attach S x), rfl⟩
                refine ⟨pickLit x, hl_mem, ?_⟩
                dsimp only [α', restrictToVars]
                simp only [hv_mem, ↓reduceIte]
                exact hl_spec.2
              exact ih cfg' α' hval.2 htr_rest hα' hcard' hsat_α'
    obtain ⟨α_end, _, hsat_end⟩ :=
      hinv [] π.steps (emptyAssign n) π.valid htrace_le ℋ.empty_mem
        (by simp [cfgResClauseSpace, paCard_emptyAssign]) (fun _ h => by cases h)
    obtain ⟨l, hl, _⟩ := hsat_end [] π.derives_nil
    cases hl

/-- **Atserias–Dalmau Linear Resolution Clause-Space Lower Bound (`resClauseSpace_ge_width_minus_cnfWidth`):**
If `cnfWidth cnf ≤ k` and every `DAGResProof cnf` has width at least `w`, then every
`π : ResSpaceProof cnf` satisfies `w - k ≤ resClauseSpace π`. -/
theorem resClauseSpace_ge_width_minus_cnfWidth {n : Nat} {cnf : CNF n} (k w : Nat)
    (hk : cnfWidth cnf ≤ k) (hw : ∀ π_dag : DAGResProof cnf, w ≤ π_dag.width)
    (π : ResSpaceProof cnf) :
    w - k ≤ resClauseSpace π := by
  obtain ⟨π_dag, hwid⟩ := resClauseSpace_bounds_dagWidth k hk π
  have hge := hw π_dag
  omega

/-- **Simulation-Derived Linear Resolution Clause-Space Lower Bound (`resClauseSpace_ge_pcrSpace_sub`):**
Whenever every `PCRSpaceProof F cnf` has `L < pcrMonomialSpace π_pcr`, every `ResSpaceProof cnf`
has `L < resClauseSpace π + 6` via `pcr_simulates_res_preserving_space`. -/
theorem resClauseSpace_ge_pcrSpace_sub (F : Type) [Field F] {n : Nat} {cnf : CNF n} (L : Nat)
    (hlb : ∀ π_pcr : PCRSpaceProof F cnf, L < pcrMonomialSpace π_pcr)
    (π : ResSpaceProof cnf) :
    L < resClauseSpace π + 6 := by
  let sim := pcr_simulates_res_preserving_space F π
  have h1 := hlb sim.1
  have h2 := sim.2.1
  omega

/-! ## Section 2: `PCR` Degree Measure & `3`-CNF Expander `Tseitin` over `𝔽₂` -/

/-- Total polynomial degree of a sparse polynomial `p : SparsePoly F m`. -/
noncomputable def pcrPolyDegree {F : Type} [CommRing F] {m : Nat} (p : SparsePoly F m) : Nat :=
  (sparsePolyToMvPoly p).totalDegree

/-- Maximum polynomial degree across a single `PCR` configuration `cfg`. -/
noncomputable def cfgPCRMaxDegree {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) : Nat :=
  (cfg.map pcrPolyDegree).foldl max 0

/-- Maximum polynomial degree attained along `pcrSpaceTrace cfg ss`. -/
noncomputable def pcrTraceMaxDegree {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F (2 * m))) (ss : List (PCRSpaceStep F m)) : Nat :=
  (pcrSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgPCRMaxDegree m)) 0

/-- Maximum polynomial degree of a `PCRSpaceProof F cnf`. -/
noncomputable def pcrSpaceMaxDegree {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) : Nat :=
  pcrTraceMaxDegree [] π.steps

private theorem foldl_max_le_bound {α : Type*} (f : α → Nat) (xs : List α)
    (init bound : Nat) (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      exact ih (max init (f x)) (max_le hinit (hall x List.mem_cons_self))
        (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem foldl_max_elem_le {xs : List Nat} (init : Nat) {x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      have hinit : ∀ (zs : List Nat) (z0 : Nat), z0 ≤ zs.foldl max z0 := by
        intro zs z0
        induction zs generalizing z0 with
        | nil => exact le_refl _
        | cons z zs' ihz => exact le_trans (le_max_left z0 _) (ihz _)
      rcases List.mem_cons.mp hx with rfl | ht
      · exact le_trans (le_max_right init _) (hinit ys _)
      · exact ih (max init y) ht

private theorem pcrPolyDegree_append {F : Type} [CommRing F] {m : Nat}
    (p q : SparsePoly F m) :
    pcrPolyDegree (p ++ q) ≤ max (pcrPolyDegree p) (pcrPolyDegree q) := by
  dsimp only [pcrPolyDegree]
  have hadd : sparsePolyToMvPoly (p ++ q) = sparsePolyToMvPoly p + sparsePolyToMvPoly q := by
    dsimp only [sparsePolyToMvPoly, SparsePoly.evalHom]
    rw [List.map_append, List.sum_append]
  rw [hadd]
  exact MvPolynomial.totalDegree_add _ _

private theorem pcrPolyDegree_le_of_all_len {F : Type} [CommRing F] {m : Nat}
    (p : SparsePoly F m) (d : Nat) (h : ∀ tm ∈ p, tm.2.length ≤ d) :
    pcrPolyDegree p ≤ d := by
  induction p with
  | nil =>
      dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
      simp
  | cons tm rest ih =>
      rcases tm with ⟨c, mon⟩
      have hhead : pcrPolyDegree [(c, mon)] ≤ d := by
        dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, Nat.zero_add]
        have hmon : (mon.map MvPolynomial.X : List (MvPolynomial (Fin m) F)).prod.totalDegree ≤
            mon.length := by
          clear ih h c
          induction mon with
          | nil => simp
          | cons v vs ihv =>
              simp only [List.map_cons, List.prod_cons, List.length_cons]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              have hv : (MvPolynomial.X v : MvPolynomial (Fin m) F).totalDegree ≤ 1 :=
                totalDegree_X_le_one _
              omega
        exact le_trans hmon (h (c, mon) List.mem_cons_self)
      have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hcat := pcrPolyDegree_append [(c, mon)] rest
      exact le_trans hcat (max_le hhead htail)

private theorem pcrTraceMaxDegree_le_of_step_poly {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F (2 * m))) (ss : List (PCRSpaceStep F m)) (D : Nat)
    (hcfg : cfgPCRMaxDegree cfg ≤ D)
    (hstep : ∀ s ∈ ss, match s with
      | .zeroStep | .erase _ => True
      | .axiomClause _ p | .boolStep _ p | .twinStep _ p
      | .linCombStep _ _ _ _ p | .mulVarStep _ _ p => pcrPolyDegree p ≤ D) :
    pcrTraceMaxDegree cfg ss ≤ D := by
  refine foldl_max_le_bound cfgPCRMaxDegree (pcrSpaceTrace cfg ss) 0 D (Nat.zero_le D) ?_
  intro c hc
  induction ss generalizing cfg with
  | nil =>
      dsimp only [pcrSpaceTrace] at hc
      rw [List.mem_singleton] at hc; subst hc; exact hcfg
  | cons s rest ih =>
      dsimp only [pcrSpaceTrace] at hc
      rcases List.mem_cons.mp hc with rfl | htail
      · exact hcfg
      · refine ih (s.next cfg) ?_ (fun s' hs' => hstep s' (List.mem_cons_of_mem s hs')) htail
        have hcur := hstep s List.mem_cons_self
        cases s with
        | zeroStep =>
            dsimp only [PCRSpaceStep.next, cfgPCRMaxDegree] at hcfg ⊢
            rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            refine max_le hcfg ?_
            dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
            simp
        | axiomClause _ p | boolStep _ p | twinStep _ p
        | linCombStep _ _ _ _ p | mulVarStep _ _ p =>
            dsimp only [PCRSpaceStep.next, cfgPCRMaxDegree] at hcfg ⊢
            rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact max_le hcfg hcur
        | erase keep =>
            dsimp only [PCRSpaceStep.next, cfgPCRMaxDegree] at hcfg ⊢
            apply foldl_max_le_bound id _ 0 D (Nat.zero_le D)
            intro d hd
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
            by_cases hilt : i < cfg.length
            · rw [bbGetD_eq_getElem cfg hilt []]
              have hmem : pcrPolyDegree (cfg[i]'hilt) ∈ cfg.map pcrPolyDegree :=
                List.mem_map.mpr ⟨_, List.getElem_mem hilt, rfl⟩
              exact le_trans (foldl_max_elem_le 0 hmem) hcfg
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hilt),
                Option.getD_none]
              dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
              simp

/-- Every `m × n` `𝔽₂` matrix with `n < m` admits a non-image target vector `b : Fin m → Bool`. -/
theorem exists_non_image_f2Mat {R C : Nat} (A : F2Matrix R C) (hlt : C < R) :
    ∃ b : Fin R → Bool, ∀ x : Fin C → Bool, f2MatVec A x ≠ b := by
  by_contra hnone
  push Not at hnone
  have hsurj : Function.Surjective (f2MatVec A) := hnone
  have hle := Fintype.card_le_of_surjective (f2MatVec A) hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hpow : 2 ^ C < 2 ^ R := Nat.pow_lt_pow_right (by decide) hlt
  omega

/-- Column variable embedding `j : Fin C ↦ Fin (C + 5 * R)`. -/
def tsColVar (R C : Nat) (j : Fin C) : Fin (C + 5 * R) :=
  ⟨j.val, by omega⟩

/-- Auxiliary Tseitin partial-parity variable `(i, k)` (`k : Fin 5`) inside `Fin (C + 5 * R)`. -/
def tsAuxVar (R C : Nat) (i : Fin R) (k : Fin 5) : Fin (C + 5 * R) :=
  ⟨C + 5 * i.val + k.val, by have := i.isLt; have := k.isLt; omega⟩

/-- The `i`-th row's `j`-th active column variable (`k : Fin 8`) for an exact-weight-`8` matrix `A`. -/
def tsRowColVar {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (i : Fin R) (k : Fin 8) : Fin (C + 5 * R) :=
  let rs := rowSupport A i
  tsColVar R C (rs[k.val]'(by rw [hwt i]; exact k.isLt))

/-- The `6` ternary variable triples encoding one `8`-variable `𝔽₂` parity constraint `A_i · x = b_i`
as a `3`-CNF over `C + 5 * R` variables. -/
def tsRowTriple {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (i : Fin R) (blk : Fin 6) : List (Fin (C + 5 * R)) × Bool :=
  let u0 := tsRowColVar A hwt i ⟨0, by decide⟩
  let u1 := tsRowColVar A hwt i ⟨1, by decide⟩
  let u2 := tsRowColVar A hwt i ⟨2, by decide⟩
  let u3 := tsRowColVar A hwt i ⟨3, by decide⟩
  let u4 := tsRowColVar A hwt i ⟨4, by decide⟩
  let u5 := tsRowColVar A hwt i ⟨5, by decide⟩
  let u6 := tsRowColVar A hwt i ⟨6, by decide⟩
  let u7 := tsRowColVar A hwt i ⟨7, by decide⟩
  let z0 := tsAuxVar R C i ⟨0, by decide⟩
  let z1 := tsAuxVar R C i ⟨1, by decide⟩
  let z2 := tsAuxVar R C i ⟨2, by decide⟩
  let z3 := tsAuxVar R C i ⟨3, by decide⟩
  let z4 := tsAuxVar R C i ⟨4, by decide⟩
  match blk with
  | ⟨0, _⟩ => ([u0, u1, z0], false)
  | ⟨1, _⟩ => ([z0, u2, z1], false)
  | ⟨2, _⟩ => ([z1, u3, z2], false)
  | ⟨3, _⟩ => ([z2, u4, z3], false)
  | ⟨4, _⟩ => ([z3, u5, z4], false)
  | ⟨_ + 5, _⟩ => ([z4, u6, u7], b i)

/-- The `24` clauses (`6` ternary parity blocks) encoding row `i` of `A · x = b`. -/
def tsRowCNF {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (i : Fin R) : CNF (C + 5 * R) :=
  (List.finRange 6).flatMap fun blk =>
    let p := tsRowTriple A hwt b i blk
    parityClausesAux p.1 p.2

/-- Explicit `3`-CNF Tseitin encoding of an exact-weight-`8` inconsistent linear system `A · x = b`. -/
def expanderTseitin3CNF {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) : CNF (C + 5 * R) :=
  (List.finRange R).flatMap fun i => tsRowCNF A hwt b i

private theorem parityClausesAux_len_le_atlas {N : Nat} :
    ∀ (vs : List (Fin N)) (t : Bool) (c : Clause N), c ∈ parityClausesAux vs t → c.length ≤ vs.length
  | [], false, _, hc => by simp [parityClausesAux] at hc
  | [], true, c, hc => by
      simp only [parityClausesAux, ite_true, List.mem_singleton] at hc
      subst hc; exact Nat.le_refl 0
  | v :: vs, t, c, hc => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have h := parityClausesAux_len_le_atlas vs (!t) c₀ hc₀
        simp only [List.length_cons] at h ⊢; omega
      · have h := parityClausesAux_len_le_atlas vs t c₀ hc₀
        simp only [List.length_cons] at h ⊢; omega

/-- Every clause of `expanderTseitin3CNF A hwt b` has width at most `3`. -/
theorem expanderTseitin3CNF_width_le_3 {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) :
    cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 := by
  apply cnfWidth_le_of_all
  intro c hc
  rw [expanderTseitin3CNF, List.mem_flatMap] at hc
  obtain ⟨i, _, hcRow⟩ := hc
  rw [tsRowCNF, List.mem_flatMap] at hcRow
  obtain ⟨blk, _, hcBlk⟩ := hcRow
  have hlen3 : (tsRowTriple A hwt b i blk).1.length = 3 := by
    rcases blk with ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _ | _ <;> simp [tsRowTriple]
  exact le_trans (length_dedupLits_le c)
    (le_trans (parityClausesAux_len_le_atlas _ _ c hcBlk) (le_of_eq hlen3))

/-- Semantic satisfaction of row `i`'s `6` ternary parity blocks under `a : Assignment (C + 5 * R)`. -/
def tsRowSat {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (i : Fin R) (a : Assignment (C + 5 * R)) : Prop :=
  ∀ blk : Fin 6, xorList a (tsRowTriple A hwt b i blk).1 = (tsRowTriple A hwt b i blk).2

private theorem tsRowCNF_eval_true_iff {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (i : Fin R) (a : Assignment (C + 5 * R)) :
    (tsRowCNF A hwt b i).eval a = true ↔ tsRowSat A hwt b i a := by
  simp only [tsRowCNF, CNF.eval, List.all_eq_true, List.mem_flatMap, tsRowSat]
  constructor
  · intro h blk
    have hev : (parityClausesAux (tsRowTriple A hwt b i blk).1 (tsRowTriple A hwt b i blk).2).eval a =
        true := by
      simp only [CNF.eval, List.all_eq_true]
      intro c hc
      exact h c ⟨blk, List.mem_finRange blk, hc⟩
    rw [parityClausesAux_eval] at hev
    exact beq_iff_eq.mp hev
  · intro h c ⟨blk, _, hc⟩
    have hev : (parityClausesAux (tsRowTriple A hwt b i blk).1 (tsRowTriple A hwt b i blk).2).eval a =
        true := by
      rw [parityClausesAux_eval]
      exact beq_iff_eq.mpr (h blk)
    exact (CNF.eval_eq_true_iff _ a).mp hev c hc

private theorem xor_cancel_pairs (x0 x1 x2 x3 x4 x5 x6 x7 z0 z1 z2 z3 z4 target : Bool)
    (h0 : xor x0 (xor x1 (xor z0 false)) = false)
    (h1 : xor z0 (xor x2 (xor z1 false)) = false)
    (h2 : xor z1 (xor x3 (xor z2 false)) = false)
    (h3 : xor z2 (xor x4 (xor z3 false)) = false)
    (h4 : xor z3 (xor x5 (xor z4 false)) = false)
    (h5 : xor z4 (xor x6 (xor x7 false)) = target) :
    xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 (xor x6 (xor x7 false))))))) = target := by
  have hz0 : z0 = xor x0 x1 := by
    clear h1 h2 h3 h4 h5; cases x0 <;> cases x1 <;> cases z0 <;> simp_all
  have hz1 : z1 = xor z0 x2 := by
    clear h0 h2 h3 h4 h5; cases z0 <;> cases x2 <;> cases z1 <;> simp_all
  have hz2 : z2 = xor z1 x3 := by
    clear h0 h1 h3 h4 h5; cases z1 <;> cases x3 <;> cases z2 <;> simp_all
  have hz3 : z3 = xor z2 x4 := by
    clear h0 h1 h2 h4 h5; cases z2 <;> cases x4 <;> cases z3 <;> simp_all
  have hz4 : z4 = xor z3 x5 := by
    clear h0 h1 h2 h3 h5; cases z3 <;> cases x5 <;> cases z4 <;> simp_all
  subst hz4; subst hz3; subst hz2; subst hz1; subst hz0
  simp only [Bool.xor_assoc, Bool.xor_false] at h5 ⊢
  exact h5

private theorem xorList_len_eight {C : Nat} (x : Fin C → Bool) (l : List (Fin C))
    (hl : l.length = 8) :
    xorList x l =
      xor (x (l[0]'(by omega))) (xor (x (l[1]'(by omega))) (xor (x (l[2]'(by omega)))
        (xor (x (l[3]'(by omega))) (xor (x (l[4]'(by omega))) (xor (x (l[5]'(by omega)))
          (xor (x (l[6]'(by omega))) (xor (x (l[7]'(by omega))) false))))))) := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  rfl

private theorem xorList_rowSupport_eq_eight {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (i : Fin R) (x : Fin C → Bool) :
    f2Dot (A i) x =
      let rs := rowSupport A i
      xor (x (rs[0]'(by rw [hwt i]; decide)))
        (xor (x (rs[1]'(by rw [hwt i]; decide)))
          (xor (x (rs[2]'(by rw [hwt i]; decide)))
            (xor (x (rs[3]'(by rw [hwt i]; decide)))
              (xor (x (rs[4]'(by rw [hwt i]; decide)))
                (xor (x (rs[5]'(by rw [hwt i]; decide)))
                  (xor (x (rs[6]'(by rw [hwt i]; decide)))
                    (xor (x (rs[7]'(by rw [hwt i]; decide))) false))))))) := by
  have hxf : f2Dot (A i) x = xorList x (rowSupport A i) := by
    rw [f2Dot_eq_xorList]
    dsimp only [rowSupport]
    have hgo : ∀ l : List (Fin C),
        xorList (fun j => A i j && x j) l = xorList x (l.filter fun j => A i j) := by
      intro l
      induction l with
      | nil => rfl
      | cons j js ih =>
          rw [List.filter_cons]
          cases hA : A i j <;> simp [xorList, hA, ih]
    exact hgo (List.finRange C)
  rw [hxf]
  exact xorList_len_eight x (rowSupport A i) (hwt i)

private theorem tsRowSat_implies_f2Dot {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (i : Fin R) (a : Assignment (C + 5 * R))
    (hsat : tsRowSat A hwt b i a) :
    f2Dot (A i) (fun j => a (tsColVar R C j)) = b i := by
  have h0 := hsat ⟨0, by decide⟩
  have h1 := hsat ⟨1, by decide⟩
  have h2 := hsat ⟨2, by decide⟩
  have h3 := hsat ⟨3, by decide⟩
  have h4 := hsat ⟨4, by decide⟩
  have h5 := hsat ⟨5, by decide⟩
  simp only [tsRowTriple, tsRowColVar, xorList] at h0 h1 h2 h3 h4 h5
  rw [xorList_rowSupport_eq_eight A hwt i]
  exact xor_cancel_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ (b i) h0 h1 h2 h3 h4 h5

private def tsAuxOfColAssign {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (x : Fin C → Bool) (i : Fin R) (k : Fin 5) : Bool :=
  let rs := rowSupport A i
  let x0 := x (rs[0]'(by rw [hwt i]; decide))
  let x1 := x (rs[1]'(by rw [hwt i]; decide))
  let x2 := x (rs[2]'(by rw [hwt i]; decide))
  let x3 := x (rs[3]'(by rw [hwt i]; decide))
  let x4 := x (rs[4]'(by rw [hwt i]; decide))
  let x5 := x (rs[5]'(by rw [hwt i]; decide))
  match k with
  | ⟨0, _⟩ => xor x0 x1
  | ⟨1, _⟩ => xor x0 (xor x1 x2)
  | ⟨2, _⟩ => xor x0 (xor x1 (xor x2 x3))
  | ⟨3, _⟩ => xor x0 (xor x1 (xor x2 (xor x3 x4)))
  | ⟨_ + 4, _⟩ => xor x0 (xor x1 (xor x2 (xor x3 (xor x4 x5))))

private def tsBuildAssign {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (x : Fin C → Bool) : Assignment (C + 5 * R) := fun v =>
  if hv : v.val < C then
    x ⟨v.val, hv⟩
  else
    let off := v.val - C
    let iVal := off / 5
    let kVal := off % 5
    if hi : iVal < R then
      tsAuxOfColAssign A hwt x ⟨iVal, hi⟩ ⟨kVal, Nat.mod_lt off (by decide)⟩
    else false

@[simp] private theorem tsBuildAssign_col {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (x : Fin C → Bool) (j : Fin C) :
    tsBuildAssign A hwt x (tsColVar R C j) = x j := by
  dsimp only [tsBuildAssign, tsColVar]
  simp [j.isLt]

@[simp] private theorem tsBuildAssign_aux {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (x : Fin C → Bool) (i : Fin R) (k : Fin 5) :
    tsBuildAssign A hwt x (tsAuxVar R C i k) = tsAuxOfColAssign A hwt x i k := by
  dsimp only [tsBuildAssign, tsAuxVar]
  have hnot : ¬ C + 5 * i.val + k.val < C := by omega
  have hiVal : (C + 5 * i.val + k.val - C) / 5 = i.val := by omega
  have hkVal : (C + 5 * i.val + k.val - C) % 5 = k.val := by omega
  simp only [hnot, ↓reduceDIte]
  have hiLt : (C + 5 * i.val + k.val - C) / 5 < R := by rw [hiVal]; exact i.isLt
  simp only [hiLt, ↓reduceDIte]
  have hiEq : (⟨(C + 5 * i.val + k.val - C) / 5, hiLt⟩ : Fin R) = i := Fin.ext hiVal
  have hkEq : (⟨(C + 5 * i.val + k.val - C) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k :=
    Fin.ext hkVal
  rw [hiEq, hkEq]

private theorem xor_eight_assoc_lemma (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) :
    xor (xor x0 (xor x1 (xor x2 (xor x3 (xor x4 x5))))) (xor x6 (xor x7 false)) =
      xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 (xor x6 (xor x7 false))))))) := by
  simp only [Bool.xor_assoc, Bool.xor_false]

private theorem xor_pair_cancel_a (a b : Bool) : xor a (xor b (xor a b)) = false := by
  cases a <;> cases b <;> rfl

private theorem xor_triple_cancel_a (a b c : Bool) :
    xor a (xor b (xor c (xor a (xor b c)))) = false := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_quad_cancel_a (a b c d : Bool) :
    xor a (xor b (xor c (xor d (xor a (xor b (xor c d)))))) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_five_cancel_a (a b c d e : Bool) :
    xor a (xor b (xor c (xor d (xor e (xor a (xor b (xor c (xor d e)))))))) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem xor_six_cancel_a (a b c d e f : Bool) :
    xor a (xor b (xor c (xor d (xor e (xor f (xor a (xor b (xor c (xor d (xor e f)))))))))) =
      false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem tsBuildAssign_rowSat {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (x : Fin C → Bool) (i : Fin R) (hrow : f2Dot (A i) x = b i) :
    tsRowSat A hwt b i (tsBuildAssign A hwt x) := by
  intro blk
  rw [xorList_rowSupport_eq_eight A hwt i] at hrow
  have hc : ∀ (r : Nat) (hr : r < 8),
      let rs := rowSupport A i
      tsBuildAssign A hwt x (tsRowColVar A hwt i ⟨r, hr⟩) =
        x (rs[r]'(by rw [hwt i]; exact hr)) := fun r hr =>
    tsBuildAssign_col A hwt x _
  rcases blk with ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | _ | _
  · simp only [tsRowTriple, xorList, hc, tsBuildAssign_aux, tsAuxOfColAssign, Bool.xor_false]
    exact xor_pair_cancel_a _ _
  · simp only [tsRowTriple, xorList, hc, tsBuildAssign_aux, tsAuxOfColAssign, Bool.xor_false,
      Bool.xor_assoc]
    exact xor_triple_cancel_a _ _ _
  · simp only [tsRowTriple, xorList, hc, tsBuildAssign_aux, tsAuxOfColAssign, Bool.xor_false,
      Bool.xor_assoc]
    exact xor_quad_cancel_a _ _ _ _
  · simp only [tsRowTriple, xorList, hc, tsBuildAssign_aux, tsAuxOfColAssign, Bool.xor_false,
      Bool.xor_assoc]
    exact xor_five_cancel_a _ _ _ _ _
  · simp only [tsRowTriple, xorList, hc, tsBuildAssign_aux, tsAuxOfColAssign, Bool.xor_false,
      Bool.xor_assoc]
    exact xor_six_cancel_a _ _ _ _ _ _
  · simp only [tsRowTriple, xorList, hc, tsBuildAssign_aux, tsAuxOfColAssign]
    exact (xor_eight_assoc_lemma _ _ _ _ _ _ _ _).trans hrow

/-- If `A · x = b` has no solution over `𝔽₂`, then `expanderTseitin3CNF A hwt b` is unsatisfiable. -/
theorem expanderTseitin3CNF_unsat {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (b : Fin R → Bool) (hnon : ∀ x : Fin C → Bool, f2MatVec A x ≠ b) :
    (expanderTseitin3CNF A hwt b).Unsatisfiable := by
  intro a
  cases ha : (expanderTseitin3CNF A hwt b).eval a with
  | false => rfl
  | true =>
      exfalso
      apply hnon (fun j => a (tsColVar R C j))
      funext i
      have hrow : (tsRowCNF A hwt b i).eval a = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        exact (CNF.eval_eq_true_iff _ a).mp ha c
          (by rw [expanderTseitin3CNF, List.mem_flatMap]; exact ⟨i, List.mem_finRange i, hc⟩)
      exact tsRowSat_implies_f2Dot A hwt b i a ((tsRowCNF_eval_true_iff A hwt b i a).mp hrow)

private def tsBlameCols {R C : Nat} (A : F2Matrix R C) (v : Fin (C + 5 * R)) : List (Fin C) :=
  if hv : v.val < C then
    [⟨v.val, hv⟩]
  else
    let iVal := (v.val - C) / 5
    if hi : iVal < R then rowSupport A ⟨iVal, hi⟩ else []

private theorem tsBlameCols_len_le {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (v : Fin (C + 5 * R)) :
    (tsBlameCols A v).length ≤ 8 := by
  dsimp only [tsBlameCols]
  split_ifs with hv hi
  · simp
  · rw [hwt ⟨(v.val - C) / 5, hi⟩]
  · exact Nat.zero_le 8

private def tsRepairAssign {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (a : Assignment (C + 5 * R)) (x' : Fin C → Bool) (i₀ : Fin R) :
    Assignment (C + 5 * R) := fun v =>
  if hv : v.val < C then
    x' ⟨v.val, hv⟩
  else
    let off := v.val - C
    let iVal := off / 5
    let kVal := off % 5
    if hi : iVal = i₀.val then
      tsAuxOfColAssign A hwt x' i₀ ⟨kVal, Nat.mod_lt off (by decide)⟩
    else a v

private theorem tsRepairAssign_col {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (a : Assignment (C + 5 * R)) (x' : Fin C → Bool) (i₀ : Fin R) (j : Fin C) :
    tsRepairAssign A hwt a x' i₀ (tsColVar R C j) = x' j := by
  dsimp only [tsRepairAssign, tsColVar]
  simp [j.isLt]

private theorem tsRepairAssign_aux_self {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (a : Assignment (C + 5 * R)) (x' : Fin C → Bool) (i₀ : Fin R) (k : Fin 5) :
    tsRepairAssign A hwt a x' i₀ (tsAuxVar R C i₀ k) = tsAuxOfColAssign A hwt x' i₀ k := by
  dsimp only [tsRepairAssign, tsAuxVar]
  have hnot : ¬ C + 5 * i₀.val + k.val < C := by omega
  have hiVal : (C + 5 * i₀.val + k.val - C) / 5 = i₀.val := by omega
  have hkVal : (C + 5 * i₀.val + k.val - C) % 5 = k.val := by omega
  simp only [hnot, ↓reduceDIte, hiVal, ↓reduceDIte]
  have hkEq : (⟨(C + 5 * i₀.val + k.val - C) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k :=
    Fin.ext hkVal
  rw [hkEq]

private theorem tsRepairAssign_aux_ne {R C : Nat} (A : F2Matrix R C) (hwt : HasExactRowWeight A 8)
    (a : Assignment (C + 5 * R)) (x' : Fin C → Bool) {i₀ i : Fin R} (hne : i ≠ i₀) (k : Fin 5) :
    tsRepairAssign A hwt a x' i₀ (tsAuxVar R C i k) = a (tsAuxVar R C i k) := by
  dsimp only [tsRepairAssign, tsAuxVar]
  have hnot : ¬ C + 5 * i.val + k.val < C := by omega
  have hiVal : (C + 5 * i.val + k.val - C) / 5 = i.val := by omega
  have hneVal : (C + 5 * i.val + k.val - C) / 5 ≠ i₀.val := by
    rw [hiVal]; exact fun h => hne (Fin.ext h)
  simp only [hnot, ↓reduceDIte, hneVal]

/-- **RowBlockSystem DAG-Resolution Width Lower Bound on `expanderTseitin3CNF`:**
For any exact-weight-`8` `(r, cExp)`-boundary expander `A` (`1 ≤ cExp`, `2 ≤ r`), every
`DAGResProof (expanderTseitin3CNF A hwt b)` has `cExp * (r / 2 + 1) ≤ 8 * π.width`. -/
theorem expanderTseitin3CNF_dagRes_width_lb {R C r cExp : Nat}
    (A : F2Matrix R C) (hwt : HasExactRowWeight A 8) (b : Fin R → Bool)
    (hexp : IsBoundaryExpander A r cExp) (hc : 1 ≤ cExp) (hr : 2 ≤ r)
    (π : DAGResProof (expanderTseitin3CNF A hwt b)) :
    cExp * (r / 2 + 1) ≤ 8 * π.width := by
  let S : RowBlockSystem (C + 5 * R) R C (expanderTseitin3CNF A hwt b) :=
    { RowSat := tsRowSat A hwt b
      mat := A
      r := r
      cExp := cExp
      blameDeg := 8
      blameCols := tsBlameCols A
      blameDeg_le := tsBlameCols_len_le A hwt
      boundary_exp := hexp
      axiom_covered := fun c hc_mem => by
        rw [expanderTseitin3CNF, List.mem_flatMap] at hc_mem
        obtain ⟨i, _, hcRow⟩ := hc_mem
        refine ⟨i, fun a ha => ?_⟩
        have hsat : tsRowSat A hwt b i a := ha i List.mem_cons_self
        have hev := (tsRowCNF_eval_true_iff A hwt b i a).mpr hsat
        exact (CNF.eval_eq_true_iff _ a).mp hev c hcRow
      local_sat := fun I hnd hlen => by
        obtain ⟨x, hx⟩ := boundaryExpander_subsys_sat A hexp hc b I hnd hlen
        exact ⟨tsBuildAssign A hwt x, fun i hi => tsBuildAssign_rowSat A hwt b x i (hx i hi)⟩
      unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a ha_other => by
        let x : Fin C → Bool := fun v => a (tsColVar R C v)
        by_cases hdot : f2Dot (A i₀) x = b i₀
        · let a' := tsRepairAssign A hwt a x i₀
          refine ⟨a', fun i hi => ?_, fun v hv => ?_⟩
          · by_cases hie : i = i₀
            · subst hie
              intro blk
              have hsat0 := tsBuildAssign_rowSat A hwt b x i hdot blk
              have hcol_eq : ∀ c' : Fin C, a' (tsColVar R C c') = tsBuildAssign A hwt x (tsColVar R C c') :=
                fun c' => by dsimp only [a']; rw [tsRepairAssign_col, tsBuildAssign_col]
              have haux_eq : ∀ k' : Fin 5, a' (tsAuxVar R C i k') = tsBuildAssign A hwt x (tsAuxVar R C i k') :=
                fun k' => by dsimp only [a']; rw [tsRepairAssign_aux_self, tsBuildAssign_aux]
              rcases blk with ⟨kb, hkb⟩
              rcases kb with _ | _ | _ | _ | _ | _ <;>
                simpa [tsRowTriple, tsRowColVar, xorList, hcol_eq, haux_eq] using hsat0
            · have hother := ha_other i hi hie
              intro blk
              have hb0 := hother blk
              have hcol_eq : ∀ c' : Fin C, a' (tsColVar R C c') = a (tsColVar R C c') :=
                fun c' => by dsimp only [a']; rw [tsRepairAssign_col]
              have haux_eq : ∀ k' : Fin 5, a' (tsAuxVar R C i k') = a (tsAuxVar R C i k') :=
                fun k' => tsRepairAssign_aux_ne A hwt a x hie k'
              rcases blk with ⟨kb, hkb⟩
              rcases kb with _ | _ | _ | _ | _ | _ <;>
                simpa [tsRowTriple, tsRowColVar, xorList, hcol_eq, haux_eq] using hb0
          · dsimp only [a', tsRepairAssign] at hv
            split_ifs at hv with hvc hii
            · exact False.elim (hv rfl)
            · dsimp only [tsBlameCols]
              have hiLt : (v.val - C) / 5 < R := hii ▸ i₀.isLt
              simp only [hvc, ↓reduceDIte, hiLt]
              have hiEq : (⟨(v.val - C) / 5, hiLt⟩ : Fin R) = i₀ := Fin.ext hii
              rw [hiEq]
              dsimp only [rowSupport]
              exact List.mem_filter.mpr ⟨List.mem_finRange j, hA0⟩
            · exact False.elim (hv rfl)
        · let x' := flipBit x j
          let a' := tsRepairAssign A hwt a x' i₀
          have hdot' : f2Dot (A i₀) x' = b i₀ := by
            dsimp only [x']
            rw [f2Dot_flipBit, hA0]
            cases hdx : f2Dot (A i₀) x <;> cases hbi : b i₀ <;> simp_all
          refine ⟨a', fun i hi => ?_, fun v hv => ?_⟩
          · by_cases hie : i = i₀
            · subst hie
              intro blk
              have hsat0 := tsBuildAssign_rowSat A hwt b x' i hdot' blk
              have hcol_eq : ∀ c' : Fin C, a' (tsColVar R C c') = tsBuildAssign A hwt x' (tsColVar R C c') :=
                fun c' => by dsimp only [a']; rw [tsRepairAssign_col, tsBuildAssign_col]
              have haux_eq : ∀ k' : Fin 5, a' (tsAuxVar R C i k') = tsBuildAssign A hwt x' (tsAuxVar R C i k') :=
                fun k' => by dsimp only [a']; rw [tsRepairAssign_aux_self, tsBuildAssign_aux]
              rcases blk with ⟨kb, hkb⟩
              rcases kb with _ | _ | _ | _ | _ | _ <;>
                simpa [tsRowTriple, tsRowColVar, xorList, hcol_eq, haux_eq] using hsat0
            · have hother := ha_other i hi hie
              intro blk
              have hb0 := hother blk
              have hAij : A i j = false := huniq i hi hie
              have hcol_eq : ∀ r : Fin 8,
                  a' (tsRowColVar A hwt i r) = a (tsRowColVar A hwt i r) := fun r => by
                dsimp only [a', tsRowColVar]
                rw [tsRepairAssign_col]
                dsimp only [x', flipBit, x]
                let rs := rowSupport A i
                have hmem : rs[r.val]'(by rw [hwt i]; exact r.isLt) ∈ rs :=
                  List.getElem_mem _
                have htrue : A i (rs[r.val]'(by rw [hwt i]; exact r.isLt)) = true := by
                  dsimp only [rs, rowSupport] at hmem
                  exact (List.mem_filter.mp hmem).2
                have hne_j : rs[r.val]'(by rw [hwt i]; exact r.isLt) ≠ j := by
                  intro heq; rw [heq, hAij] at htrue; cases htrue
                simp [rs, hne_j]
              have haux_eq : ∀ k' : Fin 5, a' (tsAuxVar R C i k') = a (tsAuxVar R C i k') :=
                fun k' => tsRepairAssign_aux_ne A hwt a x' hie k'
              rcases blk with ⟨kb, hkb⟩
              rcases kb with _ | _ | _ | _ | _ | _ <;>
                simpa [tsRowTriple, xorList, hcol_eq, haux_eq] using hb0
          · dsimp only [a', tsRepairAssign] at hv
            split_ifs at hv with hvc hii
            · have hne : (⟨v.val, hvc⟩ : Fin C) = j := by
                by_contra hnj
                apply hv
                dsimp only [x', flipBit, x]
                simp only [hnj, ↓reduceIte]
                congr 1
              dsimp only [tsBlameCols]
              simp only [hvc, ↓reduceDIte, List.mem_singleton]
              exact hne.symm
            · dsimp only [tsBlameCols]
              have hiLt : (v.val - C) / 5 < R := hii ▸ i₀.isLt
              simp only [hvc, ↓reduceDIte, hiLt]
              have hiEq : (⟨(v.val - C) / 5, hiLt⟩ : Fin R) = i₀ := Fin.ext hii
              rw [hiEq]
              dsimp only [rowSupport]
              exact List.mem_filter.mpr ⟨List.mem_finRange j, hA0⟩
            · exact False.elim (hv rfl) }
  exact rowBlockSystem_dagRes_width_lb S hr π

/-! ### Section 2B: `PCR_{𝔽₂}` Bounded-Degree Linear-Size Refutation & `3`-CNF Expander `Tseitin` -/

private def NoEraseSteps {F : Type} {N : Nat} (ss : List (PCRSpaceStep F N)) : Prop :=
  ∀ s ∈ ss, match s with | .erase _ => False | _ => True

private theorem noEraseSteps_append {F : Type} {N : Nat} {s₁ s₂ : List (PCRSpaceStep F N)}
    (h1 : NoEraseSteps s₁) (h2 : NoEraseSteps s₂) : NoEraseSteps (s₁ ++ s₂) := by
  intro s hs
  rcases List.mem_append.mp hs with ha | hb
  · exact h1 s ha
  · exact h2 s hb

private theorem noEraseSteps_single {F : Type} {N : Nat} (s : PCRSpaceStep F N)
    (hs : match s with | .erase _ => False | _ => True) : NoEraseSteps [s] := by
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  exact hs

private theorem pcrSpaceRun_noErase_length {F : Type} {N : Nat}
    (cfg : List (SparsePoly F (2 * N))) (ss : List (PCRSpaceStep F N)) (hne : NoEraseSteps ss) :
    (pcrSpaceRun cfg ss).length = cfg.length + ss.length := by
  induction ss generalizing cfg with
  | nil => simp [pcrSpaceRun]
  | cons s rest ih =>
      have hs := hne s List.mem_cons_self
      have hrest : NoEraseSteps rest := fun t ht => hne t (List.mem_cons_of_mem s ht)
      have hnext : (PCRSpaceStep.next cfg s).length = cfg.length + 1 := by
        cases s with
        | zeroStep | axiomClause _ _ | boolStep _ _ | twinStep _ _
        | linCombStep _ _ _ _ _ | mulVarStep _ _ _ => simp [PCRSpaceStep.next]
        | erase _ => cases hs
      dsimp only [pcrSpaceRun]
      rw [ih (PCRSpaceStep.next cfg s) hrest, hnext, List.length_cons]
      omega

private theorem pcrSpaceRun_noErase_getD {F : Type} {N : Nat}
    (cfg : List (SparsePoly F (2 * N))) (ss : List (PCRSpaceStep F N)) (hne : NoEraseSteps ss)
    {k : Nat} (hk : k < cfg.length) :
    (pcrSpaceRun cfg ss).getD k [] = cfg.getD k [] := by
  induction ss generalizing cfg with
  | nil => rfl
  | cons s rest ih =>
      have hs := hne s List.mem_cons_self
      have hrest : NoEraseSteps rest := fun t ht => hne t (List.mem_cons_of_mem s ht)
      have hnext_len : k < (PCRSpaceStep.next cfg s).length := by
        cases s with
        | zeroStep | axiomClause _ _ | boolStep _ _ | twinStep _ _
        | linCombStep _ _ _ _ _ | mulVarStep _ _ _ =>
            dsimp only [PCRSpaceStep.next]; rw [List.length_append]; omega
        | erase _ => cases hs
      have hnext_get : (PCRSpaceStep.next cfg s).getD k [] = cfg.getD k [] := by
        cases s with
        | zeroStep | axiomClause _ _ | boolStep _ _ | twinStep _ _
        | linCombStep _ _ _ _ _ | mulVarStep _ _ _ =>
            exact bbGetD_append_left cfg _ hk []
        | erase _ => cases hs
      dsimp only [pcrSpaceRun]
      rw [ih (PCRSpaceStep.next cfg s) hrest hnext_len, hnext_get]

private def pcrPosVar (N : Nat) (v : Fin N) : Fin (2 * N) :=
  ⟨v.val, by have := v.isLt; omega⟩

private def pcrNegVar (N : Nat) (v : Fin N) : Fin (2 * N) :=
  ⟨N + v.val, by have := v.isLt; omega⟩

private noncomputable def pcrXorMv {N : Nat} (vs : List (Fin N)) (target : Bool) :
    MvPolynomial (Fin (2 * N)) (ZMod 2) :=
  (vs.map fun v => MvPolynomial.X (pcrPosVar N v)).sum + (if target then 1 else 0)

private noncomputable def pcrWrapMv {N : Nat} (wrapLits : List (Lit N)) :
    MvPolynomial (Fin (2 * N)) (ZMod 2) :=
  (wrapLits.map fun l => MvPolynomial.X (pcrTwinLitVar l)).prod

private theorem zmod2_mv_add_self {M : Nat} (p : MvPolynomial (Fin M) (ZMod 2)) :
    p + p = 0 := by
  rw [← two_mul]
  change ((2 : Nat) : MvPolynomial (Fin M) (ZMod 2)) * p = 0
  rw [← map_natCast MvPolynomial.C 2]
  have h2 : ((2 : Nat) : ZMod 2) = 0 := rfl
  rw [h2, map_zero, zero_mul]

private theorem pcrWrapMv_totalDegree {N : Nat} (wrapLits : List (Lit N)) :
    (pcrWrapMv wrapLits : MvPolynomial (Fin (2 * N)) (ZMod 2)).totalDegree ≤ wrapLits.length := by
  induction wrapLits with
  | nil => simp [pcrWrapMv]
  | cons l ls ih =>
      dsimp only [pcrWrapMv] at ih ⊢
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hv : (MvPolynomial.X (pcrTwinLitVar l) : MvPolynomial (Fin (2 * N)) (ZMod 2)).totalDegree ≤ 1 :=
        totalDegree_X_le_one _
      omega

private theorem pcrXorMv_totalDegree {N : Nat} (vs : List (Fin N)) (target : Bool) :
    (pcrXorMv vs target : MvPolynomial (Fin (2 * N)) (ZMod 2)).totalDegree ≤
      if vs.isEmpty then 0 else 1 := by
  have hsum : ∀ (us : List (Fin N)),
      ((us.map fun v => MvPolynomial.X (pcrPosVar N v)).sum :
        MvPolynomial (Fin (2 * N)) (ZMod 2)).totalDegree ≤ if us.isEmpty then 0 else 1 := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
        simp only [List.map_cons, List.sum_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (totalDegree_X_le_one _) ?_)
        refine le_trans ih ?_
        cases us <;> simp
  dsimp only [pcrXorMv]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hsum vs) ?_)
  have hc : (if target then (1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0).totalDegree = 0 := by
    cases target <;> simp
  rw [hc]
  exact Nat.zero_le _

private theorem pcrTwinPoly_totalDegree (N : Nat) (v : Fin N) :
    (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1 :
      MvPolynomial (Fin (2 * N)) (ZMod 2)).totalDegree ≤ 1 := by
  have hsub : (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1 :
      MvPolynomial (Fin (2 * N)) (ZMod 2)) =
      MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) +
        MvPolynomial.C (-1 : ZMod 2) := by
    rw [sub_eq_add_neg, map_neg, map_one]
  rw [hsub]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
  · simp

private theorem pcrPolyDegree_mvPolyToSparsePoly {N : Nat}
    (p : MvPolynomial (Fin (2 * N)) (ZMod 2)) :
    pcrPolyDegree (mvPolyToSparsePoly p) = p.totalDegree := by
  dsimp only [pcrPolyDegree]
  rw [sparsePolyToMvPoly_mvPolyToSparsePoly]

private theorem pcrXorMv_step_cancel {N : Nat} (v : Fin N) (vs : List (Fin N)) (target : Bool)
    (W : MvPolynomial (Fin (2 * N)) (ZMod 2)) :
    W * (MvPolynomial.X (pcrPosVar N v) * pcrXorMv vs (!target) +
      MvPolynomial.X (pcrNegVar N v) * pcrXorMv vs target) +
    W * (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1) *
      pcrXorMv vs target =
    W * pcrXorMv (v :: vs) target := by
  have hnot : (if (!target) then (1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) =
      (if target then 1 else 0) + 1 := by
    cases target
    · simp
    · simp only [Bool.not_true, ↓reduceIte]
      exact (zmod2_mv_add_self (1 : MvPolynomial (Fin (2 * N)) (ZMod 2))).symm
  have h1 : pcrXorMv vs (!target) = pcrXorMv vs target + 1 := by
    dsimp only [pcrXorMv]; rw [hnot]; ring
  have h2 : pcrXorMv (v :: vs) target = MvPolynomial.X (pcrPosVar N v) + pcrXorMv vs target := by
    simp only [pcrXorMv, List.map_cons, List.sum_cons]; ring
  have hm1 : -(1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) = 1 :=
    (eq_neg_of_add_eq_zero_left (zmod2_mv_add_self 1)).symm
  rw [h1, h2, sub_eq_add_neg, hm1]
  let A : MvPolynomial (Fin (2 * N)) (ZMod 2) :=
    MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v)
  have hcancel := zmod2_mv_add_self (W * A * pcrXorMv vs target)
  calc W * (MvPolynomial.X (pcrPosVar N v) * (pcrXorMv vs target + 1) +
        MvPolynomial.X (pcrNegVar N v) * pcrXorMv vs target) +
      W * (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) + 1) *
        pcrXorMv vs target
      = (W * A * pcrXorMv vs target + W * A * pcrXorMv vs target) +
          W * (MvPolynomial.X (pcrPosVar N v) + pcrXorMv vs target) := by
        dsimp only [A]; ring
    _ = W * (MvPolynomial.X (pcrPosVar N v) + pcrXorMv vs target) := by
        rw [hcancel, zero_add]

private structure PCRF2StepOut (N : Nat) (cnf : CNF N)
    (base : List (SparsePoly (ZMod 2) (2 * N))) (targetMv : MvPolynomial (Fin (2 * N)) (ZMod 2))
    (maxSteps : Nat) where
  steps : List (PCRSpaceStep (ZMod 2) N)
  valid : pcrSpaceValid cnf base steps
  noErase : NoEraseSteps steps
  lenLe : steps.length ≤ maxSteps
  degLe : ∀ s ∈ steps, match s with
    | .zeroStep | .erase _ => True
    | .axiomClause _ p | .boolStep _ p | .twinStep _ p
    | .linCombStep _ _ _ _ p | .mulVarStep _ _ p => pcrPolyDegree p ≤ 3
  outIdx : Nat
  outLt : outIdx < (pcrSpaceRun base steps).length
  outEq : sparsePolyToMvPoly ((pcrSpaceRun base steps).getD outIdx []) = targetMv

private noncomputable def pcrF2MulWrap {N : Nat} (cnf : CNF N) :
    ∀ (lits : List (Lit N)) (base : List (SparsePoly (ZMod 2) (2 * N)))
      (idx : Nat), idx < base.length → ∀ (baseMv : MvPolynomial (Fin (2 * N)) (ZMod 2)),
      sparsePolyToMvPoly (base.getD idx []) = baseMv →
      baseMv.totalDegree + lits.length ≤ 3 →
      PCRF2StepOut N cnf base (pcrWrapMv lits * baseMv) lits.length
  | [], base, idx, hidx, baseMv, heq, _ =>
      { steps := []
        valid := trivial
        noErase := fun _ h => by cases h
        lenLe := le_refl 0
        degLe := fun _ h => by cases h
        outIdx := idx
        outLt := hidx
        outEq := by simpa [pcrWrapMv, pcrSpaceRun] using heq }
  | l :: ls, base, idx, hidx, baseMv, heq, hdeg => by
      let head := pcrF2MulWrap cnf ls base idx hidx baseMv heq (by simp at hdeg; omega)
      let base1 := pcrSpaceRun base head.steps
      let pNew := mvPolyToSparsePoly
        (MvPolynomial.X (pcrTwinLitVar l) * sparsePolyToMvPoly (base1.getD head.outIdx []))
      let sMul : PCRSpaceStep (ZMod 2) N := .mulVarStep (pcrTwinLitVar l) head.outIdx pNew
      have hsMul_val : sMul.Valid cnf base1 := by
        refine ⟨head.outLt, ?_⟩
        dsimp only [pNew]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base1 head.outLt []]
      have hsMul_deg : pcrPolyDegree pNew ≤ 3 := by
        rw [pcrPolyDegree_mvPolyToSparsePoly, head.outEq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 : (MvPolynomial.X (pcrTwinLitVar l) : MvPolynomial (Fin (2 * N)) (ZMod 2)).totalDegree ≤ 1 :=
          totalDegree_X_le_one _
        have h2 : (pcrWrapMv ls * baseMv).totalDegree ≤ ls.length + baseMv.totalDegree :=
          le_trans (MvPolynomial.totalDegree_mul _ _)
            (Nat.add_le_add_right (pcrWrapMv_totalDegree ls) _)
        simp only [List.length_cons] at hdeg
        omega
      let stepsAll := head.steps ++ [sMul]
      have hneAll : NoEraseSteps stepsAll :=
        noEraseSteps_append head.noErase (noEraseSteps_single sMul trivial)
      have hvalAll : pcrSpaceValid cnf base stepsAll := by
        rw [pcrSpaceValid_append]
        exact ⟨head.valid, hsMul_val, trivial⟩
      have hlenAll : stepsAll.length ≤ (l :: ls).length := by
        have := head.lenLe
        simp only [stepsAll, List.length_append, List.length_singleton, List.length_cons,
          List.length_nil]
        omega
      have houtLt : base1.length < (pcrSpaceRun base stepsAll).length := by
        rw [pcrSpaceRun_noErase_length base stepsAll hneAll,
          pcrSpaceRun_noErase_length base head.steps head.noErase]
        simp only [stepsAll, List.length_append, List.length_singleton]
        omega
      have houtEq : sparsePolyToMvPoly ((pcrSpaceRun base stepsAll).getD base1.length []) =
          pcrWrapMv (l :: ls) * baseMv := by
        dsimp only [stepsAll]
        rw [pcrSpaceRun_append]
        change sparsePolyToMvPoly ((base1 ++ [pNew]).getD base1.length []) = _
        rw [bbGetD_append_self base1 pNew [] []]
        dsimp only [pNew]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, head.outEq]
        dsimp only [pcrWrapMv]
        simp only [List.map_cons, List.prod_cons]
        ring
      exact
        { steps := stepsAll
          valid := hvalAll
          noErase := hneAll
          lenLe := hlenAll
          degLe := fun s hs => by
            rcases List.mem_append.mp hs with h1 | h2
            · exact head.degLe s h1
            · rw [List.mem_singleton] at h2; subst h2; exact hsMul_deg
          outIdx := base1.length
          outLt := houtLt
          outEq := houtEq }

private noncomputable def pcrF2ScaleXorSum {N : Nat} (cnf : CNF N) :
    ∀ (us : List (Fin N)) (base : List (SparsePoly (ZMod 2) (2 * N)))
      (wIdx : Nat), wIdx < base.length → ∀ (wMv : MvPolynomial (Fin (2 * N)) (ZMod 2)),
      sparsePolyToMvPoly (base.getD wIdx []) = wMv →
      (us ≠ [] → wMv.totalDegree ≤ 2) →
      PCRF2StepOut N cnf base
        (wMv * (us.map fun u => MvPolynomial.X (pcrPosVar N u)).sum) (2 * us.length + 1)
  | [], base, _, _, wMv, _, _ =>
      let s0 : PCRSpaceStep (ZMod 2) N := .zeroStep
      have hne : NoEraseSteps [s0] := noEraseSteps_single s0 trivial
      { steps := [s0]
        valid := ⟨trivial, trivial⟩
        noErase := hne
        lenLe := by simp
        degLe := fun s hs => by rw [List.mem_singleton] at hs; subst hs; trivial
        outIdx := base.length
        outLt := by simp [pcrSpaceRun, s0, PCRSpaceStep.next]
        outEq := by
          simp only [pcrSpaceRun, s0, PCRSpaceStep.next]
          rw [bbGetD_append_self]
          simp [sparsePolyToMvPoly, SparsePoly.evalHom] }
  | u :: us, base, wIdx, hwIdx, wMv, hweq, hwdeg => by
      have hwdeg2 : wMv.totalDegree ≤ 2 := hwdeg (List.cons_ne_nil u us)
      let pMul := mvPolyToSparsePoly
        (MvPolynomial.X (pcrPosVar N u) * sparsePolyToMvPoly (base.getD wIdx []))
      let sMul : PCRSpaceStep (ZMod 2) N := .mulVarStep (pcrPosVar N u) wIdx pMul
      have hsMul_val : sMul.Valid cnf base := by
        refine ⟨hwIdx, ?_⟩
        dsimp only [pMul]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base hwIdx []]
      have hsMul_deg : pcrPolyDegree pMul ≤ 3 := by
        rw [pcrPolyDegree_mvPolyToSparsePoly, hweq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hx := totalDegree_X_le_one (R := ZMod 2) (pcrPosVar N u)
        omega
      let base1 := base ++ [pMul]
      have hwIdx1 : wIdx < base1.length := by simp only [base1, List.length_append]; omega
      have hweq1 : sparsePolyToMvPoly (base1.getD wIdx []) = wMv := by
        rw [bbGetD_append_left base [pMul] hwIdx [], hweq]
      let tail := pcrF2ScaleXorSum cnf us base1 wIdx hwIdx1 wMv hweq1 (fun _ => hwdeg2)
      let base2 := pcrSpaceRun base1 tail.steps
      have huIdx2 : base.length < base2.length := by
        rw [pcrSpaceRun_noErase_length base1 tail.steps tail.noErase]
        simp only [base1, List.length_append, List.length_singleton]
        omega
      have huEq2 : sparsePolyToMvPoly (base2.getD base.length []) =
          MvPolynomial.X (pcrPosVar N u) * wMv := by
        rw [pcrSpaceRun_noErase_getD base1 tail.steps tail.noErase (by simp [base1])]
        dsimp only [base1]
        rw [bbGetD_append_self]
        dsimp only [pMul]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, hweq]
      let pSum := mvPolyToSparsePoly
        (MvPolynomial.C 1 * sparsePolyToMvPoly (base2.getD base.length []) +
          MvPolynomial.C 1 * sparsePolyToMvPoly (base2.getD tail.outIdx []))
      let sSum : PCRSpaceStep (ZMod 2) N := .linCombStep 1 1 base.length tail.outIdx pSum
      have hsSum_val : sSum.Valid cnf base2 := by
        refine ⟨huIdx2, tail.outLt, ?_⟩
        dsimp only [pSum]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base2 huIdx2 [],
          bbGetD_eq_getElem base2 tail.outLt []]
      have hsSum_deg : pcrPolyDegree pSum ≤ 3 := by
        rw [pcrPolyDegree_mvPolyToSparsePoly, huEq2, tail.outEq]
        simp only [map_one, one_mul]
        have hsum_eq : MvPolynomial.X (pcrPosVar N u) * wMv +
            wMv * (us.map fun x => MvPolynomial.X (pcrPosVar N x)).sum =
            wMv * ((u :: us).map fun x => MvPolynomial.X (pcrPosVar N x)).sum := by
          simp only [List.map_cons, List.sum_cons]; ring
        rw [hsum_eq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 : ((u :: us).map fun x => MvPolynomial.X (pcrPosVar N x) :
            List (MvPolynomial (Fin (2 * N)) (ZMod 2))).sum.totalDegree ≤ 1 := by
          have hsub := pcrXorMv_totalDegree (u :: us) false
          simp only [pcrXorMv, Bool.false_eq_true, ↓reduceIte, add_zero,
            List.isEmpty_cons] at hsub
          exact hsub
        omega
      let stepsAll := [sMul] ++ tail.steps ++ [sSum]
      have hneAll : NoEraseSteps stepsAll :=
        noEraseSteps_append (noEraseSteps_append (noEraseSteps_single sMul trivial) tail.noErase)
          (noEraseSteps_single sSum trivial)
      have hvalAll : pcrSpaceValid cnf base stepsAll := by
        dsimp only [stepsAll]
        rw [pcrSpaceValid_append, pcrSpaceValid_append]
        refine ⟨⟨⟨hsMul_val, trivial⟩, ?_⟩, ?_⟩
        · exact tail.valid
        · change sSum.Valid cnf (pcrSpaceRun (sMul.next base) tail.steps) ∧ True
          exact ⟨hsSum_val, trivial⟩
      have hlenAll : stepsAll.length ≤ 2 * (u :: us).length + 1 := by
        have := tail.lenLe
        simp only [stepsAll, List.length_append, List.length_singleton, List.length_cons,
          List.length_nil]
        omega
      have houtLt : base2.length < (pcrSpaceRun base stepsAll).length := by
        rw [pcrSpaceRun_noErase_length base stepsAll hneAll]
        have hb2 : base2.length = base.length + 1 + tail.steps.length := by
          dsimp only [base2]
          rw [pcrSpaceRun_noErase_length base1 tail.steps tail.noErase]
          simp [base1]
        rw [hb2]
        simp only [stepsAll, List.length_append, List.length_singleton]
        omega
      have houtEq : sparsePolyToMvPoly ((pcrSpaceRun base stepsAll).getD base2.length []) =
          wMv * ((u :: us).map fun x => MvPolynomial.X (pcrPosVar N x)).sum := by
        dsimp only [stepsAll]
        rw [pcrSpaceRun_append, pcrSpaceRun_append]
        change sparsePolyToMvPoly ((base2 ++ [pSum]).getD base2.length []) = _
        rw [bbGetD_append_self]
        dsimp only [pSum]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, huEq2, tail.outEq]
        simp only [map_one, one_mul, List.map_cons, List.sum_cons]
        ring
      exact
        { steps := stepsAll
          valid := hvalAll
          noErase := hneAll
          lenLe := hlenAll
          degLe := fun s hs => by
            rcases List.mem_append.mp hs with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · rw [List.mem_singleton] at h1; subst h1; exact hsMul_deg
              · exact tail.degLe s h2
            · rw [List.mem_singleton] at h3; subst h3; exact hsSum_deg
          outIdx := base2.length
          outLt := houtLt
          outEq := houtEq }

private noncomputable def pcrF2DeriveXor_tail {N : Nat} (cnf : CNF N)
    (v : Fin N) (vs : List (Fin N)) (target : Bool) (wrapLits : List (Lit N))
    (base6 : List (SparsePoly (ZMod 2) (2 * N)))
    (brIdx sumIdx wIdx : Nat) (hBrIdx : brIdx < base6.length) (hSumIdx : sumIdx < base6.length)
    (hWIdx : wIdx < base6.length)
    (hBrEq : sparsePolyToMvPoly (base6.getD brIdx []) =
      pcrWrapMv wrapLits * (MvPolynomial.X (pcrPosVar N v) * pcrXorMv vs (!target) +
        MvPolynomial.X (pcrNegVar N v) * pcrXorMv vs target))
    (hSumEq : sparsePolyToMvPoly (base6.getD sumIdx []) =
      pcrWrapMv wrapLits * (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1) *
        (vs.map fun x => MvPolynomial.X (pcrPosVar N x)).sum)
    (hWEq : sparsePolyToMvPoly (base6.getD wIdx []) =
      pcrWrapMv wrapLits * (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1))
    (hdeg : wrapLits.length + (v :: vs).length ≤ 3) :
    PCRF2StepOut N cnf base6 (pcrWrapMv wrapLits * pcrXorMv (v :: vs) target) 2 := by
  let wMv := pcrWrapMv wrapLits *
    (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1)
  cases target with
  | false =>
      let pFin := mvPolyToSparsePoly
        (MvPolynomial.C 1 * sparsePolyToMvPoly (base6.getD brIdx []) +
          MvPolynomial.C 1 * sparsePolyToMvPoly (base6.getD sumIdx []))
      let sFin : PCRSpaceStep (ZMod 2) N := .linCombStep 1 1 brIdx sumIdx pFin
      have hsVal : sFin.Valid cnf base6 := by
        refine ⟨hBrIdx, hSumIdx, ?_⟩
        dsimp only [pFin]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base6 hBrIdx [],
          bbGetD_eq_getElem base6 hSumIdx []]
      have hpFinEq : sparsePolyToMvPoly pFin = pcrWrapMv wrapLits * pcrXorMv (v :: vs) false := by
        dsimp only [pFin]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, hBrEq, hSumEq]
        simp only [map_one, one_mul]
        have hxm : pcrXorMv vs false = (vs.map fun x => MvPolynomial.X (pcrPosVar N x)).sum := by
          simp [pcrXorMv]
        rw [← hxm]
        exact pcrXorMv_step_cancel v vs false (pcrWrapMv wrapLits)
      have hpFinDeg : pcrPolyDegree pFin ≤ 3 := by
        rw [pcrPolyDegree, hpFinEq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 := pcrWrapMv_totalDegree wrapLits
        have h2 := pcrXorMv_totalDegree (v :: vs) false
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h2
        simp only [List.length_cons] at hdeg
        omega
      exact
        { steps := [sFin]
          valid := ⟨hsVal, trivial⟩
          noErase := noEraseSteps_single sFin trivial
          lenLe := by simp
          degLe := fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact hpFinDeg
          outIdx := base6.length
          outLt := by simp [pcrSpaceRun, sFin, PCRSpaceStep.next]
          outEq := by
            simp only [pcrSpaceRun, sFin, PCRSpaceStep.next]
            rw [bbGetD_append_self]; exact hpFinEq }
  | true =>
      let pWT := mvPolyToSparsePoly
        (MvPolynomial.C 1 * sparsePolyToMvPoly (base6.getD sumIdx []) +
          MvPolynomial.C 1 * sparsePolyToMvPoly (base6.getD wIdx []))
      let sWT : PCRSpaceStep (ZMod 2) N := .linCombStep 1 1 sumIdx wIdx pWT
      let base7 := base6 ++ [pWT]
      let pFin := mvPolyToSparsePoly
        (MvPolynomial.C 1 * sparsePolyToMvPoly (base7.getD brIdx []) +
          MvPolynomial.C 1 * sparsePolyToMvPoly (base7.getD base6.length []))
      let sFin : PCRSpaceStep (ZMod 2) N := .linCombStep 1 1 brIdx base6.length pFin
      have hsWT_val : sWT.Valid cnf base6 := by
        refine ⟨hSumIdx, hWIdx, ?_⟩
        dsimp only [pWT]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base6 hSumIdx [],
          bbGetD_eq_getElem base6 hWIdx []]
      have hpWT_eq : sparsePolyToMvPoly pWT = wMv * pcrXorMv vs true := by
        dsimp only [pWT, wMv]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, hSumEq, hWEq]
        simp only [map_one, one_mul, pcrXorMv, ↓reduceIte]
        ring
      have hpWT_deg : pcrPolyDegree pWT ≤ 3 := by
        rw [pcrPolyDegree, hpWT_eq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 : wMv.totalDegree ≤ wrapLits.length + 1 :=
          le_trans (MvPolynomial.totalDegree_mul _ _)
            (Nat.add_le_add (pcrWrapMv_totalDegree wrapLits) (pcrTwinPoly_totalDegree N v))
        have h2 := pcrXorMv_totalDegree vs true
        have hvs_bnd : (if vs.isEmpty then 0 else 1) ≤ vs.length := by cases vs <;> simp
        simp only [List.length_cons] at hdeg
        omega
      have hBrIdx7 : brIdx < base7.length := by simp only [base7, List.length_append]; omega
      have hWTIdx7 : base6.length < base7.length := by
        simp only [base7, List.length_append, List.length_singleton]; omega
      have hsFin_val : sFin.Valid cnf base7 := by
        refine ⟨hBrIdx7, hWTIdx7, ?_⟩
        dsimp only [pFin]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base7 hBrIdx7 [],
          bbGetD_eq_getElem base7 hWTIdx7 []]
      have hpFin_eq : sparsePolyToMvPoly pFin = pcrWrapMv wrapLits * pcrXorMv (v :: vs) true := by
        dsimp only [pFin, base7]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_append_left base6 [pWT] hBrIdx [],
          hBrEq, bbGetD_append_self, hpWT_eq]
        simp only [map_one, one_mul]
        exact pcrXorMv_step_cancel v vs true (pcrWrapMv wrapLits)
      have hpFin_deg : pcrPolyDegree pFin ≤ 3 := by
        rw [pcrPolyDegree, hpFin_eq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 := pcrWrapMv_totalDegree wrapLits
        have h2 := pcrXorMv_totalDegree (v :: vs) true
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h2
        simp only [List.length_cons] at hdeg
        omega
      exact
        { steps := [sWT, sFin]
          valid := ⟨hsWT_val, hsFin_val, trivial⟩
          noErase := noEraseSteps_append (noEraseSteps_single sWT trivial)
            (noEraseSteps_single sFin trivial)
          lenLe := by simp
          degLe := fun s hs => by
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact hpWT_deg
            · exact hpFin_deg
          outIdx := base7.length
          outLt := by simp [pcrSpaceRun, sWT, sFin, PCRSpaceStep.next, base7]
          outEq := by
            simp only [pcrSpaceRun, sWT, sFin, PCRSpaceStep.next, base7]
            rw [bbGetD_append_self]; exact hpFin_eq }

private noncomputable def pcrF2DeriveXor_cons {N : Nat} (cnf : CNF N)
    (v : Fin N) (vs : List (Fin N)) (target : Bool) (wrapLits : List (Lit N))
    (base : List (SparsePoly (ZMod 2) (2 * N)))
    (left : PCRF2StepOut N cnf base
      (pcrWrapMv (⟨v, false⟩ :: wrapLits) * pcrXorMv vs (!target)) (5 ^ (vs.length + 1)))
    (right : PCRF2StepOut N cnf (pcrSpaceRun base left.steps)
      (pcrWrapMv (⟨v, true⟩ :: wrapLits) * pcrXorMv vs target) (5 ^ (vs.length + 1)))
    (hdeg : wrapLits.length + (v :: vs).length ≤ 3) :
    PCRF2StepOut N cnf base (pcrWrapMv wrapLits * pcrXorMv (v :: vs) target)
      (5 ^ ((v :: vs).length + 1)) := by
  let base1 := pcrSpaceRun base left.steps
  let base2 := pcrSpaceRun base1 right.steps
  have hleft_lt2 : left.outIdx < base2.length := by
    rw [pcrSpaceRun_noErase_length base1 right.steps right.noErase]
    exact Nat.lt_of_lt_of_le left.outLt (Nat.le_add_right _ _)
  have hleft_eq2 : sparsePolyToMvPoly (base2.getD left.outIdx []) =
      pcrWrapMv (⟨v, false⟩ :: wrapLits) * pcrXorMv vs (!target) := by
    rw [pcrSpaceRun_noErase_getD base1 right.steps right.noErase left.outLt, left.outEq]
  let pBranches := mvPolyToSparsePoly
    (MvPolynomial.C 1 * sparsePolyToMvPoly (base2.getD left.outIdx []) +
      MvPolynomial.C 1 * sparsePolyToMvPoly (base2.getD right.outIdx []))
  let sBranches : PCRSpaceStep (ZMod 2) N :=
    .linCombStep 1 1 left.outIdx right.outIdx pBranches
  have hsBranches_val : sBranches.Valid cnf base2 := by
    refine ⟨hleft_lt2, right.outLt, ?_⟩
    dsimp only [pBranches]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem base2 hleft_lt2 [],
      bbGetD_eq_getElem base2 right.outLt []]
  have hBranches_mv : sparsePolyToMvPoly pBranches =
      pcrWrapMv wrapLits * (MvPolynomial.X (pcrPosVar N v) * pcrXorMv vs (!target) +
        MvPolynomial.X (pcrNegVar N v) * pcrXorMv vs target) := by
    dsimp only [pBranches]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, hleft_eq2, right.outEq]
    simp only [map_one, one_mul, pcrWrapMv, List.map_cons, List.prod_cons]
    have hpF : pcrTwinLitVar (⟨v, false⟩ : Lit N) = pcrPosVar N v := rfl
    have hpT : pcrTwinLitVar (⟨v, true⟩ : Lit N) = pcrNegVar N v := rfl
    rw [hpF, hpT]
    ring
  have hsBranches_deg : pcrPolyDegree pBranches ≤ 3 := by
    rw [pcrPolyDegree, hBranches_mv]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hW := pcrWrapMv_totalDegree wrapLits
    have h1 : (MvPolynomial.X (pcrPosVar N v) * pcrXorMv vs (!target)).totalDegree ≤
        1 + (if vs.isEmpty then 0 else 1) :=
      le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (totalDegree_X_le_one _) (pcrXorMv_totalDegree vs (!target)))
    have h2 : (MvPolynomial.X (pcrNegVar N v) * pcrXorMv vs target).totalDegree ≤
        1 + (if vs.isEmpty then 0 else 1) :=
      le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (totalDegree_X_le_one _) (pcrXorMv_totalDegree vs target))
    have hadd := le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)
    have hvs_bnd : (if vs.isEmpty then 0 else 1) ≤ vs.length := by cases vs <;> simp
    simp only [List.length_cons] at hdeg
    omega
  let base3 := base2 ++ [pBranches]
  let pTwin : SparsePoly (ZMod 2) (2 * N) := mvPolyToSparsePoly
    (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1)
  let sTwin : PCRSpaceStep (ZMod 2) N := .twinStep v pTwin
  have hsTwin_val : sTwin.Valid cnf base3 := by
    dsimp only [sTwin, PCRSpaceStep.Valid, pTwin]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
    rfl
  have hsTwin_deg : pcrPolyDegree pTwin ≤ 3 := by
    rw [pcrPolyDegree_mvPolyToSparsePoly]
    exact le_trans (pcrTwinPoly_totalDegree N v) (by decide)
  let base4 := base3 ++ [pTwin]
  have hTwin_idx : base3.length < base4.length := by simp [base4]
  have hTwin_eq : sparsePolyToMvPoly (base4.getD base3.length []) =
      MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1 := by
    dsimp only [base4, pTwin]
    rw [bbGetD_append_self, sparsePolyToMvPoly_mvPolyToSparsePoly]
  let mulW := pcrF2MulWrap cnf wrapLits base4 base3.length hTwin_idx
    (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1) hTwin_eq (by
      have htd := pcrTwinPoly_totalDegree N v
      simp only [List.length_cons] at hdeg
      omega)
  let base5 := pcrSpaceRun base4 mulW.steps
  let wMv := pcrWrapMv wrapLits *
    (MvPolynomial.X (pcrPosVar N v) + MvPolynomial.X (pcrNegVar N v) - 1)
  let sumU := pcrF2ScaleXorSum cnf vs base5 mulW.outIdx mulW.outLt wMv mulW.outEq (fun hne => by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 := pcrWrapMv_totalDegree wrapLits
    have h2 := pcrTwinPoly_totalDegree N v
    have hlen_pos : 1 ≤ vs.length := List.length_pos_of_ne_nil hne
    simp only [List.length_cons] at hdeg
    omega)
  let base6 := pcrSpaceRun base5 sumU.steps
  have hwIdx6 : mulW.outIdx < base6.length := by
    rw [pcrSpaceRun_noErase_length base5 sumU.steps sumU.noErase]
    exact Nat.lt_of_lt_of_le mulW.outLt (Nat.le_add_right _ _)
  have hwEq6 : sparsePolyToMvPoly (base6.getD mulW.outIdx []) = wMv := by
    rw [pcrSpaceRun_noErase_getD base5 sumU.steps sumU.noErase mulW.outLt, mulW.outEq]
  have hBrIdx6 : base2.length < base6.length := by
    have h1 : base2.length < base4.length := by simp [base4, base3]
    have h2 : base4.length ≤ base5.length := by
      dsimp only [base5]; rw [pcrSpaceRun_noErase_length base4 mulW.steps mulW.noErase]; omega
    have h3 : base5.length ≤ base6.length := by
      dsimp only [base6]; rw [pcrSpaceRun_noErase_length base5 sumU.steps sumU.noErase]; omega
    omega
  have hBrEq6 : sparsePolyToMvPoly (base6.getD base2.length []) =
      pcrWrapMv wrapLits * (MvPolynomial.X (pcrPosVar N v) * pcrXorMv vs (!target) +
        MvPolynomial.X (pcrNegVar N v) * pcrXorMv vs target) := by
    rw [pcrSpaceRun_noErase_getD base5 sumU.steps sumU.noErase (by
      rw [pcrSpaceRun_noErase_length base4 mulW.steps mulW.noErase]
      simp [base4, base3]; omega)]
    rw [pcrSpaceRun_noErase_getD base4 mulW.steps mulW.noErase (by simp [base4, base3])]
    dsimp only [base4, base3]
    rw [bbGetD_append_left (base2 ++ [pBranches]) [pTwin] (by simp) [],
      bbGetD_append_self, hBranches_mv]
  let tailOut := pcrF2DeriveXor_tail cnf v vs target wrapLits base6
    base2.length sumU.outIdx mulW.outIdx hBrIdx6 sumU.outLt hwIdx6
    hBrEq6 sumU.outEq hwEq6 hdeg
  let allSteps := left.steps ++ right.steps ++ [sBranches, sTwin] ++
    mulW.steps ++ sumU.steps ++ tailOut.steps
  have hneAll : NoEraseSteps allSteps := by
    dsimp only [allSteps]
    refine noEraseSteps_append (noEraseSteps_append (noEraseSteps_append
      (noEraseSteps_append (noEraseSteps_append left.noErase right.noErase)
        (noEraseSteps_append (noEraseSteps_single sBranches trivial)
          (noEraseSteps_single sTwin trivial))) mulW.noErase) sumU.noErase) tailOut.noErase
  have hv1 : pcrSpaceValid cnf base (left.steps ++ right.steps) := by
    rw [pcrSpaceValid_append]; exact ⟨left.valid, right.valid⟩
  have hv2 : pcrSpaceValid cnf base (left.steps ++ right.steps ++ [sBranches, sTwin]) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append]
    exact ⟨hv1, hsBranches_val, hsTwin_val, trivial⟩
  have hv3 : pcrSpaceValid cnf base
      (left.steps ++ right.steps ++ [sBranches, sTwin] ++ mulW.steps) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append]
    exact ⟨hv2, mulW.valid⟩
  have hv4 : pcrSpaceValid cnf base
      (left.steps ++ right.steps ++ [sBranches, sTwin] ++ mulW.steps ++ sumU.steps) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append]
    exact ⟨hv3, sumU.valid⟩
  have hvalAll : pcrSpaceValid cnf base allSteps := by
    dsimp only [allSteps]
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append,
      pcrSpaceRun_append]
    exact ⟨hv4, tailOut.valid⟩
  have hlenAll : allSteps.length ≤ 5 ^ ((v :: vs).length + 1) := by
    have h1 := left.lenLe
    have h2 := right.lenLe
    have h3 := mulW.lenLe
    have h4 := sumU.lenLe
    have h5 := tailOut.lenLe
    have hpow : 5 ^ ((v :: vs).length + 1) = 5 * 5 ^ (vs.length + 1) := by
      simp only [List.length_cons, pow_succ]; ring
    have hpow_ge : 5 ≤ 5 ^ (vs.length + 1) := by
      have : 1 ≤ vs.length + 1 := Nat.succ_pos _
      calc 5 = 5 ^ 1 := rfl
        _ ≤ 5 ^ (vs.length + 1) := Nat.pow_le_pow_right (by decide) this
    simp only [allSteps, List.length_append, List.length_cons, List.length_nil]
    simp only [List.length_cons] at hdeg
    omega
  have hrun_eq : pcrSpaceRun base allSteps = pcrSpaceRun base6 tailOut.steps := by
    dsimp only [allSteps, base6, base5, base4, base3, base2, base1]
    rw [pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append,
      pcrSpaceRun_append]
    rfl
  exact
    { steps := allSteps
      valid := hvalAll
      noErase := hneAll
      lenLe := hlenAll
      degLe := fun s hs => by
        dsimp only [allSteps] at hs
        rcases List.mem_append.mp hs with h15 | h6
        · rcases List.mem_append.mp h15 with h14 | h5
          · rcases List.mem_append.mp h14 with h13 | h4
            · rcases List.mem_append.mp h13 with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact left.degLe s h1
                · exact right.degLe s h2
              · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h3
                rcases h3 with rfl | rfl
                · exact hsBranches_deg
                · exact hsTwin_deg
            · exact mulW.degLe s h4
          · exact sumU.degLe s h5
        · exact tailOut.degLe s h6
      outIdx := tailOut.outIdx
      outLt := by rw [hrun_eq]; exact tailOut.outLt
      outEq := by rw [hrun_eq]; exact tailOut.outEq }

private noncomputable def pcrF2DeriveXorAux {N : Nat} (cnf : CNF N) :
    ∀ (vs : List (Fin N)) (target : Bool) (wrap : Clause N → Clause N) (wrapLits : List (Lit N))
      (base : List (SparsePoly (ZMod 2) (2 * N))),
      (∀ c, sparsePolyToMvPoly (pcrClausePoly (ZMod 2) (wrap c)) =
        pcrWrapMv wrapLits * sparsePolyToMvPoly (pcrClausePoly (ZMod 2) c)) →
      (∀ c ∈ parityClausesAux vs target, wrap c ∈ cnf) →
      wrapLits.length + vs.length ≤ 3 →
      PCRF2StepOut N cnf base (pcrWrapMv wrapLits * pcrXorMv vs target) (5 ^ (vs.length + 1))
  | [], false, _, _, base, _, _, _ =>
      let s0 : PCRSpaceStep (ZMod 2) N := .zeroStep
      { steps := [s0]
        valid := ⟨trivial, trivial⟩
        noErase := noEraseSteps_single s0 trivial
        lenLe := by simp
        degLe := fun s hs => by rw [List.mem_singleton] at hs; subst hs; trivial
        outIdx := base.length
        outLt := by simp [pcrSpaceRun, s0, PCRSpaceStep.next]
        outEq := by
          simp only [pcrSpaceRun, s0, PCRSpaceStep.next]
          rw [bbGetD_append_self]
          simp [pcrXorMv, sparsePolyToMvPoly, SparsePoly.evalHom] }
  | [], true, wrap, wrapLits, base, hwrap_prod, hwrap_mem, hdeg =>
      let pAx := pcrClausePoly (ZMod 2) (wrap [])
      let sAx : PCRSpaceStep (ZMod 2) N := .axiomClause (wrap []) pAx
      have hmem : wrap [] ∈ cnf := hwrap_mem [] (by simp [parityClausesAux])
      have hdeg_ax : pcrPolyDegree pAx ≤ 3 := by
        dsimp only [pcrPolyDegree, pAx]
        rw [hwrap_prod []]
        have hcp : sparsePolyToMvPoly (pcrClausePoly (ZMod 2) ([] : Clause N)) = 1 := by
          simp [sparsePolyToMvPoly_pcrClausePoly]
        rw [hcp, mul_one]
        exact le_trans (pcrWrapMv_totalDegree wrapLits) (by simp at hdeg; omega)
      { steps := [sAx]
        valid := ⟨⟨hmem, rfl⟩, trivial⟩
        noErase := noEraseSteps_single sAx trivial
        lenLe := by simp
        degLe := fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact hdeg_ax
        outIdx := base.length
        outLt := by simp [pcrSpaceRun, sAx, PCRSpaceStep.next]
        outEq := by
          simp only [pcrSpaceRun, sAx, PCRSpaceStep.next]
          rw [bbGetD_append_self]
          dsimp only [pAx]
          rw [hwrap_prod []]
          have hcp : sparsePolyToMvPoly (pcrClausePoly (ZMod 2) ([] : Clause N)) = 1 := by
            simp [sparsePolyToMvPoly_pcrClausePoly]
          rw [hcp]
          simp [pcrXorMv] }
  | v :: vs, target, wrap, wrapLits, base, hwrap_prod, hwrap_mem, hdeg =>
      let wrapF : Clause N → Clause N := fun c => wrap (⟨v, false⟩ :: c)
      let wrapLitsF : List (Lit N) := ⟨v, false⟩ :: wrapLits
      have hwrapF_prod : ∀ c, sparsePolyToMvPoly (pcrClausePoly (ZMod 2) (wrapF c)) =
          pcrWrapMv wrapLitsF * sparsePolyToMvPoly (pcrClausePoly (ZMod 2) c) := by
        intro c
        dsimp only [wrapF, wrapLitsF]
        rw [hwrap_prod (⟨v, false⟩ :: c), sparsePolyToMvPoly_pcrClausePoly,
          sparsePolyToMvPoly_pcrClausePoly]
        dsimp only [pcrWrapMv]
        simp only [List.map_cons, List.prod_cons]
        ring
      have hwrapF_mem : ∀ c ∈ parityClausesAux vs (!target), wrapF c ∈ cnf := by
        intro c hc
        apply hwrap_mem (⟨v, false⟩ :: c)
        dsimp only [parityClausesAux]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hdegF : wrapLitsF.length + vs.length ≤ 3 := by
        simp only [wrapLitsF, List.length_cons] at hdeg ⊢; omega
      let left := pcrF2DeriveXorAux cnf vs (!target) wrapF wrapLitsF base hwrapF_prod hwrapF_mem hdegF
      let base1 := pcrSpaceRun base left.steps
      let wrapT : Clause N → Clause N := fun c => wrap (⟨v, true⟩ :: c)
      let wrapLitsT : List (Lit N) := ⟨v, true⟩ :: wrapLits
      have hwrapT_prod : ∀ c, sparsePolyToMvPoly (pcrClausePoly (ZMod 2) (wrapT c)) =
          pcrWrapMv wrapLitsT * sparsePolyToMvPoly (pcrClausePoly (ZMod 2) c) := by
        intro c
        dsimp only [wrapT, wrapLitsT]
        rw [hwrap_prod (⟨v, true⟩ :: c), sparsePolyToMvPoly_pcrClausePoly,
          sparsePolyToMvPoly_pcrClausePoly]
        dsimp only [pcrWrapMv]
        simp only [List.map_cons, List.prod_cons]
        ring
      have hwrapT_mem : ∀ c ∈ parityClausesAux vs target, wrapT c ∈ cnf := by
        intro c hc
        apply hwrap_mem (⟨v, true⟩ :: c)
        dsimp only [parityClausesAux]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hdegT : wrapLitsT.length + vs.length ≤ 3 := by
        simp only [wrapLitsT, List.length_cons] at hdeg ⊢; omega
      let right := pcrF2DeriveXorAux cnf vs target wrapT wrapLitsT base1 hwrapT_prod hwrapT_mem hdegT
      pcrF2DeriveXor_cons cnf v vs target wrapLits base left right hdeg
termination_by vs _ _ _ _ _ _ _ => vs.length

private noncomputable def tsRowLinearMv {R C : Nat} (A : F2Matrix R C)
    (hwt : HasExactRowWeight A 8) (b : Fin R → Bool) (i : Fin R) :
    MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
  (∑ k : Fin 8, MvPolynomial.X (pcrPosVar (C + 5 * R) (tsRowColVar A hwt i k))) +
    (if b i then 1 else 0)

private noncomputable def pcrF2DeriveRowLinear {R C : Nat} (A : F2Matrix R C)
    (hwt : HasExactRowWeight A 8) (b : Fin R → Bool) (i : Fin R)
    (base : List (SparsePoly (ZMod 2) (2 * (C + 5 * R)))) :
    PCRF2StepOut (C + 5 * R) (expanderTseitin3CNF A hwt b) base
      (tsRowLinearMv A hwt b i) (6 * 625 + 5) := by
  let cnf := expanderTseitin3CNF A hwt b
  have hblk_mem : ∀ (blk : Fin 6) (c : Clause (C + 5 * R)),
      c ∈ parityClausesAux (tsRowTriple A hwt b i blk).1 (tsRowTriple A hwt b i blk).2 →
      c ∈ cnf := by
    intro blk c hc
    dsimp only [cnf]
    rw [expanderTseitin3CNF, List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [tsRowCNF, List.mem_flatMap]
    exact ⟨blk, List.mem_finRange blk, hc⟩
  have hblk_len : ∀ blk : Fin 6, (tsRowTriple A hwt b i blk).1.length ≤ 3 := by
    intro blk
    rcases blk with ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _ | _ <;> simp [tsRowTriple]
  let d (blk : Fin 6) (cfg0 : List (SparsePoly (ZMod 2) (2 * (C + 5 * R)))) :=
    pcrF2DeriveXorAux cnf (tsRowTriple A hwt b i blk).1 (tsRowTriple A hwt b i blk).2
      id [] cfg0 (fun c => by simp [pcrWrapMv]) (hblk_mem blk) (by simpa using hblk_len blk)
  let d0 := d ⟨0, by decide⟩ base
  let b0 := pcrSpaceRun base d0.steps
  let d1 := d ⟨1, by decide⟩ b0
  let b1 := pcrSpaceRun b0 d1.steps
  let d2 := d ⟨2, by decide⟩ b1
  let b2 := pcrSpaceRun b1 d2.steps
  let d3 := d ⟨3, by decide⟩ b2
  let b3 := pcrSpaceRun b2 d3.steps
  let d4 := d ⟨4, by decide⟩ b3
  let b4 := pcrSpaceRun b3 d4.steps
  let d5 := d ⟨5, by decide⟩ b4
  let b5 := pcrSpaceRun b4 d5.steps
  have hd0 : d0.outIdx < b0.length := d0.outLt
  have hd1 : d1.outIdx < b1.length := d1.outLt
  have hd2 : d2.outIdx < b2.length := d2.outLt
  have hd3 : d3.outIdx < b3.length := d3.outLt
  have hd4 : d4.outIdx < b4.length := d4.outLt
  have hi0 : d0.outIdx < b5.length := by
    have h1 : b0.length ≤ b1.length := by
      dsimp only [b1]; rw [pcrSpaceRun_noErase_length b0 d1.steps d1.noErase]; omega
    have h2 : b1.length ≤ b2.length := by
      dsimp only [b2]; rw [pcrSpaceRun_noErase_length b1 d2.steps d2.noErase]; omega
    have h3 : b2.length ≤ b3.length := by
      dsimp only [b3]; rw [pcrSpaceRun_noErase_length b2 d3.steps d3.noErase]; omega
    have h4 : b3.length ≤ b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]; omega
    have h5 : b4.length ≤ b5.length := by
      dsimp only [b5]; rw [pcrSpaceRun_noErase_length b4 d5.steps d5.noErase]; omega
    exact Nat.lt_of_lt_of_le hd0 (by omega)
  have hi1 : d1.outIdx < b5.length := by
    have h2 : b1.length ≤ b2.length := by
      dsimp only [b2]; rw [pcrSpaceRun_noErase_length b1 d2.steps d2.noErase]; omega
    have h3 : b2.length ≤ b3.length := by
      dsimp only [b3]; rw [pcrSpaceRun_noErase_length b2 d3.steps d3.noErase]; omega
    have h4 : b3.length ≤ b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]; omega
    have h5 : b4.length ≤ b5.length := by
      dsimp only [b5]; rw [pcrSpaceRun_noErase_length b4 d5.steps d5.noErase]; omega
    exact Nat.lt_of_lt_of_le hd1 (by omega)
  have hi2 : d2.outIdx < b5.length := by
    have h3 : b2.length ≤ b3.length := by
      dsimp only [b3]; rw [pcrSpaceRun_noErase_length b2 d3.steps d3.noErase]; omega
    have h4 : b3.length ≤ b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]; omega
    have h5 : b4.length ≤ b5.length := by
      dsimp only [b5]; rw [pcrSpaceRun_noErase_length b4 d5.steps d5.noErase]; omega
    exact Nat.lt_of_lt_of_le hd2 (by omega)
  have hi3 : d3.outIdx < b5.length := by
    have h4 : b3.length ≤ b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]; omega
    have h5 : b4.length ≤ b5.length := by
      dsimp only [b5]; rw [pcrSpaceRun_noErase_length b4 d5.steps d5.noErase]; omega
    exact Nat.lt_of_lt_of_le hd3 (by omega)
  have hi4 : d4.outIdx < b5.length := by
    have h5 : b4.length ≤ b5.length := by
      dsimp only [b5]; rw [pcrSpaceRun_noErase_length b4 d5.steps d5.noErase]; omega
    exact Nat.lt_of_lt_of_le hd4 (by omega)
  have hi5 : d5.outIdx < b5.length := d5.outLt
  let m0 := pcrXorMv (tsRowTriple A hwt b i ⟨0, by decide⟩).1 (tsRowTriple A hwt b i ⟨0, by decide⟩).2
  let m1 := pcrXorMv (tsRowTriple A hwt b i ⟨1, by decide⟩).1 (tsRowTriple A hwt b i ⟨1, by decide⟩).2
  let m2 := pcrXorMv (tsRowTriple A hwt b i ⟨2, by decide⟩).1 (tsRowTriple A hwt b i ⟨2, by decide⟩).2
  let m3 := pcrXorMv (tsRowTriple A hwt b i ⟨3, by decide⟩).1 (tsRowTriple A hwt b i ⟨3, by decide⟩).2
  let m4 := pcrXorMv (tsRowTriple A hwt b i ⟨4, by decide⟩).1 (tsRowTriple A hwt b i ⟨4, by decide⟩).2
  let m5 := pcrXorMv (tsRowTriple A hwt b i ⟨5, by decide⟩).1 (tsRowTriple A hwt b i ⟨5, by decide⟩).2
  have he0 : sparsePolyToMvPoly (b5.getD d0.outIdx []) = m0 := by
    have ha : d0.outIdx < b1.length := by
      dsimp only [b1]; rw [pcrSpaceRun_noErase_length b0 d1.steps d1.noErase]
      exact Nat.lt_of_lt_of_le d0.outLt (Nat.le_add_right _ _)
    have hb : d0.outIdx < b2.length := by
      dsimp only [b2]; rw [pcrSpaceRun_noErase_length b1 d2.steps d2.noErase]
      exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
    have hc : d0.outIdx < b3.length := by
      dsimp only [b3]; rw [pcrSpaceRun_noErase_length b2 d3.steps d3.noErase]
      exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
    have hd : d0.outIdx < b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]
      exact Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)
    dsimp only [b5]
    rw [pcrSpaceRun_noErase_getD b4 d5.steps d5.noErase hd,
      pcrSpaceRun_noErase_getD b3 d4.steps d4.noErase hc,
      pcrSpaceRun_noErase_getD b2 d3.steps d3.noErase hb,
      pcrSpaceRun_noErase_getD b1 d2.steps d2.noErase ha,
      pcrSpaceRun_noErase_getD b0 d1.steps d1.noErase d0.outLt, d0.outEq]
    simp [m0, pcrWrapMv]
  have he1 : sparsePolyToMvPoly (b5.getD d1.outIdx []) = m1 := by
    have hb : d1.outIdx < b2.length := by
      dsimp only [b2]; rw [pcrSpaceRun_noErase_length b1 d2.steps d2.noErase]
      exact Nat.lt_of_lt_of_le d1.outLt (Nat.le_add_right _ _)
    have hc : d1.outIdx < b3.length := by
      dsimp only [b3]; rw [pcrSpaceRun_noErase_length b2 d3.steps d3.noErase]
      exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
    have hd : d1.outIdx < b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]
      exact Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)
    dsimp only [b5]
    rw [pcrSpaceRun_noErase_getD b4 d5.steps d5.noErase hd,
      pcrSpaceRun_noErase_getD b3 d4.steps d4.noErase hc,
      pcrSpaceRun_noErase_getD b2 d3.steps d3.noErase hb,
      pcrSpaceRun_noErase_getD b1 d2.steps d2.noErase d1.outLt, d1.outEq]
    simp [m1, pcrWrapMv]
  have he2 : sparsePolyToMvPoly (b5.getD d2.outIdx []) = m2 := by
    have hc : d2.outIdx < b3.length := by
      dsimp only [b3]; rw [pcrSpaceRun_noErase_length b2 d3.steps d3.noErase]
      exact Nat.lt_of_lt_of_le d2.outLt (Nat.le_add_right _ _)
    have hd : d2.outIdx < b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]
      exact Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)
    dsimp only [b5]
    rw [pcrSpaceRun_noErase_getD b4 d5.steps d5.noErase hd,
      pcrSpaceRun_noErase_getD b3 d4.steps d4.noErase hc,
      pcrSpaceRun_noErase_getD b2 d3.steps d3.noErase d2.outLt, d2.outEq]
    simp [m2, pcrWrapMv]
  have he3 : sparsePolyToMvPoly (b5.getD d3.outIdx []) = m3 := by
    have hd : d3.outIdx < b4.length := by
      dsimp only [b4]; rw [pcrSpaceRun_noErase_length b3 d4.steps d4.noErase]
      exact Nat.lt_of_lt_of_le d3.outLt (Nat.le_add_right _ _)
    dsimp only [b5]
    rw [pcrSpaceRun_noErase_getD b4 d5.steps d5.noErase hd,
      pcrSpaceRun_noErase_getD b3 d4.steps d4.noErase d3.outLt, d3.outEq]
    simp [m3, pcrWrapMv]
  have he4 : sparsePolyToMvPoly (b5.getD d4.outIdx []) = m4 := by
    dsimp only [b5]
    rw [pcrSpaceRun_noErase_getD b4 d5.steps d5.noErase d4.outLt, d4.outEq]
    simp [m4, pcrWrapMv]
  have he5 : sparsePolyToMvPoly (b5.getD d5.outIdx []) = m5 := by
    rw [d5.outEq]; simp [m5, pcrWrapMv]
  let p01 := mvPolyToSparsePoly
    (MvPolynomial.C 1 * sparsePolyToMvPoly (b5.getD d0.outIdx []) +
      MvPolynomial.C 1 * sparsePolyToMvPoly (b5.getD d1.outIdx []))
  let s01 : PCRSpaceStep (ZMod 2) (C + 5 * R) := .linCombStep 1 1 d0.outIdx d1.outIdx p01
  let b6 := b5 ++ [p01]
  let p012 := mvPolyToSparsePoly
    (MvPolynomial.C 1 * sparsePolyToMvPoly (b6.getD b5.length []) +
      MvPolynomial.C 1 * sparsePolyToMvPoly (b6.getD d2.outIdx []))
  let s012 : PCRSpaceStep (ZMod 2) (C + 5 * R) := .linCombStep 1 1 b5.length d2.outIdx p012
  let b7 := b6 ++ [p012]
  let p0123 := mvPolyToSparsePoly
    (MvPolynomial.C 1 * sparsePolyToMvPoly (b7.getD b6.length []) +
      MvPolynomial.C 1 * sparsePolyToMvPoly (b7.getD d3.outIdx []))
  let s0123 : PCRSpaceStep (ZMod 2) (C + 5 * R) := .linCombStep 1 1 b6.length d3.outIdx p0123
  let b8 := b7 ++ [p0123]
  let p01234 := mvPolyToSparsePoly
    (MvPolynomial.C 1 * sparsePolyToMvPoly (b8.getD b7.length []) +
      MvPolynomial.C 1 * sparsePolyToMvPoly (b8.getD d4.outIdx []))
  let s01234 : PCRSpaceStep (ZMod 2) (C + 5 * R) := .linCombStep 1 1 b7.length d4.outIdx p01234
  let b9 := b8 ++ [p01234]
  let pAll := mvPolyToSparsePoly
    (MvPolynomial.C 1 * sparsePolyToMvPoly (b9.getD b8.length []) +
      MvPolynomial.C 1 * sparsePolyToMvPoly (b9.getD d5.outIdx []))
  let sAll : PCRSpaceStep (ZMod 2) (C + 5 * R) := .linCombStep 1 1 b8.length d5.outIdx pAll
  have hcancel_m : m0 + m1 + m2 + m3 + m4 + m5 = tsRowLinearMv A hwt b i := by
    let z0 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
      MvPolynomial.X (pcrPosVar (C + 5 * R) (tsAuxVar R C i ⟨0, by decide⟩))
    let z1 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
      MvPolynomial.X (pcrPosVar (C + 5 * R) (tsAuxVar R C i ⟨1, by decide⟩))
    let z2 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
      MvPolynomial.X (pcrPosVar (C + 5 * R) (tsAuxVar R C i ⟨2, by decide⟩))
    let z3 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
      MvPolynomial.X (pcrPosVar (C + 5 * R) (tsAuxVar R C i ⟨3, by decide⟩))
    let z4 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
      MvPolynomial.X (pcrPosVar (C + 5 * R) (tsAuxVar R C i ⟨4, by decide⟩))
    let Zsum := (z0 + z0) + (z1 + z1) + (z2 + z2) + (z3 + z3) + (z4 + z4)
    have hz_zero : Zsum = (0 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)) := by
      dsimp only [Zsum]
      simp only [zmod2_mv_add_self, add_zero]
    have hsum8 : (∑ k : Fin 8, MvPolynomial.X (pcrPosVar (C + 5 * R) (tsRowColVar A hwt i k)) :
        MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)) =
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨0, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨1, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨2, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨3, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨4, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨5, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨6, by decide⟩)) +
        MvPolynomial.X (pcrPosVar _ (tsRowColVar A hwt i ⟨7, by decide⟩)) := by
      rw [Fin.sum_univ_eight]
      rfl
    have hm_eq : m0 + m1 + m2 + m3 + m4 + m5 = tsRowLinearMv A hwt b i + Zsum := by
      dsimp only [m0, m1, m2, m3, m4, m5, pcrXorMv, tsRowTriple, tsRowLinearMv, Zsum,
        z0, z1, z2, z3, z4]
      rw [hsum8]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hm_eq, hz_zero, add_zero]
  have hdeg_sum_m : ∀ (a c : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)),
      a.totalDegree ≤ 1 → c.totalDegree ≤ 1 → (a + c).totalDegree ≤ 3 := fun a c ha hc =>
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_trans ha (by decide)) (le_trans hc (by decide)))
  have hm_deg1 : ∀ blk : Fin 6,
      (pcrXorMv (tsRowTriple A hwt b i blk).1 (tsRowTriple A hwt b i blk).2).totalDegree ≤ 1 := by
    intro blk
    refine le_trans (pcrXorMv_totalDegree _ _) ?_
    split_ifs <;> decide
  have hp01_eq : sparsePolyToMvPoly p01 = m0 + m1 := by
    dsimp only [p01]; rw [sparsePolyToMvPoly_mvPolyToSparsePoly, he0, he1]; simp
  have hp012_eq : sparsePolyToMvPoly p012 = m0 + m1 + m2 := by
    dsimp only [p012, b6]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_append_self,
      bbGetD_append_left b5 [p01] hi2 [], he2, hp01_eq]
    simp
  have hp0123_eq : sparsePolyToMvPoly p0123 = m0 + m1 + m2 + m3 := by
    dsimp only [p0123, b7, b6]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_append_self,
      bbGetD_append_left (b5 ++ [p01]) [p012] (by simp; omega) [],
      bbGetD_append_left b5 [p01] hi3 [], he3, hp012_eq]
    simp
  have hp01234_eq : sparsePolyToMvPoly p01234 = m0 + m1 + m2 + m3 + m4 := by
    dsimp only [p01234, b8, b7, b6]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_append_self,
      bbGetD_append_left (b5 ++ [p01] ++ [p012]) [p0123] (by simp; omega) [],
      bbGetD_append_left (b5 ++ [p01]) [p012] (by simp; omega) [],
      bbGetD_append_left b5 [p01] hi4 [], he4, hp0123_eq]
    simp
  have hpAll_eq : sparsePolyToMvPoly pAll = tsRowLinearMv A hwt b i := by
    dsimp only [pAll, b9, b8, b7, b6]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_append_self,
      bbGetD_append_left (b5 ++ [p01] ++ [p012] ++ [p0123]) [p01234] (by simp; omega) [],
      bbGetD_append_left (b5 ++ [p01] ++ [p012]) [p0123] (by simp; omega) [],
      bbGetD_append_left (b5 ++ [p01]) [p012] (by simp; omega) [],
      bbGetD_append_left b5 [p01] hi5 [], he5, hp01234_eq]
    simp [hcancel_m]
  have hs01_val : s01.Valid cnf b5 := by
    refine ⟨hi0, hi1, ?_⟩
    dsimp only [p01]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem b5 hi0 [],
      bbGetD_eq_getElem b5 hi1 []]
  have hs012_val : s012.Valid cnf b6 := by
    refine ⟨by simp [b6], Nat.lt_of_lt_of_le hi2 (by simp [b6]), ?_⟩
    dsimp only [p012]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem b6 (by simp [b6]) [],
      bbGetD_eq_getElem b6 (Nat.lt_of_lt_of_le hi2 (by simp [b6])) []]
  have hs0123_val : s0123.Valid cnf b7 := by
    refine ⟨by simp [b7, b6], Nat.lt_of_lt_of_le hi3 (by simp [b7, b6]), ?_⟩
    dsimp only [p0123]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem b7 (by simp [b7, b6]) [],
      bbGetD_eq_getElem b7 (Nat.lt_of_lt_of_le hi3 (by simp [b7, b6])) []]
  have hs01234_val : s01234.Valid cnf b8 := by
    refine ⟨by simp [b8, b7, b6], Nat.lt_of_lt_of_le hi4 (by simp [b8, b7, b6]), ?_⟩
    dsimp only [p01234]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem b8 (by simp [b8, b7, b6]) [],
      bbGetD_eq_getElem b8 (Nat.lt_of_lt_of_le hi4 (by simp [b8, b7, b6])) []]
  have hsAll_val : sAll.Valid cnf b9 := by
    refine ⟨by simp [b9, b8, b7, b6], Nat.lt_of_lt_of_le hi5 (by simp [b9, b8, b7, b6]), ?_⟩
    dsimp only [pAll]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem b9 (by simp [b9, b8, b7, b6]) [],
      bbGetD_eq_getElem b9 (Nat.lt_of_lt_of_le hi5 (by simp [b9, b8, b7, b6])) []]
  have hm0_d := hm_deg1 ⟨0, by decide⟩
  have hm1_d := hm_deg1 ⟨1, by decide⟩
  have hm2_d := hm_deg1 ⟨2, by decide⟩
  have hm3_d := hm_deg1 ⟨3, by decide⟩
  have hm4_d := hm_deg1 ⟨4, by decide⟩
  have hm5_d := hm_deg1 ⟨5, by decide⟩
  have hd01 : pcrPolyDegree p01 ≤ 3 := by
    rw [pcrPolyDegree, hp01_eq]; exact hdeg_sum_m _ _ hm0_d hm1_d
  have hd012 : pcrPolyDegree p012 ≤ 3 := by
    rw [pcrPolyDegree, hp012_eq]
    refine hdeg_sum_m _ _ (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hm0_d hm1_d)) hm2_d
  have hd0123 : pcrPolyDegree p0123 ≤ 3 := by
    rw [pcrPolyDegree, hp0123_eq]
    refine hdeg_sum_m _ _ (le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hm0_d hm1_d)) hm2_d)) hm3_d
  have hd01234 : pcrPolyDegree p01234 ≤ 3 := by
    rw [pcrPolyDegree, hp01234_eq]
    refine hdeg_sum_m _ _ (le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hm0_d hm1_d)) hm2_d)) hm3_d)) hm4_d
  have hdAll : pcrPolyDegree pAll ≤ 3 := by
    rw [pcrPolyDegree, hpAll_eq, ← hcancel_m]
    refine hdeg_sum_m _ _ (le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hm0_d hm1_d)) hm2_d)) hm3_d))
        hm4_d)) hm5_d
  let combSteps := [s01, s012, s0123, s01234, sAll]
  let allSteps := d0.steps ++ d1.steps ++ d2.steps ++ d3.steps ++ d4.steps ++ d5.steps ++ combSteps
  have hneComb : NoEraseSteps combSteps := by
    intro s hs
    simp only [combSteps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> trivial
  have hneAll : NoEraseSteps allSteps :=
    noEraseSteps_append (noEraseSteps_append (noEraseSteps_append (noEraseSteps_append
      (noEraseSteps_append (noEraseSteps_append d0.noErase d1.noErase) d2.noErase) d3.noErase)
      d4.noErase) d5.noErase) hneComb
  have hv01 : pcrSpaceValid cnf base (d0.steps ++ d1.steps) := by
    rw [pcrSpaceValid_append]; exact ⟨d0.valid, d1.valid⟩
  have hv02 : pcrSpaceValid cnf base (d0.steps ++ d1.steps ++ d2.steps) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append]
    exact ⟨hv01, d2.valid⟩
  have hv03 : pcrSpaceValid cnf base (d0.steps ++ d1.steps ++ d2.steps ++ d3.steps) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append]
    exact ⟨hv02, d3.valid⟩
  have hv04 : pcrSpaceValid cnf base
      (d0.steps ++ d1.steps ++ d2.steps ++ d3.steps ++ d4.steps) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append]
    exact ⟨hv03, d4.valid⟩
  have hv05 : pcrSpaceValid cnf base
      (d0.steps ++ d1.steps ++ d2.steps ++ d3.steps ++ d4.steps ++ d5.steps) := by
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append,
      pcrSpaceRun_append]
    exact ⟨hv04, d5.valid⟩
  have hvalAll : pcrSpaceValid cnf base allSteps := by
    dsimp only [allSteps]
    rw [pcrSpaceValid_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append,
      pcrSpaceRun_append, pcrSpaceRun_append]
    exact ⟨hv05, hs01_val, hs012_val, hs0123_val, hs01234_val, hsAll_val, trivial⟩
  have hlen3 : ∀ blk : Fin 6, 5 ^ ((tsRowTriple A hwt b i blk).1.length + 1) ≤ 625 := fun blk => by
    have hl := hblk_len blk
    have hpow : (tsRowTriple A hwt b i blk).1.length + 1 ≤ 4 := by omega
    calc 5 ^ ((tsRowTriple A hwt b i blk).1.length + 1) ≤ 5 ^ 4 :=
          Nat.pow_le_pow_right (by decide) hpow
      _ = 625 := rfl
  have hlenAll : allSteps.length ≤ 6 * 625 + 5 := by
    have h0 := le_trans d0.lenLe (hlen3 ⟨0, by decide⟩)
    have h1 := le_trans d1.lenLe (hlen3 ⟨1, by decide⟩)
    have h2 := le_trans d2.lenLe (hlen3 ⟨2, by decide⟩)
    have h3 := le_trans d3.lenLe (hlen3 ⟨3, by decide⟩)
    have h4 := le_trans d4.lenLe (hlen3 ⟨4, by decide⟩)
    have h5 := le_trans d5.lenLe (hlen3 ⟨5, by decide⟩)
    simp only [allSteps, combSteps, List.length_append, List.length_cons, List.length_nil]
    omega
  have hrun_eq : pcrSpaceRun base allSteps = b9 ++ [pAll] := by
    dsimp only [allSteps, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0]
    rw [pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append, pcrSpaceRun_append,
      pcrSpaceRun_append, pcrSpaceRun_append]
    rfl
  exact
    { steps := allSteps
      valid := hvalAll
      noErase := hneAll
      lenLe := hlenAll
      degLe := fun s hs => by
        dsimp only [allSteps] at hs
        rcases List.mem_append.mp hs with h05 | hc
        · rcases List.mem_append.mp h05 with h04 | h5
          · rcases List.mem_append.mp h04 with h03 | h4
            · rcases List.mem_append.mp h03 with h02 | h3
              · rcases List.mem_append.mp h02 with h01 | h2
                · rcases List.mem_append.mp h01 with h0 | h1
                  · exact d0.degLe s h0
                  · exact d1.degLe s h1
                · exact d2.degLe s h2
              · exact d3.degLe s h3
            · exact d4.degLe s h4
          · exact d5.degLe s h5
        · simp only [combSteps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl
          · exact hd01
          · exact hd012
          · exact hd0123
          · exact hd01234
          · exact hdAll
      outIdx := b9.length
      outLt := by rw [hrun_eq]; simp
      outEq := by rw [hrun_eq, bbGetD_append_self]; exact hpAll_eq }

private theorem tsRowLinearMv_eq_colSum {R C : Nat} (A : F2Matrix R C)
    (hwt : HasExactRowWeight A 8) (b : Fin R → Bool) (i : Fin R) :
    tsRowLinearMv A hwt b i =
      (∑ j : Fin C, if A i j then MvPolynomial.X (pcrPosVar (C + 5 * R) (tsColVar R C j)) else 0) +
        (if b i then 1 else 0) := by
  dsimp only [tsRowLinearMv, tsRowColVar]
  congr 1
  let f : Fin C → MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2) :=
    fun j => MvPolynomial.X (pcrPosVar (C + 5 * R) (tsColVar R C j))
  let rs := rowSupport A i
  have hlen8 : rs.length = 8 := hwt i
  have h8 : (∑ k : Fin 8, f (rs[k.val]'(by rw [hlen8]; exact k.isLt))) = (rs.map f).sum := by
    have hgen : ∀ (l : List (Fin C)) (hl : l.length = 8),
        (∑ k : Fin 8, f (l[k.val]'(by omega))) = (l.map f).sum := by
      intro l hl
      rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hl
      rw [Fin.sum_univ_eight]
      simp [List.map_cons, List.sum_cons, add_assoc]
    exact hgen rs hlen8
  rw [h8]
  dsimp only [rs, rowSupport]
  have hfilter : ∀ (l : List (Fin C)),
      ((l.filter fun j => A i j).map f).sum = (l.map fun j => if A i j then f j else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.filter_cons]
        cases hA : A i x <;> simp [hA, ih]
  rw [hfilter (List.finRange C)]
  exact sum_finRange_eq_univ_sum _

private noncomputable def pcrF2AccumRows {R C : Nat} (A : F2Matrix R C)
    (hwt : HasExactRowWeight A 8) (b : Fin R → Bool) (u : Fin R → Bool) :
    ∀ (rows : List (Fin R)) (base : List (SparsePoly (ZMod 2) (2 * (C + 5 * R))))
      (accIdx : Nat), accIdx < base.length →
      ∀ (accMv : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)),
      sparsePolyToMvPoly (base.getD accIdx []) = accMv →
      accMv.totalDegree ≤ 1 →
      PCRF2StepOut (C + 5 * R) (expanderTseitin3CNF A hwt b) base
        (accMv + (rows.map fun i => if u i then tsRowLinearMv A hwt b i else 0).sum)
        (rows.length * 3756)
  | [], base, accIdx, hacc, accMv, heq, _ =>
      { steps := []
        valid := trivial
        noErase := fun _ h => by cases h
        lenLe := by simp
        degLe := fun _ h => by cases h
        outIdx := accIdx
        outLt := hacc
        outEq := by simpa [pcrSpaceRun] using heq }
  | i :: is, base, accIdx, hacc, accMv, heq, hdegAcc => by
      have htsDeg : (tsRowLinearMv A hwt b i).totalDegree ≤ 1 := by
        dsimp only [tsRowLinearMv]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
          apply Finset.sup_le; intro k _; exact totalDegree_X_le_one _
        · cases b i <;> simp
      by_cases hui : u i = true
      · let rowOut := pcrF2DeriveRowLinear A hwt b i base
        let b1 := pcrSpaceRun base rowOut.steps
        have hacc1 : accIdx < b1.length := by
          dsimp only [b1]; rw [pcrSpaceRun_noErase_length base rowOut.steps rowOut.noErase]
          exact Nat.lt_of_lt_of_le hacc (Nat.le_add_right _ _)
        have haccEq1 : sparsePolyToMvPoly (b1.getD accIdx []) = accMv := by
          rw [pcrSpaceRun_noErase_getD base rowOut.steps rowOut.noErase hacc, heq]
        let pSum := mvPolyToSparsePoly
          (MvPolynomial.C 1 * sparsePolyToMvPoly (b1.getD accIdx []) +
            MvPolynomial.C 1 * sparsePolyToMvPoly (b1.getD rowOut.outIdx []))
        let sSum : PCRSpaceStep (ZMod 2) (C + 5 * R) := .linCombStep 1 1 accIdx rowOut.outIdx pSum
        have hsSum_val : sSum.Valid (expanderTseitin3CNF A hwt b) b1 := by
          refine ⟨hacc1, rowOut.outLt, ?_⟩
          dsimp only [pSum]
          rw [sparsePolyToMvPoly_mvPolyToSparsePoly, bbGetD_eq_getElem b1 hacc1 [],
            bbGetD_eq_getElem b1 rowOut.outLt []]
        have hpSum_eq : sparsePolyToMvPoly pSum = accMv + tsRowLinearMv A hwt b i := by
          dsimp only [pSum]
          rw [sparsePolyToMvPoly_mvPolyToSparsePoly, haccEq1, rowOut.outEq]
          simp
        have hpSum_deg1 : (accMv + tsRowLinearMv A hwt b i).totalDegree ≤ 1 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdegAcc htsDeg)
        have hsSum_deg : pcrPolyDegree pSum ≤ 3 := by
          rw [pcrPolyDegree, hpSum_eq]; exact le_trans hpSum_deg1 (by decide)
        let b2 := b1 ++ [pSum]
        let tail := pcrF2AccumRows A hwt b u is b2 b1.length (by simp [b2])
          (accMv + tsRowLinearMv A hwt b i) (by simp only [b2]; rw [bbGetD_append_self]; exact hpSum_eq)
          hpSum_deg1
        let allSteps := rowOut.steps ++ [sSum] ++ tail.steps
        have hneAll : NoEraseSteps allSteps :=
          noEraseSteps_append (noEraseSteps_append rowOut.noErase (noEraseSteps_single sSum trivial))
            tail.noErase
        have hvalAll : pcrSpaceValid (expanderTseitin3CNF A hwt b) base allSteps := by
          dsimp only [allSteps]
          rw [pcrSpaceValid_append, pcrSpaceValid_append, pcrSpaceRun_append]
          exact ⟨⟨rowOut.valid, hsSum_val, trivial⟩, tail.valid⟩
        have hlenAll : allSteps.length ≤ (i :: is).length * 3756 := by
          have h1 := rowOut.lenLe
          have h2 := tail.lenLe
          simp only [allSteps, List.length_append, List.length_singleton, List.length_cons,
            List.length_nil, Nat.succ_mul]
          omega
        have hrun_eq : pcrSpaceRun base allSteps = pcrSpaceRun b2 tail.steps := by
          dsimp only [allSteps, b2, b1]
          rw [pcrSpaceRun_append, pcrSpaceRun_append]
          rfl
        exact
          { steps := allSteps
            valid := hvalAll
            noErase := hneAll
            lenLe := hlenAll
            degLe := fun s hs => by
              dsimp only [allSteps] at hs
              rcases List.mem_append.mp hs with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact rowOut.degLe s h1
                · rw [List.mem_singleton] at h2; subst h2; exact hsSum_deg
              · exact tail.degLe s h3
            outIdx := tail.outIdx
            outLt := hrun_eq ▸ tail.outLt
            outEq := by
              rw [hrun_eq, tail.outEq]
              simp only [List.map_cons, List.sum_cons, hui, ↓reduceIte]
              ring }
      · have huf : u i = false := Bool.eq_false_iff.mpr hui
        let tail := pcrF2AccumRows A hwt b u is base accIdx hacc accMv heq hdegAcc
        exact
          { steps := tail.steps
            valid := tail.valid
            noErase := tail.noErase
            lenLe := le_trans tail.lenLe (by simp [List.length_cons, Nat.succ_mul])
            degLe := tail.degLe
            outIdx := tail.outIdx
            outLt := tail.outLt
            outEq := by
              rw [tail.outEq]
              simp only [List.map_cons, List.sum_cons, huf, Bool.false_eq_true, ↓reduceIte,
                zero_add] }

private theorem zmod2_sum_bool_eq_f2Dot {M : Nat} (u v : Fin M → Bool) :
    (∑ i : Fin M, if (u i && v i) then (1 : ZMod 2) else 0) =
      if f2Dot u v then (1 : ZMod 2) else 0 := by
  dsimp only [f2Dot]
  rw [← sum_finRange_eq_univ_sum]
  have hgo : ∀ (l : List (Fin M)) (init : Bool),
      (if l.foldl (fun acc i => xor acc (u i && v i)) init then (1 : ZMod 2) else 0) =
        (if init then (1 : ZMod 2) else 0) + (l.map fun i => if u i && v i then (1 : ZMod 2) else 0).sum := by
    intro l
    induction l with
    | nil => intro init; cases init <;> rfl
    | cons x xs ih =>
        intro init
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        have h2 : (1 : ZMod 2) + 1 = 0 := rfl
        cases init <;> cases (u x && v x) <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        · rw [← add_assoc, h2, zero_add]
  have h0 := hgo (List.finRange M) false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h0
  exact h0.symm

/-- **Linear-Size, Degree-`≤ 3` `PCR_{𝔽₂}` Refutation of `expanderTseitin3CNF`:**
Whenever `A : F2Matrix R C` has exact row weight `8` and `A · x = b` is inconsistent over `𝔽₂`,
`expanderTseitin3CNF A hwt b` admits an explicit `PCRSpaceProof (ZMod 2)` refutation with
`π.steps.length ≤ 3756 * R + 1` and polynomial degree `pcrSpaceMaxDegree π ≤ 3`. -/
noncomputable def pcr_f2_refutes_expanderTseitin3CNF {R C : Nat} (A : F2Matrix R C)
    (hwt : HasExactRowWeight A 8) (b : Fin R → Bool)
    (hnon : ∀ x : Fin C → Bool, f2MatVec A x ≠ b) :
    { π : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b) //
      π.steps.length ≤ 3756 * R + 1 ∧ pcrSpaceMaxDegree π ≤ 3 } := by
  classical
  have hdual := f2_inconsistent_has_dual_cert A b hnon
  let u := Classical.choose hdual
  have hu_spec := Classical.choose_spec hdual
  have hker : ∀ j : Fin C, f2Dot u (fun i => A i j) = false := hu_spec.1
  have hrhs : f2Dot u b = true := hu_spec.2
  let s0 : PCRSpaceStep (ZMod 2) (C + 5 * R) := .zeroStep
  let base0 : List (SparsePoly (ZMod 2) (2 * (C + 5 * R))) := [[]]
  let acc := pcrF2AccumRows A hwt b u (List.finRange R) base0 0 (by simp [base0]) 0 rfl (by simp)
  let allSteps := s0 :: acc.steps
  have hrun : pcrSpaceRun [] allSteps = pcrSpaceRun base0 acc.steps := rfl
  have hval : pcrSpaceValid (expanderTseitin3CNF A hwt b) [] allSteps := ⟨trivial, acc.valid⟩
  have hsum_one :
      ((List.finRange R).map fun i => if u i then tsRowLinearMv A hwt b i else 0).sum = 1 := by
    have hpt : (List.finRange R).map (fun i => if u i then tsRowLinearMv A hwt b i else 0) =
        (List.finRange R).map (fun i =>
          (∑ j : Fin C, if u i && A i j then
            MvPolynomial.X (pcrPosVar (C + 5 * R) (tsColVar R C j)) else 0) +
          (if u i && b i then 1 else 0)) := by
      congr 1; funext i
      rw [tsRowLinearMv_eq_colSum]
      cases hui : u i <;> simp [hui]
    rw [hpt, sum_finRange_eq_univ_sum, Finset.sum_add_distrib, Finset.sum_comm]
    have hcols : (∑ j : Fin C, ∑ i : Fin R, if u i && A i j then
        (MvPolynomial.X (pcrPosVar (C + 5 * R) (tsColVar R C j)) :
          MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hfactor : (∑ i : Fin R, if u i && A i j then
          (MvPolynomial.X (pcrPosVar (C + 5 * R) (tsColVar R C j)) :
            MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)) else 0) =
          MvPolynomial.C (∑ i : Fin R, if u i && A i j then (1 : ZMod 2) else 0) *
            MvPolynomial.X (pcrPosVar (C + 5 * R) (tsColVar R C j)) := by
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        cases u i && A i j <;> simp
      rw [hfactor, zmod2_sum_bool_eq_f2Dot, hker j]
      simp
    have hconst : (∑ i : Fin R, if u i && b i then
        (1 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)) else 0) = 1 := by
      have hfactor : (∑ i : Fin R, if u i && b i then
          (1 : MvPolynomial (Fin (2 * (C + 5 * R))) (ZMod 2)) else 0) =
          MvPolynomial.C (∑ i : Fin R, if u i && b i then (1 : ZMod 2) else 0) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        cases u i && b i <;> simp
      rw [hfactor, zmod2_sum_bool_eq_f2Dot, hrhs]
      simp
    rw [hcols, hconst, zero_add]
  let proof : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b) :=
    { steps := allSteps
      valid := hval
      derives_one := ⟨(pcrSpaceRun base0 acc.steps).getD acc.outIdx [], by
        rw [hrun, bbGetD_eq_getElem _ acc.outLt []]
        exact List.getElem_mem acc.outLt, by
        rw [acc.outEq, zero_add, hsum_one]⟩ }
  refine ⟨proof, ?_, ?_⟩
  · have h1 := acc.lenLe
    simp only [proof, allSteps, List.length_cons, List.length_finRange] at h1 ⊢
    omega
  · dsimp only [pcrSpaceMaxDegree, proof]
    apply pcrTraceMaxDegree_le_of_step_poly [] allSteps 3 (by simp [cfgPCRMaxDegree])
    intro s hs
    rcases List.mem_cons.mp hs with rfl | ht
    · trivial
    · have hd := acc.degLe s ht
      cases s <;> exact hd

/-- **Size–Degree vs. Space Decoupling on `3`-CNF Expander `Tseitin` over `𝔽₂`
(`tseitin_pcr_f2_poly_size_yet_superconst_space`):**
For every `m ≥ 1208`, there exists an unsatisfiable `3`-CNF `expanderTseitin3CNF A hwt b` over the
explicit `8`-regular `(m / 604, 2)` boundary expander `A = explicitExpanderMat m` such that:
1. Over `𝔽₂` (`ZMod 2`), `PCR` refutes it in **linear size (`≤ 7512 * m + 1` steps) and bounded
   degree (`≤ 3`)**, also yielding a `PCRProof (ZMod 2)` via `pcrSpace_to_pcrProof`;
2. Every `DAGResProof` requires linear width `m / 4832 ≤ π_dag.width`;
3. Over **every** field `[Field F]` (including `𝔽₂`!), every `PCRSpaceProof F` requires `Ω(√m)`
   monomial space and term space (`m / 4832 < 2 * s * (s + 1) + 4`);
4. Every `ResSpaceProof` requires `Ω(m)` clause space (`m / 4832 - 3 ≤ resClauseSpace π_res`) and
   `Ω(m^2)` total literal space (`(m / 4832 - 3)^2 / 8 ≤ resTotalSpace π_res`);
5. Cutting Planes refutes it in constant line space `cpLineSpace π_cp ≤ 5`. -/
theorem tseitin_pcr_f2_poly_size_yet_superconst_space (m : Nat) (hm : 1208 ≤ m) :
    let A := explicitExpanderMat m
    let hwt := explicitExpanderMat_exactRowWeight m (by omega)
    ∃ b : Fin (2 * m) → Bool,
      (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
      cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
      (∃ π_pcr : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
        π_pcr.steps.length ≤ 7512 * m + 1 ∧
        pcrSpaceMaxDegree π_pcr ≤ 3 ∧
        Nonempty (PCRProof (ZMod 2) (cnfToPolySystem (ZMod 2) (expanderTseitin3CNF A hwt b)))) ∧
      (∀ π_dag : DAGResProof (expanderTseitin3CNF A hwt b), m / 4832 ≤ π_dag.width) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
        m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4 ∧
        m / 4832 < 2 * pcrTermSpace π * (pcrTermSpace π + 1) + 4) ∧
      (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
        m / 4832 - 3 ≤ resClauseSpace π_res ∧
        (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res) ∧
      (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) := by
  intro A hwt
  obtain ⟨b, hb⟩ := exists_non_image_f2Mat A (by omega : m < 2 * m)
  have hunsat : (expanderTseitin3CNF A hwt b).Unsatisfiable :=
    expanderTseitin3CNF_unsat A hwt b hb
  have hw3 : cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 :=
    expanderTseitin3CNF_width_le_3 A hwt b
  have hexp : IsBoundaryExpander A (m / 604) 2 :=
    explicitExpanderMat_boundary_expander m (by omega)
  have hr2 : 2 ≤ m / 604 := by omega
  have hdag_w : ∀ π_dag : DAGResProof (expanderTseitin3CNF A hwt b), m / 4832 ≤ π_dag.width := by
    intro π_dag
    have hlb := expanderTseitin3CNF_dagRes_width_lb A hwt b hexp (by decide) hr2 π_dag
    omega
  let f2ub := pcr_f2_refutes_expanderTseitin3CNF A hwt b hb
  let cp5 := cp_constant_five_line_space_completeness hunsat
  refine ⟨b, hunsat, hw3, ⟨f2ub.1, ?_, f2ub.2.2, ⟨pcrSpace_to_pcrProof f2ub.1⟩⟩, hdag_w, ?_, ?_,
    ⟨cp5.1, cp5.2⟩⟩
  · have := f2ub.2.1; omega
  · intro F _ π
    obtain ⟨π_res, hres⟩ := pcr_term_space_bounds_res_width F 3 (pcrTermSpace π) hw3 π (le_refl _)
    have hw := hdag_w π_res
    have htm : pcrTermSpace π ≤ pcrMonomialSpace π := pcrTermSpace_le_pcrMonomialSpace π
    have hmono : 2 * pcrTermSpace π * (pcrTermSpace π + 1) ≤
        2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 htm) (Nat.add_le_add_right htm 1)
    omega
  · intro π_res
    refine ⟨resClauseSpace_ge_width_minus_cnfWidth 3 (m / 4832) hw3 hdag_w π_res, ?_⟩
    by_cases hle3 : 3 ≤ m / 4832
    · exact res_total_space_quadratic_in_width 3 (m / 4832) hw3 hle3 hdag_w π_res
    · have hz : (m / 4832 - 3) ^ 2 / 8 = 0 := by
        have : m / 4832 - 3 = 0 := by omega
        simp [this]
      rw [hz]; exact Nat.zero_le _

/-! ## Section 3: Master Semi-Algebraic vs. Algebraic Space Separation & Grand Atlas -/

/-- **Master Semi-Algebraic vs. Algebraic Space Separation
(`cp_const_space_strictly_separates_from_pcr_and_res_space`):**
Unconditionally separates constant-line-space Cutting Planes (`≤ 5` / `≤ 4` lines) from `PCR_F`
monomial space (over **every** `[Field F]`) and Resolution clause / total literal space across:
1. **Pigeonhole Principle (`phpCNF n`):** `CP` achieves simultaneously `≤ 4` line space, `O(n^3)`
   steps, and `O(n)` coefficients, while `PCR_F` requires `> n / 4` monomial space and `Res`
   requires `> n / 4 - 6` clause space.
2. **Online-Matching & Bipartite-Expander CNFs:** On every unsatisfiable CNF admitting an
   `(s, 2)`-online matching (respectively a `(2 * s, 2 + δ)`-bipartite expander with `1 ≤ δ`),
   `CP` achieves `≤ 5` line space, while `PCR_F` requires `> s / 8` (resp. `> (δ * s) / 8`)
   monomial space over every `[Field F]` and `Res` requires linear clause space.
3. **Explicit `3`-CNF Expander `Tseitin` (`m ≥ 1208`):** `CP` achieves `≤ 5` line space and
   `PCR_{𝔽₂}` achieves `O(m)` steps & degree `≤ 3`, while `PCR_F` still requires `Ω(√m)` monomial
   space over every `[Field F]` (including `𝔽₂`), `Res` requires `Ω(m)` clause space and `Ω(m^2)`
   total literal space. -/
theorem cp_const_space_strictly_separates_from_pcr_and_res_space :
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧
        π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
        cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
        n / 4 < pcrMonomialSpace π_pcr) ∧
      (∀ π_res : ResSpaceProof (phpCNF n), n / 4 < resClauseSpace π_res + 6)) ∧
    (∀ {n s : Nat} {cnf : CNF n}, cnf.Unsatisfiable → OnlineMatching cnf s 2 →
      (∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F cnf), s / 8 < pcrMonomialSpace π_pcr) ∧
      (∀ π_res : ResSpaceProof cnf, s / 8 < resClauseSpace π_res + 6)) ∧
    (∀ {n s delta : Nat} {cnf : CNF n}, 1 ≤ delta → cnf.Unsatisfiable →
      IsBipartiteExpander cnf (2 * s) (2 + delta) →
      (∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F cnf),
        (delta * s) / 8 < pcrMonomialSpace π_pcr) ∧
      (∀ π_res : ResSpaceProof cnf, (delta * s) / 8 < resClauseSpace π_res + 6)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∃ π_f2 : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_f2.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_f2 ≤ 3) ∧
        (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π_pcr * (pcrMonomialSpace π_pcr + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    let hcp := cp_php_poly_length_log_space n
    refine ⟨⟨hcp.1, hcp.2.2.2.1, hcp.2.1, hcp.2.2.2.2⟩, ?_, ?_⟩
    · intro F _ π_pcr
      exact pcr_php_linear_monomial_space_lb n π_pcr
    · intro π_res
      exact resClauseSpace_ge_pcrSpace_sub Rat (n / 4)
        (fun π_pcr => pcr_php_linear_monomial_space_lb n π_pcr) π_res
  · intro n s cnf hunsat OM
    let cp5 := cp_constant_five_line_space_completeness hunsat
    refine ⟨⟨cp5.1, cp5.2⟩, ?_, ?_⟩
    · intro F _ π_pcr
      exact pcr_online_matching_monomial_space_lb OM π_pcr
    · intro π_res
      exact resClauseSpace_ge_pcrSpace_sub Rat (s / 8)
        (fun π_pcr => pcr_online_matching_monomial_space_lb OM π_pcr) π_res
  · intro n s delta cnf hdelta hunsat hexp
    let cp5 := cp_constant_five_line_space_completeness hunsat
    refine ⟨⟨cp5.1, cp5.2⟩, ?_, ?_⟩
    · intro F _ π_pcr
      exact pcr_bipartite_expander_monomial_space_lb hdelta hexp π_pcr
    · intro π_res
      exact resClauseSpace_ge_pcrSpace_sub Rat ((delta * s) / 8)
        (fun π_pcr => pcr_bipartite_expander_monomial_space_lb hdelta hexp π_pcr) π_res
  · intro m hm
    obtain ⟨b, _, hw3, ⟨π_f2, hlen, hdeg, _⟩, _, hpcr, hres, hcp⟩ :=
      tseitin_pcr_f2_poly_size_yet_superconst_space m hm
    exact ⟨b, hw3, hcp, ⟨π_f2, hlen, hdeg⟩, fun F _ π => (hpcr F π).1, hres⟩

/-- **Grand Blackboard Proof-Space Complexity Atlas (`blackboard_proof_space_grand_atlas`):**
Master synthesis of semi-algebraic vs. algebraic blackboard proof-space complexity:
1. Space-preserving simulations (`Res → CP` at `+ 3`, `Res → PCR_F` at `+ 6`) and worst-case linear
   space upper bounds (`Res ≤ n + 2`, `PCR_F ≤ n + 8`);
2. Galesi–Pudlák–Thapen constant `≤ 5` line-space completeness for Cutting Planes;
3. Galesi–Pudlák–Thapen + Pudlák unconditional exponential length blowup at constant `CP` space on
   Clique–Coloring;
4. Galesi–Kołodziejczyk–Thapen `PCR_F` monomial-space → Resolution width bound
   (`ResWidth ≤ 2s(s + 1) + k`) and Bonacina quadratic Resolution total literal space
   (`Ω((w - k)^2)`);
5. Atserias–Dalmau Resolution clause-space bridge (`w - k ≤ resClauseSpace`);
6. Size–degree vs. space decoupling on `3`-CNF expander `Tseitin` over `𝔽₂`;
7. Unconditional `O(1)` `CP` line space vs. `Ω(n)` `PCR_F` monomial space, `Ω(n)` Resolution
   clause space, and `Ω(n^2)` Resolution total literal space! -/
theorem blackboard_proof_space_grand_atlas :
    (∀ {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ resClauseSpace π + 3) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
      ∃ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ resClauseSpace π + 6) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_res : ResSpaceProof cnf, resClauseSpace π_res ≤ n + 2) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ n + 8) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) ∧
    (∀ (t n : Nat), 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∃ π : CPSpaceProof (MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        cpLineSpace π ≤ 5 ∧
        2 ^ t ≤ π.steps.length + 2 ∧
        (∀ π' : CPSpaceProof
            (MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ t - 2 ≤ π'.steps.length)) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (k s : Nat),
      cnfWidth cnf ≤ k →
      (∀ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ s →
        ∃ π_res : DAGResProof cnf, π_res.width ≤ 2 * s * (s + 1) + k)) ∧
    (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
      cnfWidth cnf ≤ k → k ≤ w → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
      ∀ π_res : ResSpaceProof cnf, (w - k) ^ 2 / 8 ≤ resTotalSpace π_res ∧
        w - k ≤ resClauseSpace π_res) ∧
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧ π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
        n / 4 < pcrMonomialSpace π_pcr)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∃ π_f2 : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_f2.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_f2 ≤ 3) ∧
        (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π_pcr * (pcrMonomialSpace π_pcr + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n cnf π
    let sim := cp_simulates_res_preserving_space π
    exact ⟨sim.1, sim.2⟩
  · intro F _ n cnf π
    let sim := pcr_simulates_res_preserving_space F π
    exact ⟨sim.1, sim.2.1⟩
  · intro n cnf hunsat
    let r := res_worst_case_linear_clause_space hunsat
    exact ⟨r.1, r.2⟩
  · intro F _ n cnf hunsat
    let p := pcr_worst_case_linear_monomial_space F hunsat
    exact ⟨p.1, p.2.1⟩
  · intro n cnf hunsat
    let c := cp_constant_five_line_space_completeness hunsat
    exact ⟨c.1, c.2⟩
  · exact cp_const_space_requires_exp_length_on_pudlak.1
  · intro F _ n cnf k s hk π_pcr hs
    exact pcr_monomial_space_bounds_res_width F k s hk π_pcr hs
  · intro n cnf k w hk hkw hw π_res
    exact ⟨res_total_space_quadratic_in_width k w hk hkw hw π_res,
      resClauseSpace_ge_width_minus_cnfWidth k w hk hw π_res⟩
  · intro n
    have hsep := cp_const_space_strictly_separates_from_pcr_and_res_space.1 n
    exact ⟨⟨hsep.1.choose, hsep.1.choose_spec.1, hsep.1.choose_spec.2.1⟩, hsep.2.1⟩
  · exact cp_const_space_strictly_separates_from_pcr_and_res_space.2.2.2

end PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
