/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFExistentialSpaceBridge
import PNP.QBFBlackboardSpaceCore
import PNP.QBFTreeStrahlerSpaceCore
import PNP.QBFProofComplexityCore
import PNP.QBFSemanticHardFamilies
import PNP.QBFStrategyLowerBounds
import PNP.QBFStrategyAndSeparations
import PNP.QBFKBKFLqLowerBound
import PNP.QBFKBKFAndIRCalcBounds
import PNP.ResolutionBlackboardSpaceCore
import PNP.EstebanToranStrahlerTreeSpace
import PNP.PebblingSubstitutionTimeSpace
import PNP.BonacinaTotalSpaceLowerBounds
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# Semantic Strategy & Winning-Response Space Lower Bounds (`PNP.QBFStrategyCapacitySpaceLB`)

Couples semantic QBF countermodel strategies and propositional clause-space invariants to derive
unconditional linear and quadratic proof-space lower bounds across `Q-Res`, `QU-Res`, `∀Exp+Res`,
`LD-Q-Res`, and `Tree-Q-Res`:

1. **Esteban–Torán Axiom-Width Clause-Space Lower Bound & `∀Exp+Res` Bounds:**
   - `estebanToran_minAxiomCard_clauseSpace_lb`: every `ResConfigProof` over a CNF whose axioms
     all contain at least `w` distinct literals requires `w + 1 ≤ π.clauseSpace`, alongside
     `resConfig_atseriasDalmau_clauseSpace_lb`.
   - `forallExpSpace_equalityQBF_clauseSpace_lb` and `forallExpSpace_completionQBF_clauseSpace_lb`:
     `n + 1 ≤ π.clauseSpace` for every `ForallExpSpaceProof` of `equalityQBF n` and
     `completionQBF n` via `propSubstSim` onto `completeCNF`.
2. **Essential-Clause, Parity-Inversion, & Exponential Length Bounds:**
   - `essential_clause_totalSpace_lb`, `equalityQBF_totalSpace_lb`, `completionQBF_totalSpace_lb`,
     `kbkf_totalSpace_and_exp_length_lb`, `kbkflq_exp_length_lb`, and `qparity_totalSpace_and_length_lb`
     (`n + 1 ≤ π.totalSpace`, `n + 1 ≤ π.varSpace`, and superpolynomial `Q-Res` length on `qparityPCNF`).
3. **Top-Down `Tree-Q-Res` Universal Splitting & Strahler Lower Bounds:**
   - `treeQRes_to_treeForallExp`, `treeQRes_to_forallExpSpace`, `treeQRes_equalityQBF_space_lb`,
     `treeQRes_completionQBF_space_lb`, `treeQRes_kbkf_space_lb`, and `treeQRes_qparity_totalSpace_lb`.
-/

namespace PNP.QBFStrategyCapacitySpaceLB

open PNP
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.AC0ParityLowerBound (parityWord parityWord_nil parityWord_cons parityWord_append)
open PNP.FiniteSearch
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.QBFBlackboardSpaceCore
open PNP.QBFTreeStrahlerSpaceCore
open PNP.QBFExistentialSpaceBridge
open PNP.QBFSemanticHardFamilies
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.QBFKBKFLqLowerBound
open PNP.QBFKBKFAndIRCalcBounds
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.BonacinaTotalSpaceLowerBounds
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-! ## Section 1: Esteban–Torán Clause-Space LB & `∀Exp+Res` Bounds on `Eq_n` / `JMS_n` -/

private def litNeg {N : Nat} (l : Lit N) : Lit N :=
  { var := l.var, sign := !l.sign }

private theorem lit_neg_neg {N : Nat} (l : Lit N) : litNeg (litNeg l) = l := by
  cases l; simp [litNeg]

private def LitConsistent {N : Nat} (ρ : Finset (Lit N)) : Prop :=
  ∀ l ∈ ρ, litNeg l ∉ ρ

private theorem litConsistent_subset {N : Nat} {ρ₁ ρ₂ : Finset (Lit N)}
    (hsub : ρ₁ ⊆ ρ₂) (hcons : LitConsistent ρ₂) : LitConsistent ρ₁ :=
  fun l hl hneg => hcons l (hsub hl) (hsub hneg)

private theorem litConsistent_insert {N : Nat} {ρ : Finset (Lit N)} {l : Lit N}
    (hcons : LitConsistent ρ) (hneg : litNeg l ∉ ρ) : LitConsistent (insert l ρ) := by
  intro x hx hxn
  rcases Finset.mem_insert.mp hx with rfl | hxρ
  · rcases Finset.mem_insert.mp hxn with heq | hxρn
    · cases x with | mk v s => cases s <;> cases heq
    · exact hneg hxρn
  · rcases Finset.mem_insert.mp hxn with hneg_eq | hxnρ
    · have : litNeg x = l := hneg_eq
      have : x = litNeg l := by rw [← this, lit_neg_neg]
      rw [this] at hxρ
      exact hneg hxρ
    · exact hcons x hxρ hxnρ

private noncomputable def trimWitness {N : Nat} (cfg : List (Clause N)) (ρ : Finset (Lit N)) :
    Finset (Lit N) :=
  ((cfg.map clauseSet).toFinset).biUnion fun s =>
    if h : ∃ l ∈ s, l ∈ ρ then {Classical.choose h} else ∅

private theorem trimWitness_spec {N : Nat} (cfg : List (Clause N)) (ρ : Finset (Lit N))
    (hsat : ∀ C ∈ cfg, ∃ l ∈ C, l ∈ ρ) :
    trimWitness cfg ρ ⊆ ρ ∧
    (∀ C ∈ cfg, ∃ l ∈ C, l ∈ trimWitness cfg ρ) ∧
    (trimWitness cfg ρ).card ≤ cfgResClauseSpace cfg := by
  classical
  let S := (cfg.map clauseSet).toFinset
  have hsub : trimWitness cfg ρ ⊆ ρ := by
    intro l hl
    rcases Finset.mem_biUnion.mp hl with ⟨s, _, hls⟩
    split_ifs at hls with hex
    · rw [Finset.mem_singleton] at hls
      subst hls
      exact (Classical.choose_spec hex).2
    · cases hls
  have hsat' : ∀ C ∈ cfg, ∃ l ∈ C, l ∈ trimWitness cfg ρ := by
    intro C hC
    have hs_mem : clauseSet C ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨C, hC, rfl⟩)
    rcases hsat C hC with ⟨l₀, hl₀C, hl₀ρ⟩
    have hex : ∃ l ∈ clauseSet C, l ∈ ρ := ⟨l₀, List.mem_toFinset.mpr hl₀C, hl₀ρ⟩
    refine ⟨Classical.choose hex, List.mem_toFinset.mp (Classical.choose_spec hex).1, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨clauseSet C, hs_mem, ?_⟩
    simp [hex]
  have hcard : (trimWitness cfg ρ).card ≤ cfgResClauseSpace cfg := by
    dsimp only [trimWitness, cfgResClauseSpace]
    refine Nat.le_trans Finset.card_biUnion_le ?_
    have hle1 : ∀ s ∈ S,
        (if h : ∃ l ∈ s, l ∈ ρ then ({Classical.choose h} : Finset (Lit N)) else ∅).card ≤ 1 := by
      intro s _
      split_ifs <;> simp
    exact Nat.le_trans (Finset.sum_le_sum hle1) (by simp)
  exact ⟨hsub, hsat', hcard⟩

/-- **Esteban–Torán Axiom-Width Clause-Space Lower Bound:**
If every axiom clause `A ∈ cnf` contains at least `w` distinct literals (`w ≤ (clauseSet A).card`),
then every weakening-free blackboard resolution refutation `π : ResConfigProof cnf` requires
clause space at least `w + 1`. -/
theorem estebanToran_minAxiomCard_clauseSpace_lb {N : Nat} {cnf : CNF N} (w : Nat)
    (hw : ∀ A ∈ cnf, w ≤ (clauseSet A).card) (π : ResConfigProof cnf) :
    w + 1 ≤ π.clauseSpace := by
  by_contra hlt
  have hle : π.clauseSpace ≤ w := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  have hinv_step : ∀ (ss : List (ResConfigStep N)) (cfg : List (Clause N)) (ρ : Finset (Lit N)),
      resConfigValid cnf cfg ss = true →
      (∀ m ∈ resConfigTrace cfg ss, cfgResClauseSpace m ≤ w) →
      LitConsistent ρ →
      (∀ C ∈ cfg, ∃ l ∈ C, l ∈ ρ) →
      ρ.card ≤ cfgResClauseSpace cfg →
      ∃ ρ', LitConsistent ρ' ∧ ∀ C ∈ resConfigRun cfg ss, ∃ l ∈ C, l ∈ ρ' := by
    intro ss
    induction ss with
    | nil =>
        intro cfg ρ _ _ hcons hsat _
        exact ⟨ρ, hcons, hsat⟩
    | cons s ss ih =>
        intro cfg ρ hval htr hcons hsat hcard
        simp only [resConfigValid, Bool.and_eq_true] at hval
        rcases hval with ⟨hs_val, hss_val⟩
        have htr_next : ∀ m ∈ resConfigTrace (s.next cfg) ss, cfgResClauseSpace m ≤ w :=
          fun m hm => htr m (List.mem_cons_of_mem _ hm)
        have hcs_next : cfgResClauseSpace (s.next cfg) ≤ w :=
          htr_next (s.next cfg) (by cases ss <;> exact List.mem_cons_self)
        cases s with
        | download A =>
            simp only [ResConfigStep.isValid, decide_eq_true_eq] at hs_val
            have hA_w : w ≤ (clauseSet A).card := hw A hs_val
            dsimp only [ResConfigStep.next] at hcs_next ⊢
            by_cases hmem : ∃ l ∈ clauseSet A, l ∈ ρ
            · refine ih (cfg ++ [A]) ρ hss_val htr_next hcons (fun C hC => ?_) ?_
              · rcases List.mem_append.mp hC with hC0 | hCA
                · exact hsat C hC0
                · rw [List.mem_singleton.mp hCA]
                  rcases hmem with ⟨l, hlA, hlρ⟩
                  exact ⟨l, List.mem_toFinset.mp hlA, hlρ⟩
              · refine Nat.le_trans hcard ?_
                dsimp only [cfgResClauseSpace]
                exact Finset.card_le_card fun s hs => by
                  rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨C, hC, rfl⟩
                  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨C, List.mem_append_left _ hC, rfl⟩)
            · by_cases hset : clauseSet A ∈ (cfg.map clauseSet).toFinset
              · exfalso
                rcases List.mem_map.mp (List.mem_toFinset.mp hset) with ⟨C, hC, hCA⟩
                rcases hsat C hC with ⟨l, hlC, hlρ⟩
                exact hmem ⟨l, hCA ▸ List.mem_toFinset.mpr hlC, hlρ⟩
              · have hcs_eq : cfgResClauseSpace (cfg ++ [A]) = cfgResClauseSpace cfg + 1 := by
                  have hset_eq : ((cfg ++ [A]).map clauseSet).toFinset =
                      insert (clauseSet A) (cfg.map clauseSet).toFinset := by
                    ext s
                    simp [List.mem_toFinset, Finset.mem_insert]
                  dsimp only [cfgResClauseSpace]
                  rw [hset_eq]
                  exact Finset.card_insert_of_notMem hset
                have hlt_A : ρ.card < (clauseSet A).card := by omega
                have himg_card : (ρ.image litNeg).card ≤ ρ.card := Finset.card_image_le
                have hne_sdiff : (clauseSet A \ ρ.image litNeg).Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
                  have := Finset.card_le_card hemp
                  omega
                rcases hne_sdiff with ⟨l, hl_sdiff⟩
                rcases Finset.mem_sdiff.mp hl_sdiff with ⟨hlA, hl_nimg⟩
                have hl_nneg : litNeg l ∉ ρ := fun h =>
                  hl_nimg (Finset.mem_image.mpr ⟨litNeg l, h, lit_neg_neg l⟩)
                refine ih (cfg ++ [A]) (insert l ρ) hss_val htr_next
                  (litConsistent_insert hcons hl_nneg) (fun C hC => ?_) ?_
                · rcases List.mem_append.mp hC with hC0 | hCA
                  · rcases hsat C hC0 with ⟨x, hxC, hxρ⟩
                    exact ⟨x, hxC, Finset.mem_insert_of_mem hxρ⟩
                  · rw [List.mem_singleton.mp hCA]
                    exact ⟨l, List.mem_toFinset.mp hlA, Finset.mem_insert_self l ρ⟩
                · rw [hcs_eq]
                  exact Nat.le_trans (Finset.card_insert_le l ρ) (Nat.add_le_add_right hcard 1)
        | resolve v iL iR =>
            simp only [ResConfigStep.isValid] at hs_val
            rcases hL : cfg[iL]? with _ | cL
            · rw [hL] at hs_val; cases hs_val
            · rcases hR : cfg[iR]? with _ | cR
              · rw [hL, hR] at hs_val; cases hs_val
              · rw [hL, hR] at hs_val
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
                have hcL_mem : cL ∈ cfg := List.mem_of_getElem? hL
                have hcR_mem : cR ∈ cfg := List.mem_of_getElem? hR
                have hsat_out : ∃ l ∈ exactResolvent cL cR v, l ∈ ρ := by
                  rcases hsat cL hcL_mem with ⟨l₁, hl₁C, hl₁ρ⟩
                  rcases hsat cR hcR_mem with ⟨l₂, hl₂C, hl₂ρ⟩
                  by_cases h1 : l₁ = { var := v, sign := true }
                  · by_cases h2 : l₂ = { var := v, sign := false }
                    · subst h1; subst h2
                      exact False.elim (hcons _ hl₁ρ (by simpa [litNeg] using hl₂ρ))
                    · exact ⟨l₂, (mem_exactResolvent cL cR v _).mpr (Or.inr ⟨hl₂C, h2⟩), hl₂ρ⟩
                  · exact ⟨l₁, (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨hl₁C, h1⟩), hl₁ρ⟩
                have hcL_d : cfg.getD iL [] = cL := by simp [List.getD_eq_getElem?_getD, hL]
                have hcR_d : cfg.getD iR [] = cR := by simp [List.getD_eq_getElem?_getD, hR]
                dsimp only [ResConfigStep.next] at htr_next hss_val
                dsimp only [resConfigRun, ResConfigStep.next]
                rw [hcL_d, hcR_d] at htr_next hss_val ⊢
                refine ih (cfg ++ [exactResolvent cL cR v]) ρ hss_val htr_next hcons
                  (fun C hC => ?_) ?_
                · rcases List.mem_append.mp hC with hC0 | hCo
                  · exact hsat C hC0
                  · rw [List.mem_singleton.mp hCo]; exact hsat_out
                · refine Nat.le_trans hcard ?_
                  dsimp only [cfgResClauseSpace]
                  exact Finset.card_le_card fun s hs => by
                    rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨C, hC, rfl⟩
                    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨C, List.mem_append_left _ hC, rfl⟩)
        | erase keep =>
            have hsat_next : ∀ C ∈ (ResConfigStep.erase keep).next cfg, ∃ l ∈ C, l ∈ ρ := by
              intro C hC
              dsimp only [ResConfigStep.next] at hC
              rcases List.mem_map.mp hC with ⟨i, hi_k, rfl⟩
              rw [List.getD_eq_getElem?_getD]
              rcases hci : cfg[i]? with _ | c
              · exfalso
                simp only [ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hs_val
                have := List.getElem?_eq_none_iff.mp hci
                have := hs_val.2 i hi_k
                omega
              · exact hsat c (List.mem_of_getElem? hci)
            rcases trimWitness_spec ((ResConfigStep.erase keep).next cfg) ρ hsat_next with
              ⟨hsub, hsat', hcard'⟩
            exact ih _ _ hss_val htr_next (litConsistent_subset hsub hcons) hsat' hcard'
  have htr_all : ∀ m ∈ resConfigTrace [] π.steps, cfgResClauseSpace m ≤ w := fun m hm =>
    Nat.le_trans (cfgResClauseSpace_le_resConfig_clauseSpace π hm) hle
  rcases hinv_step π.steps [] ∅ π.valid htr_all (fun _ h => by cases h) (fun _ h => by cases h)
    (by simp [cfgResClauseSpace]) with ⟨ρ', _, hsat_end⟩
  rcases hsat_end [] π.derives_nil with ⟨l, hl, _⟩
  cases hl

/-- **Atserias–Dalmau Resolution Clause-Space Lower Bound for `ResConfigProof`:**
If `cnfWidth cnf ≤ k` and every `DAGResProof cnf` has width at least `w`, then every
`π : ResConfigProof cnf` satisfies `w - k ≤ π.clauseSpace`. -/
theorem resConfig_atseriasDalmau_clauseSpace_lb {n : Nat} {cnf : CNF n} (k w : Nat)
    (hk : cnfWidth cnf ≤ k) (hw : ∀ π_dag : DAGResProof cnf, w ≤ π_dag.width)
    (π : ResConfigProof cnf) : w - k ≤ π.clauseSpace := by
  rw [← (resConfig_toResSpace_preserves π).2.1]
  exact resClauseSpace_ge_width_minus_cnfWidth k w hk hw π.toResSpace

/-- Complete CNF over `n` variables containing all `2 ^ n` full width-`n` clauses indexed by
`wordsOfLen n`. -/
def completeCNF (n : Nat) : CNF n :=
  (wordsOfLen n).map fun w =>
    (List.finRange n).map fun i => { var := i, sign := OracleCircuit.lookup w i.val }

private theorem completeCNF_card_eq (n : Nat) :
    ∀ A ∈ completeCNF n, (clauseSet A).card = n := by
  intro A hA
  rcases List.mem_map.mp hA with ⟨w, _, rfl⟩
  let f : Fin n → Lit n := fun i => { var := i, sign := OracleCircuit.lookup w i.val }
  have hinj : Function.Injective f := fun i j h => by
    have := congrArg Lit.var h
    exact this
  have hnodup : ((List.finRange n).map f).Nodup :=
    List.Nodup.map hinj (List.nodup_finRange n)
  rw [clauseSet, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_finRange]

private theorem mem_completeCNF {n : Nat} (f : Fin n → Bool) :
    (List.finRange n).map (fun i => { var := i, sign := f i }) ∈ completeCNF n := by
  let w : OracleCircuit.Word := (List.range n).map fun i =>
    if h : i < n then f ⟨i, h⟩ else false
  have hw_len : w.length = n := by simp [w]
  have hw_mem : w ∈ wordsOfLen n := (mem_wordsOfLen_iff n w).mpr hw_len
  refine List.mem_map.mpr ⟨w, hw_mem, ?_⟩
  refine List.map_congr_left fun i _ => ?_
  have hw_get : OracleCircuit.lookup w i.val = f i := by
    dsimp only [OracleCircuit.lookup]
    have hi_w : i.val < w.length := by rw [hw_len]; exact i.isLt
    rw [List.getElem?_eq_getElem hi_w, Option.getD_some]
    dsimp only [w]
    rw [List.getElem_map, List.getElem_range]
    simp [i.isLt]
  rw [hw_get]

private theorem lookupUAssign_mem_list {us : List Nat} {u : Nat} (uMap : List (Nat × Bool))
    (hu : u ∈ us) :
    lookupUAssign (us.map fun w => (w, lookupUAssign uMap w)) u = lookupUAssign uMap u := by
  induction us with
  | nil => cases hu
  | cons w ws ih =>
      rcases List.mem_cons.mp hu with rfl | hws
      · simp [List.map_cons, lookupUAssign]
      · rw [List.map_cons]
        dsimp only [lookupUAssign, List.find?_cons]
        cases hbw : (w == u)
        · dsimp only
          exact ih hws
        · have heq : w = u := eq_of_beq hbw; subst heq; rfl

private theorem mem_prefix_of_quant_eq {P : Prefix} {q : Quant} {u : Nat}
    (h : quantOf P u = some q) : (q, u) ∈ P := by
  induction P with
  | nil => cases h
  | cons p ps ih =>
      rcases p with ⟨q₀, w⟩
      dsimp only [quantOf] at h
      split_ifs at h with hu
      · cases h; subst hu; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem lookupUAssign_mem_precUnivVars (P : Prefix)
    (v u : Nat) (uMap : List (Nat × Bool)) (hu : isUnivVar P u = true)
    (hlt : levelOf P u < levelOf P v) :
    lookupUAssign (annotOf P v uMap).annot u = lookupUAssign uMap u := by
  dsimp only [annotOf]
  have hu' : quantOf P u = some .univ := by simpa [isUnivVar] using hu
  have hmem_prec : u ∈ precUnivVars P v := by
    dsimp only [precUnivVars]
    rw [List.mem_map]
    refine ⟨(.univ, u), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_prefix_of_quant_eq hu'
    · simp only [decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨by simp, hlt⟩
  exact lookupUAssign_mem_list uMap hmem_prec

private theorem expandExistLits_mem_map {P : Prefix} {annVars : List AnnVar} {c : QClause}
    {uMap : List (Nat × Bool)} {B : Clause annVars.length}
    (h : expandExistLits P annVars c uMap = some B) :
    (∀ l ∈ c, ((quantOf P l.var == some .exist) = true) →
      ∃ idx : Fin annVars.length,
        annVars[idx.val]'idx.isLt = annotOf P l.var uMap ∧
        { var := idx, sign := l.sign } ∈ B) ∧
    (∀ bl ∈ B, ∃ l ∈ c, ((quantOf P l.var == some .exist) = true) ∧
      annVars[bl.var.val]'bl.var.isLt = annotOf P l.var uMap ∧ bl.sign = l.sign) := by
  induction c generalizing B with
  | nil =>
      dsimp only [expandExistLits] at h
      injection h with hB; subst hB
      exact ⟨fun _ hl => False.elim (by cases hl), fun _ hl => False.elim (by cases hl)⟩
  | cons l ls ih =>
      dsimp only [expandExistLits] at h
      split_ifs at h with hq
      · rcases hi : indexOfAnnVar? annVars (annotOf P l.var uMap) with _ | idx
        · rw [hi] at h; cases h
        · rcases hr : expandExistLits P annVars ls uMap with _ | rest
          · rw [hi, hr] at h; cases h
          · rw [hi, hr] at h
            injection h with hB; subst hB
            have hann := indexOfAnnVar?_getElem hi
            rcases ih hr with ⟨ih1, ih2⟩
            refine ⟨fun l' hl' hql' => ?_, fun bl hbl => ?_⟩
            · rcases List.mem_cons.mp hl' with rfl | hls'
              · exact ⟨idx, hann, List.mem_cons_self⟩
              · rcases ih1 l' hls' hql' with ⟨idx', h1, h2⟩
                exact ⟨idx', h1, List.mem_cons_of_mem _ h2⟩
            · rcases List.mem_cons.mp hbl with rfl | hrest
              · exact ⟨l, List.mem_cons_self, hq, hann, rfl⟩
              · rcases ih2 bl hrest with ⟨l', hl', hq', ha', hs'⟩
                exact ⟨l', List.mem_cons_of_mem _ hl', hq', ha', hs'⟩
      · rcases ih h with ⟨ih1, ih2⟩
        refine ⟨fun l' hl' hql' => ?_, fun bl hbl => ?_⟩
        · rcases List.mem_cons.mp hl' with rfl | hls'
          · exact False.elim (hq hql')
          · exact ih1 l' hls' hql'
        · rcases ih2 bl hbl with ⟨l', hl', hq', ha', hs'⟩
          exact ⟨l', List.mem_cons_of_mem _ hl', hq', ha', hs'⟩

private theorem levelOf_of_prefixVars_range_aux :
    ∀ (P : Prefix) (s len : Nat), prefixVars P = List.range' s len →
      ∀ v : Nat, s ≤ v → v < s + len → levelOf P v = v - s
  | [], _, len, h, _, hs, hlt => by
      cases len with
      | zero => omega
      | succ _ => cases h
  | (_, w) :: rest, s, len, h, v, hs, hlt => by
      cases len with
      | zero => cases h
      | succ len' =>
          simp only [prefixVars, List.map_cons, List.range'_succ, List.cons.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          dsimp only [levelOf]
          by_cases hvw : v = w
          · simp only [hvw, ↓reduceIte, Nat.sub_self]
          · simp only [hvw, ↓reduceIte]
            have ih := levelOf_of_prefixVars_range_aux rest (w + 1) len' hrest v (by omega) (by omega)
            omega

private theorem levelOf_of_prefixVars_eq_range_lb {P : Prefix} {N : Nat}
    (h : prefixVars P = List.range N) {v : Nat} (hv : v < N) : levelOf P v = v := by
  rw [List.range_eq_range'] at h
  simpa only [Nat.sub_zero] using levelOf_of_prefixVars_range_aux P 0 N h v (Nat.zero_le v) (by omega)

/-- **Linear Clause-Space Lower Bound for `∀Exp+Res` on `equalityQBF n`:**
Every blackboard expansion refutation `π : ForallExpSpaceProof (equalityQBF n)` requires
clause space at least `n + 1`. -/
theorem forallExpSpace_equalityQBF_clauseSpace_lb (n : Nat)
    (π : ForallExpSpaceProof (equalityQBF n)) :
    n + 1 ≤ π.clauseSpace := by
  cases n with
  | zero => exact π.one_le_clauseSpace
  | succ m =>
      let N := m + 1
      let P := (eqPCNF N).qprefix
      let φ : Lit π.annVars.length → Lit N := fun bl =>
        let av := π.annVars[bl.var.val]'bl.var.isLt
        if hx : av.var < N then { var := ⟨av.var, hx⟩, sign := bl.sign }
        else if ht : 2 * N ≤ av.var ∧ av.var < 3 * N then
          let i := av.var - 2 * N
          let b := lookupUAssign av.annot (N + i)
          { var := ⟨i, by omega⟩, sign := xor bl.sign b }
        else { var := ⟨0, Nat.succ_pos m⟩, sign := bl.sign }
      have hvars : prefixVars P = List.range (3 * N) := by
        have hsp := congrArg prefixVars (eqSplit N).qprefix_eq
        change prefixVars (eqPCNF N).qprefix =
          prefixVars (List.map (Quant.exist, ·) (eqSplit N).varsX ++
            List.map (Quant.univ, ·) (eqSplit N).varsU ++
            List.map (Quant.exist, ·) (eqSplit N).varsT) at hsp
        dsimp only [P]
        rw [hsp]
        dsimp only [eqSplit, prefixVars]
        rw [List.map_append, List.map_append]
        have hr1 : ((List.range N).map (Quant.exist, ·)).map Prod.snd = List.range N := by
          simp only [List.map_map, Function.comp_def]; exact List.map_id'' (fun _ => rfl) _
        have hr2 : (((List.range N).map (N + ·)).map (Quant.univ, ·)).map Prod.snd =
            (List.range N).map (N + ·) := by
          simp only [List.map_map, Function.comp_def]
        have hr3 : (((List.range N).map (2 * N + ·)).map (Quant.exist, ·)).map Prod.snd =
            (List.range N).map (2 * N + ·) := by
          simp only [List.map_map, Function.comp_def]
        rw [hr1, hr2, hr3]
        have hsh : ∀ a b : Nat, List.range a ++ (List.range b).map (a + ·) = List.range (a + b) := by
          intro a b; induction b with
          | zero => simp
          | succ k ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
                ih, Nat.add_succ, List.range_succ]
        rw [hsh N N, show N + N = 2 * N from by omega, hsh (2 * N) N, show 2 * N + N = 3 * N from by omega]
      have hφ_t : ∀ (idx : Fin π.annVars.length) (s : Bool) (i : Nat) (hi : i < N)
          (uM : List (Nat × Bool)),
          π.annVars[idx.val]'idx.isLt = annotOf P (2 * N + i) uM →
          lookupUAssign (annotOf P (2 * N + i) uM).annot (N + i) = lookupUAssign uM (N + i) →
          φ { var := idx, sign := s } =
            { var := ⟨i, hi⟩, sign := xor s (lookupUAssign uM (N + i)) } := by
        intro idx s i0 hi0 uM hav hlu0
        have hx0 : ¬((π.annVars[idx.val]'idx.isLt).var < N) := by
          rw [hav]; dsimp [annotOf]; omega
        have ht0 : 2 * N ≤ (π.annVars[idx.val]'idx.isLt).var ∧
            (π.annVars[idx.val]'idx.isLt).var < 3 * N := by
          rw [hav]; dsimp [annotOf]; omega
        have hiv : (π.annVars[idx.val]'idx.isLt).var - 2 * N = i0 := by
          rw [hav]; dsimp [annotOf]; omega
        have hba : lookupUAssign (π.annVars[idx.val]'idx.isLt).annot (N + i0) =
            lookupUAssign uM (N + i0) := by
          rw [hav]; exact hlu0
        dsimp only [φ]
        split_ifs with hx'
        · exact absurd hx' hx0
        · simp only [hiv, hba]
      have hax : ∀ A ∈ expandedCNF (eqPCNF N) π.annVars π.instantiations,
          (∃ w : Fin N, { var := w, sign := true } ∈ A.map φ ∧
            { var := w, sign := false } ∈ A.map φ) ∨
          ∃ B ∈ completeCNF N, ∀ l ∈ B, l ∈ A.map φ := by
        intro A hA
        rcases List.mem_filterMap.mp hA with ⟨⟨c, uMap⟩, _, hsome⟩
        dsimp only [expandAxiom] at hsome
        split_ifs at hsome with hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨hc_mem, huf⟩
        rcases expandExistLits_mem_map hsome with ⟨hex1, _⟩
        have hpc : c ∈ eqMatrix N := hc_mem
        dsimp only [eqMatrix] at hpc
        rcases List.mem_append.mp hpc with hpair | hgoal
        · left
          rcases List.mem_flatMap.mp hpair with ⟨i, hi_r, hi_c⟩
          have hi_lt : i < N := List.mem_range.mp hi_r
          have hqX : quantOf P i = some .exist := (sigma3_var_props (eqSplit N)).2.1 i hi_r
          have hqU : isUnivVar P (N + i) = true := by
            rw [isUnivVar, ((sigma3_var_props (eqSplit N)).2.2.1 (N + i)
              (List.mem_map.mpr ⟨i, hi_r, rfl⟩)).1]
            rfl
          have hqT : quantOf P (2 * N + i) = some .exist :=
            (sigma3_var_props (eqSplit N)).2.2.2.1 (2 * N + i)
              (List.mem_map.mpr ⟨i, hi_r, rfl⟩)
          have hltUT : levelOf P (N + i) < levelOf P (2 * N + i) := by
            rw [levelOf_of_prefixVars_eq_range_lb hvars (by omega),
              levelOf_of_prefixVars_eq_range_lb hvars (by omega)]; omega
          have hlu := lookupUAssign_mem_precUnivVars P (2 * N + i) (N + i) uMap hqU hltUT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
          rcases hi_c with rfl | rfl
          · have huf_u := (List.all_eq_true.mp huf) ⟨N + i, true⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [univLitsFalsified] at huf_u
            rw [isUnivVar] at hqU; rw [hqU] at huf_u; simp only [↓reduceIte] at huf_u
            have hb : lookupUAssign uMap (N + i) = false := by
              cases h : lookupUAssign uMap (N + i) <;> simp [h] at huf_u ⊢
            rcases hex1 ⟨i, true⟩ List.mem_cons_self (beq_iff_eq.mpr hqX) with ⟨idxX, havX, hmemX⟩
            rcases hex1 ⟨2 * N + i, false⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (beq_iff_eq.mpr hqT) with ⟨idxT, havT, hmemT⟩
            refine ⟨⟨i, hi_lt⟩, List.mem_map.mpr ⟨_, hmemX, ?_⟩, List.mem_map.mpr ⟨_, hmemT, ?_⟩⟩
            · dsimp only [φ]; simp only [havX, annotOf, hi_lt, ↓reduceDIte]
            · rw [hφ_t idxT false i hi_lt uMap havT hlu, hb]; rfl
          · have huf_u := (List.all_eq_true.mp huf) ⟨N + i, false⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [univLitsFalsified] at huf_u
            rw [isUnivVar] at hqU; rw [hqU] at huf_u; simp only [↓reduceIte] at huf_u
            have hb : lookupUAssign uMap (N + i) = true := by
              cases h : lookupUAssign uMap (N + i) <;> simp [h] at huf_u ⊢
            rcases hex1 ⟨i, false⟩ List.mem_cons_self (beq_iff_eq.mpr hqX) with ⟨idxX, havX, hmemX⟩
            rcases hex1 ⟨2 * N + i, false⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (beq_iff_eq.mpr hqT) with ⟨idxT, havT, hmemT⟩
            refine ⟨⟨i, hi_lt⟩, List.mem_map.mpr ⟨_, hmemT, ?_⟩, List.mem_map.mpr ⟨_, hmemX, ?_⟩⟩
            · rw [hφ_t idxT false i hi_lt uMap havT hlu, hb]; rfl
            · dsimp only [φ]; simp only [havX, annotOf, hi_lt, ↓reduceDIte]
        · right
          rcases List.mem_singleton.mp hgoal with rfl
          let f : Fin N → Bool := fun i => !(lookupUAssign uMap (N + i.val))
          refine ⟨_, mem_completeCNF f, fun l hl => ?_⟩
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          have hi_r : i.val ∈ List.range N := List.mem_range.mpr i.isLt
          have hqT : quantOf P (2 * N + i.val) = some .exist :=
            (sigma3_var_props (eqSplit N)).2.2.2.1 (2 * N + i.val)
              (List.mem_map.mpr ⟨i.val, hi_r, rfl⟩)
          have hqU : isUnivVar P (N + i.val) = true := by
            rw [isUnivVar, ((sigma3_var_props (eqSplit N)).2.2.1 (N + i.val)
              (List.mem_map.mpr ⟨i.val, hi_r, rfl⟩)).1]
            rfl
          have hltUT : levelOf P (N + i.val) < levelOf P (2 * N + i.val) := by
            rw [levelOf_of_prefixVars_eq_range_lb hvars (by omega),
              levelOf_of_prefixVars_eq_range_lb hvars (by omega)]; omega
          have hlu := lookupUAssign_mem_precUnivVars P (2 * N + i.val) (N + i.val)
            uMap hqU hltUT
          rcases hex1 ⟨2 * N + i.val, true⟩
            (List.mem_map.mpr ⟨i.val, hi_r, rfl⟩) (beq_iff_eq.mpr hqT) with ⟨idxT, havT, hmemT⟩
          refine List.mem_map.mpr ⟨_, hmemT, ?_⟩
          rw [hφ_t idxT true i.val i.isLt uMap havT hlu]
          dsimp only [f]
          cases lookupUAssign uMap (N + i.val) <;> rfl
      have hneg' : ∀ bl : Lit π.annVars.length,
          φ { var := bl.var, sign := !bl.sign } = { var := (φ bl).var, sign := !(φ bl).sign } := by
        intro bl
        dsimp only [φ]
        split_ifs <;> simp
      rcases propSubstSim φ hneg' hax π.configProof with ⟨π2, hcs, _, _⟩
      exact Nat.le_trans (estebanToran_minAxiomCard_clauseSpace_lb N
        (fun A hA => Nat.le_of_eq (completeCNF_card_eq N A hA).symm) π2) hcs

private theorem jmsPrefix_vars_lb : ∀ n : Nat, prefixVars (jmsPrefix n) = List.range (3 * n)
  | 0 => rfl
  | n + 1 => by
      dsimp only [jmsPrefix, prefixVars]
      rw [List.range_succ, List.flatMap_append, List.map_append]
      change prefixVars (jmsPrefix n) ++ [3 * n, 3 * n + 1, 3 * n + 2] = List.range (3 * (n + 1))
      rw [jmsPrefix_vars_lb n, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 from by omega,
        List.range_succ, List.range_succ, List.range_succ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem quantOf_jmsPrefix_lb : ∀ (n v : Nat), v < 3 * n →
    quantOf (jmsPrefix n) v = some (if v % 3 == 1 then .univ else .exist)
  | 0, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | n + 1, v, hv => by
      have hsplit : jmsPrefix (n + 1) =
          jmsPrefix n ++ [(.exist, 3 * n), (.univ, 3 * n + 1), (.exist, 3 * n + 2)] := by
        simp only [jmsPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsplit]
      by_cases hlt : v < 3 * n
      · rw [quantOf_append_left (by rw [jmsPrefix_vars_lb]; exact List.mem_range.mpr hlt)]
        exact quantOf_jmsPrefix_lb n v hlt
      · rw [quantOf_append_right (by rw [jmsPrefix_vars_lb, List.mem_range]; omega)]
        rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
        · have hm : (3 * n) % 3 = 0 := by omega
          simp only [quantOf, ↓reduceIte, hm]; rfl
        · have hm : (3 * n + 1) % 3 = 1 := by omega
          have hne : 3 * n + 1 ≠ 3 * n := by omega
          simp only [quantOf, hne, ↓reduceIte, hm]; rfl
        · have hm : (3 * n + 2) % 3 = 2 := by omega
          have hne1 : 3 * n + 2 ≠ 3 * n := by omega
          have hne2 : 3 * n + 2 ≠ 3 * n + 1 := by omega
          simp only [quantOf, hne1, hne2, ↓reduceIte, hm]; rfl

/-- **Linear Clause-Space Lower Bound for `∀Exp+Res` on `completionQBF n`:**
Every blackboard expansion refutation `π : ForallExpSpaceProof (completionQBF n)` requires
clause space at least `n + 1`. -/
theorem forallExpSpace_completionQBF_clauseSpace_lb (n : Nat)
    (π : ForallExpSpaceProof (completionQBF n)) :
    n + 1 ≤ π.clauseSpace := by
  cases n with
  | zero => exact π.one_le_clauseSpace
  | succ m =>
      let N := m + 1
      let P := (jmsPCNF N).qprefix
      let φ : Lit π.annVars.length → Lit N := fun bl =>
        let av := π.annVars[bl.var.val]'bl.var.isLt
        if hlt : av.var < 3 * N then
          let i := av.var / 3
          if av.var % 3 == 0 then { var := ⟨i, by omega⟩, sign := bl.sign }
          else if av.var % 3 == 2 then
            { var := ⟨i, by omega⟩, sign := xor bl.sign (lookupUAssign av.annot (3 * i + 1)) }
          else { var := ⟨0, Nat.succ_pos m⟩, sign := bl.sign }
        else { var := ⟨0, Nat.succ_pos m⟩, sign := bl.sign }
      have hvars : prefixVars P = List.range (3 * N) := jmsPrefix_vars_lb N
      have hφ_x : ∀ (idx : Fin π.annVars.length) (s : Bool) (i : Nat) (hi : i < N)
          (uM : List (Nat × Bool)),
          π.annVars[idx.val]'idx.isLt = annotOf P (3 * i) uM →
          φ { var := idx, sign := s } = { var := ⟨i, hi⟩, sign := s } := by
        intro idx s i0 hi0 uM hav
        have hlt0 : (π.annVars[idx.val]'idx.isLt).var < 3 * N := by
          rw [hav]; dsimp [annotOf]; omega
        have hdiv : (π.annVars[idx.val]'idx.isLt).var / 3 = i0 := by
          rw [hav]; dsimp [annotOf]; omega
        have hm0 : ((π.annVars[idx.val]'idx.isLt).var % 3 == 0) = true := by
          rw [hav]; dsimp [annotOf]; rw [show (3 * i0) % 3 = 0 from by omega]; rfl
        simp only [φ, hlt0, ↓reduceDIte, hm0, ↓reduceIte, hdiv]
      have hφ_t : ∀ (idx : Fin π.annVars.length) (s : Bool) (i : Nat) (hi : i < N)
          (uM : List (Nat × Bool)),
          π.annVars[idx.val]'idx.isLt = annotOf P (3 * i + 2) uM →
          lookupUAssign (annotOf P (3 * i + 2) uM).annot (3 * i + 1) =
            lookupUAssign uM (3 * i + 1) →
          φ { var := idx, sign := s } =
            { var := ⟨i, hi⟩, sign := xor s (lookupUAssign uM (3 * i + 1)) } := by
        intro idx s i0 hi0 uM hav hlu0
        have hlt0 : (π.annVars[idx.val]'idx.isLt).var < 3 * N := by
          rw [hav]; dsimp [annotOf]; omega
        have hdiv : (π.annVars[idx.val]'idx.isLt).var / 3 = i0 := by
          rw [hav]; dsimp [annotOf]; omega
        have hm0 : ((π.annVars[idx.val]'idx.isLt).var % 3 == 0) = false := by
          rw [hav]; dsimp [annotOf]; rw [show (3 * i0 + 2) % 3 = 2 from by omega]; rfl
        have hm2 : ((π.annVars[idx.val]'idx.isLt).var % 3 == 2) = true := by
          rw [hav]; dsimp [annotOf]; rw [show (3 * i0 + 2) % 3 = 2 from by omega]; rfl
        have hba : lookupUAssign (π.annVars[idx.val]'idx.isLt).annot (3 * i0 + 1) =
            lookupUAssign uM (3 * i0 + 1) := by
          rw [hav]; exact hlu0
        simp only [φ, hlt0, ↓reduceDIte, hm0, hm2, Bool.false_eq_true, ↓reduceIte, hdiv, hba]
      have hax : ∀ A ∈ expandedCNF (jmsPCNF N) π.annVars π.instantiations,
          (∃ w : Fin N, { var := w, sign := true } ∈ A.map φ ∧
            { var := w, sign := false } ∈ A.map φ) ∨
          ∃ B ∈ completeCNF N, ∀ l ∈ B, l ∈ A.map φ := by
        intro A hA
        rcases List.mem_filterMap.mp hA with ⟨⟨c, uMap⟩, _, hsome⟩
        dsimp only [expandAxiom] at hsome
        split_ifs at hsome with hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨hc_mem, huf⟩
        rcases expandExistLits_mem_map hsome with ⟨hex1, _⟩
        have hpc : c ∈ jmsMatrix N := hc_mem
        dsimp only [jmsMatrix] at hpc
        rcases List.mem_append.mp hpc with hpair | hgoal
        · left
          rcases List.mem_flatMap.mp hpair with ⟨i, hi_r, hi_c⟩
          have hi_lt : i < N := List.mem_range.mp hi_r
          have hP_eq : P = jmsPrefix N := rfl
          have hqX : quantOf P (3 * i) = some .exist := by
            rw [hP_eq, quantOf_jmsPrefix_lb N (3 * i) (by omega)]
            simp [show (3 * i) % 3 = 0 from by omega]
          have hqU : isUnivVar P (3 * i + 1) = true := by
            rw [isUnivVar, hP_eq, quantOf_jmsPrefix_lb N (3 * i + 1) (by omega)]
            simp [show (3 * i + 1) % 3 = 1 from by omega]
          have hqT : quantOf P (3 * i + 2) = some .exist := by
            rw [hP_eq, quantOf_jmsPrefix_lb N (3 * i + 2) (by omega)]
            simp [show (3 * i + 2) % 3 = 2 from by omega]
          have hltUT : levelOf P (3 * i + 1) < levelOf P (3 * i + 2) := by
            rw [levelOf_of_prefixVars_eq_range_lb hvars (by omega),
              levelOf_of_prefixVars_eq_range_lb hvars (by omega)]; omega
          have hlu := lookupUAssign_mem_precUnivVars P (3 * i + 2) (3 * i + 1) uMap hqU hltUT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
          rcases hi_c with rfl | rfl
          · have huf_u := (List.all_eq_true.mp huf) ⟨3 * i + 1, true⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [univLitsFalsified] at huf_u
            rw [isUnivVar] at hqU; rw [hqU] at huf_u; simp only [↓reduceIte] at huf_u
            have hb : lookupUAssign uMap (3 * i + 1) = false := by
              cases h : lookupUAssign uMap (3 * i + 1) <;> simp [h] at huf_u ⊢
            rcases hex1 ⟨3 * i, true⟩ List.mem_cons_self (beq_iff_eq.mpr hqX) with
              ⟨idxX, havX, hmemX⟩
            rcases hex1 ⟨3 * i + 2, false⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (beq_iff_eq.mpr hqT) with ⟨idxT, havT, hmemT⟩
            refine ⟨⟨i, hi_lt⟩, List.mem_map.mpr ⟨_, hmemX, ?_⟩, List.mem_map.mpr ⟨_, hmemT, ?_⟩⟩
            · exact hφ_x idxX true i hi_lt uMap havX
            · rw [hφ_t idxT false i hi_lt uMap havT hlu, hb]; rfl
          · have huf_u := (List.all_eq_true.mp huf) ⟨3 * i + 1, false⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [univLitsFalsified] at huf_u
            rw [isUnivVar] at hqU; rw [hqU] at huf_u; simp only [↓reduceIte] at huf_u
            have hb : lookupUAssign uMap (3 * i + 1) = true := by
              cases h : lookupUAssign uMap (3 * i + 1) <;> simp [h] at huf_u ⊢
            rcases hex1 ⟨3 * i, false⟩ List.mem_cons_self (beq_iff_eq.mpr hqX) with
              ⟨idxX, havX, hmemX⟩
            rcases hex1 ⟨3 * i + 2, false⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (beq_iff_eq.mpr hqT) with ⟨idxT, havT, hmemT⟩
            refine ⟨⟨i, hi_lt⟩, List.mem_map.mpr ⟨_, hmemT, ?_⟩, List.mem_map.mpr ⟨_, hmemX, ?_⟩⟩
            · rw [hφ_t idxT false i hi_lt uMap havT hlu, hb]; rfl
            · exact hφ_x idxX false i hi_lt uMap havX
        · right
          rcases List.mem_singleton.mp hgoal with rfl
          let f : Fin N → Bool := fun i => !(lookupUAssign uMap (3 * i.val + 1))
          refine ⟨_, mem_completeCNF f, fun l hl => ?_⟩
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          have hi_r : i.val ∈ List.range N := List.mem_range.mpr i.isLt
          have hP_eq : P = jmsPrefix N := rfl
          have hqT : quantOf P (3 * i.val + 2) = some .exist := by
            rw [hP_eq, quantOf_jmsPrefix_lb N (3 * i.val + 2) (by omega)]
            simp [show (3 * i.val + 2) % 3 = 2 from by omega]
          have hqU : isUnivVar P (3 * i.val + 1) = true := by
            rw [isUnivVar, hP_eq, quantOf_jmsPrefix_lb N (3 * i.val + 1) (by omega)]
            simp [show (3 * i.val + 1) % 3 = 1 from by omega]
          have hltUT : levelOf P (3 * i.val + 1) < levelOf P (3 * i.val + 2) := by
            rw [levelOf_of_prefixVars_eq_range_lb hvars (by omega),
              levelOf_of_prefixVars_eq_range_lb hvars (by omega)]; omega
          have hlu := lookupUAssign_mem_precUnivVars P (3 * i.val + 2) (3 * i.val + 1)
            uMap hqU hltUT
          rcases hex1 ⟨3 * i.val + 2, true⟩
            (List.mem_map.mpr ⟨i.val, hi_r, rfl⟩) (beq_iff_eq.mpr hqT) with ⟨idxT, havT, hmemT⟩
          refine List.mem_map.mpr ⟨_, hmemT, ?_⟩
          rw [hφ_t idxT true i.val i.isLt uMap havT hlu]
          dsimp only [f]
          cases lookupUAssign uMap (3 * i.val + 1) <;> rfl
      have hneg' : ∀ bl : Lit π.annVars.length,
          φ { var := bl.var, sign := !bl.sign } = { var := (φ bl).var, sign := !(φ bl).sign } := by
        intro bl
        dsimp only [φ]
        split_ifs <;> simp
      rcases propSubstSim φ hneg' hax π.configProof with ⟨π2, hcs, _, _⟩
      exact Nat.le_trans (estebanToran_minAxiomCard_clauseSpace_lb N
        (fun A hA => Nat.le_of_eq (completeCNF_card_eq N A hA).symm) π2) hcs

/-! ## Section 2: Essential-Clause, Parity-Inversion, & Exponential Length Lower Bounds -/

/-- If a constant existential witness `w` satisfies every clause in `matrix` on its existential
variables bound in `P`, then `evalPrefixAux P matrix a = true`. -/
theorem evalPrefixAux_eq_true_of_const_exist (matrix : List QClause) (witness : QAssign) :
    ∀ (P : Prefix) (a : QAssign),
      (prefixVars P).Nodup →
      (∀ c ∈ matrix, ∃ l ∈ c,
        (l.var ∈ prefixVars P ∧ isExistVar P l.var = true ∧ witness l.var = l.sign) ∨
        (l.var ∉ prefixVars P ∧ a l.var = l.sign)) →
      evalPrefixAux P matrix a = true
  | [], a, _, h => by
      rw [evalPrefixAux, evalMatrix_eq_true_iff]
      intro c hc
      rcases h c hc with ⟨l, hl, ⟨hm, _⟩ | ⟨_, ha⟩⟩
      · cases hm
      · exact (QClause.eval_eq_true_iff c a).mpr ⟨l, hl, beq_iff_eq.mpr ha⟩
  | (q, v) :: rest, a, hnd, h => by
      have hv_nin : v ∉ prefixVars rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : (prefixVars rest).Nodup := (List.nodup_cons.mp hnd).2
      cases q with
      | exist =>
          dsimp only [evalPrefixAux]
          have hsub : ∀ c ∈ matrix, ∃ l ∈ c,
              (l.var ∈ prefixVars rest ∧ isExistVar rest l.var = true ∧ witness l.var = l.sign) ∨
              (l.var ∉ prefixVars rest ∧ updateAssign a v (witness v) l.var = l.sign) := by
            intro c hc
            rcases h c hc with ⟨l, hl, ⟨hm, hq, hw⟩ | ⟨hnin, ha⟩⟩
            · by_cases hlv : l.var = v
              · refine ⟨l, hl, Or.inr ⟨hlv ▸ hv_nin, ?_⟩⟩
                rw [hlv, updateAssign_self]; subst hlv; exact hw
              · have hm' : l.var ∈ prefixVars rest := by
                  rcases List.mem_cons.mp hm with h1 | h2
                  · exact False.elim (hlv h1)
                  · exact h2
                have hq' : isExistVar rest l.var = true := by
                  simpa [isExistVar, quantOf, hlv] using hq
                exact ⟨l, hl, Or.inl ⟨hm', hq', hw⟩⟩
            · have hlv : l.var ≠ v := fun he => hnin (he ▸ List.mem_cons_self)
              refine ⟨l, hl, Or.inr ⟨fun hm => hnin (List.mem_cons_of_mem _ hm), ?_⟩⟩
              rw [updateAssign_ne _ hlv]; exact ha
          have ih := evalPrefixAux_eq_true_of_const_exist matrix witness rest
            (updateAssign a v (witness v)) hnd_rest hsub
          cases hwb : witness v
          · rw [hwb] at ih; simp [ih]
          · rw [hwb] at ih; simp [ih]
      | univ =>
          dsimp only [evalPrefixAux]
          have hbr : ∀ b : Bool,
              evalPrefixAux rest matrix (updateAssign a v b) = true := by
            intro b
            apply evalPrefixAux_eq_true_of_const_exist matrix witness rest (updateAssign a v b) hnd_rest
            intro c hc
            rcases h c hc with ⟨l, hl, ⟨hm, hq, hw⟩ | ⟨hnin, ha⟩⟩
            · have hlv : l.var ≠ v := by
                intro he; subst he
                simp [isExistVar, quantOf] at hq
              have hm' : l.var ∈ prefixVars rest := by
                rcases List.mem_cons.mp hm with h1 | h2
                · exact False.elim (hlv h1)
                · exact h2
              have hq' : isExistVar rest l.var = true := by
                simpa [isExistVar, quantOf, hlv] using hq
              exact ⟨l, hl, Or.inl ⟨hm', hq', hw⟩⟩
            · have hlv : l.var ≠ v := fun he => hnin (he ▸ List.mem_cons_self)
              refine ⟨l, hl, Or.inr ⟨fun hm => hnin (List.mem_cons_of_mem _ hm), ?_⟩⟩
              rw [updateAssign_ne _ hlv]; exact ha
          rw [hbr false, hbr true]; rfl

/-- Drop all occurrences of clause `c` from `Φ.matrix`. -/
def dropClausePCNF (Φ : PCNF) (c : QClause) : PCNF where
  qprefix := Φ.qprefix
  matrix := Φ.matrix.filter (· != c)
  wf_prefix := Φ.wf_prefix
  wf_matrix := fun c' hc' => Φ.wf_matrix c' (List.mem_of_mem_filter hc')

private theorem foldl_max_le_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat) {x : α}, x ∈ xs → f x ≤ xs.foldl (fun a y => max a (f y)) acc
  | [], _, _, hx => False.elim (by cases hx)
  | y :: ys, acc, x, hx => by
      have hmono : ∀ (zs : List α) (a₁ a₂ : Nat), a₁ ≤ a₂ →
          zs.foldl (fun a z => max a (f z)) a₁ ≤ zs.foldl (fun a z => max a (f z)) a₂ := by
        intro zs; induction zs with
        | nil => intro _ _ h; exact h
        | cons z zs ihz =>
            intro a₁ a₂ h
            exact ihz _ _ (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
      have hstart : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun acc z => max acc (f z)) a := by
        intro zs; induction zs with
        | nil => intro _; exact Nat.le_refl _
        | cons z zs ihz =>
            intro a
            exact Nat.le_trans (Nat.le_max_left a (f z)) (ihz _)
      rcases List.mem_cons.mp hx with rfl | hx_ys
      · dsimp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_right acc (f x)) (hstart ys _)
      · dsimp only [List.foldl_cons]
        exact foldl_max_le_mem f ys (max acc (f y)) hx_ys

private theorem mem_trace_download_q {c : QClause}
    (ss : List QResSpaceStep) (cfg : List QClause)
    (hmem : QResSpaceStep.download c ∈ ss) :
    ∃ cfg' ∈ qResSpaceTrace cfg ss, c ∈ cfg' := by
  induction ss generalizing cfg with
  | nil => cases hmem
  | cons s ss ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · refine ⟨cfg ++ [c], List.mem_cons_of_mem _ ?_, List.mem_append_right _ List.mem_cons_self⟩
        cases ss <;> exact List.mem_cons_self
      · rcases ih (s.next cfg) hrest with ⟨cfg', hcfg', hc⟩
        exact ⟨cfg', List.mem_cons_of_mem _ hcfg', hc⟩

private theorem mem_trace_download_ld {c : QClause}
    (ss : List LDQResSpaceStep) (cfg : List LDClause)
    (hmem : LDQResSpaceStep.download c ∈ ss) :
    ∃ cfg' ∈ ldResSpaceTrace cfg ss, normLDClause (ldClauseFromQClause c) ∈ cfg' := by
  induction ss generalizing cfg with
  | nil => cases hmem
  | cons s ss ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · refine ⟨cfg ++ [normLDClause (ldClauseFromQClause c)], List.mem_cons_of_mem _ ?_,
          List.mem_append_right _ List.mem_cons_self⟩
        cases ss <;> exact List.mem_cons_self
      · rcases ih (s.next cfg) hrest with ⟨cfg', hcfg', hc⟩
        exact ⟨cfg', List.mem_cons_of_mem _ hcfg', hc⟩

private theorem mem_normLDClause_var_exists (xs : LDClause) :
    ∀ acc : LDClause, (∀ a ∈ acc, ∃ x ∈ xs.foldl mergeLitInto acc, x.var = a.var) ∧
      (∀ l ∈ xs, ∃ x ∈ xs.foldl mergeLitInto acc, x.var = l.var) := by
  have hstep : ∀ (hd : LDLit) (acc : LDClause),
      (∀ a ∈ acc, ∃ x ∈ mergeLitInto acc hd, x.var = a.var) ∧
      (∃ x ∈ mergeLitInto acc hd, x.var = hd.var) := by
    intro hd acc
    induction acc with
    | nil =>
        exact ⟨fun _ h => False.elim (by cases h), ⟨hd, List.mem_singleton.mpr rfl, rfl⟩⟩
    | cons a as ih =>
        dsimp only [mergeLitInto]
        by_cases heq : a.var = hd.var
        · have hb : (a.var == hd.var) = true := beq_iff_eq.mpr heq
          simp only [hb, ↓reduceIte]
          refine ⟨fun b hb => ?_, ⟨⟨a.var, mergeLDPol a.pol hd.pol⟩, List.mem_cons_self, heq⟩⟩
          rcases List.mem_cons.mp hb with rfl | hbs
          · exact ⟨⟨b.var, mergeLDPol b.pol hd.pol⟩, List.mem_cons_self, rfl⟩
          · exact ⟨b, List.mem_cons_of_mem _ hbs, rfl⟩
        · have hb : (a.var == hd.var) = false := beq_false_of_ne heq
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun b hb => ?_, ?_⟩
          · rcases List.mem_cons.mp hb with rfl | hbs
            · exact ⟨b, List.mem_cons_self, rfl⟩
            · rcases ih.1 b hbs with ⟨x, hx, hxv⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩
          · rcases ih.2 with ⟨x, hx, hxv⟩
            exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩
  induction xs with
  | nil =>
      intro acc
      exact ⟨fun a ha => ⟨a, ha, rfl⟩, fun _ hl => by cases hl⟩
  | cons hd tl ih =>
      intro acc
      rcases ih (mergeLitInto acc hd) with ⟨ih1, ih2⟩
      refine ⟨fun a ha => ?_, fun l hl => ?_⟩
      · rcases (hstep hd acc).1 a ha with ⟨x, hx, hxv⟩
        rcases ih1 x hx with ⟨y, hy, hyv⟩
        exact ⟨y, hy, hyv.trans hxv⟩
      · rcases List.mem_cons.mp hl with rfl | htl
        · rcases (hstep l acc).2 with ⟨x, hx, hxv⟩
          rcases ih1 x hx with ⟨y, hy, hyv⟩
          exact ⟨y, hy, hyv.trans hxv⟩
        · exact ih2 l htl

private theorem qCfgTotalSpace_ge_card {cfg : List QClause} {c : QClause} (hc : c ∈ cfg) :
    (qClauseSet c).card ≤ qCfgTotalSpace cfg := by
  dsimp only [qCfgTotalSpace]
  have hs : qClauseSet c ∈ (cfg.map qClauseSet).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs

private theorem qCfgVarSpace_ge_card {cfg : List QClause} {c : QClause} (hc : c ∈ cfg) :
    (c.map QLit.var).toFinset.card ≤ qCfgVarSpace cfg := by
  dsimp only [qCfgVarSpace]
  refine Finset.card_le_card fun v hv => ?_
  rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨l, hl, rfl⟩
  exact (mem_qCfgVarSet_iff).mpr ⟨c, hc, l, hl, rfl⟩

private theorem qResSpaceValid_dropClause {allow : Bool} {Φ : PCNF} {c : QClause}
    {ss : List QResSpaceStep} (hnd : QResSpaceStep.download c ∉ ss) :
    ∀ cfg, qResSpaceValid allow Φ cfg ss = true →
      qResSpaceValid allow (dropClausePCNF Φ c) cfg ss = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro cfg hv
      simp only [qResSpaceValid, Bool.and_eq_true] at hv ⊢
      have hne : s ≠ .download c := fun h => hnd (h ▸ List.mem_cons_self)
      have hss : QResSpaceStep.download c ∉ ss := fun h => hnd (List.mem_cons_of_mem _ h)
      refine ⟨?_, ih hss (s.next cfg) hv.2⟩
      cases s with
      | download c' =>
          simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
          refine ⟨List.mem_filter.mpr ⟨hv.1.1, ?_⟩, hv.1.2⟩
          exact bne_iff_ne.mpr fun heq => hne (by rw [heq])
      | univRed u idx => exact hv.1
      | resolve piv iL iR => exact hv.1
      | erase keep => exact hv.1

private theorem ldResSpaceValid_dropClause {Φ : PCNF} {c : QClause}
    {ss : List LDQResSpaceStep} (hnd : LDQResSpaceStep.download c ∉ ss) :
    ∀ cfg, ldResSpaceValid Φ cfg ss = true →
      ldResSpaceValid (dropClausePCNF Φ c) cfg ss = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro cfg hv
      simp only [ldResSpaceValid, Bool.and_eq_true] at hv ⊢
      have hne : s ≠ .download c := fun h => hnd (h ▸ List.mem_cons_self)
      have hss : LDQResSpaceStep.download c ∉ ss := fun h => hnd (List.mem_cons_of_mem _ h)
      refine ⟨?_, ih hss (s.next cfg) hv.2⟩
      cases s with
      | download c' =>
          simp only [LDQResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
          refine ⟨List.mem_filter.mpr ⟨hv.1.1, ?_⟩, hv.1.2⟩
          exact bne_iff_ne.mpr fun heq => hne (by rw [heq])
      | univRed u idx => exact hv.1
      | ldResolve piv iL iR => exact hv.1
      | erase keep => exact hv.1

/-- **Essential-Clause Blackboard Total-Space Lower Bound (`Q-Res`, `QU-Res`, `LD-Q-Res`):**
If dropping `c` from `Φ.matrix` turns `Φ` true (`evalPCNF (dropClausePCNF Φ c) = true`),
then every `QResSpaceProof Φ` and `QUResSpaceProof Φ` satisfies `(qClauseSet c).card ≤ totalSpace`,
`(c.map QLit.var).toFinset.card ≤ varSpace`, and `qClauseWidth c ≤ maxWidth`, while every
`LDQResSpaceProof Φ` satisfies `(c.map QLit.var).toFinset.card ≤ totalSpace`. -/
theorem essential_clause_totalSpace_lb {Φ : PCNF} {c : QClause}
    (htrue : evalPCNF (dropClausePCNF Φ c) = true) :
    (∀ π : QResSpaceProof Φ,
      (qClauseSet c).card ≤ π.totalSpace ∧
      (c.map QLit.var).toFinset.card ≤ π.varSpace ∧
      qClauseWidth c ≤ π.maxWidth) ∧
    (∀ π : QUResSpaceProof Φ,
      (qClauseSet c).card ≤ π.totalSpace ∧
      (c.map QLit.var).toFinset.card ≤ π.varSpace ∧
      qClauseWidth c ≤ π.maxWidth) ∧
    (∀ π : LDQResSpaceProof Φ,
      (c.map QLit.var).toFinset.card ≤ π.totalSpace) := by
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_⟩
  · have hdl : QResSpaceStep.download c ∈ π.steps := by
      by_contra hnin
      let π' : QResSpaceProof (dropClausePCNF Φ c) :=
        ⟨π.steps, qResSpaceValid_dropClause hnin [] π.valid, π.derives_nil⟩
      have hfl := qResSpace_sound π'
      rw [htrue] at hfl; cases hfl
    rcases mem_trace_download_q π.steps [] hdl with ⟨cfg', htr, hc⟩
    refine ⟨Nat.le_trans (qCfgTotalSpace_ge_card hc) (qCfgTotalSpace_le_qResSpace_totalSpace π htr),
      Nat.le_trans (qCfgVarSpace_ge_card hc) (foldl_max_le_mem qCfgVarSpace _ 0 htr),
      Nat.le_trans (qClauseWidth_le_qCfgMaxWidth hc) (foldl_max_le_mem qCfgMaxWidth _ 0 htr)⟩
  · have hdl : QResSpaceStep.download c ∈ π.steps := by
      by_contra hnin
      let π' : QUResSpaceProof (dropClausePCNF Φ c) :=
        ⟨π.steps, qResSpaceValid_dropClause hnin [] π.valid, π.derives_nil⟩
      have hfl := quResSpace_sound π'
      rw [htrue] at hfl; cases hfl
    rcases mem_trace_download_q π.steps [] hdl with ⟨cfg', htr, hc⟩
    refine ⟨Nat.le_trans (qCfgTotalSpace_ge_card hc) (qCfgTotalSpace_le_quResSpace_totalSpace π htr),
      Nat.le_trans (qCfgVarSpace_ge_card hc) (foldl_max_le_mem qCfgVarSpace _ 0 htr),
      Nat.le_trans (qClauseWidth_le_qCfgMaxWidth hc) (foldl_max_le_mem qCfgMaxWidth _ 0 htr)⟩
  · have hdl : LDQResSpaceStep.download c ∈ π.steps := by
      by_contra hnin
      let π' : LDQResSpaceProof (dropClausePCNF Φ c) :=
        ⟨π.steps, ldResSpaceValid_dropClause hnin [] π.valid, π.derives_nil⟩
      have hfl := ldQResSpace_sound π'
      rw [htrue] at hfl; cases hfl
    rcases mem_trace_download_ld π.steps [] hdl with ⟨cfg', htr, hc⟩
    let c' := normLDClause (ldClauseFromQClause c)
    have hsub : (c.map QLit.var).toFinset ⊆ (ldClauseSet c').image LDLit.var := by
      intro v hv
      rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨l, hl, rfl⟩
      rcases (mem_normLDClause_var_exists (ldClauseFromQClause c) []).2
        (ldLitFromQLit l) (List.mem_map.mpr ⟨l, hl, rfl⟩) with ⟨x, hx, hxv⟩
      exact Finset.mem_image.mpr ⟨x, mem_ldClauseSet.mpr hx, hxv⟩
    have hcard : (c.map QLit.var).toFinset.card ≤ (ldClauseSet c').card :=
      Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have htot : (ldClauseSet c').card ≤ ldCfgTotalSpace cfg' := by
      dsimp only [ldCfgTotalSpace]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c', hc, rfl⟩))
    exact Nat.le_trans hcard (Nat.le_trans htot (ldCfgTotalSpace_le_ldResSpace_totalSpace π htr))

private theorem eqPCNF_drop_goal_true (n : Nat) :
    evalPCNF (dropClausePCNF (equalityQBF n) ((List.range n).map fun i => ⟨2 * n + i, true⟩)) = true := by
  dsimp only [evalPCNF, dropClausePCNF]
  apply evalPrefixAux_eq_true_of_const_exist _ (fun _ => false) _ _ (equalityQBF n).wf_prefix
  intro c hc
  rcases List.mem_filter.mp hc with ⟨hc_m, hne⟩
  change c ∈ eqMatrix n at hc_m
  dsimp only [eqMatrix] at hc_m
  rcases List.mem_append.mp hc_m with hpair | hgoal
  · rcases List.mem_flatMap.mp hpair with ⟨i, hi_r, hi_c⟩
    have hqT : quantOf (eqPCNF n).qprefix (2 * n + i) = some .exist :=
      (sigma3_var_props (eqSplit n)).2.2.2.1 (2 * n + i) (List.mem_map.mpr ⟨i, hi_r, rfl⟩)
    have hmT : 2 * n + i ∈ prefixVars (eqPCNF n).qprefix := by
      have hqp := congrArg prefixVars (eqSplit n).qprefix_eq
      change prefixVars (eqPCNF n).qprefix = _ at hqp
      rw [hqp]
      simp only [prefixVars, List.map_append, List.map_map, eqSplit]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hi_r, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
    rcases hi_c with rfl | rfl
    · refine ⟨⟨2 * n + i, false⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Or.inl ⟨hmT, by simp [isExistVar, hqT], rfl⟩⟩
    · refine ⟨⟨2 * n + i, false⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Or.inl ⟨hmT, by simp [isExistVar, hqT], rfl⟩⟩
  · rw [List.mem_singleton.mp hgoal, bne_self_eq_false] at hne; cases hne

/-- **Total-Space & Exponential Length Lower Bounds on `equalityQBF n`:**
For every `n : Nat`, `equalityQBF n` forces linear total literal space (`n ≤ totalSpace`,
`n ≤ varSpace`) in `Q-Res`, `QU-Res`, `LD-Q-Res`, and `∀Exp+Res` (`n + 1 ≤ clauseSpace`),
as well as exponential proof length `2 ^ n ≤ π.length` in `Q-Res` and `∀Exp+Res` (plus `n ≤ 2 ^ n`
length lower bound via `forallExpRes_eq_exp_lower_bound`). -/
theorem equalityQBF_totalSpace_lb (n : Nat) :
    (∀ π : QResSpaceProof (equalityQBF n),
      n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
    (∀ π : QUResSpaceProof (equalityQBF n), n ≤ π.totalSpace ∧ n ≤ π.varSpace) ∧
    (∀ π : LDQResSpaceProof (equalityQBF n), n ≤ π.totalSpace) ∧
    (∀ π : ForallExpSpaceProof (equalityQBF n),
      n + 1 ≤ π.clauseSpace ∧ 2 ^ n ≤ π.length + 1) := by
  let goalC : QClause := (List.range n).map fun i => ⟨2 * n + i, true⟩
  have hvar_card : (goalC.map QLit.var).toFinset.card = n := by
    have hinj : Function.Injective (fun i : Nat => 2 * n + i) := fun a b h => by
      dsimp only at h; omega
    have hnd : (goalC.map QLit.var).Nodup := by
      dsimp only [goalC]
      rw [List.map_map]
      exact List.Nodup.map hinj List.nodup_range
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  have hlit_card : (qClauseSet goalC).card = n := by
    have hle := hvar_card
    have hsub : (goalC.map QLit.var).toFinset = (qClauseSet goalC).image QLit.var := by
      ext v; simp [qClauseSet]
    have hc1 : (goalC.map QLit.var).toFinset.card ≤ (qClauseSet goalC).card := by
      rw [hsub]; exact Finset.card_image_le
    have hc2 : (qClauseSet goalC).card ≤ goalC.length := List.toFinset_card_le _
    have hgl : goalC.length = n := by simp [goalC]
    omega
  have hess := essential_clause_totalSpace_lb (eqPCNF_drop_goal_true n)
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_, fun π => ?_⟩
  · have h := hess.1 π
    have hsz := (equalityQBF_exp_lb_qRes_quRes_expRes n).1 π.toQRes
    exact ⟨Nat.le_trans (Nat.le_of_eq hlit_card.symm) h.1,
      Nat.le_trans (Nat.le_of_eq hvar_card.symm) h.2.1,
      Nat.le_trans hsz (qResSpace_to_qRes_size_le π)⟩
  · have h := hess.2.1 π
    exact ⟨Nat.le_trans (Nat.le_of_eq hlit_card.symm) h.1,
      Nat.le_trans (Nat.le_of_eq hvar_card.symm) h.2.1⟩
  · exact Nat.le_trans (Nat.le_of_eq hvar_card.symm) (hess.2.2 π)
  · have hsz := equalityQBF_exp_lb_qRes_quRes_expRes n |>.2.2.1 π.toForallExpRes
    exact ⟨forallExpSpace_equalityQBF_clauseSpace_lb n π,
      Nat.le_trans hsz (forallExpSpace_to_forallExpRes_spec π)⟩

private theorem jmsPCNF_drop_goal_true (n : Nat) :
    evalPCNF (dropClausePCNF (completionQBF n) ((List.range n).map fun i => ⟨3 * i + 2, true⟩)) = true := by
  dsimp only [evalPCNF, dropClausePCNF]
  apply evalPrefixAux_eq_true_of_const_exist _ (fun _ => false) _ _ (completionQBF n).wf_prefix
  intro c hc
  rcases List.mem_filter.mp hc with ⟨hc_m, hne⟩
  change c ∈ jmsMatrix n at hc_m
  dsimp only [jmsMatrix] at hc_m
  rcases List.mem_append.mp hc_m with hpair | hgoal
  · rcases List.mem_flatMap.mp hpair with ⟨i, hi_r, hi_c⟩
    have hi_lt := List.mem_range.mp hi_r
    have hqT : quantOf (jmsPCNF n).qprefix (3 * i + 2) = some .exist := by
      simpa [jmsPCNF, show (3 * i + 2) % 3 = 2 from by omega] using
        quantOf_jmsPrefix_lb n (3 * i + 2) (by omega)
    have hmT : 3 * i + 2 ∈ prefixVars (jmsPCNF n).qprefix := by
      change 3 * i + 2 ∈ prefixVars (jmsPrefix n)
      rw [jmsPrefix_vars_lb, List.mem_range]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
    rcases hi_c with rfl | rfl
    · refine ⟨⟨3 * i + 2, false⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Or.inl ⟨hmT, by simp [isExistVar, hqT], rfl⟩⟩
    · refine ⟨⟨3 * i + 2, false⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Or.inl ⟨hmT, by simp [isExistVar, hqT], rfl⟩⟩
  · rw [List.mem_singleton.mp hgoal, bne_self_eq_false] at hne; cases hne

/-- **Total-Space & Exponential Length Lower Bounds on `completionQBF n` (`JMS_n`):**
Every `QResSpaceProof`, `QUResSpaceProof`, and `LDQResSpaceProof` of `completionQBF n` requires
`n ≤ totalSpace` (and `n ≤ varSpace` for `Q-Res`/`QU-Res`), while every `ForallExpSpaceProof`
requires `n + 1 ≤ π.clauseSpace` and exponential length `2 ^ n ≤ π.length + 1`. -/
theorem completionQBF_totalSpace_lb (n : Nat) :
    (∀ π : QResSpaceProof (completionQBF n), n ≤ π.totalSpace ∧ n ≤ π.varSpace) ∧
    (∀ π : QUResSpaceProof (completionQBF n), n ≤ π.totalSpace ∧ n ≤ π.varSpace) ∧
    (∀ π : LDQResSpaceProof (completionQBF n), n ≤ π.totalSpace) ∧
    (∀ π : ForallExpSpaceProof (completionQBF n),
      n + 1 ≤ π.clauseSpace ∧ 2 ^ n ≤ π.length + 1) := by
  let goalC : QClause := (List.range n).map fun i => ⟨3 * i + 2, true⟩
  have hvar_card : (goalC.map QLit.var).toFinset.card = n := by
    have hinj : Function.Injective (fun i : Nat => 3 * i + 2) := fun a b h => by
      dsimp only at h; omega
    have hnd : (goalC.map QLit.var).Nodup := by
      dsimp only [goalC]
      rw [List.map_map]
      exact List.Nodup.map hinj List.nodup_range
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  have hlit_card : (qClauseSet goalC).card = n := by
    have hsub : (goalC.map QLit.var).toFinset = (qClauseSet goalC).image QLit.var := by
      ext v; simp [qClauseSet]
    have hc1 : (goalC.map QLit.var).toFinset.card ≤ (qClauseSet goalC).card := by
      rw [hsub]; exact Finset.card_image_le
    have hc2 : (qClauseSet goalC).card ≤ goalC.length := List.toFinset_card_le _
    have hgl : goalC.length = n := by simp [goalC]
    omega
  have hess := essential_clause_totalSpace_lb (jmsPCNF_drop_goal_true n)
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_, fun π => ?_⟩
  · have h := hess.1 π
    exact ⟨Nat.le_trans (Nat.le_of_eq hlit_card.symm) h.1,
      Nat.le_trans (Nat.le_of_eq hvar_card.symm) h.2.1⟩
  · have h := hess.2.1 π
    exact ⟨Nat.le_trans (Nat.le_of_eq hlit_card.symm) h.1,
      Nat.le_trans (Nat.le_of_eq hvar_card.symm) h.2.1⟩
  · exact Nat.le_trans (Nat.le_of_eq hvar_card.symm) (hess.2.2 π)
  · exact ⟨forallExpSpace_completionQBF_clauseSpace_lb n π,
      Nat.le_trans (completionQBF_exp_lb_forallExpRes n π.toForallExpRes)
        (forallExpSpace_to_forallExpRes_spec π)⟩

private theorem kbkf_drop_tail_true (n : Nat) :
    evalPCNF (dropClausePCNF (kbkfPCNF n) (⟨3 * n, false⟩ :: kbkfFTail n n)) = true := by
  dsimp only [evalPCNF, dropClausePCNF]
  let wit : QAssign := fun v => v < 3 * n + 2 && v % 3 == 0 || v == 3 * n
  have hvars : prefixVars (kbkfPCNF n).qprefix = List.range (4 * n + 2) := kbkfPrefix_vars_eq n
  have hq : ∀ v < 4 * n + 2,
      quantOf (kbkfPCNF n).qprefix v =
        some (if decide (v < 3 * n) && (v % 3 == 2) then .univ else .exist) :=
    fun v hv => quantOf_kbkfPrefix_eq hv
  apply evalPrefixAux_eq_true_of_const_exist _ wit _ _ (kbkfPCNF n).wf_prefix
  intro c hc
  rcases List.mem_filter.mp hc with ⟨hc_m, hne⟩
  change c ∈ kbkfMatrix n at hc_m
  dsimp only [kbkfMatrix] at hc_m
  rcases List.mem_append.mp hc_m with h123 | hguard
  · rcases List.mem_append.mp h123 with h12 | htail
    · rcases List.mem_append.mp h12 with hroot | hstep
      · rcases List.mem_singleton.mp hroot with rfl
        have hq0 : isExistVar (kbkfPCNF n).qprefix 0 = true := by
          cases n with
          | zero => simp [isExistVar, hq 0 (by omega)]
          | succ m => simp [isExistVar, hq 0 (by omega)]
        exact ⟨⟨0, true⟩, List.mem_cons_self, Or.inl ⟨by rw [hvars, List.mem_range]; dsimp only; omega,
          hq0, by simp [wit]⟩⟩
      · rcases List.mem_flatMap.mp hstep with ⟨i, hi_r, hi_c⟩
        have hi_lt := List.mem_range.mp hi_r
        have hqD : isExistVar (kbkfPCNF n).qprefix (3 * (i + 1)) = true := by
          have := hq (3 * (i + 1)) (by omega)
          have hm0 : (3 * (i + 1)) % 3 = 0 := by omega
          simp [isExistVar, this, hm0]
        have hmD : 3 * (i + 1) ∈ prefixVars (kbkfPCNF n).qprefix := by
          rw [hvars, List.mem_range]; omega
        have hwD : wit (3 * (i + 1)) = true := by
          dsimp only [wit]
          by_cases hlt : 3 * (i + 1) < 3 * n
          · have hm0 : (3 * (i + 1)) % 3 = 0 := by omega
            have hlt2 : 3 * (i + 1) < 3 * n + 2 := by omega
            simp [hlt2, hm0]
          · have heq : 3 * (i + 1) = 3 * n := by omega
            simp [heq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        rcases hi_c with rfl | rfl
        · exact ⟨⟨3 * (i + 1), true⟩,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inl ⟨hmD, hqD, hwD⟩⟩
        · exact ⟨⟨3 * (i + 1), true⟩,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inl ⟨hmD, hqD, hwD⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with rfl | rfl
      · rw [bne_self_eq_false] at hne; cases hne
      · have hqE : isExistVar (kbkfPCNF n).qprefix (3 * n + 1) = true := by
          have := hq (3 * n + 1) (by omega)
          simp [isExistVar, this, show ¬(3 * n + 1 < 3 * n) from by omega]
        have hmE : 3 * n + 1 ∈ prefixVars (kbkfPCNF n).qprefix := by
          rw [hvars, List.mem_range]; omega
        have hwE : wit (3 * n + 1) = false := by
          dsimp only [wit]
          simp [show (3 * n + 1) % 3 = 1 from by omega]
        exact ⟨⟨3 * n + 1, false⟩, List.mem_cons_self, Or.inl ⟨hmE, hqE, hwE⟩⟩
  · rcases List.mem_flatMap.mp hguard with ⟨k, hk_r, hk_c⟩
    have hk_lt := List.mem_range.mp hk_r
    have hqF : isExistVar (kbkfPCNF n).qprefix (3 * n + 2 + k) = true := by
      have := hq (3 * n + 2 + k) (by omega)
      simp [isExistVar, this, show ¬(3 * n + 2 + k < 3 * n) from by omega]
    have hmF : 3 * n + 2 + k ∈ prefixVars (kbkfPCNF n).qprefix := by
      rw [hvars, List.mem_range]; omega
    have hwF : wit (3 * n + 2 + k) = false := by
      dsimp only [wit]; simp [show ¬(3 * n + 2 + k < 3 * n + 2) from by omega, show 3 * n + 2 + k ≠ 3 * n from by omega]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
    rcases hk_c with rfl | rfl
    · exact ⟨⟨3 * n + 2 + k, false⟩, List.mem_cons_of_mem _ List.mem_cons_self,
        Or.inl ⟨hmF, hqF, hwF⟩⟩
    · exact ⟨⟨3 * n + 2 + k, false⟩, List.mem_cons_of_mem _ List.mem_cons_self,
        Or.inl ⟨hmF, hqF, hwF⟩⟩

/-- **Total-Space & Exponential `Q-Res` Length Lower Bounds on `kbkfPCNF n`:**
Every `QResSpaceProof`, `QUResSpaceProof`, and `LDQResSpaceProof` of `kbkfPCNF n` requires
`n + 1 ≤ totalSpace`, and every `QResSpaceProof (kbkfPCNF n)` requires `2 ^ n ≤ π.length`. -/
theorem kbkf_totalSpace_and_exp_length_lb (n : Nat) :
    (∀ π : QResSpaceProof (kbkfPCNF n),
      n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
    (∀ π : QUResSpaceProof (kbkfPCNF n), n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace) ∧
    (∀ π : LDQResSpaceProof (kbkfPCNF n), n + 1 ≤ π.totalSpace) := by
  let tailC : QClause := ⟨3 * n, false⟩ :: kbkfFTail n n
  have hvar_card : (tailC.map QLit.var).toFinset.card = n + 1 := by
    have hinj : Function.Injective (fun k : Nat => 3 * n + 2 + k) := fun a b h => by
      dsimp only at h; omega
    have hnd_tail : ((kbkfFTail n n).map QLit.var).Nodup := by
      dsimp only [kbkfFTail]; rw [List.map_map]; exact List.Nodup.map hinj List.nodup_range
    have hnin : 3 * n ∉ (kbkfFTail n n).map QLit.var := by
      intro h; rcases List.mem_map.mp h with ⟨l, hl, hlv⟩
      rcases List.mem_map.mp hl with ⟨k, _, rfl⟩
      dsimp only at hlv; omega
    have hnd : (tailC.map QLit.var).Nodup := List.nodup_cons.mpr ⟨hnin, hnd_tail⟩
    rw [List.toFinset_card_of_nodup hnd]
    simp [tailC, kbkfFTail]
  have hlit_card : (qClauseSet tailC).card = n + 1 := by
    have hsub : (tailC.map QLit.var).toFinset = (qClauseSet tailC).image QLit.var := by
      ext v; simp [qClauseSet]
    have hc1 : (tailC.map QLit.var).toFinset.card ≤ (qClauseSet tailC).card := by
      rw [hsub]; exact Finset.card_image_le
    have hc2 : (qClauseSet tailC).card ≤ tailC.length := List.toFinset_card_le _
    have htl : tailC.length = n + 1 := by simp [tailC, kbkfFTail]
    omega
  have hess := essential_clause_totalSpace_lb (kbkf_drop_tail_true n)
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_⟩
  · have h := hess.1 π
    exact ⟨hlit_card ▸ h.1, hvar_card ▸ h.2.1,
      Nat.le_trans (qres_kbkf_exp_lower_bound n π.toQRes) (qResSpace_to_qRes_size_le π)⟩
  · have h := hess.2.1 π
    exact ⟨hlit_card ▸ h.1, hvar_card ▸ h.2.1⟩
  · exact hvar_card ▸ hess.2.2 π

/-- **Exponential `LD-Q-Res` Blackboard Length Lower Bound on `KBKF-lq_n`:**
Every `LDQResSpaceProof (kbkflqPCNF n)` has step count at least `2 ^ n`. -/
theorem kbkflq_exp_length_lb (n : Nat) (π : LDQResSpaceProof (kbkflqPCNF n)) :
    2 ^ n ≤ π.length :=
  Nat.le_trans (ldQRes_kbkflq_exp_lower_bound n π.toLDQRes) (ldQResSpace_to_ldQRes_size_le π)

private def qpSatAssign (n : Nat) (x : QAssign) : QAssign :=
  fun v =>
    if v < n then x v
    else if v = n then !(parityWord ((List.range n).map x))
    else parityWord ((List.range (v - (n + 1) + 1)).map x)

private theorem parityWord_update_bit {n j : Nat} (hj : j < n) (x : QAssign) :
    parityWord ((List.range n).map (updateAssign x j (!(x j)))) =
      !(parityWord ((List.range n).map x)) := by
  have hsp : ∀ k : Nat, ∀ hj' : j < k,
      parityWord ((List.range k).map (updateAssign x j (!(x j)))) =
        !(parityWord ((List.range k).map x)) := by
    intro k
    induction k with
    | zero => intro h0; exact False.elim (Nat.not_lt_zero _ h0)
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.map_append, List.map_singleton, parityWord_append,
          List.map_append, List.map_singleton, parityWord_append,
          parityWord_cons, parityWord_nil, Bool.xor_false,
          parityWord_cons, parityWord_nil, Bool.xor_false]
        by_cases hjm : j = m
        · subst hjm
          have heq : (List.range j).map (updateAssign x j (!(x j))) = (List.range j).map x :=
            List.map_congr_left fun i hi =>
              updateAssign_ne x (Nat.ne_of_lt (List.mem_range.mp hi)) (!(x j))
          rw [heq, updateAssign_self]
          cases parityWord ((List.range j).map x) <;> cases x j <;> rfl
        · have heq : updateAssign x j (!(x j)) m = x m := updateAssign_ne x (Ne.symm hjm) (!(x j))
          rw [heq, ih (by omega)]
          cases parityWord ((List.range m).map x) <;> cases x m <;> rfl
  exact hsp n hj

private theorem qpSatAssign_evalMatrix {n : Nat} (hn : 1 ≤ n) (x : QAssign) :
    evalMatrix (qparityPCNF n).matrix (qpSatAssign n x) = true := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  change evalMatrix (qparityMatrix n) (qpSatAssign n x) = true
  dsimp only [qparityMatrix]
  simp only [hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, Bool.and_eq_true]
  have hX : ∀ j < n, qpSatAssign n x j = x j := fun j hj => by
    dsimp only [qpSatAssign]; simp only [hj, ↓reduceIte]
  have hZ : qpSatAssign n x n = !(parityWord ((List.range n).map x)) := by
    dsimp only [qpSatAssign]; simp only [Nat.lt_irrefl n, ↓reduceIte]
  have hT : ∀ k < n, qpSatAssign n x (n + 1 + k) =
      parityWord ((List.range (k + 1)).map x) := fun k _ => by
    dsimp only [qpSatAssign]
    simp only [show ¬(n + 1 + k < n) from by omega, show n + 1 + k ≠ n from by omega, ↓reduceIte]
    rw [show n + 1 + k - (n + 1) + 1 = k + 1 from by omega]
  constructor
  · dsimp only [xorChainClauses]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, Bool.and_eq_true]
    constructor
    · simp only [evalMatrix, eqGateClauses, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
      rw [hX 0 hn, show n + 1 = n + 1 + 0 from rfl, hT 0 hn, show 0 + 1 = 1 from rfl]
      simp only [List.range_one, List.map_singleton, parityWord_cons, parityWord_nil, Bool.xor_false]
      cases x 0 <;> decide
    · rw [evalMatrix, List.all_flatMap, List.all_eq_true]
      intro k hk
      have hk_lt : k < n - 1 := List.mem_range.mp hk
      simp only [xorGateClauses, List.all_cons, List.all_nil, QClause.eval, QLit.eval,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
      have h1 : qpSatAssign n x (n + 1 + k) = parityWord ((List.range (k + 1)).map x) :=
        hT k (by omega)
      have h2 : qpSatAssign n x (k + 1) = x (k + 1) := hX (k + 1) (by omega)
      have h3 : qpSatAssign n x (n + 1 + k + 1) =
          xor (parityWord ((List.range (k + 1)).map x)) (x (k + 1)) := by
        rw [show n + 1 + k + 1 = n + 1 + (k + 1) from by omega, hT (k + 1) (by omega),
          List.range_succ, List.map_append, List.map_singleton, parityWord_append,
          parityWord_cons, parityWord_nil, Bool.xor_false]
      rw [h1, h2, h3]
      cases parityWord ((List.range (k + 1)).map x) <;> cases x (k + 1) <;> decide
  · simp only [evalMatrix, neqGateClauses, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    rw [hZ, hT (n - 1) (by omega), show n - 1 + 1 = n from by omega]
    cases parityWord ((List.range n).map x) <;> decide

private theorem qparity_quantOf_local (n : Nat) :
    (quantOf (qparityPCNF n).qprefix n = some .univ ∧ levelOf (qparityPCNF n).qprefix n = n) ∧
    (∀ i < n, levelOf (qparityPCNF n).qprefix n < levelOf (qparityPCNF n).qprefix (n + 1 + i)) := by
  have hP_vars : prefixVars (qparityPCNF n).qprefix =
      List.range n ++ n :: (List.range n).map (n + 1 + ·) := by
    change prefixVars (qparityPrefix n) = _
    simp only [qparityPrefix, prefixVars, List.map_append, List.map_cons, List.map_map]
    rw [show (embedExistentialPrefix n).map Prod.snd = List.range n from
      prefixVars_embedExistentialPrefix n]
    rfl
  have hnin_n : n ∉ prefixVars (embedExistentialPrefix n) := by
    rw [prefixVars_embedExistentialPrefix]; intro h; exact Nat.lt_irrefl n (List.mem_range.mp h)
  have hq_n : quantOf (qparityPCNF n).qprefix n = some .univ := by
    change quantOf (qparityPrefix n) n = some .univ
    dsimp only [qparityPrefix]
    rw [quantOf_append_right hnin_n]
    simp [quantOf]
  have hl_n : levelOf (qparityPCNF n).qprefix n = n := by
    change levelOf (qparityPrefix n) n = n
    dsimp only [qparityPrefix]
    rw [levelOf_append_right hnin_n, show (embedExistentialPrefix n).length = n by
      simp [embedExistentialPrefix]]
    simp [levelOf]
  refine ⟨⟨hq_n, hl_n⟩, fun i hi => ?_⟩
  rw [hl_n]
  have hnin_t : n + 1 + i ∉ prefixVars (embedExistentialPrefix n) := by
    rw [prefixVars_embedExistentialPrefix]; intro h; have := List.mem_range.mp h; omega
  change n < levelOf (qparityPrefix n) (n + 1 + i)
  dsimp only [qparityPrefix]
  rw [levelOf_append_right hnin_t, show (embedExistentialPrefix n).length = n by
    simp [embedExistentialPrefix]]
  dsimp only [levelOf]
  have hne : n + 1 + i ≠ n := by omega
  simp only [hne, ↓reduceIte]
  omega

private theorem quantOf_embedExistentialPrefix :
    ∀ {n u : Nat}, u < n → quantOf (embedExistentialPrefix n) u = some .exist
  | 0, _, hu => False.elim (Nat.not_lt_zero _ hu)
  | m + 1, u, hu => by
      have hsp : embedExistentialPrefix (m + 1) = embedExistentialPrefix m ++ [(.exist, m)] := by
        simp [embedExistentialPrefix, List.range_succ]
      rw [hsp]
      by_cases hum : u < m
      · rw [quantOf_append_left (by rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hum)]
        exact quantOf_embedExistentialPrefix hum
      · have hue : u = m := by omega
        subst hue
        rw [quantOf_append_right (by rw [prefixVars_embedExistentialPrefix]; exact List.not_mem_range_self)]
        simp [quantOf]

private theorem quantOf_tailExist (base : Nat) :
    ∀ {len idx : Nat}, idx < len →
      quantOf ((List.range len).map fun i => (.exist, base + i)) (base + idx) = some .exist
  | 0, _, h0 => False.elim (Nat.not_lt_zero _ h0)
  | m + 1, idx, hi => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases him : idx < m
      · rw [quantOf_append_left (by
          simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map]
          exact ⟨idx, List.mem_range.mpr him, rfl⟩)]
        exact quantOf_tailExist base him
      · have hie : idx = m := by omega
        subst hie
        rw [quantOf_append_right (by
          simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map]
          rintro ⟨i, hi', heq⟩; have := List.mem_range.mp hi'; omega)]
        simp [quantOf]

/-- **Parity-Inversion Total-Space & Superpolynomial Length Bounds on `qparityPCNF n`:**
Every `π : QResSpaceProof (qparityPCNF n)` requires `n + 1 ≤ π.totalSpace`, `n + 1 ≤ π.varSpace`,
`n + 1 ≤ π.maxWidth`, and satisfies the `AC⁰` exponential length lower bound
`3 ^ ℓ ≤ 4 * (2 * n + 2 * π.length + 2)`. -/
theorem qparity_totalSpace_and_length_lb (n : Nat) (π : QResSpaceProof (qparityPCNF n)) :
    n + 1 ≤ π.totalSpace ∧
    n + 1 ≤ π.varSpace ∧
    n + 1 ≤ π.maxWidth ∧
    (∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
      3 ^ ℓ ≤ 4 * (2 * n + 2 * π.length + 2)) := by
  have hlen : ∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
      3 ^ ℓ ≤ 4 * (2 * n + 2 * π.length + 2) := fun {ℓ} hn hℓ hdeg => by
    have hq := qres_qparity_exp_lower_bound hn hℓ hdeg π.toQRes
    have hsz := qResSpace_to_qRes_size_le π
    omega
  cases n with
  | zero =>
      have hne_nil : [] ∉ (qparityPCNF 0).matrix := by
        change [] ∉ qparityMatrix 0
        simp [qparityMatrix]
      have hno_dl : ∀ (ss : List QResSpaceStep),
          (∀ c, QResSpaceStep.download c ∉ ss) →
          qResSpaceValid false (qparityPCNF 0) [] ss = true →
          qResSpaceRun [] ss = [] := by
        intro ss hnd hval
        induction ss with
        | nil => rfl
        | cons s ss ih =>
            simp only [qResSpaceValid, Bool.and_eq_true] at hval
            have hss : ∀ c, QResSpaceStep.download c ∉ ss := fun c h =>
              hnd c (List.mem_cons_of_mem _ h)
            cases s with
            | download c => exact False.elim (hnd c List.mem_cons_self)
            | univRed _ idx => simp [QResSpaceStep.isValid] at hval
            | resolve _ iL _ => simp [QResSpaceStep.isValid] at hval
            | erase keep =>
                simp only [QResSpaceStep.isValid, List.length_nil, Nat.not_lt_zero,
                  decide_false, Bool.and_eq_true, List.all_eq_true] at hval
                have hk_nil : keep = [] := by
                  cases keep with
                  | nil => rfl
                  | cons k _ => exact False.elim (Bool.false_ne_true (hval.1.2 k List.mem_cons_self))
                have hnext : (QResSpaceStep.erase keep).next [] = [] := by
                  subst hk_nil; rfl
                dsimp only [qResSpaceRun]; rw [hnext]
                exact ih hss (hnext ▸ hval.2)
      have hex_dl : ∃ c, QResSpaceStep.download c ∈ π.steps := by
        by_contra hnone
        have hnd : ∀ c, QResSpaceStep.download c ∉ π.steps := fun c hc => hnone ⟨c, hc⟩
        have hnil := hno_dl π.steps hnd π.valid
        have hder := π.derives_nil
        rw [hnil] at hder; cases hder
      rcases hex_dl with ⟨c, hc_step⟩
      have hc_mat : c ∈ (qparityPCNF 0).matrix := by
        have hval_all : ∀ (ss : List QResSpaceStep) (cfg : List QClause),
            qResSpaceValid false (qparityPCNF 0) cfg ss = true →
            QResSpaceStep.download c ∈ ss → c ∈ (qparityPCNF 0).matrix := by
          intro ss
          induction ss with
          | nil => intro _ _ h; cases h
          | cons s ss ih =>
              intro cfg hv hmem
              simp only [qResSpaceValid, Bool.and_eq_true] at hv
              rcases List.mem_cons.mp hmem with rfl | hrest
              · simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
                exact hv.1.1
              · exact ih (s.next cfg) hv.2 hrest
        exact hval_all π.steps [] π.valid hc_step
      have hcard : 1 ≤ (c.map QLit.var).toFinset.card ∧ 1 ≤ (qClauseSet c).card ∧
          1 ≤ qClauseWidth c := by
        change c ∈ qparityMatrix 0 at hc_mat
        simp only [qparityMatrix, beq_self_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hc_mat
        rcases hc_mat with rfl | rfl <;> simp [qClauseSet, qClauseWidth]
      rcases mem_trace_download_q π.steps [] hc_step with ⟨cfg', htr, hc_cfg⟩
      refine ⟨Nat.le_trans hcard.2.1 (Nat.le_trans (qCfgTotalSpace_ge_card hc_cfg)
          (qCfgTotalSpace_le_qResSpace_totalSpace π htr)),
        Nat.le_trans hcard.1 (Nat.le_trans (qCfgVarSpace_ge_card hc_cfg)
          (foldl_max_le_mem qCfgVarSpace _ 0 htr)),
        Nat.le_trans hcard.2.2 (Nat.le_trans (qClauseWidth_le_qCfgMaxWidth hc_cfg)
          (foldl_max_le_mem qCfgMaxWidth _ 0 htr)),
        hlen⟩
  | succ k =>
      let N := k + 1
      have hN : 1 ≤ N := Nat.succ_pos k
      have hstep : ∀ (ss : List QResSpaceStep) (cfg : List QClause),
          qResSpaceValid false (qparityPCNF N) cfg ss = true →
          (∀ c ∈ cfg, isNonTaut c = true) →
          (∀ c ∈ cfg, ∀ l ∈ c, l.var ∈ prefixVars (qparityPCNF N).qprefix) →
          (∀ c ∈ cfg, ∀ x : QAssign, c.eval (qpSatAssign N x) = true) →
          [] ∈ qResSpaceRun cfg ss →
          ∃ cfg' ∈ qResSpaceTrace cfg ss, ∃ c₀ ∈ cfg',
            (c₀.map QLit.var).toFinset.card ≥ N + 1 ∧
            (qClauseSet c₀).card ≥ N + 1 ∧
            qClauseWidth c₀ ≥ N + 1 := by
        intro ss
        induction ss with
        | nil =>
            intro cfg _ _ _ hsat hnil
            have hfl := hsat [] hnil (fun _ => false)
            cases hfl
        | cons s ss ih =>
            intro cfg hval hnt hwf hsat hnil
            simp only [qResSpaceValid, Bool.and_eq_true] at hval
            have hnt_next : ∀ c ∈ s.next cfg, isNonTaut c = true := by
              intro c hc
              cases s with
              | download c' =>
                  simp only [QResSpaceStep.isValid, Bool.and_eq_true] at hval
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hnt c h1
                  · rw [List.mem_singleton.mp h2]; exact hval.1.2
              | univRed u idx =>
                  simp only [QResSpaceStep.isValid] at hval
                  rcases h0 : cfg[idx]? with _ | c₀
                  · rw [h0] at hval; cases hval.1
                  · dsimp only [QResSpaceStep.next] at hc
                    rcases List.mem_append.mp hc with h1 | h2
                    · exact hnt c h1
                    · rw [List.mem_singleton.mp h2, List.getD_eq_getElem?_getD, h0, Option.getD_some]
                      exact isNonTaut_univReduceClause (hnt c₀ (List.mem_of_getElem? h0))
              | resolve piv iL iR =>
                  simp only [QResSpaceStep.isValid] at hval
                  rcases hL : cfg[iL]? with _ | cL <;> rcases hR : cfg[iR]? with _ | cR
                  · rw [hL] at hval; cases hval.1
                  · rw [hL] at hval; cases hval.1
                  · rw [hL, hR] at hval; cases hval.1
                  · rw [hL, hR] at hval
                    simp only [Bool.and_eq_true] at hval
                    dsimp only [QResSpaceStep.next] at hc
                    rcases List.mem_append.mp hc with h1 | h2
                    · exact hnt c h1
                    · rw [List.mem_singleton.mp h2]
                      simp only [List.getD_eq_getElem?_getD, hL, hR, Option.getD_some]
                      exact hval.1.2
              | erase keep =>
                  dsimp only [QResSpaceStep.next] at hc
                  rcases List.mem_map.mp hc with ⟨i, hi_k, rfl⟩
                  rw [List.getD_eq_getElem?_getD]
                  rcases hci : cfg[i]? with _ | c₀
                  · simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                      List.all_eq_true] at hval
                    have := List.getElem?_eq_none_iff.mp hci
                    have := hval.1.2 i hi_k
                    omega
                  · exact hnt c₀ (List.mem_of_getElem? hci)
            have hwf_next : ∀ c ∈ s.next cfg, ∀ l ∈ c, l.var ∈ prefixVars (qparityPCNF N).qprefix := by
              intro c hc l hl
              cases s with
              | download c' =>
                  simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hwf c h1 l hl
                  · rw [List.mem_singleton.mp h2] at hl
                    exact (qparityPCNF N).wf_matrix c' hval.1.1 l hl
              | univRed u idx =>
                  simp only [QResSpaceStep.isValid] at hval
                  rcases h0 : cfg[idx]? with _ | c₀
                  · rw [h0] at hval; cases hval.1
                  · dsimp only [QResSpaceStep.next] at hc
                    rcases List.mem_append.mp hc with h1 | h2
                    · exact hwf c h1 l hl
                    · rw [List.mem_singleton.mp h2, List.getD_eq_getElem?_getD, h0, Option.getD_some] at hl
                      exact hwf c₀ (List.mem_of_getElem? h0) l (mem_univReduceClause.mp hl).1
              | resolve piv iL iR =>
                  simp only [QResSpaceStep.isValid] at hval
                  rcases hL : cfg[iL]? with _ | cL <;> rcases hR : cfg[iR]? with _ | cR
                  · rw [hL] at hval; cases hval.1
                  · rw [hL] at hval; cases hval.1
                  · rw [hL, hR] at hval; cases hval.1
                  · dsimp only [QResSpaceStep.next] at hc
                    rcases List.mem_append.mp hc with h1 | h2
                    · exact hwf c h1 l hl
                    · rw [List.mem_singleton.mp h2] at hl
                      simp only [List.getD_eq_getElem?_getD, hL, hR, Option.getD_some] at hl
                      rcases mem_exactQResolvent.mp hl with ⟨h1, _⟩ | ⟨h2, _⟩
                      · exact hwf cL (List.mem_of_getElem? hL) l h1
                      · exact hwf cR (List.mem_of_getElem? hR) l h2
              | erase keep =>
                  dsimp only [QResSpaceStep.next] at hc
                  rcases List.mem_map.mp hc with ⟨i, hi_k, rfl⟩
                  rw [List.getD_eq_getElem?_getD] at hl
                  rcases hci : cfg[i]? with _ | c₀
                  · simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                      List.all_eq_true] at hval
                    have := List.getElem?_eq_none_iff.mp hci
                    have := hval.1.2 i hi_k
                    omega
                  · rw [hci, Option.getD_some] at hl
                    exact hwf c₀ (List.mem_of_getElem? hci) l hl
            by_cases hpres : ∀ c ∈ s.next cfg, ∀ x : QAssign, c.eval (qpSatAssign N x) = true
            · rcases ih (s.next cfg) hval.2 hnt_next hwf_next hpres hnil with
                ⟨cfg', htr, c₀, hc₀, h1, h2, h3⟩
              exact ⟨cfg', List.mem_cons_of_mem _ htr, c₀, hc₀, h1, h2, h3⟩
            · cases s with
              | download c' =>
                  exfalso; apply hpres
                  intro c hc x
                  simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hsat c h1 x
                  · rw [List.mem_singleton.mp h2]
                    exact List.all_eq_true.mp (qpSatAssign_evalMatrix hN x) c' hval.1.1
              | resolve piv iL iR =>
                  exfalso; apply hpres
                  intro c hc x
                  simp only [QResSpaceStep.isValid] at hval
                  rcases hL : cfg[iL]? with _ | cL <;> rcases hR : cfg[iR]? with _ | cR
                  · rw [hL] at hval; cases hval.1
                  · rw [hL] at hval; cases hval.1
                  · rw [hL, hR] at hval; cases hval.1
                  · rcases List.mem_append.mp hc with h1 | h2
                    · exact hsat c h1 x
                    · rw [List.mem_singleton.mp h2]
                      simp only [List.getD_eq_getElem?_getD, hL, hR, Option.getD_some]
                      rcases (QClause.eval_eq_true_iff cL (qpSatAssign N x)).mp
                        (hsat cL (List.mem_of_getElem? hL) x) with ⟨l₁, hl₁, hlv₁⟩
                      rcases (QClause.eval_eq_true_iff cR (qpSatAssign N x)).mp
                        (hsat cR (List.mem_of_getElem? hR) x) with ⟨l₂, hl₂, hlv₂⟩
                      refine (QClause.eval_eq_true_iff _ _).mpr ?_
                      by_cases h1 : l₁ = { var := piv, sign := true }
                      · by_cases h2 : l₂ = { var := piv, sign := false }
                        · subst h1; subst h2
                          simp only [QLit.eval, beq_iff_eq] at hlv₁ hlv₂
                          rw [hlv₁] at hlv₂; cases hlv₂
                        · exact ⟨l₂, (mem_exactQResolvent).mpr (Or.inr ⟨hl₂, h2⟩), hlv₂⟩
                      · exact ⟨l₁, (mem_exactQResolvent).mpr (Or.inl ⟨hl₁, h1⟩), hlv₁⟩
              | erase keep =>
                  exfalso; apply hpres
                  intro c hc x
                  dsimp only [QResSpaceStep.next] at hc
                  rcases List.mem_map.mp hc with ⟨i, hi_k, rfl⟩
                  rw [List.getD_eq_getElem?_getD]
                  rcases hci : cfg[i]? with _ | c₀
                  · simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                      List.all_eq_true] at hval
                    have := List.getElem?_eq_none_iff.mp hci
                    have := hval.1.2 i hi_k
                    omega
                  · exact hsat c₀ (List.mem_of_getElem? hci) x
              | univRed u idx =>
                  simp only [QResSpaceStep.isValid] at hval
                  rcases h0 : cfg[idx]? with _ | c₀
                  · rw [h0] at hval; cases hval.1
                  · rw [h0] at hval
                    simp only [Bool.and_eq_true, List.all_eq_true] at hval
                    have hc₀_mem : c₀ ∈ cfg := List.mem_of_getElem? h0
                    have hqU : quantOf (qparityPCNF N).qprefix u = some .univ := by
                      simpa using hval.1.1.1
                    have ⟨⟨hqN, hlN⟩, hgtT⟩ := qparity_quantOf_local N
                    have hP_vars : prefixVars (qparityPCNF N).qprefix =
                        List.range N ++ N :: (List.range N).map (N + 1 + ·) := by
                      change prefixVars (qparityPrefix N) = _
                      simp only [qparityPrefix, prefixVars, List.map_append, List.map_cons,
                        List.map_map, prefixVars_embedExistentialPrefix]
                      rfl
                    have hu_eq : u = N := by
                      have hm : u ∈ prefixVars (qparityPCNF N).qprefix :=
                        List.mem_map.mpr ⟨(.univ, u), mem_prefix_of_quant_eq hqU, rfl⟩
                      rw [hP_vars] at hm
                      rcases List.mem_append.mp hm with h1 | h2
                      · have hu_lt := List.mem_range.mp h1
                        have hqu_ex : quantOf (qparityPCNF N).qprefix u = some .exist := by
                          change quantOf (qparityPrefix N) u = some .exist
                          dsimp only [qparityPrefix]
                          rw [quantOf_append_left (by rw [prefixVars_embedExistentialPrefix]; exact h1)]
                          exact quantOf_embedExistentialPrefix hu_lt
                        rw [hqu_ex] at hqU; cases hqU
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · rfl
                        · rcases List.mem_map.mp h3 with ⟨j, hj, rfl⟩
                          have hj_lt := List.mem_range.mp hj
                          have hnin_ex : N + 1 + j ∉ prefixVars (embedExistentialPrefix N) := by
                            rw [prefixVars_embedExistentialPrefix, List.mem_range]; omega
                          have hqu_ex : quantOf (qparityPCNF N).qprefix (N + 1 + j) = some .exist := by
                            change quantOf (qparityPrefix N) (N + 1 + j) = some .exist
                            dsimp only [qparityPrefix]
                            rw [quantOf_append_right hnin_ex]
                            dsimp only [quantOf]
                            have hneN : N + 1 + j ≠ N := by omega
                            simp only [hneN, ↓reduceIte]
                            exact quantOf_tailExist (N + 1) hj_lt
                          rw [hqu_ex] at hqU; cases hqU
                    subst hu_eq
                    have hc₀_noT : ∀ l ∈ c₀, l.var ≤ N := by
                      intro l hl
                      have hcond := hval.1.1.2 l hl
                      have hm := hwf c₀ hc₀_mem l hl
                      rw [hP_vars] at hm
                      rcases List.mem_append.mp hm with h1 | h2
                      · exact Nat.le_of_lt (List.mem_range.mp h1)
                      · rcases List.mem_cons.mp h2 with heq | h3
                        · exact Nat.le_of_eq heq
                        · rcases List.mem_map.mp h3 with ⟨j, hj, hj_eq⟩
                          have hj_lt := List.mem_range.mp hj
                          have hlt_j := hgtT j hj_lt
                          rw [hj_eq] at hlt_j
                          have hnin_ex : l.var ∉ prefixVars (embedExistentialPrefix N) := by
                            rw [prefixVars_embedExistentialPrefix, List.mem_range]; omega
                          have hq_ex : quantOf (qparityPCNF N).qprefix l.var = some .exist := by
                            change quantOf (qparityPrefix N) l.var = some .exist
                            dsimp only [qparityPrefix]
                            rw [quantOf_append_right hnin_ex]
                            dsimp only [quantOf]
                            have hneN : l.var ≠ N := by omega
                            simp only [hneN, ↓reduceIte]
                            simpa [hj_eq] using quantOf_tailExist (N + 1) hj_lt
                          simp only [hq_ex, beq_self_eq_true, Bool.not_true, Bool.false_or,
                            decide_eq_true_eq] at hcond
                          omega
                    have hbad : ∃ x₀ : QAssign, (univReduceClause N c₀).eval (qpSatAssign N x₀) = false := by
                      by_contra hall
                      apply hpres
                      intro c hc x
                      dsimp only [QResSpaceStep.next] at hc
                      rcases List.mem_append.mp hc with h1 | h2
                      · exact hsat c h1 x
                      · rw [List.mem_singleton.mp h2, List.getD_eq_getElem?_getD, h0, Option.getD_some]
                        cases hev : (univReduceClause N c₀).eval (qpSatAssign N x)
                        · exact False.elim (hall ⟨x, hev⟩)
                        · rfl
                    rcases hbad with ⟨x₀, hx₀⟩
                    have hc₀_true : c₀.eval (qpSatAssign N x₀) = true := hsat c₀ hc₀_mem x₀
                    have hred_false : ∀ l ∈ c₀, l.var ≠ N → l.eval (qpSatAssign N x₀) = false := by
                      intro l hl hne
                      have hl_mem : l ∈ univReduceClause N c₀ :=
                        mem_univReduceClause.mpr ⟨hl, hne⟩
                      exact (QClause.eval_eq_false_iff _ _).mp hx₀ l hl_mem
                    have hN_lit : { var := N, sign := qpSatAssign N x₀ N } ∈ c₀ := by
                      rcases (QClause.eval_eq_true_iff c₀ (qpSatAssign N x₀)).mp hc₀_true with ⟨l, hl, hlv⟩
                      by_cases hln : l.var = N
                      · have hsg : l.sign = qpSatAssign N x₀ N := by
                          dsimp only [QLit.eval] at hlv; rw [hln] at hlv; exact (eq_of_beq hlv).symm
                        cases l; dsimp only at hln hsg; subst hln; subst hsg; exact hl
                      · exact False.elim (by rw [hred_false l hl hln] at hlv; cases hlv)
                    have hall_vars : ∀ v < N + 1, v ∈ (c₀.map QLit.var).toFinset := by
                      intro v hv
                      by_cases hvN : v = N
                      · subst hvN; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hN_lit, rfl⟩)
                      · have hv_lt : v < N := by omega
                        by_contra hnin
                        let x₁ := updateAssign x₀ v (!(x₀ v))
                        have hc₀_x1 : c₀.eval (qpSatAssign N x₁) = false := by
                          refine (QClause.eval_eq_false_iff c₀ (qpSatAssign N x₁)).mpr fun l hl => ?_
                          have hlv_ne : l.var ≠ v := fun heq =>
                            hnin (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, heq⟩))
                          by_cases hlN : l.var = N
                          · have hsign : l.sign = qpSatAssign N x₀ N := by
                              by_contra hsn
                              have hl_eq : l = { var := N, sign := !(qpSatAssign N x₀ N) } := by
                                cases l with | mk lv ls =>
                                  dsimp only at hlN hsn
                                  subst hlN
                                  have hs : ls = !(qpSatAssign N x₀ N) := by
                                    cases ls <;> cases hq : qpSatAssign N x₀ N
                                    · exact False.elim (hsn (by rw [hq]))
                                    · rfl
                                    · rfl
                                    · exact False.elim (hsn (by rw [hq]))
                                  subst hs; rfl
                              have hnt_c := hnt c₀ hc₀_mem
                              exact False.elim (nonTaut_no_complementary hnt_c hN_lit (hl_eq ▸ hl))
                            have hZ₁ : qpSatAssign N x₁ N = !(qpSatAssign N x₀ N) := by
                              dsimp only [qpSatAssign]
                              simp only [Nat.lt_irrefl N, ↓reduceIte, x₁, parityWord_update_bit hv_lt x₀]
                            dsimp only [QLit.eval]
                            rw [hlN, hZ₁, hsign]
                            cases qpSatAssign N x₀ N <;> rfl
                          · have hl_lt : l.var < N := Nat.lt_of_le_of_ne (hc₀_noT l hl) hlN
                            have hX_eq : qpSatAssign N x₁ l.var = qpSatAssign N x₀ l.var := by
                              dsimp only [qpSatAssign, x₁]
                              simp only [hl_lt, ↓reduceIte, updateAssign_ne _ hlv_ne]
                            have hfe := hred_false l hl hlN
                            dsimp only [QLit.eval] at hfe ⊢
                            rwa [hX_eq]
                        have htrue₁ := hsat c₀ hc₀_mem x₁
                        rw [hc₀_x1] at htrue₁; cases htrue₁
                    have hsub : (List.range (N + 1)).toFinset ⊆ (c₀.map QLit.var).toFinset := by
                      intro v hv; exact hall_vars v (List.mem_range.mp (List.mem_toFinset.mp hv))
                    have hcard_var : N + 1 ≤ (c₀.map QLit.var).toFinset.card := by
                      have hr : (List.range (N + 1)).toFinset.card = N + 1 := by
                        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
                      exact hr ▸ Finset.card_le_card hsub
                    have hcard_lit : N + 1 ≤ (qClauseSet c₀).card := by
                      have hsub_v : (c₀.map QLit.var).toFinset = (qClauseSet c₀).image QLit.var := by
                        ext v; simp [qClauseSet]
                      exact Nat.le_trans hcard_var (hsub_v ▸ Finset.card_image_le)
                    exact ⟨cfg, List.mem_cons_self, c₀, hc₀_mem, hcard_var, hcard_lit, hcard_lit⟩
      rcases hstep π.steps [] π.valid (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) π.derives_nil with ⟨cfg', htr, c₀, hc₀, h1, h2, h3⟩
      exact ⟨Nat.le_trans h2 (Nat.le_trans (qCfgTotalSpace_ge_card hc₀)
          (qCfgTotalSpace_le_qResSpace_totalSpace π htr)),
        Nat.le_trans h1 (Nat.le_trans (qCfgVarSpace_ge_card hc₀)
          (foldl_max_le_mem qCfgVarSpace _ 0 htr)),
        Nat.le_trans h3 (Nat.le_trans (qClauseWidth_le_qCfgMaxWidth hc₀)
          (foldl_max_le_mem qCfgMaxWidth _ 0 htr)),
        hlen⟩

/-! ## Section 3: Top-Down `Tree-Q-Res` Universal Splitting & Strahler Lower Bounds -/

private def nodeAnnVars (P : Prefix) (c : QClause) (uMap : List (Nat × Bool)) : List AnnVar :=
  (c.filter fun l => quantOf P l.var == some .exist).map fun l => annotOf P l.var uMap

private def collectAnnVars (P : Prefix) :
    QDerivTree TreeQResVal → List (Nat × Bool) → List AnnVar
  | .leaf v, uMap => nodeAnnVars P v.1 uMap
  | .unary v ch, uMap =>
      match v.2 with
      | .univRed u =>
          let b := decide (({ var := u, sign := false } : QLit) ∈ ch.root.1)
          nodeAnnVars P v.1 uMap ++ collectAnnVars P ch ((u, b) :: uMap)
      | _ => nodeAnnVars P v.1 uMap ++ collectAnnVars P ch uMap
  | .binary v l r, uMap =>
      nodeAnnVars P v.1 uMap ++ collectAnnVars P l uMap ++ collectAnnVars P r uMap

private def collectInsts :
    QDerivTree TreeQResVal → List (Nat × Bool) → List (QClause × List (Nat × Bool))
  | .leaf v, uMap => [(v.1, uMap)]
  | .unary v ch, uMap =>
      match v.2 with
      | .univRed u =>
          let b := decide (({ var := u, sign := false } : QLit) ∈ ch.root.1)
          collectInsts ch ((u, b) :: uMap)
      | _ => collectInsts ch uMap
  | .binary _ l r, uMap => collectInsts l uMap ++ collectInsts r uMap

private theorem mem_nodeAnnVars {P : Prefix} {c : QClause} {uMap : List (Nat × Bool)} {l : QLit}
    (hl : l ∈ c) (hq : quantOf P l.var = some .exist) :
    annotOf P l.var uMap ∈ nodeAnnVars P c uMap := by
  dsimp only [nodeAnnVars]
  exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hq]⟩, rfl⟩

private theorem indexOfAnnVar?_isSome_of_mem :
    ∀ {annVars : List AnnVar} {av : AnnVar}, av ∈ annVars →
      ∃ idx : Fin annVars.length, indexOfAnnVar? annVars av = some idx
  | [], _, h => False.elim (by cases h)
  | w :: ws, av, h => by
      dsimp only [indexOfAnnVar?]
      by_cases hwa : w = av
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [hwa]⟩
      · have hws : av ∈ ws := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact False.elim (hwa rfl)
          · exact hr
        obtain ⟨idx, hidx⟩ := indexOfAnnVar?_isSome_of_mem hws
        exact ⟨⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩, by simp [hwa, hidx]⟩

private def expandExistLitsTotal (P : Prefix) (annVars : List AnnVar)
    (c : QClause) (uMap : List (Nat × Bool)) : Clause annVars.length :=
  match c with
  | [] => []
  | l :: ls =>
      if quantOf P l.var == some .exist then
        match indexOfAnnVar? annVars (annotOf P l.var uMap) with
        | some idx => ⟨idx, l.sign⟩ :: expandExistLitsTotal P annVars ls uMap
        | none => expandExistLitsTotal P annVars ls uMap
      else
        expandExistLitsTotal P annVars ls uMap

private theorem expandExistLits_eq_some_total (P : Prefix) (annVars : List AnnVar)
    (uMap : List (Nat × Bool)) :
    ∀ c : QClause,
      (∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars) →
      expandExistLits P annVars c uMap = some (expandExistLitsTotal P annVars c uMap)
  | [], _ => rfl
  | l :: ls, hall => by
      dsimp only [expandExistLits, expandExistLitsTotal]
      have ih := expandExistLits_eq_some_total P annVars uMap ls fun x hx =>
        hall x (List.mem_cons_of_mem _ hx)
      cases hq : quantOf P l.var == some .exist
      · simp [ih]
      · have hqe : quantOf P l.var = some .exist := eq_of_beq hq
        obtain ⟨idx, hidx⟩ := indexOfAnnVar?_isSome_of_mem (hall l List.mem_cons_self hqe)
        simp [hidx, ih]

private theorem mem_expandExistLitsTotal_iff (P : Prefix) (annVars : List AnnVar)
    (uMap : List (Nat × Bool)) (c : QClause)
    (hall : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars)
    (lt : Lit annVars.length) :
    lt ∈ expandExistLitsTotal P annVars c uMap ↔
      ∃ l ∈ c, quantOf P l.var = some .exist ∧
        indexOfAnnVar? annVars (annotOf P l.var uMap) = some lt.var ∧ l.sign = lt.sign := by
  induction c with
  | nil =>
      simp only [expandExistLitsTotal, List.not_mem_nil, false_and, exists_false]
  | cons x xs ih =>
      have hall_xs : ∀ l ∈ xs, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars :=
        fun l hl => hall l (List.mem_cons_of_mem _ hl)
      have ih' := ih hall_xs
      dsimp only [expandExistLitsTotal]
      cases hq : quantOf P x.var == some .exist
      · simp only [Bool.false_eq_true, ↓reduceIte, ih']
        constructor
        · rintro ⟨l, hl, h1, h2, h3⟩; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2, h3⟩
        · rintro ⟨l, hl, h1, h2, h3⟩
          rcases List.mem_cons.mp hl with rfl | hmem
          · simp [h1] at hq
          · exact ⟨l, hmem, h1, h2, h3⟩
      · have hqe : quantOf P x.var = some .exist := eq_of_beq hq
        obtain ⟨idx, hidx⟩ := indexOfAnnVar?_isSome_of_mem (hall x List.mem_cons_self hqe)
        simp only [↓reduceIte, hidx, List.mem_cons, ih']
        constructor
        · rintro (rfl | ⟨l, hl, h1, h2, h3⟩)
          · exact ⟨x, Or.inl rfl, hqe, hidx, rfl⟩
          · exact ⟨l, Or.inr hl, h1, h2, h3⟩
        · rintro ⟨l, hl, h1, h2, h3⟩
          rcases hl with rfl | hmem
          · left; cases lt; dsimp only at h2 h3; rw [hidx] at h2; cases h2; cases h3; rfl
          · right; exact ⟨l, hmem, h1, h2, h3⟩

private theorem lookupUAssign_cons_ne {u : Nat} {b : Bool} {uMap : List (Nat × Bool)}
    {w : Nat} (hne : u ≠ w) :
    lookupUAssign ((u, b) :: uMap) w = lookupUAssign uMap w := by
  dsimp only [lookupUAssign, List.find?]
  have hb : (u == w) = false := beq_false_of_ne hne
  simp only [hb]

private theorem lookupUAssign_cons_self (u : Nat) (b : Bool) (uMap : List (Nat × Bool)) :
    lookupUAssign ((u, b) :: uMap) u = b := by
  dsimp only [lookupUAssign, List.find?]
  simp

private theorem annotOf_cons_of_lt {P : Prefix} {x u : Nat} (b : Bool)
    (uMap : List (Nat × Bool)) (hlt : levelOf P x < levelOf P u) :
    annotOf P x ((u, b) :: uMap) = annotOf P x uMap := by
  dsimp only [annotOf]
  congr 1
  apply List.map_congr_left
  intro w hw
  dsimp only [precUnivVars] at hw
  rcases List.mem_map.mp hw with ⟨⟨q, v⟩, hv, rfl⟩
  have hcond := (List.mem_filter.mp hv).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hne : u ≠ v := by
    intro heq; subst heq; omega
  rw [lookupUAssign_cons_ne hne]

private theorem mem_expandExistLitsTotal_univReduceClause (P : Prefix) (annVars : List AnnVar)
    (u : Nat) (hqU : quantOf P u = some .univ) (uMap : List (Nat × Bool)) (c : QClause)
    (hall : ∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap ∈ annVars)
    (lt : Lit annVars.length) :
    lt ∈ expandExistLitsTotal P annVars (univReduceClause u c) uMap ↔
      lt ∈ expandExistLitsTotal P annVars c uMap := by
  have hall_red : ∀ l ∈ univReduceClause u c, quantOf P l.var = some .exist →
      annotOf P l.var uMap ∈ annVars := fun l hl hq =>
    hall l (mem_univReduceClause.mp hl).1 hq
  rw [mem_expandExistLitsTotal_iff P annVars uMap (univReduceClause u c) hall_red lt,
    mem_expandExistLitsTotal_iff P annVars uMap c hall lt]
  constructor
  · rintro ⟨l, hl, hq, hidx, hs⟩
    exact ⟨l, (mem_univReduceClause.mp hl).1, hq, hidx, hs⟩
  · rintro ⟨l, hl, hq, hidx, hs⟩
    have hne : l.var ≠ u := by
      intro heq; rw [heq, hqU] at hq; cases hq
    exact ⟨l, mem_univReduceClause.mpr ⟨hl, hne⟩, hq, hidx, hs⟩

private theorem expandExistLitsTotal_congr_uMap (P : Prefix) (annVars : List AnnVar)
    (uMap₁ uMap₂ : List (Nat × Bool)) :
    ∀ c : QClause,
      (∀ l ∈ c, quantOf P l.var = some .exist → annotOf P l.var uMap₁ = annotOf P l.var uMap₂) →
      expandExistLitsTotal P annVars c uMap₁ = expandExistLitsTotal P annVars c uMap₂
  | [], _ => rfl
  | l :: ls, h => by
      dsimp only [expandExistLitsTotal]
      have ih := expandExistLitsTotal_congr_uMap P annVars uMap₁ uMap₂ ls fun x hx =>
        h x (List.mem_cons_of_mem _ hx)
      cases hq : quantOf P l.var == some .exist
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · have hqe : quantOf P l.var = some .exist := eq_of_beq hq
        simp only [↓reduceIte, h l List.mem_cons_self hqe, ih]

private theorem isNonTaut_root_of_treeQRes_valid {Φ : PCNF} :
    ∀ {t : QDerivTree TreeQResVal},
      t.isValid (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) = true →
      isNonTaut t.root.1 = true
  | .leaf v, hv => by
      simp only [QDerivTree.isValid, isLeafQRes, Bool.and_eq_true] at hv
      exact hv.2
  | .unary v ch, hv => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at hv
      dsimp only [isUnaryQRes] at hv
      cases hv2 : v.2
      · rw [hv2] at hv; cases hv.2
      · rw [hv2] at hv
        simp only [Bool.and_eq_true] at hv
        exact hv.2.2
      · rw [hv2] at hv; cases hv.2
  | .binary v l r, hv => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at hv
      dsimp only [isBinaryQRes] at hv
      cases hv2 : v.2
      · rw [hv2] at hv; cases hv.2
      · rw [hv2] at hv; cases hv.2
      · rw [hv2] at hv
        simp only [Bool.and_eq_true] at hv
        exact hv.2.2

private def splitQTreeToRes (P : Prefix) (annVars : List AnnVar) :
    QDerivTree TreeQResVal → List (Nat × Bool) → TreeResTree annVars.length
  | .leaf v, uMap => .leaf (expandExistLitsTotal P annVars v.1 uMap)
  | .unary v ch, uMap =>
      match v.2 with
      | .univRed u =>
          let b := decide (({ var := u, sign := false } : QLit) ∈ ch.root.1)
          splitQTreeToRes P annVars ch ((u, b) :: uMap)
      | _ => splitQTreeToRes P annVars ch uMap
  | .binary v l r, uMap =>
      match v.2 with
      | .resolve piv =>
          match indexOfAnnVar? annVars (annotOf P piv uMap) with
          | some idx =>
              .resolve idx (expandExistLitsTotal P annVars v.1 uMap)
                (splitQTreeToRes P annVars l uMap) (splitQTreeToRes P annVars r uMap)
          | none => splitQTreeToRes P annVars l uMap
      | _ => splitQTreeToRes P annVars l uMap

private theorem collectAnnVars_root_subset (P : Prefix) :
    ∀ (t : QDerivTree TreeQResVal) (uMap : List (Nat × Bool)),
      ∀ av ∈ nodeAnnVars P t.root.1 uMap, av ∈ collectAnnVars P t uMap
  | .leaf _, _, _, hav => hav
  | .unary v ch, uMap, av, hav => by
      dsimp only [collectAnnVars]
      cases hv2 : v.2 <;> exact List.mem_append_left _ hav
  | .binary _ _ _, _, _, hav =>
      List.mem_append_left _ (List.mem_append_left _ hav)

private theorem splitQTreeToRes_spec (Φ : PCNF) (annVars : List AnnVar)
    (insts : List (QClause × List (Nat × Bool))) :
    ∀ (t : QDerivTree TreeQResVal) (uMap : List (Nat × Bool)),
      t.isValid (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) = true →
      (∀ av ∈ collectAnnVars Φ.qprefix t uMap, av ∈ annVars) →
      (∀ inst ∈ collectInsts t uMap, inst ∈ insts) →
      (∀ l ∈ t.root.1, quantOf Φ.qprefix l.var = some .univ → lookupUAssign uMap l.var = !l.sign) →
      let tr := splitQTreeToRes Φ.qprefix annVars t uMap
      tr.isValid (expandedCNF Φ annVars insts) = true ∧
      (∀ lt : Lit annVars.length,
        lt ∈ tr.rootClause ↔ lt ∈ expandExistLitsTotal Φ.qprefix annVars t.root.1 uMap) ∧
      tr.leaves = t.leaves ∧
      tr.size ≤ t.nodeCount ∧
      strahlerRank (treeResToBinTree tr) = qStrahlerRank t
  | .leaf v, uMap, hval, hann, hinst, huniv => by
      simp only [QDerivTree.isValid, isLeafQRes, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hall_av : ∀ l ∈ v.1, quantOf Φ.qprefix l.var = some .exist →
          annotOf Φ.qprefix l.var uMap ∈ annVars := fun l hl hq =>
        hann _ (mem_nodeAnnVars hl hq)
      have huf : univLitsFalsified Φ.qprefix v.1 uMap = true := by
        apply List.all_eq_true.mpr
        intro l hl
        by_cases hqu : quantOf Φ.qprefix l.var == some .univ
        · have hqe : quantOf Φ.qprefix l.var = some .univ := eq_of_beq hqu
          simp [hqu, huniv l hl hqe]
        · simp [hqu]
      have hmem_ax : expandExistLitsTotal Φ.qprefix annVars v.1 uMap ∈
          expandedCNF Φ annVars insts := by
        refine List.mem_filterMap.mpr ⟨(v.1, uMap), hinst _ List.mem_cons_self, ?_⟩
        dsimp only [expandAxiom]
        simp only [hval.1.2, huf, decide_true, Bool.and_self, ↓reduceIte]
        exact expandExistLits_eq_some_total Φ.qprefix annVars uMap v.1 hall_av
      dsimp only [splitQTreeToRes, TreeResTree.isValid, TreeResTree.rootClause,
        TreeResTree.leaves, TreeResTree.size, treeResToBinTree, strahlerRank,
        QDerivTree.leaves, QDerivTree.nodeCount, qStrahlerRank]
      exact ⟨decide_eq_true hmem_ax, fun _ => Iff.rfl, rfl, Nat.le_refl 1, rfl⟩
  | .unary v ch, uMap, hval, hann, hinst, huniv => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at hval
      have hnt_ch : isNonTaut ch.root.1 = true := isNonTaut_root_of_treeQRes_valid hval.1
      cases hv2 : v.2 with
      | axiomClause =>
          dsimp only [isUnaryQRes] at hval; rw [hv2] at hval; cases hval.2
      | resolve _ =>
          dsimp only [isUnaryQRes] at hval; rw [hv2] at hval; cases hval.2
      | univRed u =>
          have hval_u := hval.2
          dsimp only [isUnaryQRes] at hval_u
          rw [hv2] at hval_u
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hval_u
          rcases hval_u with ⟨⟨⟨hv_eq, hqU_b⟩, hlt_ex⟩, _⟩
          have hqU : quantOf Φ.qprefix u = some .univ := eq_of_beq hqU_b
          let b := decide (({ var := u, sign := false } : QLit) ∈ ch.root.1)
          let uMap' := (u, b) :: uMap
          have huniv' : ∀ l ∈ ch.root.1, quantOf Φ.qprefix l.var = some .univ →
              lookupUAssign uMap' l.var = !l.sign := by
            intro l hl hql
            by_cases hlu : l.var = u
            · rw [hlu, lookupUAssign_cons_self]
              cases hs : l.sign
              · have hmemF : ({ var := u, sign := false } : QLit) ∈ ch.root.1 := by
                  cases l; dsimp only at hlu hs; subst hlu; subst hs; exact hl
                simp [b, hmemF]
              · have hmemT : ({ var := u, sign := true } : QLit) ∈ ch.root.1 := by
                  cases l; dsimp only at hlu hs; subst hlu; subst hs; exact hl
                have hninF : ({ var := u, sign := false } : QLit) ∉ ch.root.1 :=
                  nonTaut_no_complementary hnt_ch hmemT
                simp [b, hninF]
            · have hl_v : l ∈ v.1 := by
                rw [hv_eq]
                exact mem_univReduceClause.mpr ⟨hl, hlu⟩
              rw [lookupUAssign_cons_ne (Ne.symm hlu)]
              exact huniv l hl_v hql
          have hann' : ∀ av ∈ collectAnnVars Φ.qprefix ch uMap', av ∈ annVars := fun av hav =>
            hann av (by
              dsimp only [collectAnnVars]; rw [hv2]
              exact List.mem_append_right _ hav)
          have hinst' : ∀ inst ∈ collectInsts ch uMap', inst ∈ insts := fun inst hi =>
            hinst inst (by
              dsimp only [collectInsts]; rw [hv2]; exact hi)
          have ih := splitQTreeToRes_spec Φ annVars insts ch uMap' hval.1 hann' hinst' huniv'
          have hcongr : expandExistLitsTotal Φ.qprefix annVars ch.root.1 uMap' =
              expandExistLitsTotal Φ.qprefix annVars ch.root.1 uMap := by
            apply expandExistLitsTotal_congr_uMap
            intro l hl hqe
            have hc := hlt_ex l hl
            rw [hqe] at hc
            have hlt_lu : levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := by simpa using hc
            exact annotOf_cons_of_lt b uMap hlt_lu
          have hall_ch : ∀ l ∈ ch.root.1, quantOf Φ.qprefix l.var = some .exist →
              annotOf Φ.qprefix l.var uMap ∈ annVars := fun l hl hqe => by
            have hc := hlt_ex l hl
            rw [hqe] at hc
            have hlt_lu : levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := by simpa using hc
            rw [← annotOf_cons_of_lt b uMap hlt_lu]
            exact hann' _ (collectAnnVars_root_subset Φ.qprefix ch uMap' _ (mem_nodeAnnVars hl hqe))
          have hroot_iff : ∀ lt : Lit annVars.length,
              lt ∈ (splitQTreeToRes Φ.qprefix annVars ch uMap').rootClause ↔
              lt ∈ expandExistLitsTotal Φ.qprefix annVars v.1 uMap := fun lt => by
            rw [ih.2.1, hcongr, hv_eq]
            exact (mem_expandExistLitsTotal_univReduceClause Φ.qprefix annVars u hqU uMap
              ch.root.1 hall_ch lt).symm
          dsimp only [splitQTreeToRes]; rw [hv2]
          exact ⟨ih.1, hroot_iff, ih.2.2.1,
            Nat.le_trans ih.2.2.2.1 (Nat.le_add_left _ _), ih.2.2.2.2⟩
  | .binary v l r, uMap, hval, hann, hinst, huniv => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at hval
      rcases hval with ⟨⟨hvalL, hvalR⟩, hbin⟩
      cases hv2 : v.2 with
      | axiomClause => dsimp only [isBinaryQRes] at hbin; rw [hv2] at hbin; cases hbin
      | univRed _ => dsimp only [isBinaryQRes] at hbin; rw [hv2] at hbin; cases hbin
      | resolve piv =>
          dsimp only [isBinaryQRes] at hbin; rw [hv2] at hbin
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbin
          rcases hbin with ⟨⟨⟨⟨hv_eq, hqP_b⟩, hpL⟩, hpR⟩, _⟩
          have hqP : quantOf Φ.qprefix piv = some .exist := eq_of_beq hqP_b
          have hannL : ∀ av ∈ collectAnnVars Φ.qprefix l uMap, av ∈ annVars := fun av hav =>
            hann av (List.mem_append_left _ (List.mem_append_right _ hav))
          have hannR : ∀ av ∈ collectAnnVars Φ.qprefix r uMap, av ∈ annVars := fun av hav =>
            hann av (List.mem_append_right _ hav)
          have hinstL : ∀ inst ∈ collectInsts l uMap, inst ∈ insts := fun inst hi =>
            hinst inst (List.mem_append_left _ hi)
          have hinstR : ∀ inst ∈ collectInsts r uMap, inst ∈ insts := fun inst hi =>
            hinst inst (List.mem_append_right _ hi)
          have hall_v : ∀ lx ∈ v.1, quantOf Φ.qprefix lx.var = some .exist →
              annotOf Φ.qprefix lx.var uMap ∈ annVars := fun lx hlx hq =>
            hann _ (List.mem_append_left _ (List.mem_append_left _ (mem_nodeAnnVars hlx hq)))
          have hall_l : ∀ lx ∈ l.root.1, quantOf Φ.qprefix lx.var = some .exist →
              annotOf Φ.qprefix lx.var uMap ∈ annVars := fun lx hlx hq =>
            hannL _ (collectAnnVars_root_subset Φ.qprefix l uMap _ (mem_nodeAnnVars hlx hq))
          have hall_r : ∀ lx ∈ r.root.1, quantOf Φ.qprefix lx.var = some .exist →
              annotOf Φ.qprefix lx.var uMap ∈ annVars := fun lx hlx hq =>
            hannR _ (collectAnnVars_root_subset Φ.qprefix r uMap _ (mem_nodeAnnVars hlx hq))
          have hunivL : ∀ lx ∈ l.root.1, quantOf Φ.qprefix lx.var = some .univ →
              lookupUAssign uMap lx.var = !lx.sign := by
            intro lx hlx hql
            have hne : lx ≠ { var := piv, sign := true } := by
              intro heq; rw [heq] at hql; simp [hqP] at hql
            exact huniv lx (hv_eq ▸ (mem_exactQResolvent).mpr (Or.inl ⟨hlx, hne⟩)) hql
          have hunivR : ∀ lx ∈ r.root.1, quantOf Φ.qprefix lx.var = some .univ →
              lookupUAssign uMap lx.var = !lx.sign := by
            intro lx hlx hql
            have hne : lx ≠ { var := piv, sign := false } := by
              intro heq; rw [heq] at hql; simp [hqP] at hql
            exact huniv lx (hv_eq ▸ (mem_exactQResolvent).mpr (Or.inr ⟨hlx, hne⟩)) hql
          have ihL := splitQTreeToRes_spec Φ annVars insts l uMap hvalL hannL hinstL hunivL
          have ihR := splitQTreeToRes_spec Φ annVars insts r uMap hvalR hannR hinstR hunivR
          obtain ⟨idx, hidx⟩ := indexOfAnnVar?_isSome_of_mem
            (hall_l ⟨piv, true⟩ hpL hqP : annotOf Φ.qprefix piv uMap ∈ annVars)
          dsimp only [splitQTreeToRes]; rw [hv2]; dsimp only; rw [hidx]; dsimp only
          have hmemL : ⟨idx, true⟩ ∈ (splitQTreeToRes Φ.qprefix annVars l uMap).rootClause := by
            rw [ihL.2.1]
            exact (mem_expandExistLitsTotal_iff Φ.qprefix annVars uMap l.root.1 hall_l _).mpr
              ⟨⟨piv, true⟩, hpL, hqP, hidx, rfl⟩
          have hmemR : ⟨idx, false⟩ ∈ (splitQTreeToRes Φ.qprefix annVars r uMap).rootClause := by
            rw [ihR.2.1]
            exact (mem_expandExistLitsTotal_iff Φ.qprefix annVars uMap r.root.1 hall_r _).mpr
              ⟨⟨piv, false⟩, hpR, hqP, hidx, rfl⟩
          have hsubL : (splitQTreeToRes Φ.qprefix annVars l uMap).rootClause.all
              (fun lt => decide (lt = ⟨idx, true⟩) ||
                decide (lt ∈ expandExistLitsTotal Φ.qprefix annVars v.1 uMap)) = true := by
            apply List.all_eq_true.mpr
            intro lt hlt
            rw [ihL.2.1] at hlt
            rcases (mem_expandExistLitsTotal_iff Φ.qprefix annVars uMap l.root.1 hall_l _).mp hlt with
              ⟨lx, hlx, hql, hidx_lx, hs_lx⟩
            by_cases hxp : lx = { var := piv, sign := true }
            · subst hxp; rw [hidx] at hidx_lx
              have hle : lt = ⟨idx, true⟩ := by
                cases lt; dsimp only at hidx_lx hs_lx; cases hidx_lx; cases hs_lx; rfl
              simp [hle]
            · have hin : lt ∈ expandExistLitsTotal Φ.qprefix annVars v.1 uMap :=
                (mem_expandExistLitsTotal_iff Φ.qprefix annVars uMap v.1 hall_v _).mpr
                  ⟨lx, hv_eq ▸ (mem_exactQResolvent).mpr (Or.inl ⟨hlx, hxp⟩), hql, hidx_lx, hs_lx⟩
              simp [hin]
          have hsubR : (splitQTreeToRes Φ.qprefix annVars r uMap).rootClause.all
              (fun lt => decide (lt = ⟨idx, false⟩) ||
                decide (lt ∈ expandExistLitsTotal Φ.qprefix annVars v.1 uMap)) = true := by
            apply List.all_eq_true.mpr
            intro lt hlt
            rw [ihR.2.1] at hlt
            rcases (mem_expandExistLitsTotal_iff Φ.qprefix annVars uMap r.root.1 hall_r _).mp hlt with
              ⟨lx, hlx, hql, hidx_lx, hs_lx⟩
            by_cases hxp : lx = { var := piv, sign := false }
            · subst hxp; rw [hidx] at hidx_lx
              have hle : lt = ⟨idx, false⟩ := by
                cases lt; dsimp only at hidx_lx hs_lx; cases hidx_lx; cases hs_lx; rfl
              simp [hle]
            · have hin : lt ∈ expandExistLitsTotal Φ.qprefix annVars v.1 uMap :=
                (mem_expandExistLitsTotal_iff Φ.qprefix annVars uMap v.1 hall_v _).mpr
                  ⟨lx, hv_eq ▸ (mem_exactQResolvent).mpr (Or.inr ⟨hlx, hxp⟩), hql, hidx_lx, hs_lx⟩
              simp [hin]
          refine ⟨?_, fun _ => Iff.rfl, ?_, ?_, ?_⟩
          · simp only [TreeResTree.isValid, ihL.1, ihR.1, hmemL, hmemR, decide_true,
              hsubL, hsubR, Bool.and_self]
          · simp only [TreeResTree.leaves, QDerivTree.leaves, ihL.2.2.1, ihR.2.2.1]
          · simp only [TreeResTree.size, QDerivTree.nodeCount]
            have := ihL.2.2.2.1; have := ihR.2.2.2.1; omega
          · simp only [treeResToBinTree, strahlerRank, qStrahlerRank,
              ihL.2.2.2.2, ihR.2.2.2.2]

/-- **Top-Down Universal Path Splitting (`Tree-Q-Res → Tree-∀Exp+Res`):**
Every `TreeQResProof Φ` splits top-down along its universal reduction choices into a
`TreeForallExpResProof Φ` with exact leaf count `π.leaves`, exact Strahler rank
`π.strahlerSpace`, and tree size at most `π.nodeSize`. -/
def treeQRes_to_treeForallExp {Φ : PCNF} (π : TreeQResProof Φ) :
    { tr : TreeForallExpResProof Φ //
      tr.leaves = π.leaves ∧
      strahlerRank (treeResToBinTree tr.tree) = π.strahlerSpace ∧
      tr.size ≤ π.nodeSize } :=
  let annVars := collectAnnVars Φ.qprefix π.tree []
  let insts := collectInsts π.tree []
  let hsp := splitQTreeToRes_spec Φ annVars insts π.tree [] π.valid
    (fun _ h => h) (fun _ h => h) (fun _ h => by simp [π.concl] at h)
  ⟨{ annVars := annVars
     instantiations := insts
     tree := splitQTreeToRes Φ.qprefix annVars π.tree []
     valid := hsp.1
     root_nil := List.eq_nil_iff_forall_not_mem.mpr fun lt hmem => by
       have h1 := (hsp.2.1 lt).mp hmem
       rw [π.concl] at h1
       cases h1 },
    hsp.2.2.1, hsp.2.2.2.2, hsp.2.2.2.1⟩

/-- **Strahler-Optimal Blackboard `∀Exp+Res` Simulation of `Tree-Q-Res`:**
Every `TreeQResProof Φ` compiles into a `ForallExpSpaceProof Φ` with
`clauseSpace ≤ π.strahlerSpace + 1`, `clauseSpace ≤ Nat.log2 π.leaves + 2`,
and `length ≤ 2 * π.nodeSize`. -/
def treeQRes_to_forallExpSpace {Φ : PCNF} (π : TreeQResProof Φ) :
    { b : ForallExpSpaceProof Φ //
      b.clauseSpace ≤ π.strahlerSpace + 1 ∧
      b.clauseSpace ≤ Nat.log2 π.leaves + 2 ∧
      b.length ≤ 2 * π.nodeSize } :=
  let ⟨tr, hlv, hstr, hsz⟩ := treeQRes_to_treeForallExp π
  let trp : TreeResProof (expandedCNF Φ tr.annVars tr.instantiations) :=
    ⟨tr.tree, tr.valid, tr.root_nil⟩
  let ⟨resB, hcs1, hcs2, _, hlen⟩ := treeRes_space_le_log_size trp
  let ⟨cfgB, hcLen, hcCS, _⟩ := resSpace_to_resConfig_bundle resB
  ⟨{ annVars := tr.annVars
     instantiations := tr.instantiations
     configProof := cfgB },
    by dsimp only [ForallExpSpaceProof.clauseSpace]
       have h1 : resClauseSpace resB ≤ π.strahlerSpace + 1 := by
         simpa [trp, hstr] using hcs1
       omega,
    by dsimp only [ForallExpSpaceProof.clauseSpace]
       have h2 : resClauseSpace resB ≤ Nat.log2 π.leaves + 2 := by
         have hlveq : trp.tree.leaves = π.leaves := hlv
         rw [hlveq] at hcs2; exact hcs2
       omega,
    by dsimp only [ForallExpSpaceProof.length]
       have hsz' : trp.tree.size ≤ π.nodeSize := hsz
       omega⟩

/-- **`Tree-Q-Res` Space & Leaf Lower Bounds on `equalityQBF n`:**
Every `TreeQResProof (equalityQBF n)` requires Strahler space `n ≤ π.strahlerSpace`,
exponentially many leaves `2 ^ (n - 1) ≤ π.leaves`, and `2 ^ n ≤ 2 * π.nodeSize + 1`. -/
theorem treeQRes_equalityQBF_space_lb (n : Nat) (π : TreeQResProof (equalityQBF n)) :
    n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1 := by
  obtain ⟨b, hbs, hbl, hbt⟩ := treeQRes_to_forallExpSpace π
  have hlb := (equalityQBF_totalSpace_lb n).2.2.2 b
  have hstr_eq : π.strahlerSpace = qStrahlerRank π.tree := rfl
  have hpow : 2 ^ (n - 1) ≤ π.leaves := by
    cases n with
    | zero => exact π.tree.leaves_pos
    | succ m =>
        have hpos : 1 ≤ qStrahlerRank π.tree := qStrahlerRank_pos π.tree
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
          (two_pow_qStrahlerRank_sub_one_le_leaves π.tree)
  exact ⟨by omega, hpow, by omega⟩

/-- **`Tree-Q-Res` Space & Leaf Lower Bounds on `completionQBF n` (`JMS_n`):**
Every `TreeQResProof (completionQBF n)` requires Strahler space `n ≤ π.strahlerSpace`,
exponentially many leaves `2 ^ (n - 1) ≤ π.leaves`, and `2 ^ n ≤ 2 * π.nodeSize + 1`. -/
theorem treeQRes_completionQBF_space_lb (n : Nat) (π : TreeQResProof (completionQBF n)) :
    n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1 := by
  obtain ⟨b, hbs, hbl, hbt⟩ := treeQRes_to_forallExpSpace π
  have hlb := (completionQBF_totalSpace_lb n).2.2.2 b
  have hstr_eq : π.strahlerSpace = qStrahlerRank π.tree := rfl
  have hpow : 2 ^ (n - 1) ≤ π.leaves := by
    cases n with
    | zero => exact π.tree.leaves_pos
    | succ m =>
        have hpos : 1 ≤ qStrahlerRank π.tree := qStrahlerRank_pos π.tree
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
          (two_pow_qStrahlerRank_sub_one_le_leaves π.tree)
  exact ⟨by omega, hpow, by omega⟩

/-- **`Tree-Q-Res` Total-Space & Exponential Size Lower Bounds on `kbkfPCNF n`:**
Every `TreeQResProof (kbkfPCNF n)` yields a `Q-Res` blackboard compilation with
`n + 1 ≤ totalSpace`, `n + 1 ≤ varSpace`, and `2 ^ n ≤ 3 * π.nodeSize`. -/
theorem treeQRes_kbkf_space_lb (n : Nat) (π : TreeQResProof (kbkfPCNF n)) :
    n + 1 ≤ π.toQResSpace.totalSpace ∧
    n + 1 ≤ π.toQResSpace.varSpace ∧
    2 ^ n ≤ 3 * π.nodeSize := by
  have hkb := (kbkf_totalSpace_and_exp_length_lb n).1 π.toQResSpace
  have hsp := (treeQRes_to_qResSpace_spec π).2.2
  exact ⟨hkb.1, hkb.2.1, Nat.le_trans hkb.2.2 hsp⟩

/-- **`Tree-Q-Res` Parity-Inversion Total-Space & Superpolynomial Size Bounds on `qparityPCNF n`:**
Every `TreeQResProof (qparityPCNF n)` satisfies `n + 1 ≤ π.toQResSpace.totalSpace`,
`n + 1 ≤ π.toQResSpace.varSpace`, `n + 1 ≤ π.toQResSpace.maxWidth`, and the `AC⁰`
exponential size bound `3 ^ ℓ ≤ 4 * (2 * n + 6 * π.nodeSize + 2)`. -/
theorem treeQRes_qparity_totalSpace_lb (n : Nat) (π : TreeQResProof (qparityPCNF n)) :
    n + 1 ≤ π.toQResSpace.totalSpace ∧
    n + 1 ≤ π.toQResSpace.varSpace ∧
    n + 1 ≤ π.toQResSpace.maxWidth ∧
    (∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
      3 ^ ℓ ≤ 4 * (2 * n + 6 * π.nodeSize + 2)) := by
  have hqp := qparity_totalSpace_and_length_lb n π.toQResSpace
  have hsp := (treeQRes_to_qResSpace_spec π).2.2
  refine ⟨hqp.1, hqp.2.1, hqp.2.2.1, fun hn hℓ hdeg => ?_⟩
  have h1 := hqp.2.2.2 hn hℓ hdeg
  omega


end PNP.QBFStrategyCapacitySpaceLB
