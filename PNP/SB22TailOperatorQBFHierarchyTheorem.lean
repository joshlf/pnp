/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SB22TailOperatorStrategyAndCostCore
import PNP.HeytingFPBinaryBridge

/-!
# Tail-Extension QBF Hierarchy Theorem (`Thm. 34`, `Lemmas 38–40`, `Ex. 41`) & Clocked Generators

This module completes Section 5.2 of Agnes Schleitzer and Olaf Beyersdorff (*"Classes of Hard
Formulas for QBF Resolution"*, *SAT 2022*, LIPIcs Vol. 236, Art. 5,
`https://doi.org/10.4230/LIPIcs.SAT.2022.5`; *JAIR* 77, 2023,
`https://doi.org/10.1613/jair.1.14710`) and provides physical clocked `BinaryMachine` polynomial-time
generators (`BMPolyTimeFn`) for the concrete separating QBF families:

1. **Lifting `Q-Res` to `pooledTailQBF` (`Lemma 38`, `Corollary 39`, & `[SB22-E4]`):**
   Proves `sb22_lemma38_lift_qRes_to_pooled` (`π'.size ≤ 2 * π.size`) by doubling every literal via
   `doubleClause` and simulating each `∀-Red` step on `u_j` by a two-step `∀-Red` on `v_j` then
   `u_j`, together with the formal tautology-guard witness `sb22_e4_univ_pivot_lift_tautology_blocked`
   explaining why universal-pivot `QU-Res` steps do not lift, and `sb22_corollary39_tail_qRes_lower_bound`.
2. **Short `QU-Res` Refutations (`Lemma 40`) & General Separation (`Theorem 34`):**
   Constructs `tailUnitDerivSteps` (`3 * n` universal-pivot steps deriving all `[e_i]`) and
   `stripTailNegSteps` (`n` steps stripping `¬e_0, ..., ¬e_{n-1}` from each target clause), proving
   `sb22_lemma40_tail_quRes_upper_bound` and `sb22_theorem34_tail_separates_qRes_from_quRes`.
3. **Canonical & All-Three-Singleton `Example 41` (`tl SC^{EQ}_n`):**
   Proves `sb22_example41_tlSCEQ_canonical` (`qbfTargetTotalCost = 2 ^ n`, `2 ^ n ≤ 2 * πQ.size`,
   `πU.size ≤ 11 * n + 2`) and `sb22_example41_all_three_singleton_targets` covering both remaining
   minimal singleton target sets `F₂` and `F₃` (`2 ^ (n - 1)`).
4. **Self-Delimiting `PCNF` Coding & Clocked `BMPolyTimeFn` Generators (`Type 0`):**
   Defines `encPCNFW` / `decRawPCNFW` with round-trip theorem `decRawPCNFW_encPCNFW` and proves
   `BMPolyTimeFn` for `genIlSCEQWord`, `genTlSCEQWord`, and `genEqFormulaWord`.
-/

namespace PNP.SB22TailOperatorQBFHierarchyTheorem

open PNP.QBFProofComplexityCore
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore
open PNP.SB22HardFamiliesAndTreeQResCore
open PNP.SB22ReductionlessLDQResTheoremCore
open PNP.SB22ReductionlessAndInterleavedSeparationsCore
open PNP.SB22TailOperatorStrategyAndCostCore
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

private theorem mem_prefix_of_quantOf_eq_some {P : Prefix} {v : Nat} {q : Quant}
    (h : quantOf P v = some q) : (q, v) ∈ P := by
  induction P with
  | nil => cases h
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩
      simp only [quantOf] at h
      by_cases hvw : v = w
      · subst hvw; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · simp only [hvw, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem quantOf_map_const (q : Quant) (vs : List Nat) {v : Nat} (hv : v ∈ vs) :
    quantOf (vs.map (q, ·)) v = some q := by
  induction vs with
  | nil => cases hv
  | cons a rest ih =>
      simp only [List.map_cons, quantOf]
      by_cases hva : v = a
      · simp [hva]
      · simp only [hva, ↓reduceIte]
        exact ih ((List.mem_cons.mp hv).resolve_left hva)

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      obtain ⟨ha, hnd_r⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd_r⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      exact ha ((hinj b a hfb) ▸ hb)

private theorem list_foldr_congr {α β : Type} {f g : α → β → β} {b : β} {xs : List α}
    (h : ∀ x ∈ xs, ∀ acc, f x acc = g x acc) : xs.foldr f b = xs.foldr g b := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldr_cons]
      rw [h a List.mem_cons_self, ih fun x hx acc => h x (List.mem_cons_of_mem _ hx) acc]

/-! ### `[SB22-E4]` Full Constructive Proof of Unsketched `Lemma 38` & Tautology-Guard Witness -/

private theorem qbfStepsValid_append' {allowUnivPivot : Bool} {Φ : PCNF}
    {prev : List QClause} {s₁ s₂ : List QBFResStep}
    (h₁ : qbfStepsValid allowUnivPivot Φ prev s₁ = true)
    (h₂ : qbfStepsValid allowUnivPivot Φ (prev ++ s₁.map QBFResStep.clause) s₂ = true) :
    qbfStepsValid allowUnivPivot Φ prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h₂
  | cons s rest ih =>
      simp only [List.cons_append, qbfStepsValid, Bool.and_eq_true] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      simpa [List.append_assoc] using h₂

private theorem qbfResStep_vars_in_prefix {Φ : PCNF} {prev : List QClause} {s : QBFResStep}
    (hprev : ∀ c ∈ prev, ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix)
    (hs : s.isValid false Φ prev = true) :
    ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  cases s with
  | axiomClause c =>
      simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact Φ.wf_matrix c hs.1
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some c₀ =>
          rw [hget] at hs
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
          intro l hl
          exact hprev c₀ (List.mem_of_getElem? hget) l (hs.1.2 l hl).1
  | resolve piv iL iR c =>
      dsimp only [QBFResStep.isValid] at hs
      cases hL : prev[iL]? with
      | none => rw [hL] at hs; cases hs
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hs; cases hs
          | some cR =>
              rw [hL, hR] at hs
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
              intro l hl
              rcases hs.1.2 l hl with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact hprev cL (List.mem_of_getElem? hL) l h1
              · exact hprev cR (List.mem_of_getElem? hR) l h2

/-- **SB '22 Unsketched `Lemma 38` (`[SB22-E4]` — Constructive 2-Step `v_i`-First Lifting):**
Every `Q-Res` refutation `π : QResProof ϕ*` of `tailQBF` lifts constructively to a `Q-Res`
refutation `π' : QResProof ϕ'` of `pooledTailQBF` of size `π'.size ≤ 2 * π.size`.
Consequently, `qbfTargetTotalCost Φ F ≤ 2 * π.size` (and `qbfTotalCost Φ ≤ 2 * π.size` for
`F = Φ.matrix`). -/
theorem sb22_lemma38_lift_qRes_to_pooled {Φ : PCNF} {F : List QClause} {vVars eVars : List Nat}
    {hlenV : vVars.length = (univVars Φ.qprefix).length}
    {hlenE : eVars.length = (univVars Φ.qprefix).length}
    {hndV : vVars.Nodup} {hndE : eVars.Nodup}
    {hdisjV : ∀ v ∈ vVars, v ∉ prefixVars Φ.qprefix}
    {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
    {hdisjVE : ∀ v ∈ vVars, v ∉ eVars}
    {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix}
    (π : QResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub)) :
    ∃ π' : QResProof (pooledTailQBF Φ F vVars eVars hlenV hlenE hndV hndE hdisjV hdisjE hdisjVE hF_sub),
      π'.size ≤ 2 * π.size := by
  let ϕStar := tailQBF Φ F eVars hlenE hndE hdisjE hF_sub
  let ϕ' := pooledTailQBF Φ F vVars eVars hlenV hlenE hndV hndE hdisjV hdisjE hdisjVE hF_sub
  let uVars := univVars Φ.qprefix
  have hndU : uVars.Nodup := univVars_nodup Φ.wf_prefix
  have hdisjV_star : ∀ v ∈ vVars, v ∉ prefixVars ϕStar.qprefix := fun v hv hm => by
    change v ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·)) at hm
    simp only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id',
      List.mem_append] at hm
    rcases hm with hP | hE
    · exact hdisjV v hv hP
    · exact hdisjVE v hv hE
  have hqP_star : ∀ v ∈ prefixVars Φ.qprefix, quantOf ϕStar.qprefix v = quantOf Φ.qprefix v :=
    fun v hv => quantOf_append_left hv
  have hqE_star : ∀ e ∈ eVars, quantOf ϕStar.qprefix e = some .exist := fun e he => by
    dsimp only [ϕStar, tailQBF]
    rw [quantOf_append_right (hdisjE e he)]; exact quantOf_map_const .exist eVars he
  have hqP' : ∀ v ∈ prefixVars Φ.qprefix, quantOf ϕ'.qprefix v = quantOf Φ.qprefix v := fun v hv => by
    dsimp only [ϕ', pooledTailQBF]; rw [List.append_assoc, quantOf_append_left hv]
  have hqV' : ∀ v ∈ vVars, quantOf ϕ'.qprefix v = some .univ := fun v hv => by
    dsimp only [ϕ', pooledTailQBF]
    have hv_in : v ∈ prefixVars (Φ.qprefix ++ vVars.map (Quant.univ, ·)) := by
      simp [prefixVars, List.map_map, hv]
    rw [quantOf_append_left hv_in, quantOf_append_right (hdisjV v hv)]
    exact quantOf_map_const .univ vVars hv
  have hqE' : ∀ e ∈ eVars, quantOf ϕ'.qprefix e = some .exist := fun e he => by
    dsimp only [ϕ', pooledTailQBF]
    have he_not : e ∉ prefixVars (Φ.qprefix ++ vVars.map (Quant.univ, ·)) := by
      simp only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id',
        List.mem_append, not_or]
      exact ⟨hdisjE e he, fun hv => hdisjVE e hv he⟩
    rw [quantOf_append_right he_not]; exact quantOf_map_const .exist eVars he
  -- Inductive simulation over prefixes of `π.steps`.
  have hsim : ∀ (ss : List QBFResStep) (prev : List QClause),
      (∀ c ∈ prev, ∀ l ∈ c, l.var ∈ prefixVars ϕStar.qprefix) →
      qbfStepsValid false ϕStar prev ss = true →
      ∀ (acc : List QBFResStep) (idxMap : Nat → Nat),
        qbfStepsValid false ϕ' [] acc = true →
        (∀ (r : Nat) (hr : r < prev.length),
          GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap r) =
            some (doubleClause uVars vVars (prev[r]'hr))) →
        ∃ (ext : List QBFResStep) (idxMap' : Nat → Nat),
          ext.length ≤ 2 * ss.length ∧
          qbfStepsValid false ϕ' (acc.map QBFResStep.clause) ext = true ∧
          (∀ (r : Nat) (hr : r < (prev ++ ss.map QBFResStep.clause).length),
            GetElem?.getElem? ((acc ++ ext).map QBFResStep.clause) (idxMap' r) =
              some (doubleClause uVars vVars
                (GetElem.getElem (prev ++ ss.map QBFResStep.clause) r hr))) ∧
          (∀ hss : ss ≠ [], ∃ hne : ext ≠ [],
            (ext.getLast hne).clause =
              doubleClause uVars vVars ((ss.getLast hss).clause)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev _ _ acc idxMap _ hmap
        exact ⟨[], idxMap, Nat.le_refl 0, rfl, fun r hr => by simpa using hmap r (by simpa using hr),
          fun h => False.elim (h rfl)⟩
    | cons s rest ih =>
        intro prev hprev_wf hval acc idxMap hacc_val hmap
        simp only [qbfStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hs_val, hrest_val⟩ := hval
        have hs_wf : ∀ l ∈ s.clause, l.var ∈ prefixVars ϕStar.qprefix :=
          qbfResStep_vars_in_prefix hprev_wf hs_val
        have hprev'_wf : ∀ c ∈ prev ++ [s.clause], ∀ l ∈ c, l.var ∈ prefixVars ϕStar.qprefix := by
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hprev_wf c h1
          · obtain rfl := List.mem_singleton.mp h2; exact hs_wf
        -- Emit 1 or 2 steps `stepExt` simulating `s`, ending with `doubleClause uVars vVars s.clause`!
        have hstep : ∃ stepExt : List QBFResStep,
            stepExt ≠ [] ∧ stepExt.length ≤ 2 ∧
            qbfStepsValid false ϕ' (acc.map QBFResStep.clause) stepExt = true ∧
            ∀ hne : stepExt ≠ [], (stepExt.getLast hne).clause = doubleClause uVars vVars s.clause := by
          cases s with
          | axiomClause c =>
              simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
              have hnt' : isNonTaut (doubleClause uVars vVars c) = true :=
                isNonTaut_doubleClause hndU hndV hlenV
                  (fun l hl hv => hdisjV_star l.var hv (hs_wf l hl)) hs_val.2
              refine ⟨[.axiomClause (doubleClause uVars vVars c)], List.cons_ne_nil _ _,
                by simp, ?_, fun _ => rfl⟩
              simp only [qbfStepsValid, QBFResStep.isValid, ϕ', pooledTailQBF, hnt',
                Bool.and_true, decide_eq_true_eq]
              exact List.mem_map.mpr ⟨c, hs_val.1, rfl⟩
          | resolve piv iL iR c =>
              dsimp only [QBFResStep.isValid] at hs_val
              cases hL : prev[iL]? with
              | none => rw [hL] at hs_val; cases hs_val
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hs_val; cases hs_val
                  | some cR =>
                      rw [hL, hR] at hs_val
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs_val
                      obtain ⟨⟨⟨⟨⟨⟨hpiv_q, hpL⟩, hpR⟩, hsubL⟩, hsubR⟩, hsubC⟩, hnt⟩ := hs_val
                      have hpiv_ex : quantOf ϕStar.qprefix piv = some .exist := by simpa using hpiv_q
                      have hpiv_ex' : quantOf ϕ'.qprefix piv = some .exist := by
                        have hm := mem_vars_of_quantOf_eq_some hpiv_ex
                        change piv ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·)) at hm
                        simp only [prefixVars, List.map_append, List.map_map, Function.comp_def,
                          List.map_id', List.mem_append] at hm
                        rcases hm with hP | hE
                        · rw [hqP' piv hP]; rwa [hqP_star piv hP] at hpiv_ex
                        · exact hqE' piv hE
                      have hpiv_notU : piv ∉ uVars := fun hU => by
                        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hU
                        obtain ⟨hqm, hqu⟩ := List.mem_filter.mp hq
                        have hq1 : q.1 = Quant.univ := by simpa using hqu
                        have hqu_s : quantOf Φ.qprefix piv = some .univ :=
                          quantOf_eq_some_of_mem_prefix Φ.wf_prefix (by rw [← heq, ← hq1]; exact hqm)
                        rw [hqP_star piv (mem_vars_of_quantOf_eq_some hqu_s), hqu_s] at hpiv_ex
                        cases hpiv_ex
                      have hpiv_notV : piv ∉ vVars := fun hv =>
                        hdisjV_star piv hv (mem_vars_of_quantOf_eq_some hpiv_ex)
                      have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                      have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                      have hL' : GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap iL) =
                          some (doubleClause uVars vVars cL) := by
                        have hm := hmap iL hiL_lt
                        have hge : prev[iL]'hiL_lt = cL :=
                          Option.some.inj ((List.getElem?_eq_getElem hiL_lt).symm.trans hL)
                        rwa [hge] at hm
                      have hR' : GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap iR) =
                          some (doubleClause uVars vVars cR) := by
                        have hm := hmap iR hiR_lt
                        have hge : prev[iR]'hiR_lt = cR :=
                          Option.some.inj ((List.getElem?_eq_getElem hiR_lt).symm.trans hR)
                        rwa [hge] at hm
                      have hnt' : isNonTaut (doubleClause uVars vVars c) = true :=
                        isNonTaut_doubleClause hndU hndV hlenV
                          (fun l hl hv => hdisjV_star l.var hv (hs_wf l hl)) hnt
                      refine ⟨[.resolve piv (idxMap iL) (idxMap iR) (doubleClause uVars vVars c)],
                        List.cons_ne_nil _ _, by simp, ?_, fun _ => rfl⟩
                      simp only [qbfStepsValid, QBFResStep.isValid, hL', hR', hpiv_ex',
                        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
                        hnt', Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
                      refine ⟨⟨⟨⟨mem_doubleClause_of_mem hpL, mem_doubleClause_of_mem hpR⟩, ?_⟩, ?_⟩, ?_⟩
                      · rw [List.all_eq_true]; intro q hq
                        obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp hq
                        simp only [Bool.or_eq_true, decide_eq_true_eq]
                        by_cases hlp : l = ⟨piv, true⟩
                        · subst hlp
                          rcases (mem_doubleLit_iff hndU hlenV _ q).mp hql with rfl | ⟨j, hju, _, heq_u, _⟩
                          · left; rfl
                          · have hp : uVars[j]'hju = piv := heq_u
                            exact False.elim (hpiv_notU (hp ▸ List.getElem_mem hju))
                        · right
                          have hlc : l ∈ c := by
                            have := List.all_eq_true.mp hsubL l hl
                            simp only [Bool.or_eq_true, decide_eq_true_eq] at this
                            exact this.resolve_left hlp
                          exact List.mem_flatMap.mpr ⟨l, hlc, hql⟩
                      · rw [List.all_eq_true]; intro q hq
                        obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp hq
                        simp only [Bool.or_eq_true, decide_eq_true_eq]
                        by_cases hlp : l = ⟨piv, false⟩
                        · subst hlp
                          rcases (mem_doubleLit_iff hndU hlenV _ q).mp hql with rfl | ⟨j, hju, _, heq_u, _⟩
                          · left; rfl
                          · have hp : uVars[j]'hju = piv := heq_u
                            exact False.elim (hpiv_notU (hp ▸ List.getElem_mem hju))
                        · right
                          have hlc : l ∈ c := by
                            have := List.all_eq_true.mp hsubR l hl
                            simp only [Bool.or_eq_true, decide_eq_true_eq] at this
                            exact this.resolve_left hlp
                          exact List.mem_flatMap.mpr ⟨l, hlc, hql⟩
                      · rw [List.all_eq_true]; intro q hq
                        obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp hq
                        have hls := List.all_eq_true.mp hsubC l hl
                        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hls ⊢
                        have hq_ne : ∀ b : Bool, l ≠ ⟨piv, b⟩ → q ≠ ⟨piv, b⟩ := fun b hne heq => by
                          rcases (mem_doubleLit_iff hndU hlenV l q).mp hql with rfl | ⟨j, _, hjv, _, rfl⟩
                          · exact hne heq
                          · exact hpiv_notV (by
                              have := congrArg QLit.var heq; dsimp at this
                              rw [← this]; exact List.getElem_mem hjv)
                        rcases hls with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
                        · left; exact ⟨List.mem_flatMap.mpr ⟨l, hl1, hql⟩, hq_ne true hne1⟩
                        · right; exact ⟨List.mem_flatMap.mpr ⟨l, hl2, hql⟩, hq_ne false hne2⟩
          | univRed u idx c =>
              dsimp only [QBFResStep.isValid] at hs_val
              cases hget : prev[idx]? with
              | none => rw [hget] at hs_val; cases hs_val
              | some c₀ =>
                  rw [hget] at hs_val
                  simp only [Bool.and_eq_true] at hs_val
                  obtain ⟨⟨⟨⟨hu_q, hlev_ok⟩, hsub0⟩, hsubC⟩, hnt⟩ := hs_val
                  have hu_univ_star : quantOf ϕStar.qprefix u = some .univ := by simpa using hu_q
                  have hu_P : u ∈ prefixVars Φ.qprefix := by
                    have hm := mem_vars_of_quantOf_eq_some hu_univ_star
                    change u ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·)) at hm
                    simp only [prefixVars, List.map_append, List.map_map, Function.comp_def,
                      List.map_id', List.mem_append] at hm
                    rcases hm with hP | hE
                    · exact hP
                    · rw [hqE_star u hE] at hu_univ_star; cases hu_univ_star
                  have hu_univ : quantOf Φ.qprefix u = some .univ := by rwa [hqP_star u hu_P] at hu_univ_star
                  have hu_mem : u ∈ uVars := by
                    have hm := mem_prefix_of_quantOf_eq_some hu_univ
                    exact List.mem_map.mpr ⟨(.univ, u), List.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩
                  obtain ⟨j, hju, hget_u⟩ := List.getElem_of_mem hu_mem
                  have hjv : j < vVars.length := by dsimp only [uVars] at hju; omega
                  let v := vVars[j]'hjv
                  -- Core `[SB22-E4]` invariant: no tail variable `e ∈ eVars` occurs in `c₀`!
                  have hc0_no_e : ∀ l ∈ c₀, l.var ∉ eVars := fun l hl he => by
                    have hle_ok := List.all_eq_true.mp hlev_ok l hl
                    rw [hqE_star l.var he] at hle_ok
                    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hle_ok
                    have h1 : levelOf ϕStar.qprefix u < Φ.qprefix.length := by
                      dsimp only [ϕStar, tailQBF]; rw [levelOf_append_left hu_P]
                      exact levelOf_lt_length_iff_mem_vars.mpr hu_P
                    have h2 : Φ.qprefix.length ≤ levelOf ϕStar.qprefix l.var := by
                      dsimp only [ϕStar, tailQBF]; rw [levelOf_append_right (hdisjE l.var he)]; omega
                    omega
                  have hc0_in_P : ∀ l ∈ c₀, l.var ∈ prefixVars Φ.qprefix := fun l hl => by
                    have hm := hprev_wf c₀ (List.mem_of_getElem? hget) l hl
                    change l.var ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·)) at hm
                    simp only [prefixVars, List.map_append, List.map_map, Function.comp_def,
                      List.map_id', List.mem_append] at hm
                    exact hm.resolve_right (hc0_no_e l hl)
                  have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
                  have hget' : GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap idx) =
                      some (doubleClause uVars vVars c₀) := by
                    have hm := hmap idx hidx_lt
                    have hge : prev[idx]'hidx_lt = c₀ :=
                      Option.some.inj ((List.getElem?_eq_getElem hidx_lt).symm.trans hget)
                    rwa [hge] at hm
                  let c_mid := (doubleClause uVars vVars c₀).filter fun q => decide (q.var ≠ v)
                  have hnt0 : isNonTaut (doubleClause uVars vVars c₀) = true := by
                    -- Note: `c₀` is non-taut? Actually `c_mid` only needs `isNonTaut`! Wait: `prev` might
                    -- contain only non-taut clauses; prove `isNonTaut c_mid` via `c₀` or `doubleClause c`!
                    -- Actually EVERY literal of `c_mid` either has `q.var = u` or belongs to `doubleClause c`!
                    -- Wait: if `u` appeared both positively and negatively in `c₀`, `c₀` would be tautologous!
                    -- Better: prove `isNonTaut c₀` from `hacc_val` (`doubleClause c₀ ∈ acc.map clause`)!
                    have hmem_acc := List.mem_of_getElem? hget'
                    obtain ⟨st, hst_mem, hst_cl⟩ := List.mem_map.mp hmem_acc
                    have hnt_st : ∀ (P : List QClause) (xs : List QBFResStep),
                        qbfStepsValid false ϕ' P xs = true → ∀ st ∈ xs, isNonTaut st.clause = true := by
                      intro P xs; induction xs generalizing P with
                      | nil => intro _ _ h; cases h
                      | cons a as iha =>
                          intro hv' st' hst'
                          simp only [qbfStepsValid, Bool.and_eq_true] at hv'
                          rcases List.mem_cons.mp hst' with rfl | hrest'
                          · cases st' with
                            | axiomClause _ =>
                                have h1 := hv'.1
                                simp only [QBFResStep.isValid, Bool.and_eq_true] at h1
                                exact h1.2
                            | univRed _ i _ =>
                                have h1 := hv'.1; dsimp only [QBFResStep.isValid] at h1
                                cases hm' : P[i]? with
                                | none => rw [hm'] at h1; cases h1
                                | some _ => rw [hm'] at h1; simp only [Bool.and_eq_true] at h1; exact h1.2
                            | resolve _ iL iR _ =>
                                have h1 := hv'.1; dsimp only [QBFResStep.isValid] at h1
                                cases hmL : P[iL]? with
                                | none => rw [hmL] at h1; cases h1
                                | some _ =>
                                    cases hmR : P[iR]? with
                                    | none => rw [hmL, hmR] at h1; cases h1
                                    | some _ => rw [hmL, hmR] at h1; simp only [Bool.and_eq_true] at h1; exact h1.2
                          · exact iha _ hv'.2 st' hrest'
                    rw [← hst_cl]; exact hnt_st [] acc hacc_val st hst_mem
                  have hnt_mid : isNonTaut c_mid = true :=
                    isNonTaut_of_subset (fun q hq => (List.mem_filter.mp hq).1) hnt0
                  have hnt_c' : isNonTaut (doubleClause uVars vVars c) = true :=
                    isNonTaut_doubleClause hndU hndV hlenV
                      (fun l hl hv => hdisjV_star l.var hv (hs_wf l hl)) hnt
                  -- Step A: `∀-Red` on `v = vVars[j]` from `doubleClause c₀` to `c_mid`.
                  have hstepA : (QBFResStep.univRed v (idxMap idx) c_mid).isValid false ϕ'
                      (acc.map QBFResStep.clause) = true := by
                    simp only [QBFResStep.isValid, hget', hqV' v (List.getElem_mem hjv),
                      beq_self_eq_true, Bool.true_and, hnt_mid, Bool.and_true, Bool.and_eq_true]
                    refine ⟨⟨?_, ?_⟩, ?_⟩
                    · rw [List.all_eq_true]; intro q hq
                      obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp hq
                      rcases (mem_doubleLit_iff hndU hlenV l q).mp hql with rfl | ⟨k, _, hkv, _, rfl⟩
                      · have hqP_in := hc0_in_P q hl
                        have h1 : levelOf ϕ'.qprefix q.var < Φ.qprefix.length := by
                          dsimp only [ϕ', pooledTailQBF]; rw [List.append_assoc, levelOf_append_left hqP_in]
                          exact levelOf_lt_length_iff_mem_vars.mpr hqP_in
                        have h2 : Φ.qprefix.length ≤ levelOf ϕ'.qprefix v := by
                          dsimp only [ϕ', pooledTailQBF]
                          rw [List.append_assoc, levelOf_append_right (hdisjV v (List.getElem_mem hjv))]; omega
                        simp [show levelOf ϕ'.qprefix q.var < levelOf ϕ'.qprefix v from by omega]
                      · simp [hqV' _ (List.getElem_mem hkv)]
                    · rw [List.all_eq_true]; intro q hq
                      simp only [Bool.or_eq_true, decide_eq_true_eq]
                      by_cases hqv : q.var = v
                      · left; exact hqv
                      · right; exact List.mem_filter.mpr ⟨hq, decide_eq_true hqv⟩
                    · rw [List.all_eq_true]; intro q hq
                      obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
                      simp [hq1, of_decide_eq_true hq2]
                  -- Step B: `∀-Red` on `u` from `c_mid` (at index `acc.length`) to `doubleClause c`.
                  have hget_mid :
                      GetElem?.getElem? ((acc.map QBFResStep.clause) ++ [c_mid]) acc.length = some c_mid := by
                    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
                  have hstepB : (QBFResStep.univRed u acc.length (doubleClause uVars vVars c)).isValid
                      false ϕ' ((acc.map QBFResStep.clause) ++ [c_mid]) = true := by
                    simp only [QBFResStep.isValid, hget_mid, hqP' u hu_P, hu_univ,
                      beq_self_eq_true, Bool.true_and, hnt_c', Bool.and_true, Bool.and_eq_true]
                    refine ⟨⟨?_, ?_⟩, ?_⟩
                    · rw [List.all_eq_true]; intro q hq
                      obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
                      rcases (mem_doubleLit_iff hndU hlenV l q).mp hql with rfl | ⟨k, _, hkv, _, rfl⟩
                      · have hqP_in := hc0_in_P q hl
                        have h1 := List.all_eq_true.mp hlev_ok q hl
                        have hql_eq : quantOf ϕ'.qprefix q.var = quantOf ϕStar.qprefix q.var := by
                          rw [hqP' q.var hqP_in, hqP_star q.var hqP_in]
                        have hlv_l : levelOf ϕ'.qprefix q.var = levelOf ϕStar.qprefix q.var := by
                          dsimp only [ϕ', pooledTailQBF, ϕStar, tailQBF]
                          rw [List.append_assoc, levelOf_append_left hqP_in, levelOf_append_left hqP_in]
                        have hlv_u : levelOf ϕ'.qprefix u = levelOf ϕStar.qprefix u := by
                          dsimp only [ϕ', pooledTailQBF, ϕStar, tailQBF]
                          rw [List.append_assoc, levelOf_append_left hu_P, levelOf_append_left hu_P]
                        rwa [hql_eq, hlv_l, hlv_u]
                      · simp [hqV' _ (List.getElem_mem hkv)]
                    · rw [List.all_eq_true]; intro q hq
                      obtain ⟨hq0, hq_nev⟩ := List.mem_filter.mp hq
                      have hq_nev' : q.var ≠ v := of_decide_eq_true hq_nev
                      obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp hq0
                      simp only [Bool.or_eq_true, decide_eq_true_eq]
                      by_cases hlu : l.var = u
                      · rcases (mem_doubleLit_iff hndU hlenV l q).mp hql with rfl | ⟨k, hku, hkv, heq_u, rfl⟩
                        · left; exact hlu
                        · exfalso
                          have hfin : (⟨k, hku⟩ : Fin uVars.length) = ⟨j, hju⟩ :=
                            List.nodup_iff_injective_getElem.mp hndU (heq_u.trans (hlu.trans hget_u.symm))
                          have hkj : k = j := congrArg Fin.val hfin
                          subst hkj; exact hq_nev' rfl
                      · right
                        have hlc : l ∈ c := by
                          have := List.all_eq_true.mp hsub0 l hl
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at this
                          exact this.resolve_left hlu
                        exact List.mem_flatMap.mpr ⟨l, hlc, hql⟩
                    · rw [List.all_eq_true]; intro q hq
                      obtain ⟨l, hl, hql⟩ := List.mem_flatMap.mp hq
                      have hlc := List.all_eq_true.mp hsubC l hl
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlc ⊢
                      rcases (mem_doubleLit_iff hndU hlenV l q).mp hql with rfl | ⟨k, hku, hkv, heq_u, rfl⟩
                      · refine ⟨List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨q, hlc.1, self_mem_doubleLit _ _ _⟩,
                          decide_eq_true fun h => hdisjV v (List.getElem_mem hjv) (h ▸ hc0_in_P q hlc.1)⟩, hlc.2⟩
                      · have hne_kj : k ≠ j := fun h => by
                          subst h; exact hlc.2 (heq_u.symm.trans hget_u)
                        have hne_vk : vVars[k]'hkv ≠ v := fun h => by
                          have hfin : (⟨k, hkv⟩ : Fin vVars.length) = ⟨j, hjv⟩ :=
                            List.nodup_iff_injective_getElem.mp hndV h
                          exact hne_kj (congrArg Fin.val hfin)
                        have hne_vu : vVars[k]'hkv ≠ u := fun h =>
                          hdisjV _ (List.getElem_mem hkv) (h ▸ hu_P)
                        exact ⟨List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l, hlc.1, hql⟩,
                          decide_eq_true hne_vk⟩, hne_vu⟩
                  refine ⟨[.univRed v (idxMap idx) c_mid,
                    .univRed u acc.length (doubleClause uVars vVars c)],
                    List.cons_ne_nil _ _, by simp, ?_, fun _ => rfl⟩
                  simp only [qbfStepsValid, QBFResStep.clause, hstepA, hstepB, Bool.and_true]
        obtain ⟨stepExt, hstep_ne, hstep_len, hstep_val, hstep_last⟩ := hstep
        let idxMap1 : Nat → Nat := fun r =>
          if r = prev.length then acc.length + stepExt.length - 1 else idxMap r
        have hacc1_val : qbfStepsValid false ϕ' [] (acc ++ stepExt) = true := by
          refine qbfStepsValid_append' hacc_val ?_
          simpa using hstep_val
        have hmap1 : ∀ (r : Nat) (hr : r < (prev ++ [s.clause]).length),
            GetElem?.getElem? ((acc ++ stepExt).map QBFResStep.clause) (idxMap1 r) =
              some (doubleClause uVars vVars
                (GetElem.getElem (prev ++ [s.clause]) r hr)) := by
          intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrp : r = prev.length
          · subst hrp
            have hlt_s : 0 < stepExt.length := List.length_pos_of_ne_nil hstep_ne
            have hidx_eq : idxMap1 prev.length = acc.length + stepExt.length - 1 := by simp [idxMap1]
            rw [hidx_eq, List.map_append, List.getElem?_append_right (by simp; omega)]
            have hsub : acc.length + stepExt.length - 1 - (acc.map QBFResStep.clause).length =
                stepExt.length - 1 := by simp; omega
            rw [hsub, List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
            have hgl : stepExt[stepExt.length - 1]'(by omega) = stepExt.getLast hstep_ne :=
              (List.getLast_eq_getElem hstep_ne).symm
            rw [hgl, hstep_last hstep_ne]
            have hget_rhs : GetElem.getElem (prev ++ [s.clause]) prev.length (by simp) = s.clause := by
              rw [List.getElem_append_right (Nat.le_refl _)]; simp
            rw [hget_rhs]
          · have hr_lt : r < prev.length := by omega
            have hidx_eq : idxMap1 r = idxMap r := by simp [idxMap1, hrp]
            have hm := hmap r hr_lt
            have hidx_lt : idxMap r < (acc.map QBFResStep.clause).length :=
              (List.getElem?_eq_some_iff.mp hm).1
            rw [hidx_eq, List.map_append, List.getElem?_append_left hidx_lt, hm,
              List.getElem_append_left hr_lt]
        obtain ⟨extRest, idxMap', hlen_rest, hval_rest, hmap_rest, hlast_rest⟩ :=
          ih (prev ++ [s.clause]) hprev'_wf hrest_val (acc ++ stepExt) idxMap1 hacc1_val hmap1
        refine ⟨stepExt ++ extRest, idxMap', by simp; omega, ?_, ?_, fun _ => ?_⟩
        · refine qbfStepsValid_append' hstep_val ?_
          simpa [List.map_append, List.append_assoc] using hval_rest
        · intro r hr
          have h1 := hmap_rest r (by simpa [List.append_assoc] using hr)
          have heq_l : (prev ++ [s.clause]) ++ rest.map QBFResStep.clause =
              prev ++ (s :: rest).map QBFResStep.clause := by simp [List.append_assoc]
          have heq_a : (acc ++ stepExt) ++ extRest = acc ++ (stepExt ++ extRest) := List.append_assoc _ _ _
          rw [heq_a] at h1
          simpa [heq_l] using h1
        · cases rest with
          | nil =>
              have hext_nil : extRest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_rest)
              subst hext_nil
              refine ⟨by simpa using hstep_ne, ?_⟩
              simpa using hstep_last hstep_ne
          | cons s2 rest2 =>
              obtain ⟨hne_r, hgl_r⟩ := hlast_rest (List.cons_ne_nil s2 rest2)
              refine ⟨List.append_ne_nil_of_right_ne_nil _ hne_r, ?_⟩
              rw [List.getLast_append_of_ne_nil _ hne_r, hgl_r]
              rfl
  obtain ⟨ext, _, hlen_ext, hval_ext, _, hlast_ext⟩ :=
    hsim π.steps [] (fun _ h => by cases h) π.valid [] id rfl (fun _ h => by cases h)
  obtain ⟨hne_ext, hgl_ext⟩ := hlast_ext π.nonempty
  refine ⟨{ steps := ext, valid := hval_ext, nonempty := hne_ext, last_nil := ?_ }, hlen_ext⟩
  rw [hgl_ext, π.last_nil]; rfl

/-- **`[SB22-E4]` Formal Tautology-Guard Witness Blocking Universal-Pivot `QU-Res` Lift:**
Resolving the lifted tail clauses `{u_0, v_0, e_0}` and `{¬u_0, ¬v_0, e_0}` on universal pivot `u_0`
forces BOTH `⟨v_0, true⟩` and `⟨v_0, false⟩` into any candidate resolvent `c`, making `c`
tautological (`isNonTaut c = false`) and hence rejected by `QBFResStep.isValid true`. -/
theorem sb22_e4_univ_pivot_lift_tautology_blocked :
    let cL : QClause := [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩]
    let cR : QClause := [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩]
    ∀ c : QClause,
      cL.all (fun l => decide (l = ⟨0, true⟩) || decide (l ∈ c)) = true →
      cR.all (fun l => decide (l = ⟨0, false⟩) || decide (l ∈ c)) = true →
      isNonTaut c = false := by
  intro cL cR c hL hR
  have hvp : (⟨1, true⟩ : QLit) ∈ c := by
    have h1 := List.all_eq_true.mp hL ⟨1, true⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1.resolve_left (by decide)
  have hvn : (⟨1, false⟩ : QLit) ∈ c := by
    have h1 := List.all_eq_true.mp hR ⟨1, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1.resolve_left (by decide)
  have htaut : isTautology c = true :=
    List.any_eq_true.mpr ⟨⟨1, true⟩, hvp, decide_eq_true hvn⟩
  simp [isNonTaut, htaut]

/-- **SB '22 Corollary 39 (`Q-Res` Hardness of `tailQBF`):**
Every `Q-Res` refutation `π : QResProof ϕ*` of `tailQBF Φ F eVars` requires
`qbfTargetTotalCost Φ F ≤ 2 * π.size` (and `qbfTotalCost Φ ≤ 2 * π.size` for `F = Φ.matrix`). -/
theorem sb22_corollary39_tail_qRes_lower_bound {Φ : PCNF} {F : List QClause} {eVars : List Nat}
    {hlenE : eVars.length = (univVars Φ.qprefix).length}
    {hndE : eVars.Nodup}
    {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
    {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix}
    (hfal : evalPCNF Φ = false)
    (π : QResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub)) :
    qbfTargetTotalCost Φ F ≤ 2 * π.size := by
  -- Allocate fresh `vVars` strictly above all variables in `Φ.qprefix` and `eVars`.
  let M := (prefixVars Φ.qprefix ++ eVars).foldr max 0 + 1
  let n := (univVars Φ.qprefix).length
  let vVars : List Nat := (List.range n).map (fun i => M + i)
  have hle_M : ∀ x ∈ prefixVars Φ.qprefix ++ eVars, x < M := by
    have hgen : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0 := by
      intro xs x hx; induction xs with
      | nil => cases hx
      | cons a rest ih =>
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)
    intro x hx; have := hgen _ x hx; dsimp only [M]; omega
  have hlenV : vVars.length = n := by simp [vVars]
  have hndV : vVars.Nodup := nodup_map_of_inj List.nodup_range (fun _ _ h => by omega)
  have hdisjV : ∀ v ∈ vVars, v ∉ prefixVars Φ.qprefix := fun v hv hm => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have := hle_M _ (List.mem_append_left _ hm); omega
  have hdisjVE : ∀ v ∈ vVars, v ∉ eVars := fun v hv hm => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have := hle_M _ (List.mem_append_right _ hm); omega
  obtain ⟨π', hsz'⟩ := sb22_lemma38_lift_qRes_to_pooled (vVars := vVars) (hlenV := hlenV)
    (hndV := hndV) (hdisjV := hdisjV) (hdisjVE := hdisjVE) π
  have hlb := (sb22_lemma37_repaired (vVars := vVars) (hlenV := hlenV)
    (hndV := hndV) (hdisjV := hdisjV) (hdisjVE := hdisjVE) hfal).2.2 π'.toQURes
  exact Nat.le_trans hlb hsz'

/-! ### `Lemma 40` (`QU-Res` Upper Bound for `ϕ*`) & `Theorem 34` (General Tail Separation) -/

/-- Phase 1 of `Lemma 40`: derive all `n` unit clauses `[⟨e_i, true⟩]` in `3 * n` `QU-Res` steps
via universal-pivot resolution on `u_i` (Figure 5). -/
def tailUnitDerivSteps (uVars eVars : List Nat) (base : Nat) : List QBFResStep :=
  match uVars, eVars with
  | u :: us, e :: es =>
      [.axiomClause [⟨u, true⟩, ⟨e, true⟩],
       .axiomClause [⟨u, false⟩, ⟨e, true⟩],
       .resolve u base (base + 1) [⟨e, true⟩]] ++
      tailUnitDerivSteps us es (base + 3)
  | _, _ => []

/-- Phase 2 helper: strip `¬e_0, ..., ¬e_{n-1}` from `c ++ eVars.map (⟨·, false⟩)` using the
unit clauses `[⟨e_k, true⟩]` sitting at indices `3 * k + 2`. -/
def stripTailNegSteps (c : QClause) (eVars : List Nat) (k idxCur : Nat) : List QBFResStep :=
  match eVars with
  | [] => []
  | e :: es =>
      .resolve e (3 * k + 2) idxCur (c ++ es.map fun x => ⟨x, false⟩) ::
      stripTailNegSteps c es (k + 1) (idxCur + 1)

private theorem tailUnitDerivSteps_length : ∀ (us es : List Nat) (base : Nat),
    us.length = es.length → (tailUnitDerivSteps us es base).length = 3 * us.length
  | [], [], _, _ => rfl
  | _ :: us, _ :: es, base, h => by
      simp only [tailUnitDerivSteps, List.length_append, List.length_cons, List.length_nil,
        tailUnitDerivSteps_length us es (base + 3) (Nat.succ.inj h)]
      omega
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

private theorem stripTailNegSteps_length (c : QClause) (es : List Nat) (k idxCur : Nat) :
    (stripTailNegSteps c es k idxCur).length = es.length := by
  induction es generalizing k idxCur with
  | nil => rfl
  | cons _ rest ih => simp [stripTailNegSteps, ih]

private theorem tailUnitDerivSteps_valid {Φ : PCNF} {F : List QClause} {eVars : List Nat}
    {hlenE : eVars.length = (univVars Φ.qprefix).length}
    {hndE : eVars.Nodup}
    {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
    {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix} :
    let ϕStar := tailQBF Φ F eVars hlenE hndE hdisjE hF_sub
    let steps := tailUnitDerivSteps (univVars Φ.qprefix) eVars 0
    qbfStepsValid true ϕStar [] steps = true ∧
    ∀ (k : Nat) (hk : k < eVars.length),
      GetElem?.getElem? (steps.map QBFResStep.clause) (3 * k + 2) = some [⟨eVars[k]'hk, true⟩] := by
  let ϕStar := tailQBF Φ F eVars hlenE hndE hdisjE hF_sub
  have hgen : ∀ (us es : List Nat) (prev : List QClause),
      us.length = es.length →
      (∀ p ∈ List.zip us es, p ∈ List.zip (univVars Φ.qprefix) eVars) →
      qbfStepsValid true ϕStar prev (tailUnitDerivSteps us es prev.length) = true ∧
      ∀ (k : Nat) (hk : k < es.length),
        GetElem?.getElem?
            (prev ++ (tailUnitDerivSteps us es prev.length).map QBFResStep.clause)
            (prev.length + 3 * k + 2) =
          some [⟨es[k]'hk, true⟩] := by
    intro us
    induction us with
    | nil =>
        intro es prev hlen _
        cases es with
        | nil => exact ⟨rfl, fun _ hk => by cases hk⟩
        | cons _ _ => cases hlen
    | cons u us' ih =>
        intro es prev hlen hsub
        cases es with
        | nil => cases hlen
        | cons e es' =>
            have hp_zip : (u, e) ∈ List.zip (univVars Φ.qprefix) eVars := hsub (u, e) List.mem_cons_self
            have hu_mem : u ∈ univVars Φ.qprefix := (List.of_mem_zip hp_zip).1
            have he_mem : e ∈ eVars := (List.of_mem_zip hp_zip).2
            have hu_var : u ∈ prefixVars Φ.qprefix := by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu_mem
              exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩
            have hne_ue : u ≠ e := fun h => hdisjE e he_mem (h ▸ hu_var)
            have hnt_p : isNonTaut [⟨u, true⟩, ⟨e, true⟩] = true := by
              cases ht : isTautology [⟨u, true⟩, ⟨e, true⟩] with
              | false => simp [isNonTaut, ht]
              | true =>
                  exfalso; obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp ht
                  have hcm := of_decide_eq_true hc
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hcm
                  rcases hl with rfl | rfl <;> rcases hcm with h | h <;> cases h
            have hnt_n : isNonTaut [⟨u, false⟩, ⟨e, true⟩] = true := by
              cases ht : isTautology [⟨u, false⟩, ⟨e, true⟩] with
              | false => simp [isNonTaut, ht]
              | true =>
                  exfalso; obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp ht
                  have hcm := of_decide_eq_true hc
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hcm
                  rcases hl with rfl | rfl <;> rcases hcm with h | h
                  · cases h
                  · exact hne_ue (congrArg QLit.var h)
                  · exact hne_ue (congrArg QLit.var h).symm
                  · cases h
            have hpos_m : [⟨u, true⟩, ⟨e, true⟩] ∈ ϕStar.matrix :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u, e), hp_zip, List.mem_cons_self⟩)
            have hneg_m : [⟨u, false⟩, ⟨e, true⟩] ∈ ϕStar.matrix :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u, e), hp_zip,
                List.mem_cons_of_mem _ List.mem_cons_self⟩)
            let b := prev.length
            let s3 : List QBFResStep :=
              [.axiomClause [⟨u, true⟩, ⟨e, true⟩],
               .axiomClause [⟨u, false⟩, ⟨e, true⟩],
               .resolve u b (b + 1) [⟨e, true⟩]]
            have hu_in_star : u ∈ prefixVars ϕStar.qprefix := by
              change u ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·))
              simp [prefixVars, hu_var]
            have hs3_val : qbfStepsValid true ϕStar prev s3 = true := by
              dsimp only [s3, qbfStepsValid, QBFResStep.clause]
              have h0 : (QBFResStep.axiomClause [⟨u, true⟩, ⟨e, true⟩]).isValid true ϕStar prev = true := by
                simp [QBFResStep.isValid, hpos_m, hnt_p]
              have h1 : (QBFResStep.axiomClause [⟨u, false⟩, ⟨e, true⟩]).isValid true ϕStar
                  (prev ++ [[⟨u, true⟩, ⟨e, true⟩]]) = true := by
                simp [QBFResStep.isValid, hneg_m, hnt_n]
              let p2 := (prev ++ [[⟨u, true⟩, ⟨e, true⟩]]) ++ [[⟨u, false⟩, ⟨e, true⟩]]
              have hp2_0 : p2[b]? = some [⟨u, true⟩, ⟨e, true⟩] := by
                rw [List.getElem?_append_left (by simp [b]), List.getElem?_append_right (Nat.le_refl b)]
                simp [b]
              have hp2_1 : p2[b + 1]? = some [⟨u, false⟩, ⟨e, true⟩] := by
                rw [List.getElem?_append_right (by simp [b])]; simp [b]
              have h2 : (QBFResStep.resolve u b (b + 1) [⟨e, true⟩]).isValid true ϕStar p2 = true := by
                simp only [QBFResStep.isValid, hp2_0, hp2_1, ↓reduceIte, hu_in_star, decide_true,
                  Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, by simp⟩, by simp⟩, ?_⟩,
                  by simp [isNonTaut, isTautology]⟩
                rw [List.all_eq_true]; intro q hq
                obtain rfl := List.mem_singleton.mp hq
                simp only [Bool.or_eq_true, Bool.and_eq_true]
                left
                exact ⟨decide_eq_true (List.mem_cons_of_mem _ List.mem_cons_self),
                  decide_eq_true fun h => hne_ue (congrArg QLit.var h).symm⟩
              dsimp only [p2] at h2
              simp only [h0, h1, h2, Bool.and_true]
            let prev' := prev ++ s3.map QBFResStep.clause
            have hprev'_len : prev'.length = b + 3 := by simp [prev', s3, b]
            obtain ⟨hih_val, hih_get⟩ := ih es' prev' (Nat.succ.inj hlen)
              (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
            rw [hprev'_len] at hih_val hih_get
            refine ⟨qbfStepsValid_append' hs3_val hih_val, fun k hk => ?_⟩
            have heq_l : prev ++ (tailUnitDerivSteps (u :: us') (e :: es') b).map QBFResStep.clause =
                prev' ++ (tailUnitDerivSteps us' es' (b + 3)).map QBFResStep.clause := by
              simp [tailUnitDerivSteps, prev', s3, List.append_assoc]
            rw [heq_l]
            cases k with
            | zero =>
                rw [List.getElem?_append_left (by simp [prev', s3, b])]
                dsimp only [prev', s3]
                rw [List.getElem?_append_right (by simp)]
                have hsub0 : b + 3 * 0 + 2 - prev.length = 2 := by dsimp only [b]; omega
                rw [hsub0]; rfl
            | succ k' =>
                have hk' : k' < es'.length := Nat.lt_of_succ_lt_succ hk
                have hidx : b + 3 * (k' + 1) + 2 = (b + 3) + 3 * k' + 2 := by omega
                rw [hidx]
                exact hih_get k' hk'
  have h := hgen (univVars Φ.qprefix) eVars [] hlenE.symm (fun _ h => h)
  simpa using h

private theorem stripTailNegSteps_valid {Φ : PCNF} {F : List QClause} {eVars : List Nat}
    {hlenE : eVars.length = (univVars Φ.qprefix).length}
    {hndE : eVars.Nodup}
    {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
    {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix}
    (c : QClause) (hc_wf : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) (hc_nt : isNonTaut c = true) :
    ∀ (es : List Nat) (k : Nat) (prev : List QClause) (hprev_ne : prev ≠ []),
      (∀ (i : Nat) (hi : i < es.length), prev[3 * (k + i) + 2]? = some [⟨es[i]'hi, true⟩]) →
      (∀ e ∈ es, e ∈ eVars) → es.Nodup →
      prev.getLast hprev_ne = c ++ es.map (fun x => ⟨x, false⟩) →
      qbfStepsValid true (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub) prev
          (stripTailNegSteps c es k (prev.length - 1)) = true ∧
      ∀ hne : prev ++ (stripTailNegSteps c es k (prev.length - 1)).map QBFResStep.clause ≠ [],
        (prev ++ (stripTailNegSteps c es k (prev.length - 1)).map QBFResStep.clause).getLast hne = c := by
  let ϕStar := tailQBF Φ F eVars hlenE hndE hdisjE hF_sub
  intro es
  induction es with
  | nil =>
      intro k prev hprev_ne _ _ _ hlast
      refine ⟨rfl, fun _ => ?_⟩
      simpa [stripTailNegSteps] using hlast
  | cons e es' ih =>
      intro k prev hprev_ne hunits hsub hnd_es hlast
      obtain ⟨he_notin, hnd_es'⟩ := List.nodup_cons.mp hnd_es
      have he_mem : e ∈ eVars := hsub e List.mem_cons_self
      have he_var : e ∈ prefixVars ϕStar.qprefix := by
        change e ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·))
        simp [prefixVars, List.map_map, he_mem]
      have hnt_next : isNonTaut (c ++ es'.map fun x => ⟨x, false⟩) = true := by
        refine isNonTaut_append_disjoint hc_nt ?_ fun l₁ hl₁ l₂ hl₂ heq => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl₂
          have hxeq : l₁.var = x := heq
          exact hdisjE x (hsub x (List.mem_cons_of_mem _ hx)) (hxeq ▸ hc_wf l₁ hl₁)
        cases ht : isTautology (es'.map fun x => ⟨x, false⟩) with
        | false => simp [isNonTaut, ht]
        | true =>
            exfalso; obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp ht
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
            obtain ⟨_, _, hx⟩ := List.mem_map.mp (of_decide_eq_true hc)
            cases congrArg QLit.sign hx
      have hpos_unit : prev[3 * k + 2]? = some [⟨e, true⟩] := by
        simpa using hunits 0 (Nat.zero_lt_succ _)
      have hcur : prev[prev.length - 1]? = some (c ++ ⟨e, false⟩ :: es'.map fun x => ⟨x, false⟩) := by
        have hpos : 0 < prev.length := List.length_pos_of_ne_nil hprev_ne
        rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hprev_ne, hlast]; rfl
      have hstep0 : (QBFResStep.resolve e (3 * k + 2) (prev.length - 1)
          (c ++ es'.map fun x => ⟨x, false⟩)).isValid true ϕStar prev = true := by
        simp only [QBFResStep.isValid, hpos_unit, hcur, ↓reduceIte, he_var, decide_true,
          Bool.true_and, hnt_next, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨List.mem_cons_self, List.mem_append_right _ List.mem_cons_self⟩, by simp⟩, ?_⟩, ?_⟩
        · rw [List.all_eq_true]; intro l hl
          rcases List.mem_append.mp hl with h1 | h2
          · simp [List.mem_append_left _ h1]
          · rcases List.mem_cons.mp h2 with rfl | h3
            · simp
            · simp [List.mem_append_right _ h3]
        · rw [List.all_eq_true]; intro l hl
          simp only [Bool.or_eq_true, Bool.and_eq_true]
          right
          rcases List.mem_append.mp hl with h1 | h2
          · exact ⟨decide_eq_true (List.mem_append_left _ h1),
              decide_eq_true fun heq => hdisjE e he_mem (by
                have hv := congrArg QLit.var heq; dsimp at hv; rw [← hv]; exact hc_wf l h1)⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
            exact ⟨decide_eq_true (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))),
              decide_eq_true fun heq => he_notin (by
                have := congrArg QLit.var heq; dsimp at this; rw [← this]; exact hx)⟩
      let nextC := c ++ es'.map fun x => ⟨x, false⟩
      let prev' := prev ++ [nextC]
      have hprev'_ne : prev' ≠ [] := List.append_ne_nil_of_left_ne_nil hprev_ne _
      have hunits' : ∀ (i : Nat) (hi : i < es'.length),
          prev'[3 * (k + 1 + i) + 2]? = some [⟨es'[i]'hi, true⟩] := by
        intro i hi
        have hu := hunits (i + 1) (Nat.succ_lt_succ hi)
        have hidx_eq : 3 * (k + 1 + i) + 2 = 3 * (k + (i + 1)) + 2 := by omega
        rw [hidx_eq]
        have hlt : 3 * (k + (i + 1)) + 2 < prev.length := (List.getElem?_eq_some_iff.mp hu).1
        rw [List.getElem?_append_left hlt]; exact hu
      have hlast' : prev'.getLast hprev'_ne = nextC := by simp [prev']
      have hlen' : prev'.length - 1 = prev.length - 1 + 1 := by
        have := List.length_pos_of_ne_nil hprev_ne; simp [prev']; omega
      obtain ⟨hih_val, hih_last⟩ := ih (k + 1) prev' hprev'_ne hunits'
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd_es' hlast'
      rw [hlen'] at hih_val hih_last
      refine ⟨by
          dsimp only [stripTailNegSteps, qbfStepsValid, QBFResStep.clause]
          have hs0 : (QBFResStep.resolve e (3 * k + 2) (prev.length - 1)
              (c ++ es'.map fun x => ⟨x, false⟩)).isValid true
              (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub) prev = true := hstep0
          rw [hs0, Bool.true_and]; exact hih_val,
        fun hne => ?_⟩
      have heq_l : prev ++ (stripTailNegSteps c (e :: es') k (prev.length - 1)).map QBFResStep.clause =
          prev' ++ (stripTailNegSteps c es' (k + 1) (prev.length - 1 + 1)).map QBFResStep.clause := by
        simp [stripTailNegSteps, prev', nextC, QBFResStep.clause, List.append_assoc]
      have hne' : prev' ++ (stripTailNegSteps c es' (k + 1) (prev.length - 1 + 1)).map QBFResStep.clause ≠ [] :=
        heq_l ▸ hne
      simpa [heq_l] using hih_last hne'

/-- **SB '22 Lemma 40 (Short `QU-Res` Refutations for `tailQBF`, Figure 5):**
Every `Q-Res` refutation `π : QResProof Φ` lifts constructively to a `QU-Res` refutation
`π* : QUResProof (tailQBF Φ F eVars)` of size
`π*.size ≤ 3 * (univVars Φ.qprefix).length + F.length * ((univVars Φ.qprefix).length + 1) + π.size`. -/
theorem sb22_lemma40_tail_quRes_upper_bound {Φ : PCNF} {F : List QClause} {eVars : List Nat}
    {hlenE : eVars.length = (univVars Φ.qprefix).length}
    {hndE : eVars.Nodup}
    {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
    {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix}
    (π : QResProof Φ) :
    ∃ πStar : QUResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub),
      πStar.size ≤ 3 * (univVars Φ.qprefix).length +
        F.length * ((univVars Φ.qprefix).length + 1) + π.size := by
  let ϕStar := tailQBF Φ F eVars hlenE hndE hdisjE hF_sub
  let n := (univVars Φ.qprefix).length
  obtain ⟨hunit_val, hunit_get⟩ :=
    tailUnitDerivSteps_valid (Φ := Φ) (F := F) (eVars := eVars) (hlenE := hlenE)
      (hndE := hndE) (hdisjE := hdisjE) (hF_sub := hF_sub)
  let unitSteps := tailUnitDerivSteps (univVars Φ.qprefix) eVars 0
  have hunit_len : unitSteps.length = 3 * n := tailUnitDerivSteps_length _ _ 0 hlenE.symm
  -- Helper: derive any non-tautological target clause `c ∈ F` from `unitSteps` in `n + 1` steps!
  have hderive_F : ∀ (c : QClause), c ∈ F → isNonTaut c = true →
      ∀ (acc : List QBFResStep),
        qbfStepsValid true ϕStar [] acc = true →
        (∀ (k : Nat) (hk : k < eVars.length),
          GetElem?.getElem? (acc.map QBFResStep.clause) (3 * k + 2) = some [⟨eVars[k]'hk, true⟩]) →
        ∃ ext : List QBFResStep,
          ext.length = n + 1 ∧
          qbfStepsValid true ϕStar (acc.map QBFResStep.clause) ext = true ∧
          ∀ hne : (acc ++ ext).map QBFResStep.clause ≠ [],
            ((acc ++ ext).map QBFResStep.clause).getLast hne = c := by
    intro c hcF hc_nt acc _ hunits
    have hc_m : c ∈ Φ.matrix := hF_sub c hcF
    have hnt_ax : isNonTaut (c ++ eVars.map fun x => ⟨x, false⟩) = true := by
      refine isNonTaut_append_disjoint hc_nt ?_ fun l₁ hl₁ l₂ hl₂ heq => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl₂
        have hxeq : l₁.var = x := heq
        exact hdisjE x hx (hxeq ▸ Φ.wf_matrix c hc_m l₁ hl₁)
      cases ht : isTautology (eVars.map fun x => ⟨x, false⟩) with
      | false => simp [isNonTaut, ht]
      | true =>
          exfalso; obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp ht
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
          obtain ⟨_, _, hx⟩ := List.mem_map.mp (of_decide_eq_true hc)
          cases congrArg QLit.sign hx
    let axStep : QBFResStep := .axiomClause (c ++ eVars.map fun x => ⟨x, false⟩)
    have hax_val : axStep.isValid true ϕStar (acc.map QBFResStep.clause) = true := by
      simp [axStep, QBFResStep.isValid, ϕStar, tailQBF, List.mem_map_of_mem hcF, hnt_ax]
    let prev1 := acc.map QBFResStep.clause ++ [c ++ eVars.map fun x => ⟨x, false⟩]
    have hprev1_ne : prev1 ≠ [] := by simp [prev1]
    have hprev1_u : ∀ (i : Nat) (hi : i < eVars.length),
        prev1[3 * (0 + i) + 2]? = some [⟨eVars[i]'hi, true⟩] := by
      intro i hi
      have hu := hunits i hi
      have hlt : 3 * i + 2 < (acc.map QBFResStep.clause).length := (List.getElem?_eq_some_iff.mp hu).1
      simpa [prev1, List.getElem?_append_left hlt] using hu
    obtain ⟨hstrip_val, hstrip_last⟩ :=
      stripTailNegSteps_valid (Φ := Φ) (F := F) (eVars := eVars) (hlenE := hlenE)
        (hndE := hndE) (hdisjE := hdisjE) (hF_sub := hF_sub)
        c (Φ.wf_matrix c hc_m) hc_nt eVars 0 prev1 hprev1_ne hprev1_u (fun _ h => h) hndE (by simp [prev1])
    let stripSteps := stripTailNegSteps c eVars 0 (prev1.length - 1)
    refine ⟨axStep :: stripSteps, by simp [stripSteps, stripTailNegSteps_length, hlenE, n], ?_, fun hne => ?_⟩
    · simp only [qbfStepsValid, hax_val, Bool.true_and]; exact hstrip_val
    · have heq : (acc ++ axStep :: stripSteps).map QBFResStep.clause =
          prev1 ++ stripSteps.map QBFResStep.clause := by
        simp [prev1, axStep, QBFResStep.clause, List.map_append, List.append_assoc]
      have hne' : prev1 ++ stripSteps.map QBFResStep.clause ≠ [] := heq ▸ hne
      simpa [heq] using hstrip_last hne'
  -- Case 1: if `[] ∈ F`, derive `[]` directly in `3 * n + (n + 1)` steps!
  by_cases hnil_F : ([] : QClause) ∈ F
  · have hF_pos : 1 ≤ F.length := List.length_pos_of_mem hnil_F
    obtain ⟨ext, hlen_e, hval_e, hlast_e⟩ :=
      hderive_F [] hnil_F (by simp [isNonTaut, isTautology]) unitSteps hunit_val hunit_get
    have hne_all : unitSteps ++ ext ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlen_e] at this
    refine ⟨{ steps := unitSteps ++ ext
              valid := qbfStepsValid_append' hunit_val (by simpa using hval_e)
              nonempty := hne_all
              last_nil := by
                have hgl : ((unitSteps ++ ext).getLast hne_all).clause =
                    ((unitSteps ++ ext).map QBFResStep.clause).getLast (by simpa using hne_all) := by
                  rw [List.getLast_map]
                rw [hgl]; exact hlast_e _ }, ?_⟩
    dsimp only [QUResProof.size]; rw [List.length_append, hunit_len, hlen_e]
    have hmul : n + 1 ≤ F.length * (n + 1) := by
      calc n + 1 = 1 * (n + 1) := (Nat.one_mul _).symm
        _ ≤ F.length * (n + 1) := Nat.mul_le_mul_right _ hF_pos
    dsimp only [n] at hmul; omega
  -- Case 2: `[] ∉ F`. Pre-derive every non-tautological clause in `F` once (`≤ F.length * (n + 1)` steps),
  -- then simulate `π` in `≤ π.size` steps (`0` steps for `c ∈ F`, `1` step for everything else!).
  · have hpre : ∀ (G : List QClause), (∀ c ∈ G, c ∈ F) →
        ∃ preExt : List QBFResStep,
          preExt.length ≤ G.length * (n + 1) ∧
          qbfStepsValid true ϕStar (unitSteps.map QBFResStep.clause) preExt = true ∧
          ∀ c ∈ G, isNonTaut c = true →
            ∃ idx : Nat, GetElem?.getElem? ((unitSteps ++ preExt).map QBFResStep.clause) idx = some c := by
      intro G; induction G with
      | nil => intro _; exact ⟨[], by simp, rfl, fun _ h => by cases h⟩
      | cons c cs ih =>
          intro hsub
          obtain ⟨pre1, hlen1, hval1, hmem1⟩ := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
          by_cases hnt : isNonTaut c = true
          · have hacc_val : qbfStepsValid true ϕStar [] (unitSteps ++ pre1) = true :=
              qbfStepsValid_append' hunit_val (by simpa using hval1)
            have hunits1 : ∀ (k : Nat) (hk : k < eVars.length),
                GetElem?.getElem? ((unitSteps ++ pre1).map QBFResStep.clause) (3 * k + 2) =
                  some [⟨eVars[k]'hk, true⟩] := by
              intro k hk
              have hu := hunit_get k hk
              have hlt : 3 * k + 2 < (unitSteps.map QBFResStep.clause).length :=
                (List.getElem?_eq_some_iff.mp hu).1
              rw [List.map_append, List.getElem?_append_left hlt]; exact hu
            obtain ⟨extC, hlenC, hvalC, hlastC⟩ :=
              hderive_F c (hsub c List.mem_cons_self) hnt (unitSteps ++ pre1) hacc_val hunits1
            refine ⟨pre1 ++ extC, by simp only [List.length_append, List.length_cons, Nat.succ_mul, hlenC]; omega,
              qbfStepsValid_append' hval1 (by simpa [List.map_append, List.append_assoc] using hvalC),
              fun x hx hxnt => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxs
            · have hne_l : ((unitSteps ++ (pre1 ++ extC)).map QBFResStep.clause) ≠ [] := by
                intro h; have := congrArg List.length h; simp [hlenC] at this
              have hpos_l : 0 < ((unitSteps ++ (pre1 ++ extC)).map QBFResStep.clause).length :=
                List.length_pos_of_ne_nil hne_l
              refine ⟨((unitSteps ++ (pre1 ++ extC)).map QBFResStep.clause).length - 1, ?_⟩
              rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne_l]
              simpa [List.append_assoc] using hlastC (by simpa [List.append_assoc] using hne_l)
            · obtain ⟨idx, hidx⟩ := hmem1 x hxs hxnt
              have hlt : idx < ((unitSteps ++ pre1).map QBFResStep.clause).length :=
                (List.getElem?_eq_some_iff.mp hidx).1
              refine ⟨idx, ?_⟩
              rw [← List.append_assoc, List.map_append, List.getElem?_append_left hlt]; exact hidx
          · refine ⟨pre1, by simp only [List.length_cons, Nat.succ_mul]; omega, hval1, fun x hx hxnt => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact False.elim (hnt hxnt)
            · exact hmem1 x hxs hxnt
    obtain ⟨preExt, hpre_len, hpre_val, hpre_mem⟩ := hpre F fun _ h => h
    let baseSteps := unitSteps ++ preExt
    have hbase_val : qbfStepsValid true ϕStar [] baseSteps = true :=
      qbfStepsValid_append' hunit_val (by simpa using hpre_val)
    -- Now simulate `π.steps` over `baseSteps` in `≤ π.size` steps!
    have hsim : ∀ (ss : List QBFResStep) (prev : List QClause),
        (∀ c ∈ prev, ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) →
        qbfStepsValid false Φ prev ss = true →
        ∀ (acc : List QBFResStep) (idxMap : Nat → Nat),
          (∀ c ∈ F, isNonTaut c = true →
            ∃ idx : Nat, GetElem?.getElem? (acc.map QBFResStep.clause) idx = some c) →
          (∀ (r : Nat) (hr : r < prev.length),
            GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap r) = some (prev[r]'hr)) →
          ∃ (ext : List QBFResStep) (idxMap' : Nat → Nat),
            ext.length ≤ ss.length ∧
            qbfStepsValid true ϕStar (acc.map QBFResStep.clause) ext = true ∧
            (∀ (r : Nat) (hr : r < (prev ++ ss.map QBFResStep.clause).length),
              GetElem?.getElem? ((acc ++ ext).map QBFResStep.clause) (idxMap' r) =
                some (GetElem.getElem (prev ++ ss.map QBFResStep.clause) r hr)) ∧
            (∀ hne_s : ss ≠ [], (ss.getLast hne_s).clause = [] →
              ∃ hne_e : ext ≠ [], (ext.getLast hne_e).clause = []) := by
      intro ss
      induction ss with
      | nil =>
          intro prev _ _ acc idxMap _ hmap
          exact ⟨[], idxMap, Nat.le_refl 0, rfl, fun r hr => by simpa using hmap r (by simpa using hr),
            fun h _ => False.elim (h rfl)⟩
      | cons s rest ih =>
          intro prev hprev_wf hval acc idxMap hF_have hmap
          simp only [qbfStepsValid, Bool.and_eq_true] at hval
          obtain ⟨hs_val, hrest_val⟩ := hval
          have hs_wf : ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix :=
            qbfResStep_vars_in_prefix hprev_wf hs_val
          have hprev'_wf : ∀ c ∈ prev ++ [s.clause], ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev_wf c h1
            · obtain rfl := List.mem_singleton.mp h2; exact hs_wf
          have hstep : ∃ (stepExt : List QBFResStep) (idxS : Nat),
              stepExt.length ≤ 1 ∧
              qbfStepsValid true ϕStar (acc.map QBFResStep.clause) stepExt = true ∧
              GetElem?.getElem? ((acc ++ stepExt).map QBFResStep.clause) idxS = some s.clause ∧
              (s.clause = [] → ∃ hne : stepExt ≠ [], (stepExt.getLast hne).clause = []) := by
            cases s with
            | axiomClause c =>
                simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
                by_cases hcF : c ∈ F
                · obtain ⟨idxC, hidxC⟩ := hF_have c hcF hs_val.2
                  refine ⟨[], idxC, Nat.zero_le 1, rfl, by simpa [QBFResStep.clause] using hidxC,
                    fun hnil => False.elim (hnil_F (hnil ▸ hcF))⟩
                · refine ⟨[.axiomClause c], acc.length, Nat.le_refl 1, ?_, ?_, fun hnil => ⟨List.cons_ne_nil _ _, hnil⟩⟩
                  · have hc_nonT : c ∈ nonTargetClauses Φ F := List.mem_filter.mpr ⟨hs_val.1, decide_eq_true hcF⟩
                    simp [qbfStepsValid, QBFResStep.isValid, ϕStar, tailQBF, hc_nonT, hs_val.2]
                  · rw [List.map_append, List.getElem?_append_right (by simp)]; simp
            | univRed u idx c =>
                dsimp only [QBFResStep.isValid] at hs_val
                cases hget : prev[idx]? with
                | none => rw [hget] at hs_val; cases hs_val
                | some c₀ =>
                    rw [hget] at hs_val
                    have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
                    have hget' : GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap idx) = some c₀ := by
                      have hm := hmap idx hidx_lt
                      have hge : prev[idx]'hidx_lt = c₀ :=
                        Option.some.inj ((List.getElem?_eq_getElem hidx_lt).symm.trans hget)
                      rwa [hge] at hm
                    have hstep_v : (QBFResStep.univRed u (idxMap idx) c).isValid true ϕStar
                        (acc.map QBFResStep.clause) = true := by
                      simp only [QBFResStep.isValid, hget']
                      simp only [Bool.and_eq_true] at hs_val ⊢
                      obtain ⟨⟨⟨⟨hu_q, hlev⟩, hs1⟩, hs2⟩, hnt⟩ := hs_val
                      have hu_u : quantOf Φ.qprefix u = some .univ := by simpa using hu_q
                      have huP := mem_vars_of_quantOf_eq_some hu_u
                      have hqu' : quantOf ϕStar.qprefix u = some .univ := by
                        dsimp only [ϕStar, tailQBF]; rw [quantOf_append_left huP]; exact hu_u
                      have hlev' : c₀.all (fun l => !(quantOf ϕStar.qprefix l.var == some .exist) ||
                          decide (levelOf ϕStar.qprefix l.var < levelOf ϕStar.qprefix u)) = true := by
                        rw [List.all_eq_true]; intro l hl
                        have hlP := hprev_wf c₀ (List.mem_of_getElem? hget) l hl
                        have h1 := List.all_eq_true.mp hlev l hl
                        simpa [ϕStar, tailQBF, quantOf_append_left hlP, levelOf_append_left hlP,
                          levelOf_append_left huP] using h1
                      exact ⟨⟨⟨⟨by simp [hqu'], hlev'⟩, hs1⟩, hs2⟩, hnt⟩
                    refine ⟨[.univRed u (idxMap idx) c], acc.length, Nat.le_refl 1,
                      by simp [qbfStepsValid, hstep_v],
                      by rw [List.map_append, List.getElem?_append_right (by simp)]; simp [QBFResStep.clause],
                      fun hnil => ⟨List.cons_ne_nil _ _, hnil⟩⟩
            | resolve piv iL iR c =>
                dsimp only [QBFResStep.isValid] at hs_val
                cases hL : prev[iL]? with
                | none => rw [hL] at hs_val; cases hs_val
                | some cL =>
                    cases hR : prev[iR]? with
                    | none => rw [hL, hR] at hs_val; cases hs_val
                    | some cR =>
                        rw [hL, hR] at hs_val
                        have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                        have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                        have hL' : GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap iL) = some cL := by
                          have hm := hmap iL hiL_lt
                          have hge : prev[iL]'hiL_lt = cL :=
                            Option.some.inj ((List.getElem?_eq_getElem hiL_lt).symm.trans hL)
                          rwa [hge] at hm
                        have hR' : GetElem?.getElem? (acc.map QBFResStep.clause) (idxMap iR) = some cR := by
                          have hm := hmap iR hiR_lt
                          have hge : prev[iR]'hiR_lt = cR :=
                            Option.some.inj ((List.getElem?_eq_getElem hiR_lt).symm.trans hR)
                          rwa [hge] at hm
                        have hstep_v : (QBFResStep.resolve piv (idxMap iL) (idxMap iR) c).isValid true ϕStar
                            (acc.map QBFResStep.clause) = true := by
                          simp only [QBFResStep.isValid, hL', hR', ↓reduceIte]
                          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hs_val ⊢
                          obtain ⟨⟨⟨⟨⟨⟨hpiv_q, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs_val
                          have hpiv_ex : quantOf Φ.qprefix piv = some .exist := by simpa using hpiv_q
                          have hpiv_in : piv ∈ prefixVars ϕStar.qprefix := by
                            change piv ∈ prefixVars (Φ.qprefix ++ eVars.map (Quant.exist, ·))
                            simp [prefixVars, mem_vars_of_quantOf_eq_some hpiv_ex]
                          exact ⟨⟨⟨⟨⟨⟨decide_eq_true hpiv_in, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
                        refine ⟨[.resolve piv (idxMap iL) (idxMap iR) c], acc.length, Nat.le_refl 1,
                          by simp [qbfStepsValid, hstep_v],
                          by rw [List.map_append, List.getElem?_append_right (by simp)]; simp [QBFResStep.clause],
                          fun hnil => ⟨List.cons_ne_nil _ _, hnil⟩⟩
          obtain ⟨stepExt, idxS, hstep_len, hstep_val, hstep_get, hstep_nil⟩ := hstep
          let idxMap1 : Nat → Nat := fun r => if r = prev.length then idxS else idxMap r
          have hF_have1 : ∀ c ∈ F, isNonTaut c = true →
              ∃ idx : Nat, GetElem?.getElem? ((acc ++ stepExt).map QBFResStep.clause) idx = some c := by
            intro c hc hnt
            obtain ⟨idx, hidx⟩ := hF_have c hc hnt
            have hlt : idx < (acc.map QBFResStep.clause).length := (List.getElem?_eq_some_iff.mp hidx).1
            exact ⟨idx, by rw [List.map_append, List.getElem?_append_left hlt]; exact hidx⟩
          have hmap1 : ∀ (r : Nat) (hr : r < (prev ++ [s.clause]).length),
              GetElem?.getElem? ((acc ++ stepExt).map QBFResStep.clause) (idxMap1 r) =
                some (GetElem.getElem (prev ++ [s.clause]) r hr) := by
            intro r hr
            simp only [List.length_append, List.length_singleton] at hr
            by_cases hrp : r = prev.length
            · subst hrp
              simp only [idxMap1, ↓reduceIte, hstep_get]
              have hget_rhs : GetElem.getElem (prev ++ [s.clause]) prev.length (by simp) = s.clause := by
                rw [List.getElem_append_right (Nat.le_refl _)]; simp
              rw [hget_rhs]
            · have hr_lt : r < prev.length := by omega
              simp only [idxMap1, hrp, ↓reduceIte]
              have hm := hmap r hr_lt
              have hlt : idxMap r < (acc.map QBFResStep.clause).length :=
                (List.getElem?_eq_some_iff.mp hm).1
              rw [List.map_append, List.getElem?_append_left hlt, hm, List.getElem_append_left hr_lt]
          obtain ⟨extRest, idxMap', hlen_r, hval_r, hmap_r, hnil_r⟩ :=
            ih (prev ++ [s.clause]) hprev'_wf hrest_val (acc ++ stepExt) idxMap1 hF_have1 hmap1
          refine ⟨stepExt ++ extRest, idxMap', by simp; omega,
            qbfStepsValid_append' hstep_val (by simpa [List.map_append, List.append_assoc] using hval_r),
            fun r hr => ?_, fun hne_s hlast_nil => ?_⟩
          · have h1 := hmap_r r (by simpa [List.append_assoc] using hr)
            have heq_l : (prev ++ [s.clause]) ++ rest.map QBFResStep.clause =
                prev ++ (s :: rest).map QBFResStep.clause := by simp [List.append_assoc]
            have heq_a : (acc ++ stepExt) ++ extRest = acc ++ (stepExt ++ extRest) := List.append_assoc _ _ _
            rw [heq_a] at h1; simpa [heq_l] using h1
          · cases rest with
            | nil =>
                have hext_nil : extRest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_r)
                subst hext_nil
                obtain ⟨hne_st, hgl_st⟩ := hstep_nil (by simpa using hlast_nil)
                exact ⟨by simpa using hne_st, by simpa using hgl_st⟩
            | cons s2 rest2 =>
                have hlast2 : ((s2 :: rest2).getLast (List.cons_ne_nil _ _)).clause = [] := by
                  simpa using hlast_nil
                obtain ⟨hne_r, hgl_r⟩ := hnil_r (List.cons_ne_nil _ _) hlast2
                exact ⟨List.append_ne_nil_of_right_ne_nil _ hne_r,
                  by rw [List.getLast_append_of_ne_nil _ hne_r, hgl_r]⟩
    obtain ⟨simExt, _, hsim_len, hsim_val, _, hsim_nil⟩ :=
      hsim π.steps [] (fun _ h => by cases h) π.valid baseSteps id hpre_mem (fun _ h => by cases h)
    obtain ⟨hne_sim, hgl_sim⟩ := hsim_nil π.nonempty π.last_nil
    refine ⟨{ steps := baseSteps ++ simExt
              valid := qbfStepsValid_append' hbase_val (by simpa using hsim_val)
              nonempty := List.append_ne_nil_of_right_ne_nil _ hne_sim
              last_nil := by rw [List.getLast_append_of_ne_nil _ hne_sim, hgl_sim] }, ?_⟩
    dsimp only [QUResProof.size, QResProof.size]
    rw [List.length_append, List.length_append, hunit_len]
    dsimp only [n] at hpre_len; omega

/-- **SB '22 Theorem 34 (General Tail-Extension Separation Meta-Theorem, `Q-Res` vs. `QU-Res`):**
For every false QBF `Φ`, any clause subset `F ⊆ Φ.matrix`, fresh `eVars`, and `Q-Res` refutation
`π : QResProof Φ`:
1. Every `Q-Res` refutation `πQ` of `tailQBF Φ F eVars` requires
   `qbfTargetTotalCost Φ F ≤ 2 * πQ.size` (and `qbfTotalCost Φ ≤ 2 * πQ.size` when `F = Φ.matrix`).
2. `tailQBF Φ F eVars` admits an explicit `QU-Res` refutation `πU` of size
   `≤ 3 * (univVars Φ.qprefix).length + F.length * ((univVars Φ.qprefix).length + 1) + π.size`. -/
theorem sb22_theorem34_tail_separates_qRes_from_quRes {Φ : PCNF} {F : List QClause} {eVars : List Nat}
    {hlenE : eVars.length = (univVars Φ.qprefix).length}
    {hndE : eVars.Nodup}
    {hdisjE : ∀ e ∈ eVars, e ∉ prefixVars Φ.qprefix}
    {hF_sub : ∀ c ∈ F, c ∈ Φ.matrix}
    (hfal : evalPCNF Φ = false) (π : QResProof Φ) :
    (∀ πQ : QResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub),
      qbfTargetTotalCost Φ F ≤ 2 * πQ.size) ∧
    (∃ πU : QUResProof (tailQBF Φ F eVars hlenE hndE hdisjE hF_sub),
      πU.size ≤ 3 * (univVars Φ.qprefix).length +
        F.length * ((univVars Φ.qprefix).length + 1) + π.size) :=
  ⟨fun πQ => sb22_corollary39_tail_qRes_lower_bound hfal πQ,
   sb22_lemma40_tail_quRes_upper_bound π⟩

/-! ## Section 3: `Example 41` (`tl SC^{EQ}_n` & All 3 Singleton Target Sets) & Clocked Generators -/

private theorem tlSCEQ_eVars_spec (n : Nat) :
    let eVars := (List.range n).map (fun i => 3 * n + i)
    eVars.length = (univVars (ilSCEQFormula n).qprefix).length ∧
    eVars.Nodup ∧
    ∀ e ∈ eVars, e ∉ prefixVars (ilSCEQFormula n).qprefix := by
  refine ⟨by simp [ilSCEQ_univVars], nodup_map_of_inj List.nodup_range (fun _ _ h => by omega),
    fun e he hm => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hi
  change 3 * n + i ∈ prefixVars (ilSCEQPrefix n) at hm
  rw [ilSCEQPrefix_vars, List.mem_range] at hm; omega

/-- **SB '22 Example 41 (`tl SC^{EQ}_n`):**
Tailed interleaved equality formula obtained by applying `tailQBF` to `ilSCEQFormula n` with the
canonical singleton target set `F₁ = {{t_0, ..., t_{n-1}}}` and tail variables `e_i = 3 * n + i`. -/
def tlSCEQFormula (n : Nat) : PCNF :=
  tailQBF (ilSCEQFormula n) [ilTClause n] ((List.range n).map (fun i => 3 * n + i))
    (tlSCEQ_eVars_spec n).1 (tlSCEQ_eVars_spec n).2.1 (tlSCEQ_eVars_spec n).2.2
    (fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact List.mem_append_right _ List.mem_cons_self)

/-- **SB '22 Example 41 (Canonical Singleton Target `F₁ = {{t_0, ..., t_{n-1}}}`):**
On `tlSCEQFormula n`:
1. `IsTargetClauseSet (ilSCEQFormula n) [ilTClause n]` holds;
2. `qbfTargetTotalCost (ilSCEQFormula n) [ilTClause n] = 2 ^ n`;
3. Every `Q-Res` refutation requires `2 ^ n ≤ 2 * π.size` (i.e. `2 ^ (n - 1) ≤ π.size` for `1 ≤ n`);
4. `tlSCEQFormula n` admits an explicit linear `QU-Res` refutation of size `≤ 11 * n + 2`. -/
theorem sb22_example41_tlSCEQ_canonical (n : Nat) :
    IsTargetClauseSet (ilSCEQFormula n) [ilTClause n] ∧
    qbfTargetTotalCost (ilSCEQFormula n) [ilTClause n] = 2 ^ n ∧
    (∀ πQ : QResProof (tlSCEQFormula n), 2 ^ n ≤ 2 * πQ.size) ∧
    (∃ πU : QUResProof (tlSCEQFormula n), πU.size ≤ 11 * n + 2) := by
  have hsem := ilSCEQ_semantic_costs n
  have hfal : evalPCNF (ilSCEQFormula n) = false := hsem.1
  have hF1_sub : ∀ c ∈ ([ilTClause n] : List QClause), c ∈ (ilSCEQFormula n).matrix := fun c hc => by
    obtain rfl := List.mem_singleton.mp hc
    exact List.mem_append_right _ List.mem_cons_self
  have htarget : IsTargetClauseSet (ilSCEQFormula n) [ilTClause n] := by
    refine ⟨hF1_sub, ⟨⟨fun _ _ => false, fun _ _ _ _ _ => rfl⟩, fun U => ?_⟩⟩
    refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
    obtain ⟨hcm, hnotF⟩ := List.mem_filter.mp hc
    have hneT : c ≠ ilTClause n := fun h => (of_decide_eq_true hnotF) (h ▸ List.mem_cons_self)
    rcases List.mem_append.mp hcm with h1 | h2
    · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp h1
      have hilt := List.mem_range.mp hi
      have hqt : quantOf (ilSCEQFormula n).qprefix (3 * i + 2) = some .exist := by
        change quantOf (ilSCEQPrefix n) (3 * i + 2) = some .exist
        rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * i + 2) % 3 = 2 from by omega]
      have hpt : playBoth (ilSCEQFormula n) ⟨fun _ _ => false, fun _ _ _ _ _ => rfl⟩ U (3 * i + 2) = false :=
        (playBoth_spec _ _ U).1 (3 * i + 2) hqt
      rcases List.mem_cons.mp hci with rfl | hci'
      · simp [ilEqPosClause, QClause.eval, QLit.eval, hpt]
      · obtain rfl := List.mem_singleton.mp hci'
        simp [ilEqNegClause, QClause.eval, QLit.eval, hpt]
    · exact False.elim (hneT (List.mem_singleton.mp h2))
  let playOf (bs : List Bool) : QAssign := fun v =>
    if v % 3 = 0 then bs.getD (v / 3) false else false
  let inputs : List QAssign := (ConstructiveKarpLipton.wordsOfLen n).map playOf
  have hforce : ∀ S : UnivStrategy (ilSCEQFormula n), S.falsifies →
      ∀ bs ∈ ConstructiveKarpLipton.wordsOfLen n,
        evalMatrix (nonTargetClauses (ilSCEQFormula n) [ilTClause n]) (S.playAssign (playOf bs)) = true ∧
        strategyBlockResponse S (univVars (ilSCEQFormula n).qprefix) (playOf bs) = bs := by
    intro S hS bs hbs
    have hbs_len : bs.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n bs).mp hbs
    refine ⟨?_, ?_⟩
    · refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
      obtain ⟨hcm, hnotF⟩ := List.mem_filter.mp hc
      have hneT : c ≠ ilTClause n := fun h => (of_decide_eq_true hnotF) (h ▸ List.mem_cons_self)
      rcases List.mem_append.mp hcm with h1 | h2
      · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp h1
        have hilt := List.mem_range.mp hi
        have hqt : quantOf (ilSCEQFormula n).qprefix (3 * i + 2) = some .exist := by
          change quantOf (ilSCEQPrefix n) (3 * i + 2) = some .exist
          rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * i + 2) % 3 = 2 from by omega]
        have hpt : S.playAssign (playOf bs) (3 * i + 2) = false := by
          rw [UnivStrategy.playAssign]
          simp only [hqt, show (some Quant.exist == some Quant.univ) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          dsimp only [playOf]; simp only [show (3 * i + 2) % 3 = 2 from by omega, Nat.succ_ne_zero, ↓reduceIte]
        rcases List.mem_cons.mp hci with rfl | hci'
        · simp [ilEqPosClause, QClause.eval, QLit.eval, hpt]
        · obtain rfl := List.mem_singleton.mp hci'; simp [ilEqNegClause, QClause.eval, QLit.eval, hpt]
      · exact False.elim (hneT (List.mem_singleton.mp h2))
    · rw [ilSCEQ_univVars, strategyBlockResponse, List.map_map]
      refine List.ext_getElem (by simp [hbs_len]) fun i hi1 hi2 => ?_
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      by_contra hne
      let e' : QAssign := updateAssign (playOf bs) (3 * i + 2) true
      have hsat : evalMatrix (ilSCEQFormula n).matrix (S.playAssign e') = true := by
        refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp h1
          have hjlt := List.mem_range.mp hj
          have hqtj : quantOf (ilSCEQFormula n).qprefix (3 * j + 2) = some .exist := by
            change quantOf (ilSCEQPrefix n) (3 * j + 2) = some .exist
            rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * j + 2) % 3 = 2 from by omega]
          by_cases hji : j = i
          · subst hji
            have hqx : quantOf (ilSCEQFormula n).qprefix (3 * j) = some .exist := by
              change quantOf (ilSCEQPrefix n) (3 * j) = some .exist
              rw [ilSCEQPrefix_quantOf n (by omega)]; simp [Nat.mul_mod_right]
            have hqu : quantOf (ilSCEQFormula n).qprefix (3 * j + 1) = some .univ := by
              change quantOf (ilSCEQPrefix n) (3 * j + 1) = some .univ
              rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * j + 1) % 3 = 1 from by omega]
            have hresp_eq : S.resp (3 * j + 1) e' = S.resp (3 * j + 1) (playOf bs) := by
              apply S.respects_prefix (3 * j + 1) hqu
              intro x hqx' hlt
              have hx_lt : x < 3 * n := by
                have hm := mem_vars_of_quantOf_eq_some hqx'
                change x ∈ prefixVars (ilSCEQPrefix n) at hm
                rwa [ilSCEQPrefix_vars, List.mem_range] at hm
              change levelOf (ilSCEQPrefix n) x < levelOf (ilSCEQPrefix n) (3 * j + 1) at hlt
              rw [ilSCEQPrefix_levelOf n hx_lt, ilSCEQPrefix_levelOf n (by omega)] at hlt
              exact updateAssign_ne (playOf bs) (by omega) true
            have hpx : S.playAssign e' (3 * j) = bs[j]'hi2 := by
              rw [UnivStrategy.playAssign]
              simp only [hqx, show (some Quant.exist == some Quant.univ) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              dsimp only [e']
              rw [updateAssign_ne (playOf bs) (by omega : 3 * j ≠ 3 * j + 2)]
              dsimp only [playOf]
              simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 3),
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
            have hpu : S.playAssign e' (3 * j + 1) = S.resp (3 * j + 1) (playOf bs) := by
              simp [UnivStrategy.playAssign, hqu, hresp_eq]
            rcases List.mem_cons.mp hcj with rfl | hcj'
            · cases hb : bs[j]'hi2 <;> cases hr : S.resp (3 * j + 1) (playOf bs) <;>
                simp [ilEqPosClause, QClause.eval, QLit.eval, hpx, hpu, hb, hr] at hne ⊢
            · obtain rfl := List.mem_singleton.mp hcj'
              cases hb : bs[j]'hi2 <;> cases hr : S.resp (3 * j + 1) (playOf bs) <;>
                simp [ilEqNegClause, QClause.eval, QLit.eval, hpx, hpu, hb, hr] at hne ⊢
          · have hptj : S.playAssign e' (3 * j + 2) = false := by
              rw [UnivStrategy.playAssign]
              simp only [hqtj, show (some Quant.exist == some Quant.univ) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              dsimp only [e']
              rw [updateAssign_ne (playOf bs) (by omega : 3 * j + 2 ≠ 3 * i + 2)]
              dsimp only [playOf]; simp only [show (3 * j + 2) % 3 = 2 from by omega, Nat.succ_ne_zero, ↓reduceIte]
            rcases List.mem_cons.mp hcj with rfl | hcj'
            · simp [ilEqPosClause, QClause.eval, QLit.eval, hptj]
            · obtain rfl := List.mem_singleton.mp hcj'; simp [ilEqNegClause, QClause.eval, QLit.eval, hptj]
        · obtain rfl := List.mem_singleton.mp h2
          have hqti : quantOf (ilSCEQFormula n).qprefix (3 * i + 2) = some .exist := by
            change quantOf (ilSCEQPrefix n) (3 * i + 2) = some .exist
            rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * i + 2) % 3 = 2 from by omega]
          refine (QClause.eval_eq_true_iff _ _).mpr ⟨⟨3 * i + 2, true⟩,
            List.mem_map_of_mem (List.mem_range.mpr hi1), ?_⟩
          simp [QLit.eval, UnivStrategy.playAssign, hqti, e', updateAssign_self]
      rw [hS e'] at hsat; cases hsat
  have hcost_ge : 2 ^ n ≤ qbfTargetTotalCost (ilSCEQFormula n) [ilTClause n] := by
    have h1 := qbfTargetTotalCost_ge_of_distinct (F := [ilTClause n]) hfal inputs
      (fun S hS e he => by
        obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp he; exact (hforce S hS bs hbs).1)
      (fun S hS i j hij heq => by
        let W := ConstructiveKarpLipton.wordsOfLen n
        have hlen_i : inputs.length = W.length := List.length_map _
        have hiw : i.val < W.length := hlen_i ▸ i.isLt
        have hjw : j.val < W.length := hlen_i ▸ j.isLt
        have hget : ∀ (k : Nat) (hk : k < W.length),
            inputs[k]'(hlen_i.symm ▸ hk) = playOf (W[k]'hk) := fun k hk => by
          simp [inputs, W]
        rw [hget i.val hiw, hget j.val hjw,
          (hforce S hS _ (List.getElem_mem hiw)).2, (hforce S hS _ (List.getElem_mem hjw)).2] at heq
        have hval_eq : (⟨i.val, hiw⟩ : Fin W.length) = ⟨j.val, hjw⟩ :=
          List.nodup_iff_injective_getElem.mp (ConstructiveKarpLipton.wordsOfLen_nodup n) heq
        exact hij (Fin.ext (congrArg (Fin.val (n := W.length)) hval_eq)))
    simpa [inputs, ConstructiveKarpLipton.wordsOfLen_length] using h1
  have hcost_le : qbfTargetTotalCost (ilSCEQFormula n) [ilTClause n] ≤ 2 ^ n := by
    obtain ⟨S, hS⟩ := (evalPCNF_eq_false_iff_exists_strategy (ilSCEQFormula n)).mp hfal
    refine Nat.le_trans (qbfTargetTotalCost_le_of_winning hS) ?_
    have hsub : ∀ v ∈ strategyTargetResponses (ilSCEQFormula n) [ilTClause n] S,
        v ∈ strategyBlockResponses (ilSCEQFormula n) S (univVars (ilSCEQFormula n).qprefix) := by
      intro v hv
      rw [strategyTargetResponses, mem_dedupList_iff] at hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      rw [strategyBlockResponses, mem_dedupList_iff]
      exact List.mem_map_of_mem (List.mem_filter.mp he).1
    have hle1 : strategyTargetTotalCost (ilSCEQFormula n) [ilTClause n] S ≤
        strategyBlockCost (ilSCEQFormula n) S (univVars (ilSCEQFormula n).qprefix) :=
      nodup_length_le_of_subset _ _ (dedupList_nodup _) hsub
    have hle2 := strategyBlockCost_le_two_pow (ilSCEQFormula n) S (univVars (ilSCEQFormula n).qprefix)
    have hlen_u : (univVars (ilSCEQFormula n).qprefix).length = n := by rw [ilSCEQ_univVars]; simp
    rw [hlen_u] at hle2
    exact Nat.le_trans hle1 hle2
  have h34 := sb22_theorem34_tail_separates_qRes_from_quRes
    (F := [ilTClause n]) (eVars := (List.range n).map (fun i => 3 * n + i))
    (hlenE := (tlSCEQ_eVars_spec n).1) (hndE := (tlSCEQ_eVars_spec n).2.1)
    (hdisjE := (tlSCEQ_eVars_spec n).2.2) (hF_sub := hF1_sub) hfal (ilSCEQ_qResProof n)
  refine ⟨htarget, Nat.le_antisymm hcost_le hcost_ge, fun πQ => ?_, ?_⟩
  · exact Nat.le_trans hcost_ge (h34.1 πQ)
  · obtain ⟨πU, hszU⟩ := h34.2
    refine ⟨πU, ?_⟩
    have hlen_u : (univVars (ilSCEQFormula n).qprefix).length = n := by rw [ilSCEQ_univVars]; simp
    have hszU' : πU.size ≤ 3 * n + 1 * (n + 1) + (7 * n + 1) :=
      calc πU.size
          ≤ 3 * (univVars (ilSCEQFormula n).qprefix).length +
              [ilTClause n].length * ((univVars (ilSCEQFormula n).qprefix).length + 1) +
              (ilSCEQ_qResProof n).size := hszU
        _ = 3 * n + 1 * (n + 1) + (7 * n + 1) := by
            rw [hlen_u, ilSCEQ_qResProof_size]; rfl
    exact Nat.le_trans hszU' (by omega)

/-- **SB '22 Example 41 (All Three Minimal Singleton Target Sets `F₁, F₂, F₃` on `il SC^{EQ}_n`):**
For every `1 ≤ n`, in addition to `F₁ = {{t_0, ..., t_{n-1}}}` (`2 ^ n`), BOTH remaining minimal
singleton target sets `F₂ = {{¬x_{n-1}, ¬u_{n-1}, ¬t_{n-1}}}` and
`F₃ = {{x_{n-1}, u_{n-1}, ¬t_{n-1}}}` satisfy `IsTargetClauseSet`, have
`qbfTargetTotalCost ≥ 2 ^ (n - 1)`, force exponential `Q-Res` lower bounds `2 ^ (n - 1) ≤ 2 * πQ.size`,
and admit linear `QU-Res` refutations of size `≤ 11 * n + 2`. -/
theorem sb22_example41_all_three_singleton_targets (n : Nat) (hn : 1 ≤ n) :
    let F₂ : List QClause := [ilEqNegClause (n - 1)]
    let F₃ : List QClause := [ilEqPosClause (n - 1)]
    let eVars := (List.range n).map (fun i => 3 * n + i)
    have hF2 : ∀ c ∈ F₂, c ∈ (ilSCEQFormula n).matrix := fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hF3 : ∀ c ∈ F₃, c ∈ (ilSCEQFormula n).matrix := fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), List.mem_cons_self⟩)
    let ϕ2 := tailQBF (ilSCEQFormula n) F₂ eVars (tlSCEQ_eVars_spec n).1
      (tlSCEQ_eVars_spec n).2.1 (tlSCEQ_eVars_spec n).2.2 hF2
    let ϕ3 := tailQBF (ilSCEQFormula n) F₃ eVars (tlSCEQ_eVars_spec n).1
      (tlSCEQ_eVars_spec n).2.1 (tlSCEQ_eVars_spec n).2.2 hF3
    (IsTargetClauseSet (ilSCEQFormula n) F₂ ∧
      2 ^ (n - 1) ≤ qbfTargetTotalCost (ilSCEQFormula n) F₂ ∧
      (∀ πQ : QResProof ϕ2, 2 ^ (n - 1) ≤ 2 * πQ.size) ∧
      (∃ πU : QUResProof ϕ2, πU.size ≤ 11 * n + 2)) ∧
    (IsTargetClauseSet (ilSCEQFormula n) F₃ ∧
      2 ^ (n - 1) ≤ qbfTargetTotalCost (ilSCEQFormula n) F₃ ∧
      (∀ πQ : QResProof ϕ3, 2 ^ (n - 1) ≤ 2 * πQ.size) ∧
      (∃ πU : QUResProof ϕ3, πU.size ≤ 11 * n + 2)) := by
  intro F₂ F₃ eVars hF2 hF3 ϕ2 ϕ3
  have hfal : evalPCNF (ilSCEQFormula n) = false := (ilSCEQ_semantic_costs n).1
  -- Unified parametric proof for `sLast = true` (`F₂`) and `sLast = false` (`F₃`).
  have hboth : ∀ (sLast : Bool),
      let F : List QClause := [if sLast then ilEqNegClause (n - 1) else ilEqPosClause (n - 1)]
      have hF : ∀ c ∈ F, c ∈ (ilSCEQFormula n).matrix := fun c hc => by
        obtain rfl := List.mem_singleton.mp hc
        cases sLast
        · exact hF3 _ List.mem_cons_self
        · exact hF2 _ List.mem_cons_self
      let ϕS := tailQBF (ilSCEQFormula n) F eVars (tlSCEQ_eVars_spec n).1
        (tlSCEQ_eVars_spec n).2.1 (tlSCEQ_eVars_spec n).2.2 hF
      IsTargetClauseSet (ilSCEQFormula n) F ∧
      2 ^ (n - 1) ≤ qbfTargetTotalCost (ilSCEQFormula n) F ∧
      (∀ πQ : QResProof ϕS, 2 ^ (n - 1) ≤ 2 * πQ.size) ∧
      (∃ πU : QUResProof ϕS, πU.size ≤ 11 * n + 2) := by
    intro sLast F hF ϕS
    let eFun (v : Nat) : Bool :=
      if v = 3 * (n - 1) then sLast else if v = 3 * (n - 1) + 2 then true else false
    have hsat_nonT : ∀ (a : QAssign),
        a (3 * (n - 1)) = sLast → a (3 * (n - 1) + 2) = true →
        (∀ i < n - 1, a (3 * i + 2) = false) →
        evalMatrix (nonTargetClauses (ilSCEQFormula n) F) a = true := by
      intro a hx_last ht_last ht_prev
      refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
      obtain ⟨hcm, hnotF⟩ := List.mem_filter.mp hc
      have hneF : c ≠ (if sLast then ilEqNegClause (n - 1) else ilEqPosClause (n - 1)) :=
        fun h => (of_decide_eq_true hnotF) (h ▸ List.mem_cons_self)
      rcases List.mem_append.mp hcm with h1 | h2
      · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp h1
        have hilt := List.mem_range.mp hi
        by_cases hil : i = n - 1
        · subst hil
          rcases List.mem_cons.mp hci with rfl | hci'
          · cases sLast with
            | false => exact False.elim (hneF rfl)
            | true => simp [ilEqPosClause, QClause.eval, QLit.eval, hx_last]
          · obtain rfl := List.mem_singleton.mp hci'
            cases sLast with
            | true => exact False.elim (hneF rfl)
            | false => simp [ilEqNegClause, QClause.eval, QLit.eval, hx_last]
        · have hti := ht_prev i (by omega)
          rcases List.mem_cons.mp hci with rfl | hci'
          · simp [ilEqPosClause, QClause.eval, QLit.eval, hti]
          · obtain rfl := List.mem_singleton.mp hci'; simp [ilEqNegClause, QClause.eval, QLit.eval, hti]
      · obtain rfl := List.mem_singleton.mp h2
        refine (QClause.eval_eq_true_iff _ _).mpr ⟨⟨3 * (n - 1) + 2, true⟩,
          List.mem_map_of_mem (List.mem_range.mpr (by omega)), by simp [QLit.eval, ht_last]⟩
    have htarget : IsTargetClauseSet (ilSCEQFormula n) F := by
      refine ⟨hF, ⟨⟨fun v _ => eFun v, fun _ _ _ _ _ => rfl⟩, fun U => ?_⟩⟩
      have hpb := (playBoth_spec (ilSCEQFormula n) ⟨fun v _ => eFun v, fun _ _ _ _ _ => rfl⟩ U).1
      refine hsat_nonT _ ?_ ?_ fun i hi => ?_
      · have hq0 : quantOf (ilSCEQFormula n).qprefix (3 * (n - 1)) = some .exist := by
          change quantOf (ilSCEQPrefix n) (3 * (n - 1)) = some .exist
          rw [ilSCEQPrefix_quantOf n (by omega)]; simp [Nat.mul_mod_right]
        rw [hpb _ hq0]; simp [eFun]
      · have hq2 : quantOf (ilSCEQFormula n).qprefix (3 * (n - 1) + 2) = some .exist := by
          change quantOf (ilSCEQPrefix n) (3 * (n - 1) + 2) = some .exist
          rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * (n - 1) + 2) % 3 = 2 from by omega]
        rw [hpb _ hq2]; simp [eFun]
      · have hqi : quantOf (ilSCEQFormula n).qprefix (3 * i + 2) = some .exist := by
          change quantOf (ilSCEQPrefix n) (3 * i + 2) = some .exist
          rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * i + 2) % 3 = 2 from by omega]
        rw [hpb _ hqi]
        dsimp only [eFun]
        simp only [show 3 * i + 2 ≠ 3 * (n - 1) from by omega,
          show 3 * i + 2 ≠ 3 * (n - 1) + 2 from by omega, ↓reduceIte]
    -- `2 ^ (n - 1)` plays fixing `x_{n-1} = sLast`, `t_{n-1} = true`, `t_i = false` (`i < n - 1`),
    -- and varying `x_0, ..., x_{n-2}` freely across `ConstructiveKarpLipton.wordsOfLen (n - 1)`!
    let playOf (bs : List Bool) : QAssign := fun v =>
      if v = 3 * (n - 1) then sLast
      else if v = 3 * (n - 1) + 2 then true
      else if v % 3 = 0 then bs.getD (v / 3) false
      else false
    let inputs : List QAssign := (ConstructiveKarpLipton.wordsOfLen (n - 1)).map playOf
    have hforce : ∀ S : UnivStrategy (ilSCEQFormula n), S.falsifies →
        ∀ bs ∈ ConstructiveKarpLipton.wordsOfLen (n - 1),
          evalMatrix (nonTargetClauses (ilSCEQFormula n) F) (S.playAssign (playOf bs)) = true ∧
          (strategyBlockResponse S (univVars (ilSCEQFormula n).qprefix) (playOf bs)).take (n - 1) = bs := by
      intro S hS bs hbs
      have hbs_len : bs.length = n - 1 := (ConstructiveKarpLipton.mem_wordsOfLen_iff (n - 1) bs).mp hbs
      refine ⟨?_, ?_⟩
      · refine hsat_nonT _ ?_ ?_ fun i hi => ?_
        · have hqx : quantOf (ilSCEQFormula n).qprefix (3 * (n - 1)) = some .exist := by
            change quantOf (ilSCEQPrefix n) (3 * (n - 1)) = some .exist
            rw [ilSCEQPrefix_quantOf n (by omega)]; simp [Nat.mul_mod_right]
          rw [UnivStrategy.playAssign]
          simp only [hqx, show (some Quant.exist == some Quant.univ) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, playOf]
        · have hqt : quantOf (ilSCEQFormula n).qprefix (3 * (n - 1) + 2) = some .exist := by
            change quantOf (ilSCEQPrefix n) (3 * (n - 1) + 2) = some .exist
            rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * (n - 1) + 2) % 3 = 2 from by omega]
          rw [UnivStrategy.playAssign]
          simp only [hqt, show (some Quant.exist == some Quant.univ) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, playOf, show 3 * (n - 1) + 2 ≠ 3 * (n - 1) from by omega]
        · have hqt : quantOf (ilSCEQFormula n).qprefix (3 * i + 2) = some .exist := by
            change quantOf (ilSCEQPrefix n) (3 * i + 2) = some .exist
            rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * i + 2) % 3 = 2 from by omega]
          rw [UnivStrategy.playAssign]
          simp only [hqt, show (some Quant.exist == some Quant.univ) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          dsimp only [playOf]
          simp only [show 3 * i + 2 ≠ 3 * (n - 1) from by omega, show 3 * i + 2 ≠ 3 * (n - 1) + 2 from by omega,
            show (3 * i + 2) % 3 = 2 from by omega, Nat.succ_ne_zero, ↓reduceIte]
      · rw [ilSCEQ_univVars, strategyBlockResponse, List.map_map]
        refine List.ext_getElem (by simp [hbs_len]) fun i hi1 hi2 => ?_
        have hilt : i < n - 1 := by omega
        rw [List.getElem_take, List.getElem_map, List.getElem_range]
        dsimp only [Function.comp_apply]
        by_contra hne
        -- Flip `t_i := true` and `t_{n-1} := false`! Since `t_i` and `t_{n-1}` are both strictly right of `u_i`,
        -- `S.resp (3 * i + 1)` is unchanged, and every clause of `ilSCEQFormula n` evaluates to `true`!
        let e' : QAssign := updateAssign (updateAssign (playOf bs) (3 * (n - 1) + 2) false) (3 * i + 2) true
        have hsat : evalMatrix (ilSCEQFormula n).matrix (S.playAssign e') = true := by
          refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp h1
            have hjlt := List.mem_range.mp hj
            have hqtj : quantOf (ilSCEQFormula n).qprefix (3 * j + 2) = some .exist := by
              change quantOf (ilSCEQPrefix n) (3 * j + 2) = some .exist
              rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * j + 2) % 3 = 2 from by omega]
            by_cases hji : j = i
            · subst hji
              have hqx : quantOf (ilSCEQFormula n).qprefix (3 * j) = some .exist := by
                change quantOf (ilSCEQPrefix n) (3 * j) = some .exist
                rw [ilSCEQPrefix_quantOf n (by omega)]; simp [Nat.mul_mod_right]
              have hqu : quantOf (ilSCEQFormula n).qprefix (3 * j + 1) = some .univ := by
                change quantOf (ilSCEQPrefix n) (3 * j + 1) = some .univ
                rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * j + 1) % 3 = 1 from by omega]
              have hresp_eq : S.resp (3 * j + 1) e' = S.resp (3 * j + 1) (playOf bs) := by
                apply S.respects_prefix (3 * j + 1) hqu
                intro x hqx' hlt
                have hx_lt : x < 3 * n := by
                  have hm := mem_vars_of_quantOf_eq_some hqx'
                  change x ∈ prefixVars (ilSCEQPrefix n) at hm
                  rwa [ilSCEQPrefix_vars, List.mem_range] at hm
                change levelOf (ilSCEQPrefix n) x < levelOf (ilSCEQPrefix n) (3 * j + 1) at hlt
                rw [ilSCEQPrefix_levelOf n hx_lt, ilSCEQPrefix_levelOf n (by omega)] at hlt
                dsimp only [e']
                rw [updateAssign_ne _ (by omega), updateAssign_ne _ (by omega)]
              have hpx : S.playAssign e' (3 * j) = bs[j]'hi2 := by
                rw [UnivStrategy.playAssign]
                simp only [hqx, show (some Quant.exist == some Quant.univ) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte]
                dsimp only [e']
                rw [updateAssign_ne _ (by omega), updateAssign_ne _ (by omega)]
                dsimp only [playOf]
                simp only [show 3 * j ≠ 3 * (n - 1) from by omega, show 3 * j ≠ 3 * (n - 1) + 2 from by omega,
                  Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 3),
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
              have hpu : S.playAssign e' (3 * j + 1) = S.resp (3 * j + 1) (playOf bs) := by
                simp [UnivStrategy.playAssign, hqu, hresp_eq]
              rcases List.mem_cons.mp hcj with rfl | hcj'
              · cases hb : bs[j]'hi2 <;> cases hr : S.resp (3 * j + 1) (playOf bs) <;>
                  simp [ilEqPosClause, QClause.eval, QLit.eval, hpx, hpu, hb, hr] at hne ⊢
              · obtain rfl := List.mem_singleton.mp hcj'
                cases hb : bs[j]'hi2 <;> cases hr : S.resp (3 * j + 1) (playOf bs) <;>
                  simp [ilEqNegClause, QClause.eval, QLit.eval, hpx, hpu, hb, hr] at hne ⊢
            · have hptj : S.playAssign e' (3 * j + 2) = false := by
                rw [UnivStrategy.playAssign]
                simp only [hqtj, show (some Quant.exist == some Quant.univ) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte]
                dsimp only [e']
                rw [updateAssign_ne _ (by omega : 3 * j + 2 ≠ 3 * i + 2)]
                by_cases hjl : j = n - 1
                · subst hjl; exact updateAssign_self _ _ _
                · rw [updateAssign_ne _ (by omega : 3 * j + 2 ≠ 3 * (n - 1) + 2)]
                  dsimp only [playOf]
                  simp only [show 3 * j + 2 ≠ 3 * (n - 1) from by omega,
                    show 3 * j + 2 ≠ 3 * (n - 1) + 2 from by omega,
                    show (3 * j + 2) % 3 = 2 from by omega, Nat.succ_ne_zero, ↓reduceIte]
              rcases List.mem_cons.mp hcj with rfl | hcj'
              · simp [ilEqPosClause, QClause.eval, QLit.eval, hptj]
              · obtain rfl := List.mem_singleton.mp hcj'; simp [ilEqNegClause, QClause.eval, QLit.eval, hptj]
          · obtain rfl := List.mem_singleton.mp h2
            have hqti : quantOf (ilSCEQFormula n).qprefix (3 * i + 2) = some .exist := by
              change quantOf (ilSCEQPrefix n) (3 * i + 2) = some .exist
              rw [ilSCEQPrefix_quantOf n (by omega)]; simp [show (3 * i + 2) % 3 = 2 from by omega]
            refine (QClause.eval_eq_true_iff _ _).mpr ⟨⟨3 * i + 2, true⟩,
              List.mem_map_of_mem (List.mem_range.mpr (by omega)), ?_⟩
            simp [QLit.eval, UnivStrategy.playAssign, hqti, e', updateAssign_self]
        rw [hS e'] at hsat; cases hsat
    have hcost_ge : 2 ^ (n - 1) ≤ qbfTargetTotalCost (ilSCEQFormula n) F := by
      have h1 := qbfTargetTotalCost_ge_of_distinct (F := F) hfal inputs
        (fun S hS e he => by
          obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp he; exact (hforce S hS bs hbs).1)
        (fun S hS i j hij heq => by
          let W := ConstructiveKarpLipton.wordsOfLen (n - 1)
          have hlen_i : inputs.length = W.length := List.length_map _
          have hiw : i.val < W.length := hlen_i ▸ i.isLt
          have hjw : j.val < W.length := hlen_i ▸ j.isLt
          have hget : ∀ (k : Nat) (hk : k < W.length),
              inputs[k]'(hlen_i.symm ▸ hk) = playOf (W[k]'hk) := fun k hk => by simp [inputs, W]
          have htake := congrArg (List.take (n - 1)) heq
          rw [hget i.val hiw, hget j.val hjw,
            (hforce S hS _ (List.getElem_mem hiw)).2, (hforce S hS _ (List.getElem_mem hjw)).2] at htake
          have hval_eq : (⟨i.val, hiw⟩ : Fin W.length) = ⟨j.val, hjw⟩ :=
            List.nodup_iff_injective_getElem.mp (ConstructiveKarpLipton.wordsOfLen_nodup (n - 1)) htake
          exact hij (Fin.ext (congrArg (Fin.val (n := W.length)) hval_eq)))
      simpa [inputs, ConstructiveKarpLipton.wordsOfLen_length] using h1
    have h34 := sb22_theorem34_tail_separates_qRes_from_quRes
      (F := F) (eVars := eVars) (hlenE := (tlSCEQ_eVars_spec n).1)
      (hndE := (tlSCEQ_eVars_spec n).2.1) (hdisjE := (tlSCEQ_eVars_spec n).2.2)
      (hF_sub := hF) hfal (ilSCEQ_qResProof n)
    refine ⟨htarget, hcost_ge, fun πQ => Nat.le_trans hcost_ge (h34.1 πQ), ?_⟩
    obtain ⟨πU, hszU⟩ := h34.2
    refine ⟨πU, ?_⟩
    have hlen_u : (univVars (ilSCEQFormula n).qprefix).length = n := by rw [ilSCEQ_univVars]; simp
    have hszU' : πU.size ≤ 3 * n + 1 * (n + 1) + (7 * n + 1) :=
      calc πU.size
          ≤ 3 * (univVars (ilSCEQFormula n).qprefix).length +
              F.length * ((univVars (ilSCEQFormula n).qprefix).length + 1) +
              (ilSCEQ_qResProof n).size := hszU
        _ = 3 * n + 1 * (n + 1) + (7 * n + 1) := by
            rw [hlen_u, ilSCEQ_qResProof_size]; rfl
    exact Nat.le_trans hszU' (by omega)
  exact ⟨hboth true, hboth false⟩

/-! ## Section 4: Self-Delimiting `PCNF` Coding & Clocked `BMPolyTimeFn` QBF Family Generators -/

/-- Unary-word encoding of a natural number (`k ↦ [true, ..., true]`). -/
def encNatW (k : Nat) : Word := List.replicate k true

/-- Self-delimiting `pairWord` encoding of a `QLit`. -/
def encQLitW (l : QLit) : Word := pairWord [l.sign] (encNatW l.var)

/-- Self-delimiting `pairWord` encoding of a list of items. -/
def encListW {α : Type} (enc : α → Word) : List α → Word
  | [] => []
  | x :: xs => pairWord (enc x) (encListW enc xs)

/-- Self-delimiting `pairWord` encoding of a `QClause`. -/
def encQClauseW (c : QClause) : Word := encListW encQLitW c

/-- Self-delimiting `pairWord` encoding of a prefix entry `(q, v)`. -/
def encPrefixEntryW (p : Quant × Nat) : Word := pairWord [p.1 == .univ] (encNatW p.2)

/-- Self-delimiting `pairWord` encoding of a quantifier `Prefix`. -/
def encPrefixW (P : Prefix) : Word := encListW encPrefixEntryW P

/-- Self-delimiting `pairWord` encoding of the raw prefix and matrix of a `PCNF`. -/
def encRawPCNFW (P : Prefix) (M : List QClause) : Word :=
  pairWord (encPrefixW P) (encListW encQClauseW M)

/-- Self-delimiting `pairWord` encoding of a `PCNF`. -/
def encPCNFW (Φ : PCNF) : Word := encRawPCNFW Φ.qprefix Φ.matrix

/-- Decode a `QLit` from `encQLitW`. -/
def decQLitW (w : Word) : Option QLit :=
  match unpairWord w with
  | some ([s], vW) => some ⟨vW.length, s⟩
  | _ => none

/-- Decode a prefix entry `(Quant × Nat)` from `encPrefixEntryW`. -/
def decPrefixEntryW (w : Word) : Option (Quant × Nat) :=
  match unpairWord w with
  | some ([b], vW) => some (if b then .univ else .exist, vW.length)
  | _ => none

private theorem unpairWord_snd_lt {w x y : Word} (h : unpairWord w = some (x, y)) :
    y.length < w.length := by
  unfold unpairWord at h
  cases hp : SATCertificate.parseUnary w with
  | none => rw [hp] at h; cases h
  | some p =>
      rcases p with ⟨n, rest⟩
      rw [hp] at h; dsimp only at h
      split_ifs at h with hle
      injection h with hxy
      have hy : y = rest.drop n := (congrArg Prod.snd hxy).symm
      have hw := SATCertificate.parseUnary_sound hp
      have hlen_w : w.length = (SATCertificate.unary n).length + rest.length := by
        rw [hw, List.length_append]
      have hlen_u : 1 ≤ (SATCertificate.unary n).length := by
        simp [SATCertificate.unary]
      rw [hy, List.length_drop]; omega

/-- Decode a `pairWord`-linked list `encListW enc xs` by recursion on word length. -/
def decListW {α : Type} (dec : Word → Option α) (w : Word) : Option (List α) :=
  match w with
  | [] => some []
  | b :: rest =>
      match h : unpairWord (b :: rest) with
      | none => none
      | some (hdW, tlW) =>
          have _ht : tlW.length < (b :: rest).length := unpairWord_snd_lt h
          match dec hdW, decListW dec tlW with
          | some x, some xs => some (x :: xs)
          | _, _ => none
termination_by w.length
decreasing_by simp only [List.length_cons] at _ht; omega

/-- Decode a raw `(Prefix × List QClause)` pair from `encRawPCNFW`. -/
def decRawPCNFW (w : Word) : Option (Prefix × List QClause) :=
  match unpairWord w with
  | none => none
  | some (pW, mW) =>
      match decListW decPrefixEntryW pW, decListW (decListW decQLitW) mW with
      | some P, some M => some (P, M)
      | _, _ => none

private theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h
  have h1 := congrArg List.length h
  simp [pairWord, SATCertificate.unary] at h1

private theorem decListW_encListW {α : Type} (enc : α → Word) (dec : Word → Option α)
    (hinv : ∀ a, dec (enc a) = some a) (xs : List α) :
    decListW dec (encListW enc xs) = some xs := by
  induction xs with
  | nil => unfold encListW decListW; rfl
  | cons x rest ih =>
      dsimp only [encListW]
      have hne := pairWord_ne_nil (enc x) (encListW enc rest)
      cases hpw : pairWord (enc x) (encListW enc rest) with
      | nil => exact False.elim (hne hpw)
      | cons b bs =>
          have hunp : unpairWord (b :: bs) = some (enc x, encListW enc rest) := by
            rw [← hpw]; exact unpairWord_pairWord _ _
          unfold decListW
          split
          · rename_i h; rw [hunp] at h; cases h
          · rename_i hdW tlW h
            rw [hunp] at h; injection h with hpair
            have h1 : hdW = enc x := (congrArg Prod.fst hpair).symm
            have h2 : tlW = encListW enc rest := (congrArg Prod.snd hpair).symm
            subst h1; subst h2; simp only [hinv x, ih]

/-- Exact round-trip soundness of `encPCNFW` / `decRawPCNFW` for every `PCNF`. -/
theorem decRawPCNFW_encPCNFW (Φ : PCNF) :
    decRawPCNFW (encPCNFW Φ) = some (Φ.qprefix, Φ.matrix) := by
  dsimp only [encPCNFW, encRawPCNFW, decRawPCNFW]
  rw [unpairWord_pairWord]
  have hP : decListW decPrefixEntryW (encPrefixW Φ.qprefix) = some Φ.qprefix :=
    decListW_encListW encPrefixEntryW decPrefixEntryW (fun p => by
      rcases p with ⟨(_ | _), v⟩ <;> simp [encPrefixEntryW, decPrefixEntryW, unpairWord_pairWord, encNatW]) _
  have hM : decListW (decListW decQLitW) (encListW encQClauseW Φ.matrix) = some Φ.matrix :=
    decListW_encListW encQClauseW (decListW decQLitW) (fun c =>
      decListW_encListW encQLitW decQLitW (fun l => by
        cases l; simp [encQLitW, decQLitW, unpairWord_pairWord, encNatW]) c) _
  dsimp only; rw [hP, hM]

private theorem pairWord_len_le (x y : Word) : (pairWord x y).length ≤ 2 * x.length + y.length + 1 := by
  simp [pairWord, SATCertificate.unary]; omega

private theorem pairWord3_len_le (x y z : Word) :
    (pairWord x (pairWord y (pairWord z []))).length ≤ 2 * x.length + 2 * y.length + 2 * z.length + 3 := by
  have h1 := pairWord_len_le x (pairWord y (pairWord z []))
  have h2 := pairWord_len_le y (pairWord z [])
  have h3 := pairWord_len_le z []
  simp only [List.length_nil] at h3; omega

private theorem foldr_pairWord_len_le {α : Type} (f : α → Word) (xs : List α) (base : Word) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.foldr (fun x acc => pairWord (f x) acc) base).length ≤ base.length + xs.length * (2 * B + 1) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr_cons, List.length_cons]
      have hp := pairWord_len_le (f a) (as.foldr (fun x acc => pairWord (f x) acc) base)
      have ha := hf a List.mem_cons_self
      have hr := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
      have hsm : (as.length + 1) * (2 * B + 1) = as.length * (2 * B + 1) + (2 * B + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem encListW_append {α : Type} (enc : α → Word) (xs ys : List α) :
    encListW enc (xs ++ ys) = (xs.foldr (fun x acc => pairWord (enc x) acc) (encListW enc ys)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [encListW, ih]

private theorem mul_linear_le_sq (n C : Nat) :
    n * (C * n + C) ≤ C * ((n + 1) * (n + 1)) := by
  have h1 : C * n + C = C * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]
  rw [h1]
  calc n * (C * (n + 1))
      ≤ (n + 1) * (C * (n + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = C * ((n + 1) * (n + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) C, Nat.mul_assoc]

/-- Core helper: build `List.replicate w.length true` in `CorePolyTimeFn`. -/
private theorem core_unaryOf : CorePolyTimeFn (fun w : Word => List.replicate w.length true) := by
  let stepU : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (true :: out)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstepU : CorePolyTimeFn
      (fun p => stepU ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of hout true))).of_eq fun p => by
        dsimp only [stepU]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstepU
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 4 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hsum⟩ => by
      have hlen_acc : acc.length ≤ 4 * (u.length + 1) ^ 1 := by
        rw [hacc_eq]; have := pairWord_len_le rem out; simp only [Nat.pow_one]; omega
      refine ⟨hlen_acc, ?_⟩
      dsimp only [stepU]; rw [hacc_eq, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], out, rfl, hsum⟩
      | cons _ rs => exact ⟨rs, true :: out, rfl, by simp at hsum ⊢; omega⟩)
  exact (core_comp core_snd hloop).of_eq fun w => by
    have hfold : ∀ (xs rem out : Word), xs.length = rem.length →
        xs.foldl (fun a b => stepU b a w) (pairWord rem out) =
          pairWord [] (List.replicate xs.length true ++ out) := by
      intro xs; induction xs with
      | nil => intro rem out h; cases rem with | nil => rfl | cons _ _ => cases h
      | cons _ rest ih =>
          intro rem out h
          cases rem with
          | nil => cases h
          | cons _ rs =>
              simp only [List.foldl_cons, stepU, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              rw [ih rs (true :: out) (Nat.succ.inj h)]
              congr 1
              have hrep : ∀ m : Nat,
                  List.replicate m true ++ (true :: out) = List.replicate (m + 1) true ++ out := by
                intro m; induction m with
                | zero => rfl
                | succ m' ihm => simp [List.replicate_succ, ihm]
              exact hrep rest.length
    simp only [hfold w w [] rfl, sndWord_pairWord, List.append_nil]

/-- Generic countdown-loop builder in `CorePolyTimeFn`: folds `k = w.length - 1, ..., 0`
in reverse to emit `encListW encItem ((List.range w.length).map item)` in exact forward order! -/
private theorem core_buildRangeEncList
    (itemFn : Word → Word → Word)
    (hitem : CorePolyTimeFn (fun p : Word => itemFn (fstWord p) (sndWord p)))
    (cI kI : Nat)
    (hlenI : ∀ kW u, kW.length ≤ u.length → (itemFn kW u).length ≤ cI * (u.length + 1) ^ kI)
    (initFn : Word → Word) (hinit : CorePolyTimeFn initFn)
    (c0 k0 : Nat) (hlen0 : ∀ u, (initFn u).length ≤ c0 * (u.length + 1) ^ k0) :
    CorePolyTimeFn (fun w : Word =>
      (List.range w.length).foldr (fun k acc => pairWord (itemFn (encNatW k) w) acc) (initFn w)) := by
  let uFn : Word → Word := fun w => List.replicate w.length true
  have huFn : CorePolyTimeFn uFn := core_unaryOf
  let stepB : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else
      let kW := rem.tail
      pairWord kW (pairWord (itemFn kW u) out)
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hkW := core_tailW_of hrem
  have hitemApp : CorePolyTimeFn (fun p => itemFn (fstWord (fstWord (sndWord p))).tail (sndWord (sndWord p))) :=
    (core_comp hitem (core_pair hkW hu)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstepB : CorePolyTimeFn (fun p => stepB ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair hkW (core_pair hitemApp hout))).of_eq fun p => by
      dsimp only [stepB]; cases fstWord (fstWord (sndWord p)) <;> rfl
  let K := max kI k0
  let B := 2 * cI + c0 + 1
  have hloop := core_loopBits_bounded core_id (core_pair huFn hinit) hstepB
    (fun u acc => ∃ (rem out : Word), acc = pairWord rem out ∧ rem.length ≤ u.length ∧
      out.length ≤ c0 * (u.length + 1) ^ k0 + (u.length - rem.length) * (2 * cI * (u.length + 1) ^ kI + 1))
    (2 * cI + c0 + 5) (K + 1)
    (fun u => ⟨uFn u, initFn u, rfl, by simp [uFn], by simp [uFn, hlen0 u]⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hrem_le, hout_le⟩ => by
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hpowI : (u.length + 1) ^ kI ≤ (u.length + 1) ^ K := Nat.pow_le_pow_right hn1 (le_max_left _ _)
      have hpow0 : (u.length + 1) ^ k0 ≤ (u.length + 1) ^ K := Nat.pow_le_pow_right hn1 (le_max_right _ _)
      have h1K : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow _ _ hn1
      have hK1 : (u.length + 1) ^ (K + 1) = (u.length + 1) * (u.length + 1) ^ K := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hout_bound : out.length ≤ (c0 + 2 * cI + 1) * (u.length + 1) ^ (K + 1) := by
        have h1 : c0 * (u.length + 1) ^ k0 ≤ c0 * (u.length + 1) ^ (K + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_trans hpow0 (Nat.pow_le_pow_right hn1 (Nat.le_succ K)))
        have h2 : (u.length - rem.length) * (2 * cI * (u.length + 1) ^ kI + 1) ≤
            (u.length + 1) * ((2 * cI + 1) * (u.length + 1) ^ K) := by
          refine Nat.mul_le_mul (by omega) ?_
          have h2a : 2 * cI * (u.length + 1) ^ kI ≤ 2 * cI * (u.length + 1) ^ K :=
            Nat.mul_le_mul_left _ hpowI
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2' : (u.length + 1) * ((2 * cI + 1) * (u.length + 1) ^ K) =
            (2 * cI + 1) * (u.length + 1) ^ (K + 1) := by
          rw [hK1, ← Nat.mul_assoc, Nat.mul_comm (u.length + 1) (2 * cI + 1), Nat.mul_assoc]
        have h3 : (c0 + 2 * cI + 1) * (u.length + 1) ^ (K + 1) =
            c0 * (u.length + 1) ^ (K + 1) + (2 * cI + 1) * (u.length + 1) ^ (K + 1) := by
          rw [Nat.add_assoc, Nat.add_mul]
        omega
      have hrem_bound : 2 * rem.length + 1 ≤ 3 * (u.length + 1) ^ (K + 1) := by
        have : u.length + 1 ≤ (u.length + 1) ^ (K + 1) := by
          rw [hK1]; exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one h1K)
        omega
      have hlen_acc : acc.length ≤ (2 * cI + c0 + 5) * (u.length + 1) ^ (K + 1) := by
        rw [hacc_eq]
        have hp := pairWord_len_le rem out
        have hexp : (2 * cI + c0 + 5) * (u.length + 1) ^ (K + 1) =
            (c0 + 2 * cI + 1) * (u.length + 1) ^ (K + 1) + 4 * (u.length + 1) ^ (K + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        have h34 : 3 * (u.length + 1) ^ (K + 1) ≤ 4 * (u.length + 1) ^ (K + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨hlen_acc, ?_⟩
      dsimp only [stepB]; rw [hacc_eq, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], out, rfl, hrem_le, hout_le⟩
      | cons _ rs =>
          refine ⟨rs, pairWord (itemFn rs u) out, rfl, by simp at hrem_le; omega, ?_⟩
          have hp := pairWord_len_le (itemFn rs u) out
          have hi_le := hlenI rs u (by simp at hrem_le; omega)
          have hsub_eq : u.length - rs.length = (u.length - (rs.length + 1)) + 1 := by
            simp at hrem_le; omega
          simp only [List.length_cons] at hout_le
          have h2c : 2 * cI * (u.length + 1) ^ kI = 2 * (cI * (u.length + 1) ^ kI) := Nat.mul_assoc 2 cI _
          rw [hsub_eq, Nat.add_mul, Nat.one_mul]
          rw [h2c] at hout_le ⊢
          omega)
  have hfin := core_comp core_snd hloop
  exact hfin.of_eq fun w => by
    have hfold : ∀ (xs : Word) (m : Nat) (out : Word), xs.length = m →
        xs.foldl (fun a b => stepB b a w) (pairWord (encNatW m) out) =
          pairWord [] ((List.range m).foldr (fun k acc => pairWord (itemFn (encNatW k) w) acc) out) := by
      intro xs; induction xs with
      | nil => intro m out h; cases m with | zero => rfl | succ _ => cases h
      | cons _ rest ih =>
          intro m out h
          cases m with
          | zero => cases h
          | succ m' =>
              have hrep : encNatW (m' + 1) = true :: encNatW m' := by simp [encNatW, List.replicate_succ]
              simp only [List.foldl_cons, stepB, fstWord_pairWord, sndWord_pairWord, hrep,
                List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              rw [ih m' (pairWord (itemFn (encNatW m') w) out) (Nat.succ.inj h),
                List.range_succ, List.foldr_append]
              rfl
    change sndWord (w.foldl (fun a b => stepB b a w) (pairWord (encNatW w.length) (initFn w))) = _
    rw [hfold w w.length (initFn w) rfl, sndWord_pairWord]

/-- Core helper: fold over `List.range w.length` prepending a fixed list of items per index `k`. -/
private theorem core_buildRangeEncFlatMap2
    (item1Fn item2Fn : Word → Word → Word)
    (h1 : CorePolyTimeFn (fun p : Word => item1Fn (fstWord p) (sndWord p)))
    (h2 : CorePolyTimeFn (fun p : Word => item2Fn (fstWord p) (sndWord p)))
    (cI kI : Nat)
    (hlen1 : ∀ kW u, kW.length ≤ u.length → (item1Fn kW u).length ≤ cI * (u.length + 1) ^ kI)
    (hlen2 : ∀ kW u, kW.length ≤ u.length → (item2Fn kW u).length ≤ cI * (u.length + 1) ^ kI)
    (initFn : Word → Word) (hinit : CorePolyTimeFn initFn)
    (c0 k0 : Nat) (hlen0 : ∀ u, (initFn u).length ≤ c0 * (u.length + 1) ^ k0) :
    CorePolyTimeFn (fun w : Word =>
      (List.range w.length).foldr
        (fun k acc => pairWord (item1Fn (encNatW k) w) (pairWord (item2Fn (encNatW k) w) acc))
        (initFn w)) := by
  let uFn : Word → Word := fun w => List.replicate w.length true
  have huFn : CorePolyTimeFn uFn := core_unaryOf
  let stepB : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else
      let kW := rem.tail
      pairWord kW (pairWord (item1Fn kW u) (pairWord (item2Fn kW u) out))
  have hacc := core_fst_of core_snd; have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc; have hkW := core_tailW_of hrem
  have ha1 : CorePolyTimeFn (fun p => item1Fn (fstWord (fstWord (sndWord p))).tail (sndWord (sndWord p))) :=
    (core_comp h1 (core_pair hkW hu)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have ha2 : CorePolyTimeFn (fun p => item2Fn (fstWord (fstWord (sndWord p))).tail (sndWord (sndWord p))) :=
    (core_comp h2 (core_pair hkW hu)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstepB : CorePolyTimeFn (fun p => stepB ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair hkW (core_pair ha1 (core_pair ha2 hout)))).of_eq
      fun p => by dsimp only [stepB]; cases fstWord (fstWord (sndWord p)) <;> rfl
  let K := max kI k0
  have hloop := core_loopBits_bounded core_id (core_pair huFn hinit) hstepB
    (fun u acc => ∃ (rem out : Word), acc = pairWord rem out ∧ rem.length ≤ u.length ∧
      out.length ≤ c0 * (u.length + 1) ^ k0 + (u.length - rem.length) * (4 * cI * (u.length + 1) ^ kI + 2))
    (4 * cI + c0 + 6) (K + 1)
    (fun u => ⟨uFn u, initFn u, rfl, by simp [uFn], by simp [uFn, hlen0 u]⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hrem_le, hout_le⟩ => by
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hpowI : (u.length + 1) ^ kI ≤ (u.length + 1) ^ K := Nat.pow_le_pow_right hn1 (le_max_left _ _)
      have hpow0 : (u.length + 1) ^ k0 ≤ (u.length + 1) ^ K := Nat.pow_le_pow_right hn1 (le_max_right _ _)
      have h1K : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow _ _ hn1
      have hK1 : (u.length + 1) ^ (K + 1) = (u.length + 1) * (u.length + 1) ^ K := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hout_bound : out.length ≤ (c0 + 4 * cI + 2) * (u.length + 1) ^ (K + 1) := by
        have h1' : c0 * (u.length + 1) ^ k0 ≤ c0 * (u.length + 1) ^ (K + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_trans hpow0 (Nat.pow_le_pow_right hn1 (Nat.le_succ K)))
        have h2' : (u.length - rem.length) * (4 * cI * (u.length + 1) ^ kI + 2) ≤
            (u.length + 1) * ((4 * cI + 2) * (u.length + 1) ^ K) := by
          refine Nat.mul_le_mul (by omega) ?_
          have h2a : 4 * cI * (u.length + 1) ^ kI ≤ 4 * cI * (u.length + 1) ^ K :=
            Nat.mul_le_mul_left _ hpowI
          rw [Nat.add_mul]; omega
        have h2'' : (u.length + 1) * ((4 * cI + 2) * (u.length + 1) ^ K) =
            (4 * cI + 2) * (u.length + 1) ^ (K + 1) := by
          rw [hK1, ← Nat.mul_assoc, Nat.mul_comm (u.length + 1) (4 * cI + 2), Nat.mul_assoc]
        have h3' : (c0 + 4 * cI + 2) * (u.length + 1) ^ (K + 1) =
            c0 * (u.length + 1) ^ (K + 1) + (4 * cI + 2) * (u.length + 1) ^ (K + 1) := by
          rw [Nat.add_assoc, Nat.add_mul]
        omega
      have hrem_bound : 2 * rem.length + 1 ≤ 4 * (u.length + 1) ^ (K + 1) := by
        have : u.length + 1 ≤ (u.length + 1) ^ (K + 1) := by
          rw [hK1]; exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one h1K)
        omega
      have hlen_acc : acc.length ≤ (4 * cI + c0 + 6) * (u.length + 1) ^ (K + 1) := by
        rw [hacc_eq]; have hp := pairWord_len_le rem out
        have hexp : (4 * cI + c0 + 6) * (u.length + 1) ^ (K + 1) =
            (c0 + 4 * cI + 2) * (u.length + 1) ^ (K + 1) + 4 * (u.length + 1) ^ (K + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      refine ⟨hlen_acc, ?_⟩
      dsimp only [stepB]; rw [hacc_eq, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], out, rfl, hrem_le, hout_le⟩
      | cons _ rs =>
          refine ⟨rs, pairWord (item1Fn rs u) (pairWord (item2Fn rs u) out), rfl, by simp at hrem_le; omega, ?_⟩
          have hp1 := pairWord_len_le (item1Fn rs u) (pairWord (item2Fn rs u) out)
          have hp2 := pairWord_len_le (item2Fn rs u) out
          have hi1 := hlen1 rs u (by simp at hrem_le; omega)
          have hi2 := hlen2 rs u (by simp at hrem_le; omega)
          have hsub_eq : u.length - rs.length = (u.length - (rs.length + 1)) + 1 := by
            simp at hrem_le; omega
          simp only [List.length_cons] at hout_le
          have h4c : 4 * cI * (u.length + 1) ^ kI = 4 * (cI * (u.length + 1) ^ kI) := Nat.mul_assoc 4 cI _
          rw [hsub_eq, Nat.add_mul, Nat.one_mul]
          rw [h4c] at hout_le ⊢; omega)
  exact (core_comp core_snd hloop).of_eq fun w => by
    have hfold : ∀ (xs : Word) (m : Nat) (out : Word), xs.length = m →
        xs.foldl (fun a b => stepB b a w) (pairWord (encNatW m) out) =
          pairWord [] ((List.range m).foldr
            (fun k acc => pairWord (item1Fn (encNatW k) w) (pairWord (item2Fn (encNatW k) w) acc)) out) := by
      intro xs; induction xs with
      | nil => intro m out h; cases m with | zero => rfl | succ _ => cases h
      | cons _ rest ih =>
          intro m out h; cases m with | zero => cases h | succ m' =>
            have hrep : encNatW (m' + 1) = true :: encNatW m' := by simp [encNatW, List.replicate_succ]
            simp only [List.foldl_cons, stepB, fstWord_pairWord, sndWord_pairWord, hrep,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih m' (pairWord (item1Fn (encNatW m') w) (pairWord (item2Fn (encNatW m') w) out)) (Nat.succ.inj h),
              List.range_succ, List.foldr_append]; rfl
    change sndWord (w.foldl (fun a b => stepB b a w) (pairWord (encNatW w.length) (initFn w))) = _
    rw [hfold w w.length (initFn w) rfl, sndWord_pairWord]

/-- Clocked `Type 0` binary-word family generator for `ilSCEQFormula` (`w ↦ encPCNFW (ilSCEQFormula w.length)`). -/
def genIlSCEQWord (w : Word) : Word := encPCNFW (ilSCEQFormula w.length)

/-- Clocked `Type 0` binary-word family generator for `tlSCEQFormula` (`w ↦ encPCNFW (tlSCEQFormula w.length)`). -/
def genTlSCEQWord (w : Word) : Word := encPCNFW (tlSCEQFormula w.length)

/-- Clocked `Type 0` binary-word family generator for `eqFormula` (`w ↦ encPCNFW (eqFormula w.length)`). -/
def genEqFormulaWord (w : Word) : Word := encPCNFW (eqFormula w.length)

private theorem encListW_flatMap_eq {α β : Type} (enc : β → Word) (f : α → List β) (xs : List α) :
    encListW enc (xs.flatMap f) =
      xs.foldr (fun a acc => (f a).foldr (fun b acc' => pairWord (enc b) acc') acc) [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.foldr_cons, encListW_append, ih]

private theorem encListW_map_eq {α β : Type} (enc : β → Word) (f : α → β) (xs : List α) :
    encListW enc (xs.map f) = xs.foldr (fun a acc => pairWord (enc (f a)) acc) [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [encListW, ih]

private theorem encNatW_add (a b : Nat) : encNatW (a + b) = encNatW a ++ encNatW b := by
  simp only [encNatW, List.replicate_add]

private theorem encNatW_mul2 (k : Nat) : encNatW (2 * k) = encNatW k ++ encNatW k := by
  rw [show 2 * k = k + k from by omega, encNatW_add]

private theorem encNatW_mul3 (k : Nat) : encNatW (3 * k) = encNatW k ++ encNatW k ++ encNatW k := by
  rw [show 3 * k = k + k + k from by omega, encNatW_add, encNatW_add]

private theorem core_ilTClauseEnc : CorePolyTimeFn (fun w : Word => encQClauseW (ilTClause w.length)) := by
  let litFn (kW _ : Word) : Word := pairWord [true] (true :: true :: (kW ++ kW ++ kW))
  have hlit : CorePolyTimeFn (fun p : Word => litFn (fstWord p) (sndWord p)) :=
    core_pair (core_const [true])
      (core_consBit_of (core_consBit_of (core_append (core_append core_fst core_fst) core_fst) true) true)
  have hlen : ∀ kW u, kW.length ≤ u.length → (litFn kW u).length ≤ 6 * (u.length + 1) ^ 1 := by
    intro kW u hk; dsimp only [litFn]
    have := pairWord_len_le [true] (true :: true :: (kW ++ kW ++ kW))
    simp only [List.length_cons, List.length_nil, List.length_append, Nat.pow_one] at this ⊢; omega
  have hbuild := core_buildRangeEncList litFn hlit 6 1 hlen (fun _ => []) (core_const []) 1 0
    (fun _ => by simp)
  exact hbuild.of_eq fun w => by
    dsimp only [encQClauseW, ilTClause]
    rw [encListW_map_eq]
    refine list_foldr_congr fun k _ acc => ?_
    dsimp only [litFn, encQLitW]
    rw [show encNatW (3 * k + 2) = true :: true :: (encNatW k ++ encNatW k ++ encNatW k) from by
      rw [← encNatW_mul3 k, show 3 * k + 2 = (3 * k + 1) + 1 from rfl]
      simp [encNatW, List.replicate_succ]]

/-- Prepend `ilSCEQPrefix w.length` onto any `CorePolyTimeFn` suffix `initFn` bounded by
`c0 * (u.length + 1) ^ 2`. -/
private theorem core_prependIlSCEQPrefix
    (initFn : Word → Word) (hinit : CorePolyTimeFn initFn)
    (c0 : Nat) (hlen0 : ∀ u : Word, (initFn u).length ≤ c0 * (u.length + 1) ^ 2) :
    CorePolyTimeFn (fun w : Word =>
      (ilSCEQPrefix w.length).foldr (fun x acc => pairWord (encPrefixEntryW x) acc) (initFn w)) := by
  let uFn : Word → Word := fun w => List.replicate w.length true
  let e0 (kW : Word) : Word := pairWord [false] (kW ++ kW ++ kW)
  let e1 (kW : Word) : Word := pairWord [true] (true :: (kW ++ kW ++ kW))
  let e2 (kW : Word) : Word := pairWord [false] (true :: true :: (kW ++ kW ++ kW))
  let stepP : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else
      let kW := rem.tail
      pairWord kW (pairWord (e0 kW) (pairWord (e1 kW) (pairWord (e2 kW) out)))
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hkW := core_tailW_of hrem; have hk3 := core_append (core_append hkW hkW) hkW
  have he0 : CorePolyTimeFn (fun p => e0 (fstWord (fstWord (sndWord p))).tail) :=
    core_pair (core_const [false]) hk3
  have he1 : CorePolyTimeFn (fun p => e1 (fstWord (fstWord (sndWord p))).tail) :=
    core_pair (core_const [true]) (core_consBit_of hk3 true)
  have he2 : CorePolyTimeFn (fun p => e2 (fstWord (fstWord (sndWord p))).tail) :=
    core_pair (core_const [false]) (core_consBit_of (core_consBit_of hk3 true) true)
  have hstepP : CorePolyTimeFn
      (fun p => stepP ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair hkW (core_pair he0 (core_pair he1 (core_pair he2 hout))))).of_eq fun p => by
        dsimp only [stepP]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_unaryOf hinit) hstepP
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length ≤ u.length ∧
      out.length ≤ c0 * (u.length + 1) ^ 2 + (u.length - rem.length) * (24 * (u.length + 1)))
    (c0 + 30) 2
    (fun u => ⟨uFn u, initFn u, rfl, by simp [uFn], by simpa [uFn] using hlen0 u⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hrem_le, hout_le⟩ => by
      have hlen_acc : acc.length ≤ (c0 + 30) * (u.length + 1) ^ 2 := by
        rw [hacc_eq]; have hp := pairWord_len_le rem out
        have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
        have h1 : (u.length - rem.length) * (24 * (u.length + 1)) ≤
            24 * ((u.length + 1) * (u.length + 1)) := by
          calc (u.length - rem.length) * (24 * (u.length + 1))
              ≤ (u.length + 1) * (24 * (u.length + 1)) := Nat.mul_le_mul_right _ (by omega)
            _ = 24 * ((u.length + 1) * (u.length + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (u.length + 1) 24, Nat.mul_assoc]
        have h2 : u.length + 1 ≤ (u.length + 1) * (u.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hexp : (c0 + 30) * ((u.length + 1) * (u.length + 1)) =
            c0 * ((u.length + 1) * (u.length + 1)) + 30 * ((u.length + 1) * (u.length + 1)) :=
          Nat.add_mul c0 30 _
        rw [hsq] at hout_le ⊢; omega
      refine ⟨hlen_acc, ?_⟩
      dsimp only [stepP]; rw [hacc_eq, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], out, rfl, hrem_le, hout_le⟩
      | cons _ rs =>
          refine ⟨rs, pairWord (e0 rs) (pairWord (e1 rs) (pairWord (e2 rs) out)),
            rfl, by simp at hrem_le; omega, ?_⟩
          have hp0 := pairWord_len_le (e0 rs) (pairWord (e1 rs) (pairWord (e2 rs) out))
          have hp1 := pairWord_len_le (e1 rs) (pairWord (e2 rs) out)
          have hp2 := pairWord_len_le (e2 rs) out
          have hl0 := pairWord_len_le [false] (rs ++ rs ++ rs)
          have hl1 := pairWord_len_le [true] (true :: (rs ++ rs ++ rs))
          have hl2 := pairWord_len_le [false] (true :: true :: (rs ++ rs ++ rs))
          simp only [List.length_cons, List.length_nil, List.length_append] at hl0 hl1 hl2
          simp only [List.length_cons] at hout_le hrem_le
          dsimp only [e0, e1, e2] at hp0 hp1 hp2 ⊢
          have hsub : u.length - rs.length = (u.length - (rs.length + 1)) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]; omega)
  exact (core_comp core_snd hloop).of_eq fun w => by
    have hfold : ∀ (xs : Word) (m : Nat) (out : Word), xs.length = m →
        xs.foldl (fun a b => stepP b a w) (pairWord (encNatW m) out) =
          pairWord [] ((List.range m).foldr
            (fun k acc => pairWord (e0 (encNatW k))
              (pairWord (e1 (encNatW k)) (pairWord (e2 (encNatW k)) acc))) out) := by
      intro xs; induction xs with
      | nil => intro m out h; cases m with | zero => rfl | succ _ => cases h
      | cons _ rest ih =>
          intro m out h; cases m with | zero => cases h | succ m' =>
            have hrep : encNatW (m' + 1) = true :: encNatW m' := by simp [encNatW, List.replicate_succ]
            simp only [List.foldl_cons, stepP, fstWord_pairWord, sndWord_pairWord, hrep,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih m' _ (Nat.succ.inj h), List.range_succ, List.foldr_append]; rfl
    change sndWord (w.foldl (fun a b => stepP b a w) (pairWord (encNatW w.length) (initFn w))) = _
    rw [hfold w w.length (initFn w) rfl, sndWord_pairWord]
    dsimp only [ilSCEQPrefix]
    have hfm : ∀ (xs : List Nat) (base : Word),
        ((xs.flatMap fun i => [(.exist, 3 * i), (.univ, 3 * i + 1), (.exist, 3 * i + 2)]).foldr
          (fun x acc => pairWord (encPrefixEntryW x) acc) base) =
        xs.foldr (fun k acc => pairWord (e0 (encNatW k))
          (pairWord (e1 (encNatW k)) (pairWord (e2 (encNatW k)) acc))) base := by
      intro xs base; induction xs with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ih]
          have h0 : encNatW (3 * k) = encNatW k ++ encNatW k ++ encNatW k := encNatW_mul3 k
          have h1 : encNatW (3 * k + 1) = true :: (encNatW k ++ encNatW k ++ encNatW k) := by
            rw [← h0]; simp [encNatW, List.replicate_succ]
          have h2 : encNatW (3 * k + 2) = true :: true :: (encNatW k ++ encNatW k ++ encNatW k) := by
            rw [← h0, show 3 * k + 2 = (3 * k + 1) + 1 from rfl]; simp [encNatW, List.replicate_succ]
          dsimp only [encPrefixEntryW, e0, e1, e2]; rw [h0, h1, h2]; rfl
    exact (hfm (List.range w.length) (initFn w)).symm

/-- **Clocked Physical `BinaryMachine` Polynomial-Time Generator for `ilSCEQFormula` (`Type 0`):**
`genIlSCEQWord` is computable by a physical clocked `BinaryMachine` transducer (`BMPolyTimeFn`) and
decodes via `decRawPCNFW` to the exact prefix and matrix of `ilSCEQFormula w.length`. -/
theorem bmPolyTimeFn_genIlSCEQWord :
    BMPolyTimeFn genIlSCEQWord ∧
    ∀ w : Word, decRawPCNFW (genIlSCEQWord w) =
      some ((ilSCEQFormula w.length).qprefix, (ilSCEQFormula w.length).matrix) := by
  have hP : CorePolyTimeFn (fun w : Word => encPrefixW (ilSCEQPrefix w.length)) :=
    (core_prependIlSCEQPrefix (fun _ => []) (core_const []) 0 (fun _ => Nat.zero_le _)).of_eq fun w => by
      dsimp only [encPrefixW]
      have h1 := encListW_append encPrefixEntryW (ilSCEQPrefix w.length) []
      rw [List.append_nil] at h1; exact h1.symm
  -- Matrix: `core_buildRangeEncFlatMap2` for `[ilEqPosClause k, ilEqNegClause k]` initialized with `[ilTClause n]`!
  let cPos (kW _ : Word) : Word :=
    let k3 := kW ++ kW ++ kW
    pairWord (pairWord [true] k3)
      (pairWord (pairWord [true] (true :: k3))
        (pairWord (pairWord [false] (true :: true :: k3)) []))
  let cNeg (kW _ : Word) : Word :=
    let k3 := kW ++ kW ++ kW
    pairWord (pairWord [false] k3)
      (pairWord (pairWord [false] (true :: k3))
        (pairWord (pairWord [false] (true :: true :: k3)) []))
  have hcPos : CorePolyTimeFn (fun p : Word => cPos (fstWord p) (sndWord p)) := by
    let k3 := core_append (core_append core_fst core_fst) core_fst
    exact core_pair (core_pair (core_const [true]) k3)
      (core_pair (core_pair (core_const [true]) (core_consBit_of k3 true))
        (core_pair (core_pair (core_const [false]) (core_consBit_of (core_consBit_of k3 true) true)) (core_const [])))
  have hcNeg : CorePolyTimeFn (fun p : Word => cNeg (fstWord p) (sndWord p)) := by
    let k3 := core_append (core_append core_fst core_fst) core_fst
    exact core_pair (core_pair (core_const [false]) k3)
      (core_pair (core_pair (core_const [false]) (core_consBit_of k3 true))
        (core_pair (core_pair (core_const [false]) (core_consBit_of (core_consBit_of k3 true) true)) (core_const [])))
  have hlenC : ∀ (b : Bool) (kW u : Word), kW.length ≤ u.length →
      (if b then cPos kW u else cNeg kW u).length ≤ 30 * (u.length + 1) ^ 1 := by
    intro b kW u hk
    cases b <;> dsimp only [cPos, cNeg]
    · have h3 := pairWord3_len_le (pairWord [false] (kW ++ kW ++ kW))
        (pairWord [false] (true :: (kW ++ kW ++ kW)))
        (pairWord [false] (true :: true :: (kW ++ kW ++ kW)))
      have hl0 := pairWord_len_le [false] (kW ++ kW ++ kW)
      have hl1 := pairWord_len_le [false] (true :: (kW ++ kW ++ kW))
      have hl2 := pairWord_len_le [false] (true :: true :: (kW ++ kW ++ kW))
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, Nat.pow_one] at h3 hl0 hl1 hl2 ⊢
      omega
    · have h3 := pairWord3_len_le (pairWord [true] (kW ++ kW ++ kW))
        (pairWord [true] (true :: (kW ++ kW ++ kW)))
        (pairWord [false] (true :: true :: (kW ++ kW ++ kW)))
      have hl0 := pairWord_len_le [true] (kW ++ kW ++ kW)
      have hl1 := pairWord_len_le [true] (true :: (kW ++ kW ++ kW))
      have hl2 := pairWord_len_le [false] (true :: true :: (kW ++ kW ++ kW))
      simp only [↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, Nat.pow_one] at h3 hl0 hl1 hl2 ⊢
      omega
  have hinitT : CorePolyTimeFn (fun w : Word => pairWord (encQClauseW (ilTClause w.length)) []) :=
    core_pair core_ilTClauseEnc (core_const [])
  have hinitT_len : ∀ u : Word, (pairWord (encQClauseW (ilTClause u.length)) []).length ≤ 14 * (u.length + 1) ^ 2 := by
    intro u
    have hp := pairWord_len_le (encQClauseW (ilTClause u.length)) []
    have heq : encQClauseW (ilTClause u.length) =
        (List.range u.length).foldr (fun k acc => pairWord (encQLitW ⟨3 * k + 2, true⟩) acc) [] := by
      simp only [encQClauseW, ilTClause, encListW_map_eq]
    have hcl_u := foldr_pairWord_len_le (fun k => encQLitW ⟨3 * k + 2, true⟩) (List.range u.length) []
      (3 * u.length + 2) (fun k hk => by
        have hklt := List.mem_range.mp hk
        have hl := pairWord_len_le [true] (encNatW (3 * k + 2))
        simp only [encNatW, List.length_singleton, List.length_replicate] at hl
        dsimp only [encQLitW, encNatW]; omega)
    rw [← heq] at hcl_u
    simp only [List.length_nil, Nat.zero_add, List.length_range] at hcl_u hp
    have hle1 : u.length * (2 * (3 * u.length + 2) + 1) ≤ u.length * (6 * u.length + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
    have hmul : u.length * (6 * u.length + 6) ≤ 6 * ((u.length + 1) * (u.length + 1)) :=
      mul_linear_le_sq u.length 6
    have h1sq : 1 ≤ (u.length + 1) * (u.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [hsq]; omega
  have hM : CorePolyTimeFn (fun w : Word => encListW encQClauseW (ilSCEQMatrix w.length)) :=
    (core_buildRangeEncFlatMap2 cPos cNeg hcPos hcNeg 30 1
      (fun kW u hk => hlenC true kW u hk) (fun kW u hk => hlenC false kW u hk)
      (fun w => pairWord (encQClauseW (ilTClause w.length)) []) hinitT 14 2 hinitT_len).of_eq fun w => by
    dsimp only [ilSCEQMatrix]
    rw [encListW_append]
    have hfold_append : ∀ (xs : List Nat) (base : Word),
        ((xs.flatMap fun i => [ilEqPosClause i, ilEqNegClause i]).foldr
          (fun x acc => pairWord (encQClauseW x) acc) base) =
        xs.foldr (fun k acc => pairWord (cPos (encNatW k) w) (pairWord (cNeg (encNatW k) w) acc)) base := by
      intro xs base; induction xs with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ih]
          have h0 : encNatW (3 * k) = encNatW k ++ encNatW k ++ encNatW k := encNatW_mul3 k
          have h1 : encNatW (3 * k + 1) = true :: (encNatW k ++ encNatW k ++ encNatW k) := by
            rw [← h0]; simp [encNatW, List.replicate_succ]
          have h2 : encNatW (3 * k + 2) = true :: true :: (encNatW k ++ encNatW k ++ encNatW k) := by
            rw [← h0, show 3 * k + 2 = (3 * k + 1) + 1 from rfl]; simp [encNatW, List.replicate_succ]
          dsimp only [cPos, cNeg, encQClauseW, ilEqPosClause, ilEqNegClause, encListW, encQLitW]
          rw [h0, h1, h2]
    have hbase : encListW encQClauseW [ilTClause w.length] = pairWord (encQClauseW (ilTClause w.length)) [] := rfl
    rw [hbase, hfold_append]
  have hCore : CorePolyTimeFn genIlSCEQWord :=
    (core_pair hP hM).of_eq fun w => rfl
  exact ⟨(corePolyTimeFn_iff_bmPolyTimeFn genIlSCEQWord).mp hCore,
    fun w => decRawPCNFW_encPCNFW (ilSCEQFormula w.length)⟩

/-- **Clocked Physical `BinaryMachine` Polynomial-Time Generator for `tlSCEQFormula` (`Type 0`):**
`genTlSCEQWord` is computable by a physical clocked `BinaryMachine` transducer (`BMPolyTimeFn`) and
decodes via `decRawPCNFW` to the exact prefix and matrix of `tlSCEQFormula w.length`. -/
theorem bmPolyTimeFn_genTlSCEQWord :
    BMPolyTimeFn genTlSCEQWord ∧
    ∀ w : Word, decRawPCNFW (genTlSCEQWord w) =
      some ((tlSCEQFormula w.length).qprefix, (tlSCEQFormula w.length).matrix) := by
  let uFn : Word → Word := fun w => List.replicate w.length true
  have huFn : CorePolyTimeFn uFn := core_unaryOf
  -- Trailing existential block `e_0..e_{n-1}` where `e_k = 3 * n + k`.
  let eEntFn (kW u : Word) : Word := pairWord [false] ((uFn u ++ uFn u ++ uFn u) ++ kW)
  have heEnt : CorePolyTimeFn (fun p : Word => eEntFn (fstWord p) (sndWord p)) := by
    have huS := core_comp huFn core_snd
    exact core_pair (core_const [false]) (core_append (core_append (core_append huS huS) huS) core_fst)
  have heEnt_len : ∀ kW u, kW.length ≤ u.length → (eEntFn kW u).length ≤ 6 * (u.length + 1) ^ 1 := by
    intro kW u hk; dsimp only [eEntFn, uFn]
    have := pairWord_len_le [false]
      ((List.replicate u.length true ++ List.replicate u.length true ++ List.replicate u.length true) ++ kW)
    simp only [List.length_singleton, List.length_append, List.length_replicate, Nat.pow_one] at this ⊢; omega
  have hP_e : CorePolyTimeFn (fun w : Word =>
      encPrefixW (((List.range w.length).map fun i => 3 * w.length + i).map (Quant.exist, ·))) :=
    (core_buildRangeEncList eEntFn heEnt 6 1 heEnt_len (fun _ => []) (core_const []) 1 0
      (fun _ => by simp)).of_eq fun w => by
      simp only [encPrefixW, List.map_map, encListW_map_eq]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [eEntFn, uFn, encPrefixEntryW, Function.comp_apply]
      rw [encNatW_add, encNatW_mul3]; rfl
  -- Full prefix of `tlSCEQFormula`: `ilSCEQPrefix n` prepended onto `hP_e`!
  have hP_e_len : ∀ u : Word,
      (encPrefixW (((List.range u.length).map fun i => 3 * u.length + i).map (Quant.exist, ·))).length ≤
        14 * (u.length + 1) ^ 2 := by
    intro u
    have heq : encPrefixW (((List.range u.length).map fun i => 3 * u.length + i).map (Quant.exist, ·)) =
        (List.range u.length).foldr (fun k acc => pairWord (encPrefixEntryW (.exist, 3 * u.length + k)) acc) [] := by
      simp only [encPrefixW, List.map_map, encListW_map_eq]; rfl
    rw [heq]
    have h1 := foldr_pairWord_len_le (fun k => encPrefixEntryW (.exist, 3 * u.length + k))
      (List.range u.length) [] (4 * u.length + 3) (fun k hk => by
        have hklt := List.mem_range.mp hk
        have hl := pairWord_len_le [false] (encNatW (3 * u.length + k))
        simp only [encNatW, List.length_singleton, List.length_replicate] at hl
        dsimp only [encPrefixEntryW, encNatW]
        simp only [show (Quant.exist == Quant.univ) = false from rfl]; omega)
    simp only [List.length_nil, Nat.zero_add, List.length_range] at h1
    have hle1 : u.length * (2 * (4 * u.length + 3) + 1) ≤ u.length * (10 * u.length + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
    have hmul : u.length * (10 * u.length + 10) ≤ 10 * ((u.length + 1) * (u.length + 1)) :=
      mul_linear_le_sq u.length 10
    rw [hsq]; omega
  have hP_tl : CorePolyTimeFn (fun w : Word => encPrefixW (tlSCEQFormula w.length).qprefix) :=
    (core_prependIlSCEQPrefix _ hP_e 14 hP_e_len).of_eq fun w => by
      simp only [tlSCEQFormula, tailQBF, ilSCEQFormula, encPrefixW, encListW_append]
  -- Matrix of `tlSCEQFormula`: `nonTarget ++ [ilTClause n ++ ¬e] ++ tailGadgetClauses`!
  -- Notice `nonTargetClauses (ilSCEQFormula n) [ilTClause n]` = `(List.range n).flatMap [ilEqPos, ilEqNeg]`!
  have hnonT_eq : ∀ n : Nat, nonTargetClauses (ilSCEQFormula n) [ilTClause n] =
      (List.range n).flatMap fun i => [ilEqPosClause i, ilEqNegClause i] := by
    intro n
    dsimp only [nonTargetClauses, ilSCEQFormula, ilSCEQMatrix]
    rw [List.filter_append]
    have h1 : ((List.range n).flatMap fun i => [ilEqPosClause i, ilEqNegClause i]).filter
        (fun c => decide (c ∉ [ilTClause n])) =
        (List.range n).flatMap fun i => [ilEqPosClause i, ilEqNegClause i] := by
      refine List.filter_eq_self.mpr fun c hc => decide_eq_true fun hmem => ?_
      have heq := List.mem_singleton.mp hmem
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      have hneg_in : (⟨3 * i + 2, false⟩ : QLit) ∈ c := by
        rcases List.mem_cons.mp hci with rfl | hci'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · obtain rfl := List.mem_singleton.mp hci'
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [heq] at hneg_in
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hneg_in
      cases congrArg QLit.sign hj
    have h2 : ([ilTClause n]).filter (fun c => decide (c ∉ [ilTClause n])) = [] := by simp
    rw [h1, h2, List.append_nil]
  -- (A) Tail gadget clauses `tailGadgetClauses` via `core_buildRangeEncFlatMap2`:
  let gPos (kW u : Word) : Word :=
    let uW := true :: (kW ++ kW ++ kW)
    let eW := (uFn u ++ uFn u ++ uFn u) ++ kW
    pairWord (pairWord [true] uW) (pairWord (pairWord [true] eW) [])
  let gNeg (kW u : Word) : Word :=
    let uW := true :: (kW ++ kW ++ kW)
    let eW := (uFn u ++ uFn u ++ uFn u) ++ kW
    pairWord (pairWord [false] uW) (pairWord (pairWord [true] eW) [])
  have hgPos : CorePolyTimeFn (fun p : Word => gPos (fstWord p) (sndWord p)) := by
    have huS := core_comp huFn core_snd
    have huW := core_consBit_of (core_append (core_append core_fst core_fst) core_fst) true
    have heW := core_append (core_append (core_append huS huS) huS) core_fst
    exact core_pair (core_pair (core_const [true]) huW) (core_pair (core_pair (core_const [true]) heW) (core_const []))
  have hgNeg : CorePolyTimeFn (fun p : Word => gNeg (fstWord p) (sndWord p)) := by
    have huS := core_comp huFn core_snd
    have huW := core_consBit_of (core_append (core_append core_fst core_fst) core_fst) true
    have heW := core_append (core_append (core_append huS huS) huS) core_fst
    exact core_pair (core_pair (core_const [false]) huW) (core_pair (core_pair (core_const [true]) heW) (core_const []))
  have hlenG : ∀ (b : Bool) (kW u : Word), kW.length ≤ u.length →
      (if b then gPos kW u else gNeg kW u).length ≤ 24 * (u.length + 1) ^ 1 := by
    intro b kW u hk
    let eW := (List.replicate u.length true ++ List.replicate u.length true ++ List.replicate u.length true) ++ kW
    cases b <;> dsimp only [gPos, gNeg, uFn]
    · have h1 := pairWord_len_le (pairWord [false] (true :: (kW ++ kW ++ kW)))
        (pairWord (pairWord [true] eW) [])
      have h2 := pairWord_len_le (pairWord [true] eW) []
      have hl1 := pairWord_len_le [false] (true :: (kW ++ kW ++ kW))
      have hl2 := pairWord_len_le [true] eW
      simp only [eW, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, List.length_replicate, Nat.pow_one] at h1 h2 hl1 hl2 ⊢
      omega
    · have h1 := pairWord_len_le (pairWord [true] (true :: (kW ++ kW ++ kW)))
        (pairWord (pairWord [true] eW) [])
      have h2 := pairWord_len_le (pairWord [true] eW) []
      have hl1 := pairWord_len_le [true] (true :: (kW ++ kW ++ kW))
      have hl2 := pairWord_len_le [true] eW
      simp only [eW, ↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, List.length_replicate, Nat.pow_one] at h1 h2 hl1 hl2 ⊢
      omega
  have hTailG : CorePolyTimeFn (fun w : Word =>
      encListW encQClauseW (tailGadgetClauses (univVars (ilSCEQFormula w.length).qprefix)
        ((List.range w.length).map fun i => 3 * w.length + i))) :=
    (core_buildRangeEncFlatMap2 gPos gNeg hgPos hgNeg 24 1
      (fun kW u hk => hlenG true kW u hk) (fun kW u hk => hlenG false kW u hk)
      (fun _ => []) (core_const []) 1 0 (fun _ => by simp)).of_eq fun w => by
      rw [ilSCEQ_univVars, tailGadgetClauses, encListW_flatMap_eq]
      have hzip : List.zip ((List.range w.length).map fun i => 3 * i + 1)
          ((List.range w.length).map fun i => 3 * w.length + i) =
          (List.range w.length).map fun i => (3 * i + 1, 3 * w.length + i) := by
        clear * -; induction List.range w.length with | nil => rfl | cons a as ih => simp [ih]
      rw [hzip, List.foldr_map]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [List.foldr, encQClauseW, encListW, encQLitW, gPos, gNeg, uFn]
      have h1 : encNatW (3 * k + 1) = true :: (encNatW k ++ encNatW k ++ encNatW k) := by
        rw [← encNatW_mul3 k]; simp [encNatW, List.replicate_succ]
      have h2 : encNatW (3 * w.length + k) =
          (List.replicate w.length true ++ List.replicate w.length true ++
            List.replicate w.length true) ++ encNatW k := by
        rw [encNatW_add, encNatW_mul3]; rfl
      rw [h1, h2]
  -- (B) Target clause `ilTClause n ++ eVars.map (⟨·, false⟩)` via two nested `core_buildRangeEncList` calls:
  let negEFn (kW u : Word) : Word := pairWord [false] ((uFn u ++ uFn u ++ uFn u) ++ kW)
  have hnegE : CorePolyTimeFn (fun p : Word => negEFn (fstWord p) (sndWord p)) := by
    have huS := core_comp huFn core_snd
    exact core_pair (core_const [false]) (core_append (core_append (core_append huS huS) huS) core_fst)
  have hnegE_len : ∀ kW u, kW.length ≤ u.length → (negEFn kW u).length ≤ 6 * (u.length + 1) ^ 1 := by
    intro kW u hk; dsimp only [negEFn, uFn]
    have := pairWord_len_le [false]
      ((List.replicate u.length true ++ List.replicate u.length true ++ List.replicate u.length true) ++ kW)
    simp only [List.length_singleton, List.length_append, List.length_replicate, Nat.pow_one] at this ⊢; omega
  have hNegEList : CorePolyTimeFn (fun w : Word =>
      encQClauseW (((List.range w.length).map fun i => 3 * w.length + i).map fun e => ⟨e, false⟩)) :=
    (core_buildRangeEncList negEFn hnegE 6 1 hnegE_len (fun _ => []) (core_const []) 1 0
      (fun _ => by simp)).of_eq fun w => by
      simp only [encQClauseW, List.map_map, encListW_map_eq]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [negEFn, uFn, encQLitW, Function.comp_apply]
      rw [encNatW_add, encNatW_mul3]; rfl
  have hNegEList_len : ∀ u : Word,
      (encQClauseW (((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩)).length ≤
        14 * (u.length + 1) ^ 2 := by
    intro u
    have heq : encQClauseW (((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩) =
        (List.range u.length).foldr (fun k acc => pairWord (encQLitW ⟨3 * u.length + k, false⟩) acc) [] := by
      simp only [encQClauseW, List.map_map, encListW_map_eq]; rfl
    rw [heq]
    have h1 := foldr_pairWord_len_le (fun k => encQLitW ⟨3 * u.length + k, false⟩)
      (List.range u.length) [] (4 * u.length + 3) (fun k hk => by
        have hklt := List.mem_range.mp hk
        have hl := pairWord_len_le [false] (encNatW (3 * u.length + k))
        simp only [encNatW, List.length_singleton, List.length_replicate] at hl
        dsimp only [encQLitW, encNatW]; omega)
    simp only [List.length_nil, Nat.zero_add, List.length_range] at h1
    have hle1 : u.length * (2 * (4 * u.length + 3) + 1) ≤ u.length * (10 * u.length + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
    have hmul : u.length * (10 * u.length + 10) ≤ 10 * ((u.length + 1) * (u.length + 1)) :=
      mul_linear_le_sq u.length 10
    rw [hsq]; omega
  let litT (kW _ : Word) : Word := pairWord [true] (true :: true :: (kW ++ kW ++ kW))
  have hlitT : CorePolyTimeFn (fun p : Word => litT (fstWord p) (sndWord p)) :=
    core_pair (core_const [true])
      (core_consBit_of (core_consBit_of (core_append (core_append core_fst core_fst) core_fst) true) true)
  have hlitT_len : ∀ kW u, kW.length ≤ u.length → (litT kW u).length ≤ 6 * (u.length + 1) ^ 1 := by
    intro kW u hk; dsimp only [litT]
    have := pairWord_len_le [true] (true :: true :: (kW ++ kW ++ kW))
    simp only [List.length_cons, List.length_nil, List.length_append, Nat.pow_one] at this ⊢; omega
  have hTargC : CorePolyTimeFn (fun w : Word =>
      encQClauseW (ilTClause w.length ++
        ((List.range w.length).map fun i => 3 * w.length + i).map fun e => ⟨e, false⟩)) :=
    (core_buildRangeEncList litT hlitT 6 1 hlitT_len _ hNegEList 14 2 hNegEList_len).of_eq fun w => by
      dsimp only [encQClauseW, ilTClause]
      rw [encListW_append, List.foldr_map]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [litT, encQLitW]
      rw [show encNatW (3 * k + 2) = true :: true :: (encNatW k ++ encNatW k ++ encNatW k) from by
        rw [← encNatW_mul3 k, show 3 * k + 2 = (3 * k + 1) + 1 from rfl]; simp [encNatW, List.replicate_succ]]
  -- Combine `[targetClause] ++ tailGadgetClauses`, then prepend `nonTarget` clauses!
  have hRestM : CorePolyTimeFn (fun w : Word =>
      pairWord (encQClauseW (ilTClause w.length ++
          ((List.range w.length).map fun i => 3 * w.length + i).map fun e => ⟨e, false⟩))
        (encListW encQClauseW (tailGadgetClauses (univVars (ilSCEQFormula w.length).qprefix)
          ((List.range w.length).map fun i => 3 * w.length + i)))) :=
    core_pair hTargC hTailG
  have hRestM_len : ∀ u : Word,
      (pairWord (encQClauseW (ilTClause u.length ++
          ((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩))
        (encListW encQClauseW (tailGadgetClauses (univVars (ilSCEQFormula u.length).qprefix)
          ((List.range u.length).map fun i => 3 * u.length + i)))).length ≤ 140 * (u.length + 1) ^ 2 := by
    intro u
    have hp := pairWord_len_le
      (encQClauseW (ilTClause u.length ++
        ((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩))
      (encListW encQClauseW (tailGadgetClauses (univVars (ilSCEQFormula u.length).qprefix)
        ((List.range u.length).map fun i => 3 * u.length + i)))
    -- Bound each part cleanly: target clause ≤ 26*(n+1)^2, tail gadgets ≤ 50*(n+1)^2 -> total ≤ 140*(n+1)^2!
    have hcl_T : (encQClauseW (ilTClause u.length ++
        ((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩)).length ≤
        26 * (u.length + 1) ^ 2 := by
      have heq : encQClauseW (ilTClause u.length ++
          ((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩) =
          (List.range u.length).foldr (fun k acc => pairWord (encQLitW ⟨3 * k + 2, true⟩) acc)
            (encQClauseW (((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩)) := by
        dsimp only [encQClauseW, ilTClause]; rw [encListW_append, List.foldr_map]
      rw [heq]
      have h1 := foldr_pairWord_len_le (fun k => encQLitW ⟨3 * k + 2, true⟩) (List.range u.length)
        (encQClauseW (((List.range u.length).map fun i => 3 * u.length + i).map fun e => ⟨e, false⟩))
        (3 * u.length + 2) (fun k hk => by
          have hklt := List.mem_range.mp hk
          have hl := pairWord_len_le [true] (encNatW (3 * k + 2))
          simp only [encNatW, List.length_singleton, List.length_replicate] at hl
          dsimp only [encQLitW, encNatW]; omega)
      have h2 := hNegEList_len u
      simp only [List.length_range] at h1
      have hle1 : u.length * (2 * (3 * u.length + 2) + 1) ≤ u.length * (6 * u.length + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
      have hmul : u.length * (6 * u.length + 6) ≤ 6 * ((u.length + 1) * (u.length + 1)) :=
        mul_linear_le_sq u.length 6
      rw [hsq] at h2 ⊢; omega
    have hcl_G : (encListW encQClauseW (tailGadgetClauses (univVars (ilSCEQFormula u.length).qprefix)
        ((List.range u.length).map fun i => 3 * u.length + i))).length ≤ 66 * (u.length + 1) ^ 2 := by
      rw [ilSCEQ_univVars, tailGadgetClauses, encListW_flatMap_eq]
      have hzip : List.zip ((List.range u.length).map fun i => 3 * i + 1)
          ((List.range u.length).map fun i => 3 * u.length + i) =
          (List.range u.length).map fun i => (3 * i + 1, 3 * u.length + i) := by
        clear * -; induction List.range u.length with | nil => rfl | cons a as ih => simp [ih]
      rw [hzip, List.foldr_map]
      dsimp only [List.foldr]
      have hgen : ∀ (xs : List Nat), (∀ k ∈ xs, k < u.length) →
          (xs.foldr (fun k acc =>
            pairWord (encQClauseW [⟨3 * k + 1, true⟩, ⟨3 * u.length + k, true⟩])
              (pairWord (encQClauseW [⟨3 * k + 1, false⟩, ⟨3 * u.length + k, true⟩]) acc)) []).length ≤
            xs.length * (66 * u.length + 66) := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons a as iha =>
            simp only [List.foldr_cons, List.length_cons]
            have ha := hxs a List.mem_cons_self
            let tailAcc := as.foldr (fun k acc =>
              pairWord (encQClauseW [⟨3 * k + 1, true⟩, ⟨3 * u.length + k, true⟩])
                (pairWord (encQClauseW [⟨3 * k + 1, false⟩, ⟨3 * u.length + k, true⟩]) acc)) []
            have h1 := pairWord_len_le (encQClauseW [⟨3 * a + 1, true⟩, ⟨3 * u.length + a, true⟩])
              (pairWord (encQClauseW [⟨3 * a + 1, false⟩, ⟨3 * u.length + a, true⟩]) tailAcc)
            have h2 := pairWord_len_le (encQClauseW [⟨3 * a + 1, false⟩, ⟨3 * u.length + a, true⟩]) tailAcc
            have hc1 : (encQClauseW [⟨3 * a + 1, true⟩, ⟨3 * u.length + a, true⟩]).length ≤ 14 * u.length + 16 := by
              dsimp only [encQClauseW, encListW, encQLitW]
              have q1 := pairWord_len_le (pairWord [true] (encNatW (3 * a + 1)))
                (pairWord (pairWord [true] (encNatW (3 * u.length + a))) [])
              have q2 := pairWord_len_le (pairWord [true] (encNatW (3 * u.length + a))) []
              have r1 := pairWord_len_le [true] (encNatW (3 * a + 1))
              have r2 := pairWord_len_le [true] (encNatW (3 * u.length + a))
              simp only [encNatW, List.length_nil, List.length_singleton, List.length_replicate] at q1 q2 r1 r2 ⊢; omega
            have hc2 : (encQClauseW [⟨3 * a + 1, false⟩, ⟨3 * u.length + a, true⟩]).length ≤ 14 * u.length + 16 := by
              dsimp only [encQClauseW, encListW, encQLitW]
              have q1 := pairWord_len_le (pairWord [false] (encNatW (3 * a + 1)))
                (pairWord (pairWord [true] (encNatW (3 * u.length + a))) [])
              have q2 := pairWord_len_le (pairWord [true] (encNatW (3 * u.length + a))) []
              have r1 := pairWord_len_le [false] (encNatW (3 * a + 1))
              have r2 := pairWord_len_le [true] (encNatW (3 * u.length + a))
              simp only [encNatW, List.length_nil, List.length_singleton, List.length_replicate] at q1 q2 r1 r2 ⊢; omega
            have hr := iha fun k hk => hxs k (List.mem_cons_of_mem _ hk)
            have hsm : (as.length + 1) * (66 * u.length + 66) =
                as.length * (66 * u.length + 66) + (66 * u.length + 66) := by
              rw [Nat.add_mul, Nat.one_mul]
            dsimp only [tailAcc] at h1 h2; omega
      have h1 := hgen (List.range u.length) (fun k hk => List.mem_range.mp hk)
      simp only [List.length_range] at h1
      have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
      have hmul : u.length * (66 * u.length + 66) ≤ 66 * ((u.length + 1) * (u.length + 1)) :=
        mul_linear_le_sq u.length 66
      rw [hsq]; omega
    have h1sq : 1 ≤ (u.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  -- Now prepend `nonTarget` equality clauses onto `hRestM`!
  let cPos (kW _ : Word) : Word :=
    let k3 := kW ++ kW ++ kW
    pairWord (pairWord [true] k3)
      (pairWord (pairWord [true] (true :: k3))
        (pairWord (pairWord [false] (true :: true :: k3)) []))
  let cNeg (kW _ : Word) : Word :=
    let k3 := kW ++ kW ++ kW
    pairWord (pairWord [false] k3)
      (pairWord (pairWord [false] (true :: k3))
        (pairWord (pairWord [false] (true :: true :: k3)) []))
  have hcPos : CorePolyTimeFn (fun p : Word => cPos (fstWord p) (sndWord p)) := by
    let k3 := core_append (core_append core_fst core_fst) core_fst
    exact core_pair (core_pair (core_const [true]) k3)
      (core_pair (core_pair (core_const [true]) (core_consBit_of k3 true))
        (core_pair (core_pair (core_const [false]) (core_consBit_of (core_consBit_of k3 true) true)) (core_const [])))
  have hcNeg : CorePolyTimeFn (fun p : Word => cNeg (fstWord p) (sndWord p)) := by
    let k3 := core_append (core_append core_fst core_fst) core_fst
    exact core_pair (core_pair (core_const [false]) k3)
      (core_pair (core_pair (core_const [false]) (core_consBit_of k3 true))
        (core_pair (core_pair (core_const [false]) (core_consBit_of (core_consBit_of k3 true) true)) (core_const [])))
  have hlenC : ∀ (b : Bool) (kW u : Word), kW.length ≤ u.length →
      (if b then cPos kW u else cNeg kW u).length ≤ 30 * (u.length + 1) ^ 1 := by
    intro b kW u hk; cases b <;> dsimp only [cPos, cNeg]
    · have h3 := pairWord3_len_le (pairWord [false] (kW ++ kW ++ kW))
        (pairWord [false] (true :: (kW ++ kW ++ kW)))
        (pairWord [false] (true :: true :: (kW ++ kW ++ kW)))
      have hl0 := pairWord_len_le [false] (kW ++ kW ++ kW)
      have hl1 := pairWord_len_le [false] (true :: (kW ++ kW ++ kW))
      have hl2 := pairWord_len_le [false] (true :: true :: (kW ++ kW ++ kW))
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, Nat.pow_one] at h3 hl0 hl1 hl2 ⊢
      omega
    · have h3 := pairWord3_len_le (pairWord [true] (kW ++ kW ++ kW))
        (pairWord [true] (true :: (kW ++ kW ++ kW)))
        (pairWord [false] (true :: true :: (kW ++ kW ++ kW)))
      have hl0 := pairWord_len_le [true] (kW ++ kW ++ kW)
      have hl1 := pairWord_len_le [true] (true :: (kW ++ kW ++ kW))
      have hl2 := pairWord_len_le [false] (true :: true :: (kW ++ kW ++ kW))
      simp only [↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, Nat.pow_one] at h3 hl0 hl1 hl2 ⊢
      omega
  have hM_tl : CorePolyTimeFn (fun w : Word => encListW encQClauseW (tlSCEQFormula w.length).matrix) :=
    (core_buildRangeEncFlatMap2 cPos cNeg hcPos hcNeg 30 1
      (fun kW u hk => hlenC true kW u hk) (fun kW u hk => hlenC false kW u hk)
      _ hRestM 140 2 hRestM_len).of_eq fun w => by
    dsimp only [tlSCEQFormula, tailQBF]
    rw [List.append_assoc, hnonT_eq w.length, encListW_append]
    have hbase : encListW encQClauseW
        (([ilTClause w.length].map fun c =>
            c ++ ((List.range w.length).map fun i => 3 * w.length + i).map fun e => ⟨e, false⟩) ++
          tailGadgetClauses (univVars (ilSCEQFormula w.length).qprefix)
            ((List.range w.length).map fun i => 3 * w.length + i)) =
        pairWord (encQClauseW (ilTClause w.length ++
            ((List.range w.length).map fun i => 3 * w.length + i).map fun e => ⟨e, false⟩))
          (encListW encQClauseW (tailGadgetClauses (univVars (ilSCEQFormula w.length).qprefix)
            ((List.range w.length).map fun i => 3 * w.length + i))) := rfl
    rw [hbase]
    have hfold_append : ∀ (xs : List Nat) (base : Word),
        ((xs.flatMap fun i => [ilEqPosClause i, ilEqNegClause i]).foldr
          (fun x acc => pairWord (encQClauseW x) acc) base) =
        xs.foldr (fun k acc => pairWord (cPos (encNatW k) w) (pairWord (cNeg (encNatW k) w) acc)) base := by
      intro xs base; induction xs with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ih]
          have h0 : encNatW (3 * k) = encNatW k ++ encNatW k ++ encNatW k := encNatW_mul3 k
          have h1 : encNatW (3 * k + 1) = true :: (encNatW k ++ encNatW k ++ encNatW k) := by
            rw [← h0]; simp [encNatW, List.replicate_succ]
          have h2 : encNatW (3 * k + 2) = true :: true :: (encNatW k ++ encNatW k ++ encNatW k) := by
            rw [← h0, show 3 * k + 2 = (3 * k + 1) + 1 from rfl]; simp [encNatW, List.replicate_succ]
          dsimp only [cPos, cNeg, encQClauseW, ilEqPosClause, ilEqNegClause, encListW, encQLitW]
          rw [h0, h1, h2]
    exact (hfold_append (List.range w.length) _).symm
  have hCore : CorePolyTimeFn genTlSCEQWord := (core_pair hP_tl hM_tl).of_eq fun _ => rfl
  exact ⟨(corePolyTimeFn_iff_bmPolyTimeFn genTlSCEQWord).mp hCore,
    fun w => decRawPCNFW_encPCNFW (tlSCEQFormula w.length)⟩

/-- **Clocked Physical `BinaryMachine` Polynomial-Time Generator for `eqFormula` (`Type 0`):**
`genEqFormulaWord` is computable by a physical clocked `BinaryMachine` transducer (`BMPolyTimeFn`)
and decodes via `decRawPCNFW` to the exact prefix and matrix of `eqFormula w.length`. -/
theorem bmPolyTimeFn_genEqFormulaWord :
    BMPolyTimeFn genEqFormulaWord ∧
    ∀ w : Word, decRawPCNFW (genEqFormulaWord w) =
      some ((eqFormula w.length).qprefix, (eqFormula w.length).matrix) := by
  let uFn : Word → Word := fun w => List.replicate w.length true
  have huFn : CorePolyTimeFn uFn := core_unaryOf
  -- Exact structural simplification of `eqFormula n` prefix and matrix!
  have heq_prefix : ∀ n : Nat, (eqFormula n).qprefix =
      ((List.range n).map fun i => (Quant.exist, 2 * i)) ++
      ((List.range n).map fun i => (Quant.univ, 2 * i + 1)) ++
      ((List.range n).map fun i => (Quant.exist, 2 * n + i)) := by
    intro n
    dsimp only [eqFormula, chiGadgetCompose, repeatDisjointGadget, renameGadget, eqGadget, rgGadget,
      shiftedRange, DisjointGadgetFamily.allVarsX, DisjointGadgetFamily.allVarsU]
    have hval : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    have hfm_s : ∀ {α β : Type} (xs : List α) (f : α → β), xs.flatMap (fun a => [f a]) = xs.map f := by
      intro α β xs f; induction xs with | nil => rfl | cons a as ih => simp [ih]
    have hX : ((List.finRange n).flatMap fun i : Fin n => [i.val * 2]).map (Quant.exist, ·) =
        (List.range n).map fun i => (Quant.exist, 2 * i) := by
      rw [hfm_s, List.map_map, ← hval, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.mul_comm]
    have hU : ((List.finRange n).flatMap fun i : Fin n => [i.val * 2 + 1]).map (Quant.univ, ·) =
        (List.range n).map fun i => (Quant.univ, 2 * i + 1) := by
      rw [hfm_s, List.map_map, ← hval, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.mul_comm]
    have hT : ((List.range n).map fun i => 2 * n + i).map (Quant.exist, ·) =
        (List.range n).map fun i => (Quant.exist, 2 * n + i) := by
      rw [List.map_map]; rfl
    simp only [List.range_one, List.map_singleton, Nat.add_zero]
    rw [hX, hU, hT]
  have heq_matrix : ∀ n : Nat, (eqFormula n).matrix =
      ((List.range n).flatMap fun i =>
        [[⟨2 * i, true⟩, ⟨2 * i + 1, true⟩, ⟨2 * n + i, false⟩],
         [⟨2 * i, false⟩, ⟨2 * i + 1, false⟩, ⟨2 * n + i, false⟩]]) ++
      [(List.range n).map fun i => ⟨2 * n + i, true⟩] := by
    intro n
    dsimp only [eqFormula, chiGadgetCompose, repeatDisjointGadget, renameGadget, eqGadget, rgGadget,
      scRemClauses, clauseProduct]
    have hrg1 : rgMatrix 1 1 (fun x => x) =
        [[⟨0, true⟩, ⟨1, true⟩], [⟨0, false⟩, ⟨1, false⟩]] := by decide
    have hval : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    congr 1
    · let scC := scCritClauses n (2 * n)
      have hinner : ∀ (i : Fin n) (hi : i.val < scC.length),
          (((rgMatrix 1 1 (fun x => x)).map (renameClause fun v => i.val * 2 + v)).map fun g =>
            g ++ scC[i.val]'hi) =
          [[⟨2 * i.val, true⟩, ⟨2 * i.val + 1, true⟩, ⟨2 * n + i.val, false⟩],
           [⟨2 * i.val, false⟩, ⟨2 * i.val + 1, false⟩, ⟨2 * n + i.val, false⟩]] := by
        intro i hi
        have hget : scC[i.val]'hi = [⟨2 * n + i.val, false⟩] := by
          simp only [scC, scCritClauses, List.getElem_map, List.getElem_range]
        rw [hrg1, hget]
        simp only [renameClause, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          Nat.add_zero, Nat.mul_comm i.val 2]
      have hcongr : ((List.finRange n).flatMap fun i : Fin n =>
            (((rgMatrix 1 1 (fun x => x)).map (renameClause fun v => i.val * 2 + v)).map fun g =>
              g ++ scC[i.val]'(by simp [scC, scCritClauses]))) =
          (List.finRange n).flatMap fun i : Fin n =>
            [[⟨2 * i.val, true⟩, ⟨2 * i.val + 1, true⟩, ⟨2 * n + i.val, false⟩],
             [⟨2 * i.val, false⟩, ⟨2 * i.val + 1, false⟩, ⟨2 * n + i.val, false⟩]] :=
        List.flatMap_congr fun i _ => hinner i _
      change ((List.finRange n).flatMap fun i : Fin n =>
            (((rgMatrix 1 1 (fun x => x)).map (renameClause fun v => i.val * 2 + v)).map fun g =>
              g ++ scC[i.val]'(by simp [scC, scCritClauses]))) = _
      rw [hcongr, ← hval, List.flatMap_map]
  -- Build prefix in 3 chained `core_buildRangeEncList` calls (`T`, then `U`, then `X`)!
  let entT (kW u : Word) : Word := pairWord [false] ((uFn u ++ uFn u) ++ kW)
  let entU (kW _ : Word) : Word := pairWord [true] (true :: (kW ++ kW))
  let entX (kW _ : Word) : Word := pairWord [false] (kW ++ kW)
  have hPT : CorePolyTimeFn (fun w : Word =>
      encPrefixW ((List.range w.length).map fun i => (.exist, 2 * w.length + i))) := by
    have huS := core_comp huFn core_snd
    have hf : CorePolyTimeFn (fun p : Word => entT (fstWord p) (sndWord p)) :=
      core_pair (core_const [false]) (core_append (core_append huS huS) core_fst)
    have hlen : ∀ kW u, kW.length ≤ u.length → (entT kW u).length ≤ 4 * (u.length + 1) ^ 1 := by
      intro kW u hk; dsimp only [entT, uFn]
      have := pairWord_len_le [false] ((List.replicate u.length true ++ List.replicate u.length true) ++ kW)
      simp only [List.length_singleton, List.length_append, List.length_replicate, Nat.pow_one] at this ⊢; omega
    exact (core_buildRangeEncList entT hf 4 1 hlen (fun _ => []) (core_const []) 1 0
      (fun _ => by simp)).of_eq fun w => by
      simp only [encPrefixW, encListW_map_eq]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [entT, uFn, encPrefixEntryW]; rw [encNatW_add, encNatW_mul2]; rfl
  have hPT_len : ∀ u : Word,
      (encPrefixW ((List.range u.length).map fun i => (.exist, 2 * u.length + i))).length ≤
        10 * (u.length + 1) ^ 2 := by
    intro u
    have heq : encPrefixW ((List.range u.length).map fun i => (.exist, 2 * u.length + i)) =
        (List.range u.length).foldr (fun k acc => pairWord (encPrefixEntryW (.exist, 2 * u.length + k)) acc) [] := by
      simp only [encPrefixW, encListW_map_eq]
    rw [heq]
    have h1 := foldr_pairWord_len_le (fun k => encPrefixEntryW (.exist, 2 * u.length + k))
      (List.range u.length) [] (3 * u.length + 3) (fun k hk => by
        have hklt := List.mem_range.mp hk
        have hl := pairWord_len_le [false] (encNatW (2 * u.length + k))
        simp only [encNatW, List.length_singleton, List.length_replicate] at hl
        dsimp only [encPrefixEntryW, encNatW]
        simp only [show (Quant.exist == Quant.univ) = false from rfl]; omega)
    simp only [List.length_nil, Nat.zero_add, List.length_range] at h1
    have hle1 : u.length * (2 * (3 * u.length + 3) + 1) ≤ u.length * (8 * u.length + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
    have hmul : u.length * (8 * u.length + 8) ≤ 8 * ((u.length + 1) * (u.length + 1)) :=
      mul_linear_le_sq u.length 8
    rw [hsq]; omega
  have hPUT : CorePolyTimeFn (fun w : Word =>
      encPrefixW (((List.range w.length).map fun i => (.univ, 2 * i + 1)) ++
        ((List.range w.length).map fun i => (.exist, 2 * w.length + i)))) := by
    have hf : CorePolyTimeFn (fun p : Word => entU (fstWord p) (sndWord p)) :=
      core_pair (core_const [true]) (core_consBit_of (core_append core_fst core_fst) true)
    have hlen : ∀ kW u, kW.length ≤ u.length → (entU kW u).length ≤ 4 * (u.length + 1) ^ 1 := by
      intro kW u hk; dsimp only [entU]
      have := pairWord_len_le [true] (true :: (kW ++ kW))
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.pow_one] at this ⊢; omega
    exact (core_buildRangeEncList entU hf 4 1 hlen _ hPT 10 2 hPT_len).of_eq fun w => by
      dsimp only [encPrefixW]; rw [encListW_append, List.foldr_map]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [entU, encPrefixEntryW]
      rw [show encNatW (2 * k + 1) = true :: (encNatW k ++ encNatW k) from by
        rw [← encNatW_mul2 k]; simp [encNatW, List.replicate_succ]]; rfl
  have hPUT_len : ∀ u : Word,
      (encPrefixW (((List.range u.length).map fun i => (.univ, 2 * i + 1)) ++
        ((List.range u.length).map fun i => (.exist, 2 * u.length + i)))).length ≤ 20 * (u.length + 1) ^ 2 := by
    intro u
    have heq : encPrefixW (((List.range u.length).map fun i => (.univ, 2 * i + 1)) ++
        ((List.range u.length).map fun i => (.exist, 2 * u.length + i))) =
        (List.range u.length).foldr (fun k acc => pairWord (encPrefixEntryW (.univ, 2 * k + 1)) acc)
          (encPrefixW ((List.range u.length).map fun i => (.exist, 2 * u.length + i))) := by
      dsimp only [encPrefixW]; rw [encListW_append, List.foldr_map]
    rw [heq]
    have h1 := foldr_pairWord_len_le (fun k => encPrefixEntryW (.univ, 2 * k + 1)) (List.range u.length)
      (encPrefixW ((List.range u.length).map fun i => (.exist, 2 * u.length + i)))
      (2 * u.length + 2) (fun k hk => by
        have hklt := List.mem_range.mp hk
        have hl := pairWord_len_le [true] (encNatW (2 * k + 1))
        simp only [encNatW, List.length_singleton, List.length_replicate] at hl
        dsimp only [encPrefixEntryW, encNatW]
        simp only [beq_self_eq_true]; omega)
    have h2 := hPT_len u
    simp only [List.length_range] at h1
    have hle1 : u.length * (2 * (2 * u.length + 2) + 1) ≤ u.length * (6 * u.length + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
    have hmul : u.length * (6 * u.length + 6) ≤ 6 * ((u.length + 1) * (u.length + 1)) :=
      mul_linear_le_sq u.length 6
    rw [hsq] at h2 ⊢; omega
  have hP_eq : CorePolyTimeFn (fun w : Word => encPrefixW (eqFormula w.length).qprefix) := by
    have hf : CorePolyTimeFn (fun p : Word => entX (fstWord p) (sndWord p)) :=
      core_pair (core_const [false]) (core_append core_fst core_fst)
    have hlen : ∀ kW u, kW.length ≤ u.length → (entX kW u).length ≤ 4 * (u.length + 1) ^ 1 := by
      intro kW u hk; dsimp only [entX]
      have := pairWord_len_le [false] (kW ++ kW)
      simp only [List.length_singleton, List.length_append, Nat.pow_one] at this ⊢; omega
    exact (core_buildRangeEncList entX hf 4 1 hlen _ hPUT 20 2 hPUT_len).of_eq fun w => by
      have hrhs : encPrefixW (eqFormula w.length).qprefix =
          (List.range w.length).foldr (fun k acc => pairWord (encPrefixEntryW (.exist, 2 * k)) acc)
            (encPrefixW (((List.range w.length).map fun i => (.univ, 2 * i + 1)) ++
              ((List.range w.length).map fun i => (.exist, 2 * w.length + i)))) := by
        rw [heq_prefix w.length, List.append_assoc]
        dsimp only [encPrefixW]; rw [encListW_append, List.foldr_map]
      rw [hrhs]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [entX, encPrefixEntryW]; rw [encNatW_mul2]; rfl
  -- Matrix of `eqFormula`: `core_buildRangeEncFlatMap2` initialized with `[(List.range n).map (2*n + i, true)]`!
  let litT (kW u : Word) : Word := pairWord [true] ((uFn u ++ uFn u) ++ kW)
  have hTCl : CorePolyTimeFn (fun w : Word =>
      encQClauseW ((List.range w.length).map fun i => ⟨2 * w.length + i, true⟩)) := by
    have huS := core_comp huFn core_snd
    have hf : CorePolyTimeFn (fun p : Word => litT (fstWord p) (sndWord p)) :=
      core_pair (core_const [true]) (core_append (core_append huS huS) core_fst)
    have hlen : ∀ kW u, kW.length ≤ u.length → (litT kW u).length ≤ 4 * (u.length + 1) ^ 1 := by
      intro kW u hk; dsimp only [litT, uFn]
      have := pairWord_len_le [true] ((List.replicate u.length true ++ List.replicate u.length true) ++ kW)
      simp only [List.length_singleton, List.length_append, List.length_replicate, Nat.pow_one] at this ⊢; omega
    exact (core_buildRangeEncList litT hf 4 1 hlen (fun _ => []) (core_const []) 1 0
      (fun _ => by simp)).of_eq fun w => by
      simp only [encQClauseW, encListW_map_eq]
      refine list_foldr_congr fun k _ acc => ?_
      dsimp only [litT, uFn, encQLitW]; rw [encNatW_add, encNatW_mul2]; rfl
  have hTCl_init_len : ∀ u : Word,
      (pairWord (encQClauseW ((List.range u.length).map fun i => ⟨2 * u.length + i, true⟩)) []).length ≤
        22 * (u.length + 1) ^ 2 := by
    intro u
    have hp := pairWord_len_le (encQClauseW ((List.range u.length).map fun i => ⟨2 * u.length + i, true⟩)) []
    have heq : encQClauseW ((List.range u.length).map fun i => ⟨2 * u.length + i, true⟩) =
        (List.range u.length).foldr (fun k acc => pairWord (encQLitW ⟨2 * u.length + k, true⟩) acc) [] := by
      simp only [encQClauseW, encListW_map_eq]
    have h1 := foldr_pairWord_len_le (fun k => encQLitW ⟨2 * u.length + k, true⟩) (List.range u.length) []
      (3 * u.length + 3) (fun k hk => by
        have hklt := List.mem_range.mp hk
        have hl := pairWord_len_le [true] (encNatW (2 * u.length + k))
        simp only [encNatW, List.length_singleton, List.length_replicate] at hl
        dsimp only [encQLitW, encNatW]; omega)
    rw [← heq] at h1
    simp only [List.length_nil, Nat.zero_add, List.length_range] at h1
    have hle1 : u.length * (2 * (3 * u.length + 3) + 1) ≤ u.length * (8 * u.length + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsq : (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by rw [Nat.pow_two]
    have hmul : u.length * (8 * u.length + 8) ≤ 8 * ((u.length + 1) * (u.length + 1)) :=
      mul_linear_le_sq u.length 8
    have h1sq : 1 ≤ (u.length + 1) * (u.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [List.length_nil] at hp; rw [hsq]; omega
  let ePos (kW u : Word) : Word :=
    let k2 := kW ++ kW
    let tW := (uFn u ++ uFn u) ++ kW
    pairWord (pairWord [true] k2)
      (pairWord (pairWord [true] (true :: k2)) (pairWord (pairWord [false] tW) []))
  let eNeg (kW u : Word) : Word :=
    let k2 := kW ++ kW
    let tW := (uFn u ++ uFn u) ++ kW
    pairWord (pairWord [false] k2)
      (pairWord (pairWord [false] (true :: k2)) (pairWord (pairWord [false] tW) []))
  have hePos : CorePolyTimeFn (fun p : Word => ePos (fstWord p) (sndWord p)) := by
    have huS := core_comp huFn core_snd
    have k2 := core_append core_fst core_fst
    have tW := core_append (core_append huS huS) core_fst
    exact core_pair (core_pair (core_const [true]) k2)
      (core_pair (core_pair (core_const [true]) (core_consBit_of k2 true))
        (core_pair (core_pair (core_const [false]) tW) (core_const [])))
  have heNeg : CorePolyTimeFn (fun p : Word => eNeg (fstWord p) (sndWord p)) := by
    have huS := core_comp huFn core_snd
    have k2 := core_append core_fst core_fst
    have tW := core_append (core_append huS huS) core_fst
    exact core_pair (core_pair (core_const [false]) k2)
      (core_pair (core_pair (core_const [false]) (core_consBit_of k2 true))
        (core_pair (core_pair (core_const [false]) tW) (core_const [])))
  have hlenE : ∀ (b : Bool) (kW u : Word), kW.length ≤ u.length →
      (if b then ePos kW u else eNeg kW u).length ≤ 30 * (u.length + 1) ^ 1 := by
    intro b kW u hk
    let tW := (List.replicate u.length true ++ List.replicate u.length true) ++ kW
    cases b <;> dsimp only [ePos, eNeg, uFn]
    · have h3 := pairWord3_len_le (pairWord [false] (kW ++ kW))
        (pairWord [false] (true :: (kW ++ kW))) (pairWord [false] tW)
      have hl0 := pairWord_len_le [false] (kW ++ kW)
      have hl1 := pairWord_len_le [false] (true :: (kW ++ kW))
      have hl2 := pairWord_len_le [false] tW
      simp only [tW, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, List.length_replicate, Nat.pow_one] at h3 hl0 hl1 hl2 ⊢
      omega
    · have h3 := pairWord3_len_le (pairWord [true] (kW ++ kW))
        (pairWord [true] (true :: (kW ++ kW))) (pairWord [false] tW)
      have hl0 := pairWord_len_le [true] (kW ++ kW)
      have hl1 := pairWord_len_le [true] (true :: (kW ++ kW))
      have hl2 := pairWord_len_le [false] tW
      simp only [tW, ↓reduceIte, List.length_nil, List.length_cons,
        List.length_append, List.length_replicate, Nat.pow_one] at h3 hl0 hl1 hl2 ⊢
      omega
  have hM_eq : CorePolyTimeFn (fun w : Word => encListW encQClauseW (eqFormula w.length).matrix) :=
    (core_buildRangeEncFlatMap2 ePos eNeg hePos heNeg 30 1
      (fun kW u hk => hlenE true kW u hk) (fun kW u hk => hlenE false kW u hk)
      (fun w => pairWord (encQClauseW ((List.range w.length).map fun i => ⟨2 * w.length + i, true⟩)) [])
      (core_pair hTCl (core_const [])) 22 2 hTCl_init_len).of_eq fun w => by
    rw [heq_matrix w.length, encListW_append]
    have hbase : encListW encQClauseW [(List.range w.length).map fun i => ⟨2 * w.length + i, true⟩] =
        pairWord (encQClauseW ((List.range w.length).map fun i => ⟨2 * w.length + i, true⟩)) [] := rfl
    rw [hbase]
    have hfold_append : ∀ (xs : List Nat) (base : Word),
        ((xs.flatMap fun i =>
            [[⟨2 * i, true⟩, ⟨2 * i + 1, true⟩, ⟨2 * w.length + i, false⟩],
             [⟨2 * i, false⟩, ⟨2 * i + 1, false⟩, ⟨2 * w.length + i, false⟩]]).foldr
          (fun x acc => pairWord (encQClauseW x) acc) base) =
        xs.foldr (fun k acc => pairWord (ePos (encNatW k) w) (pairWord (eNeg (encNatW k) w) acc)) base := by
      intro xs base; induction xs with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons, ih]
          have h0 : encNatW (2 * k) = encNatW k ++ encNatW k := encNatW_mul2 k
          have h1 : encNatW (2 * k + 1) = true :: (encNatW k ++ encNatW k) := by
            rw [← h0]; simp [encNatW, List.replicate_succ]
          have h2 : encNatW (2 * w.length + k) =
              (List.replicate w.length true ++ List.replicate w.length true) ++ encNatW k := by
            rw [encNatW_add, encNatW_mul2]; rfl
          dsimp only [ePos, eNeg, uFn, encQClauseW, encListW, encQLitW]; rw [h0, h1, h2]
    exact (hfold_append (List.range w.length) _).symm
  have hCore : CorePolyTimeFn genEqFormulaWord := (core_pair hP_eq hM_eq).of_eq fun _ => rfl
  exact ⟨(corePolyTimeFn_iff_bmPolyTimeFn genEqFormulaWord).mp hCore,
    fun w => decRawPCNFW_encPCNFW (eqFormula w.length)⟩

end PNP.SB22TailOperatorQBFHierarchyTheorem
