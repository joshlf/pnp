/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PM23DisjunctiveProductAndMSpaceGapCore

/-!
# Cut-Free Sequent Size–Width Trade-Offs, `n^{O(n)}` vs `2^{Ω(n²)}` Separation, & Binary-Disjunction Dichotomy

Formalizes Section 9.2–9.4 and the representation-dependence dichotomy of Theodoros Papamakarios,
*"A Super-Polynomial Separation Between Resolution and Cut-Free Sequent Calculus"*
(*MFCS 2023*, LIPIcs Vol. 272, pp. 74:1–74:15, `https://doi.org/10.4230/LIPIcs.MFCS.2023.74`):

1. **Restriction, Non-Redundant Lifting & Plugging (`[PM23-E6]`), & `Theorem 9.2` (`Section 1`):**
   - `restrictLKSteps` / `restrictLKProof`: restricts `LKMinusCNFProof cnf` to
     `restrictedCNF cnf l` (`l = true`), dropping every sequent containing `negLit l` (`[PM23-E6]`
     polarity fix) and filtering `l` out of surviving sequents without increasing width.
   - `liftLKMinusTree` and `plugLKMinusTree`: using `LKMinusCNFProof.toNonRedundant`, lifts any
     `LKMinusCNFProof (restrictedCNF cnf l)` to `LKMinusTree cnf [l]` of width at most
     `max 2 (π.width + 1)`, and plugs `LKMinusTree cnf [l]` into `LKMinusCNFProof (restrictedCNF cnf (negLit l))`
     of width at most `max t₀.width π.width`, with **zero** additive `cnfWidth cnf` term.
   - `pm23_thm9_2_treeRes_size_bounds_lk_width` (**`Theorem 9.2`**): every `TreeResProof cnf`
     yields an `LKMinusCNFProof cnf` with `π.width ≤ Nat.log2 T.tree.size + 1`.

2. **Zero-`ln` Rational `LK⁻` Ben-Sasson–Wigderson Trade-Off (`Theorem 9.3`, `Section 2`):**
   - `pm23_thm9_3_lk_bsw_width_to_size` (**`Theorem 9.3`**): if every `LKMinusCNFProof cnf` has
     width `≥ w`, then every `π : LKMinusCNFProof cnf` satisfies `2 ^ (w ^ 2 / (8 * n)) ≤ π.size`,
     proved with zero `ln` and zero `d = 2 * n` division-by-zero / negative-`a` bugs via pure-`Nat`
     Bernoulli bounds (`(1 + 1 / t) ^ t ≥ 2`) and `[PM23-E6]` non-redundancy & polarity repairs.
   - `pm23_e6_polarity_domain_and_bsw_witnesses`: concrete verified witnesses for the three
     `[PM23-E6]` failure modes (polarity swap, `d = 2 * n` domain boundary, Bernoulli rational bound).

3. **Super-Polynomial `DAGRes` vs CNF-`LK⁻` Separation (`Theorem 9.4`, `Section 3`):**
   - `pm23_thm9_4_superpoly_sep_absrw`: on `F₀ := f2LinearSystemCNF (explicitExpanderMat n) b`
     (`n ≥ 6644`) and `F := disjPowCNF F₀ n` (`n²` variables, `≤ (512 * n) ^ n` clauses), constructs
     `DAGResProof F` of width `≤ 9 * n` and size `≤ n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) ≤ (1024 * n) ^ n`,
     while forcing every `LKMinusCNFProof F` to have width `> n * (n / 604 - 10)` and size
     `≥ 2 ^ ((n / 604 - 10) ^ 2 / 8)` (`= 2 ^ Ω(n²)`), plus explicit threshold `pm23_thm9_4_explicit_superpoly_margin`
     for all `n ≥ 2 ^ 28`.
   - `pm23_thm9_4_superpoly_sep_graphPHP`: analogous separation over `graphPHPCNF (explicitExpanderBipartiteGraph n)`
     (`n ≥ 1920000`, noting the honest large-constant crossing `~5e14`).

4. **Cut-Free Binary-Disjunction Representation Dichotomy (`Section 4`):**
   - `disjPowPMForm` (`F₀^(0) ∨ F₀^(1) ∨ ...`): semantically identical to `disjPowCNF F₀ m`
     (`eval_disjPowPMForm_eq_disjPowCNF`), together with general cut-free `.beta` composition
     (`cutFree_disj_compose`, size `s + t + 3`), cut-free tableau refutation of bounded-width CNFs
     (`cutFree_cnfPMForm_refutation`), and explicit `2 ^ O(n)` (`O(n² · 9 ^ n)`) cut-free
     `LKDAGProof` refutation of `disjPowPMForm` (`cutFree_disjPowPMForm_refutation`), contrasting
     with `2 ^ Ω(n²)` on CNF-expanded `disjPowCNF`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PM23CutFreeSizeWidthAndSuperpolySep

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BonacinaGalesiPHPAndGraphSpaceLB
open PNP.OntoAndBijectivePHPCore
open PNP.ABSRWGenerator
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.PM23CutFreeSequentWidthAndDynSatCore
open PNP.PM23DisjunctiveProductAndMSpaceGapCore

/-! ## Section 1: Restriction, Lifting, Plugging (`[PM23-E6]`), & `Theorem 9.2` -/

private def LKStepsVarsIn {n : Nat} (S : List (Fin n)) (steps : List (LKMinusCNFStep n)) : Prop :=
  ∀ s ∈ steps, ∀ l ∈ s.clause, l.var ∈ S

private theorem lkMinusValid_idx_lt_m3 {n : Nat} {cnf : CNF n}
    {steps : List (LKMinusCNFStep n)} (hv : lkMinusStepsValid cnf [] steps = true)
    {k : Nat} (hk : k < steps.length) :
    (steps[k]'hk).isValid cnf ((steps.take k).map LKMinusCNFStep.clause) = true := by
  have hsplit : steps = steps.take k ++ steps.drop k := (List.take_append_drop k steps).symm
  rw [hsplit] at hv
  rw [lkMinusStepsValid_append, Bool.and_eq_true] at hv
  have hdrop : steps.drop k = (steps[k]'hk) :: steps.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  have hv2 := hv.2
  rw [hdrop, lkMinusStepsValid, Bool.and_eq_true] at hv2
  simpa using hv2.1

private def lkMinusTreeCast {n : Nat} {cnf : CNF n} {c₁ c₂ : Clause n}
    (h : c₁ = c₂) (t : LKMinusTree cnf c₁) : LKMinusTree cnf c₂ :=
  h ▸ t

private theorem lkMinusTreeCast_width {n : Nat} {cnf : CNF n} {c₁ c₂ : Clause n}
    (h : c₁ = c₂) (t : LKMinusTree cnf c₁) : (lkMinusTreeCast h t).width = t.width := by
  subst h; rfl

private def lkMinusProofCast {n : Nat} {c₁ c₂ : CNF n}
    (h : c₁ = c₂) (π : LKMinusCNFProof c₁) : LKMinusCNFProof c₂ :=
  h ▸ π

private theorem lkMinusProofCast_width {n : Nat} {c₁ c₂ : CNF n}
    (h : c₁ = c₂) (π : LKMinusCNFProof c₁) : (lkMinusProofCast h π).width = π.width := by
  subst h; rfl

private def restrictLKStepEmit {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List (Option Nat)) : LKMinusCNFStep n → LKMinusCNFStep n
  | .axiomTaut v => .axiomTaut v
  | .weaken idx c =>
      .weaken ((mapped[idx]?.getD none).getD 0) (c.filter fun x => decide (x ≠ l))
  | .clauseDisj cOrig prems c =>
      let c' := c.filter fun x => decide (x ≠ l)
      if l ∈ cOrig then
        let idx := (prems.find? fun idx =>
          match origPrev[idx]? with
          | none => false
          | some p => p.all (fun x => decide (x = l || x ∈ c)) &&
              decide (l ∈ p) && c.all (fun x => decide (x ∈ p))).getD 0
        .weaken ((mapped[idx]?.getD none).getD 0) c'
      else
        .clauseDisj (cOrig.filter fun x => decide (x ≠ negLit l))
          (prems.filterMap fun idx => mapped[idx]?.getD none) c'

private theorem restrictLKStepEmit_clause {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List (Option Nat)) (s : LKMinusCNFStep n) (hnl : negLit l ∉ s.clause) :
    (restrictLKStepEmit l origPrev mapped s).clause = s.clause.filter (fun x => decide (x ≠ l)) := by
  cases s with
  | axiomTaut v =>
      dsimp only [restrictLKStepEmit, LKMinusCNFStep.clause] at hnl ⊢
      have hne1 : (⟨v, true⟩ : Lit n) ≠ negLit l := fun h => hnl (h ▸ List.mem_cons_self)
      have hne2 : (⟨v, false⟩ : Lit n) ≠ negLit l := fun h =>
        hnl (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have h1 : (⟨v, true⟩ : Lit n) ≠ l := fun h => by
        rcases l with ⟨lv, (_ | _)⟩ <;> simp_all [negLit]
      have h2 : (⟨v, false⟩ : Lit n) ≠ l := fun h => by
        rcases l with ⟨lv, (_ | _)⟩ <;> simp_all [negLit]
      simp [List.filter_cons, h1, h2]
  | weaken _ _ => rfl
  | clauseDisj cOrig _ _ =>
      dsimp only [restrictLKStepEmit]
      split_ifs <;> rfl

private def restrictLKStepsAux {n : Nat} (l : Lit n) :
    List (Clause n) → List (Option Nat) → List (LKMinusCNFStep n) →
    List (LKMinusCNFStep n) → List (LKMinusCNFStep n)
  | _, _, acc, [] => acc
  | origPrev, mapped, acc, s :: ss =>
      if negLit l ∈ s.clause then
        restrictLKStepsAux l (origPrev ++ [s.clause]) (mapped ++ [none]) acc ss
      else
        let newStep := restrictLKStepEmit l origPrev mapped s
        restrictLKStepsAux l (origPrev ++ [s.clause]) (mapped ++ [some acc.length])
          (acc ++ [newStep]) ss

/-- Restrict an `LK⁻` step list under `l = true` (`restrictedCNF cnf l`), dropping steps whose
sequent contains `negLit l` and removing `l` from surviving sequents. -/
def restrictLKSteps {n : Nat} (l : Lit n) (steps : List (LKMinusCNFStep n)) :
    List (LKMinusCNFStep n) :=
  restrictLKStepsAux l [] [] [] steps

private theorem restrictLKStepsAux_clauses {n : Nat} (l : Lit n) :
    ∀ (ss : List (LKMinusCNFStep n)) (origPrev : List (Clause n))
      (mapped : List (Option Nat)) (acc : List (LKMinusCNFStep n)),
      (restrictLKStepsAux l origPrev mapped acc ss).map LKMinusCNFStep.clause =
        acc.map LKMinusCNFStep.clause ++
          (ss.filter (fun s => decide (negLit l ∉ s.clause))).map
            (fun s => s.clause.filter (fun x => decide (x ≠ l))) := by
  intro ss
  induction ss with
  | nil => intro _ _ acc; simp [restrictLKStepsAux]
  | cons s ss ih =>
      intro origPrev mapped acc
      dsimp only [restrictLKStepsAux]
      split_ifs with hmem
      · rw [ih, List.filter_cons, decide_eq_false (not_not.mpr hmem)]
        simp
      · rw [ih, List.filter_cons]
        simp only [decide_eq_true hmem, ↓reduceIte, List.map_cons, List.map_append,
          List.map_singleton, List.map_nil, List.nil_append, List.singleton_append,
          restrictLKStepEmit_clause l origPrev mapped s hmem, List.append_assoc]

/-- Clause trace produced by `restrictLKSteps l steps`. -/
theorem restrictLKSteps_clauses {n : Nat} (l : Lit n) (steps : List (LKMinusCNFStep n)) :
    (restrictLKSteps l steps).map LKMinusCNFStep.clause =
      (steps.filter (fun s => decide (negLit l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ l))) := by
  simpa [restrictLKSteps] using restrictLKStepsAux_clauses l steps [] [] []

private theorem restrictLKStepsAux_varsIn {n : Nat} (l : Lit n) {S : List (Fin n)} :
    ∀ (ss : List (LKMinusCNFStep n)) (origPrev : List (Clause n))
      (mapped : List (Option Nat)) (acc : List (LKMinusCNFStep n)),
      LKStepsVarsIn S ss → LKStepsVarsIn (S.filter (fun v => decide (v ≠ l.var))) acc →
      LKStepsVarsIn (S.filter (fun v => decide (v ≠ l.var))) (restrictLKStepsAux l origPrev mapped acc ss) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ hacc; exact hacc
  | cons s ss ih =>
      intro origPrev mapped acc hss hacc
      have hs : ∀ x ∈ s.clause, x.var ∈ S := fun x hx => hss s List.mem_cons_self x hx
      have htail : LKStepsVarsIn S ss := fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')
      dsimp only [restrictLKStepsAux]
      split_ifs with hmem
      · exact ih _ _ acc htail hacc
      · refine ih _ _ _ htail fun st hst x hx => ?_
        rcases List.mem_append.mp hst with h1 | h2
        · exact hacc st h1 x hx
        · rw [List.mem_singleton] at h2; subst h2
          rw [restrictLKStepEmit_clause l origPrev mapped s hmem] at hx
          obtain ⟨hxc, hxne⟩ := List.mem_filter.mp hx
          have hx_ne_neg : x ≠ negLit l := fun he => hmem (he ▸ hxc)
          have hne_var : x.var ≠ l.var := by
            intro heq
            rcases x with ⟨vx, (_ | _)⟩ <;> rcases l with ⟨vl, (_ | _)⟩ <;>
              dsimp only at heq <;> subst heq <;>
              first | exact (of_decide_eq_true hxne) rfl | exact hx_ne_neg rfl
          exact List.mem_filter.mpr ⟨hs x hxc, decide_eq_true hne_var⟩

/-- Restricting an `LK⁻` step list by `l` eliminates `l.var` from all surviving steps. -/
theorem restrictLKSteps_varsIn {n : Nat} (l : Lit n) {S : List (Fin n)}
    {steps : List (LKMinusCNFStep n)} (h : LKStepsVarsIn S steps) :
    LKStepsVarsIn (S.filter (fun v => decide (v ≠ l.var))) (restrictLKSteps l steps) :=
  restrictLKStepsAux_varsIn l steps [] [] [] h (fun _ hm => by cases hm)

private def RestrictLKInv {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List (Option Nat)) (acc : List (LKMinusCNFStep n)) : Prop :=
  mapped.length = origPrev.length ∧
  ∀ i (hi : i < origPrev.length),
    match mapped[i]? with
    | some none => negLit l ∈ origPrev[i]
    | some (some j) =>
        let accCl := acc.map LKMinusCNFStep.clause
        j < acc.length ∧ negLit l ∉ origPrev[i] ∧
        accCl[j]? = some (origPrev[i].filter (fun x => decide (x ≠ l)))
    | none => False

private theorem restrictLKStepEmit_valid {n : Nat} {cnf : CNF n} {l : Lit n}
    {origPrev : List (Clause n)} {mapped : List (Option Nat)} {acc : List (LKMinusCNFStep n)}
    {s : LKMinusCNFStep n}
    (hinv : RestrictLKInv l origPrev mapped acc)
    (hs : s.isValid cnf origPrev = true) (hnl : negLit l ∉ s.clause) :
    (restrictLKStepEmit l origPrev mapped s).isValid (restrictedCNF cnf l)
      (acc.map LKMinusCNFStep.clause) = true := by
  cases s with
  | axiomTaut v => rfl
  | weaken idx c =>
      dsimp only [LKMinusCNFStep.isValid] at hs
      rcases hget : origPrev[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        have hsub : ∀ x ∈ c₀, x ∈ c := fun x hx =>
          of_decide_eq_true (List.all_eq_true.mp hs x hx)
        have hc₀_eq : origPrev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
        have hi := hinv.2 idx hlt
        rw [hc₀_eq] at hi
        rcases hm : mapped[idx]? with _ | o
        · rw [hm] at hi; cases hi
        · rw [hm] at hi
          rcases o with _ | j
          · exact False.elim (hnl (hsub _ hi))
          · obtain ⟨_, _, hacc⟩ := hi
            dsimp only [restrictLKStepEmit]
            rw [hm]
            dsimp only [LKMinusCNFStep.isValid, Option.getD]
            rw [hacc]
            exact List.all_eq_true.mpr fun x hxf =>
              let ⟨hx0, hxne⟩ := List.mem_filter.mp hxf
              decide_eq_true (List.mem_filter.mpr ⟨hsub x hx0, hxne⟩)
  | clauseDisj cOrig prems c =>
      dsimp only [LKMinusCNFStep.isValid] at hs
      have hs_and := (Bool.and_eq_true _ _).mp hs
      have hcOrig_mem : cOrig ∈ cnf := of_decide_eq_true hs_and.1
      have hall_prems_raw := List.all_eq_true.mp hs_and.2
      dsimp only [restrictLKStepEmit]
      split_ifs with hlIn
      · have hprem_ex := List.any_eq_true.mp (hall_prems_raw l hlIn)
        have hsome : (prems.find? fun idx => match origPrev[idx]? with
            | none => false
            | some p => p.all (fun x => decide (x = l || x ∈ c)) &&
                decide (l ∈ p) && c.all (fun x => decide (x ∈ p))).isSome = true :=
          List.find?_isSome.mpr hprem_ex
        obtain ⟨idx₀, hfd⟩ := Option.isSome_iff_exists.mp hsome
        have hfd_p := List.find?_some hfd
        rcases hget : origPrev[idx₀]? with _ | p₀
        · rw [hget] at hfd_p; cases hfd_p
        · rw [hget] at hfd_p
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
            at hfd_p
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          have hp₀_eq : origPrev[idx₀] = p₀ := (List.getElem?_eq_some_iff.mp hget).2
          have hi := hinv.2 idx₀ hlt
          rw [hp₀_eq] at hi
          rcases hm : mapped[idx₀]? with _ | o
          · rw [hm] at hi; cases hi
          · rw [hm] at hi
            rcases o with _ | j
            · exfalso
              rcases hfd_p.1.1 (negLit l) hi with hneg | hinc
              · rcases l with ⟨lv, (_ | _)⟩ <;> simp [negLit] at hneg
              · exact hnl hinc
            · obtain ⟨_, _, hacc⟩ := hi
              dsimp only [LKMinusCNFStep.isValid]
              rw [hfd]
              dsimp only [Option.getD]
              rw [hm]
              dsimp only [Option.getD]
              rw [hacc]
              refine List.all_eq_true.mpr fun x hxf => ?_
              obtain ⟨hxp, hxne⟩ := List.mem_filter.mp hxf
              rcases hfd_p.1.1 x hxp with rfl | hxc
              · exact False.elim ((of_decide_eq_true hxne) rfl)
              · exact decide_eq_true (List.mem_filter.mpr ⟨hxc, hxne⟩)
      · dsimp only [LKMinusCNFStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
        refine ⟨mem_restrictedCNF_iff.mpr ⟨cOrig, hcOrig_mem, hlIn, rfl⟩, fun k hk => ?_⟩
        obtain ⟨hkOrig, hk_ne_neg⟩ := List.mem_filter.mp hk
        have hk_ne_l : k ≠ l := fun he => hlIn (he ▸ hkOrig)
        obtain ⟨idx, hidx, hprem⟩ := List.any_eq_true.mp (hall_prems_raw k hkOrig)
        rcases hget : origPrev[idx]? with _ | p
        · rw [hget] at hprem; cases hprem
        · rw [hget] at hprem
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
            at hprem
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          have hp_eq : origPrev[idx] = p := (List.getElem?_eq_some_iff.mp hget).2
          have hi := hinv.2 idx hlt
          rw [hp_eq] at hi
          rcases hm : mapped[idx]? with _ | o
          · rw [hm] at hi; cases hi
          · rw [hm] at hi
            rcases o with _ | j
            · exfalso
              rcases hprem.1.1 (negLit l) hi with heq | hinc
              · exact (of_decide_eq_true hk_ne_neg) heq.symm
              · exact hnl hinc
            · obtain ⟨_, _, hacc⟩ := hi
              refine ⟨j, List.mem_filterMap.mpr ⟨idx, hidx, by rw [hm]; rfl⟩, ?_⟩
              rw [hacc]
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
              refine ⟨⟨fun x hxf => ?_, List.mem_filter.mpr ⟨hprem.1.2, decide_eq_true hk_ne_l⟩⟩,
                fun x hxf => ?_⟩
              · obtain ⟨hxp, hxne⟩ := List.mem_filter.mp hxf
                rcases hprem.1.1 x hxp with rfl | hxc
                · exact Or.inl rfl
                · exact Or.inr (List.mem_filter.mpr ⟨hxc, hxne⟩)
              · obtain ⟨hxc, hxne⟩ := List.mem_filter.mp hxf
                exact List.mem_filter.mpr ⟨hprem.2 x hxc, hxne⟩

private theorem restrictLKStepsAux_valid {n : Nat} {cnf : CNF n} (l : Lit n) :
    ∀ (ss : List (LKMinusCNFStep n)) (origPrev : List (Clause n))
      (mapped : List (Option Nat)) (acc : List (LKMinusCNFStep n)),
      RestrictLKInv l origPrev mapped acc →
      lkMinusStepsValid (restrictedCNF cnf l) [] acc = true →
      lkMinusStepsValid cnf origPrev ss = true →
      lkMinusStepsValid (restrictedCNF cnf l) [] (restrictLKStepsAux l origPrev mapped acc ss) = true := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ hacc _; exact hacc
  | cons s ss ih =>
      intro origPrev mapped acc hinv hacc hss
      simp only [lkMinusStepsValid, Bool.and_eq_true] at hss
      dsimp only [restrictLKStepsAux]
      split_ifs with hmem
      · refine ih (origPrev ++ [s.clause]) (mapped ++ [none]) acc ?_ hacc hss.2
        refine ⟨by simp [hinv.1], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · rw [List.getElem?_append_left (by rw [hinv.1]; exact hlt), List.getElem_append_left hlt]
          exact hinv.2 i hlt
        · subst heq
          rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self,
            List.getElem?_cons_zero]
          simpa using hmem
      · let newStep := restrictLKStepEmit l origPrev mapped s
        have hstep_v := restrictLKStepEmit_valid hinv hss.1 hmem
        have hacc' : lkMinusStepsValid (restrictedCNF cnf l) [] (acc ++ [newStep]) = true := by
          rw [lkMinusStepsValid_append, List.nil_append, Bool.and_eq_true]
          exact ⟨hacc, by dsimp only [lkMinusStepsValid]; rw [hstep_v]; rfl⟩
        refine ih (origPrev ++ [s.clause]) (mapped ++ [some acc.length]) (acc ++ [newStep])
          ?_ hacc' hss.2
        refine ⟨by simp [hinv.1], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · rw [List.getElem?_append_left (by rw [hinv.1]; exact hlt), List.getElem_append_left hlt]
          have hi0 := hinv.2 i hlt
          rcases hm0 : mapped[i]? with _ | o
          · rw [hm0] at hi0; cases hi0
          · rw [hm0] at hi0
            rcases o with _ | j
            · exact hi0
            · obtain ⟨hj, hnl, heq_c⟩ := hi0
              dsimp only at heq_c ⊢
              refine ⟨by simp; omega, hnl, ?_⟩
              rw [List.map_append, List.getElem?_append_left (by simp; exact hj)]
              exact heq_c
        · subst heq
          rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self,
            List.getElem?_cons_zero]
          refine ⟨by simp, by simpa using hmem, ?_⟩
          rw [List.map_append, List.map_singleton,
            List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
          simp [newStep, restrictLKStepEmit_clause l origPrev mapped s hmem]

/-- Restrict a valid `LKMinusCNFProof cnf` under `l = true` into `LKMinusCNFProof (restrictedCNF cnf l)`. -/
def restrictLKProof {n : Nat} {cnf : CNF n} (l : Lit n) (π : LKMinusCNFProof cnf) :
    LKMinusCNFProof (restrictedCNF cnf l) where
  steps := restrictLKSteps l π.steps
  valid := restrictLKStepsAux_valid l π.steps [] [] []
    ⟨rfl, fun _ hi => by cases hi⟩ rfl π.valid
  nonempty := by
    intro hemp
    have hmap := congrArg (List.map LKMinusCNFStep.clause) hemp
    rw [restrictLKSteps_clauses, List.map_nil] at hmap
    have hlast : π.steps.getLast π.nonempty ∈
        π.steps.filter (fun s => decide (negLit l ∉ s.clause)) :=
      List.mem_filter.mpr ⟨List.getLast_mem π.nonempty,
        decide_eq_true (by rw [π.last_nil]; exact fun h => by cases h)⟩
    have hne : ((π.steps.filter (fun s => decide (negLit l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ l)))) ≠ [] := by
      intro hz
      have hm : (π.steps.getLast π.nonempty).clause.filter (fun x => decide (x ≠ l)) ∈
          (π.steps.filter (fun s => decide (negLit l ∉ s.clause))).map
            (fun s => s.clause.filter (fun x => decide (x ≠ l))) :=
        List.mem_map.mpr ⟨π.steps.getLast π.nonempty, hlast, rfl⟩
      rw [hz] at hm; cases hm
    exact hne hmap
  last_nil := by
    have hcl := restrictLKSteps_clauses l π.steps
    have hlast_mem : π.steps.getLast π.nonempty ∈
        π.steps.filter (fun s => decide (negLit l ∉ s.clause)) :=
      List.mem_filter.mpr ⟨List.getLast_mem π.nonempty,
        decide_eq_true (by rw [π.last_nil]; exact fun h => by cases h)⟩
    have hf_ne : π.steps.filter (fun s => decide (negLit l ∉ s.clause)) ≠ [] :=
      List.ne_nil_of_mem hlast_mem
    have h_eq : ∀ (xs : List (LKMinusCNFStep n)) (p : LKMinusCNFStep n → Bool) (hne : xs ≠ [])
        (_hp : p (xs.getLast hne) = true) (hf : xs.filter p ≠ []),
        (xs.filter p).getLast hf = xs.getLast hne := by
      intro xs p
      induction xs with
      | nil => intro hne _ _; exact False.elim (hne rfl)
      | cons y ys ih =>
          intro hne hp hf
          cases ys with
          | nil =>
              have hpy : p y = true := hp
              have hfilt : [y].filter p = [y] := by
                simp only [List.filter_cons, List.filter_nil, hpy, ↓reduceIte]
              have hf1 : [y] ≠ [] := List.cons_ne_nil _ _
              calc ([y].filter p).getLast hf = [y].getLast hf1 := by congr 1
                _ = y := rfl
          | cons z zs =>
              have hne' : z :: zs ≠ [] := List.cons_ne_nil _ _
              have hp' : p ((z :: zs).getLast hne') = true := by
                rwa [← List.getLast_cons hne']
              by_cases hz : (z :: zs).filter p = []
              · exfalso
                have hin : (z :: zs).getLast hne' ∈ (z :: zs).filter p :=
                  List.mem_filter.mpr ⟨List.getLast_mem hne', hp'⟩
                rw [hz] at hin; cases hin
              · have hrec := ih hne' hp' hz
                rw [List.getLast_cons hne', ← hrec]
                have hcast : ∀ {a b : List (LKMinusCNFStep n)} (ha : a ≠ []) (hb : b ≠ []),
                    a = b → a.getLast ha = b.getLast hb := fun _ _ h => by subst h; rfl
                by_cases hpy : p y = true
                · have hfilt : (y :: z :: zs).filter p = y :: (z :: zs).filter p := by
                    simp [List.filter_cons, hpy]
                  rw [hcast hf (List.cons_ne_nil _ _) hfilt, List.getLast_cons hz]
                · have hny : p y = false := Bool.eq_false_iff.mpr hpy
                  have hfilt : (y :: z :: zs).filter p = (z :: zs).filter p := by
                    simp [List.filter_cons, hny]
                  exact hcast hf hz hfilt
    have hf_last := h_eq π.steps (fun s => decide (negLit l ∉ s.clause)) π.nonempty
      (decide_eq_true (by rw [π.last_nil]; exact fun h => by cases h)) hf_ne
    have hmap_ne : (restrictLKSteps l π.steps).map LKMinusCNFStep.clause ≠ [] := by
      intro hm
      rw [hcl] at hm
      have : ((π.steps.filter (fun s => decide (negLit l ∉ s.clause))).map
          (fun s => s.clause.filter (fun x => decide (x ≠ l)))).length = 0 := by rw [hm]; rfl
      simp only [List.length_map] at this
      exact hf_ne (List.eq_nil_of_length_eq_zero this)
    have hlast_map : ((restrictLKSteps l π.steps).map LKMinusCNFStep.clause).getLast hmap_ne =
        ((restrictLKSteps l π.steps).getLast _).clause :=
      List.getLast_map hmap_ne
    rw [← hlast_map]
    have hcl_last : ∀ {xs ys : List (Clause n)} (hxs : xs ≠ []) (hys : ys ≠ []),
        xs = ys → xs.getLast hxs = ys.getLast hys := fun _ _ h => by subst h; rfl
    have hf_map_ne : ((π.steps.filter (fun s => decide (negLit l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ l)))) ≠ [] := fun hz =>
      hmap_ne (hcl.trans hz)
    have h_res := hcl_last hmap_ne hf_map_ne hcl
    rw [h_res, List.getLast_map hf_map_ne, hf_last, π.last_nil]
    rfl

private theorem nonRedundant_prem_width_lt {n W : Nat} {cnf : CNF n}
    {steps : List (LKMinusCNFStep n)}
    (hv : lkMinusStepsValid cnf [] steps = true)
    (hnr : LKMinusStepsNonRedundant steps)
    (hW : lkMinusStepsWidth steps ≤ W)
    {k : Nat} (hk : k < steps.length)
    {cOrig c : Clause n} {prems : List Nat}
    (hstep : steps[k]'hk = .clauseDisj cOrig prems c)
    (hcne : cOrig ≠ []) :
    clauseWidth c + 1 ≤ W := by
  have hval := lkMinusValid_idx_lt_m3 hv hk
  rw [hstep] at hval
  dsimp only [LKMinusCNFStep.isValid] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hval
  obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil cOrig hcne
  have hnr_s := hnr (steps[k]'hk) (List.getElem_mem hk)
  rw [hstep] at hnr_s
  have hl₀_nin : l₀ ∉ c := hnr_s l₀ hl₀
  obtain ⟨idx, _, hprem⟩ := hval.2 l₀ hl₀
  let prev := (steps.take k).map LKMinusCNFStep.clause
  rcases hget : prev[idx]? with _ | p
  · rw [hget] at hprem; cases hprem
  · rw [hget] at hprem
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hprem
    have hlt_prev : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
    have hp_eq : prev[idx]'hlt_prev = p := (List.getElem?_eq_some_iff.mp hget).2
    have hmin_lt : idx < min k steps.length := by
      simpa [prev, List.length_map, List.length_take] using hlt_prev
    have hik : idx < k := lt_of_lt_of_le hmin_lt (Nat.min_le_left _ _)
    have his : idx < steps.length := lt_of_lt_of_le hmin_lt (Nat.min_le_right _ _)
    have hcl_p : (steps[idx]'his).clause = p := by
      have hm : prev[idx]'hlt_prev = (steps[idx]'his).clause := by
        dsimp only [prev]; simp [List.getElem_map, List.getElem_take]
      exact hm.symm.trans hp_eq
    have hpW : clauseWidth p ≤ W := by
      rw [← hcl_p]
      exact le_trans (clauseWidth_le_lkMinusStepsWidth (List.getElem_mem his)) hW
    have hl₀_nin_d : l₀ ∉ dedupLits c := fun h => hl₀_nin (mem_dedupLits.mp h)
    have hnd : (l₀ :: dedupLits c).Nodup := List.nodup_cons.mpr ⟨hl₀_nin_d, nodup_dedupLits c⟩
    have hsub : ∀ x ∈ l₀ :: dedupLits c, x ∈ dedupLits p := fun x hx =>
      mem_dedupLits.mpr ((List.mem_cons.mp hx).elim
        (fun h => h ▸ hprem.1.2)
        (fun h => hprem.2 x (mem_dedupLits.mp h)))
    have hlen := PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
    dsimp only [clauseWidth] at hpW ⊢
    rw [List.length_cons] at hlen
    omega

private theorem liftLKMinusStep_aux {n : Nat} (cnf : CNF n) (l : Lit n)
    (hnil_r : [] ∉ restrictedCNF cnf l)
    (steps : List (LKMinusCNFStep n)) (hv : lkMinusStepsValid (restrictedCNF cnf l) [] steps = true)
    (hnr : LKMinusStepsNonRedundant steps) (W : Nat)
    (hW : lkMinusStepsWidth steps ≤ W) (h2W : 2 ≤ W) :
    ∀ (k : Nat) (hk : k < steps.length),
      ∃ t : LKMinusTree cnf ((steps[k]'hk).clause ++ [l]), t.width ≤ W + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hkW : clauseWidth (steps[k]'hk).clause ≤ W :=
        le_trans (clauseWidth_le_lkMinusStepsWidth (List.getElem_mem hk)) hW
      have hkW_add : clauseWidth ((steps[k]'hk).clause ++ [l]) ≤ W + 1 := by
        have h := clauseWidth_append_le (steps[k]'hk).clause [l]
        rw [clauseWidth_singleton] at h; omega
      have hval := lkMinusValid_idx_lt_m3 hv hk
      cases hs : steps[k]'hk with
      | axiomTaut v =>
          rw [hs] at hkW_add
          have haw : clauseWidth [⟨v, true⟩, ⟨v, false⟩] ≤ 2 :=
            le_trans (clauseWidth_le_length _) (le_refl 2)
          exact ⟨.weaken [⟨v, true⟩, ⟨v, false⟩] ([⟨v, true⟩, ⟨v, false⟩] ++ [l])
            (fun _ hx => List.mem_append_left _ hx) (.axiomTaut v),
            by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hkW_add, by omega⟩⟩
      | weaken idx S =>
          rw [hs] at hval hkW_add
          dsimp only [LKMinusCNFStep.isValid] at hval
          let prev := (steps.take k).map LKMinusCNFStep.clause
          rcases hget : prev[idx]? with _ | S₀
          · rw [hget] at hval; cases hval
          · rw [hget] at hval
            have hlt_prev : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
            have hmin_lt : idx < min k steps.length := by
              simpa [prev, List.length_map, List.length_take] using hlt_prev
            have hik : idx < k := lt_of_lt_of_le hmin_lt (Nat.min_le_left _ _)
            have his : idx < steps.length := lt_of_lt_of_le hmin_lt (Nat.min_le_right _ _)
            have heq : (steps[idx]'his).clause = S₀ := by
              have hm : prev[idx]'hlt_prev = (steps[idx]'his).clause := by
                dsimp only [prev]; simp [List.getElem_map, List.getElem_take]
              exact hm.symm.trans (List.getElem?_eq_some_iff.mp hget).2
            obtain ⟨t₀, ht₀⟩ := ih idx hik his
            have hsub0 : ∀ x ∈ (steps[idx]'his).clause ++ [l], x ∈ S ++ [l] := fun x hx => by
              rw [heq] at hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_left _ (of_decide_eq_true (List.all_eq_true.mp hval x h1))
              · exact List.mem_append_right _ h2
            exact ⟨.weaken _ (S ++ [l]) hsub0 t₀,
              by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hkW_add, ht₀⟩⟩
      | clauseDisj c' prems S =>
          rw [hs] at hval hkW_add
          dsimp only [LKMinusCNFStep.isValid] at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hval
          have hc'_ne : c' ≠ [] := fun he => hnil_r (he ▸ hval.1)
          have hSW : clauseWidth S + 1 ≤ W := nonRedundant_prem_width_lt hv hnr hW hk hs hc'_ne
          obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hval.1
          let c := findOrigin cnf l c'
          have hprems : ∀ x ∈ c, ∃ t : LKMinusTree cnf (x :: (S ++ [l])), t.width ≤ W + 1 := by
            intro x hx
            by_cases hx_neg : x = negLit l
            · have hsub_ax : ∀ y ∈ [⟨l.var, true⟩, ⟨l.var, false⟩], y ∈ x :: (S ++ [l]) := by
                intro y hy
                have hy' : y = ⟨l.var, true⟩ ∨ y = ⟨l.var, false⟩ := by
                  simpa [List.mem_cons, List.mem_singleton] using hy
                rcases hy' with rfl | rfl
                · by_cases hls : l.sign = true
                  · have hyl : (⟨l.var, true⟩ : Lit n) = l := by
                      rcases l with ⟨lv, sl⟩; dsimp only at hls; subst hls; rfl
                    rw [hyl]
                    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
                  · have hyl : (⟨l.var, true⟩ : Lit n) = negLit l := by
                      rcases l with ⟨lv, (_ | _)⟩ <;> simp_all [negLit]
                    exact List.mem_cons.mpr (Or.inl (hyl.trans hx_neg.symm))
                · by_cases hls : l.sign = false
                  · have hyl : (⟨l.var, false⟩ : Lit n) = l := by
                      rcases l with ⟨lv, sl⟩; dsimp only at hls; subst hls; rfl
                    rw [hyl]
                    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
                  · have hyl : (⟨l.var, false⟩ : Lit n) = negLit l := by
                      rcases l with ⟨lv, (_ | _)⟩ <;> simp_all [negLit]
                    exact List.mem_cons.mpr (Or.inl (hyl.trans hx_neg.symm))
              have hwx : clauseWidth (x :: (S ++ [l])) ≤ W + 1 := by
                have h1 := clauseWidth_append_le [x] (S ++ [l])
                have h2 := clauseWidth_append_le S [l]
                rw [clauseWidth_singleton] at h1 h2
                have hcons : x :: (S ++ [l]) = [x] ++ (S ++ [l]) := rfl
                rw [hcons]; omega
              have haw : clauseWidth [⟨l.var, true⟩, ⟨l.var, false⟩] ≤ 2 :=
                le_trans (clauseWidth_le_length _) (le_refl 2)
              exact ⟨.weaken _ (x :: (S ++ [l])) hsub_ax (.axiomTaut l.var),
                by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hwx, by omega⟩⟩
            · have hxc' : x ∈ c' := hc_filt ▸ List.mem_filter.mpr ⟨hx, decide_eq_true hx_neg⟩
              obtain ⟨idx, _, hprem⟩ := hval.2 x hxc'
              let prev := (steps.take k).map LKMinusCNFStep.clause
              rcases hget : prev[idx]? with _ | p
              · rw [hget] at hprem; cases hprem
              · rw [hget] at hprem
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
                  at hprem
                have hlt_prev : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
                have hmin_lt : idx < min k steps.length := by
                  simpa [prev, List.length_map, List.length_take] using hlt_prev
                have hik : idx < k := lt_of_lt_of_le hmin_lt (Nat.min_le_left _ _)
                have his : idx < steps.length := lt_of_lt_of_le hmin_lt (Nat.min_le_right _ _)
                have heq : (steps[idx]'his).clause = p := by
                  have hm : prev[idx]'hlt_prev = (steps[idx]'his).clause := by
                    dsimp only [prev]; simp [List.getElem_map, List.getElem_take]
                  exact hm.symm.trans (List.getElem?_eq_some_iff.mp hget).2
                obtain ⟨tp, htp⟩ := ih idx hik his
                have hsubp : ∀ y ∈ (steps[idx]'his).clause ++ [l], y ∈ x :: (S ++ [l]) := fun y hy => by
                  rw [heq] at hy
                  rcases List.mem_append.mp hy with h1 | h2
                  · rcases hprem.1.1 y h1 with rfl | hyS
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hyS)
                  · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)
                have hwx : clauseWidth (x :: (S ++ [l])) ≤ W + 1 := by
                  have h1 := clauseWidth_append_le [x] (S ++ [l])
                  have h2 := clauseWidth_append_le S [l]
                  rw [clauseWidth_singleton] at h1 h2
                  have hcons : x :: (S ++ [l]) = [x] ++ (S ++ [l]) := rfl
                  rw [hcons]; omega
                exact ⟨.weaken _ (x :: (S ++ [l])) hsubp tp,
                  by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hwx, htp⟩⟩
          classical
          let t := LKMinusTree.clauseDisj c (S ++ [l]) hc_mem fun x hx => Classical.choose (hprems x hx)
          refine ⟨t, ?_⟩
          dsimp only [t, LKMinusTree.width]
          have hc_le : clauseWidth (S ++ [l]) ≤ W + 1 := by
            have h2 := clauseWidth_append_le S [l]
            rw [clauseWidth_singleton] at h2; omega
          have had : (c.attach.foldl (fun m ⟨x, hx⟩ => max m (Classical.choose (hprems x hx)).width)
              (clauseWidth (S ++ [l]))) ≤ W + 1 := by
            suffices hsuf : ∀ (xs : List { x : Lit n // x ∈ c }) (init : Nat),
                init ≤ W + 1 → (∀ p ∈ xs, (Classical.choose (hprems p.1 p.2)).width ≤ W + 1) →
                xs.foldl (fun m p => max m (Classical.choose (hprems p.1 p.2)).width) init ≤ W + 1 from
              hsuf c.attach _ hc_le fun ⟨x, hx⟩ _ => Classical.choose_spec (hprems x hx)
            intro xs
            induction xs with
            | nil => intro init hi _; exact hi
            | cons p ps ih_xs =>
                intro init hi hall
                exact ih_xs _ (Nat.max_le.mpr ⟨hi, hall p List.mem_cons_self⟩)
                  fun q hq => hall q (List.mem_cons_of_mem _ hq)
          exact had

/-- **`[PM23-E6]` Polarity-Repaired `LK⁻` Lifting:** Any `LKMinusCNFProof (restrictedCNF cnf l)`
lifts to an `LKMinusTree cnf [l]` of width at most `max 2 (π.width + 1)` (requiring zero `cnfWidth`
overhead thanks to `π.toNonRedundant`). -/
theorem liftLKMinusTree {n : Nat} (cnf : CNF n) (l : Lit n)
    (π : LKMinusCNFProof (restrictedCNF cnf l)) :
    ∃ t : LKMinusTree cnf [l], t.width ≤ max 2 (π.width + 1) := by
  by_cases hnil_r : [] ∈ restrictedCNF cnf l
  · obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hnil_r
    let c := findOrigin cnf l []
    have hall : ∀ x ∈ c, x = negLit l := fun x hx => by
      by_contra hne
      have hin : x ∈ c.filter (fun y => decide (y ≠ negLit l)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true hne⟩
      rw [hc_filt] at hin; cases hin
    have hprems : ∀ x ∈ c, ∃ t : LKMinusTree cnf (x :: [l]), t.width ≤ 2 := fun x hx => by
      have hx_eq := hall x hx
      have hsub : ∀ y ∈ [⟨l.var, true⟩, ⟨l.var, false⟩], y ∈ x :: [l] := by
        intro y hy
        have hy' : y = ⟨l.var, true⟩ ∨ y = ⟨l.var, false⟩ := by
          simpa [List.mem_cons, List.mem_singleton] using hy
        rcases hy' with rfl | rfl
        · by_cases hls : l.sign = true
          · have hyl : (⟨l.var, true⟩ : Lit n) = l := by
              rcases l with ⟨lv, sl⟩; dsimp only at hls; subst hls; rfl
            rw [hyl]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · have hyl : (⟨l.var, true⟩ : Lit n) = negLit l := by
              rcases l with ⟨lv, (_ | _)⟩ <;> simp_all [negLit]
            exact List.mem_cons.mpr (Or.inl (hyl.trans hx_eq.symm))
        · by_cases hls : l.sign = false
          · have hyl : (⟨l.var, false⟩ : Lit n) = l := by
              rcases l with ⟨lv, sl⟩; dsimp only at hls; subst hls; rfl
            rw [hyl]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · have hyl : (⟨l.var, false⟩ : Lit n) = negLit l := by
              rcases l with ⟨lv, (_ | _)⟩ <;> simp_all [negLit]
            exact List.mem_cons.mpr (Or.inl (hyl.trans hx_eq.symm))
      have hw : clauseWidth (x :: [l]) ≤ 2 := le_trans (clauseWidth_le_length _) (by simp)
      have haw : clauseWidth [⟨l.var, true⟩, ⟨l.var, false⟩] ≤ 2 :=
        le_trans (clauseWidth_le_length _) (by simp)
      exact ⟨.weaken _ (x :: [l]) hsub (.axiomTaut l.var),
        by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hw, haw⟩⟩
    classical
    let t := LKMinusTree.clauseDisj c [l] hc_mem fun x hx => Classical.choose (hprems x hx)
    refine ⟨t, le_trans ?_ (Nat.le_max_left _ _)⟩
    dsimp only [t, LKMinusTree.width]
    suffices hsuf : ∀ (xs : List { x : Lit n // x ∈ c }) (init : Nat),
        init ≤ 2 → (∀ p ∈ xs, (Classical.choose (hprems p.1 p.2)).width ≤ 2) →
        xs.foldl (fun m p => max m (Classical.choose (hprems p.1 p.2)).width) init ≤ 2 from
      hsuf c.attach _ (le_trans (clauseWidth_singleton l).le (Nat.le_succ 1))
        fun ⟨x, hx⟩ _ => Classical.choose_spec (hprems x hx)
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons p ps ih_xs =>
        intro init hi hall_xs
        exact ih_xs _ (Nat.max_le.mpr ⟨hi, hall_xs p List.mem_cons_self⟩)
          fun q hq => hall_xs q (List.mem_cons_of_mem _ hq)
  · obtain ⟨π', hnr', _, hwid'⟩ := π.toNonRedundant
    have h2W : 2 ≤ π'.width := π'.two_le_width_of_nil_not_mem hnil_r
    have hpos : 0 < π'.steps.length := List.length_pos_of_ne_nil π'.nonempty
    have hk : π'.steps.length - 1 < π'.steps.length := Nat.sub_lt hpos (Nat.succ_pos 0)
    have hlast : (π'.steps[π'.steps.length - 1]'hk).clause = [] := by
      simpa [List.getLast_eq_getElem] using π'.last_nil
    obtain ⟨t₀, ht₀⟩ := liftLKMinusStep_aux cnf l hnil_r π'.steps π'.valid hnr' π'.width
      (le_refl _) h2W (π'.steps.length - 1) hk
    let t : LKMinusTree cnf ([] ++ [l]) := lkMinusTreeCast (congrArg (· ++ [l]) hlast) t₀
    have htw : t.width = t₀.width := lkMinusTreeCast_width _ t₀
    refine ⟨t, ?_⟩
    rw [htw]; refine le_trans ht₀ ?_
    rw [hwid']; exact Nat.le_max_right 2 (π.width + 1)

private theorem plugLKMinusStep_aux {n : Nat} (cnf : CNF n) (l : Lit n)
    (t₀ : LKMinusTree cnf [l]) (hnil_r : [] ∉ restrictedCNF cnf (negLit l))
    (steps : List (LKMinusCNFStep n))
    (hv : lkMinusStepsValid (restrictedCNF cnf (negLit l)) [] steps = true)
    (hnr : LKMinusStepsNonRedundant steps) (W : Nat)
    (hW : lkMinusStepsWidth steps ≤ W) (hWt : t₀.width ≤ W) :
    ∀ (k : Nat) (hk : k < steps.length),
      ∃ t : LKMinusTree cnf (steps[k]'hk).clause, t.width ≤ W := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hkW : clauseWidth (steps[k]'hk).clause ≤ W :=
        le_trans (clauseWidth_le_lkMinusStepsWidth (List.getElem_mem hk)) hW
      have hval := lkMinusValid_idx_lt_m3 hv hk
      cases hs : steps[k]'hk with
      | axiomTaut v =>
          rw [hs] at hkW
          exact ⟨.axiomTaut v, by dsimp only [LKMinusTree.width]; exact hkW⟩
      | weaken idx S =>
          rw [hs] at hval hkW
          dsimp only [LKMinusCNFStep.isValid] at hval
          let prev := (steps.take k).map LKMinusCNFStep.clause
          rcases hget : prev[idx]? with _ | S₀
          · rw [hget] at hval; cases hval
          · rw [hget] at hval
            have hlt_prev : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
            have hmin_lt : idx < min k steps.length := by
              simpa [prev, List.length_map, List.length_take] using hlt_prev
            have hik : idx < k := lt_of_lt_of_le hmin_lt (Nat.min_le_left _ _)
            have his : idx < steps.length := lt_of_lt_of_le hmin_lt (Nat.min_le_right _ _)
            have heq : (steps[idx]'his).clause = S₀ := by
              have hm : prev[idx]'hlt_prev = (steps[idx]'his).clause := by
                dsimp only [prev]; simp [List.getElem_map, List.getElem_take]
              exact hm.symm.trans (List.getElem?_eq_some_iff.mp hget).2
            obtain ⟨t_idx, ht_idx⟩ := ih idx hik his
            have hsub0 : ∀ x ∈ (steps[idx]'his).clause, x ∈ S := fun x hx =>
              of_decide_eq_true (List.all_eq_true.mp hval x (heq ▸ hx))
            exact ⟨.weaken _ S hsub0 t_idx,
              by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hkW, ht_idx⟩⟩
      | clauseDisj c' prems S =>
          rw [hs] at hval hkW
          dsimp only [LKMinusCNFStep.isValid] at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hval
          have hc'_ne : c' ≠ [] := fun he => hnil_r (he ▸ hval.1)
          have hSW : clauseWidth S + 1 ≤ lkMinusStepsWidth steps :=
            nonRedundant_prem_width_lt hv hnr (le_refl _) hk hs hc'_ne
          obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hval.1
          rw [negLit_negLit] at hc_filt
          let c := findOrigin cnf (negLit l) c'
          have hprems : ∀ x ∈ c, ∃ t : LKMinusTree cnf (x :: S), t.width ≤ W := by
            intro x hx
            by_cases hxl : x = l
            · have hsub0 : ∀ y ∈ [l], y ∈ x :: S := fun y hy => by
                rw [List.mem_singleton.mp hy, hxl]; exact List.mem_cons_self
              have hwx : clauseWidth (x :: S) ≤ W := by
                have h1 := clauseWidth_append_le [x] S
                rw [clauseWidth_singleton] at h1
                have hcons : x :: S = [x] ++ S := rfl
                rw [hcons]; omega
              exact ⟨.weaken [l] (x :: S) hsub0 t₀,
                by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hwx, hWt⟩⟩
            · have hxc' : x ∈ c' := hc_filt ▸ List.mem_filter.mpr ⟨hx, decide_eq_true hxl⟩
              obtain ⟨idx, _, hprem⟩ := hval.2 x hxc'
              let prev := (steps.take k).map LKMinusCNFStep.clause
              rcases hget : prev[idx]? with _ | p
              · rw [hget] at hprem; cases hprem
              · rw [hget] at hprem
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
                  at hprem
                have hlt_prev : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
                have hmin_lt : idx < min k steps.length := by
                  simpa [prev, List.length_map, List.length_take] using hlt_prev
                have hik : idx < k := lt_of_lt_of_le hmin_lt (Nat.min_le_left _ _)
                have his : idx < steps.length := lt_of_lt_of_le hmin_lt (Nat.min_le_right _ _)
                have heq : (steps[idx]'his).clause = p := by
                  have hm : prev[idx]'hlt_prev = (steps[idx]'his).clause := by
                    dsimp only [prev]; simp [List.getElem_map, List.getElem_take]
                  exact hm.symm.trans (List.getElem?_eq_some_iff.mp hget).2
                obtain ⟨tp, htp⟩ := ih idx hik his
                have hsubp : ∀ y ∈ (steps[idx]'his).clause, y ∈ x :: S := fun y hy => by
                  rw [heq] at hy
                  rcases hprem.1.1 y hy with rfl | hyS
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ hyS
                have hwx : clauseWidth (x :: S) ≤ W := by
                  have h1 := clauseWidth_append_le [x] S
                  rw [clauseWidth_singleton] at h1
                  have hcons : x :: S = [x] ++ S := rfl
                  rw [hcons]; omega
                exact ⟨.weaken _ (x :: S) hsubp tp,
                  by dsimp only [LKMinusTree.width]; exact Nat.max_le.mpr ⟨hwx, htp⟩⟩
          classical
          let t := LKMinusTree.clauseDisj c S hc_mem fun x hx => Classical.choose (hprems x hx)
          refine ⟨t, ?_⟩
          dsimp only [t, LKMinusTree.width]
          suffices hsuf : ∀ (xs : List { x : Lit n // x ∈ c }) (init : Nat),
              init ≤ W → (∀ p ∈ xs, (Classical.choose (hprems p.1 p.2)).width ≤ W) →
              xs.foldl (fun m p => max m (Classical.choose (hprems p.1 p.2)).width) init ≤ W from
            hsuf c.attach _ hkW fun ⟨x, hx⟩ _ => Classical.choose_spec (hprems x hx)
          intro xs
          induction xs with
          | nil => intro init hi _; exact hi
          | cons p ps ih_xs =>
              intro init hi hall_xs
              exact ih_xs _ (Nat.max_le.mpr ⟨hi, hall_xs p List.mem_cons_self⟩)
                fun q hq => hall_xs q (List.mem_cons_of_mem _ hq)

/-- **`[PM23-E6]` Polarity-Repaired `LK⁻` Plugging:** Substituting `t₀ : LKMinusTree cnf [l]`
into a non-redundant `π : LKMinusCNFProof (restrictedCNF cnf (negLit l))` produces a tree-like
`LKMinusTree cnf []` of width at most `max t₀.width π.width` (zero `cnfWidth` overhead). -/
theorem plugLKMinusTree {n : Nat} (cnf : CNF n) (l : Lit n)
    (t₀ : LKMinusTree cnf [l]) (π : LKMinusCNFProof (restrictedCNF cnf (negLit l))) :
    ∃ t : LKMinusTree cnf [], t.width ≤ max t₀.width π.width := by
  by_cases hnil_r : [] ∈ restrictedCNF cnf (negLit l)
  · obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hnil_r
    rw [negLit_negLit] at hc_filt
    let c := findOrigin cnf (negLit l) []
    have hall : ∀ x ∈ c, x = l := fun x hx => by
      by_contra hne
      have hin : x ∈ c.filter (fun y => decide (y ≠ l)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true hne⟩
      rw [hc_filt] at hin; cases hin
    have hprems : ∀ x ∈ c, ∃ t : LKMinusTree cnf [x], t.width ≤ t₀.width := fun x hx =>
      ⟨.weaken [l] [x] (fun y hy => by rw [List.mem_singleton.mp hy, hall x hx]; exact List.mem_cons_self) t₀,
        by
          dsimp only [LKMinusTree.width]
          have hcw : clauseWidth [x] ≤ t₀.width := by
            rw [hall x hx]; exact t₀.clauseWidth_le_width
          exact Nat.max_le.mpr ⟨hcw, le_refl _⟩⟩
    classical
    let t := LKMinusTree.clauseDisj c [] hc_mem fun x hx => Classical.choose (hprems x hx)
    refine ⟨t, le_trans ?_ (Nat.le_max_left _ _)⟩
    dsimp only [t, LKMinusTree.width]
    suffices hsuf : ∀ (xs : List { x : Lit n // x ∈ c }) (init : Nat),
        init ≤ t₀.width → (∀ p ∈ xs, (Classical.choose (hprems p.1 p.2)).width ≤ t₀.width) →
        xs.foldl (fun m p => max m (Classical.choose (hprems p.1 p.2)).width) init ≤ t₀.width from
      hsuf c.attach _ (Nat.zero_le _) fun ⟨x, hx⟩ _ => Classical.choose_spec (hprems x hx)
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons p ps ih_xs =>
        intro init hi hall_xs
        exact ih_xs _ (Nat.max_le.mpr ⟨hi, hall_xs p List.mem_cons_self⟩)
          fun q hq => hall_xs q (List.mem_cons_of_mem _ hq)
  · obtain ⟨π', hnr', _, hwid'⟩ := π.toNonRedundant
    let W := max t₀.width π.width
    have hpos : 0 < π'.steps.length := List.length_pos_of_ne_nil π'.nonempty
    have hk : π'.steps.length - 1 < π'.steps.length := Nat.sub_lt hpos (Nat.succ_pos 0)
    have hlast : (π'.steps[π'.steps.length - 1]'hk).clause = [] := by
      simpa [List.getLast_eq_getElem] using π'.last_nil
    obtain ⟨t₁, ht₁⟩ := plugLKMinusStep_aux cnf l t₀ hnil_r π'.steps π'.valid hnr' W
      (by rw [show lkMinusStepsWidth π'.steps = π'.width from rfl, hwid']; exact Nat.le_max_right _ _)
      (Nat.le_max_left _ _) (π'.steps.length - 1) hk
    let t : LKMinusTree cnf [] := lkMinusTreeCast hlast t₁
    have htw : t.width = t₁.width := lkMinusTreeCast_width hlast t₁
    exact ⟨t, htw ▸ ht₁⟩

private theorem restrictTree_aux {n : Nat} {cnf : CNF n} (l : Lit n) (t : TreeResTree n)
    (ht : t.isValid cnf = true) (hnl : l ∉ t.rootClause) :
    (restrictTree l t).isValid (restrictedCNF cnf l) = true ∧
    (∀ x ∈ (restrictTree l t).rootClause, x ∈ t.rootClause.filter (fun y => decide (y ≠ negLit l))) ∧
    (restrictTree l t).leaves ≤ t.leaves := by
  induction t with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true ht
      exact ⟨decide_eq_true (mem_restrictedCNF_iff.mpr ⟨c, hc, hnl, rfl⟩), fun _ hx => hx, le_refl 1⟩
  | resolve v c tL tR ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := ht
      dsimp only [TreeResTree.rootClause] at hnl
      dsimp only [restrictTree, TreeResTree.leaves]
      by_cases hL : l ∈ tL.rootClause
      · simp only [hL, ↓reduceIte]
        have hlT : l = ⟨v, true⟩ := (hsubL l hL).elim id (fun hc => False.elim (hnl hc))
        have hnR : l ∉ tR.rootClause := fun hR => by
          rcases hsubR l hR with heq | hc
          · rw [hlT] at heq; cases heq
          · exact hnl hc
        obtain ⟨hvr, hsubr, hle⟩ := ihR hvR hnR
        refine ⟨hvr, fun x hx => ?_, le_trans hle (Nat.le_add_left _ _)⟩
        obtain ⟨hxR, hne⟩ := List.mem_filter.mp (hsubr x hx)
        rcases hsubR x hxR with rfl | hc
        · exact False.elim ((of_decide_eq_true hne) (by rw [hlT]; rfl))
        · exact List.mem_filter.mpr ⟨hc, hne⟩
      · simp only [hL, ↓reduceIte]
        by_cases hR : l ∈ tR.rootClause
        · simp only [hR, ↓reduceIte]
          have hlF : l = ⟨v, false⟩ := (hsubR l hR).elim id (fun hc => False.elim (hnl hc))
          obtain ⟨hvl, hsubl, hle⟩ := ihL hvL hL
          refine ⟨hvl, fun x hx => ?_, le_trans hle (Nat.le_add_right _ _)⟩
          obtain ⟨hxL, hne⟩ := List.mem_filter.mp (hsubl x hx)
          rcases hsubL x hxL with rfl | hc
          · exact False.elim ((of_decide_eq_true hne) (by rw [hlF]; rfl))
          · exact List.mem_filter.mpr ⟨hc, hne⟩
        · simp only [hR, ↓reduceIte]
          obtain ⟨hvl, hsubl, hleL⟩ := ihL hvL hL
          obtain ⟨hvr, hsubr, hleR⟩ := ihR hvR hR
          have htoC : ∀ {b : Bool} {s tOrig : TreeResTree n},
              (∀ x ∈ tOrig.rootClause, x = ⟨v, b⟩ ∨ x ∈ c) →
              (∀ x ∈ s.rootClause, x ∈ tOrig.rootClause.filter (fun y => decide (y ≠ negLit l))) →
              ∀ x ∈ s.rootClause, x = ⟨v, b⟩ ∨ x ∈ c.filter (fun y => decide (y ≠ negLit l)) := by
            intro b s tOrig hsub hsr x hx
            obtain ⟨hxO, hne⟩ := List.mem_filter.mp (hsr x hx)
            rcases hsub x hxO with rfl | hc
            · exact Or.inl rfl
            · exact Or.inr (List.mem_filter.mpr ⟨hc, hne⟩)
          by_cases hT : ⟨v, true⟩ ∈ (restrictTree l tL).rootClause
          · simp only [decide_eq_true hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hF : ⟨v, false⟩ ∈ (restrictTree l tR).rootClause
            · simp only [decide_eq_true hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hvl, hvr⟩, hT⟩, trivial⟩, htoC hsubL hsubl⟩, htoC hsubR hsubr⟩,
                fun _ hx => hx, Nat.add_le_add hleL hleR⟩
            · simp only [decide_eq_false hF, Bool.not_false, ↓reduceIte]
              refine ⟨hvr, fun x hx => ?_, le_trans hleR (Nat.le_add_left _ _)⟩
              rcases htoC hsubR hsubr x hx with rfl | hc
              · exact False.elim (hF hx)
              · exact hc
          · simp only [decide_eq_false hT, Bool.not_false, ↓reduceIte]
            refine ⟨hvl, fun x hx => ?_, le_trans hleL (Nat.le_add_right _ _)⟩
            rcases htoC hsubL hsubl x hx with rfl | hc
            · exact False.elim (hT hx)
            · exact hc

private theorem thm9_2_aux : ∀ (L b : Nat) {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
    t.tree.leaves ≤ L → t.tree.leaves < 2 ^ b →
    ∃ π : LKMinusCNFProof cnf, π.width ≤ b := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro b n cnf t hL hpow
      cases hb_eq : b with
      | zero =>
          have h1 := t.tree.one_le_leaves
          rw [hb_eq, Nat.pow_zero] at hpow
          exact False.elim (by omega)
      | succ b' =>
          cases ht_eq : t.tree with
          | leaf c =>
              have hnil : c = [] := by
                have hr := t.root_nil; rw [ht_eq] at hr; exact hr
              subst hnil
              have hc : [] ∈ cnf := by
                have hv := t.valid; rw [ht_eq] at hv; exact of_decide_eq_true hv
              obtain ⟨π, hw, _⟩ := LKMinusCNFProof.trivial_of_nil_mem hc
              exact ⟨π, by omega⟩
          | resolve v c tL tR =>
              have hcnil : c = [] := by
                have hr := t.root_nil; rw [ht_eq] at hr; exact hr
              subst hcnil
              have hval := t.valid
              rw [ht_eq] at hval
              simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hval
              obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hval
              have hl_sum : tL.leaves + tR.leaves ≤ L := by rw [ht_eq] at hL; exact hL
              have hl_lt : tL.leaves < L := by have := tR.one_le_leaves; omega
              have hr_lt : tR.leaves < L := by have := tL.one_le_leaves; omega
              cases hb' : b' with
              | zero =>
                  exfalso
                  have hp' := hpow; rw [hb_eq, hb', Nat.pow_one, ht_eq] at hp'
                  have := tL.one_le_leaves; have := tR.one_le_leaves
                  dsimp only [TreeResTree.leaves] at hp'; omega
              | succ b'' =>
                  have hsum_pow : tL.leaves + tR.leaves < 2 ^ b' + 2 ^ b' := by
                    have hp : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ]; omega
                    have htp : t.tree.leaves < 2 ^ (b' + 1) := hb_eq ▸ hpow
                    rw [ht_eq] at htp; rw [← hp]; exact htp
                  have stitch_side : ∀ (l : Lit n) (tA tB : TreeResTree n),
                      tA.isValid cnf = true → tB.isValid cnf = true →
                      tA.leaves < L → tB.leaves < L →
                      tA.leaves < 2 ^ b' → tB.leaves < 2 ^ (b' + 1) →
                      l ∉ tA.rootClause → negLit l ∉ tB.rootClause →
                      (∀ x ∈ tA.rootClause, x = negLit l) → (∀ x ∈ tB.rootClause, x = l) →
                      ∃ π : LKMinusCNFProof cnf, π.width ≤ b' + 1 := by
                    intro l tA tB hvA hvB hLA hLB hApow hBpow hnA hnB hsubA hsubB
                    obtain ⟨hvRA, hsubRA, hleA⟩ := restrictTree_aux l tA hvA hnA
                    have hrootA : (restrictTree l tA).rootClause = [] := by
                      cases hrc : (restrictTree l tA).rootClause with
                      | nil => rfl
                      | cons x _ =>
                          exfalso
                          have hm := List.mem_filter.mp (hsubRA x (hrc ▸ List.mem_cons_self))
                          exact (of_decide_eq_true hm.2) (hsubA x hm.1)
                    let pA : TreeResProof (restrictedCNF cnf l) := ⟨restrictTree l tA, hvRA, hrootA⟩
                    obtain ⟨πA, hwA⟩ := ih tA.leaves hLA b' pA hleA (Nat.lt_of_le_of_lt hleA hApow)
                    obtain ⟨tNeg, hwtNeg⟩ := liftLKMinusTree cnf l πA
                    have hwtNeg_le : tNeg.width ≤ b' + 1 := by
                      have hb1 : 1 ≤ b' := by rw [hb']; exact Nat.succ_le_succ (Nat.zero_le _)
                      refine le_trans hwtNeg (Nat.max_le.mpr ⟨by omega, Nat.add_le_add_right hwA 1⟩)
                    obtain ⟨hvRB, hsubRB, hleB⟩ := restrictTree_aux (negLit l) tB hvB hnB
                    have hrootB : (restrictTree (negLit l) tB).rootClause = [] := by
                      cases hrc : (restrictTree (negLit l) tB).rootClause with
                      | nil => rfl
                      | cons y _ =>
                          exfalso
                          have hm := List.mem_filter.mp (hsubRB y (hrc ▸ List.mem_cons_self))
                          rw [negLit_negLit] at hm
                          exact (of_decide_eq_true hm.2) (hsubB y hm.1)
                    let pB : TreeResProof (restrictedCNF cnf (negLit l)) :=
                      ⟨restrictTree (negLit l) tB, hvRB, hrootB⟩
                    obtain ⟨πB, hwB⟩ := ih tB.leaves hLB (b' + 1) pB hleB (Nat.lt_of_le_of_lt hleB hBpow)
                    obtain ⟨t_lk, hwt⟩ := plugLKMinusTree cnf l tNeg πB
                    exact ⟨t_lk.toLKMinusCNF.1, le_trans t_lk.toLKMinusCNF.2
                      (le_trans hwt (Nat.max_le.mpr ⟨hwtNeg_le, hwB⟩))⟩
                  have hsubL' : ∀ x ∈ tL.rootClause, x = ⟨v, true⟩ := fun x hx =>
                    (hsubL x hx).elim id (fun hc => by cases hc)
                  have hsubR' : ∀ x ∈ tR.rootClause, x = ⟨v, false⟩ := fun x hx =>
                    (hsubR x hx).elim id (fun hc => by cases hc)
                  have hnL : (⟨v, false⟩ : Lit n) ∉ tL.rootClause := fun h => by
                    have heq := hsubL' _ h; cases heq
                  have hnR : (⟨v, true⟩ : Lit n) ∉ tR.rootClause := fun h => by
                    have heq := hsubR' _ h; cases heq
                  have hL_pow2 : tL.leaves < 2 ^ (b' + 1) := by
                    have hp : t.tree.leaves < 2 ^ (b' + 1) := hb_eq ▸ hpow
                    rw [ht_eq, TreeResTree.leaves] at hp
                    have hR1 := tR.one_le_leaves; omega
                  have hR_pow2 : tR.leaves < 2 ^ (b' + 1) := by
                    have hp : t.tree.leaves < 2 ^ (b' + 1) := hb_eq ▸ hpow
                    rw [ht_eq, TreeResTree.leaves] at hp
                    have hL1 := tL.one_le_leaves; omega
                  by_cases hL_lt : tL.leaves < 2 ^ b'
                  · obtain ⟨π_res, hπ_res⟩ := stitch_side ⟨v, false⟩ tL tR hvL hvR hl_lt hr_lt hL_lt hR_pow2
                      hnL hnR hsubL' hsubR'
                    exact ⟨π_res, by omega⟩
                  · have hR_lt : tR.leaves < 2 ^ b' := by omega
                    obtain ⟨π_res, hπ_res⟩ := stitch_side ⟨v, true⟩ tR tL hvR hvL hr_lt hl_lt hR_lt hL_pow2
                      hnR hnL hsubR' hsubL'
                    exact ⟨π_res, by omega⟩

/-- **`Theorem 9.2` (Papamakarios §9, `W_{LK⁻}(F) ≤ log₂ S_T(F) + 1`):**
Every `TreeResProof cnf` yields a cut-free `LKMinusCNFProof cnf` of width at most
`Nat.log2 T.tree.size + 1` (with zero additive `cnfWidth` overhead). -/
theorem pm23_thm9_2_treeRes_size_bounds_lk_width {n : Nat} {cnf : CNF n} (T : TreeResProof cnf) :
    ∃ π : LKMinusCNFProof cnf, π.width ≤ Nat.log2 T.tree.size + 1 := by
  have hpos : 0 < T.tree.size :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans T.tree.one_le_leaves T.tree.leaves_le_size)
  have hpow : T.tree.leaves < 2 ^ (Nat.log2 T.tree.size + 1) :=
    lt_of_le_of_lt T.tree.leaves_le_size ((Nat.log2_lt (Nat.ne_of_gt hpos)).mp (Nat.lt_succ_self _))
  exact thm9_2_aux T.tree.leaves (Nat.log2 T.tree.size + 1) T (le_refl _) hpow

/-! ## Section 2: Zero-`ln` Rational `LK⁻` Ben-Sasson–Wigderson Trade-Off (`Theorem 9.3`) -/

private def fatStepsLK {n : Nat} (steps : List (LKMinusCNFStep n)) (d : Nat) :
    List (LKMinusCNFStep n) :=
  steps.filter fun s => decide (d < clauseWidth s.clause)

private def fatCountLK {n : Nat} (steps : List (LKMinusCNFStep n)) (d : Nat) : Nat :=
  (fatStepsLK steps d).length

private def litHitsLK {n : Nat} (steps : List (LKMinusCNFStep n)) (d : Nat) (l : Lit n) : Nat :=
  ((fatStepsLK steps d).filter fun s => decide (l ∈ s.clause)).length

private theorem fatCountLK_le_length {n : Nat} (steps : List (LKMinusCNFStep n)) (d : Nat) :
    fatCountLK steps d ≤ steps.length :=
  List.length_filter_le _ _

private theorem fatCountLK_eq_zero_imp_width_le {n : Nat} {steps : List (LKMinusCNFStep n)} {d : Nat}
    (hz : fatCountLK steps d = 0) : lkMinusStepsWidth steps ≤ d := by
  refine lkMinusStepsWidth_le_of_all fun s hs => ?_
  rcases Nat.lt_or_ge d (clauseWidth s.clause) with hgt | hle
  · exfalso
    have hf : s ∈ fatStepsLK steps d := List.mem_filter.mpr ⟨hs, decide_eq_true hgt⟩
    have hpos : 0 < fatCountLK steps d := List.length_pos_of_mem hf
    omega
  · exact hle

private theorem filter_length_add_not_lk {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hx : p x <;>
        simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem fatCountLK_restrict_negLit_le {n : Nat} (steps : List (LKMinusCNFStep n))
    (d : Nat) (l : Lit n) :
    fatCountLK (restrictLKSteps (negLit l) steps) d + litHitsLK steps d l ≤ fatCountLK steps d := by
  have hfat_res : fatCountLK (restrictLKSteps (negLit l) steps) d ≤
      ((fatStepsLK steps d).filter (fun s => decide (l ∉ s.clause))).length := by
    let cs := (restrictLKSteps (negLit l) steps).map LKMinusCNFStep.clause
    have h1 : fatCountLK (restrictLKSteps (negLit l) steps) d =
        (cs.filter (fun c => decide (d < clauseWidth c))).length := by
      dsimp only [fatCountLK, fatStepsLK, cs]
      induction (restrictLKSteps (negLit l) steps) with
      | nil => rfl
      | cons s ss ih =>
          simp only [List.map_cons, List.filter_cons]
          cases decide (d < clauseWidth s.clause) <;> simp [ih]
    have h2 : cs = (steps.filter (fun s => decide (l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ negLit l))) := by
      simpa [negLit_negLit] using restrictLKSteps_clauses (negLit l) steps
    rw [h1, h2]; clear h1 h2 cs
    induction steps with
    | nil => rfl
    | cons s ss ih =>
        dsimp only [fatStepsLK] at ih ⊢
        simp only [List.filter_cons]
        by_cases hnl : l ∉ s.clause <;> by_cases hfat : d < clauseWidth s.clause
        · simp only [decide_eq_true hnl, decide_eq_true hfat, ↓reduceIte, List.map_cons, List.filter_cons]
          cases decide (d < clauseWidth (s.clause.filter (fun x => decide (x ≠ negLit l))))
          · exact Nat.le_succ_of_le ih
          · exact Nat.succ_le_succ ih
        · have hnf' : ¬ (d < clauseWidth (s.clause.filter (fun x => decide (x ≠ negLit l)))) := by
            have := clauseWidth_filter_le s.clause (fun x => decide (x ≠ negLit l)); omega
          simp only [decide_eq_true hnl, decide_eq_false hfat, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.filter_cons, decide_eq_false hnf']
          exact ih
        · simp only [decide_eq_false hnl, decide_eq_true hfat, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons]
          exact ih
        · simp only [decide_eq_false hnl, decide_eq_false hfat, Bool.false_eq_true, ↓reduceIte]
          exact ih
  have hsum := filter_length_add_not_lk (fatStepsLK steps d) (fun s => decide (l ∈ s.clause))
  have hnot_eq : (fun s : LKMinusCNFStep n => decide (l ∉ s.clause)) =
      (fun s => !decide (l ∈ s.clause)) := funext fun _ => decide_not
  dsimp only [fatCountLK, litHitsLK] at hfat_res hsum ⊢
  rw [hnot_eq] at hfat_res; omega

private theorem fatCountLK_restrict_le_orig {n : Nat} (steps : List (LKMinusCNFStep n))
    (d : Nat) (l : Lit n) :
    fatCountLK (restrictLKSteps l steps) d ≤ fatCountLK steps d := by
  have h := fatCountLK_restrict_negLit_le steps d (negLit l)
  rw [negLit_negLit] at h; omega

private theorem list_sum_map_swap_lk {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    (ys.map fun y => (xs.filter fun x => p x y).length).sum =
      (xs.map fun x => (ys.filter fun y => p x y).length).sum := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp [ih]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hsplit : (ys.map fun y =>
          ((if p x y then x :: xs.filter (fun x' => p x' y)
            else xs.filter (fun x' => p x' y))).length).sum =
          (ys.filter fun y => p x y).length +
            (ys.map fun y => (xs.filter fun x' => p x' y).length).sum := by
        clear ih
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases p x y
            · simp only [Bool.false_eq_true, ↓reduceIte, ihy]; exact Nat.add_left_comm _ _ _
            · simp only [↓reduceIte, List.length_cons, ihy]; omega
      rw [hsplit, ih]

private theorem exists_max_in_list_lk {α : Type} (L : List α) (hne : L ≠ []) (f : α → Nat) :
    ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
      | cons y ys =>
          obtain ⟨z, hz_mem, hz_max⟩ := ih (List.cons_ne_nil _ _)
          by_cases hxz : f x ≤ f z
          · refine ⟨z, List.mem_cons_of_mem _ hz_mem, fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hxz
            · exact hz_max w hw'
          · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact le_refl _
            · exact le_trans (hz_max w hw') (Nat.le_of_not_ge hxz)

private theorem sum_map_le_mul_max_lk {α : Type} (L : List α) (f : α → Nat) (M : Nat)
    (hmax : ∀ y ∈ L, f y ≤ M) : (L.map f).sum ≤ L.length * M := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have h1 := hmax x List.mem_cons_self
      have h2 := ih (fun y hy => hmax y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem exists_heavy_lit_lk {n : Nat} {S : List (Fin n)} {steps : List (LKMinusCNFStep n)}
    {d : Nat} (hS_pos : 0 < S.length)
    (hVars : ∀ s ∈ steps, ∀ l ∈ s.clause, l.var ∈ S)
    (_hfat : 0 < fatCountLK steps d) :
    ∃ l ∈ allLits S, (d + 1) * fatCountLK steps d ≤ 2 * S.length * litHitsLK steps d l := by
  have hne : allLits S ≠ [] := by
    intro h; have hl := congrArg List.length h; rw [List.length_nil, allLits_length] at hl; omega
  have hcov : ∀ s ∈ fatStepsLK steps d,
      d + 1 ≤ ((allLits S).filter fun l => decide (l ∈ s.clause)).length := fun s hs => by
    have hs_in := (List.mem_filter.mp hs).1
    have hwd : d + 1 ≤ (dedupLits s.clause).length := of_decide_eq_true (List.mem_filter.mp hs).2
    have hsub : ∀ l ∈ dedupLits s.clause, l ∈ (allLits S).filter (fun l => decide (l ∈ s.clause)) :=
      fun l hl => by
        have hlc := mem_dedupLits.mp hl
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l.var, hVars s hs_in l hlc, ?_⟩,
          decide_eq_true hlc⟩
        rcases l with ⟨v, (_ | _)⟩
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    exact le_trans hwd (PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub)
  have hsum_rows : (d + 1) * fatCountLK steps d ≤
      ((fatStepsLK steps d).map fun s => ((allLits S).filter fun l => decide (l ∈ s.clause)).length).sum := by
    have hlist : ∀ (ls : List (LKMinusCNFStep n)),
        (∀ s ∈ ls, d + 1 ≤ ((allLits S).filter fun l => decide (l ∈ s.clause)).length) →
        (d + 1) * ls.length ≤
          (ls.map fun s => ((allLits S).filter fun l => decide (l ∈ s.clause)).length).sum := by
      intro ls hls
      induction ls with
      | nil => exact Nat.zero_le _
      | cons s ss ih =>
          have h1 := hls s List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]; omega
    exact hlist (fatStepsLK steps d) hcov
  rw [← list_sum_map_swap_lk] at hsum_rows
  obtain ⟨l, hl_mem, hl_max⟩ := exists_max_in_list_lk (allLits S) hne (litHitsLK steps d)
  have hge := le_trans hsum_rows (sum_map_le_mul_max_lk (allLits S) (litHitsLK steps d)
    (litHitsLK steps d l) hl_max)
  rw [allLits_length] at hge
  exact ⟨l, hl_mem, hge⟩

private theorem ratio_pow_le_lk {m n c b : Nat} (hm : m ≤ n) :
    (2 * m - c) ^ b * (2 * n) ^ b ≤ (2 * n - c) ^ b * (2 * m) ^ b := by
  have h1 : (2 * m - c) * (2 * n) ≤ (2 * n - c) * (2 * m) := by
    by_cases hc : c ≤ 2 * m
    · have hmn : 2 * m * c ≤ 2 * n * c := Nat.mul_le_mul_right c (by omega)
      have h1_eq : (2 * m - c) * (2 * n) + c * (2 * n) = 2 * m * (2 * n) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hc]
      have h2_eq : (2 * n - c) * (2 * m) + c * (2 * m) = 2 * n * (2 * m) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hmul_eq : 2 * m * (2 * n) = 2 * n * (2 * m) := Nat.mul_comm _ _
      have hc_le : c * (2 * m) ≤ c * (2 * n) := Nat.mul_le_mul_left c (by omega)
      omega
    · have hz : 2 * m - c = 0 := by omega
      rw [hz, Nat.zero_mul]; exact Nat.zero_le _
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h1 b

private theorem pow_add_ge_bernoulli_lk (x c t : Nat) (ht : 1 ≤ t) :
    x ^ t + t * c * x ^ (t - 1) ≤ (x + c) ^ t := by
  induction t with
  | zero => cases ht
  | succ t ih =>
      cases t with
      | zero => simp
      | succ t' =>
          have ih' := ih (Nat.succ_le_succ (Nat.zero_le _))
          have hm := Nat.mul_le_mul_left (x + c) ih'
          rw [← Nat.pow_succ', show t' + 1 - 1 = t' from rfl] at hm
          have h0 : x * x ^ (t' + 1) = x ^ (t' + 2) := by rw [← Nat.pow_succ']
          have h1 : x * ((t' + 1) * c * x ^ t') = (t' + 1) * c * x ^ (t' + 1) := by
            rw [Nat.mul_left_comm, ← Nat.pow_succ']
          have h2 : c * x ^ (t' + 1) + (t' + 1) * c * x ^ (t' + 1) =
              (t' + 2) * c * x ^ (t' + 1) := by
            rw [show t' + 2 = 1 + (t' + 1) by omega, Nat.add_mul 1 (t' + 1) c, Nat.one_mul,
              Nat.add_mul c ((t' + 1) * c) (x ^ (t' + 1))]
          have h3 : c * ((t' + 1) * c * x ^ t') = (t' + 1) * c * c * x ^ t' := by
            rw [Nat.mul_left_comm, ← Nat.mul_assoc]
          have hexp : (x + c) * (x ^ (t' + 1) + (t' + 1) * c * x ^ t') =
              x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t' := by
            calc (x + c) * (x ^ (t' + 1) + (t' + 1) * c * x ^ t')
                = (x * x ^ (t' + 1) + c * x ^ (t' + 1)) +
                  (x * ((t' + 1) * c * x ^ t') + c * ((t' + 1) * c * x ^ t')) := by
                    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
              _ = x ^ (t' + 2) + c * x ^ (t' + 1) +
                  ((t' + 1) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t') := by
                    rw [h0, h1, h3]
              _ = x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t' := by
                    rw [← h2]; omega
          rw [hexp, show Nat.succ (t' + 1) = t' + 2 from rfl] at hm
          change x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) ≤ (x + c) ^ (t' + 2)
          omega

private theorem two_mul_pow_le_of_mul_ge_lk {n c t : Nat} (hcn : c ≤ 2 * n) (ht : 1 ≤ t)
    (hge : 2 * n ≤ (t + 1) * c) : 2 * (2 * n - c) ^ t ≤ (2 * n) ^ t := by
  let x := 2 * n - c
  have hxc : x + c = 2 * n := Nat.sub_add_cancel hcn
  have htc : x ≤ t * c := by rw [Nat.add_mul, Nat.one_mul] at hge; dsimp only [x]; omega
  have hpow : x ^ t = x * x ^ (t - 1) := by
    cases t with
    | zero => omega
    | succ t' => rw [Nat.pow_succ']; rfl
  have h1 : 2 * x ^ t = x ^ t + x * x ^ (t - 1) := by rw [← hpow]; omega
  have h2 : x * x ^ (t - 1) ≤ t * c * x ^ (t - 1) := Nat.mul_le_mul_right _ htc
  have h3 := pow_add_ge_bernoulli_lk x c t ht
  rw [hxc] at h3
  change 2 * x ^ t ≤ (2 * n) ^ t
  omega

private theorem bsw_lk_narrow_aux (d : Nat) :
    ∀ (m b : Nat) {n : Nat} {cnf : CNF n} {S : List (Fin n)} (π : LKMinusCNFProof cnf),
      S.length ≤ m → (∀ s ∈ π.steps, ∀ l ∈ s.clause, l.var ∈ S) →
      (0 < S.length → fatCountLK π.steps d * (2 * S.length - (d + 1)) ^ b < (2 * S.length) ^ b) →
      ∃ π' : LKMinusCNFProof cnf, π'.width ≤ max 2 d + b := by
  have of_nil : ∀ {n : Nat} {cnf : CNF n} (b : Nat) (π : LKMinusCNFProof cnf),
      (∀ s ∈ π.steps, ∀ l ∈ s.clause, l.var ∈ ([] : List (Fin n))) →
      ∃ π' : LKMinusCNFProof cnf, π'.width ≤ max 2 d + b := fun _ π hVars => by
    refine ⟨π, le_trans (lkMinusStepsWidth_le_of_all fun s hs => ?_) (Nat.zero_le _)⟩
    cases hc : s.clause with
    | nil => exact le_refl 0
    | cons lt _ => exact False.elim (by cases (hVars s hs lt (hc ▸ List.mem_cons_self)))
  intro m
  induction m with
  | zero =>
      intro b n cnf S π hSm hVars _
      have hS0 : S = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hSm)
      subst hS0; exact of_nil b π hVars
  | succ m ih =>
      intro b n cnf S π hSm hVars hfat
      by_cases hS0 : S.length = 0
      · have hSnil : S = [] := List.eq_nil_of_length_eq_zero hS0
        subst hSnil; exact of_nil b π hVars
      · have hSpos : 0 < S.length := Nat.pos_of_ne_zero hS0
        have hfat_pos := hfat hSpos
        clear hfat
        cases b with
        | zero =>
            have hf0 : fatCountLK π.steps d = 0 := by
              have h := hfat_pos
              rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at h
              exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
            exact ⟨π, le_trans (fatCountLK_eq_zero_imp_width_le hf0) (Nat.le_max_right _ _)⟩
        | succ b' =>
            by_cases hf0 : fatCountLK π.steps d = 0
            · exact ⟨π, le_trans (fatCountLK_eq_zero_imp_width_le hf0)
                (le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))⟩
            · have hfpos : 0 < fatCountLK π.steps d := Nat.pos_of_ne_zero hf0
              obtain ⟨l, hl_mem, hl_heavy⟩ := exists_heavy_lit_lk hSpos hVars hfpos
              have hl_var : l.var ∈ S := by
                obtain ⟨v, hv, hpair⟩ := List.mem_flatMap.mp hl_mem
                rcases List.mem_cons.mp hpair with rfl | h2
                · exact hv
                · obtain rfl := List.mem_singleton.mp h2; exact hv
              let S' := S.filter (fun v => decide (v ≠ l.var))
              have hS'_len : S'.length + 1 ≤ S.length := by
                have hnd : S'.length < S.length := by
                  have hin_not : ¬ ∀ x ∈ S, decide (x ≠ l.var) = true := fun h =>
                    (of_decide_eq_true (h l.var hl_var)) rfl
                  exact List.length_filter_lt_length_iff_exists.mpr ⟨l.var, hl_var, by simp⟩
                exact hnd
              have hS'_m : S'.length ≤ m := by omega
              let pf1 := restrictLKProof (negLit l) π
              have hVars1 : ∀ s ∈ pf1.steps, ∀ x ∈ s.clause, x.var ∈ S' := by
                have h1 : LKStepsVarsIn (S.filter (fun v => decide (v ≠ (negLit l).var)))
                    (restrictLKSteps (negLit l) π.steps) :=
                  restrictLKSteps_varsIn (negLit l) hVars
                have hnvar : (negLit l).var = l.var := by rcases l with ⟨v, (_ | _)⟩ <;> rfl
                rw [hnvar] at h1
                exact h1
              have hfat1 : 0 < S'.length →
                  fatCountLK pf1.steps d * (2 * S'.length - (d + 1)) ^ b' < (2 * S'.length) ^ b' := by
                intro hS'pos
                have hred := fatCountLK_restrict_negLit_le π.steps d l
                have h2n_F1 : 2 * S.length * fatCountLK pf1.steps d ≤
                    (2 * S.length - (d + 1)) * fatCountLK π.steps d := by
                  dsimp only [pf1, restrictLKProof]
                  have hmul := Nat.mul_le_mul_left (2 * S.length) hred
                  rw [Nat.mul_add] at hmul
                  have hsub : 2 * S.length * fatCountLK π.steps d - (d + 1) * fatCountLK π.steps d =
                      (2 * S.length - (d + 1)) * fatCountLK π.steps d :=
                    (Nat.sub_mul (2 * S.length) (d + 1) (fatCountLK π.steps d)).symm
                  omega
                have hpow_n : fatCountLK pf1.steps d * (2 * S.length - (d + 1)) ^ b' <
                    (2 * S.length) ^ b' := by
                  have hstep : 2 * S.length * (fatCountLK pf1.steps d * (2 * S.length - (d + 1)) ^ b') <
                      2 * S.length * (2 * S.length) ^ b' := by
                    calc 2 * S.length * (fatCountLK pf1.steps d * (2 * S.length - (d + 1)) ^ b')
                        = (2 * S.length * fatCountLK pf1.steps d) * (2 * S.length - (d + 1)) ^ b' :=
                          (Nat.mul_assoc _ _ _).symm
                      _ ≤ ((2 * S.length - (d + 1)) * fatCountLK π.steps d) *
                            (2 * S.length - (d + 1)) ^ b' := Nat.mul_le_mul_right _ h2n_F1
                      _ = (fatCountLK π.steps d * (2 * S.length - (d + 1))) *
                            (2 * S.length - (d + 1)) ^ b' := by
                          rw [Nat.mul_comm _ (fatCountLK π.steps d)]
                      _ = fatCountLK π.steps d * ((2 * S.length - (d + 1)) *
                            (2 * S.length - (d + 1)) ^ b') := Nat.mul_assoc _ _ _
                      _ = fatCountLK π.steps d * (2 * S.length - (d + 1)) ^ (b' + 1) := by
                          rw [← Nat.pow_succ']
                      _ < (2 * S.length) ^ (b' + 1) := hfat_pos
                      _ = 2 * S.length * (2 * S.length) ^ b' := by rw [Nat.pow_succ']
                  exact Nat.lt_of_mul_lt_mul_left hstep
                have hratio : (2 * S'.length - (d + 1)) ^ b' * (2 * S.length) ^ b' ≤
                    (2 * S.length - (d + 1)) ^ b' * (2 * S'.length) ^ b' :=
                  ratio_pow_le_lk (le_trans (Nat.le_add_right _ 1) hS'_len)
                have hfinal : (fatCountLK pf1.steps d * (2 * S'.length - (d + 1)) ^ b') *
                    (2 * S.length) ^ b' < (2 * S'.length) ^ b' * (2 * S.length) ^ b' := by
                  calc (fatCountLK pf1.steps d * (2 * S'.length - (d + 1)) ^ b') * (2 * S.length) ^ b'
                      = fatCountLK pf1.steps d *
                          ((2 * S'.length - (d + 1)) ^ b' * (2 * S.length) ^ b') := Nat.mul_assoc _ _ _
                    _ ≤ fatCountLK pf1.steps d *
                          ((2 * S.length - (d + 1)) ^ b' * (2 * S'.length) ^ b') :=
                        Nat.mul_le_mul_left _ hratio
                    _ = (fatCountLK pf1.steps d * (2 * S.length - (d + 1)) ^ b') *
                          (2 * S'.length) ^ b' := by rw [Nat.mul_assoc]
                    _ < (2 * S.length) ^ b' * (2 * S'.length) ^ b' :=
                        Nat.mul_lt_mul_of_pos_right hpow_n (Nat.pow_pos (Nat.mul_pos Nat.two_pos hS'pos))
                    _ = (2 * S'.length) ^ b' * (2 * S.length) ^ b' := Nat.mul_comm _ _
                exact Nat.lt_of_mul_lt_mul_right hfinal
              obtain ⟨pf1', hw1'⟩ := ih b' pf1 hS'_m hVars1 hfat1
              clear hfat1
              let pf0 := restrictLKProof l π
              have hVars0 : ∀ s ∈ pf0.steps, ∀ x ∈ s.clause, x.var ∈ S' :=
                restrictLKSteps_varsIn l hVars
              have hfat0 : 0 < S'.length →
                  fatCountLK pf0.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1) <
                    (2 * S'.length) ^ (b' + 1) := by
                intro hS'pos
                have hred0 := fatCountLK_restrict_le_orig π.steps d l
                have hratio := ratio_pow_le_lk (c := d + 1) (b := b' + 1)
                  (le_trans (Nat.le_add_right _ 1) hS'_len)
                have hfinal : (fatCountLK pf0.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1)) *
                    (2 * S.length) ^ (b' + 1) <
                    (2 * S'.length) ^ (b' + 1) * (2 * S.length) ^ (b' + 1) := by
                  calc (fatCountLK pf0.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1)) *
                          (2 * S.length) ^ (b' + 1)
                      ≤ (fatCountLK π.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1)) *
                          (2 * S.length) ^ (b' + 1) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hred0)
                    _ = fatCountLK π.steps d *
                          ((2 * S'.length - (d + 1)) ^ (b' + 1) * (2 * S.length) ^ (b' + 1)) :=
                        Nat.mul_assoc _ _ _
                    _ ≤ fatCountLK π.steps d *
                          ((2 * S.length - (d + 1)) ^ (b' + 1) * (2 * S'.length) ^ (b' + 1)) :=
                        Nat.mul_le_mul_left _ hratio
                    _ = (fatCountLK π.steps d * (2 * S.length - (d + 1)) ^ (b' + 1)) *
                          (2 * S'.length) ^ (b' + 1) := by rw [Nat.mul_assoc]
                    _ < (2 * S.length) ^ (b' + 1) * (2 * S'.length) ^ (b' + 1) :=
                        Nat.mul_lt_mul_of_pos_right hfat_pos
                          (Nat.pow_pos (Nat.mul_pos Nat.two_pos hS'pos))
                    _ = (2 * S'.length) ^ (b' + 1) * (2 * S.length) ^ (b' + 1) := Nat.mul_comm _ _
                exact Nat.lt_of_mul_lt_mul_right hfinal
              obtain ⟨pf0', hw0'⟩ := ih (b' + 1) pf0 hS'_m hVars0 hfat0
              clear hfat0
              obtain ⟨tNeg, hwtNeg⟩ := liftLKMinusTree cnf (negLit l) pf1'
              have hwtNeg_le : tNeg.width ≤ max 2 d + (b' + 1) :=
                le_trans hwtNeg (Nat.max_le.mpr ⟨by omega, by omega⟩)
              let pf0'' : LKMinusCNFProof (restrictedCNF cnf (negLit (negLit l))) :=
                lkMinusProofCast (congrArg (restrictedCNF cnf) (negLit_negLit l).symm) pf0'
              have hw0'' : pf0''.width ≤ max 2 d + (b' + 1) := by
                dsimp only [pf0'']; rw [lkMinusProofCast_width]; exact hw0'
              obtain ⟨t_lk, hwt⟩ := plugLKMinusTree cnf (negLit l) tNeg pf0''
              exact ⟨t_lk.toLKMinusCNF.1, le_trans t_lk.toLKMinusCNF.2
                (le_trans hwt (Nat.max_le.mpr ⟨hwtNeg_le, hw0''⟩))⟩

/-- **`Theorem 9.3` (Papamakarios §9, Zero-`ln` Rational `LK⁻` Width-to-Size Bound):**
If every `LKMinusCNFProof cnf` over `n` variables has width at least `w`, then every
`π : LKMinusCNFProof cnf` satisfies `2 ^ (w ^ 2 / (8 * n)) ≤ π.size`. -/
theorem pm23_thm9_3_lk_bsw_width_to_size {n : Nat} {cnf : CNF n} {w : Nat}
    (hmin : ∀ π' : LKMinusCNFProof cnf, w ≤ π'.width) (π : LKMinusCNFProof cnf) :
    2 ^ (w ^ 2 / (8 * n)) ≤ π.size := by
  by_cases hn : n = 0
  · subst hn
    have hz : w ^ 2 / (8 * 0) = 0 := by rw [Nat.mul_zero, Nat.div_zero]
    rw [hz, Nat.pow_zero]; exact π.one_le_size
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set K := w ^ 2 / (8 * n)
    by_cases hK0 : K = 0
    · rw [hK0, Nat.pow_zero]; exact π.one_le_size
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      have hw_le_2n : w ≤ 2 * n := le_trans (hmin π) π.width_le_two_mul
      have h8n_le_w2 : 8 * n ≤ w ^ 2 := by
        have hdm := Nat.div_mul_le_self (w ^ 2) (8 * n)
        have hm1 : 8 * n ≤ K * (8 * n) := by
          rw [Nat.mul_comm K (8 * n)]
          simpa using Nat.mul_le_mul_left (8 * n) hK_pos
        exact le_trans hm1 hdm
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        rw [hn1] at hw_le_2n h8n_le_w2
        nlinarith
      have hw_ge4 : 4 ≤ w := by nlinarith
      let a := (w - 3) / 2
      let b := w - 3 - a
      let d := 2 + a
      let c := d + 1
      have ha_b : a + b = w - 3 := Nat.add_sub_cancel' (Nat.div_le_self _ 2)
      have hb_pos : 1 ≤ b := by
        have h2a : 2 * a ≤ w - 3 := Nat.mul_div_le (w - 3) 2
        dsimp only [b]; omega
      have hdb : d + b = w - 1 := by dsimp only [d]; omega
      have hc_lt : c < 2 * n := by
        have h2a : 2 * a ≤ w - 3 := Nat.mul_div_le (w - 3) 2
        dsimp only [c, d]; omega
      have hcd_le : c ≤ 2 * n := Nat.le_of_lt hc_lt
      have h4bc : w ^ 2 < 4 * (b + 1) * c := by
        have h2a_eq : 2 * a + (w - 3) % 2 = w - 3 := Nat.div_add_mod (w - 3) 2
        have h_mod : (w - 3) % 2 = 0 ∨ (w - 3) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases h_mod with hm0 | hm1
        · have hba : b = a := by dsimp only [b]; omega
          have hwa : w = 2 * a + 3 := by omega
          have hca : c = a + 3 := by dsimp only [c, d]; omega
          rw [hwa, hba, hca]; nlinarith
        · have hba : b = a + 1 := by dsimp only [b]; omega
          have hwa : w = 2 * a + 4 := by omega
          have hca : c = a + 3 := by dsimp only [c, d]; omega
          rw [hwa, hba, hca]; nlinarith
      have h2nK : 2 * n * K < (b + 1) * c := by
        have hdm := Nat.div_mul_le_self (w ^ 2) (8 * n)
        have h8 : 8 * n * K ≤ w ^ 2 := by dsimp only [K]; rw [Nat.mul_comm]; exact hdm
        have h4 : 4 * (2 * n * K) < 4 * ((b + 1) * c) := by
          rw [← Nat.mul_assoc 4 (2 * n) K, ← Nat.mul_assoc 4 2 n, show 4 * 2 = 8 from rfl,
            ← Nat.mul_assoc 4 (b + 1) c]
          exact lt_of_le_of_lt h8 h4bc
        exact Nat.lt_of_mul_lt_mul_left h4
      let t := b / K
      have hbt : b < K * (t + 1) := by
        have hdm := Nat.div_add_mod b K
        have hmod := Nat.mod_lt b hK_pos
        dsimp only [t]; rw [Nat.mul_add, Nat.mul_one]; omega
      have htc_ge : 2 * n ≤ (t + 1) * c := by
        have hmul : 2 * n * K < K * (t + 1) * c := lt_of_lt_of_le h2nK (Nat.mul_le_mul_right c hbt)
        rw [Nat.mul_comm (2 * n) K, Nat.mul_assoc] at hmul
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
      have ht_pos : 1 ≤ t := by
        rcases Nat.lt_or_ge t 1 with hlt | hge
        · exfalso; have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
          rw [ht0, Nat.zero_add, Nat.one_mul] at htc_ge
          exact Nat.not_lt_of_le htc_ge hc_lt
        · exact hge
      have htwo_t : 2 * (2 * n - c) ^ t ≤ (2 * n) ^ t :=
        two_mul_pow_le_of_mul_ge_lk hcd_le ht_pos htc_ge
      have hpow_tK : 2 ^ K * (2 * n - c) ^ (t * K) ≤ (2 * n) ^ (t * K) := by
        have h1 : (2 * (2 * n - c) ^ t) ^ K ≤ ((2 * n) ^ t) ^ K := Nat.pow_le_pow_left htwo_t K
        rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have htk_le : t * K ≤ b := Nat.div_mul_le_self b K
      have hpow_b : 2 ^ K * (2 * n - c) ^ b ≤ (2 * n) ^ b := by
        let r := b - t * K
        have hbr : b = t * K + r := (Nat.add_sub_cancel' htk_le).symm
        rw [hbr, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_le_mul hpow_tK (Nat.pow_le_pow_left (Nat.sub_le _ _) r)
      rcases Nat.lt_or_ge π.size (2 ^ K) with hsz | hge
      · exfalso
        have hfat_bd : fatCountLK π.steps d * (2 * (List.finRange n).length - (d + 1)) ^ b <
            (2 * (List.finRange n).length) ^ b := by
          rw [List.length_finRange]
          have hf_lt : fatCountLK π.steps d < 2 ^ K := lt_of_le_of_lt (fatCountLK_le_length _ _) hsz
          have hpos_sub : 0 < 2 * n - c := Nat.sub_pos_of_lt hc_lt
          have hm1 : fatCountLK π.steps d * (2 * n - c) ^ b < 2 ^ K * (2 * n - c) ^ b :=
            Nat.mul_lt_mul_of_pos_right hf_lt (Nat.pow_pos hpos_sub)
          have hce : c = d + 1 := rfl
          rw [hce] at hm1 hpow_b
          exact lt_of_lt_of_le hm1 hpow_b
        obtain ⟨π', hw'⟩ := bsw_lk_narrow_aux d n b π (le_of_eq (List.length_finRange))
          (fun _ _ l _ => List.mem_finRange l.var) (fun _ => hfat_bd)
        have hmw := hmin π'
        have hm2 : max 2 d = d := Nat.max_eq_right (Nat.le_add_right 2 a)
        rw [hm2] at hw'; omega
      · exact hge

/-- **Explicit `[PM23-E6]` Polarity, Domain-Guard, and Rational Bernoulli Witnesses:**
1. Restricting `cnf := [[x₀, x₁]]` by `x₀ := true` (`restrictedCNF cnf ⟨0, true⟩`) drops the fat
   clause to `[]`, whereas setting `x₀ := false` (`⟨0, false⟩`) retains `[[x₁]]`; in `LK⁻`,
   `restrictLKSteps (negLit ⟨0, true⟩)` (`¬x₀ = true`) is what drops every step containing `x₀`.
2. Domain safety: `c = (w - 3) / 2 + 3 < 2 * n` whenever `0 < n`, `8 * n ≤ w ^ 2`, and `w ≤ 2 * n`.
3. Zero-`ln` rational Bernoulli step: `2 * (2 * n - c) ^ t ≤ (2 * n) ^ t` whenever `c ≤ 2 * n`
   and `2 * n ≤ (t + 1) * c`. -/
theorem pm23_e6_polarity_domain_and_bsw_witnesses :
    (let cnf : CNF 2 := [[⟨0, true⟩, ⟨1, true⟩]]
     restrictedCNF cnf ⟨0, true⟩ = [] ∧
     restrictedCNF cnf ⟨0, false⟩ = [[⟨1, true⟩]] ∧
     restrictLKSteps (negLit ⟨0, true⟩)
       ([.axiomTaut 0, .weaken 0 [⟨0, true⟩, ⟨1, true⟩], .axiomTaut 1] : List (LKMinusCNFStep 2)) =
       [.axiomTaut 1]) ∧
    (∀ n w : Nat, 0 < n → 8 * n ≤ w ^ 2 → w ≤ 2 * n → 2 ≤ n ∧ 4 ≤ w ∧ (w - 3) / 2 + 3 < 2 * n) ∧
    (∀ n c t : Nat, c ≤ 2 * n → 1 ≤ t → 2 * n ≤ (t + 1) * c →
      2 * (2 * n - c) ^ t ≤ (2 * n) ^ t) := by
  refine ⟨by decide, fun n w hn0 h8 hw => ?_, fun n c t hcn ht hge =>
    two_mul_pow_le_of_mul_ge_lk hcn ht hge⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1; nlinarith
  have hw4 : 4 ≤ w := by nlinarith
  have hdiv : 2 * ((w - 3) / 2) ≤ w - 3 := Nat.mul_div_le (w - 3) 2
  exact ⟨hn2, hw4, by omega⟩

/-! ## Section 3: `n^{O(n)}` `DAGRes` vs `2^{Ω(n²)}` `LK⁻` Separation (`Theorem 9.4`) -/

private theorem parityClausesAux_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (t : Bool), (parityClausesAux vs t).length ≤ 2 ^ vs.length
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux]
  | v :: vs, t => by
      dsimp only [parityClausesAux]
      rw [List.length_append, List.length_map, List.length_map, List.length_cons, Nat.pow_succ']
      have h1 := parityClausesAux_length_le vs (!t)
      have h2 := parityClausesAux_length_le vs t
      omega

/-- Exact linear clause-count upper bound `(f2LinearSystemCNF (explicitExpanderMat n) b).length ≤ 512 * n`
for all `n ≥ 8`. -/
theorem f2LinearSystemCNF_length_le_explicit {n : Nat} (hn : 8 ≤ n) (b : Fin (2 * n) → Bool) :
    (f2LinearSystemCNF (explicitExpanderMat n) b).length ≤ 512 * n := by
  dsimp only [f2LinearSystemCNF]
  have hwt := explicitExpanderMat_rowWeight_le_8 n hn
  have hrow : ∀ i : Fin (2 * n), (parityClausesAux (rowSupport (explicitExpanderMat n) i) (b i)).length ≤ 256 :=
    fun i => le_trans (parityClausesAux_length_le _ _)
      (le_trans (Nat.pow_le_pow_right Nat.two_pos (hwt i)) (by decide : 2 ^ 8 ≤ 256))
  have hflat : ∀ {α : Type} (xs : List α) (f : α → CNF n),
      (∀ i ∈ xs, (f i).length ≤ 256) → (xs.flatMap f).length ≤ xs.length * 256 := by
    intro α xs f hf
    induction xs with
    | nil => simp
    | cons i is ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
          Nat.add_comm (f i).length]
        exact Nat.add_le_add (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))
          (hf i List.mem_cons_self)
  have h := hflat (List.finRange (2 * n)) (fun i => parityClausesAux (rowSupport (explicitExpanderMat n) i) (b i))
    fun i _ => hrow i
  rw [List.length_finRange] at h
  calc ((List.finRange (2 * n)).flatMap _).length ≤ (2 * n) * 256 := h
    _ = 512 * n := by ring

private theorem pairwiseNegClauses_length_le {n : Nat} :
    ∀ (es : List (Fin n)), (pairwiseNegClauses es).length ≤ es.length * es.length
  | [] => by simp [pairwiseNegClauses]
  | e :: es => by
      dsimp only [pairwiseNegClauses]
      rw [List.length_append, List.length_map, List.length_cons]
      have ih := pairwiseNegClauses_length_le es
      nlinarith

private theorem graphPHPCNF_length_le_explicit {n : Nat} :
    (graphPHPCNF (explicitExpanderBipartiteGraph n)).length ≤ 101 * n + 1 := by
  let G := explicitExpanderBipartiteGraph n
  have hdeg := explicitExpanderBipartiteGraph_maxDegree n
  dsimp only [graphPHPCNF, graphTotalityClauses, graphHoleInjClauses]
  rw [List.length_append, List.length_map, List.length_finRange]
  have hflat : ∀ (js : List (Fin n)),
      (js.flatMap (fun j => pairwiseNegClauses (G.holeEdges j))).length ≤ js.length * 100 := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := pairwiseNegClauses_length_le (G.holeEdges j)
        have h2 := hdeg.2 j
        have h3 : (G.holeEdges j).length * (G.holeEdges j).length ≤ 100 := by nlinarith
        omega
  have hfin := hflat (List.finRange n)
  rw [List.length_finRange] at hfin
  dsimp only [G] at hfin
  omega

/-- **`Theorem 9.4` (Super-Polynomial `DAGRes` vs CNF-`LK⁻` Separation on `n²`-Var `ABSRW` `Mod_2`):**
For every `n ≥ 6644` and unsatisfiable `b : Fin (2 * n) → Bool` (which unconditionally exists by
`exists_unsat_absrw_target`), let `F₀ := f2LinearSystemCNF (explicitExpanderMat n) b` and
`F := disjPowCNF F₀ n` (`n²` variables, `≤ (512 * n) ^ n` clauses). Then:
1. `F` admits a `DAGResProof F` of width `≤ 9 * n` and size
   `≤ n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) ≤ (1024 * n) ^ n` (`n ^ O(n)`).
2. Every `LKMinusCNFProof F` has width `> n * (n / 604 - 10)` and size at least
   `2 ^ ((n / 604 - 10) ^ 2 / 8)` (`2 ^ Ω(n²)`). -/
theorem pm23_thm9_4_superpoly_sep_absrw (n : Nat) (hn : 6644 ≤ n)
    (b : Fin (2 * n) → Bool) (hU : (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable) :
    let F₀ := f2LinearSystemCNF (explicitExpanderMat n) b
    let F := disjPowCNF F₀ n
    disjPowVars n n = n * n ∧ F.Unsatisfiable ∧ cnfWidth F ≤ 8 * n ∧ F.length ≤ (512 * n) ^ n ∧
    (∃ πR : DAGResProof F, πR.width ≤ 9 * n ∧
      πR.size ≤ n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) ∧ πR.size ≤ (1024 * n) ^ n) ∧
    (∀ πLK : LKMinusCNFProof F, n * (n / 604 - 10) < πLK.width ∧
      2 ^ ((n / 604 - 10) ^ 2 / 8) ≤ πLK.size) := by
  intro F₀ F
  have hsep := pm23_thm7_1_absrw_sep n hn b hU
  have hlen0 : F₀.length ≤ 512 * n := f2LinearSystemCNF_length_le_explicit (by omega) b
  have hlenF : F.length ≤ (512 * n) ^ n := by
    rw [disjPowCNF_length (by omega : 1 ≤ n) F₀]
    exact Nat.pow_le_pow_left hlen0 n
  obtain ⟨π₀, hw₀, hsz₀⟩ := worst_case_dagRes_of_unsat hU
  obtain ⟨πR, hwR, hszR⟩ := pm23_lem7_2_dagRes_disjPow (by omega : 1 ≤ n) π₀
  have hcw8 : cnfWidth F₀ ≤ 8 :=
    f2LinearSystemCNF_width_le (explicitExpanderMat n) b 8 (explicitExpanderMat_rowWeight_le_8 n (by omega))
  have hwR_bd : πR.width ≤ 9 * n := by
    have h1 : (n - 1) * cnfWidth F₀ ≤ (n - 1) * 8 := Nat.mul_le_mul_left _ hcw8
    change (n - 1) * cnfWidth (f2LinearSystemCNF (explicitExpanderMat n) b) ≤ (n - 1) * 8 at h1
    omega
  have hszR_bd1 : πR.size ≤ n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) := by
    have hpow := Nat.pow_le_pow_left hlen0 (n - 1)
    calc πR.size ≤ n * F₀.length ^ (n - 1) * π₀.size := hszR
      _ ≤ n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) := Nat.mul_le_mul (Nat.mul_le_mul_left n hpow) hsz₀
  have hszR_bd2 : n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) ≤ (1024 * n) ^ n := by
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ']
    have hmul : (1024 * n) ^ (n - 1) = (512 * n) ^ (n - 1) * 2 ^ (n - 1) := by
      have h1024 : 1024 * n = (512 * n) * 2 := by ring
      rw [h1024, Nat.mul_pow]
    have hex : n * (512 * n) ^ (n - 1) * (3 * 2 ^ n) = (6 * n) * (1024 * n) ^ (n - 1) := by
      rw [h2, hmul]; ring
    have hpow_n : (1024 * n) ^ n = (1024 * n) * (1024 * n) ^ (n - 1) := by
      rw [show (1024 * n) ^ n = (1024 * n) ^ ((n - 1) + 1) from congrArg ((1024 * n) ^ ·) (by omega),
        Nat.pow_succ']
    rw [hex, hpow_n]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨hsep.1, hsep.2.1, hsep.2.2.1, hlenF, ⟨πR, hwR_bd, hszR_bd1, le_trans hszR_bd1 hszR_bd2⟩,
    fun πLK => ?_⟩
  have hw_gt := hsep.2.2.2.2 πLK
  refine ⟨hw_gt, ?_⟩
  have hbsw := pm23_thm9_3_lk_bsw_width_to_size (cnf := F)
    (w := n * (n / 604 - 10)) (fun π' => Nat.le_of_lt (hsep.2.2.2.2 π')) πLK
  have hpos_n2 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  have hsq : (n * (n / 604 - 10)) ^ 2 = (n * n) * (n / 604 - 10) ^ 2 := by ring
  have hden : 8 * disjPowVars n n = (n * n) * 8 := by rw [disjPowVars_eq_mul n n]; ring
  have hdiv : (n * (n / 604 - 10)) ^ 2 / (8 * disjPowVars n n) = (n / 604 - 10) ^ 2 / 8 := by
    rw [hsq, hden, Nat.mul_div_mul_left _ _ hpos_n2]
  rwa [hdiv] at hbsw

private theorem exp_beats_log_cubic_aux (k : Nat) (hk : 39 ≤ k) :
    2928200 * k ≤ 2 ^ (k - 11) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk39 : k = 38
      · subst hk39; decide
      · have ih' := ih (by omega)
        have hstep : k - 11 + 1 = k + 1 - 11 := by omega
        rw [← hstep, Nat.pow_succ']
        omega

/-- **Explicit Asymptotic Super-Polynomial Gap (`pm23_thm9_4_explicit_superpoly_margin`):**
For every `n ≥ 2 ^ 28`, the `DAGRes` upper bound `(1024 * n) ^ n` on `F^n` is strictly smaller than
the `LK⁻` lower bound `2 ^ ((n / 604 - 10) ^ 2 / 8)` for every `LKMinusCNFProof F`. -/
theorem pm23_thm9_4_explicit_superpoly_margin (n : Nat) (hn : 2 ^ 28 ≤ n) :
    (1024 * n) ^ n < 2 ^ ((n / 604 - 10) ^ 2 / 8) := by
  let k := Nat.log2 (1024 * n) + 1
  have hpos : 0 < 1024 * n := by omega
  have hlt_pow : 1024 * n < 2 ^ k := (Nat.log2_lt (Nat.ne_of_gt hpos)).mp (Nat.lt_succ_self _)
  have hk_low : 2 ^ 38 ≤ 1024 * n := by
    have h2 : 1024 * 2 ^ 28 = 2 ^ 38 := by decide
    nlinarith
  have h2_38 : 2 ^ 38 < 2 ^ k := lt_of_le_of_lt hk_low hlt_pow
  have hk39 : 39 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 38 := by omega
    exact absurd (Nat.pow_le_pow_right Nat.two_pos hk_le) (Nat.not_le_of_lt h2_38)
  have hpow_le : 2 ^ (k - 1) ≤ 1024 * n :=
    Nat.log2_self_le (Nat.ne_of_gt hpos)
  have h2_sub : 1024 * 2 ^ (k - 11) = 2 ^ (k - 1) := by
    have h10 : 1024 = 2 ^ 10 := by decide
    rw [h10, ← Nat.pow_add, show 10 + (k - 11) = k - 1 by omega]
  have hn_ge_pow : 2 ^ (k - 11) ≤ n := by nlinarith [h2_sub, hpow_le]
  have hexp_k : 2928200 * k ≤ 2 ^ (k - 11) := exp_beats_log_cubic_aux k hk39
  have h292 : 8 * 605 ^ 2 = 2928200 := by decide
  have h8k : 605 ^ 2 * (8 * k) ≤ n := by nlinarith [hexp_k, hn_ge_pow, h292]
  have hnk : 8 * (n * k) ≤ (n / 604 - 10) ^ 2 := by
    have hdiv : n ≤ 604 * (n / 604) + 603 := by
      have hdm := Nat.div_add_mod n 604
      have hm := Nat.mod_lt n (by decide : 0 < 604)
      omega
    have hq_min : 444429 ≤ n / 604 := by omega
    have h605 : n ≤ 605 * (n / 604 - 10) := by omega
    have hsq1 : 605 ^ 2 * (8 * (n * k)) ≤ 605 ^ 2 * (n / 604 - 10) ^ 2 := by nlinarith [h605, h8k]
    exact Nat.le_of_mul_le_mul_left hsq1 (by decide : 0 < 605 ^ 2)
  have hexp_lt : n * k < (n / 604 - 10) ^ 2 / 8 + 1 := by
    have hdm := Nat.div_add_mod ((n / 604 - 10) ^ 2) 8
    have hm := Nat.mod_lt ((n / 604 - 10) ^ 2) (by decide : 0 < 8)
    omega
  calc (1024 * n) ^ n < (2 ^ k) ^ n := Nat.pow_lt_pow_left hlt_pow (by omega)
    _ = 2 ^ (k * n) := (Nat.pow_mul 2 k n).symm
    _ = 2 ^ (n * k) := by rw [Nat.mul_comm]
    _ ≤ 2 ^ ((n / 604 - 10) ^ 2 / 8) := Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- **`Theorem 9.4` on `graphPHPCNF` (`explicitExpanderBipartiteGraph n`, `n ≥ 1920000`):**
On `F₀ := graphPHPCNF (explicitExpanderBipartiteGraph n)` and `F := disjPowCNF F₀ n`,
constructs a `DAGResProof F` of width `≤ 20 * (n + 1)` and size
`≤ n * (101 * n + 1) ^ (n - 1) * (3 * 2 ^ (10 * (n + 1)))`, while forcing every
`LKMinusCNFProof F` to satisfy `n * (n / 160000 - 11) < πLK.width` and
`2 ^ ((n * (n / 160000 - 11)) ^ 2 / (8 * (10 * n * (n + 1)))) ≤ πLK.size`.
(Note: on `explicitExpanderBipartiteGraph`, the `101 * n` vs `160000`-denominator crossing occurs
around `n ~ 5e14`.) -/
theorem pm23_thm9_4_superpoly_sep_graphPHP (n : Nat) (hn : 1920000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    let F₀ := graphPHPCNF G
    let F := disjPowCNF F₀ n
    F.Unsatisfiable ∧ cnfWidth F ≤ 10 * n ∧
    (∃ πR : DAGResProof F, πR.width ≤ 20 * (n + 1) ∧
      πR.size ≤ n * (101 * n + 1) ^ (n - 1) * (3 * 2 ^ (10 * (n + 1)))) ∧
    (∀ πLK : LKMinusCNFProof F, n * (n / 160000 - 11) < πLK.width ∧
      2 ^ ((n * (n / 160000 - 11)) ^ 2 / (8 * (10 * n * (n + 1)))) ≤ πLK.size) := by
  intro G F₀ F
  have hsep := pm23_thm7_1_graphPHP_sep n hn
  have hdeg := explicitExpanderBipartiteGraph_maxDegree n
  have hnum : G.numEdges ≤ 10 * (n + 1) := by
    have := G.numEdges_le hdeg.1; rw [Nat.mul_comm] at this; exact this
  have hlen0 : F₀.length ≤ 101 * n + 1 := graphPHPCNF_length_le_explicit
  obtain ⟨π₀, hw₀, hsz₀⟩ := worst_case_dagRes_of_unsat (graphPHPCNF_unsat G (Nat.lt_succ_self n)).1
  obtain ⟨πR, hwR, hszR⟩ := pm23_lem7_2_dagRes_disjPow (by omega : 1 ≤ n) π₀
  have hF₀_w : cnfWidth F₀ ≤ 10 := by
    have := (graphOntoPHPCNF_width_le hdeg).1; rwa [show max 10 2 = 10 by decide] at this
  have hwR_bd : πR.width ≤ 20 * (n + 1) := by
    have h1 : (n - 1) * cnfWidth F₀ ≤ (n - 1) * 10 := Nat.mul_le_mul_left _ hF₀_w
    change (n - 1) * cnfWidth (graphPHPCNF G) ≤ (n - 1) * 10 at h1
    omega
  have hszR_bd : πR.size ≤ n * (101 * n + 1) ^ (n - 1) * (3 * 2 ^ (10 * (n + 1))) := by
    have hpow := Nat.pow_le_pow_left hlen0 (n - 1)
    have hpow2 := Nat.pow_le_pow_right Nat.two_pos hnum
    calc πR.size ≤ n * F₀.length ^ (n - 1) * π₀.size := hszR
      _ ≤ n * (101 * n + 1) ^ (n - 1) * (3 * 2 ^ G.numEdges) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left n hpow) hsz₀
      _ ≤ n * (101 * n + 1) ^ (n - 1) * (3 * 2 ^ (10 * (n + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hpow2)
  refine ⟨hsep.1, hsep.2.1, ⟨πR, hwR_bd, hszR_bd⟩, fun πLK => ?_⟩
  have hw_gt := hsep.2.2.2 πLK
  refine ⟨hw_gt, ?_⟩
  have hbsw := pm23_thm9_3_lk_bsw_width_to_size (cnf := F)
    (w := n * (n / 160000 - 11)) (fun π' => Nat.le_of_lt (hsep.2.2.2 π')) πLK
  have hvars : disjPowVars G.numEdges n ≤ 10 * n * (n + 1) := by
    rw [disjPowVars_eq_mul]; nlinarith
  have hnum_pos : 0 < G.numEdges := by
    by_contra h0
    have hge : G.numEdges = 0 := by omega
    have hw_le := πLK.width_le_two_mul
    have hv0 : 2 * disjPowVars G.numEdges n = 0 := by rw [disjPowVars_eq_mul, hge, Nat.mul_zero]
    have hlt0 : 1 ≤ n * (n / 160000 - 11) := Nat.mul_pos (by omega) (by omega)
    omega
  have hdiv_le : (n * (n / 160000 - 11)) ^ 2 / (8 * (10 * n * (n + 1))) ≤
      (n * (n / 160000 - 11)) ^ 2 / (8 * disjPowVars G.numEdges n) :=
    Nat.div_le_div_left (by nlinarith)
      (Nat.mul_pos (by decide : 0 < 8) (by rw [disjPowVars_eq_mul]; exact Nat.mul_pos (by omega) hnum_pos))
  exact le_trans (Nat.pow_le_pow_right Nat.two_pos hdiv_le) hbsw

/-! ## Section 4: Cut-Free `LK` Binary-Disjunction Representation Dichotomy -/

/-- Predicate stating that a DAG-like `LK` proof uses zero `.cut` steps. -/
def lkDAGIsCutFree {n : Nat} {C : PMForm n → Prop} {S₀ : Seq n}
    (π : LKDAGProof n C S₀) : Prop :=
  ∀ s ∈ π.steps, ∀ i₁ i₂ A S, s ≠ .cut i₁ i₂ A S

/-- Any `LKDAGProof` whose cut predicate is `fun _ => False` is unconditionally cut-free. -/
theorem lkDAGProof_cutFree_of_falseCut {n : Nat} {S₀ : Seq n}
    (π : LKDAGProof n (fun _ => False) S₀) : lkDAGIsCutFree π := by
  have hgen : ∀ (steps : List (LKDAGStep n)) (prev : List (Seq n)),
      lkDAGValid (fun _ => False) prev steps →
      ∀ s ∈ steps, ∀ i₁ i₂ A S, s ≠ .cut i₁ i₂ A S := by
    intro steps
    induction steps with
    | nil => intro _ _ s hs; cases hs
    | cons st ts ih =>
        intro prev hv s hs i₁ i₂ A S
        rcases List.mem_cons.mp hs with rfl | hmem
        · intro heq; subst heq
          obtain ⟨_, _, _, _, hfalse, _⟩ := hv.1
          exact hfalse
        · exact ih (prev ++ [st.seq]) hv.2 s hmem i₁ i₂ A S
  exact hgen π.steps [] π.valid

private def shiftLKStepPM {n : Nat} (off : Nat) : LKDAGStep n → LKDAGStep n
  | .axiomContradiction A S => .axiomContradiction A S
  | .weaken idx S => .weaken (idx + off) S
  | .alpha idx sf αi S => .alpha (idx + off) sf αi S
  | .beta i₁ i₂ sf S => .beta (i₁ + off) (i₂ + off) sf S
  | .cut i₁ i₂ A S => .cut (i₁ + off) (i₂ + off) A S

@[simp] private theorem shiftLKStepPM_seq {n : Nat} (off : Nat) (s : LKDAGStep n) :
    (shiftLKStepPM off s).seq = s.seq := by cases s <;> rfl

private theorem getElem?_append_shift_pm {α : Type} (xs ys : List α) (idx : Nat) :
    let zs := xs ++ ys
    zs[idx + xs.length]? = ys[idx]? := by
  intro zs; dsimp only [zs]
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

private theorem lkDAGValid_shift_pm {n : Nat} {C : PMForm n → Prop}
    (xs : List (Seq n)) : ∀ (ys : List (Seq n)) (ss : List (LKDAGStep n)),
      lkDAGValid C ys ss → lkDAGValid C (xs ++ ys) (ss.map (shiftLKStepPM xs.length))
  | _, [], _ => trivial
  | ys, s :: ss, hv => by
      have hstep : (shiftLKStepPM xs.length s).isValid C (xs ++ ys) := by
        cases s with
        | axiomContradiction A S => exact hv.1
        | weaken idx S =>
            obtain ⟨S₁, hg, hsub⟩ := hv.1
            exact ⟨S₁, (getElem?_append_shift_pm xs ys idx).trans hg, hsub⟩
        | alpha idx sf αi S =>
            obtain ⟨S₁, cs, hg, hsf, hα, hm, heq⟩ := hv.1
            exact ⟨S₁, cs, (getElem?_append_shift_pm xs ys idx).trans hg, hsf, hα, hm, heq⟩
        | beta i₁ i₂ sf S =>
            obtain ⟨S₁, S₂, b₁, b₂, hg1, hg2, hsf, hβ, he1, he2⟩ := hv.1
            exact ⟨S₁, S₂, b₁, b₂,
              (getElem?_append_shift_pm xs ys i₁).trans hg1,
              (getElem?_append_shift_pm xs ys i₂).trans hg2,
              hsf, hβ, he1, he2⟩
        | cut i₁ i₂ A S =>
            obtain ⟨S₁, S₂, hg1, hg2, hC, he1, he2⟩ := hv.1
            exact ⟨S₁, S₂,
              (getElem?_append_shift_pm xs ys i₁).trans hg1,
              (getElem?_append_shift_pm xs ys i₂).trans hg2,
              hC, he1, he2⟩
      refine ⟨hstep, ?_⟩
      simpa [shiftLKStepPM_seq, List.append_assoc] using
        lkDAGValid_shift_pm xs (ys ++ [s.seq]) ss hv.2

private theorem lkDAGValid_append_pm {n : Nat} {C : PMForm n → Prop}
    (prev : List (Seq n)) (s₁ s₂ : List (LKDAGStep n)) :
    lkDAGValid C prev (s₁ ++ s₂) ↔
      lkDAGValid C prev s₁ ∧ lkDAGValid C (prev ++ s₁.map LKDAGStep.seq) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [lkDAGValid]
  | cons s ss ih => simp [List.cons_append, lkDAGValid, List.map_cons, ih, List.append_assoc, and_assoc]

/-- **General Binary-Disjunction Cut-Free Composition:**
Given cut-free `LKDAGProof`s refuting `⟨true, A⟩` (size `s`) and `⟨true, B⟩` (size `t`), a single
`.beta` disjunction split builds a cut-free `LKDAGProof` refuting `⟨true, .disj A B⟩` of size
`s + t + 3`. -/
theorem cutFree_disj_compose {n : Nat} (A B : PMForm n)
    (pf1 : LKDAGProof n (fun _ => False) [⟨true, A⟩])
    (pf2 : LKDAGProof n (fun _ => False) [⟨true, B⟩]) :
    ∃ π : LKDAGProof n (fun _ => False) [⟨true, .disj A B⟩],
      lkDAGIsCutFree π ∧ π.steps.length = pf1.steps.length + pf2.steps.length + 3 := by
  let S₁ : Seq n := [⟨true, A⟩, ⟨true, .disj A B⟩]
  let S₂ : Seq n := [⟨true, B⟩, ⟨true, .disj A B⟩]
  let S₀ : Seq n := [⟨true, .disj A B⟩]
  let k₁ := pf1.steps.length - 1
  let w₁ : LKDAGStep n := .weaken k₁ S₁
  let p₁ := pf1.steps ++ [w₁]
  let off := p₁.length
  let k₂ := pf2.steps.length - 1
  let w₂ : LKDAGStep n := .weaken (off + k₂) S₂
  let p₂ := pf2.steps.map (shiftLKStepPM off) ++ [w₂]
  let st : LKDAGStep n := .beta pf1.steps.length (off + pf2.steps.length) ⟨true, .disj A B⟩ S₀
  let all := p₁ ++ p₂ ++ [st]
  have hp₁_pos : 0 < pf1.steps.length := List.length_pos_of_ne_nil pf1.nonempty
  have hp₂_pos : 0 < pf2.steps.length := List.length_pos_of_ne_nil pf2.nonempty
  have hk₁_lt : k₁ < pf1.steps.length := Nat.sub_lt hp₁_pos Nat.one_pos
  have hk₂_lt : k₂ < pf2.steps.length := Nat.sub_lt hp₂_pos Nat.one_pos
  let seqs₁ := pf1.steps.map LKDAGStep.seq
  have hlast₁ : seqs₁[k₁]? = some [⟨true, A⟩] := by
    dsimp only [seqs₁]
    rw [List.getElem?_map, List.getElem?_eq_getElem hk₁_lt, Option.map_some,
      ← List.getLast_eq_getElem pf1.nonempty, pf1.last_eq]
  have hv1 : lkDAGValid (fun _ => False) [] p₁ := by
    rw [lkDAGValid_append_pm, List.nil_append]
    refine ⟨pf1.valid, ?_, trivial⟩
    exact ⟨[⟨true, A⟩], hlast₁, fun x hx => by
      rw [List.mem_singleton.mp hx]; exact List.mem_cons_self⟩
  let seqs₂ := (pf2.steps.map (shiftLKStepPM off)).map LKDAGStep.seq
  have hlast₂ : seqs₂[k₂]? = some [⟨true, B⟩] := by
    have hcl : seqs₂ = pf2.steps.map LKDAGStep.seq := by
      dsimp only [seqs₂]
      induction pf2.steps with
      | nil => rfl
      | cons x xs ih => simp [shiftLKStepPM_seq, ih]
    rw [hcl, List.getElem?_map, List.getElem?_eq_getElem hk₂_lt, Option.map_some,
      ← List.getLast_eq_getElem pf2.nonempty, pf2.last_eq]
  have hprev1 : (p₁.map LKDAGStep.seq).length = off := List.length_map _
  have hv2 : lkDAGValid (fun _ => False) (p₁.map LKDAGStep.seq) p₂ := by
    rw [lkDAGValid_append_pm]
    refine ⟨by simpa [off] using lkDAGValid_shift_pm (p₁.map LKDAGStep.seq) [] pf2.steps pf2.valid, ?_,
      trivial⟩
    refine ⟨[⟨true, B⟩], ?_, fun x hx => ?_⟩
    · rw [List.getElem?_append_right (by rw [hprev1]; exact Nat.le_add_right _ _),
        hprev1, Nat.add_sub_cancel_left]
      exact hlast₂
    · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self
  have hvAll : lkDAGValid (fun _ => False) [] all := by
    dsimp only [all]; rw [lkDAGValid_append_pm, lkDAGValid_append_pm]
    simp only [List.nil_append]
    refine ⟨⟨hv1, hv2⟩, ?_, trivial⟩
    refine ⟨S₁, S₂, ⟨true, A⟩, ⟨true, B⟩, ?_, ?_, List.mem_cons_self, rfl, ?_, ?_⟩
    · rw [List.map_append, List.getElem?_append_left (by simp [p₁])]
      dsimp only [p₁]; rw [List.map_append, List.map_singleton,
        List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
      rfl
    · rw [List.map_append, List.getElem?_append_right (by rw [hprev1]; exact Nat.le_add_right _ _),
        hprev1, Nat.add_sub_cancel_left]
      dsimp only [p₂]; rw [List.map_append, List.map_singleton,
        List.getElem?_append_right (by simp), List.length_map, List.length_map, Nat.sub_self]
      rfl
    · intro x; simp [S₁, S₀]
    · intro x; simp [S₂, S₀]
  have hne : all ≠ [] := by dsimp only [all]; simp
  have hlast : (all.getLast hne).seq = [⟨true, .disj A B⟩] := by
    dsimp only [all]; simp [st, LKDAGStep.seq, S₀]
  let π : LKDAGProof n (fun _ => False) [⟨true, .disj A B⟩] := ⟨all, hvAll, hne, hlast⟩
  refine ⟨π, lkDAGProof_cutFree_of_falseCut π, ?_⟩
  dsimp only [π, all, p₁, p₂]; simp; omega

/-- Translate a CNF literal into a `PMForm n`. -/
def litToPMForm {n : Nat} : Lit n → PMForm n
  | ⟨v, true⟩ => .var v
  | ⟨v, false⟩ => .neg (.var v)

/-- Signed atomic formula associated with literal `l` in cut-free `LK` sequents. -/
def signedLit {n : Nat} (l : Lit n) : SignedForm n :=
  ⟨l.sign, .var l.var⟩

/-- Translate a `Clause n` (for `0 < n`) into a disjunction `PMForm n`. -/
def clauseToPMForm {n : Nat} (hn : 0 < n) : Clause n → PMForm n
  | [] => .conj (.var ⟨0, hn⟩) (.neg (.var ⟨0, hn⟩))
  | [l] => litToPMForm l
  | l :: l' :: ls => .disj (litToPMForm l) (clauseToPMForm hn (l' :: ls))

/-- Translate a `CNF n` (for `0 < n`) into a conjunction `PMForm n`. -/
def cnfToPMForm {n : Nat} (hn : 0 < n) : CNF n → PMForm n
  | [] => .disj (.var ⟨0, hn⟩) (.neg (.var ⟨0, hn⟩))
  | [c] => clauseToPMForm hn c
  | c :: c' :: cs => .conj (clauseToPMForm hn c) (cnfToPMForm hn (c' :: cs))

/-- Lift a `PMForm n₁` into `PMForm (n₁ + n₂)` on the left variable block. -/
def liftPMFormLeft {n₁ : Nat} (n₂ : Nat) : PMForm n₁ → PMForm (n₁ + n₂)
  | .var v => .var (v.castAdd n₂)
  | .neg A => .neg (liftPMFormLeft n₂ A)
  | .conj A B => .conj (liftPMFormLeft n₂ A) (liftPMFormLeft n₂ B)
  | .disj A B => .disj (liftPMFormLeft n₂ A) (liftPMFormLeft n₂ B)

/-- Lift a `PMForm n₂` into `PMForm (n₁ + n₂)` on the right variable block. -/
def liftPMFormRight (n₁ : Nat) {n₂ : Nat} : PMForm n₂ → PMForm (n₁ + n₂)
  | .var v => .var (v.natAdd n₁)
  | .neg A => .neg (liftPMFormRight n₁ A)
  | .conj A B => .conj (liftPMFormRight n₁ A) (liftPMFormRight n₁ B)
  | .disj A B => .disj (liftPMFormRight n₁ A) (liftPMFormRight n₁ B)

/-- Iterated binary-disjunction product `disjPowPMForm hn₀ F m` over `m ≥ 1` disjoint copies of `F`. -/
def disjPowPMForm {n₀ : Nat} (hn₀ : 0 < n₀) (F : CNF n₀) : (m : Nat) → 1 ≤ m →
    PMForm (disjPowVars n₀ m)
  | 0, hm => False.elim (by omega)
  | 1, _ => cnfToPMForm hn₀ F
  | k + 2, _ =>
      .disj (liftPMFormLeft (disjPowVars n₀ (k + 1)) (cnfToPMForm hn₀ F))
        (liftPMFormRight n₀ (disjPowPMForm hn₀ F (k + 1) (Nat.succ_le_succ (Nat.zero_le k))))

@[simp] private theorem eval_litToPMForm {n : Nat} (l : Lit n) (a : Assignment n) :
    (litToPMForm l).eval a = l.eval a := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litToPMForm, PMForm.eval, Lit.eval]

@[simp] private theorem eval_clauseToPMForm {n : Nat} (hn : 0 < n) (c : Clause n)
    (a : Assignment n) :
    (clauseToPMForm hn c).eval a = c.eval a := by
  match c with
  | [] => simp [clauseToPMForm, PMForm.eval, Clause.eval]
  | [l] => simp [clauseToPMForm, Clause.eval]
  | l :: l' :: ls =>
      rw [clauseToPMForm, PMForm.eval, eval_litToPMForm, eval_clauseToPMForm hn (l' :: ls) a]
      rfl

/-- `cnfToPMForm hn cnf` evaluates identically to `cnf` on every truth assignment. -/
@[simp] theorem eval_cnfToPMForm {n : Nat} (hn : 0 < n) (cnf : CNF n) (a : Assignment n) :
    (cnfToPMForm hn cnf).eval a = cnf.eval a := by
  match cnf with
  | [] =>
      simp only [cnfToPMForm, PMForm.eval, CNF.eval, List.all_nil]
      cases a ⟨0, hn⟩ <;> rfl
  | [c] => simp [cnfToPMForm, CNF.eval]
  | c :: c' :: cs =>
      rw [cnfToPMForm, PMForm.eval, eval_clauseToPMForm, eval_cnfToPMForm hn (c' :: cs) a]
      rfl

@[simp] private theorem eval_liftPMFormLeft {n₁ n₂ : Nat} (A : PMForm n₁)
    (a : Assignment (n₁ + n₂)) :
    (liftPMFormLeft n₂ A).eval a = A.eval (leftAssign a) := by
  induction A with
  | var v => rfl
  | neg A ih => simp [liftPMFormLeft, PMForm.eval, ih]
  | conj A B iha ihb => simp [liftPMFormLeft, PMForm.eval, iha, ihb]
  | disj A B iha ihb => simp [liftPMFormLeft, PMForm.eval, iha, ihb]

@[simp] private theorem eval_liftPMFormRight {n₁ n₂ : Nat} (A : PMForm n₂)
    (a : Assignment (n₁ + n₂)) :
    (liftPMFormRight n₁ A).eval a = A.eval (rightAssign a) := by
  induction A with
  | var v => rfl
  | neg A ih => simp [liftPMFormRight, PMForm.eval, ih]
  | conj A B iha ihb => simp [liftPMFormRight, PMForm.eval, iha, ihb]
  | disj A B iha ihb => simp [liftPMFormRight, PMForm.eval, iha, ihb]

/-- **Exact Semantic Equivalence (`eval_disjPowPMForm_eq_disjPowCNF`):**
The binary-disjunction formula `disjPowPMForm hn₀ F m hm` represents the exact same Boolean
function on `disjPowVars n₀ m` variables as the expanded CNF `disjPowCNF F m`. -/
theorem eval_disjPowPMForm_eq_disjPowCNF {n₀ m : Nat} (hn₀ : 0 < n₀) (F : CNF n₀)
    (hm : 1 ≤ m) (a : Assignment (disjPowVars n₀ m)) :
    (disjPowPMForm hn₀ F m hm).eval a = (disjPowCNF F m).eval a := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp [disjPowPMForm, disjPowCNF]
      | succ k' =>
          have h1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
          change ((liftPMFormLeft (disjPowVars n₀ (k' + 1)) (cnfToPMForm hn₀ F)).eval a ||
              (liftPMFormRight n₀ (disjPowPMForm hn₀ F (k' + 1) h1)).eval a) =
            (disjProdCNF F (disjPowCNF F (k' + 1))).eval a
          rw [eval_liftPMFormLeft, eval_liftPMFormRight, eval_cnfToPMForm, ih h1,
            disjProdCNF_eval]

private def lkMinusTreeSize {n : Nat} {cnf : CNF n} : {c : Clause n} → LKMinusTree cnf c → Nat
  | _, .axiomTaut _ => 1
  | _, .weaken _ _ _ t => lkMinusTreeSize t + 1
  | _, .clauseDisj cOrig _ _ prems =>
      cOrig.attach.foldl (fun s ⟨l, hl⟩ => s + lkMinusTreeSize (prems l hl)) 1

private theorem lkMinusTreeSize_clauseDisj_le {n : Nat} {cnf : CNF n} (cOrig c : Clause n)
    (hcOrig : cOrig ∈ cnf) (prems : ∀ l ∈ cOrig, LKMinusTree cnf (l :: c)) (B : Nat)
    (hprems : ∀ l (hl : l ∈ cOrig), lkMinusTreeSize (prems l hl) ≤ B) :
    lkMinusTreeSize (LKMinusTree.clauseDisj cOrig c hcOrig prems) ≤ 1 + cOrig.length * B := by
  dsimp only [lkMinusTreeSize]
  suffices h : ∀ (xs : List { l : Lit n // l ∈ cOrig }) (init : Nat),
      (∀ p ∈ xs, lkMinusTreeSize (prems p.1 p.2) ≤ B) →
      xs.foldl (fun s p => s + lkMinusTreeSize (prems p.1 p.2)) init ≤ init + xs.length * B by
    simpa [List.length_attach] using h cOrig.attach 1 fun ⟨l, hl⟩ _ => hprems l hl
  intro xs
  induction xs with
  | nil => intro init _; simp
  | cons p ps ih =>
      intro init hp
      have h1 := hp p List.mem_cons_self
      have ih1 := ih (init + lkMinusTreeSize (prems p.1 p.2)) fun q hq =>
        hp q (List.mem_cons_of_mem _ hq)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem tableau_lkMinusTree_aux {n D : Nat} (cnf : CNF n)
    (hD : ∀ c ∈ cnf, c.length ≤ D) (hunsat : cnf.Unsatisfiable) :
    ∀ (m : Nat) (S : Clause n),
      (∀ v : Fin n, ¬ (⟨v, true⟩ ∈ S ∧ ⟨v, false⟩ ∈ S)) →
      n - (S.map Lit.var).toFinset.card ≤ m →
      ∃ t : LKMinusTree cnf S, lkMinusTreeSize t ≤ (D + 1) ^ m * (2 * D + 2) := by
  intro m
  induction m with
  | zero =>
      intro S hcon hm
      let a : Assignment n := fun v => decide (⟨v, true⟩ ∈ S)
      have ha_S : ∀ l ∈ S, l.eval a = true := fun l hl => by
        rcases l with ⟨v, (_ | _)⟩
        · dsimp only [Lit.eval, a]
          have hnin : ⟨v, true⟩ ∉ S := fun ht => hcon v ⟨ht, hl⟩
          simp [hnin]
        · dsimp only [Lit.eval, a]; simp [hl]
      have hsub : (S.map Lit.var).toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hcard_le : (S.map Lit.var).toFinset.card ≤ n := by
        simpa using Finset.card_le_card hsub
      have hcard_eq : (S.map Lit.var).toFinset.card = n := by omega
      have hall_v : ∀ v : Fin n, v ∈ (S.map Lit.var).toFinset := fun v =>
        Finset.eq_univ_iff_forall.mp (Finset.eq_univ_of_card _ (by simpa using hcard_eq)) v
      have hf := hunsat a
      cases hev : cnf.eval a with
      | true => rw [hf] at hev; cases hev
      | false =>
          have hex : ∃ c ∈ cnf, c.eval a = false := by
            by_contra hno; push Not at hno
            have hct : cnf.eval a = true := (CNF.eval_eq_true_iff cnf a).mpr fun c hc =>
              Bool.eq_true_of_not_eq_false (hno c hc)
            rw [hev] at hct; cases hct
          obtain ⟨c, hc_mem, hc_false⟩ := hex
          have hneg : ∀ l ∈ c, negLit l ∈ S := fun l hl => by
            have hlf : l.eval a = false := by
              by_contra hlt
              have hcT : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr
                ⟨l, hl, Bool.eq_true_of_not_eq_false hlt⟩
              rw [hc_false] at hcT; cases hcT
            obtain ⟨l₀, hl₀S, hl₀v⟩ := List.mem_map.mp (List.mem_toFinset.mp (hall_v l.var))
            have h1 := ha_S l₀ hl₀S
            rcases l with ⟨v, s⟩; rcases l₀ with ⟨v₀, s₀⟩
            dsimp only at hl₀v
            by_cases hs : s₀ = !s
            · have hll : (⟨v₀, s₀⟩ : Lit n) = negLit ⟨v, s⟩ := by
                subst hl₀v; subst hs; cases s <;> rfl
              exact hll ▸ hl₀S
            · exfalso
              have hss : s₀ = s := by cases s <;> cases s₀ <;> simp_all
              subst hl₀v; subst hss
              simp [Lit.eval] at h1 hlf
              rw [h1] at hlf; exact absurd rfl hlf
          let prems : ∀ l ∈ c, LKMinusTree cnf (l :: S) := fun l hl =>
            .weaken [⟨l.var, true⟩, ⟨l.var, false⟩] (l :: S) (fun x hx => by
              have hx' : x = ⟨l.var, true⟩ ∨ x = ⟨l.var, false⟩ := by
                simpa [List.mem_cons, List.mem_singleton] using hx
              rcases l with ⟨lv, (_ | _)⟩ <;> rcases hx' with rfl | rfl
              · exact List.mem_cons_of_mem _ (hneg _ hl)
              · exact List.mem_cons_self
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hneg _ hl)) (.axiomTaut l.var)
          refine ⟨.clauseDisj c S hc_mem prems, ?_⟩
          have hbd := lkMinusTreeSize_clauseDisj_le c S hc_mem prems 2 fun l hl => by
            dsimp only [prems, lkMinusTreeSize]; exact le_refl 2
          have hcl := hD c hc_mem
          rw [Nat.pow_zero, Nat.one_mul]; omega
  | succ m' ih =>
      intro S hcon hm
      let a : Assignment n := fun v => decide (⟨v, true⟩ ∈ S)
      have ha_S : ∀ l ∈ S, l.eval a = true := fun l hl => by
        rcases l with ⟨v, (_ | _)⟩
        · dsimp only [Lit.eval, a]
          have hnin : ⟨v, true⟩ ∉ S := fun ht => hcon v ⟨ht, hl⟩
          simp [hnin]
        · dsimp only [Lit.eval, a]; simp [hl]
      have hf := hunsat a
      cases hev : cnf.eval a with
      | true => rw [hf] at hev; cases hev
      | false =>
          have hex : ∃ c ∈ cnf, c.eval a = false := by
            by_contra hno; push Not at hno
            have hct : cnf.eval a = true := (CNF.eval_eq_true_iff cnf a).mpr fun c hc =>
              Bool.eq_true_of_not_eq_false (hno c hc)
            rw [hev] at hct; cases hct
          obtain ⟨c, hc_mem, hc_false⟩ := hex
          have hnin_c : ∀ l ∈ c, l ∉ S := fun l hl hlS => by
            have hlT := ha_S l hlS
            have hcT : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hlT⟩
            rw [hc_false] at hcT; cases hcT
          have hbranch : ∀ l ∈ c,
              ∃ t : LKMinusTree cnf (l :: S), lkMinusTreeSize t ≤ (D + 1) ^ m' * (2 * D + 2) := by
            intro l hl
            by_cases hneg : negLit l ∈ S
            · refine ⟨.weaken [⟨l.var, true⟩, ⟨l.var, false⟩] (l :: S) (fun x hx => by
                have hx' : x = ⟨l.var, true⟩ ∨ x = ⟨l.var, false⟩ := by
                  simpa [List.mem_cons, List.mem_singleton] using hx
                rcases l with ⟨lv, (_ | _)⟩ <;> rcases hx' with rfl | rfl
                · exact List.mem_cons_of_mem _ hneg
                · exact List.mem_cons_self
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ hneg) (.axiomTaut l.var), ?_⟩
              dsimp only [lkMinusTreeSize]
              have h1 : 1 ≤ (D + 1) ^ m' := Nat.one_le_pow m' (D + 1) (Nat.succ_pos D)
              nlinarith
            · have hcon' : ∀ v : Fin n, ¬ (⟨v, true⟩ ∈ l :: S ∧ ⟨v, false⟩ ∈ l :: S) := by
                intro v ⟨hT, hF⟩
                rcases List.mem_cons.mp hT with rfl | hTS <;>
                  rcases List.mem_cons.mp hF with heq | hFS
                · cases heq
                · exact hneg hFS
                · exact hneg (heq ▸ hTS)
                · exact hcon v ⟨hTS, hFS⟩
              have hv_nin : l.var ∉ (S.map Lit.var).toFinset := by
                intro hmem
                obtain ⟨l₀, hl₀S, hl₀v⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
                rcases l with ⟨v, (_ | _)⟩ <;> rcases l₀ with ⟨v₀, (_ | _)⟩ <;>
                  dsimp only at hl₀v <;> subst hl₀v
                · exact hnin_c _ hl hl₀S
                · exact hneg hl₀S
                · exact hneg hl₀S
                · exact hnin_c _ hl hl₀S
              have hcard_eq : ((l :: S).map Lit.var).toFinset.card =
                  (S.map Lit.var).toFinset.card + 1 := by
                simp [List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hv_nin]
              exact ih (l :: S) hcon' (by omega)
          classical
          let prems : ∀ l ∈ c, LKMinusTree cnf (l :: S) := fun l hl => Classical.choose (hbranch l hl)
          refine ⟨.clauseDisj c S hc_mem prems, ?_⟩
          have hbd := lkMinusTreeSize_clauseDisj_le c S hc_mem prems ((D + 1) ^ m' * (2 * D + 2))
            fun l hl => Classical.choose_spec (hbranch l hl)
          have hcl := hD c hc_mem
          have hpow1 : 1 ≤ (D + 1) ^ m' := Nat.one_le_pow m' (D + 1) (Nat.succ_pos D)
          rw [Nat.pow_succ', Nat.mul_assoc]
          have hmul : 1 + c.length * ((D + 1) ^ m' * (2 * D + 2)) ≤
              (D + 1) * ((D + 1) ^ m' * (2 * D + 2)) := by
            have hcl_le : c.length * ((D + 1) ^ m' * (2 * D + 2)) ≤
                D * ((D + 1) ^ m' * (2 * D + 2)) := Nat.mul_le_mul_right _ hcl
            have hge2 : 2 ≤ (D + 1) ^ m' * (2 * D + 2) := by nlinarith
            nlinarith
          exact le_trans hbd hmul

private def lkTreeSize {n : Nat} {C : PMForm n → Prop} : {S : Seq n} → LKTree n C S → Nat
  | _, .axiomContradiction _ _ _ _ => 1
  | _, .weaken _ _ _ t => lkTreeSize t + 1
  | _, .alpha _ _ _ _ _ _ _ t => lkTreeSize t + 1
  | _, .beta _ _ _ _ _ _ t₁ t₂ => lkTreeSize t₁ + lkTreeSize t₂ + 1
  | _, .cut _ _ _ t₁ t₂ => lkTreeSize t₁ + lkTreeSize t₂ + 1

private theorem lkTree_toLKDAGProof_length {n : Nat} {C : PMForm n → Prop} :
    ∀ {S : Seq n} (t : LKTree n C S), t.toLKDAGProof.steps.length = lkTreeSize t
  | _, .axiomContradiction _ _ _ _ => rfl
  | _, .weaken _ _ _ t => by
      dsimp only [LKTree.toLKDAGProof, lkTreeSize]
      rw [List.length_append, List.length_singleton, lkTree_toLKDAGProof_length t]
  | _, .alpha _ _ _ _ _ _ _ t => by
      dsimp only [LKTree.toLKDAGProof, lkTreeSize]
      rw [List.length_append, List.length_singleton, lkTree_toLKDAGProof_length t]
  | _, .beta _ _ _ _ _ _ t₁ t₂ => by
      dsimp only [LKTree.toLKDAGProof, lkTreeSize]
      rw [List.length_append, List.length_append, List.length_map, List.length_singleton,
        lkTree_toLKDAGProof_length t₁, lkTree_toLKDAGProof_length t₂]
  | _, .cut _ _ _ t₁ t₂ => by
      dsimp only [LKTree.toLKDAGProof, lkTreeSize]
      rw [List.length_append, List.length_append, List.length_map, List.length_singleton,
        lkTree_toLKDAGProof_length t₁, lkTree_toLKDAGProof_length t₂]

private theorem foldl_sum_mul_const {α : Type} (xs : List α) (f : α → Nat) (C init : Nat) :
    (xs.foldl (fun s p => s + (f p * C + 3)) (init * C)) ≤
      xs.foldl (fun s p => s + f p) init * C + xs.length * 3 := by
  induction xs generalizing init with
  | nil => simp
  | cons p ps ih =>
      rw [List.foldl_cons, List.foldl_cons, List.length_cons]
      have hsub : init * C + (f p * C + 3) = (init + f p) * C + 3 := by ring
      have hstep : ∀ (zs : List α) (a d : Nat),
          zs.foldl (fun s q => s + (f q * C + 3)) (a + d) =
            zs.foldl (fun s q => s + (f q * C + 3)) a + d := by
        intro zs; induction zs with
        | nil => intro _ _; rfl
        | cons z zs ihz =>
            intro a d; rw [List.foldl_cons, List.foldl_cons]
            rw [show a + d + (f z * C + 3) = (a + (f z * C + 3)) + d by omega]; exact ihz _ d
      rw [hsub, hstep]
      have ih1 := ih (init + f p)
      omega

private theorem extractClauseTree {n : Nat} (hn : 0 < n) :
    ∀ (cs : CNF n) (cOrig : Clause n), cOrig ∈ cs →
    ∀ (B : Nat) (S : Seq n), ⟨true, cnfToPMForm hn cs⟩ ∈ S →
      (∀ S' : Seq n, (∀ x ∈ S, x ∈ S') → ⟨true, clauseToPMForm hn cOrig⟩ ∈ S' →
        ∃ t : LKTree n (fun _ => False) S', lkTreeSize t ≤ B) →
      ∃ t : LKTree n (fun _ => False) S, lkTreeSize t ≤ B + cs.length
  | [], _, hc, _, _, _, _ => by cases hc
  | [c₀], cOrig, hc, B, S, hS, hk => by
      obtain rfl := List.mem_singleton.mp hc
      obtain ⟨t, ht⟩ := hk S (fun _ h => h) hS
      exact ⟨t, by omega⟩
  | c₀ :: c₁ :: cs, cOrig, hc, B, S, hS, hk => by
      rcases List.mem_cons.mp hc with rfl | htail
      · let sf : SignedForm n := ⟨true, cnfToPMForm hn (cOrig :: c₁ :: cs)⟩
        let αi : SignedForm n := ⟨true, clauseToPMForm hn cOrig⟩
        obtain ⟨t, ht⟩ := hk (αi :: S) (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self
        refine ⟨.alpha S sf αi [αi, ⟨true, cnfToPMForm hn (c₁ :: cs)⟩] hS rfl
          List.mem_cons_self t, ?_⟩
        dsimp only [lkTreeSize, List.length_cons]; omega
      · let sf : SignedForm n := ⟨true, cnfToPMForm hn (c₀ :: c₁ :: cs)⟩
        let αi : SignedForm n := ⟨true, cnfToPMForm hn (c₁ :: cs)⟩
        obtain ⟨t, ht⟩ := extractClauseTree hn (c₁ :: cs) cOrig htail B (αi :: S) List.mem_cons_self
          fun S' hsub hc' => hk S' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hc'
        refine ⟨.alpha S sf αi [⟨true, clauseToPMForm hn c₀⟩, αi] hS rfl
          (List.mem_cons_of_mem _ List.mem_cons_self) t, ?_⟩
        dsimp only [lkTreeSize, List.length_cons] at ht ⊢; omega

private theorem splitClauseTree_aux {n : Nat} (hn : 0 < n) :
    ∀ (c : Clause n) (S_base S : Seq n) (sz : Lit n → Nat),
      ⟨true, clauseToPMForm hn c⟩ ∈ S → (∀ x ∈ S_base, x ∈ S) →
      (∀ l ∈ c, ∃ t : LKTree n (fun _ => False) (signedLit l :: S_base), lkTreeSize t ≤ sz l) →
      ∃ t : LKTree n (fun _ => False) S,
        lkTreeSize t ≤ 4 + c.foldl (fun s l => s + (sz l + 3)) 0
  | [], _, S, _, hcS, _, _ => by
      let v0 : Fin n := ⟨0, hn⟩
      let sf : SignedForm n := ⟨true, clauseToPMForm hn []⟩
      let S₁ : Seq n := ⟨true, .var v0⟩ :: S
      let S₂ : Seq n := ⟨true, .neg (.var v0)⟩ :: S₁
      let S₃ : Seq n := ⟨false, .var v0⟩ :: S₂
      let t3 : LKTree n (fun _ => False) S₃ :=
        .axiomContradiction (.var v0) S₃
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
      let t2 : LKTree n (fun _ => False) S₂ :=
        .alpha S₂ ⟨true, .neg (.var v0)⟩ ⟨false, .var v0⟩ [⟨false, .var v0⟩]
          List.mem_cons_self rfl List.mem_cons_self t3
      let t1 : LKTree n (fun _ => False) S₁ :=
        .alpha S₁ sf ⟨true, .neg (.var v0)⟩ [⟨true, .var v0⟩, ⟨true, .neg (.var v0)⟩]
          (List.mem_cons_of_mem _ hcS) rfl (List.mem_cons_of_mem _ List.mem_cons_self) t2
      let t0 : LKTree n (fun _ => False) S :=
        .alpha S sf ⟨true, .var v0⟩ [⟨true, .var v0⟩, ⟨true, .neg (.var v0)⟩]
          hcS rfl List.mem_cons_self t1
      have hsz0 : lkTreeSize t0 = 4 := rfl
      exact ⟨t0, by rw [hsz0, List.foldl_nil]⟩
  | [l], S_base, S, sz, hcS, hsub, hprems => by
      obtain ⟨t, ht⟩ := hprems l List.mem_cons_self
      have hfold : [l].foldl (fun s x => s + (sz x + 3)) 0 = sz l + 3 := by simp
      rw [hfold]
      rcases l with ⟨v, (_ | _)⟩
      · let hw : LKTree n (fun _ => False) (⟨false, .var v⟩ :: S) :=
          .weaken (signedLit ⟨v, false⟩ :: S_base) _
            (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
              fun hx' => List.mem_cons_of_mem _ (hsub x hx')) t
        let sf : SignedForm n := ⟨true, .neg (.var v)⟩
        exact ⟨.alpha S sf ⟨false, .var v⟩ [⟨false, .var v⟩] hcS rfl List.mem_cons_self hw,
          by dsimp only [lkTreeSize, hw]; omega⟩
      · exact ⟨.weaken (signedLit ⟨v, true⟩ :: S_base) S
          (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hcS) (fun hx' => hsub x hx')) t,
          by dsimp only [lkTreeSize]; omega⟩
  | l :: l' :: ls, S_base, S, sz, hcS, hsub, hprems => by
      have hhead : ∃ t : LKTree n (fun _ => False) (⟨true, litToPMForm l⟩ :: S),
          lkTreeSize t ≤ sz l + 2 := by
        obtain ⟨t, ht⟩ := hprems l List.mem_cons_self
        rcases l with ⟨v, (_ | _)⟩
        · let hw : LKTree n (fun _ => False) (⟨false, .var v⟩ :: ⟨true, .neg (.var v)⟩ :: S) :=
            .weaken (signedLit ⟨v, false⟩ :: S_base) _
              (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
                fun hx' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub x hx'))) t
          exact ⟨.alpha (⟨true, .neg (.var v)⟩ :: S) ⟨true, .neg (.var v)⟩ ⟨false, .var v⟩
            [⟨false, .var v⟩] List.mem_cons_self rfl List.mem_cons_self hw,
            by dsimp only [lkTreeSize, hw]; omega⟩
        · exact ⟨.weaken (signedLit ⟨v, true⟩ :: S_base) (⟨true, .var v⟩ :: S)
            (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
              fun hx' => List.mem_cons_of_mem _ (hsub x hx')) t,
            by dsimp only [lkTreeSize]; omega⟩
      obtain ⟨tL, htL⟩ := hhead
      obtain ⟨tR, htR⟩ := splitClauseTree_aux hn (l' :: ls) S_base
        (⟨true, clauseToPMForm hn (l' :: ls)⟩ :: S) sz List.mem_cons_self
        (fun x hx => List.mem_cons_of_mem _ (hsub x hx))
        fun x hx => hprems x (List.mem_cons_of_mem _ hx)
      let sf : SignedForm n := ⟨true, clauseToPMForm hn (l :: l' :: ls)⟩
      refine ⟨.beta S sf ⟨true, litToPMForm l⟩ ⟨true, clauseToPMForm hn (l' :: ls)⟩
        hcS rfl tL tR, ?_⟩
      have hsh : ∀ (zs : Clause n) (d : Nat),
          zs.foldl (fun s x => s + (sz x + 3)) d =
            zs.foldl (fun s x => s + (sz x + 3)) 0 + d := by
        intro zs; induction zs with
        | nil => intro d; simp
        | cons z zs ihz =>
            intro d; rw [List.foldl_cons, List.foldl_cons, Nat.zero_add]
            rw [ihz (d + (sz z + 3)), ihz (sz z + 3)]; omega
      have hfold_eq : (l :: l' :: ls).foldl (fun s x => s + (sz x + 3)) 0 =
          (l' :: ls).foldl (fun s x => s + (sz x + 3)) 0 + (sz l + 3) := by
        rw [List.foldl_cons, Nat.zero_add, hsh (l' :: ls) (sz l + 3)]
      dsimp only [lkTreeSize]
      rw [hfold_eq]; omega

private theorem lkMinusTree_to_cutFreeLKTree {n D : Nat} (hn : 0 < n) (cnf : CNF n)
    (hD : ∀ c ∈ cnf, c.length ≤ D) :
    ∀ {c : Clause n} (t : LKMinusTree cnf c),
      ∃ tk : LKTree n (fun _ => False) (⟨true, cnfToPMForm hn cnf⟩ :: c.map signedLit),
        lkTreeSize tk ≤ lkMinusTreeSize t * (cnf.length + 4 * D + 6)
  | _, .axiomTaut v => by
      refine ⟨.axiomContradiction (.var v) _
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
      dsimp only [lkTreeSize, lkMinusTreeSize]; omega
  | c, .weaken c₀ _ hsub t => by
      obtain ⟨tk₀, htk₀⟩ := lkMinusTree_to_cutFreeLKTree hn cnf hD t
      refine ⟨.weaken _ _ (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact List.mem_cons_self
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hxm
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hsub l hl, rfl⟩)) tk₀, ?_⟩
      dsimp only [lkTreeSize, lkMinusTreeSize]
      have : lkTreeSize tk₀ + 1 ≤ lkMinusTreeSize t * (cnf.length + 4 * D + 6) + 1 := by omega
      nlinarith
  | c, .clauseDisj cOrig _ hcOrig prems => by
      let C := cnf.length + 4 * D + 6
      let S_base := ⟨true, cnfToPMForm hn cnf⟩ :: c.map signedLit
      let sz : Lit n → Nat := fun l =>
        if hl : l ∈ cOrig then lkMinusTreeSize (prems l hl) * C + 1 else 0
      have hk : ∀ S' : Seq n, (∀ x ∈ S_base, x ∈ S') → ⟨true, clauseToPMForm hn cOrig⟩ ∈ S' →
          ∃ t : LKTree n (fun _ => False) S',
            lkTreeSize t ≤ 4 + cOrig.foldl (fun s l => s + (sz l + 3)) 0 := fun S' hsub hc' =>
        splitClauseTree_aux hn cOrig S_base S' sz hc' hsub fun l hl => by
          obtain ⟨tl, htl⟩ := lkMinusTree_to_cutFreeLKTree hn cnf hD (prems l hl)
          have hsz_l : sz l = lkMinusTreeSize (prems l hl) * C + 1 := by
            dsimp only [sz]; split_ifs; rfl
          let tl' : LKTree n (fun _ => False) (signedLit l :: S_base) :=
            .weaken (⟨true, cnfToPMForm hn cnf⟩ :: (l :: c).map signedLit) _
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxm
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp hxm with rfl | hxt
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxt)) tl
          refine ⟨tl', ?_⟩
          dsimp only [tl', lkTreeSize]
          dsimp only [C] at hsz_l
          rw [hsz_l]
          omega
      obtain ⟨tk, htk⟩ := extractClauseTree hn cnf cOrig hcOrig _ S_base List.mem_cons_self hk
      refine ⟨tk, le_trans htk ?_⟩
      let S := cOrig.attach.foldl (fun s p => s + lkMinusTreeSize (prems p.1 p.2)) 0
      have hfold_eq : cOrig.foldl (fun s l => s + (sz l + 3)) 0 ≤ S * C + cOrig.length * 4 := by
        suffices h : ∀ (xs : List { l : Lit n // l ∈ cOrig }) (init : Nat),
            (xs.map Subtype.val).foldl (fun s l => s + (sz l + 3)) (init * C) ≤
              xs.foldl (fun s p => s + lkMinusTreeSize (prems p.1 p.2)) init * C +
                xs.length * 4 by
          have h1 := h cOrig.attach 0
          rw [List.attach_map_subtype_val, List.length_attach, Nat.zero_mul] at h1
          exact h1
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons p ps ih =>
            intro init
            rw [List.map_cons, List.foldl_cons, List.foldl_cons, List.length_cons]
            have hsz_p : sz p.1 = lkMinusTreeSize (prems p.1 p.2) * C + 1 := by
              dsimp only [sz]
              split_ifs with hp
              · rfl
              · exact absurd p.2 hp
            have hstep : ∀ (zs : List (Lit n)) (a d : Nat),
                zs.foldl (fun s l => s + (sz l + 3)) (a + d) =
                  zs.foldl (fun s l => s + (sz l + 3)) a + d := by
              intro zs; induction zs with
              | nil => intro _ _; rfl
              | cons z zs ihz =>
                  intro a d; rw [List.foldl_cons, List.foldl_cons]
                  rw [show a + d + (sz z + 3) = (a + (sz z + 3)) + d by omega]; exact ihz _ d
            rw [hsz_p, show init * C + (lkMinusTreeSize (prems p.1 p.2) * C + 1 + 3) =
              (init + lkMinusTreeSize (prems p.1 p.2)) * C + 4 by ring, hstep]
            have ih1 := ih (init + lkMinusTreeSize (prems p.1 p.2))
            omega
      have hsh_sum : ∀ (xs : List { l : Lit n // l ∈ cOrig }) (init : Nat),
          xs.foldl (fun s p => s + lkMinusTreeSize (prems p.1 p.2)) (init + 1) =
            xs.foldl (fun s p => s + lkMinusTreeSize (prems p.1 p.2)) init + 1 := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons p ps ih =>
            intro init; rw [List.foldl_cons, List.foldl_cons]
            rw [show init + 1 + lkMinusTreeSize (prems p.1 p.2) =
              (init + lkMinusTreeSize (prems p.1 p.2)) + 1 by omega]; exact ih _
      have htot : lkMinusTreeSize (LKMinusTree.clauseDisj cOrig c hcOrig prems) = S + 1 := by
        dsimp only [lkMinusTreeSize, S]
        have hcongr : cOrig.attach.foldl (fun s ⟨l, hl⟩ => s + lkMinusTreeSize (prems l hl)) 1 =
            cOrig.attach.foldl (fun s p => s + lkMinusTreeSize (prems p.1 p.2)) 1 := rfl
        rw [hcongr]
        exact hsh_sum cOrig.attach 0
      have hcl := hD cOrig hcOrig
      rw [htot, Nat.add_mul, Nat.one_mul]
      have hC_eq : C = cnf.length + 4 * D + 6 := rfl
      rw [← hC_eq]
      omega

/-- **Bounded-Width Cut-Free Tableau Refutation of `cnfToPMForm` (`cutFree_cnfPMForm_refutation`):**
Any unsatisfiable CNF `cnf : CNF n` (`0 < n`, clause length `≤ D`) admits a cut-free `LKDAGProof`
refuting `[⟨true, cnfToPMForm hn cnf⟩]` of size at most
`(D + 1) ^ n * (2 * D + 2) * (cnf.length + 4 * D + 6)`. -/
theorem cutFree_cnfPMForm_refutation {n D : Nat} (hn : 0 < n) (cnf : CNF n)
    (hD : ∀ c ∈ cnf, c.length ≤ D) (hunsat : cnf.Unsatisfiable) :
    ∃ π : LKDAGProof n (fun _ => False) [⟨true, cnfToPMForm hn cnf⟩],
      lkDAGIsCutFree π ∧ π.steps.length ≤ (D + 1) ^ n * (2 * D + 2) * (cnf.length + 4 * D + 6) := by
  obtain ⟨tm, htm⟩ := tableau_lkMinusTree_aux cnf hD hunsat n [] (fun _ h => by cases h.1) (Nat.le_refl _)
  obtain ⟨tk, htk⟩ := lkMinusTree_to_cutFreeLKTree hn cnf hD tm
  let π := tk.toLKDAGProof
  refine ⟨π, lkDAGProof_cutFree_of_falseCut π, ?_⟩
  rw [lkTree_toLKDAGProof_length tk]
  exact le_trans htk (Nat.mul_le_mul_right _ htm)

private def liftSignedLeft {n₁ : Nat} (n₂ : Nat) (sf : SignedForm n₁) : SignedForm (n₁ + n₂) :=
  ⟨sf.sign, liftPMFormLeft n₂ sf.form⟩

private def liftSignedRight (n₁ : Nat) {n₂ : Nat} (sf : SignedForm n₂) : SignedForm (n₁ + n₂) :=
  ⟨sf.sign, liftPMFormRight n₁ sf.form⟩

private theorem alphaComponents_liftLeft {n₁ n₂ : Nat} (sf : SignedForm n₁) :
    alphaComponents (liftSignedLeft n₂ sf) =
      (alphaComponents sf).map (List.map (liftSignedLeft n₂)) := by
  rcases sf with ⟨(_ | _), (_ | _ | _ | _)⟩ <;> rfl

private theorem alphaComponents_liftRight (n₁ : Nat) {n₂ : Nat} (sf : SignedForm n₂) :
    alphaComponents (liftSignedRight n₁ sf) =
      (alphaComponents sf).map (List.map (liftSignedRight n₁)) := by
  rcases sf with ⟨(_ | _), (_ | _ | _ | _)⟩ <;> rfl

private theorem betaComponents_liftLeft {n₁ n₂ : Nat} (sf : SignedForm n₁) :
    betaComponents (liftSignedLeft n₂ sf) =
      (betaComponents sf).map (fun p => (liftSignedLeft n₂ p.1, liftSignedLeft n₂ p.2)) := by
  rcases sf with ⟨(_ | _), (_ | _ | _ | _)⟩ <;> rfl

private theorem betaComponents_liftRight (n₁ : Nat) {n₂ : Nat} (sf : SignedForm n₂) :
    betaComponents (liftSignedRight n₁ sf) =
      (betaComponents sf).map (fun p => (liftSignedRight n₁ p.1, liftSignedRight n₁ p.2)) := by
  rcases sf with ⟨(_ | _), (_ | _ | _ | _)⟩ <;> rfl

private def liftLKStepLeft {n₁ : Nat} (n₂ : Nat) : LKDAGStep n₁ → LKDAGStep (n₁ + n₂)
  | .axiomContradiction A S => .axiomContradiction (liftPMFormLeft n₂ A) (S.map (liftSignedLeft n₂))
  | .weaken idx S => .weaken idx (S.map (liftSignedLeft n₂))
  | .alpha idx sf αi S =>
      .alpha idx (liftSignedLeft n₂ sf) (liftSignedLeft n₂ αi) (S.map (liftSignedLeft n₂))
  | .beta i₁ i₂ sf S => .beta i₁ i₂ (liftSignedLeft n₂ sf) (S.map (liftSignedLeft n₂))
  | .cut i₁ i₂ A S => .cut i₁ i₂ (liftPMFormLeft n₂ A) (S.map (liftSignedLeft n₂))

private def liftLKStepRight (n₁ : Nat) {n₂ : Nat} : LKDAGStep n₂ → LKDAGStep (n₁ + n₂)
  | .axiomContradiction A S => .axiomContradiction (liftPMFormRight n₁ A) (S.map (liftSignedRight n₁))
  | .weaken idx S => .weaken idx (S.map (liftSignedRight n₁))
  | .alpha idx sf αi S =>
      .alpha idx (liftSignedRight n₁ sf) (liftSignedRight n₁ αi) (S.map (liftSignedRight n₁))
  | .beta i₁ i₂ sf S => .beta i₁ i₂ (liftSignedRight n₁ sf) (S.map (liftSignedRight n₁))
  | .cut i₁ i₂ A S => .cut i₁ i₂ (liftPMFormRight n₁ A) (S.map (liftSignedRight n₁))

private theorem liftLKDAGProofLeft {n₁ : Nat} (n₂ : Nat) {A : PMForm n₁}
    (π : LKDAGProof n₁ (fun _ => False) [⟨true, A⟩]) :
    ∃ πL : LKDAGProof (n₁ + n₂) (fun _ => False) [⟨true, liftPMFormLeft n₂ A⟩],
      πL.steps.length = π.steps.length := by
  have hcl : ∀ st : LKDAGStep n₁, (liftLKStepLeft n₂ st).seq = st.seq.map (liftSignedLeft n₂) := by
    intro st; cases st <;> rfl
  have hvalid : ∀ (ss : List (LKDAGStep n₁)) (prev : List (Seq n₁)),
      lkDAGValid (fun _ => False) prev ss →
      lkDAGValid (fun _ => False) (prev.map (List.map (liftSignedLeft n₂)))
        (ss.map (liftLKStepLeft n₂)) := by
    intro ss
    induction ss with
    | nil => intro _ _; trivial
    | cons st ts ih =>
        intro prev hv
        have hs : (liftLKStepLeft n₂ st).isValid (fun _ => False)
            (prev.map (List.map (liftSignedLeft n₂))) := by
          cases st with
          | axiomContradiction B S =>
              exact ⟨List.mem_map.mpr ⟨_, hv.1.1, rfl⟩, List.mem_map.mpr ⟨_, hv.1.2, rfl⟩⟩
          | weaken idx S =>
              obtain ⟨S₁, hg, hsub⟩ := hv.1
              refine ⟨S₁.map (liftSignedLeft n₂), by simp [List.getElem?_map, hg], fun x hx => ?_⟩
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨y, hsub y hy, rfl⟩
          | alpha idx sf αi S =>
              obtain ⟨S₁, cs, hg, hsf, hα, hm, heq⟩ := hv.1
              refine ⟨S₁.map (liftSignedLeft n₂), cs.map (liftSignedLeft n₂),
                by simp [List.getElem?_map, hg], List.mem_map.mpr ⟨_, hsf, rfl⟩,
                by rw [alphaComponents_liftLeft, hα]; rfl, List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩
              intro x; constructor
              · intro hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                rcases (heq y).mp hy with rfl | hyS
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map.mpr ⟨y, hyS, rfl⟩)
              · rintro (rfl | hxS)
                · exact List.mem_map.mpr ⟨αi, (heq αi).mpr (Or.inl rfl), rfl⟩
                · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxS
                  exact List.mem_map.mpr ⟨y, (heq y).mpr (Or.inr hy), rfl⟩
          | beta i₁ i₂ sf S =>
              obtain ⟨S₁, S₂, b₁, b₂, hg1, hg2, hsf, hβ, he1, he2⟩ := hv.1
              refine ⟨S₁.map (liftSignedLeft n₂), S₂.map (liftSignedLeft n₂),
                liftSignedLeft n₂ b₁, liftSignedLeft n₂ b₂,
                by simp [List.getElem?_map, hg1], by simp [List.getElem?_map, hg2],
                List.mem_map.mpr ⟨_, hsf, rfl⟩, by rw [betaComponents_liftLeft, hβ]; rfl, ?_, ?_⟩
              · intro x; constructor
                · intro hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                  rcases (he1 y).mp hy with rfl | hyS
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map.mpr ⟨y, hyS, rfl⟩)
                · rintro (rfl | hxS)
                  · exact List.mem_map.mpr ⟨b₁, (he1 b₁).mpr (Or.inl rfl), rfl⟩
                  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxS
                    exact List.mem_map.mpr ⟨y, (he1 y).mpr (Or.inr hy), rfl⟩
              · intro x; constructor
                · intro hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                  rcases (he2 y).mp hy with rfl | hyS
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map.mpr ⟨y, hyS, rfl⟩)
                · rintro (rfl | hxS)
                  · exact List.mem_map.mpr ⟨b₂, (he2 b₂).mpr (Or.inl rfl), rfl⟩
                  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxS
                    exact List.mem_map.mpr ⟨y, (he2 y).mpr (Or.inr hy), rfl⟩
          | cut i₁ i₂ B S =>
              obtain ⟨_, _, _, _, hfalse, _⟩ := hv.1
              exact False.elim hfalse
        refine ⟨hs, ?_⟩
        have hm := ih (prev ++ [st.seq]) hv.2
        rw [List.map_append, List.map_singleton] at hm
        rw [hcl]; exact hm
  have hne : π.steps.map (liftLKStepLeft n₂) ≠ [] := fun h => π.nonempty (List.eq_nil_of_map_eq_nil h)
  have hlast : ((π.steps.map (liftLKStepLeft n₂)).getLast hne).seq = [⟨true, liftPMFormLeft n₂ A⟩] := by
    rw [List.getLast_map hne, hcl, π.last_eq]; rfl
  exact ⟨⟨π.steps.map (liftLKStepLeft n₂), hvalid π.steps [] π.valid, hne, hlast⟩, List.length_map _⟩

private theorem liftLKDAGProofRight (n₁ : Nat) {n₂ : Nat} {A : PMForm n₂}
    (π : LKDAGProof n₂ (fun _ => False) [⟨true, A⟩]) :
    ∃ πR : LKDAGProof (n₁ + n₂) (fun _ => False) [⟨true, liftPMFormRight n₁ A⟩],
      πR.steps.length = π.steps.length := by
  have hcl : ∀ st : LKDAGStep n₂, (liftLKStepRight n₁ st).seq = st.seq.map (liftSignedRight n₁) := by
    intro st; cases st <;> rfl
  have hvalid : ∀ (ss : List (LKDAGStep n₂)) (prev : List (Seq n₂)),
      lkDAGValid (fun _ => False) prev ss →
      lkDAGValid (fun _ => False) (prev.map (List.map (liftSignedRight n₁)))
        (ss.map (liftLKStepRight n₁)) := by
    intro ss
    induction ss with
    | nil => intro _ _; trivial
    | cons st ts ih =>
        intro prev hv
        have hs : (liftLKStepRight n₁ st).isValid (fun _ => False)
            (prev.map (List.map (liftSignedRight n₁))) := by
          cases st with
          | axiomContradiction B S =>
              exact ⟨List.mem_map.mpr ⟨_, hv.1.1, rfl⟩, List.mem_map.mpr ⟨_, hv.1.2, rfl⟩⟩
          | weaken idx S =>
              obtain ⟨S₁, hg, hsub⟩ := hv.1
              refine ⟨S₁.map (liftSignedRight n₁), by simp [List.getElem?_map, hg], fun x hx => ?_⟩
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨y, hsub y hy, rfl⟩
          | alpha idx sf αi S =>
              obtain ⟨S₁, cs, hg, hsf, hα, hm, heq⟩ := hv.1
              refine ⟨S₁.map (liftSignedRight n₁), cs.map (liftSignedRight n₁),
                by simp [List.getElem?_map, hg], List.mem_map.mpr ⟨_, hsf, rfl⟩,
                by rw [alphaComponents_liftRight, hα]; rfl, List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩
              intro x; constructor
              · intro hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                rcases (heq y).mp hy with rfl | hyS
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map.mpr ⟨y, hyS, rfl⟩)
              · rintro (rfl | hxS)
                · exact List.mem_map.mpr ⟨αi, (heq αi).mpr (Or.inl rfl), rfl⟩
                · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxS
                  exact List.mem_map.mpr ⟨y, (heq y).mpr (Or.inr hy), rfl⟩
          | beta i₁ i₂ sf S =>
              obtain ⟨S₁, S₂, b₁, b₂, hg1, hg2, hsf, hβ, he1, he2⟩ := hv.1
              refine ⟨S₁.map (liftSignedRight n₁), S₂.map (liftSignedRight n₁),
                liftSignedRight n₁ b₁, liftSignedRight n₁ b₂,
                by simp [List.getElem?_map, hg1], by simp [List.getElem?_map, hg2],
                List.mem_map.mpr ⟨_, hsf, rfl⟩, by rw [betaComponents_liftRight, hβ]; rfl, ?_, ?_⟩
              · intro x; constructor
                · intro hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                  rcases (he1 y).mp hy with rfl | hyS
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map.mpr ⟨y, hyS, rfl⟩)
                · rintro (rfl | hxS)
                  · exact List.mem_map.mpr ⟨b₁, (he1 b₁).mpr (Or.inl rfl), rfl⟩
                  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxS
                    exact List.mem_map.mpr ⟨y, (he1 y).mpr (Or.inr hy), rfl⟩
              · intro x; constructor
                · intro hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                  rcases (he2 y).mp hy with rfl | hyS
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map.mpr ⟨y, hyS, rfl⟩)
                · rintro (rfl | hxS)
                  · exact List.mem_map.mpr ⟨b₂, (he2 b₂).mpr (Or.inl rfl), rfl⟩
                  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxS
                    exact List.mem_map.mpr ⟨y, (he2 y).mpr (Or.inr hy), rfl⟩
          | cut i₁ i₂ B S =>
              obtain ⟨_, _, _, _, hfalse, _⟩ := hv.1
              exact False.elim hfalse
        refine ⟨hs, ?_⟩
        have hm := ih (prev ++ [st.seq]) hv.2
        rw [List.map_append, List.map_singleton] at hm
        rw [hcl]; exact hm
  have hne : π.steps.map (liftLKStepRight n₁) ≠ [] := fun h => π.nonempty (List.eq_nil_of_map_eq_nil h)
  have hlast : ((π.steps.map (liftLKStepRight n₁)).getLast hne).seq = [⟨true, liftPMFormRight n₁ A⟩] := by
    rw [List.getLast_map hne, hcl, π.last_eq]; rfl
  exact ⟨⟨π.steps.map (liftLKStepRight n₁), hvalid π.steps [] π.valid, hne, hlast⟩, List.length_map _⟩

/-- **Cut-Free `2 ^ O(n)` Refutation of `disjPowPMForm hn₀ F m hm`:**
Composing `cutFree_cnfPMForm_refutation` across `m ≥ 1` disjoint copies via `cutFree_disj_compose`
produces a cut-free `LKDAGProof` refuting `[⟨true, disjPowPMForm hn₀ F m hm⟩]` of size at most
`m * ((D + 1) ^ n₀ * (2 * D + 2) * (F.length + 4 * D + 6) + 3)`. -/
theorem cutFree_disjPowPMForm_refutation {n₀ D : Nat} (hn₀ : 0 < n₀) (F : CNF n₀)
    (hD : ∀ c ∈ F, c.length ≤ D) (hunsat : F.Unsatisfiable) :
    ∀ (m : Nat) (hm : 1 ≤ m),
      ∃ π : LKDAGProof (disjPowVars n₀ m) (fun _ => False) [⟨true, disjPowPMForm hn₀ F m hm⟩],
        lkDAGIsCutFree π ∧
        π.steps.length ≤ m * ((D + 1) ^ n₀ * (2 * D + 2) * (F.length + 4 * D + 6) + 3)
  | 0, hm => False.elim (by omega)
  | 1, _ => by
      obtain ⟨π₀, hcf₀, hsz₀⟩ := cutFree_cnfPMForm_refutation hn₀ F hD hunsat
      exact ⟨π₀, hcf₀, by simpa [disjPowPMForm, Nat.one_mul] using le_trans hsz₀ (Nat.le_add_right _ 3)⟩
  | k + 2, _ => by
      obtain ⟨π₀, _, hsz₀⟩ := cutFree_cnfPMForm_refutation hn₀ F hD hunsat
      obtain ⟨pf1, _, hsz₁⟩ := cutFree_disjPowPMForm_refutation hn₀ F hD hunsat (k + 1)
        (Nat.succ_le_succ (Nat.zero_le k))
      obtain ⟨πL, hL⟩ := liftLKDAGProofLeft (disjPowVars n₀ (k + 1)) π₀
      obtain ⟨πR, hR⟩ := liftLKDAGProofRight n₀ pf1
      obtain ⟨π, hcf, hsz⟩ := cutFree_disj_compose _ _ πL πR
      refine ⟨π, hcf, ?_⟩
      rw [hsz, hL, hR]
      rw [Nat.succ_mul]
      omega

/-- **Representation-Dependence Binary-Disjunction Dichotomy (`pm23_binary_disj_dichotomy_absrw`):**
For every `n ≥ 6644` and unsatisfiable `b : Fin (2 * n) → Bool`, let
`F₀ := f2LinearSystemCNF (explicitExpanderMat n) b`, `F_cnf := disjPowCNF F₀ n`, and
`F_disj := disjPowPMForm (by omega) F₀ n (by omega)`:
1. `F_disj` and `F_cnf` are semantically identical on every assignment (`F_disj.eval a = F_cnf.eval a`).
2. `F_disj` admits a **cut-free** `LKDAGProof` of size `≤ n * (9 ^ n * 18 * (512 * n + 38) + 3)` (`2 ^ O(n)`).
3. `F_cnf` admits a `DAGResProof` of width `≤ 9 * n` and size `≤ (1024 * n) ^ n` (`n ^ O(n)`).
4. Yet **every** CNF-`LKMinusCNFProof F_cnf` requires width `> n * (n / 604 - 10)` and size
   `≥ 2 ^ ((n / 604 - 10) ^ 2 / 8)` (`2 ^ Ω(n²)`). -/
theorem pm23_binary_disj_dichotomy_absrw (n : Nat) (hn : 6644 ≤ n)
    (b : Fin (2 * n) → Bool) (hU : (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable) :
    let F₀ := f2LinearSystemCNF (explicitExpanderMat n) b
    let F_cnf := disjPowCNF F₀ n
    let F_disj := disjPowPMForm (by omega : 0 < n) F₀ n (by omega : 1 ≤ n)
    (∀ a, F_disj.eval a = F_cnf.eval a) ∧
    (∃ πCF : LKDAGProof (disjPowVars n n) (fun _ => False) [⟨true, F_disj⟩],
      lkDAGIsCutFree πCF ∧ πCF.steps.length ≤ n * (9 ^ n * 18 * (512 * n + 38) + 3)) ∧
    (∃ πR : DAGResProof F_cnf, πR.width ≤ 9 * n ∧ πR.size ≤ (1024 * n) ^ n) ∧
    (∀ πLK : LKMinusCNFProof F_cnf, n * (n / 604 - 10) < πLK.width ∧
      2 ^ ((n / 604 - 10) ^ 2 / 8) ≤ πLK.size) := by
  intro F₀ F_cnf F_disj
  have hwt := explicitExpanderMat_rowWeight_le_8 n (by omega)
  have hD : ∀ c ∈ F₀, c.length ≤ 8 := fun c hc => by
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    exact le_trans (parityClausesAux_len_le _ _ c hci) (hwt i)
  have hlen0 : F₀.length ≤ 512 * n := f2LinearSystemCNF_length_le_explicit (by omega) b
  obtain ⟨πCF, hcf, hszCF⟩ := cutFree_disjPowPMForm_refutation (by omega : 0 < n) F₀ hD hU n (by omega)
  have hsep := pm23_thm9_4_superpoly_sep_absrw n hn b hU
  obtain ⟨πR, hwR, _, hszR⟩ := hsep.2.2.2.2.1
  refine ⟨fun a => eval_disjPowPMForm_eq_disjPowCNF (by omega) F₀ (by omega) a,
    ⟨πCF, hcf, le_trans hszCF ?_⟩, ⟨πR, hwR, hszR⟩, hsep.2.2.2.2.2⟩
  have hmono : (8 + 1) ^ n * (2 * 8 + 2) * (F₀.length + 4 * 8 + 6) + 3 ≤
      9 ^ n * 18 * (512 * n + 38) + 3 := by
    have h1 : F₀.length + 4 * 8 + 6 ≤ 512 * n + 38 := by omega
    have h2 : (8 + 1) ^ n * (2 * 8 + 2) = 9 ^ n * 18 := rfl
    rw [h2]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) 3
  exact Nat.mul_le_mul_left n hmono

end PNP.PM23CutFreeSizeWidthAndSuperpolySep