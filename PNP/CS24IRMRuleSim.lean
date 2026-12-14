/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CS24PolicyCore
import PNP.IRMCalcCore

/-!
# CS24 `IR(M)-calc` Rule Simulation in `EF + ∀-red` (Section 5)

This module formalizes the polynomial simulation of `IR(M)-calc` by Extended Frege with
universal reduction (`EF + ∀-red`) following Chew and Slivovsky (*Towards Uniform Certification
in QBF*, *LMCS* 20(1:14), 2024, Section 5):

1. Clause and annotation transport combinators (`qef_conClause_of_subset`,
   `qef_conClause_transport`, `qef_annoPForm_pointwise`).
2. Axiom simulation (`qef_simulates_irmStep_axiom`).
3. Boolean/`*` instantiation split (`[CS24-PREINST]`: `splitLDAnnotBool`,
   `splitLDAnnotStar`), general LD instantiation (`qef_instLD_step`,
   `qef_preinst_bool_step`, `qef_preinst_star_step`), and `IRMStep.inst`
   simulation (`qef_simulates_irmStep_inst`).
4. Merge simulation (`qef_simulates_irmStep_merge`).
-/

namespace PNP.CS24IRMRuleSim

open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeAC0Compile
open PNP.QBFFregeGenuineTransfer
open PNP.CS24PolicyCore

/-! ## Section 1: Opaque Cost Helpers, Matrix Ax, Lookup Specs, & Clause Transport -/

private theorem sch_pos : 0 < schemaMaxTree :=
  Nat.pow_pos (by omega)

private theorem sch_mul_le {a b : Nat} (h : a ≤ b) :
    schemaMaxTree * a ≤ schemaMaxTree * b :=
  Nat.mul_le_mul_left _ h

private theorem sch_k_le (k1 k2 a b : Nat) (hk : k1 ≤ k2) (hab : a ≤ b) :
    k1 * (schemaMaxTree * a) ≤ k2 * (schemaMaxTree * b) :=
  Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hab)

private theorem cs24_mem_zipIdx_iff {α : Type} {xs : List α} {x : α} {i : Nat} :
    (x, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i]'hi = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, h⟩
    have hkl : k < xs.length := by simpa using hk
    simp only [List.getElem_zipIdx, Prod.mk.injEq] at h
    obtain ⟨rfl, hik⟩ := h
    have hk_eq : k = i := by omega
    subst hk_eq
    exact ⟨hkl, by simp⟩
  · rintro ⟨hi, rfl⟩
    refine ⟨i, by simpa using hi, ?_⟩
    simp [List.getElem_zipIdx]

private theorem wrapOr_nil : wrapOr [] = PForm.bot := by
  simp [wrapOr]

private theorem wrapOr_cons (a : PForm) (as : List PForm) :
    wrapOr (a :: as) = a.or (wrapOr as) := by
  simp [wrapOr]

private theorem wrapAnd_nil : wrapAnd [] = PForm.top := by
  simp [wrapAnd]

private theorem wrapAnd_cons (a : PForm) (as : List PForm) :
    wrapAnd (a :: as) = a.and (wrapAnd as) := by
  simp [wrapAnd]

private theorem qClauseToPForm_eq_wrapOr (c : QClause) :
    qClauseToPForm c = wrapOr (c.map qLitToPForm) := by
  induction c with
  | nil => simp [qClauseToPForm, wrapOr_nil]
  | cons l ls ih =>
      simp only [qClauseToPForm, List.map_cons, wrapOr_cons]
      rw [← ih]

private theorem formSize_qLitToPForm_le (l : QLit) :
    (qLitToPForm l).formSize ≤ 4 := by
  cases h : l.sign <;> simp [qLitToPForm, h, PForm.neg, PForm.formSize]

private theorem maxVarSucc_qLitToPForm_le {N : Nat} {l : QLit} (hl : l.var < N) :
    (qLitToPForm l).maxVarSucc ≤ N := by
  cases h : l.sign <;> simp [qLitToPForm, h, PForm.neg, PForm.maxVarSucc] <;> omega

private theorem formSize_qClauseToPForm_le (c : QClause) :
    (qClauseToPForm c).formSize ≤ c.length * 8 + 1 := by
  induction c with
  | nil => simp [qClauseToPForm, PForm.formSize]
  | cons l ls ih =>
      have hl := formSize_qLitToPForm_le l
      have hsub : qClauseToPForm (l :: ls) = (qLitToPForm l).or (qClauseToPForm ls) := rfl
      rw [hsub]
      simp only [PForm.or, PForm.neg, PForm.formSize, List.length_cons]
      omega

private theorem qefRun_append_map (prev : List PForm) (ss : List QEFStep) :
    qefRun prev ss = prev ++ ss.map QEFStep.formula := by
  induction ss generalizing prev with
  | nil => simp [qefRun]
  | cons s rest ih =>
      simp only [qefRun, List.map_cons]
      rw [ih (prev ++ [s.formula]), List.append_assoc, List.singleton_append]

/-- Derive any clause from `Φ.matrix` directly inside `QEFDerives`. -/
theorem qef_of_matrix {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) {raw : QClause} (hmem : raw ∈ Φ.matrix) :
    QEFDerives Φ base defs avail (qClauseToPForm raw) (qClauseToPForm raw).formSize := by
  intro pre hval _
  let φ := qClauseToPForm raw
  let s := QEFStep.prop (GenFregeStep.hyp φ)
  have hmax : φ.maxVarSucc ≤ base + defs.length := by
    refine maxVarSucc_qClauseToPForm_le raw fun l hl => ?_
    exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hmem hl) (by omega)
  have hmem_m : φ ∈ pcnfMatrixPForms Φ := List.mem_map.mpr ⟨raw, hmem, rfl⟩
  have hstep : QEFStep.isValid Φ base defs (qefRun [] pre) s = true := by
    simp only [QEFStep.isValid, s, GenFregeStep.isValid, GenFregeStep.formula, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨List.mem_append_right _ hmem_m, decide_eq_true hmax⟩
  refine ⟨[s], ?_, ?_, ?_⟩
  · rw [qefStepsValid_append, hval]
    simp [qefStepsValid, hstep]
  · simp [s, PForm.listFormSize, GenFregeStep.formula, QEFStep.formula, φ]
  · simp [s, GenFregeStep.formula, QEFStep.formula, φ]

private theorem irLookup_append (a b : List (Nat × Bool)) (u : Nat) :
    irLookup (a ++ b) u = match irLookup a u with | some x => some x | none => irLookup b u := by
  induction a with
  | nil => simp [irLookup]
  | cons p rest ih =>
      simp only [irLookup, List.cons_append, List.find?_cons] at ih ⊢
      by_cases hp : (p.1 == u) = true
      · simp [hp]
      · have hpf : (p.1 == u) = false := Bool.eq_false_iff.mpr hp
        simp only [hpf]
        exact ih

private theorem irmLookup_append (a b : List (Nat × LDPol)) (u : Nat) :
    irmLookup (a ++ b) u = match irmLookup a u with | some x => some x | none => irmLookup b u := by
  induction a with
  | nil => simp [irmLookup]
  | cons p rest ih =>
      simp only [irmLookup, List.cons_append, List.find?_cons] at ih ⊢
      by_cases hp : (p.1 == u) = true
      · simp [hp]
      · have hpf : (p.1 == u) = false := Bool.eq_false_iff.mpr hp
        simp only [hpf]
        exact ih

private theorem irmLookup_irmBoolAnnot (ξ : List (Nat × Bool)) (u : Nat) :
    irmLookup (irmBoolAnnot ξ) u = (irLookup ξ u).map ldPolOfBool := by
  induction ξ with
  | nil => simp [irmBoolAnnot, irmLookup, irLookup]
  | cons p rest ih =>
      obtain ⟨w, b⟩ := p
      simp only [irmBoolAnnot, List.map_cons, irmLookup, irLookup, List.find?_cons] at ih ⊢
      by_cases hw : (w == u) = true
      · simp [hw]
      · have hwf : (w == u) = false := Bool.eq_false_iff.mpr hw
        simp only [hwf]
        exact ih

private theorem find?_filterMap_prefix {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    (f : Quant × Nat → Option (Nat × LDPol))
    (hf : ∀ q w p, f (q, w) = some p → p.1 = w) (u : Nat) :
    (P.filterMap f).find? (fun p => p.1 == u) =
      match P.find? (fun e => e.2 == u && (f e).isSome) with
      | some e => f e
      | none => none := by
  induction P with
  | nil => simp
  | cons hd tl ih =>
      obtain ⟨q, w⟩ := hd
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have ih' := ih hnodup.2
      simp only [List.filterMap_cons, List.find?_cons]
      cases hfw : f (q, w) with
      | none =>
          simp only [Option.isSome_none, Bool.and_false]
          exact ih'
      | some res =>
          obtain ⟨rw, rp⟩ := res
          have hrw : rw = w := hf q w (rw, rp) hfw
          subst hrw
          simp only [Option.isSome_some, Bool.and_true, List.find?_cons]
          by_cases hwu : (rw == u) = true
          · simp [hwu, hfw]
          · have hwf : (rw == u) = false := Bool.eq_false_iff.mpr hwu
            simp only [hwf]
            exact ih'

private theorem quantOf_find?_nodup {P : Prefix} (hnodup : (P.map Prod.snd).Nodup) (u : Nat) :
    (∃ q, P.find? (fun e => e.2 == u) = some (q, u) ∧ quantOf P u = some q) ∨
    (P.find? (fun e => e.2 == u) = none ∧ quantOf P u = none) := by
  induction P with
  | nil => simp [quantOf]
  | cons hd tl ih =>
      obtain ⟨q, w⟩ := hd
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases ih hnodup.2 with ⟨q', hf, hq⟩ | ⟨hf, hq⟩
      · by_cases hw : u = w
        · subst hw
          refine Or.inl ⟨q, by simp, by simp [quantOf]⟩
        · have hwf : (w == u) = false := beq_false_of_ne (Ne.symm hw)
          refine Or.inl ⟨q', by simp [hwf, hf], by simp [quantOf, hw, hq]⟩
      · by_cases hw : u = w
        · subst hw
          refine Or.inl ⟨q, by simp, by simp [quantOf]⟩
        · have hwf : (w == u) = false := beq_false_of_ne (Ne.symm hw)
          exact Or.inr ⟨by simp [hwf, hf], by simp [quantOf, hw, hq]⟩

private theorem find?_prefix_cond {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    (g : Quant × Nat → Bool) (u : Nat) :
    P.find? (fun e => e.2 == u && g e) =
      match P.find? (fun e => e.2 == u) with
      | some e => if g e then some e else none
      | none => none := by
  induction P with
  | nil => simp
  | cons hd tl ih =>
      obtain ⟨q, w⟩ := hd
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.find?_cons]
      by_cases hwu : (w == u) = true
      · have heq : w = u := eq_of_beq hwu
        subst heq
        have hnone_tl : tl.find? (fun e => e.2 == w && g e) = none := by
          by_contra hne
          cases htl : tl.find? (fun e => e.2 == w && g e) with
          | none => exact hne htl
          | some e =>
              have hm := List.mem_of_find?_eq_some htl
              have hpr := List.find?_some (p := fun e : Quant × Nat => e.2 == w && g e) htl
              have hwe : e.2 = w := eq_of_beq (Bool.and_eq_true_iff.mp hpr).1
              exact hnodup.1 (List.mem_map.mpr ⟨e, hm, hwe⟩)
        by_cases hg : g (q, w) = true
        · simp [hg]
        · have hgf : g (q, w) = false := Bool.eq_false_iff.mpr hg
          simp [hgf, hnone_tl]
      · have hwf : (w == u) = false := Bool.eq_false_iff.mpr hwu
        simp only [hwf, Bool.false_and]
        exact ih hnodup.2

private theorem find?_prefix_snd_eq {P : Prefix} (hnodup : (P.map Prod.snd).Nodup) (u : Nat) :
    P.find? (fun e => e.2 == u) = Option.map (fun q => (q, u)) (quantOf P u) := by
  rcases quantOf_find?_nodup hnodup u with ⟨q, hf, hq⟩ | ⟨hf, hq⟩
  · simp [hf, hq]
  · simp [hf, hq]

private theorem irmLookup_filterMap_prefix {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    (f : Quant × Nat → Option (Nat × LDPol))
    (hf : ∀ q w p, f (q, w) = some p → p.1 = w) (u : Nat) :
    irmLookup (P.filterMap f) u =
      match quantOf P u with
      | some q => Option.map Prod.snd (f (q, u))
      | none => none := by
  dsimp only [irmLookup]
  rw [find?_filterMap_prefix hnodup f hf u, find?_prefix_cond hnodup _ u, find?_prefix_snd_eq hnodup u]
  cases quantOf P u with
  | none => rfl
  | some q =>
      dsimp only
      cases hfu : f (q, u) with
      | none => simp [hfu]
      | some res => simp [hfu]

/-- Exact lookup formula for `irmCanonAnnot` on well-formed prefixes. -/
theorem irmLookup_irmCanonAnnot (P : Prefix) (hnodup : (P.map Prod.snd).Nodup)
    (x u : Nat) (τ : List (Nat × LDPol)) :
    irmLookup (irmCanonAnnot P x τ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then irmLookup τ u else none := by
  unfold irmCanonAnnot
  rw [irmLookup_filterMap_prefix hnodup _ (fun q w p hp => by
    dsimp only at hp
    split_ifs at hp with hc
    · rcases Option.map_eq_some_iff.mp hp with ⟨a, _, rfl⟩; rfl)]
  cases hq : quantOf P u with
  | none =>
      have hu : isUnivVar P u = false := by simp [isUnivVar, hq]
      simp [hu]
  | some q =>
      have hu : isUnivVar P u = (q == Quant.univ) := by simp [isUnivVar, hq]
      simp only [hu]
      by_cases hcond : (q == Quant.univ && decide (levelOf P u < levelOf P x)) = true
      · simp only [hcond, ↓reduceIte]
        cases hlu : irmLookup τ u with
        | none => simp
        | some a => simp
      · have hcf : (q == Quant.univ && decide (levelOf P u < levelOf P x)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hcf]

/-- Exact lookup formula for `irmMergeAnnot` on well-formed prefixes. -/
theorem irmLookup_irmMergeAnnot (P : Prefix) (hnodup : (P.map Prod.snd).Nodup)
    (x u : Nat) (τ₁ τ₂ : List (Nat × LDPol)) :
    irmLookup (irmMergeAnnot P x τ₁ τ₂) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then
        match irmLookup τ₁ u, irmLookup τ₂ u with
        | some p₁, some p₂ => some (mergeLDPol p₁ p₂)
        | _, _ => none
      else none := by
  unfold irmMergeAnnot
  rw [irmLookup_filterMap_prefix hnodup _ (fun q w p hp => by
    dsimp only at hp
    split_ifs at hp with hc
    · cases h1 : irmLookup τ₁ w <;> cases h2 : irmLookup τ₂ w <;> simp [h1, h2] at hp
      rcases hp with rfl; rfl)]
  cases hq : quantOf P u with
  | none =>
      have hu : isUnivVar P u = false := by simp [isUnivVar, hq]
      simp [hu]
  | some q =>
      have hu : isUnivVar P u = (q == Quant.univ) := by simp [isUnivVar, hq]
      simp only [hu]
      by_cases hcond : (q == Quant.univ && decide (levelOf P u < levelOf P x)) = true
      · simp only [hcond, ↓reduceIte]
        cases irmLookup τ₁ u <;> cases irmLookup τ₂ u <;> rfl
      · have hcf : (q == Quant.univ && decide (levelOf P u < levelOf P x)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hcf]

/-- Shared key lists imply equal definedness under `irmLookup`. -/
theorem irmLookup_isSome_of_map_fst {τ₁ τ₂ : List (Nat × LDPol)}
    (heq : τ₁.map Prod.fst = τ₂.map Prod.fst) (u : Nat) :
    (irmLookup τ₁ u).isSome = (irmLookup τ₂ u).isSome := by
  induction τ₁ generalizing τ₂ with
  | nil =>
      cases τ₂ with
      | nil => rfl
      | cons _ _ => simp at heq
  | cons p₁ r₁ ih =>
      cases τ₂ with
      | nil => simp at heq
      | cons p₂ r₂ =>
          simp only [List.map_cons, List.cons.injEq] at heq
          simp only [irmLookup, List.find?_cons]
          have hbeq : (p₁.1 == u) = (p₂.1 == u) := by rw [heq.1]
          by_cases hp : (p₁.1 == u) = true
          · simp [hp, hbeq ▸ hp]
          · have hpf : (p₁.1 == u) = false := Bool.eq_false_iff.mpr hp
            have hpf2 : (p₂.1 == u) = false := hbeq ▸ hpf
            simp only [hpf, hpf2]
            exact ih heq.2

/-- Soundness of `univLitsFalsifying` on every universal literal of a matrix clause. -/
theorem univLitsFalsifying_spec (P : Prefix) (raw : QClause) (ξ : List (Nat × Bool))
    (h : univLitsFalsifying P raw = some ξ) :
    ∀ l ∈ raw, isUnivVar P l.var = true → irLookup ξ l.var = some (!l.sign) := by
  induction raw generalizing ξ with
  | nil => intro _ hm; simp at hm
  | cons hd tl ih =>
      simp only [univLitsFalsifying] at h
      change (match univLitsFalsifying P tl with
        | none => none
        | some acc =>
          if isUnivVar P hd.var = true then
            match irLookup acc hd.var with
            | some b => if (b == !hd.sign) = true then some acc else none
            | none => some ((hd.var, !hd.sign) :: acc)
          else some acc) = some ξ at h
      cases htl : univLitsFalsifying P tl with
      | none => rw [htl] at h; cases h
      | some acc =>
          rw [htl] at h
          have ihtl := ih acc htl
          by_cases hu : isUnivVar P hd.var = true
          · simp only [hu, ↓reduceIte] at h
            cases hlkp : irLookup acc hd.var with
            | some b =>
                rw [hlkp] at h
                by_cases hbeq : (b == !hd.sign) = true
                · have heqb : b = !hd.sign := eq_of_beq hbeq
                  simp only [hbeq, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  intro l hl hlu
                  rcases List.mem_cons.mp hl with rfl | hmem
                  · rw [hlkp, heqb]
                  · exact ihtl l hmem hlu
                · have hbf : (b == !hd.sign) = false := Bool.eq_false_iff.mpr hbeq
                  simp [hbf] at h
            | none =>
                rw [hlkp] at h
                injection h with hξ
                subst hξ
                intro l hl hlu
                rcases List.mem_cons.mp hl with rfl | hmem
                · simp [irLookup]
                · by_cases hvar : l.var = hd.var
                  · exfalso
                    have hsome := ihtl l hmem hlu
                    rw [hvar, hlkp] at hsome
                    cases hsome
                  · have hne : (hd.var == l.var) = false := beq_false_of_ne (Ne.symm hvar)
                    simp only [irLookup, List.find?_cons, hne]
                    exact ihtl l hmem hlu
          · have huf : isUnivVar P hd.var = false := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            intro l hl hlu
            rcases List.mem_cons.mp hl with rfl | hmem
            · rw [hlu] at huf; cases huf
            · exact ihtl l hmem hlu

private theorem irmClauseEq_mem {c₁ c₂ : IRMClause} (heq : irmClauseEq c₁ c₂ = true) :
    ∀ l ∈ c₁, l ∈ c₂ := by
  intro l hl
  simp only [irmClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at heq
  exact heq.1 l hl

private theorem irmClauseEq_mem_symm {c₁ c₂ : IRMClause} (heq : irmClauseEq c₁ c₂ = true) :
    ∀ l ∈ c₂, l ∈ c₁ := by
  intro l hl
  simp only [irmClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at heq
  exact heq.2 l hl

private theorem irmClauseWF_mem {P : Prefix} {c : IRMClause} (hwf : irmClauseWF P c = true)
    {l : IRMLit} (hl : l ∈ c) :
    isExistVar P l.var = true ∧ l.annot = irmCanonAnnot P l.var l.annot := by
  simp only [irmClauseWF, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf l hl

private theorem quantOf_eq_some_of_mem_prefixVars {P : Prefix} {v : Nat}
    (hv : v ∈ P.map Prod.snd) : ∃ q, quantOf P v = some q := by
  induction P with
  | nil => simp at hv
  | cons hd tl ih =>
      obtain ⟨q, w⟩ := hd
      simp only [List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | htl
      · exact ⟨q, by simp [quantOf]⟩
      · by_cases hvw : v = w
        · subst hvw; exact ⟨q, by simp [quantOf]⟩
        · obtain ⟨q', hq'⟩ := ih htl
          exact ⟨q', by simp [quantOf, hvw, hq']⟩

/-- Transitivity under a shared hypothesis `H`. -/
theorem qef_imp_trans_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B C : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (B.imp C)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp C))
      (c1 + c2 + 36 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + C.formSize + 15))) := by
  let K := A.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by
    simp [K, PForm.and, PForm.neg, PForm.maxVarSucc, hmA, hmH]
  have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hK_A := qef_and_left_under hK_ref hmK hmA hmH
  have hK_H := qef_and_right_under hK_ref hmK hmA hmH
  have hK_AB := qef_imp_trans hK_H h1 hmK hmH (by
    simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmA, hmB⟩)
  have hK_BC := qef_imp_trans hK_H h2 hmK hmH (by
    simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmB, hmC⟩)
  have hK_B := qef_mp_under hK_AB hK_A hmK hmA hmB
  have hK_C := qef_mp_under hK_BC hK_B hmK hmB hmC
  have hfin := qef_and_curry_rev hK_C hmA hmH hmC
  refine hfin.mono (fun _ h => h) ?_
  have hsK : K.formSize = A.formSize + H.formSize + 5 := by
    simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
  have hsAB : (A.imp B).formSize = A.formSize + B.formSize + 1 := by simp [PForm.formSize]; omega
  have hsBC : (B.imp C).formSize = B.formSize + C.formSize + 1 := by simp [PForm.formSize]; omega
  let M := H.formSize + A.formSize + B.formSize + C.formSize + 15
  have h0s : schemaMaxTree * (K.formSize + 1) ≤ schemaMaxTree * M := sch_mul_le (by omega)
  have h1s := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
    (by omega) (by omega)
  have h2s := sch_k_le 3 3 (max K.formSize (max H.formSize (A.imp B).formSize) + 1) M
    (by omega) (by omega)
  have h3s := sch_k_le 3 3 (max K.formSize (max H.formSize (B.imp C).formSize) + 1) M
    (by omega) (by omega)
  have h4s := sch_k_le 3 3 (max K.formSize (max A.formSize B.formSize) + 1) M
    (by omega) (by omega)
  have h5s := sch_k_le 3 3 (max K.formSize (max B.formSize C.formSize) + 1) M
    (by omega) (by omega)
  have h6s := sch_k_le 2 2 (max A.formSize (max H.formSize C.formSize) + 1) M
    (by omega) (by omega)
  have h2s' : 2 * (schemaMaxTree * (K.formSize + 1)) ≤ 2 * (schemaMaxTree * M) :=
    Nat.mul_le_mul_left 2 h0s
  dsimp only [M] at h0s h1s h2s h3s h4s h5s h6s h2s'
  omega

/-- Convert `H → ¬A` into `H → (A → G)`. -/
theorem qef_not_to_imp_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A G : PForm} {c : Nat}
    (hneg : QEFDerives Φ base defs avail (H.imp A.neg) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmG : G.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp G))
      (c + 36 * (schemaMaxTree * (H.formSize + A.formSize + G.formSize + 15))) := by
  let K := A.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by
    simp [K, PForm.and, PForm.neg, PForm.maxVarSucc, hmA, hmH]
  have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hK_A := qef_and_left_under hK_ref hmK hmA hmH
  have hK_H := qef_and_right_under hK_ref hmK hmA hmH
  have hK_neg := qef_imp_trans hK_H hneg hmK hmH (by simp [PForm.neg, PForm.maxVarSucc, hmA])
  have hK_G := qef_ex_falso_under hK_A hK_neg hmK hmA hmG
  have hfin := qef_and_curry_rev hK_G hmA hmH hmG
  refine hfin.mono (fun _ h => h) ?_
  have hsK : K.formSize = A.formSize + H.formSize + 5 := by
    simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
  let M := H.formSize + A.formSize + G.formSize + 15
  have h0s : schemaMaxTree * (K.formSize + 1) ≤ schemaMaxTree * M := sch_mul_le (by omega)
  have h1s := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
    (by omega) (by omega)
  have h2s := sch_k_le 3 3 (max K.formSize (max H.formSize A.neg.formSize) + 1) M
    (by omega) (by simp [PForm.neg, PForm.formSize]; omega)
  have h3s := sch_k_le 16 16 (max K.formSize (A.formSize + G.formSize + 6) + 1) M
    (by omega) (by omega)
  have h4s := sch_k_le 2 2 (max A.formSize (max H.formSize G.formSize) + 1) M
    (by omega) (by omega)
  have h2s' : 2 * (schemaMaxTree * (K.formSize + 1)) ≤ 2 * (schemaMaxTree * M) :=
    Nat.mul_le_mul_left 2 h0s
  dsimp only [M] at h0s h1s h2s h3s h4s h2s'
  omega

/-- Curry `((A ∧ H) → G)` into `(H → (A → G))` with clean cost bound. -/
theorem qef_and_imp_to_imp_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A G : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail ((A.and H).imp G) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmG : G.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp G))
      (c + 2 * (schemaMaxTree * (H.formSize + A.formSize + G.formSize + 5))) := by
  have hcur := qef_and_curry_rev h hmA hmH hmG
  refine hcur.mono (fun _ x => x) ?_
  have hs := sch_k_le 2 2 (max A.formSize (max H.formSize G.formSize) + 1)
    (H.formSize + A.formSize + G.formSize + 5) (by omega) (by omega)
  omega

/-- Transport a literal under an annotation implication `H → (anno(P₁, l₁) → anno(P₂, l₂))`
when `l₁` and `l₂` share underlying variable and sign. -/
theorem qef_conLit_of_anno_imp {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H : PForm} {P₁ P₂ : PolicyVars} {l₁ l₂ : IRMLit} {c : Nat}
    (hvar : l₁.var = l₂.var) (hsign : l₁.sign = l₂.sign)
    (hanno : QEFDerives Φ base defs avail
      (H.imp ((annoPForm Φ l₁.var P₁ l₁.annot).imp (annoPForm Φ l₂.var P₂ l₂.annot))) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hp₁ : PolicyValid Φ base defs P₁) (hp₂ : PolicyValid Φ base defs P₂)
    (hl_lt : l₂.var < base + defs.length) :
    QEFDerives Φ base defs avail
      (H.imp ((conLitPForm Φ P₁ l₁).imp (conLitPForm Φ P₂ l₂)))
      (c + 36 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 28 + 30))) := by
  have hbase_eq : irmLitBasePForm l₁ = irmLitBasePForm l₂ := by
    simp [irmLitBasePForm, hvar, hsign]
  let A₁ := annoPForm Φ l₁.var P₁ l₁.annot
  let A₂ := annoPForm Φ l₂.var P₂ l₂.annot
  let B := irmLitBasePForm l₁
  let L₁ := conLitPForm Φ P₁ l₁
  let L₂ := conLitPForm Φ P₂ l₂
  have hmA₁ : A₁.maxVarSucc ≤ base + defs.length := maxVarSucc_annoPForm_le hp₁ _ _
  have hmA₂ : A₂.maxVarSucc ≤ base + defs.length := maxVarSucc_annoPForm_le hp₂ _ _
  have hmB : B.maxVarSucc ≤ base + defs.length :=
    maxVarSucc_irmLitBasePForm_le (by rw [hvar]; exact hl_lt)
  have hmL₁ : L₁.maxVarSucc ≤ base + defs.length := by
    simp [L₁, conLitPForm, A₁, B, PForm.and, PForm.neg, PForm.maxVarSucc, hmA₁, hmB]
  have hmB₂ : (irmLitBasePForm l₂).maxVarSucc ≤ base + defs.length := by
    rw [← hbase_eq]; exact hmB
  have hmL₂ : L₂.maxVarSucc ≤ base + defs.length := by
    simp [L₂, conLitPForm, A₂, PForm.and, PForm.neg, PForm.maxVarSucc, hmA₂, hmB₂]
  let K := L₁.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by
    simp [K, PForm.and, PForm.neg, PForm.maxVarSucc, hmL₁, hmH]
  have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hK_L₁ := qef_and_left_under hK_ref hmK hmL₁ hmH
  have hK_H := qef_and_right_under hK_ref hmK hmL₁ hmH
  have hK_A₁ := qef_and_left_under hK_L₁ hmK hmA₁ hmB
  have hK_B := qef_and_right_under hK_L₁ hmK hmA₁ hmB
  have hK_impl := qef_imp_trans hK_H hanno hmK hmH (by
    simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmA₁, hmA₂⟩)
  have hK_A₂ := qef_mp_under hK_impl hK_A₁ hmK hmA₁ hmA₂
  have hsB2 : (irmLitBasePForm l₂).formSize = B.formSize :=
    congrArg PForm.formSize hbase_eq.symm
  have hK_B2 := hK_B
  rw [hbase_eq] at hK_B2
  have hK_L₂ := qef_and_intro_under hK_A₂ hK_B2 hmK hmA₂ hmB₂
  have hfin := qef_and_curry_rev hK_L₂ hmL₁ hmH hmL₂
  refine hfin.mono (fun _ h => h) ?_
  rw [hsB2]
  have hsA₁ : A₁.formSize ≤ Φ.qprefix.length * 14 + 3 := cs24_annoPForm_formSize_le Φ _ P₁ _
  have hsA₂ : A₂.formSize ≤ Φ.qprefix.length * 14 + 3 := cs24_annoPForm_formSize_le Φ _ P₂ _
  have hsB : B.formSize ≤ 4 := by
    cases h : l₁.sign <;> simp [B, irmLitBasePForm, h, PForm.neg, PForm.formSize]
  have hsL₁ : L₁.formSize ≤ Φ.qprefix.length * 14 + 13 := by
    have : L₁.formSize = A₁.formSize + B.formSize + 5 := by
      simp [L₁, conLitPForm, A₁, B, PForm.and, PForm.neg, PForm.formSize]; omega
    omega
  have hsL₂ : L₂.formSize ≤ Φ.qprefix.length * 14 + 13 := by
    have : L₂.formSize = A₂.formSize + (irmLitBasePForm l₂).formSize + 5 := by
      simp [L₂, conLitPForm, A₂, PForm.and, PForm.neg, PForm.formSize]; omega
    rw [hsB2] at this
    omega
  have hsK : K.formSize ≤ H.formSize + Φ.qprefix.length * 14 + 18 := by
    have : K.formSize = L₁.formSize + H.formSize + 5 := by
      simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
    omega
  let M := H.formSize + Φ.qprefix.length * 28 + 30
  have h0s : schemaMaxTree * (K.formSize + 1) ≤ schemaMaxTree * M := sch_mul_le (by omega)
  have h1s := sch_k_le 4 4 (max K.formSize (L₁.formSize + H.formSize + 6) + 1) M
    (by omega) (by omega)
  have h2s := sch_k_le 4 4 (max K.formSize (A₁.formSize + B.formSize + 6) + 1) M
    (by omega) (by omega)
  have h3s := sch_k_le 3 3 (max K.formSize (max H.formSize (A₁.imp A₂).formSize) + 1) M
    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
  have h4s := sch_k_le 3 3 (max K.formSize (max A₁.formSize A₂.formSize) + 1) M
    (by omega) (by omega)
  have h5s := sch_k_le 3 3 (max K.formSize (max A₂.formSize B.formSize) + 1) M
    (by omega) (by omega)
  have h6s := sch_k_le 2 2 (max L₁.formSize (max H.formSize L₂.formSize) + 1) M
    (by omega) (by omega)
  dsimp only [A₁, A₂, B, L₁, L₂, conLitPForm, M] at h0s h1s h2s h3s h4s h5s h6s ⊢
  omega

/-- Transport a clause by subset inclusion `c₁ ⊆ c₂` under `H`. -/
theorem qef_conClause_of_subset {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H : PForm} {P : PolicyVars} {c₁ c₂ : IRMClause}
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hge : pcnfVarBound Φ ≤ base) (hp : PolicyValid Φ base defs P)
    (hwf1 : irmClauseWF Φ.qprefix c₁ = true) (hwf2 : irmClauseWF Φ.qprefix c₂ = true)
    (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    QEFDerives Φ base defs avail (H.imp ((conClausePForm Φ P c₁).imp (conClausePForm Φ P c₂)))
      ((c₁.length + 1) * ((c₂.length + 1) *
        (32 * schemaMaxTree *
          (H.formSize + c₁.length * (Φ.qprefix.length * 14 + 14) +
            c₂.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 14 + 30)))) := by
  let fs₁ := c₁.map (conLitPForm Φ P)
  let fs₂ := c₂.map (conLitPForm Φ P)
  let G := conClausePForm Φ P c₂
  have hmG : G.maxVarSucc ≤ base + defs.length := maxVarSucc_conClausePForm_le hge hp hwf2
  have hm_fs₁ : ∀ g ∈ fs₁, g.maxVarSucc ≤ base + defs.length := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp (irmClauseWF_mem hwf1 hl).1
  have hm_fs₂ : ∀ g ∈ fs₂, g.maxVarSucc ≤ base + defs.length := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp (irmClauseWF_mem hwf2 hl).1
  let K := Φ.qprefix.length * 14 + 11
  have hk_fs₁ : ∀ g ∈ fs₁, g.formSize ≤ K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, _, rfl⟩; exact cs24_conLitPForm_formSize_le Φ P l
  have hk_fs₂ : ∀ g ∈ fs₂, g.formSize ≤ K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, _, rfl⟩; exact cs24_conLitPForm_formSize_le Φ P l
  let M := H.formSize + c₁.length * (Φ.qprefix.length * 14 + 14) +
    c₂.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 14 + 30
  let S := schemaMaxTree * M
  let cStep := c₂.length * (6 * S) + 2 * S
  have hG_sz : G.formSize ≤ c₂.length * (Φ.qprefix.length * 14 + 14) + 1 :=
    cs24_conClausePForm_formSize_le Φ P c₂
  have hstep : ∀ f ∈ fs₁, QEFDerives Φ base defs avail (H.imp (f.imp G)) cStep := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨l, hl, rfl⟩
    have hf_mem : conLitPForm Φ P l ∈ fs₂ := List.mem_map.mpr ⟨l, hsub l hl, rfl⟩
    have hmem := qef_wrapOr_mem (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      fs₂ hf_mem hm_fs₂ hk_fs₂
    have hm1 := maxVarSucc_conLitPForm_le hge hp (irmClauseWF_mem hwf1 hl).1
    have hfin := qef_imp_const hmem hmH (by
      simp only [PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨hm1, hmG⟩)
    refine hfin.mono (fun _ h => h) ?_
    have hfl := cs24_conLitPForm_formSize_le Φ P l
    have hlen2 : fs₂.length = c₂.length := List.length_map ..
    have hK14 : c₂.length * (K + 3) = c₂.length * (Φ.qprefix.length * 14 + 14) :=
      congrArg (c₂.length * ·) (Nat.add_assoc _ 11 3)
    have hs1 := sch_k_le 6 6 (c₂.length * (K + 3) + K + 10) M (by omega)
      (by dsimp only [M]; rw [hK14]; dsimp only [K]; omega)
    have hm1' : c₂.length * (6 * schemaMaxTree * (c₂.length * (K + 3) + K + 10)) ≤
        c₂.length * (6 * S) := by
      refine Nat.mul_le_mul_left _ ?_
      calc 6 * schemaMaxTree * (c₂.length * (K + 3) + K + 10)
          = 6 * (schemaMaxTree * (c₂.length * (K + 3) + K + 10)) := by ring
        _ ≤ 6 * (schemaMaxTree * M) := hs1
    have hs2 : 2 * (schemaMaxTree * (max H.formSize ((conLitPForm Φ P l).imp (wrapOr fs₂)).formSize + 1)) ≤
        2 * S := by
      refine Nat.mul_le_mul_left 2 (sch_mul_le ?_)
      have himp : ((conLitPForm Φ P l).imp (wrapOr fs₂)).formSize =
          1 + (conLitPForm Φ P l).formSize + G.formSize := by simp [PForm.formSize, G]; rfl
      rw [himp]; dsimp only [M]; omega
    rw [hlen2]; dsimp only [cStep]; omega
  have helim := qef_wrapOr_elim_under H G hmH hmG fs₁ hm_fs₁ hk_fs₁ hstep
  refine helim.mono (fun _ h => h) ?_
  have hlen1 : fs₁.length = c₁.length := List.length_map ..
  rw [hlen1]
  have hK14_1 : c₁.length * (K + 3) = c₁.length * (Φ.qprefix.length * 14 + 14) :=
    congrArg (c₁.length * ·) (Nat.add_assoc _ 11 3)
  have h24 : 24 * schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10) ≤
      24 * S := by
    have := sch_k_le 24 24 (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10) M
      (by omega) (by dsimp only [M]; rw [hK14_1]; dsimp only [K]; omega)
    calc 24 * schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10)
        = 24 * (schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10)) := by ring
      _ ≤ 24 * S := this
  have h_in : cStep + 24 * schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10) ≤
      (c₂.length + 1) * (32 * schemaMaxTree * M) := by
    have h1 : c₂.length * (6 * S) ≤ c₂.length * (32 * S) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : c₂.length * (32 * S) + 32 * S = (c₂.length + 1) * (32 * S) := by ring
    have h3 : (c₂.length + 1) * (32 * S) = (c₂.length + 1) * (32 * schemaMaxTree * M) := by
      dsimp only [S]; ring
    dsimp only [cStep] at h1 ⊢
    omega
  exact Nat.mul_le_mul_left (c₁.length + 1) h_in

/-- General clause transport under `H` when each literal of `c₁` maps to a matching literal of `c₂`. -/
theorem qef_conClause_transport {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H : PForm} {P₁ P₂ : PolicyVars} {c₁ c₂ : IRMClause} {cLit : Nat}
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hge : pcnfVarBound Φ ≤ base)
    (hp₁ : PolicyValid Φ base defs P₁) (hp₂ : PolicyValid Φ base defs P₂)
    (hwf1 : irmClauseWF Φ.qprefix c₁ = true) (hwf2 : irmClauseWF Φ.qprefix c₂ = true)
    (hmap : ∀ l₁ ∈ c₁, ∃ l₂ ∈ c₂, l₁.var = l₂.var ∧ l₁.sign = l₂.sign ∧
      QEFDerives Φ base defs avail
        (H.imp ((annoPForm Φ l₁.var P₁ l₁.annot).imp (annoPForm Φ l₂.var P₂ l₂.annot))) cLit) :
    QEFDerives Φ base defs avail (H.imp ((conClausePForm Φ P₁ c₁).imp (conClausePForm Φ P₂ c₂)))
      ((c₁.length + 1) *
        (cLit + (c₂.length + 1) * (110 * schemaMaxTree *
          (H.formSize + c₁.length * (Φ.qprefix.length * 14 + 14) +
            c₂.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 28 + 50)))) := by
  let fs₁ := c₁.map (conLitPForm Φ P₁)
  let fs₂ := c₂.map (conLitPForm Φ P₂)
  let G := conClausePForm Φ P₂ c₂
  have hmG : G.maxVarSucc ≤ base + defs.length := maxVarSucc_conClausePForm_le hge hp₂ hwf2
  have hm_fs₁ : ∀ g ∈ fs₁, g.maxVarSucc ≤ base + defs.length := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp₁ (irmClauseWF_mem hwf1 hl).1
  have hm_fs₂ : ∀ g ∈ fs₂, g.maxVarSucc ≤ base + defs.length := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp₂ (irmClauseWF_mem hwf2 hl).1
  let K := Φ.qprefix.length * 14 + 11
  have hk_fs₁ : ∀ g ∈ fs₁, g.formSize ≤ K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, _, rfl⟩; exact cs24_conLitPForm_formSize_le Φ P₁ l
  have hk_fs₂ : ∀ g ∈ fs₂, g.formSize ≤ K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, _, rfl⟩; exact cs24_conLitPForm_formSize_le Φ P₂ l
  let M := H.formSize + c₁.length * (Φ.qprefix.length * 14 + 14) +
    c₂.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 28 + 50
  let S := schemaMaxTree * M
  let cStep := cLit + c₂.length * (6 * S) + 80 * S
  have hG_sz : G.formSize ≤ c₂.length * (Φ.qprefix.length * 14 + 14) + 1 :=
    cs24_conClausePForm_formSize_le Φ P₂ c₂
  have hstep : ∀ f ∈ fs₁, QEFDerives Φ base defs avail (H.imp (f.imp G)) cStep := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨l₁, hl₁, rfl⟩
    obtain ⟨l₂, hl₂, hv, hs, hanno⟩ := hmap l₁ hl₁
    have hlt₂ : l₂.var < base + defs.length := by
      have hex := (irmClauseWF_mem hwf2 hl₂).1
      exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars
        (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp hex))) (by omega)
    have hlit := qef_conLit_of_anno_imp hv hs hanno hmH hp₁ hp₂ hlt₂
    have hf_mem : conLitPForm Φ P₂ l₂ ∈ fs₂ := List.mem_map.mpr ⟨l₂, hl₂, rfl⟩
    have hmem := qef_wrapOr_mem (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      fs₂ hf_mem hm_fs₂ hk_fs₂
    have hm1 := maxVarSucc_conLitPForm_le hge hp₁ (irmClauseWF_mem hwf1 hl₁).1
    have hm2 := maxVarSucc_conLitPForm_le hge hp₂ (irmClauseWF_mem hwf2 hl₂).1
    have hmem_H := qef_imp_const hmem hmH (by
      simp only [PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨hm2, hmG⟩)
    have htr := qef_imp_trans_under hlit hmem_H hmH hm1 hm2 hmG
    refine htr.mono (fun _ h => h) ?_
    have hl1_sz := cs24_conLitPForm_formSize_le Φ P₁ l₁
    have hl2_sz := cs24_conLitPForm_formSize_le Φ P₂ l₂
    have hlen2 : fs₂.length = c₂.length := List.length_map ..
    have hK14_2 : c₂.length * (K + 3) = c₂.length * (Φ.qprefix.length * 14 + 14) :=
      congrArg (c₂.length * ·) (Nat.add_assoc _ 11 3)
    have hs1 := sch_k_le 36 36 (H.formSize + Φ.qprefix.length * 28 + 30) M
      (by omega) (by dsimp only [M]; omega)
    have hs2 := sch_k_le 6 6 (c₂.length * (K + 3) + K + 10) M
      (by omega) (by dsimp only [M]; rw [hK14_2]; dsimp only [K]; omega)
    have hm2' : c₂.length * (6 * schemaMaxTree * (c₂.length * (K + 3) + K + 10)) ≤
        c₂.length * (6 * S) := by
      refine Nat.mul_le_mul_left _ ?_
      calc 6 * schemaMaxTree * (c₂.length * (K + 3) + K + 10)
          = 6 * (schemaMaxTree * (c₂.length * (K + 3) + K + 10)) := by ring
        _ ≤ 6 * S := hs2
    have hs3 : 2 * (schemaMaxTree * (max H.formSize ((conLitPForm Φ P₂ l₂).imp (wrapOr fs₂)).formSize + 1)) ≤
        2 * S := by
      refine Nat.mul_le_mul_left 2 (sch_mul_le ?_)
      have himp : ((conLitPForm Φ P₂ l₂).imp (wrapOr fs₂)).formSize =
          1 + (conLitPForm Φ P₂ l₂).formSize + G.formSize := by simp [PForm.formSize, G]; rfl
      rw [himp]; dsimp only [M]; omega
    have htr_36 := sch_k_le 36 36
      (H.formSize + (conLitPForm Φ P₁ l₁).formSize + (conLitPForm Φ P₂ l₂).formSize + G.formSize + 15) M
      (by omega) (by dsimp only [M]; omega)
    rw [hlen2]
    dsimp only [G, conClausePForm, fs₂, cStep] at hs3 htr_36 ⊢
    omega
  have helim := qef_wrapOr_elim_under H G hmH hmG fs₁ hm_fs₁ hk_fs₁ hstep
  refine helim.mono (fun _ h => h) ?_
  have hlen1 : fs₁.length = c₁.length := List.length_map ..
  rw [hlen1]
  have hK14_1 : c₁.length * (K + 3) = c₁.length * (Φ.qprefix.length * 14 + 14) :=
    congrArg (c₁.length * ·) (Nat.add_assoc _ 11 3)
  have h24 : 24 * schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10) ≤ 24 * S := by
    have := sch_k_le 24 24 (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10) M
      (by omega) (by dsimp only [M]; rw [hK14_1]; dsimp only [K]; omega)
    calc 24 * schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10)
        = 24 * (schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10)) := by ring
      _ ≤ 24 * S := this
  have h_in : cStep + 24 * schemaMaxTree * (H.formSize + G.formSize + c₁.length * (K + 3) + K + 10) ≤
      cLit + (c₂.length + 1) * (110 * schemaMaxTree * M) := by
    have h1 : c₂.length * (6 * S) ≤ c₂.length * (110 * S) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : c₂.length * (110 * S) + 110 * S = (c₂.length + 1) * (110 * S) := by ring
    have h3 : (c₂.length + 1) * (110 * S) = (c₂.length + 1) * (110 * schemaMaxTree * M) := by
      dsimp only [S]; ring
    dsimp only [cStep] at h1 ⊢
    omega
  exact Nat.mul_le_mul_left (c₁.length + 1) h_in

/-- Lift pointwise universal annotation implications under `H` to `annoPForm`. -/
theorem qef_annoPForm_pointwise {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H : PForm} {x : Nat} {P₁ P₂ : PolicyVars} {τ₁ τ₂ : List (Nat × LDPol)} {cStep : Nat}
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hp₁ : PolicyValid Φ base defs P₁) (hp₂ : PolicyValid Φ base defs P₂)
    (hpt : ∀ (u i : Nat) (hi : i < (univVarsAsc Φ).length),
      let us := univVarsAsc Φ
      us[i]'hi = u → levelOf Φ.qprefix u < levelOf Φ.qprefix x →
      QEFDerives Φ base defs avail
        (H.imp ((annoVarPForm (P₁.setAt i) (P₁.valAt i) (irmLookup τ₁ u)).imp
          (annoVarPForm (P₂.setAt i) (P₂.valAt i) (irmLookup τ₂ u)))) cStep) :
    QEFDerives Φ base defs avail (H.imp ((annoPForm Φ x P₁ τ₁).imp (annoPForm Φ x P₂ τ₂)))
      ((Φ.qprefix.length + 1) *
        (cStep + 250 * schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20))) := by
  let xs := (univVarsAsc Φ).zipIdx
  let f₁ : Nat × Nat → Option PForm := fun (u, i) =>
    if levelOf Φ.qprefix u < levelOf Φ.qprefix x then
      some (annoVarPForm (P₁.setAt i) (P₁.valAt i) (irmLookup τ₁ u))
    else none
  let f₂ : Nat × Nat → Option PForm := fun (u, i) =>
    if levelOf Φ.qprefix u < levelOf Φ.qprefix x then
      some (annoVarPForm (P₂.setAt i) (P₂.valAt i) (irmLookup τ₂ u))
    else none
  have hmax₁ : ∀ a ∈ xs, ∀ p, f₁ a = some p → p.maxVarSucc ≤ base + defs.length := by
    intro ⟨u, i⟩ ha p hp
    have hi : i < (univVarsAsc Φ).length := (cs24_mem_zipIdx_iff.mp ha).1
    dsimp only [f₁] at hp
    split_ifs at hp with hlt
    cases hp
    exact maxVarSucc_annoVarPForm_le (hp₁.setVars_lt i hi) (hp₁.valVars_lt i hi)
  have hmax₂ : ∀ a ∈ xs, ∀ p, f₂ a = some p → p.maxVarSucc ≤ base + defs.length := by
    intro ⟨u, i⟩ ha p hp
    have hi : i < (univVarsAsc Φ).length := (cs24_mem_zipIdx_iff.mp ha).1
    dsimp only [f₂] at hp
    split_ifs at hp with hlt
    cases hp
    exact maxVarSucc_annoVarPForm_le (hp₂.setVars_lt i hi) (hp₂.valVars_lt i hi)
  have hk₁ : ∀ a ∈ xs, ∀ p, f₁ a = some p → p.formSize ≤ 9 := by
    intro ⟨u, i⟩ _ p hp; dsimp only [f₁] at hp; split_ifs at hp; cases hp
    exact formSize_annoVarPForm_le_nine _ _ _
  have hk₂ : ∀ a ∈ xs, ∀ p, f₂ a = some p → p.formSize ≤ 9 := by
    intro ⟨u, i⟩ _ p hp; dsimp only [f₂] at hp; split_ifs at hp; cases hp
    exact formSize_annoVarPForm_le_nine _ _ _
  have hsome : ∀ a ∈ xs, (f₁ a).isSome = (f₂ a).isSome := by
    intro ⟨u, i⟩ _; dsimp only [f₁, f₂]; split_ifs <;> rfl
  have hpt_idx : ∀ a ∈ xs, ∀ p₁ p₂, f₁ a = some p₁ → f₂ a = some p₂ →
      QEFDerives Φ base defs avail (H.imp (p₁.imp p₂)) cStep := by
    intro ⟨u, i⟩ ha p₁ p₂ hp1 hp2
    obtain ⟨hi, hueq⟩ := cs24_mem_zipIdx_iff.mp ha
    dsimp only [f₁] at hp1; dsimp only [f₂] at hp2
    split_ifs at hp1 hp2 with hlt
    cases hp1; cases hp2
    exact hpt u i hi hueq hlt
  have hfm := qef_wrapAnd_filterMap_imp H hmH xs f₁ f₂ hmax₁ hmax₂ hk₁ hk₂ hsome hpt_idx
  have hfin : QEFDerives Φ base defs avail (H.imp ((annoPForm Φ x P₁ τ₁).imp (annoPForm Φ x P₂ τ₂)))
      ((xs.length + 1) * (cStep + 250 * schemaMaxTree * (H.formSize + xs.length * (9 + 5) + 9 + 10))) := by
    simpa [annoPForm, annoPrefixList, xs, f₁, f₂] using hfm
  refine hfin.mono (fun _ h => h) ?_
  have hlen : xs.length ≤ Φ.qprefix.length := by
    dsimp only [xs]; rw [List.length_zipIdx]; exact univVarsAsc_length_le Φ
  have hs := sch_k_le 250 250 (H.formSize + xs.length * (9 + 5) + 9 + 10)
    (H.formSize + Φ.qprefix.length * 14 + 20) (by omega)
    (by have := Nat.mul_le_mul_right 14 hlen; omega)
  have h_in : cStep + 250 * schemaMaxTree * (H.formSize + xs.length * (9 + 5) + 9 + 10) ≤
      cStep + 250 * schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20) := by
    calc cStep + 250 * schemaMaxTree * (H.formSize + xs.length * (9 + 5) + 9 + 10)
        = cStep + 250 * (schemaMaxTree * (H.formSize + xs.length * (9 + 5) + 9 + 10)) := by ring
      _ ≤ cStep + 250 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20)) :=
          Nat.add_le_add_left hs cStep
      _ = cStep + 250 * schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20) := by ring
  exact Nat.mul_le_mul (Nat.succ_le_succ hlen) h_in

/-! ## Section 2: Axiom Policy Construction and Axiom Simulation -/

/-- Flatten a list of `(setDef, valDef)` formula pairs into extension definitions. -/
def flattenPairs : List (PForm × PForm) → List PForm
  | [] => []
  | (a, b) :: rest => a :: b :: flattenPairs rest

/-- Length of `flattenPairs`. -/
theorem length_flattenPairs (ps : List (PForm × PForm)) :
    (flattenPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [flattenPairs]
  | cons _ rest ih => simp [flattenPairs, ih]; omega

/-- First entry indexing into `flattenPairs`. -/
theorem getElem_flattenPairs_even (ps : List (PForm × PForm)) {i : Nat} (hi : i < ps.length) :
    let fp := flattenPairs ps
    fp[2 * i]'(by rw [length_flattenPairs]; omega) = ps[i].1 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons hd rest ih =>
      cases i with
      | zero => simp [flattenPairs]
      | succ k =>
          have hk : k < rest.length := by simpa using hi
          have hih := ih hk
          simpa [flattenPairs, Nat.mul_add] using hih

/-- Second entry indexing into `flattenPairs`. -/
theorem getElem_flattenPairs_odd (ps : List (PForm × PForm)) {i : Nat} (hi : i < ps.length) :
    let fp := flattenPairs ps
    fp[2 * i + 1]'(by rw [length_flattenPairs]; omega) = ps[i].2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons hd rest ih =>
      cases i with
      | zero => simp [flattenPairs]
      | succ k =>
          have hk : k < rest.length := by simpa using hi
          have hih := ih hk
          simpa [flattenPairs, Nat.mul_add] using hih

/-- Membership characterization for `flattenPairs`. -/
theorem mem_flattenPairs_iff {ps : List (PForm × PForm)} {d : PForm} :
    d ∈ flattenPairs ps ↔ ∃ p ∈ ps, d = p.1 ∨ d = p.2 := by
  induction ps with
  | nil => simp [flattenPairs]
  | cons hd rest ih =>
      obtain ⟨a, b⟩ := hd
      simp only [flattenPairs, List.mem_cons, ih, exists_eq_or_imp]
      constructor
      · rintro (rfl | rfl | ⟨p, hp, hdp⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨p, hp, hdp⟩
      · rintro ((rfl | rfl) | ⟨p, hp, hdp⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨p, hp, hdp⟩)

/-- Pair of constant policy definitions for an axiom clause falsifying `ξ`. -/
def axiomPolicyPairs (Φ : PCNF) (ξ : List (Nat × Bool)) : List (PForm × PForm) :=
  (univVarsAsc Φ).map fun u =>
    match irLookup ξ u with
    | some b => (PForm.top, boolPForm b)
    | none => (PForm.bot, PForm.bot)

/-- Extension definitions for an axiom clause policy. -/
def axiomPolicyDefs (Φ : PCNF) (ξ : List (Nat × Bool)) : List PForm :=
  flattenPairs (axiomPolicyPairs Φ ξ)

/-- Policy variables pointing to `axiomPolicyDefs Φ ξ` appended at offset `base0`. -/
def axiomPolicy (Φ : PCNF) (base0 : Nat) : PolicyVars where
  setVars := (List.range (univVarsAsc Φ).length).map fun i => base0 + 2 * i
  valVars := (List.range (univVarsAsc Φ).length).map fun i => base0 + 2 * i + 1

private theorem axiomPolicy_setAt (Φ : PCNF) (base0 : Nat) {i : Nat}
    (hi : i < (univVarsAsc Φ).length) :
    (axiomPolicy Φ base0).setAt i = base0 + 2 * i := by
  simp [axiomPolicy, PolicyVars.setAt, List.getD_eq_getElem?_getD, hi]

private theorem axiomPolicy_valAt (Φ : PCNF) (base0 : Nat) {i : Nat}
    (hi : i < (univVarsAsc Φ).length) :
    (axiomPolicy Φ base0).valAt i = base0 + 2 * i + 1 := by
  simp [axiomPolicy, PolicyVars.valAt, List.getD_eq_getElem?_getD, hi]

/-- Length of `axiomPolicyDefs`. -/
theorem axiomPolicyDefs_length (Φ : PCNF) (ξ : List (Nat × Bool)) :
    (axiomPolicyDefs Φ ξ).length = 2 * (univVarsAsc Φ).length := by
  simp [axiomPolicyDefs, axiomPolicyPairs, length_flattenPairs]

/-- Constant definitions of `axiomPolicyDefs` are valid extensions at any base. -/
theorem pefExtValid_axiomPolicyDefs (Φ : PCNF) (ξ : List (Nat × Bool)) (base0 : Nat) :
    pefExtValid base0 (axiomPolicyDefs Φ ξ) := by
  refine pefExtValid_of_forall_maxVarSucc_le base0 _ fun d hd => ?_
  rw [axiomPolicyDefs, mem_flattenPairs_iff] at hd
  rcases hd with ⟨p, hp, hdp⟩
  dsimp only [axiomPolicyPairs] at hp
  rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
  cases h : irLookup ξ u with
  | none =>
      rw [h] at hdp
      rcases hdp with rfl | rfl <;> simp [PForm.maxVarSucc]
  | some b =>
      rw [h] at hdp
      rcases hdp with rfl | rfl
      · simp [PForm.top, PForm.maxVarSucc]
      · cases b <;> simp [boolPForm, PForm.top, PForm.maxVarSucc]

private theorem getElem_append_add {α : Type} (a b : List α) {k : Nat} (hk : k < b.length) :
    let ab := a ++ b
    ab[a.length + k]'(by rw [List.length_append]; omega) = b[k]'hk := by
  intro ab
  dsimp only [ab]
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

private theorem axiomPolicyDefs_getElem (Φ : PCNF) (ξ : List (Nat × Bool)) {i : Nat}
    (hi : i < (univVarsAsc Φ).length) :
    let ad := axiomPolicyDefs Φ ξ
    let us := univVarsAsc Φ
    let u := us[i]'hi
    (ad[2 * i]'(by rw [axiomPolicyDefs_length]; omega) =
      match irLookup ξ u with | some _ => PForm.top | none => PForm.bot) ∧
    (ad[2 * i + 1]'(by rw [axiomPolicyDefs_length]; omega) =
      match irLookup ξ u with | some b => boolPForm b | none => PForm.bot) := by
  intro ad us u
  have hi_p : i < (axiomPolicyPairs Φ ξ).length := by simp [axiomPolicyPairs, hi]
  constructor
  · have h := getElem_flattenPairs_even (axiomPolicyPairs Φ ξ) hi_p
    cases hlu : irLookup ξ u <;> simpa [ad, axiomPolicyDefs, axiomPolicyPairs, u, us, hlu] using h
  · have h := getElem_flattenPairs_odd (axiomPolicyPairs Φ ξ) hi_p
    cases hlu : irLookup ξ u <;> simpa [ad, axiomPolicyDefs, axiomPolicyPairs, u, us, hlu] using h

/-- `axiomPolicy` satisfies `PolicyValid` after appending `axiomPolicyDefs`. -/
theorem policyValid_axiomPolicy (Φ : PCNF) (base : Nat) (defs : List PForm) (ξ : List (Nat × Bool))
    (hvalid : pefExtValid base defs) :
    PolicyValid Φ base (defs ++ axiomPolicyDefs Φ ξ) (axiomPolicy Φ (base + defs.length)) := by
  have hnew := pefExtValid_axiomPolicyDefs Φ ξ (base + defs.length)
  have hvalid' : pefExtValid base (defs ++ axiomPolicyDefs Φ ξ) :=
    pefExtValid_append base defs _ hvalid hnew
  have hlen : (axiomPolicyDefs Φ ξ).length = 2 * (univVarsAsc Φ).length :=
    axiomPolicyDefs_length Φ ξ
  refine ⟨by simp [axiomPolicy], by simp [axiomPolicy], ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [axiomPolicy_setAt Φ _ hi, List.length_append, hlen]; omega
  · intro i hi
    rw [axiomPolicy_valAt Φ _ hi, List.length_append, hlen]; omega
  · intro i hi
    rw [axiomPolicy_setAt Φ _ hi]
    have hj : defs.length + 2 * i < (defs ++ axiomPolicyDefs Φ ξ).length := by
      rw [List.length_append, hlen]; omega
    have hdep := extDepLevel_ext_eq Φ base (defs ++ axiomPolicyDefs Φ ξ) hvalid' (defs.length + 2 * i) hj
    rw [show base + (defs.length + 2 * i) = base + defs.length + 2 * i by omega] at hdep
    rw [hdep, getElem_append_add defs (axiomPolicyDefs Φ ξ) (by rw [hlen]; omega),
      (axiomPolicyDefs_getElem Φ ξ hi).1]
    let us := univVarsAsc Φ
    cases irLookup ξ (us[i]'hi) <;> simp [PForm.top, pformDepLevel.eq_2, pformDepLevel.eq_3]
  · intro i hi
    rw [axiomPolicy_valAt Φ _ hi]
    have hj : defs.length + (2 * i + 1) < (defs ++ axiomPolicyDefs Φ ξ).length := by
      rw [List.length_append, hlen]; omega
    have hdep := extDepLevel_ext_eq Φ base (defs ++ axiomPolicyDefs Φ ξ) hvalid'
      (defs.length + (2 * i + 1)) hj
    rw [show base + (defs.length + (2 * i + 1)) = base + defs.length + 2 * i + 1 by omega] at hdep
    rw [hdep, getElem_append_add defs (axiomPolicyDefs Φ ξ) (by rw [hlen]; omega),
      (axiomPolicyDefs_getElem Φ ξ hi).2]
    let us := univVarsAsc Φ
    cases h : irLookup ξ (us[i]'hi) with
    | none => simp [pformDepLevel.eq_2]
    | some b => cases b <;> simp [boolPForm, PForm.top, pformDepLevel.eq_2, pformDepLevel.eq_3]

private theorem qef_axiom_pair_defs {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {ξ : List (Nat × Bool)} (hvalid : pefExtValid base defs)
    (i : Nat) (hi : i < (univVarsAsc Φ).length) :
    let defs' := defs ++ axiomPolicyDefs Φ ξ
    let P := axiomPolicy Φ (base + defs.length)
    let us := univVarsAsc Φ
    let u := us[i]'hi
    let sd := match irLookup ξ u with | some _ => PForm.top | none => PForm.bot
    let vd := match irLookup ξ u with | some b => boolPForm b | none => PForm.bot
    QEFDerives Φ base defs' avail ((PForm.var (P.setAt i)).iff sd) (2 * sd.formSize + 9) ∧
    QEFDerives Φ base defs' avail ((PForm.var (P.valAt i)).iff vd) (2 * vd.formSize + 9) := by
  intro defs' P us u sd vd
  have hvalid' := pefExtValid_append base defs _ hvalid
    (pefExtValid_axiomPolicyDefs Φ ξ (base + defs.length))
  have hlen := axiomPolicyDefs_length Φ ξ
  have hge_ax := axiomPolicyDefs_getElem Φ ξ hi
  constructor
  · have h2i : 2 * i < (axiomPolicyDefs Φ ξ).length := by rw [hlen]; omega
    have hj : defs.length + 2 * i < defs'.length := by
      dsimp only [defs']; rw [List.length_append]; omega
    have heq_set : base + (defs.length + 2 * i) = P.setAt i := by
      dsimp only [P]; rw [axiomPolicy_setAt Φ _ hi]; omega
    have heq_def : defs'[defs.length + 2 * i]'hj = sd := by
      dsimp only [defs']
      rw [getElem_append_add defs (axiomPolicyDefs Φ ξ) h2i]
      exact hge_ax.1
    have hdef := qef_of_extDef (Φ := Φ) (base := base) (defs := defs') (avail := avail) hvalid'
      (defs.length + 2 * i) hj
    rw [heq_set, heq_def] at hdef
    exact hdef
  · have h2i1 : 2 * i + 1 < (axiomPolicyDefs Φ ξ).length := by rw [hlen]; omega
    have hj : defs.length + (2 * i + 1) < defs'.length := by
      dsimp only [defs']; rw [List.length_append]; omega
    have heq_val : base + (defs.length + (2 * i + 1)) = P.valAt i := by
      dsimp only [P]; rw [axiomPolicy_valAt Φ _ hi]; omega
    have heq_def : defs'[defs.length + (2 * i + 1)]'hj = vd := by
      dsimp only [defs']
      rw [getElem_append_add defs (axiomPolicyDefs Φ ξ) h2i1]
      exact hge_ax.2
    have hdef := qef_of_extDef (Φ := Φ) (base := base) (defs := defs') (avail := avail) hvalid'
      (defs.length + (2 * i + 1)) hj
    rw [heq_val, heq_def] at hdef
    exact hdef

private theorem qef_iff_bool_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H X : PForm} {c : Nat} (b : Bool)
    (h : QEFDerives Φ base defs avail (X.iff (boolPForm b)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmX : X.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (if b then X else X.neg))
      (c + 16 * (schemaMaxTree * (H.formSize + 2 * X.formSize + 25))) := by
  let M := H.formSize + 2 * X.formSize + 25
  cases b with
  | true =>
      simp only [boolPForm, ↓reduceIte] at h ⊢
      have hm_top : PForm.top.maxVarSucc ≤ base + defs.length := by simp [PForm.top, PForm.maxVarSucc]
      have hH_iff := qef_imp_const h hmH
        (by simp [PForm.iff, PForm.and, PForm.neg, PForm.top, PForm.maxVarSucc, hmX])
      have htop_X := qef_iff_mpr_under hH_iff hmH hmX hm_top
      have hH_top := qef_imp_const (qef_top (Φ := Φ) (base := base) (defs := defs) (avail := avail))
        hmH hm_top
      have hH_X := qef_mp_under htop_X hH_top hmH hm_top hmX
      refine hH_X.mono (fun _ hx => hx) ?_
      have h1 := sch_k_le 2 2 (max H.formSize (X.iff PForm.top).formSize + 1) M (by omega)
        (by simp [PForm.iff, PForm.and, PForm.neg, PForm.top, PForm.formSize]; dsimp only [M]; omega)
      have h2 := sch_k_le 5 5 (max H.formSize (2 * X.formSize + 2 * PForm.top.formSize + 8) + 1) M
        (by omega) (by simp [PForm.top, PForm.formSize]; dsimp only [M]; omega)
      have h3 := sch_k_le 2 2 (max H.formSize PForm.top.formSize + 1) M (by omega)
        (by simp [PForm.top, PForm.formSize]; dsimp only [M]; omega)
      have h4 := sch_k_le 3 3 (max H.formSize (max PForm.top.formSize X.formSize) + 1) M (by omega)
        (by simp [PForm.top, PForm.formSize]; dsimp only [M]; omega)
      have htop_le : schemaMaxTree ≤ schemaMaxTree * M := by
        simpa using sch_mul_le (a := 1) (b := M) (by dsimp only [M]; omega)
      dsimp only [M] at h1 h2 h3 h4 htop_le
      omega
  | false =>
      simp only [boolPForm, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hm_bot : PForm.bot.maxVarSucc ≤ base + defs.length := by simp [PForm.maxVarSucc]
      have hH_iff := qef_imp_const h hmH
        (by simp [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, hmX])
      have hX_bot := qef_iff_mp_under hH_iff hmH hmX hm_bot
      refine hX_bot.mono (fun _ hx => hx) ?_
      have h1 := sch_k_le 2 2 (max H.formSize (X.iff PForm.bot).formSize + 1) M (by omega)
        (by simp [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; dsimp only [M]; omega)
      have h2 := sch_k_le 5 5 (max H.formSize (2 * X.formSize + 2 * PForm.bot.formSize + 8) + 1) M
        (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
      dsimp only [M] at h1 h2
      omega

/-- Simulation of `IRMStep.axiomClause` in `EF + ∀-red`. -/
theorem qef_simulates_irmStep_axiom {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {prev : List IRMClause} {raw : QClause} {c : IRMClause}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hstep : IRMStep.isValid Φ prev (.axiomClause raw c) = true) :
    ∃ ξ : List (Nat × Bool),
      univLitsFalsifying Φ.qprefix raw = some ξ ∧
      let defs' := defs ++ axiomPolicyDefs Φ ξ
      let P := axiomPolicy Φ (base + defs.length)
      pefExtValid base defs' ∧
      PolicyValid Φ base defs' P ∧
      QEFDerives Φ base defs' avail ((polConj Φ P).imp (conClausePForm Φ P c))
        ((raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) *
          (9000 * schemaMaxTree * (c.length * (Φ.qprefix.length + 1) + raw.length + Φ.qprefix.length + 60))))) := by
  simp only [IRMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨hraw_mem, hwf_c⟩, hξ⟩ := hstep
  cases hξ_eq : univLitsFalsifying Φ.qprefix raw with
  | none => rw [hξ_eq] at hξ; cases hξ
  | some ξ =>
      rw [hξ_eq] at hξ
      refine ⟨ξ, rfl, ?_⟩
      dsimp only
      let defs' := defs ++ axiomPolicyDefs Φ ξ
      let P := axiomPolicy Φ (base + defs.length)
      have hvalid' := pefExtValid_append base defs _ hvalid
        (pefExtValid_axiomPolicyDefs Φ ξ (base + defs.length))
      have hp := policyValid_axiomPolicy Φ base defs ξ hvalid
      refine ⟨hvalid', hp, ?_⟩
      let H := polConj Φ P
      let G := conClausePForm Φ P c
      have hmH : H.maxVarSucc ≤ base + defs'.length := maxVarSucc_polConj_le hge hp
      have hmG : G.maxVarSucc ≤ base + defs'.length := maxVarSucc_conClausePForm_le hge hp hwf_c
      have hsH : H.formSize ≤ Φ.qprefix.length * 18 + 3 :=
        Nat.le_trans (formSize_polConj_le Φ P) (by have := univVarsAsc_length_le Φ; omega)
      have hsG : G.formSize ≤ c.length * (Φ.qprefix.length * 14 + 14) + 1 :=
        cs24_conClausePForm_formSize_le Φ P c
      have hmat := qef_of_matrix (Φ := Φ) (base := base) (defs := defs') (avail := avail) hge hraw_mem
      have hmat_w : QEFDerives Φ base defs' avail (wrapOr (raw.map qLitToPForm)) (qClauseToPForm raw).formSize := by
        rw [← qClauseToPForm_eq_wrapOr]; exact hmat
      have hH_mat := qef_imp_const hmat_w hmH (by
        rw [← qClauseToPForm_eq_wrapOr]
        exact maxVarSucc_qClauseToPForm_le raw fun l hl =>
          Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hraw_mem hl) (by omega))
      let fs := raw.map qLitToPForm
      have hm_fs : ∀ g ∈ fs, g.maxVarSucc ≤ base + defs'.length := by
        intro g hg; rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
        exact maxVarSucc_qLitToPForm_le (Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hraw_mem hl) (by omega))
      have hk_fs : ∀ g ∈ fs, g.formSize ≤ 4 := by
        intro g hg; rcases List.mem_map.mp hg with ⟨l, _, rfl⟩; exact formSize_qLitToPForm_le l
      let M := c.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 36 + 60
      let S := schemaMaxTree * M
      let cStep := (Φ.qprefix.length + 1) * (200 * S) + c.length * (6 * S)
      have hpos := sch_pos
      have h1_le_S : 20 ≤ S := by
        have : 20 ≤ schemaMaxTree * 20 := Nat.le_mul_of_pos_left 20 hpos
        have : schemaMaxTree * 20 ≤ S := sch_mul_le (by dsimp only [M]; omega)
        omega
      have hstep_lit : ∀ f ∈ fs, QEFDerives Φ base defs' avail (H.imp (f.imp G)) cStep := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨l, hl, rfl⟩
        have hl_lt_base : l.var < base + defs'.length :=
          Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hraw_mem hl) (by omega)
        have hql_m : (qLitToPForm l).maxVarSucc ≤ base + defs'.length := maxVarSucc_qLitToPForm_le hl_lt_base
        have hql_s : (qLitToPForm l).formSize ≤ 4 := formSize_qLitToPForm_le l
        have hmem_pv : l.var ∈ Φ.qprefix.map Prod.snd := Φ.wf_matrix raw hraw_mem l hl
        obtain ⟨qu, hqu⟩ := quantOf_eq_some_of_mem_prefixVars hmem_pv
        cases qu with
        | univ =>
            have hu_mem : l.var ∈ univVarsAsc Φ := mem_univVarsAsc_iff.mpr hqu
            obtain ⟨i, hi, hueq⟩ := List.mem_iff_getElem.mp hu_mem
            have hiu : isUnivVar Φ.qprefix l.var = true := by simp [isUnivVar, hqu]
            have hξl := univLitsFalsifying_spec Φ.qprefix raw ξ hξ_eq l hl hiu
            have hm_u : (PForm.var l.var).maxVarSucc ≤ base + defs'.length := by
              simp [PForm.maxVarSucc]; omega
            have hm_si : (PForm.var (P.setAt i)).maxVarSucc ≤ base + defs'.length := by
              simp [PForm.maxVarSucc]; exact hp.setVars_lt i hi
            have hm_vi : (PForm.var (P.valAt i)).maxVarSucc ≤ base + defs'.length := by
              simp [PForm.maxVarSucc]; exact hp.valVars_lt i hi
            have hg_mem : polGuardAt P i l.var ∈ polGuards Φ P := by
              dsimp only [polGuards]
              exact List.mem_map.mpr ⟨(l.var, i), cs24_mem_zipIdx_iff.mpr ⟨hi, hueq⟩, rfl⟩
            have hg_max : ∀ g ∈ polGuards Φ P, g.maxVarSucc ≤ base + defs'.length := by
              intro g hg; dsimp only [polGuards] at hg
              rcases List.mem_map.mp hg with ⟨⟨w, k⟩, hk, rfl⟩
              obtain ⟨hk', hweq⟩ := cs24_mem_zipIdx_iff.mp hk
              exact maxVarSucc_polGuardAt_le hge hp hk' hweq
            have hg_sz : ∀ g ∈ polGuards Φ P, g.formSize ≤ 13 := by
              intro g hg; dsimp only [polGuards] at hg
              rcases List.mem_map.mp hg with ⟨⟨w, k⟩, _, rfl⟩; rw [formSize_polGuardAt]
            have hH_g := qef_wrapAnd_mem (Φ := Φ) (base := base) (defs := defs') (avail := avail)
              (polGuards Φ P) hg_mem hg_max hg_sz
            obtain ⟨hs_def, hv_def⟩ := qef_axiom_pair_defs (Φ := Φ) (base := base) (defs := defs)
              (avail := avail) (ξ := ξ) hvalid i hi
            rw [hueq, hξl] at hs_def hv_def
            have hs_si := qef_iff_bool_under true hs_def hmH hm_si
            have hguard_iff := qef_mp_under hH_g hs_si hmH hm_si
              (by
                simp [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
                simp only [PForm.maxVarSucc] at hm_u hm_vi
                omega)
            have hgl : (polGuards Φ P).length ≤ Φ.qprefix.length := by
              dsimp only [polGuards]; rw [List.length_map, List.length_zipIdx]
              exact univVarsAsc_length_le Φ
            have hguard_cost : (polGuards Φ P).length *
                (10 * schemaMaxTree * ((polGuards Φ P).length * 18 + 28)) ≤
                Φ.qprefix.length * (10 * S) := by
              refine Nat.mul_le_mul hgl ?_
              have := sch_k_le 10 10 ((polGuards Φ P).length * 18 + 28) M (by omega)
                (by dsimp only [M]; omega)
              calc 10 * schemaMaxTree * ((polGuards Φ P).length * 18 + 28)
                  = 10 * (schemaMaxTree * ((polGuards Φ P).length * 18 + 28)) := by ring
                _ ≤ 10 * S := this
            have hS_le : 200 * S ≤ (Φ.qprefix.length + 1) * (200 * S) := by
              calc 200 * S = 1 * (200 * S) := by ring
                _ ≤ (Φ.qprefix.length + 1) * (200 * S) := Nat.mul_le_mul_right _ (by omega)
            have h10S : Φ.qprefix.length * (10 * S) ≤ Φ.qprefix.length * (200 * S) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega))
            have hdist : Φ.qprefix.length * (200 * S) + 200 * S =
                (Φ.qprefix.length + 1) * (200 * S) := by ring
            have hvi_bool := qef_iff_bool_under (!l.sign) (H := H) hv_def hmH hm_vi
            cases hls : l.sign with
            | true =>
                simp only [hls, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvi_bool
                have hu_vi := qef_iff_mp_under hguard_iff hmH hm_u hm_vi
                have hvi_neg_imp : QEFDerives Φ base defs' avail
                    (H.imp ((PForm.var (P.valAt i)).imp PForm.bot)) _ := hvi_bool
                have hu_bot := qef_imp_trans_under hu_vi hvi_neg_imp hmH hm_u hm_vi
                  (by simp [PForm.maxVarSucc])
                have hql_neg : (qLitToPForm l).neg = (PForm.var l.var).imp PForm.bot := by
                  simp [qLitToPForm, hls, PForm.neg]
                have hneg_lit := hu_bot
                rw [← hql_neg] at hneg_lit
                have himp_G := qef_not_to_imp_under hneg_lit hmH hql_m hmG
                refine himp_G.mono (fun _ h => h) ?_
                have hlit1 : 2 * PForm.top.formSize + 9 ≤ S := by simp [PForm.top, PForm.formSize]; omega
                have hlit2 : 2 * (boolPForm false).formSize + 9 ≤ S := by
                  simp [boolPForm, PForm.formSize]; omega
                have h1 := sch_k_le 16 16 (H.formSize + 2 * (PForm.var (P.setAt i)).formSize + 25) M
                  (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h2' : 3 * (schemaMaxTree * (max H.formSize (max (PForm.var (P.setAt i)).formSize
                    ((PForm.var l.var).iff (PForm.var (P.valAt i))).formSize) + 1)) ≤ 3 * S :=
                  Nat.mul_le_mul_left 3 (sch_mul_le (by
                    simp [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; dsimp only [M]; omega))
                have h3 := sch_k_le 5 5 (max H.formSize (2 * (PForm.var l.var).formSize +
                    2 * (PForm.var (P.valAt i)).formSize + 8) + 1) M (by omega)
                  (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h4 := sch_k_le 16 16 (H.formSize + 2 * (PForm.var (P.valAt i)).formSize + 25) M
                  (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h5 := sch_k_le 36 36 (H.formSize + (PForm.var l.var).formSize +
                    (PForm.var (P.valAt i)).formSize + PForm.bot.formSize + 15) M
                  (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h6 := sch_k_le 36 36 (H.formSize + (qLitToPForm l).formSize + G.formSize + 15) M
                  (by omega) (by dsimp only [M]; omega)
                have h13_5 : (polGuards Φ P).length * (13 + 5) + 13 + 15 = (polGuards Φ P).length * 18 + 28 := by simp
                rw [h13_5]
                dsimp only [H, polConj, P, cStep] at hguard_cost h1 h2' h3 h4 h5 h6 ⊢
                omega
            | false =>
                simp only [hls, Bool.not_false, ↓reduceIte] at hvi_bool
                have hvi_u := qef_iff_mpr_under hguard_iff hmH hm_u hm_vi
                have hH_u := qef_mp_under hvi_u hvi_bool hmH hm_vi hm_u
                have hdni := qef_dni_under hH_u hmH hm_u
                have hql_neg : (qLitToPForm l).neg = (PForm.var l.var).neg.neg := by
                  simp [qLitToPForm, hls]
                have hneg_lit := hdni
                rw [← hql_neg] at hneg_lit
                have himp_G := qef_not_to_imp_under hneg_lit hmH hql_m hmG
                refine himp_G.mono (fun _ h => h) ?_
                have hlit1 : 2 * PForm.top.formSize + 9 ≤ S := by simp [PForm.top, PForm.formSize]; omega
                have hlit2 : 2 * (boolPForm true).formSize + 9 ≤ S := by
                  simp [boolPForm, PForm.top, PForm.formSize]; omega
                have h1 := sch_k_le 16 16 (H.formSize + 2 * (PForm.var (P.setAt i)).formSize + 25) M
                  (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h2' : 3 * (schemaMaxTree * (max H.formSize (max (PForm.var (P.setAt i)).formSize
                    ((PForm.var l.var).iff (PForm.var (P.valAt i))).formSize) + 1)) ≤ 3 * S :=
                  Nat.mul_le_mul_left 3 (sch_mul_le (by
                    simp [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; dsimp only [M]; omega))
                have h3 := sch_k_le 5 5 (max H.formSize (2 * (PForm.var l.var).formSize +
                    2 * (PForm.var (P.valAt i)).formSize + 8) + 1) M (by omega)
                  (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h4 := sch_k_le 16 16 (H.formSize + 2 * (PForm.var (P.valAt i)).formSize + 25) M
                  (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h5 := sch_k_le 3 3 (max H.formSize (max (PForm.var (P.valAt i)).formSize
                    (PForm.var l.var).formSize) + 1) M (by omega)
                  (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h6 := sch_k_le 5 5 (max H.formSize ((PForm.var l.var).formSize + 6) + 1) M
                  (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                have h7 := sch_k_le 36 36 (H.formSize + (qLitToPForm l).formSize + G.formSize + 15) M
                  (by omega) (by dsimp only [M]; omega)
                have h13_5 : (polGuards Φ P).length * (13 + 5) + 13 + 15 = (polGuards Φ P).length * 18 + 28 := by simp
                rw [h13_5]
                dsimp only [H, polConj, P, cStep] at hguard_cost h1 h2' h3 h4 h5 h6 h7 ⊢
                omega
        | exist =>
            have hex : isExistVar Φ.qprefix l.var = true := by simp [isExistVar, hqu]
            let l' : IRMLit := { var := l.var, sign := l.sign, annot := irmCanonAnnot Φ.qprefix l.var (irmBoolAnnot ξ) }
            have hl'_mem_ax : l' ∈ irmAxiomClause Φ.qprefix raw ξ :=
              List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hex⟩, rfl⟩
            have hl'_mem_c : l' ∈ c := irmClauseEq_mem_symm hξ l' hl'_mem_ax
            let K' := (qLitToPForm l).and H
            have hmK' : K'.maxVarSucc ≤ base + defs'.length := by
              simp [K', PForm.and, PForm.neg, PForm.maxVarSucc, hql_m, hmH]
            have hK'_sz : K'.formSize ≤ Φ.qprefix.length * 18 + 13 := by
              have : K'.formSize = (qLitToPForm l).formSize + H.formSize + 5 := by
                simp [K', PForm.and, PForm.neg, PForm.formSize]; omega
              omega
            have hK'_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K' hmK'
            have hK'_lit := qef_and_left_under hK'_ref hmK' hql_m hmH
            have hbase_eq : qLitToPForm l = irmLitBasePForm l' := by
              simp [qLitToPForm, irmLitBasePForm, l']
            have hK'_base : QEFDerives Φ base defs' avail (K'.imp (irmLitBasePForm l'))
                (schemaMaxTree * (K'.formSize + 1) +
                  4 * (schemaMaxTree * (max K'.formSize ((qLitToPForm l).formSize + H.formSize + 6) + 1))) := by
              rw [← hbase_eq]; exact hK'_lit
            let ps := annoPrefixList Φ l'.var P l'.annot
            have hm_ps : ∀ g ∈ ps, g.maxVarSucc ≤ base + defs'.length := maxVarSucc_annoPrefixList_le hp _ _
            have hk_ps : ∀ g ∈ ps, g.formSize ≤ 9 := by
              intro g hg
              dsimp only [ps, annoPrefixList] at hg
              rcases List.mem_filterMap.mp hg with ⟨⟨w, j⟩, _, hfg⟩
              split_ifs at hfg
              cases hfg
              exact formSize_annoVarPForm_le_nine _ _ _
            have hstep_anno : ∀ g ∈ ps, QEFDerives Φ base defs' avail (K'.imp g) (40 * S) := by
              intro g hg
              dsimp only [ps, annoPrefixList] at hg
              rcases List.mem_filterMap.mp hg with ⟨⟨w, j⟩, hjmem, hfg⟩
              obtain ⟨hj, hweq⟩ := cs24_mem_zipIdx_iff.mp hjmem
              split_ifs at hfg with hlt
              cases hfg
              have hw_univ : quantOf Φ.qprefix w = some .univ :=
                mem_univVarsAsc_iff.mp (hweq ▸ List.getElem_mem hj)
              have hiw : isUnivVar Φ.qprefix w = true := by simp [isUnivVar, hw_univ]
              have hlkp : irmLookup l'.annot w = (irLookup ξ w).map ldPolOfBool := by
                dsimp only [l']
                rw [irmLookup_irmCanonAnnot Φ.qprefix Φ.wf_prefix l.var w (irmBoolAnnot ξ)]
                have hlt' : levelOf Φ.qprefix w < levelOf Φ.qprefix l.var := hlt
                simp [hiw, hlt', irmLookup_irmBoolAnnot]
              rw [hlkp]
              obtain ⟨hs_def, hv_def⟩ := qef_axiom_pair_defs (Φ := Φ) (base := base) (defs := defs)
                (avail := avail) (ξ := ξ) hvalid j hj
              rw [hweq] at hs_def hv_def
              have hm_sj : (PForm.var (P.setAt j)).maxVarSucc ≤ base + defs'.length := by
                simp [PForm.maxVarSucc]; exact hp.setVars_lt j hj
              have hm_vj : (PForm.var (P.valAt j)).maxVarSucc ≤ base + defs'.length := by
                simp [PForm.maxVarSucc]; exact hp.valVars_lt j hj
              cases hlkp_ξ : irLookup ξ w with
              | none =>
                  simp only [hlkp_ξ, Option.map_none, annoVarPForm] at hs_def ⊢
                  have hs_neg := qef_iff_bool_under false (H := K') hs_def hmK' hm_sj
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs_neg
                  refine hs_neg.mono (fun _ h => h) ?_
                  have h1 : 2 * PForm.bot.formSize + 9 ≤ S := by simp [PForm.formSize]; omega
                  have h2 := sch_k_le 16 16 (K'.formSize + 2 * (PForm.var (P.setAt j)).formSize + 25) M
                    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                  dsimp only [P] at h2 ⊢
                  omega
              | some b =>
                  simp only [hlkp_ξ] at hs_def hv_def
                  have hs_true := qef_iff_bool_under true (H := K') hs_def hmK' hm_sj
                  simp only [↓reduceIte] at hs_true
                  have hv_b := qef_iff_bool_under b (H := K') hv_def hmK' hm_vj
                  have hs1_sz : 2 * PForm.top.formSize + 9 ≤ S := by simp [PForm.top, PForm.formSize]; omega
                  have hsb1 := sch_k_le 16 16 (K'.formSize + 2 * (PForm.var (P.setAt j)).formSize + 25) M
                    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                  cases b with
                  | true =>
                      simp only [Option.map_some, ldPolOfBool, ↓reduceIte,
                        annoVarPForm, boolPForm] at hv_b ⊢
                      have hand := qef_and_intro_under hs_true hv_b hmK' hm_sj hm_vj
                      refine hand.mono (fun _ h => h) ?_
                      have h1 : 2 * PForm.top.formSize + 9 ≤ S := by simp [PForm.top, PForm.formSize]; omega
                      have hb1 := sch_k_le 16 16 (K'.formSize + 2 * (PForm.var (P.valAt j)).formSize + 25) M
                        (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                      have hb2 := sch_k_le 3 3 (max K'.formSize (max (PForm.var (P.setAt j)).formSize
                          (PForm.var (P.valAt j)).formSize) + 1) M (by omega)
                        (by simp [PForm.formSize]; dsimp only [M]; omega)
                      dsimp only [P] at hsb1 hb1 hb2 ⊢
                      omega
                  | false =>
                      simp only [Option.map_some, ldPolOfBool, Bool.false_eq_true, ↓reduceIte,
                        annoVarPForm, boolPForm] at hv_b ⊢
                      have hand := qef_and_intro_under hs_true hv_b hmK' hm_sj
                        (by
                          simp [PForm.neg, PForm.maxVarSucc]
                          have hvlt := hp.valVars_lt j hj
                          rw [List.length_append] at hvlt
                          exact hvlt)
                      refine hand.mono (fun _ h => h) ?_
                      have h1 : 2 * PForm.bot.formSize + 9 ≤ S := by simp [PForm.formSize]; omega
                      have hb1 := sch_k_le 16 16 (K'.formSize + 2 * (PForm.var (P.valAt j)).formSize + 25) M
                        (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
                      have hb2 := sch_k_le 3 3 (max K'.formSize (max (PForm.var (P.setAt j)).formSize
                          (PForm.var (P.valAt j)).neg.formSize) + 1) M (by omega)
                        (by simp [PForm.neg, PForm.formSize]; dsimp only [M]; omega)
                      dsimp only [P] at hsb1 hb1 hb2 ⊢
                      omega
            have hK'_anno := qef_wrapAnd_intro K' hmK' ps hm_ps hk_ps hstep_anno
            have hm_anno : (annoPForm Φ l'.var P l'.annot).maxVarSucc ≤ base + defs'.length :=
              maxVarSucc_annoPForm_le hp _ _
            have hm_base : (irmLitBasePForm l').maxVarSucc ≤ base + defs'.length :=
              maxVarSucc_irmLitBasePForm_le hl_lt_base
            have hK'_clit : QEFDerives Φ base defs' avail (K'.imp (conLitPForm Φ P l')) _ :=
              qef_and_intro_under hK'_anno hK'_base hmK' hm_anno hm_base
            let fs_c := c.map (conLitPForm Φ P)
            have hm_fsc : ∀ g ∈ fs_c, g.maxVarSucc ≤ base + defs'.length := by
              intro g hg; rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
              exact maxVarSucc_conLitPForm_le hge hp (irmClauseWF_mem hwf_c hx).1
            have hk_fsc : ∀ g ∈ fs_c, g.formSize ≤ Φ.qprefix.length * 14 + 11 := by
              intro g hg; rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
              exact cs24_conLitPForm_formSize_le Φ P x
            have hmem_c := qef_wrapOr_mem (Φ := Φ) (base := base) (defs := defs') (avail := avail)
              fs_c (List.mem_map.mpr ⟨l', hl'_mem_c, rfl⟩) hm_fsc hk_fsc
            have hK'_G := qef_imp_trans hK'_clit hmem_c hmK'
              (by simp [conLitPForm, PForm.and, PForm.neg, PForm.maxVarSucc, hm_anno, hm_base]) hmG
            have himp_G := qef_and_imp_to_imp_under hK'_G hmH hql_m hmG
            refine himp_G.mono (fun _ h => h) ?_
            have hps_len : ps.length ≤ Φ.qprefix.length :=
              annoPrefixList_length_le_qprefix Φ l'.var P l'.annot
            have hfsc_len : fs_c.length = c.length := List.length_map ..
            have ha_sz : (annoPForm Φ l'.var P l'.annot).formSize ≤ Φ.qprefix.length * 14 + 3 :=
              cs24_annoPForm_formSize_le Φ l'.var P l'.annot
            have hb_sz : (irmLitBasePForm l').formSize ≤ 4 := by
              cases hb : l'.sign <;> simp [irmLitBasePForm, hb, PForm.neg, PForm.formSize]
            have hcl_sz : (conLitPForm Φ P l').formSize ≤ Φ.qprefix.length * 14 + 13 := by
              have : (conLitPForm Φ P l').formSize =
                  (annoPForm Φ l'.var P l'.annot).formSize + (irmLitBasePForm l').formSize + 5 := by
                simp [conLitPForm, PForm.and, PForm.neg, PForm.formSize]; omega
              omega
            have hw1 : 4 * schemaMaxTree * (K'.formSize + ps.length * (9 + 5) + 9 + 10) ≤ 4 * S := by
              have := sch_k_le 4 4 (K'.formSize + ps.length * (9 + 5) + 9 + 10) M
                (by omega) (by dsimp only [M]; omega)
              calc 4 * schemaMaxTree * (K'.formSize + ps.length * (9 + 5) + 9 + 10)
                  = 4 * (schemaMaxTree * (K'.formSize + ps.length * (9 + 5) + 9 + 10)) := by ring
                _ ≤ 4 * S := this
            have hw1' : (ps.length + 1) *
                (40 * S + 4 * schemaMaxTree * (K'.formSize + ps.length * (9 + 5) + 9 + 10)) ≤
                (Φ.qprefix.length + 1) * (44 * S) := by
              refine Nat.mul_le_mul (Nat.succ_le_succ hps_len) ?_
              omega
            let Kc := Φ.qprefix.length * 14 + 11
            have hKc14 : c.length * (Kc + 3) = c.length * (Φ.qprefix.length * 14 + 14) :=
              congrArg (c.length * ·) (Nat.add_assoc _ 11 3)
            have hw2 : fs_c.length * (6 * schemaMaxTree * (fs_c.length * (Kc + 3) + Kc + 10)) ≤
                c.length * (6 * S) := by
              rw [hfsc_len]
              refine Nat.mul_le_mul_left _ ?_
              have := sch_k_le 6 6 (c.length * (Kc + 3) + Kc + 10) M
                (by omega) (by dsimp only [M]; rw [hKc14]; dsimp only [Kc]; omega)
              calc 6 * schemaMaxTree * (c.length * (Kc + 3) + Kc + 10)
                  = 6 * (schemaMaxTree * (c.length * (Kc + 3) + Kc + 10)) := by ring
                _ ≤ 6 * S := this
            have hb_ref : schemaMaxTree * (K'.formSize + 1) ≤ S := sch_mul_le (by dsimp only [M]; omega)
            have hb_l := sch_k_le 4 4
              (max K'.formSize ((qLitToPForm l).formSize + H.formSize + 6) + 1) M
              (by omega) (by dsimp only [M]; omega)
            have hb_ai := sch_k_le 3 3 (max K'.formSize
              (max (annoPForm Φ l'.var P l'.annot).formSize (irmLitBasePForm l').formSize) + 1) M
              (by omega) (by dsimp only [M]; omega)
            have hb_tr := sch_k_le 3 3
              (max K'.formSize (max (conLitPForm Φ P l').formSize G.formSize) + 1) M
              (by omega) (by dsimp only [M]; omega)
            have hb_cu := sch_k_le 2 2 (H.formSize + (qLitToPForm l).formSize + G.formSize + 5) M
              (by omega) (by dsimp only [M]; omega)
            have hS100 : 100 * S ≤ (Φ.qprefix.length + 1) * (100 * S) := by
              calc 100 * S = 1 * (100 * S) := by ring
                _ ≤ (Φ.qprefix.length + 1) * (100 * S) := Nat.mul_le_mul_right _ (by omega)
            have h44 : (Φ.qprefix.length + 1) * (44 * S) + (Φ.qprefix.length + 1) * (100 * S) =
                (Φ.qprefix.length + 1) * (144 * S) := by ring
            have h144 : (Φ.qprefix.length + 1) * (144 * S) ≤ (Φ.qprefix.length + 1) * (200 * S) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega))
            dsimp only [G, conClausePForm, fs_c, Kc, cStep] at hw2 hb_tr hb_cu ⊢
            omega
      have helim := qef_wrapOr_elim_under H G hmH hmG fs hm_fs hk_fs hstep_lit
      have hfin := qef_mp_under helim hH_mat hmH (by
        rw [← qClauseToPForm_eq_wrapOr]
        exact maxVarSucc_qClauseToPForm_le raw fun l hl =>
          Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hraw_mem hl) (by omega)) hmG
      refine hfin.mono (fun _ h => h) ?_
      have hfs_len : fs.length = raw.length := List.length_map ..
      rw [hfs_len]
      have hM_le : M ≤ 36 * (c.length * (Φ.qprefix.length + 1) + raw.length + Φ.qprefix.length + 60) := by
        dsimp only [M]
        have h1 : c.length * (Φ.qprefix.length * 14 + 14) =
            14 * (c.length * (Φ.qprefix.length + 1)) := by ring
        omega
      let M' := c.length * (Φ.qprefix.length + 1) + raw.length + Φ.qprefix.length + 60
      let S' := schemaMaxTree * M'
      have hS_S' : S ≤ 36 * S' := by
        calc S = schemaMaxTree * M := rfl
          _ ≤ schemaMaxTree * (36 * M') := sch_mul_le hM_le
          _ = 36 * S' := by dsimp only [S']; ring
      have hqmat : (qClauseToPForm raw).formSize ≤ raw.length * 8 + 1 := formSize_qClauseToPForm_le raw
      have hG_sz' : G.formSize ≤ 18 * (c.length * (Φ.qprefix.length + 1)) + 1 := by
        have h1 : c.length * (Φ.qprefix.length * 14 + 14) = 14 * (c.length * (Φ.qprefix.length + 1)) := by ring
        omega
      have hconst : 2 * (schemaMaxTree * (max H.formSize (qClauseToPForm raw).formSize + 1)) ≤ 36 * S' := by
        have hle := sch_mul_le (a := max H.formSize (qClauseToPForm raw).formSize + 1) (b := 18 * M')
          (by dsimp only [M']; omega)
        calc 2 * (schemaMaxTree * (max H.formSize (qClauseToPForm raw).formSize + 1))
            ≤ 2 * (schemaMaxTree * (18 * M')) := Nat.mul_le_mul_left 2 hle
          _ = 36 * S' := by dsimp only [S']; ring
      have hmp : 3 * (schemaMaxTree * (max H.formSize (max (qClauseToPForm raw).formSize G.formSize) + 1)) ≤
          54 * S' := by
        have hle := sch_mul_le (a := max H.formSize (max (qClauseToPForm raw).formSize G.formSize) + 1)
          (b := 18 * M') (by dsimp only [M']; omega)
        calc 3 * (schemaMaxTree * (max H.formSize (max (qClauseToPForm raw).formSize G.formSize) + 1))
            ≤ 3 * (schemaMaxTree * (18 * M')) := Nat.mul_le_mul_left 3 hle
          _ = 54 * S' := by dsimp only [S']; ring
      rw [qClauseToPForm_eq_wrapOr] at hconst hmp
      have h24 : 24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10) ≤
          432 * S' := by
        have hle := sch_mul_le (a := H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10) (b := 18 * M')
          (by dsimp only [M']; omega)
        calc 24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10)
            = 24 * (schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10)) := by ring
          _ ≤ 24 * (schemaMaxTree * (18 * M')) := Nat.mul_le_mul_left 24 hle
          _ = 432 * S' := by dsimp only [S']; ring
      have hcstep_bound : cStep +
          24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10) ≤
          (c.length + 1) * ((Φ.qprefix.length + 1) * (8800 * S')) := by
        have h_1 : (Φ.qprefix.length + 1) * (200 * S) ≤
            (c.length + 1) * ((Φ.qprefix.length + 1) * (7200 * S')) := by
          have h_in1 : (Φ.qprefix.length + 1) * (200 * S) ≤
              (Φ.qprefix.length + 1) * (7200 * S') := by
            refine Nat.mul_le_mul_left _ ?_
            have := Nat.mul_le_mul_left 200 hS_S'
            omega
          calc (Φ.qprefix.length + 1) * (200 * S)
              ≤ (Φ.qprefix.length + 1) * (7200 * S') := h_in1
            _ = 1 * ((Φ.qprefix.length + 1) * (7200 * S')) := by ring
            _ ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (7200 * S')) :=
              Nat.mul_le_mul_right _ (by omega)
        have h_2 : c.length * (6 * S) ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (216 * S')) := by
          have hc_le : c.length * (6 * S) ≤ (c.length + 1) * (216 * S') := by
            refine Nat.mul_le_mul (Nat.le_succ _) ?_
            have := Nat.mul_le_mul_left 6 hS_S'
            omega
          have h216 : 216 * S' ≤ (Φ.qprefix.length + 1) * (216 * S') := by
            calc 216 * S' = 1 * (216 * S') := by ring
              _ ≤ (Φ.qprefix.length + 1) * (216 * S') := Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_trans hc_le (Nat.mul_le_mul_left _ h216)
        have h_3 : 432 * S' ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (432 * S')) := by
          have h1 : 432 * S' ≤ (Φ.qprefix.length + 1) * (432 * S') := by
            calc 432 * S' = 1 * (432 * S') := by ring
              _ ≤ (Φ.qprefix.length + 1) * (432 * S') := Nat.mul_le_mul_right _ (by omega)
          have h2 : (Φ.qprefix.length + 1) * (432 * S') ≤
              (c.length + 1) * ((Φ.qprefix.length + 1) * (432 * S')) := by
            calc (Φ.qprefix.length + 1) * (432 * S') =
                  1 * ((Φ.qprefix.length + 1) * (432 * S')) := by ring
              _ ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (432 * S')) :=
                Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_trans h1 h2
        have hsum : (c.length + 1) * ((Φ.qprefix.length + 1) * (7200 * S')) +
            (c.length + 1) * ((Φ.qprefix.length + 1) * (216 * S')) +
            (c.length + 1) * ((Φ.qprefix.length + 1) * (432 * S')) =
            (c.length + 1) * ((Φ.qprefix.length + 1) * (7848 * S')) := by ring
        have h7848 : (c.length + 1) * ((Φ.qprefix.length + 1) * (7848 * S')) ≤
            (c.length + 1) * ((Φ.qprefix.length + 1) * (8800 * S')) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S' (by omega)))
        change ((Φ.qprefix.length + 1) * (200 * S) + c.length * (6 * S)) +
            24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10) ≤
            (c.length + 1) * ((Φ.qprefix.length + 1) * (8800 * S'))
        calc ((Φ.qprefix.length + 1) * (200 * S) + c.length * (6 * S)) +
              24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10)
            ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (7200 * S')) +
                (c.length + 1) * ((Φ.qprefix.length + 1) * (216 * S')) +
                (c.length + 1) * ((Φ.qprefix.length + 1) * (432 * S')) :=
              Nat.add_le_add (Nat.add_le_add h_1 h_2) (Nat.le_trans h24 h_3)
          _ = (c.length + 1) * ((Φ.qprefix.length + 1) * (7848 * S')) := hsum
          _ ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (8800 * S')) := h7848
      have hmul_out := Nat.mul_le_mul_left (raw.length + 1) hcstep_bound
      have h_tail : (qClauseToPForm raw).formSize +
          2 * (schemaMaxTree * (max H.formSize (wrapOr (List.map qLitToPForm raw)).formSize + 1)) +
          3 * (schemaMaxTree * (max H.formSize
            (max (wrapOr (List.map qLitToPForm raw)).formSize G.formSize) + 1)) ≤
          (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) := by
        have h1 : (qClauseToPForm raw).formSize ≤ 18 * S' := by
          have hle : (qClauseToPForm raw).formSize ≤ 18 * M' := by dsimp only [M']; omega
          calc (qClauseToPForm raw).formSize ≤ 18 * M' := hle
            _ ≤ schemaMaxTree * (18 * M') := Nat.le_mul_of_pos_left (18 * M') hpos
            _ = 18 * S' := by dsimp only [S']; ring
        have h200S : (qClauseToPForm raw).formSize +
            2 * (schemaMaxTree * (max H.formSize (wrapOr (List.map qLitToPForm raw)).formSize + 1)) +
            3 * (schemaMaxTree * (max H.formSize
              (max (wrapOr (List.map qLitToPForm raw)).formSize G.formSize) + 1)) ≤ 200 * S' := by
          have hc : 18 * S' + 36 * S' + 54 * S' ≤ 200 * S' := by
            calc 18 * S' + 36 * S' + 54 * S' = 108 * S' := by ring
              _ ≤ 200 * S' := Nat.mul_le_mul_right S' (by omega)
          omega
        have h200 : 200 * S' ≤
            (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) := by
          have h_a : 200 * S' ≤ (Φ.qprefix.length + 1) * (200 * S') := by
            calc 200 * S' = 1 * (200 * S') := by ring
              _ ≤ (Φ.qprefix.length + 1) * (200 * S') := Nat.mul_le_mul_right _ (by omega)
          have h_b : (Φ.qprefix.length + 1) * (200 * S') ≤
              (c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S')) := by
            calc (Φ.qprefix.length + 1) * (200 * S') =
                  1 * ((Φ.qprefix.length + 1) * (200 * S')) := by ring
              _ ≤ (c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S')) :=
                Nat.mul_le_mul_right _ (by omega)
          have h_c : (c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S')) ≤
              (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) := by
            calc (c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S')) =
                  1 * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) := by ring
              _ ≤ (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) :=
                Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_trans h_a (Nat.le_trans h_b h_c)
        exact Nat.le_trans h200S h200
      have h9000 : (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (8800 * S'))) +
          (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) =
          (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (9000 * schemaMaxTree * M'))) := by
        dsimp only [S']; ring
      rw [← qClauseToPForm_eq_wrapOr] at h_tail ⊢
      have h_all :
          (raw.length + 1) *
              (cStep + 24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10)) +
            ((qClauseToPForm raw).formSize +
              2 * (schemaMaxTree * (max H.formSize (qClauseToPForm raw).formSize + 1)) +
              3 * (schemaMaxTree * (max H.formSize (max (qClauseToPForm raw).formSize G.formSize) + 1))) ≤
          (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (9000 * schemaMaxTree * M'))) := by
        calc (raw.length + 1) *
                (cStep + 24 * schemaMaxTree * (H.formSize + G.formSize + raw.length * (4 + 3) + 4 + 10)) +
              ((qClauseToPForm raw).formSize +
                2 * (schemaMaxTree * (max H.formSize (qClauseToPForm raw).formSize + 1)) +
                3 * (schemaMaxTree * (max H.formSize (max (qClauseToPForm raw).formSize G.formSize) + 1)))
            ≤ (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (8800 * S'))) +
                (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (200 * S'))) :=
              Nat.add_le_add hmul_out h_tail
          _ = (raw.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * (9000 * schemaMaxTree * M'))) :=
              h9000
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _)) h_all

/-! ## Section 3: Boolean/`*` Instantiation Split (`[CS24-PREINST]`) & `IRMStep.inst` Simulation -/

private theorem qef_imp_contrapose_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.imp B)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (B.neg.imp A.neg))
      (c + 56 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 20))) := by
  let K₁ := B.neg.and H
  let K₂ := A.and K₁
  have hmBn : B.neg.maxVarSucc ≤ base + defs.length := by
    simp only [PForm.neg, PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmB, Nat.zero_le _⟩
  have hmK₁ : K₁.maxVarSucc ≤ base + defs.length := by
    simp only [K₁, PForm.and, PForm.neg, PForm.maxVarSucc]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmBn, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
  have hmK₂ : K₂.maxVarSucc ≤ base + defs.length := by
    simp only [K₂, PForm.and, PForm.neg, PForm.maxVarSucc]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmK₁, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
  have hK₂_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K₂ hmK₂
  have hK₂_A := qef_and_left_under hK₂_ref hmK₂ hmA hmK₁
  have hK₂_K₁ := qef_and_right_under hK₂_ref hmK₂ hmA hmK₁
  have hK₂_Bn := qef_and_left_under hK₂_K₁ hmK₂ hmBn hmH
  have hK₂_H := qef_and_right_under hK₂_K₁ hmK₂ hmBn hmH
  have hK₂_AB := qef_imp_trans hK₂_H h hmK₂ hmH (by
    simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmA, hmB⟩)
  have hK₂_B := qef_mp_under hK₂_AB hK₂_A hmK₂ hmA hmB
  have hK₂_bot := qef_ex_falso_under hK₂_B hK₂_Bn hmK₂ hmB (B := PForm.bot) (by simp [PForm.maxVarSucc])
  have hK₁_An := qef_and_curry_rev hK₂_bot hmA hmK₁ (by simp [PForm.maxVarSucc])
  have hfin := qef_and_curry_rev hK₁_An hmBn hmH (by
    simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmA, Nat.zero_le _⟩)
  refine hfin.mono (fun _ hx => hx) ?_
  have hsBn : B.neg.formSize = B.formSize + 2 := by simp [PForm.neg, PForm.formSize]; omega
  have hsAn : (A.imp PForm.bot).formSize = A.formSize + 2 := by simp [PForm.formSize]; omega
  have hsK₁ : K₁.formSize ≤ B.formSize + H.formSize + 7 := by
    have : K₁.formSize = B.neg.formSize + H.formSize + 5 := by
      simp [K₁, PForm.and, PForm.neg, PForm.formSize]; omega
    omega
  have hsK₂ : K₂.formSize ≤ H.formSize + A.formSize + B.formSize + 12 := by
    have : K₂.formSize = A.formSize + K₁.formSize + 5 := by
      simp [K₂, PForm.and, PForm.neg, PForm.formSize]; omega
    omega
  let M := H.formSize + A.formSize + B.formSize + 20
  have h0 := sch_mul_le (a := K₂.formSize + 1) (b := M) (by dsimp only [M]; omega)
  have h1 := sch_k_le 4 4 (max K₂.formSize (A.formSize + K₁.formSize + 6) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have h2 := sch_k_le 4 4 (max K₂.formSize (B.neg.formSize + H.formSize + 6) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have h3 := sch_k_le 3 3 (max K₂.formSize (max H.formSize (A.imp B).formSize) + 1) M
    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
  have h4 := sch_k_le 3 3 (max K₂.formSize (max A.formSize B.formSize) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have h5 := sch_k_le 16 16 (max K₂.formSize (B.formSize + PForm.bot.formSize + 6) + 1) M
    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
  have h6 := sch_k_le 2 2 (max A.formSize (max K₁.formSize PForm.bot.formSize) + 1) M
    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
  have h7 := sch_k_le 2 2 (max B.neg.formSize (max H.formSize (A.imp PForm.bot).formSize) + 1) M
    (by omega) (by dsimp only [M]; omega)
  dsimp only [K₁, K₂, M] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  omega

private theorem qef_iff_trans_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B C : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.iff B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (B.iff C)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.iff C))
      (2 * c1 + 2 * c2 +
        100 * (schemaMaxTree * (H.formSize + 2 * A.formSize + 2 * B.formSize + 2 * C.formSize + 20))) := by
  have hAB := qef_iff_mp_under h1 hmH hmA hmB
  have hBC := qef_iff_mp_under h2 hmH hmB hmC
  have hAC := qef_imp_trans_under hAB hBC hmH hmA hmB hmC
  have hCB := qef_iff_mpr_under h2 hmH hmB hmC
  have hBA := qef_iff_mpr_under h1 hmH hmA hmB
  have hCA := qef_imp_trans_under hCB hBA hmH hmC hmB hmA
  have hfin := qef_iff_intro_under hAC hCA hmH hmA hmC
  refine hfin.mono (fun _ hx => hx) ?_
  let M := H.formSize + 2 * A.formSize + 2 * B.formSize + 2 * C.formSize + 20
  have ha := sch_k_le 5 5 (max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have hb := sch_k_le 5 5 (max H.formSize (2 * B.formSize + 2 * C.formSize + 8) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have hc := sch_k_le 36 36 (H.formSize + A.formSize + B.formSize + C.formSize + 15) M
    (by omega) (by dsimp only [M]; omega)
  have hd := sch_k_le 36 36 (H.formSize + C.formSize + B.formSize + A.formSize + 15) M
    (by omega) (by dsimp only [M]; omega)
  have he := sch_k_le 3 3 (max H.formSize (max (A.imp C).formSize (C.imp A).formSize) + 1) M
    (by omega) (by simp [PForm.formSize]; dsimp only [M]; omega)
  dsimp only [M] at ha hb hc hd he
  omega

/-- Extract Boolean entries (`pos`/`neg`) from an `IR(M)` annotation (`[CS24-PREINST]`). -/
def splitLDAnnotBool (σ : List (Nat × LDPol)) : List (Nat × Bool) :=
  σ.filterMap fun
    | (u, .pos) => some (u, true)
    | (u, .neg) => some (u, false)
    | (_, .star) => none

/-- Extract `*`-entries from an `IR(M)` annotation (`[CS24-PREINST]`). -/
def splitLDAnnotStar (σ : List (Nat × LDPol)) : List (Nat × LDPol) :=
  σ.filterMap fun
    | (u, .star) => some (u, .star)
    | _ => none

private theorem irLookup_eq_none_of_not_mem_fst (l : List (Nat × Bool)) (u : Nat)
    (hnotin : u ∉ l.map Prod.fst) : irLookup l u = none := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnotin
      have hne : (q.1 == u) = false := beq_false_of_ne (Ne.symm hnotin.1)
      have ih' := ih hnotin.2
      simpa [irLookup, hne] using ih'

private theorem irmLookup_eq_none_of_not_mem_fst (l : List (Nat × LDPol)) (u : Nat)
    (hnotin : u ∉ l.map Prod.fst) : irmLookup l u = none := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnotin
      have hne : (q.1 == u) = false := beq_false_of_ne (Ne.symm hnotin.1)
      have ih' := ih hnotin.2
      simpa [irmLookup, hne] using ih'

private theorem mem_map_fst_splitLDAnnotBool {σ : List (Nat × LDPol)} {u : Nat}
    (hm : u ∈ (splitLDAnnotBool σ).map Prod.fst) : u ∈ σ.map Prod.fst := by
  rcases List.mem_map.mp hm with ⟨⟨v, b⟩, hv, rfl⟩
  dsimp only [splitLDAnnotBool] at hv
  rcases List.mem_filterMap.mp hv with ⟨⟨w, pol⟩, hw, hfg⟩
  cases pol with
  | pos => simp only at hfg; cases hfg; exact List.mem_map.mpr ⟨(v, .pos), hw, rfl⟩
  | neg => simp only at hfg; cases hfg; exact List.mem_map.mpr ⟨(v, .neg), hw, rfl⟩
  | star => simp only at hfg; cases hfg

private theorem mem_map_fst_splitLDAnnotStar {σ : List (Nat × LDPol)} {u : Nat}
    (hm : u ∈ (splitLDAnnotStar σ).map Prod.fst) : u ∈ σ.map Prod.fst := by
  rcases List.mem_map.mp hm with ⟨⟨v, b⟩, hv, rfl⟩
  dsimp only [splitLDAnnotStar] at hv
  rcases List.mem_filterMap.mp hv with ⟨⟨w, pol⟩, hw, hfg⟩
  cases pol with
  | pos => simp only at hfg; cases hfg
  | neg => simp only at hfg; cases hfg
  | star => simp only at hfg; cases hfg; exact List.mem_map.mpr ⟨(v, .star), hw, rfl⟩

/-- When keys in `σ` are distinct, `splitLDAnnotBool` matches non-`*` entries of `irmLookup σ`. -/
theorem irLookup_splitLDAnnotBool (σ : List (Nat × LDPol)) (hnodup : (σ.map Prod.fst).Nodup)
    (u : Nat) :
    irLookup (splitLDAnnotBool σ) u =
      match irmLookup σ u with
      | some .pos => some true
      | some .neg => some false
      | _ => none := by
  induction σ with
  | nil => simp [splitLDAnnotBool, irLookup, irmLookup]
  | cons p rest ih =>
      rcases p with ⟨v, pol⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have ih' := ih hnodup.2
      cases pol with
      | pos =>
          simp only [splitLDAnnotBool, List.filterMap_cons] at ih' ⊢
          by_cases huv : v == u
          · simp [irLookup, irmLookup, huv]
          · simpa [irLookup, irmLookup, huv, splitLDAnnotBool] using ih'
      | neg =>
          simp only [splitLDAnnotBool, List.filterMap_cons] at ih' ⊢
          by_cases huv : v == u
          · simp [irLookup, irmLookup, huv]
          · simpa [irLookup, irmLookup, huv, splitLDAnnotBool] using ih'
      | star =>
          by_cases huv : v == u
          · have hveq : v = u := beq_iff_eq.mp huv
            have hnotin : u ∉ (splitLDAnnotBool rest).map Prod.fst :=
              fun hm => hnodup.1 (hveq ▸ mem_map_fst_splitLDAnnotBool hm)
            have hnf := irLookup_eq_none_of_not_mem_fst (splitLDAnnotBool rest) u hnotin
            have h_lhs : irLookup (splitLDAnnotBool ((v, .star) :: rest)) u =
                irLookup (splitLDAnnotBool rest) u := by simp [splitLDAnnotBool]
            rw [h_lhs, hnf]
            simp [irmLookup, huv]
          · simp only [splitLDAnnotBool, List.filterMap_cons] at ih' ⊢
            simpa [irmLookup, huv, splitLDAnnotBool] using ih'

/-- When keys in `σ` are distinct, `splitLDAnnotStar` matches `*`-entries of `irmLookup σ`. -/
theorem irmLookup_splitLDAnnotStar (σ : List (Nat × LDPol)) (hnodup : (σ.map Prod.fst).Nodup)
    (u : Nat) :
    irmLookup (splitLDAnnotStar σ) u =
      match irmLookup σ u with
      | some .star => some .star
      | _ => none := by
  induction σ with
  | nil => simp [splitLDAnnotStar, irmLookup]
  | cons p rest ih =>
      rcases p with ⟨v, pol⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have ih' := ih hnodup.2
      cases pol with
      | pos =>
          by_cases huv : v == u
          · have hveq : v = u := beq_iff_eq.mp huv
            have hnotin : u ∉ (splitLDAnnotStar rest).map Prod.fst :=
              fun hm => hnodup.1 (hveq ▸ mem_map_fst_splitLDAnnotStar hm)
            have hnf := irmLookup_eq_none_of_not_mem_fst (splitLDAnnotStar rest) u hnotin
            have h_lhs : irmLookup (splitLDAnnotStar ((v, .pos) :: rest)) u =
                irmLookup (splitLDAnnotStar rest) u := by simp [splitLDAnnotStar]
            rw [h_lhs, hnf]
            simp [irmLookup, huv]
          · simp only [splitLDAnnotStar, List.filterMap_cons] at ih' ⊢
            simpa [irmLookup, huv, splitLDAnnotStar] using ih'
      | neg =>
          by_cases huv : v == u
          · have hveq : v = u := beq_iff_eq.mp huv
            have hnotin : u ∉ (splitLDAnnotStar rest).map Prod.fst :=
              fun hm => hnodup.1 (hveq ▸ mem_map_fst_splitLDAnnotStar hm)
            have hnf := irmLookup_eq_none_of_not_mem_fst (splitLDAnnotStar rest) u hnotin
            have h_lhs : irmLookup (splitLDAnnotStar ((v, .neg) :: rest)) u =
                irmLookup (splitLDAnnotStar rest) u := by simp [splitLDAnnotStar]
            rw [h_lhs, hnf]
            simp [irmLookup, huv]
          · simp only [splitLDAnnotStar, List.filterMap_cons] at ih' ⊢
            simpa [irmLookup, huv, splitLDAnnotStar] using ih'
      | star =>
          simp only [splitLDAnnotStar, List.filterMap_cons] at ih' ⊢
          by_cases huv : v == u
          · simp [irmLookup, huv]
          · simpa [irmLookup, huv, splitLDAnnotStar] using ih'

/-- Pair of extension formulas `(setDef, valDef)` at universal index `i` for instantiating `P₀` by `σ`. -/
def instLDPair (P₀ : PolicyVars) (σ : List (Nat × LDPol)) (u i : Nat) : PForm × PForm :=
  let s₀ := PForm.var (P₀.setAt i)
  let v₀ := PForm.var (P₀.valAt i)
  match irmLookup σ u with
  | none => (s₀, v₀)
  | some .pos => (PForm.top, s₀.iteForm v₀ PForm.top)
  | some .neg => (PForm.top, s₀.iteForm v₀ PForm.bot)
  | some .star => (PForm.top, s₀.iteForm v₀ PForm.bot)

/-- Formula pairs instantiating policy `P₀` by annotation `σ` across `univVarsAsc Φ`. -/
def instLDPolicyPairs (Φ : PCNF) (P₀ : PolicyVars) (σ : List (Nat × LDPol)) : List (PForm × PForm) :=
  (univVarsAsc Φ).zipIdx.map fun (u, i) => instLDPair P₀ σ u i

/-- Extension definitions for instantiating `P₀` by `σ`. -/
def instLDPolicyDefs (Φ : PCNF) (P₀ : PolicyVars) (σ : List (Nat × LDPol)) : List PForm :=
  flattenPairs (instLDPolicyPairs Φ P₀ σ)

/-- Variable layout for `instLDPolicy` (shares interleaved pair indexing with `axiomPolicy`). -/
abbrev instLDPolicy (Φ : PCNF) (base0 : Nat) : PolicyVars :=
  axiomPolicy Φ base0

/-- Exact definition count of `instLDPolicyDefs`. -/
theorem instLDPolicyDefs_length (Φ : PCNF) (P₀ : PolicyVars) (σ : List (Nat × LDPol)) :
    (instLDPolicyDefs Φ P₀ σ).length = 2 * (univVarsAsc Φ).length := by
  simp [instLDPolicyDefs, length_flattenPairs, instLDPolicyPairs]

private theorem instLDPair_maxVarSucc_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀)
    (σ : List (Nat × LDPol)) (u : Nat) {i : Nat} (hi : i < (univVarsAsc Φ).length) :
    (instLDPair P₀ σ u i).1.maxVarSucc ≤ base + defs.length ∧
    (instLDPair P₀ σ u i).2.maxVarSucc ≤ base + defs.length := by
  have hs := hp₀.setVars_lt i hi
  have hv := hp₀.valVars_lt i hi
  dsimp only [instLDPair]
  cases h : irmLookup σ u with
  | none => constructor <;> simp [PForm.maxVarSucc, hs, hv]
  | some pol =>
      cases pol <;>
        simp [PForm.top, PForm.iteForm, PForm.and, PForm.neg, PForm.maxVarSucc] <;> omega

/-- `instLDPolicyDefs` satisfies `pefExtValid` at `base + defs.length`. -/
theorem pefExtValid_instLDPolicyDefs {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀) (σ : List (Nat × LDPol)) :
    pefExtValid (base + defs.length) (instLDPolicyDefs Φ P₀ σ) := by
  refine pefExtValid_of_forall_maxVarSucc_le (base + defs.length) (instLDPolicyDefs Φ P₀ σ) fun d hd => ?_
  rw [instLDPolicyDefs, mem_flattenPairs_iff] at hd
  rcases hd with ⟨p, hp, rfl | rfl⟩ <;>
  · dsimp only [instLDPolicyPairs] at hp
    rcases List.mem_map.mp hp with ⟨⟨u, i⟩, him, rfl⟩
    have hi : i < (univVarsAsc Φ).length := (cs24_mem_zipIdx_iff.mp him).1
    first
    | exact (instLDPair_maxVarSucc_le hp₀ σ u hi).1
    | exact (instLDPair_maxVarSucc_le hp₀ σ u hi).2

private theorem instLDPolicyDefs_getElem (Φ : PCNF) (P₀ : PolicyVars) (σ : List (Nat × LDPol))
    {i : Nat} (hi : i < (univVarsAsc Φ).length) :
    let id_ := instLDPolicyDefs Φ P₀ σ
    let us := univVarsAsc Φ
    let u := us[i]'hi
    (id_[2 * i]'(by rw [instLDPolicyDefs_length]; omega) = (instLDPair P₀ σ u i).1) ∧
    (id_[2 * i + 1]'(by rw [instLDPolicyDefs_length]; omega) = (instLDPair P₀ σ u i).2) := by
  intro id_ us u
  have hi_p : i < (instLDPolicyPairs Φ P₀ σ).length := by simp [instLDPolicyPairs, hi]
  constructor
  · have h := getElem_flattenPairs_even (instLDPolicyPairs Φ P₀ σ) hi_p
    simpa [id_, instLDPolicyDefs, instLDPolicyPairs, u, us] using h
  · have h := getElem_flattenPairs_odd (instLDPolicyPairs Φ P₀ σ) hi_p
    simpa [id_, instLDPolicyDefs, instLDPolicyPairs, u, us] using h

/-- `instLDPolicy` satisfies `PolicyValid` after appending `instLDPolicyDefs`. -/
theorem policyValid_instLDPolicy {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P₀ : PolicyVars} (hvalid : pefExtValid base defs) (hp₀ : PolicyValid Φ base defs P₀)
    (σ : List (Nat × LDPol)) :
    PolicyValid Φ base (defs ++ instLDPolicyDefs Φ P₀ σ) (instLDPolicy Φ (base + defs.length)) := by
  have hnew := pefExtValid_instLDPolicyDefs hp₀ σ
  have hvalid' := pefExtValid_append base defs _ hvalid hnew
  have hlen := instLDPolicyDefs_length Φ P₀ σ
  refine ⟨by simp [instLDPolicy, axiomPolicy], by simp [instLDPolicy, axiomPolicy], ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [axiomPolicy_setAt Φ _ hi, List.length_append, hlen]; omega
  · intro i hi; rw [axiomPolicy_valAt Φ _ hi, List.length_append, hlen]; omega
  · intro i hi
    rw [axiomPolicy_setAt Φ _ hi]
    have hj : defs.length + 2 * i < (defs ++ instLDPolicyDefs Φ P₀ σ).length := by
      rw [List.length_append, hlen]; omega
    have hdep := extDepLevel_ext_eq Φ base (defs ++ instLDPolicyDefs Φ P₀ σ) hvalid' (defs.length + 2 * i) hj
    rw [show base + (defs.length + 2 * i) = base + defs.length + 2 * i by omega] at hdep
    rw [hdep, getElem_append_add defs (instLDPolicyDefs Φ P₀ σ) (by rw [hlen]; omega),
      (instLDPolicyDefs_getElem Φ P₀ σ hi).1]
    dsimp only [instLDPair]
    let us := univVarsAsc Φ
    cases irmLookup σ (us[i]'hi) with
    | none =>
        rw [pformDepLevel_var, extDepLevel_append_left Φ base defs _ hvalid hvalid' _ (hp₀.setVars_lt i hi)]
        exact hp₀.setVars_dep i hi
    | some pol => cases pol <;> simp [pformDepLevel_top]
  · intro i hi
    rw [axiomPolicy_valAt Φ _ hi]
    have hj : defs.length + (2 * i + 1) < (defs ++ instLDPolicyDefs Φ P₀ σ).length := by
      rw [List.length_append, hlen]; omega
    have hdep := extDepLevel_ext_eq Φ base (defs ++ instLDPolicyDefs Φ P₀ σ) hvalid'
      (defs.length + (2 * i + 1)) hj
    rw [show base + (defs.length + (2 * i + 1)) = base + defs.length + 2 * i + 1 by omega] at hdep
    rw [hdep, getElem_append_add defs (instLDPolicyDefs Φ P₀ σ) (by rw [hlen]; omega),
      (instLDPolicyDefs_getElem Φ P₀ σ hi).2]
    dsimp only [instLDPair]
    have hs_eq := extDepLevel_append_left Φ base defs (instLDPolicyDefs Φ P₀ σ) hvalid hvalid'
      (P₀.setAt i) (hp₀.setVars_lt i hi)
    have hv_eq := extDepLevel_append_left Φ base defs (instLDPolicyDefs Φ P₀ σ) hvalid hvalid'
      (P₀.valAt i) (hp₀.valVars_lt i hi)
    have hs_dep := hp₀.setVars_dep i hi
    have hv_dep := hp₀.valVars_dep i hi
    let us := univVarsAsc Φ
    cases irmLookup σ (us[i]'hi) with
    | none => rw [pformDepLevel_var, hv_eq]; exact hv_dep
    | some pol =>
        cases pol <;>
          simp only [pformDepLevel_iteForm, pformDepLevel_var, pformDepLevel_top, pformDepLevel_bot,
            hs_eq, hv_eq] <;>
          exact Nat.max_le.mpr ⟨hs_dep, Nat.max_le.mpr ⟨hv_dep, Nat.zero_le _⟩⟩

private theorem qef_instLD_pair_defs {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P₀ : PolicyVars} (hvalid : pefExtValid base defs) (hp₀ : PolicyValid Φ base defs P₀)
    (σ : List (Nat × LDPol)) {i : Nat} (hi : i < (univVarsAsc Φ).length) :
    let defs' := defs ++ instLDPolicyDefs Φ P₀ σ
    let P₁ := instLDPolicy Φ (base + defs.length)
    let us := univVarsAsc Φ
    let pr := instLDPair P₀ σ (us[i]'hi) i
    QEFDerives Φ base defs' avail ((PForm.var (P₁.setAt i)).iff pr.1) (2 * pr.1.formSize + 9) ∧
    QEFDerives Φ base defs' avail ((PForm.var (P₁.valAt i)).iff pr.2) (2 * pr.2.formSize + 9) := by
  intro defs' P₁ us pr
  have hvalid' := pefExtValid_append base defs _ hvalid (pefExtValid_instLDPolicyDefs hp₀ σ)
  have hlen := instLDPolicyDefs_length Φ P₀ σ
  have hget := instLDPolicyDefs_getElem Φ P₀ σ hi
  constructor
  · have hj : defs.length + 2 * i < defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
    have h := qef_of_extDef (Φ := Φ) (base := base) (avail := avail) hvalid' (defs.length + 2 * i) hj
    rw [show base + (defs.length + 2 * i) = base + defs.length + 2 * i by omega,
      getElem_append_add defs (instLDPolicyDefs Φ P₀ σ) (by rw [hlen]; omega), hget.1] at h
    simpa [P₁, instLDPolicy, axiomPolicy_setAt Φ _ hi] using h
  · have hj : defs.length + (2 * i + 1) < defs'.length := by
      dsimp only [defs']; rw [List.length_append, hlen]; omega
    have h := qef_of_extDef (Φ := Φ) (base := base) (avail := avail) hvalid' (defs.length + (2 * i + 1)) hj
    rw [show base + (defs.length + (2 * i + 1)) = base + defs.length + 2 * i + 1 by omega,
      getElem_append_add defs (instLDPolicyDefs Φ P₀ σ) (by rw [hlen]; omega), hget.2] at h
    simpa [P₁, instLDPolicy, axiomPolicy_valAt Φ _ hi] using h

private theorem instLDPair_formSize_le (P₀ : PolicyVars) (σ : List (Nat × LDPol)) (u i : Nat) :
    (instLDPair P₀ σ u i).1.formSize ≤ 3 ∧ (instLDPair P₀ σ u i).2.formSize ≤ 20 := by
  dsimp only [instLDPair]
  cases irmLookup σ u with
  | none => simp [PForm.formSize]
  | some pol => cases pol <;> simp [PForm.top, PForm.iteForm, PForm.and, PForm.neg, PForm.formSize]

private theorem qef_imp_const_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp B) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp B))
      (c + 12 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 15))) := by
  let K := A.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by
    simp only [K, PForm.and, PForm.neg, PForm.maxVarSucc]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
  have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hK_H := qef_and_right_under hK_ref hmK hmA hmH
  have hK_B := qef_imp_trans hK_H h hmK hmH hmB
  have hfin := qef_and_curry_rev hK_B hmA hmH hmB
  refine hfin.mono (fun _ hx => hx) ?_
  have hsK : K.formSize = A.formSize + H.formSize + 5 := by
    simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
  let M := H.formSize + A.formSize + B.formSize + 15
  have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
  have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have h2 := sch_k_le 3 3 (max K.formSize (max H.formSize B.formSize) + 1) M
    (by omega) (by dsimp only [M]; omega)
  have h3 := sch_k_le 2 2 (max A.formSize (max H.formSize B.formSize) + 1) M
    (by omega) (by dsimp only [M]; omega)
  dsimp only [K, M] at h0 h1 h2 h3 ⊢
  omega

private theorem qef_instLD_polConj_imp {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀) (σ : List (Nat × LDPol)) :
    let defs' := defs ++ instLDPolicyDefs Φ P₀ σ
    let P₁ := instLDPolicy Φ (base + defs.length)
    QEFDerives Φ base defs' avail ((polConj Φ P₁).imp (polConj Φ P₀))
      ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (500 * schemaMaxTree * (Φ.qprefix.length * 36 + 60)))) := by
  intro defs' P₁
  have hnew := pefExtValid_instLDPolicyDefs hp₀ σ
  have hvalid' := pefExtValid_append base defs _ hvalid hnew
  have hp₁ := policyValid_instLDPolicy hvalid hp₀ σ
  have hp₀' := hp₀.append_right hvalid hvalid'
  let H := polConj Φ P₁
  have hmH : H.maxVarSucc ≤ base + defs'.length := maxVarSucc_polConj_le hge hp₁
  have hsH : H.formSize ≤ Φ.qprefix.length * 18 + 3 :=
    Nat.le_trans (formSize_polConj_le Φ P₁) (by have := univVarsAsc_length_le Φ; omega)
  let gs₀ := polGuards Φ P₀
  let gs₁ := polGuards Φ P₁
  have hm_gs₀ : ∀ g ∈ gs₀, g.maxVarSucc ≤ base + defs'.length := by
    intro g hg; dsimp only [gs₀, polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, him, rfl⟩
    obtain ⟨hi, hueq⟩ := cs24_mem_zipIdx_iff.mp him
    exact maxVarSucc_polGuardAt_le hge hp₀' hi hueq
  have hm_gs₁ : ∀ g ∈ gs₁, g.maxVarSucc ≤ base + defs'.length := by
    intro g hg; dsimp only [gs₁, polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, him, rfl⟩
    obtain ⟨hi, hueq⟩ := cs24_mem_zipIdx_iff.mp him
    exact maxVarSucc_polGuardAt_le hge hp₁ hi hueq
  have hk_gs₀ : ∀ g ∈ gs₀, g.formSize ≤ 13 := by
    intro g hg; dsimp only [gs₀, polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, _, rfl⟩; rw [formSize_polGuardAt]
  have hk_gs₁ : ∀ g ∈ gs₁, g.formSize ≤ 13 := by
    intro g hg; dsimp only [gs₁, polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, _, rfl⟩; rw [formSize_polGuardAt]
  let M := Φ.qprefix.length * 36 + 60
  let S := schemaMaxTree * M
  let cStep := (Φ.qprefix.length + 1) * (450 * S)
  have hstep : ∀ g ∈ gs₀, QEFDerives Φ base defs' avail (H.imp g) cStep := by
    intro g hg
    dsimp only [gs₀, polGuards] at hg
    rcases List.mem_map.mp hg with ⟨⟨u, i⟩, him, rfl⟩
    obtain ⟨hi, hueq⟩ := cs24_mem_zipIdx_iff.mp him
    have hu_lt : u < base + defs'.length := by
      have hmem : u ∈ univVarsAsc Φ := by rw [← hueq]; exact List.getElem_mem hi
      have hu_m := mem_univVarsAsc_iff.mp hmem
      exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars
        (mem_vars_of_quantOf_eq_some hu_m)) (by omega)
    let vu := PForm.var u
    let s₀ := PForm.var (P₀.setAt i)
    let v₀ := PForm.var (P₀.valAt i)
    let s₁ := PForm.var (P₁.setAt i)
    let v₁ := PForm.var (P₁.valAt i)
    have hmu : vu.maxVarSucc ≤ base + defs'.length := by simp [vu, PForm.maxVarSucc, hu_lt]
    have hms₀ : s₀.maxVarSucc ≤ base + defs'.length := by
      simp [s₀, PForm.maxVarSucc]; exact hp₀'.setVars_lt i hi
    have hmv₀ : v₀.maxVarSucc ≤ base + defs'.length := by
      simp [v₀, PForm.maxVarSucc]; exact hp₀'.valVars_lt i hi
    have hms₁ : s₁.maxVarSucc ≤ base + defs'.length := by
      simp [s₁, PForm.maxVarSucc]; exact hp₁.setVars_lt i hi
    have hmv₁ : v₁.maxVarSucc ≤ base + defs'.length := by
      simp [v₁, PForm.maxVarSucc]; exact hp₁.valVars_lt i hi
    have hg1_mem : polGuardAt P₁ i u ∈ gs₁ := by
      dsimp only [gs₁, polGuards]; exact List.mem_map.mpr ⟨(u, i), him, rfl⟩
    have hH_g1 := qef_wrapAnd_mem (Φ := Φ) (base := base) (defs := defs') (avail := avail)
      gs₁ hg1_mem hm_gs₁ hk_gs₁
    have hgs₁_len : gs₁.length ≤ Φ.qprefix.length := by
      dsimp only [gs₁, polGuards]; rw [List.length_map, List.length_zipIdx]
      exact univVarsAsc_length_le Φ
    have hg1_cost : gs₁.length * (10 * schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15)) ≤
        Φ.qprefix.length * (10 * S) := by
      refine Nat.mul_le_mul hgs₁_len ?_
      have hs := sch_k_le 10 10 (gs₁.length * (13 + 5) + 13 + 15) M (by omega)
        (by dsimp only [M]; omega)
      calc 10 * schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15)
          = 10 * (schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15)) := by ring
        _ ≤ 10 * S := hs
    obtain ⟨hs_def, hv_def⟩ := qef_instLD_pair_defs (avail := avail) hvalid hp₀ σ hi
    rw [hueq] at hs_def hv_def
    let K := s₀.and H
    have hmK : K.maxVarSucc ≤ base + defs'.length := by
      simp [K, PForm.and, PForm.neg, PForm.maxVarSucc, hms₀, hmH]
    have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 9 := by
      have : K.formSize = s₀.formSize + H.formSize + 5 := by
        simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
      simp [s₀, PForm.formSize] at this; omega
    have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK
    have hK_s₀ := qef_and_left_under hK_ref hmK hms₀ hmH
    have hK_H := qef_and_right_under hK_ref hmK hms₀ hmH
    have hm_iff1 : (vu.iff v₁).maxVarSucc ≤ base + defs'.length := by
      simp [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, hmu, hmv₁]
    have hm_iff0 : (vu.iff v₀).maxVarSucc ≤ base + defs'.length := by
      simp [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, hmu, hmv₀]
    have hK_iff : QEFDerives Φ base defs' avail (K.imp (s₁.imp (vu.iff v₁))) _ :=
      qef_imp_trans hK_H hH_g1 hmK hmH (by
        simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hms₁, hm_iff1⟩)
    cases hσ : irmLookup σ u with
    | none =>
        simp only [instLDPair, hσ] at hs_def hv_def
        have hm_s10 : (s₁.iff s₀).maxVarSucc ≤ base + defs'.length := by
          simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
          dsimp only [s₁, s₀] at hms₁ hms₀ ⊢
          omega
        have hK_sdef := qef_imp_const hs_def hmK hm_s10
        have hK_s0_s1 := qef_iff_mpr_under hK_sdef hmK hms₁ hms₀
        have hK_s1 := qef_mp_under hK_s0_s1 hK_s₀ hmK hms₀ hms₁
        have hK_vu_v1 := qef_mp_under hK_iff hK_s1 hmK hms₁ hm_iff1
        have hm_v10 : (v₁.iff v₀).maxVarSucc ≤ base + defs'.length := by
          simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
          dsimp only [v₁, v₀] at hmv₁ hmv₀ ⊢
          omega
        have hK_vdef := qef_imp_const hv_def hmK hm_v10
        have hK_vu_v0 := qef_iff_trans_under hK_vu_v1 hK_vdef hmK hmu hmv₁ hmv₀
        have hfin := qef_and_imp_to_imp_under hK_vu_v0 hmH hms₀ hm_iff0
        refine hfin.mono (fun _ h => h) ?_
        have h1 : 2 * s₀.formSize + 9 ≤ S := by
          have : 2 * s₀.formSize + 9 ≤ M := by simp [s₀, PForm.formSize, M]
          exact Nat.le_trans this (Nat.le_mul_of_pos_left M sch_pos)
        have h2 : 2 * v₀.formSize + 9 ≤ S := by
          have : 2 * v₀.formSize + 9 ≤ M := by simp [v₀, PForm.formSize, M]
          exact Nat.le_trans this (Nat.le_mul_of_pos_left M sch_pos)
        have ha := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
        have hb := sch_k_le 4 4 (max K.formSize (s₀.formSize + H.formSize + 6) + 1) M
          (by omega) (by simp [s₀, PForm.formSize]; dsimp only [M]; omega)
        have hc := sch_k_le 3 3 (max K.formSize (max H.formSize (polGuardAt P₁ i u).formSize) + 1) M
          (by omega) (by rw [formSize_polGuardAt]; dsimp only [M]; omega)
        have hd := sch_k_le 2 2 (max K.formSize (s₁.iff s₀).formSize + 1) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
        have he := sch_k_le 5 5 (max K.formSize (2 * s₁.formSize + 2 * s₀.formSize + 8) + 1) M
          (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
        have hf := sch_k_le 3 3 (max K.formSize (max s₀.formSize s₁.formSize) + 1) M
          (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
        have hg' := sch_k_le 3 3 (max K.formSize (max s₁.formSize (vu.iff v₁).formSize) + 1) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, vu, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
        have hh := sch_k_le 2 2 (max K.formSize (v₁.iff v₀).formSize + 1) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hi' := sch_k_le 100 100
          (K.formSize + 2 * vu.formSize + 2 * v₁.formSize + 2 * v₀.formSize + 20) M
          (by omega) (by simp [vu, v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hj := sch_k_le 2 2 (H.formSize + s₀.formSize + (vu.iff v₀).formSize + 5) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₀, vu, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hM1 : Φ.qprefix.length * (20 * S) ≤ Φ.qprefix.length * (450 * S) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega))
        have hM2 : 450 * S + Φ.qprefix.length * (450 * S) = (Φ.qprefix.length + 1) * (450 * S) := by ring
        have h2gs : 2 * (gs₁.length * (10 * schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15))) ≤
            Φ.qprefix.length * (20 * S) := by
          calc 2 * (gs₁.length * (10 * schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15)))
              ≤ 2 * (Φ.qprefix.length * (10 * S)) := Nat.mul_le_mul_left 2 hg1_cost
            _ = Φ.qprefix.length * (20 * S) := by ring
        dsimp only [P₁, s₀, v₀, s₁, v₁, vu, polGuardAt, cStep] at *
        omega
    | some pol =>
        dsimp only [instLDPair] at hs_def hv_def
        rw [hσ] at hs_def hv_def
        let dflt := match pol with | .pos => PForm.top | _ => PForm.bot
        have hmd : dflt.maxVarSucc ≤ base + defs'.length := by
          cases pol <;> simp [dflt, PForm.top, PForm.maxVarSucc]
        have hsd : dflt.formSize ≤ 3 := by cases pol <;> simp [dflt, PForm.top, PForm.formSize]
        have hs_def' : QEFDerives Φ base defs' avail (s₁.iff PForm.top) (2 * PForm.top.formSize + 9) := by
          cases pol <;> exact hs_def
        have hv_def' : QEFDerives Φ base defs' avail (v₁.iff (s₀.iteForm v₀ dflt))
            (2 * (s₀.iteForm v₀ dflt).formSize + 9) := by
          cases pol <;> exact hv_def
        have hK_s1 := qef_iff_bool_under true (H := K) hs_def' hmK hms₁
        simp only [↓reduceIte] at hK_s1
        have hK_vu_v1 := qef_mp_under hK_iff hK_s1 hmK hms₁ hm_iff1
        let it := s₀.iteForm v₀ dflt
        have hmit : it.maxVarSucc ≤ base + defs'.length := by
          simp [it, PForm.iteForm, PForm.and, PForm.neg, PForm.maxVarSucc, hms₀, hmv₀, hmd]
        have hsit : it.formSize ≤ 20 := by
          have : it.formSize = 2 * s₀.formSize + v₀.formSize + dflt.formSize + 9 := by
            simp [it, PForm.iteForm, PForm.and, PForm.neg, PForm.formSize]; omega
          simp [s₀, v₀, PForm.formSize] at this; omega
        -- Prove K → (v₁ ↔ v₀)
        let K₁ := v₁.and K
        have hmK₁ : K₁.maxVarSucc ≤ base + defs'.length := by
          simp [K₁, PForm.and, PForm.neg, PForm.maxVarSucc, hmv₁, hmK]
        have hsK₁ : K₁.formSize ≤ Φ.qprefix.length * 18 + 15 := by
          have : K₁.formSize = v₁.formSize + K.formSize + 5 := by
            simp [K₁, PForm.and, PForm.neg, PForm.formSize]; omega
          simp [v₁, PForm.formSize] at this; omega
        have hK₁_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K₁ hmK₁
        have hK₁_v1 := qef_and_left_under hK₁_ref hmK₁ hmv₁ hmK
        have hK₁_K := qef_and_right_under hK₁_ref hmK₁ hmv₁ hmK
        have hK₁_s0 := qef_imp_trans hK₁_K hK_s₀ hmK₁ hmK hms₀
        have hm_hv : (v₁.iff it).maxVarSucc ≤ base + defs'.length := by
          simp [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, hmv₁, hmit]
        have hK₁_vdef := qef_imp_const hv_def' hmK₁ hm_hv
        have hK₁_v1_it := qef_iff_mp_under hK₁_vdef hmK₁ hmv₁ hmit
        have hK₁_it := qef_mp_under hK₁_v1_it hK₁_v1 hmK₁ hmv₁ hmit
        have hK₁_v0 := qef_ite_mp_true hK₁_it hK₁_s0 hmK₁ hms₀ hmv₀ hmd
        have hK_v1_v0 := qef_and_curry_rev hK₁_v0 hmv₁ hmK hmv₀
        let K₂ := v₀.and K
        have hmK₂ : K₂.maxVarSucc ≤ base + defs'.length := by
          simp [K₂, PForm.and, PForm.neg, PForm.maxVarSucc, hmv₀, hmK]
        have hsK₂ : K₂.formSize ≤ Φ.qprefix.length * 18 + 15 := by
          have : K₂.formSize = v₀.formSize + K.formSize + 5 := by
            simp [K₂, PForm.and, PForm.neg, PForm.formSize]; omega
          simp [v₀, PForm.formSize] at this; omega
        have hK₂_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K₂ hmK₂
        have hK₂_v0 := qef_and_left_under hK₂_ref hmK₂ hmv₀ hmK
        have hK₂_K := qef_and_right_under hK₂_ref hmK₂ hmv₀ hmK
        have hK₂_s0 := qef_imp_trans hK₂_K hK_s₀ hmK₂ hmK hms₀
        have hK₂_it := qef_ite_mpr_true hK₂_s0 hK₂_v0 hmK₂ hms₀ hmv₀ hmd
        have hK₂_vdef := qef_imp_const hv_def' hmK₂ hm_hv
        have hK₂_it_v1 := qef_iff_mpr_under hK₂_vdef hmK₂ hmv₁ hmit
        have hK₂_v1 := qef_mp_under hK₂_it_v1 hK₂_it hmK₂ hmit hmv₁
        have hK_v0_v1 := qef_and_curry_rev hK₂_v1 hmv₀ hmK hmv₁
        have hK_v1_iff_v0 := qef_iff_intro_under hK_v1_v0 hK_v0_v1 hmK hmv₁ hmv₀
        have hK_vu_v0 := qef_iff_trans_under hK_vu_v1 hK_v1_iff_v0 hmK hmu hmv₁ hmv₀
        have hfin := qef_and_imp_to_imp_under hK_vu_v0 hmH hms₀ hm_iff0
        refine hfin.mono (fun _ h => h) ?_
        have h_top_sz : 2 * PForm.top.formSize + 9 ≤ S := by
          have : 2 * PForm.top.formSize + 9 ≤ M := by simp [PForm.top, PForm.formSize, M]
          exact Nat.le_trans this (Nat.le_mul_of_pos_left M sch_pos)
        have h_it_sz : 2 * it.formSize + 9 ≤ S := by
          have : 2 * it.formSize + 9 ≤ M := by dsimp only [M]; omega
          exact Nat.le_trans this (Nat.le_mul_of_pos_left M sch_pos)
        have ha := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
        have hb := sch_mul_le (a := K₁.formSize + 1) (b := M) (by dsimp only [M]; omega)
        have hc := sch_mul_le (a := K₂.formSize + 1) (b := M) (by dsimp only [M]; omega)
        have hK_s0_c := sch_k_le 4 4 (max K.formSize (s₀.formSize + H.formSize + 6) + 1) M
          (by omega) (by simp [s₀, PForm.formSize]; dsimp only [M]; omega)
        have hK_H_c := sch_k_le 3 3 (max K.formSize (max H.formSize (polGuardAt P₁ i u).formSize) + 1) M
          (by omega) (by rw [formSize_polGuardAt]; dsimp only [M]; omega)
        have hK_s1_c := sch_k_le 16 16 (K.formSize + 2 * s₁.formSize + 25) M
          (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
        have hK_vu_c := sch_k_le 3 3 (max K.formSize (max s₁.formSize (vu.iff v₁).formSize) + 1) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, vu, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk1a := sch_k_le 4 4 (max K₁.formSize (v₁.formSize + K.formSize + 6) + 1) M
          (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk1b := sch_k_le 3 3 (max K₁.formSize (max K.formSize s₀.formSize) + 1) M
          (by omega) (by simp [s₀, PForm.formSize]; dsimp only [M]; omega)
        have hk1c := sch_k_le 2 2 (max K₁.formSize (v₁.iff it).formSize + 1) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk1d := sch_k_le 5 5 (max K₁.formSize (2 * v₁.formSize + 2 * it.formSize + 8) + 1) M
          (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk1e := sch_k_le 3 3 (max K₁.formSize (max v₁.formSize it.formSize) + 1) M
          (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk1f := sch_k_le 12 12 (max K₁.formSize (2 * s₀.formSize + v₀.formSize + dflt.formSize + 15) + 1) M
          (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hk1g := sch_k_le 2 2 (max v₁.formSize (max K.formSize v₀.formSize) + 1) M
          (by omega) (by simp [v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hk2a := sch_k_le 4 4 (max K₂.formSize (v₀.formSize + K.formSize + 6) + 1) M
          (by omega) (by simp [v₀, PForm.formSize]; dsimp only [M]; omega)
        have hk2b := sch_k_le 3 3 (max K₂.formSize (max K.formSize s₀.formSize) + 1) M
          (by omega) (by simp [s₀, PForm.formSize]; dsimp only [M]; omega)
        have hk2c := sch_k_le 24 24 (max K₂.formSize (2 * s₀.formSize + v₀.formSize + dflt.formSize + 15) + 1) M
          (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hk2d := sch_k_le 2 2 (max K₂.formSize (v₁.iff it).formSize + 1) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk2e := sch_k_le 5 5 (max K₂.formSize (2 * v₁.formSize + 2 * it.formSize + 8) + 1) M
          (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk2f := sch_k_le 3 3 (max K₂.formSize (max it.formSize v₁.formSize) + 1) M
          (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
        have hk2g := sch_k_le 2 2 (max v₀.formSize (max K.formSize v₁.formSize) + 1) M
          (by omega) (by simp [v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hi1 := sch_k_le 3 3 (max K.formSize (max (v₁.imp v₀).formSize (v₀.imp v₁).formSize) + 1) M
          (by omega) (by simp [v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
        have htr := sch_k_le 100 100
          (K.formSize + 2 * vu.formSize + 2 * v₁.formSize + 2 * v₀.formSize + 20) M
          (by omega) (by simp [vu, v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hcu := sch_k_le 2 2 (H.formSize + s₀.formSize + (vu.iff v₀).formSize + 5) M
          (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₀, vu, v₀, PForm.formSize]; dsimp only [M]; omega)
        have hM1 : Φ.qprefix.length * (20 * S) ≤ Φ.qprefix.length * (450 * S) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega))
        have hM2 : 450 * S + Φ.qprefix.length * (450 * S) = (Φ.qprefix.length + 1) * (450 * S) := by ring
        have h2gs : 2 * (gs₁.length * (10 * schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15))) ≤
            Φ.qprefix.length * (20 * S) := by
          calc 2 * (gs₁.length * (10 * schemaMaxTree * (gs₁.length * (13 + 5) + 13 + 15)))
              ≤ 2 * (Φ.qprefix.length * (10 * S)) := Nat.mul_le_mul_left 2 hg1_cost
            _ = Φ.qprefix.length * (20 * S) := by ring
        dsimp only [P₁, s₀, v₀, s₁, v₁, vu, it, dflt, polGuardAt, cStep] at *
        omega
  have hwrap := qef_wrapAnd_intro H hmH gs₀ hm_gs₀ hk_gs₀ hstep
  refine hwrap.mono (fun _ h => h) ?_
  have hgs₀_len : gs₀.length ≤ Φ.qprefix.length := by
    dsimp only [gs₀, polGuards]; rw [List.length_map, List.length_zipIdx]
    exact univVarsAsc_length_le Φ
  have htail : 4 * schemaMaxTree * (H.formSize + gs₀.length * (13 + 5) + 13 + 10) ≤ 4 * S := by
    calc 4 * schemaMaxTree * (H.formSize + gs₀.length * (13 + 5) + 13 + 10)
        = 4 * (schemaMaxTree * (H.formSize + gs₀.length * (13 + 5) + 13 + 10)) := by ring
      _ ≤ 4 * (schemaMaxTree * M) := Nat.mul_le_mul_left 4 (sch_mul_le (by dsimp only [M]; omega))
      _ = 4 * S := rfl
  have hsum : cStep + 4 * schemaMaxTree * (H.formSize + gs₀.length * (13 + 5) + 13 + 10) ≤
      (Φ.qprefix.length + 1) * (500 * S) := by
    have h4 : 4 * S ≤ (Φ.qprefix.length + 1) * (4 * S) := by
      calc 4 * S = 1 * (4 * S) := by ring
        _ ≤ (Φ.qprefix.length + 1) * (4 * S) := Nat.mul_le_mul_right _ (by omega)
    have h454 : (Φ.qprefix.length + 1) * (450 * S) + (Φ.qprefix.length + 1) * (4 * S) =
        (Φ.qprefix.length + 1) * (454 * S) := by ring
    have h500 : (Φ.qprefix.length + 1) * (454 * S) ≤ (Φ.qprefix.length + 1) * (500 * S) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega))
    dsimp only [cStep]; omega
  have hres := Nat.mul_le_mul (Nat.succ_le_succ hgs₀_len) hsum
  dsimp only [S, M] at hres
  calc (gs₀.length + 1) * (cStep + 4 * schemaMaxTree * (H.formSize + gs₀.length * (13 + 5) + 13 + 10))
      ≤ (Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) * (500 * (schemaMaxTree * (Φ.qprefix.length * 36 + 60)))) :=
        hres
    _ = (Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) * (500 * schemaMaxTree * (Φ.qprefix.length * 36 + 60))) := by
        ring

private theorem irmLookup_irmCanonAnnot_lt {Φ : PCNF} {x u : Nat} (τ : List (Nat × LDPol))
    (hu : quantOf Φ.qprefix u = some .univ) (hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix x) :
    irmLookup (irmCanonAnnot Φ.qprefix x τ) u = irmLookup τ u := by
  rw [irmLookup_irmCanonAnnot Φ.qprefix Φ.wf_prefix x u τ]
  simp [isUnivVar, hu, hlt]

private theorem qef_instLD_annoVar_imp {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀) (σ τ : List (Nat × LDPol))
    {u i : Nat} (hi : i < (univVarsAsc Φ).length)
    (hueq : let us := univVarsAsc Φ; us[i]'hi = u) :
    let defs' := defs ++ instLDPolicyDefs Φ P₀ σ
    let P₁ := instLDPolicy Φ (base + defs.length)
    let H := polConj Φ P₁
    QEFDerives Φ base defs' avail
      (H.imp ((annoVarPForm (P₀.setAt i) (P₀.valAt i) (irmLookup τ u)).imp
        (annoVarPForm (P₁.setAt i) (P₁.valAt i) (irmLookup (τ ++ σ) u))))
      (220 * (schemaMaxTree * (Φ.qprefix.length * 18 + 60))) := by
  intro defs' P₁ H
  have hnew := pefExtValid_instLDPolicyDefs hp₀ σ
  have hvalid' := pefExtValid_append base defs _ hvalid hnew
  have hp₁ := policyValid_instLDPolicy hvalid hp₀ σ
  have hp₀' := hp₀.append_right hvalid hvalid'
  have hmH : H.maxVarSucc ≤ base + defs'.length := maxVarSucc_polConj_le hge hp₁
  have hsH : H.formSize ≤ Φ.qprefix.length * 18 + 3 :=
    Nat.le_trans (formSize_polConj_le Φ P₁) (by have := univVarsAsc_length_le Φ; omega)
  let s₀ := PForm.var (P₀.setAt i)
  let v₀ := PForm.var (P₀.valAt i)
  let s₁ := PForm.var (P₁.setAt i)
  let v₁ := PForm.var (P₁.valAt i)
  have hms₀ : s₀.maxVarSucc ≤ base + defs'.length := by simp [s₀, PForm.maxVarSucc]; exact hp₀'.setVars_lt i hi
  have hmv₀ : v₀.maxVarSucc ≤ base + defs'.length := by simp [v₀, PForm.maxVarSucc]; exact hp₀'.valVars_lt i hi
  have hms₁ : s₁.maxVarSucc ≤ base + defs'.length := by simp [s₁, PForm.maxVarSucc]; exact hp₁.setVars_lt i hi
  have hmv₁ : v₁.maxVarSucc ≤ base + defs'.length := by simp [v₁, PForm.maxVarSucc]; exact hp₁.valVars_lt i hi
  obtain ⟨hs_def, hv_def⟩ := qef_instLD_pair_defs (avail := avail) hvalid hp₀ σ hi
  rw [hueq] at hs_def hv_def
  let M := Φ.qprefix.length * 18 + 60
  let S := schemaMaxTree * M
  have hpos := sch_pos
  have h_s10_sz : 2 * s₀.formSize + 9 ≤ S := by
    have : 2 * s₀.formSize + 9 ≤ M := by simp [s₀, PForm.formSize, M]
    exact Nat.le_trans this (Nat.le_mul_of_pos_left M hpos)
  have h_v10_sz : 2 * v₀.formSize + 9 ≤ S := by
    have : 2 * v₀.formSize + 9 ≤ M := by simp [v₀, PForm.formSize, M]
    exact Nat.le_trans this (Nat.le_mul_of_pos_left M hpos)
  have h_top_sz : 2 * PForm.top.formSize + 9 ≤ S := by
    have : 2 * PForm.top.formSize + 9 ≤ M := by simp [PForm.top, PForm.formSize, M]
    exact Nat.le_trans this (Nat.le_mul_of_pos_left M hpos)
  rw [irmLookup_append]
  cases hσ : irmLookup σ u with
  | none =>
      simp only [instLDPair, hσ] at hs_def hv_def
      have hm_s10 : (s₁.iff s₀).maxVarSucc ≤ base + defs'.length := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
        dsimp only [s₁, s₀] at hms₁ hms₀ ⊢; omega
      have hm_v10 : (v₁.iff v₀).maxVarSucc ≤ base + defs'.length := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
        dsimp only [v₁, v₀] at hmv₁ hmv₀ ⊢; omega
      have hH_sdef := qef_imp_const hs_def hmH hm_s10
      have hH_vdef := qef_imp_const hv_def hmH hm_v10
      have hH_s01 := qef_iff_mpr_under hH_sdef hmH hms₁ hms₀
      have hH_s10 := qef_iff_mp_under hH_sdef hmH hms₁ hms₀
      have hH_v01 := qef_iff_mpr_under hH_vdef hmH hmv₁ hmv₀
      have hH_v10 := qef_iff_mp_under hH_vdef hmH hmv₁ hmv₀
      cases hτ : irmLookup τ u with
      | none =>
          simp only [annoVarPForm]
          have hfin := qef_imp_contrapose_under hH_s10 hmH hms₁ hms₀
          refine hfin.mono (fun _ h => h) ?_
          have ha := sch_k_le 2 2 (max H.formSize (s₁.iff s₀).formSize + 1) M
            (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
          have hb := sch_k_le 5 5 (max H.formSize (2 * s₁.formSize + 2 * s₀.formSize + 8) + 1) M
            (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
          have hc := sch_k_le 56 56 (H.formSize + s₁.formSize + s₀.formSize + 20) M
            (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
          dsimp only [P₁, s₀, v₀, s₁, v₁, S, M] at *
          omega
      | some a =>
          cases a with
          | star =>
              simp only [annoVarPForm]
              refine hH_s01.mono (fun _ h => h) ?_
              have ha := sch_k_le 2 2 (max H.formSize (s₁.iff s₀).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
              have hb := sch_k_le 5 5 (max H.formSize (2 * s₁.formSize + 2 * s₀.formSize + 8) + 1) M
                (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, s₀, v₀, s₁, v₁, S, M] at *
              omega
          | pos =>
              simp only [annoVarPForm]
              let A := s₀.and v₀
              have hmA : A.maxVarSucc ≤ base + defs'.length := by
                simp only [A, PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₀, Nat.max_le.mpr ⟨hmv₀, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              let K := A.and H
              have hmK : K.maxVarSucc ≤ base + defs'.length := by
                simp only [K, PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK
              have hK_A := qef_and_left_under hK_ref hmK hmA hmH
              have hK_H := qef_and_right_under hK_ref hmK hmA hmH
              have hK_s0 := qef_and_left_under hK_A hmK hms₀ hmv₀
              have hK_v0 := qef_and_right_under hK_A hmK hms₀ hmv₀
              have hK_s01 := qef_imp_trans hK_H hH_s01 hmK hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hms₀, hms₁⟩)
              have hK_v01 := qef_imp_trans hK_H hH_v01 hmK hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmv₀, hmv₁⟩)
              have hK_s1 := qef_mp_under hK_s01 hK_s0 hmK hms₀ hms₁
              have hK_v1 := qef_mp_under hK_v01 hK_v0 hmK hmv₀ hmv₁
              have hK_pair := qef_and_intro_under hK_s1 hK_v1 hmK hms₁ hmv₁
              have hfin := qef_and_curry_rev hK_pair hmA hmH (by
                simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₁, Nat.max_le.mpr ⟨hmv₁, Nat.zero_le _⟩⟩, Nat.zero_le _⟩)
              refine hfin.mono (fun _ h => h) ?_
              have hsA : A.formSize = 7 := by simp [A, PForm.and, PForm.neg, s₀, v₀, PForm.formSize]
              have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 15 := by
                have : K.formSize = A.formSize + H.formSize + 5 := by
                  simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
                omega
              have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h2 := sch_k_le 4 4 (max K.formSize (s₀.formSize + v₀.formSize + 6) + 1) M
                (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h3 := sch_k_le 2 2 (max H.formSize (s₁.iff s₀).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
              have h4 := sch_k_le 5 5 (max H.formSize (2 * s₁.formSize + 2 * s₀.formSize + 8) + 1) M
                (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
              have h5 := sch_k_le 3 3 (max K.formSize (max H.formSize (s₀.imp s₁).formSize) + 1) M
                (by omega) (by simp [s₀, s₁, PForm.formSize]; dsimp only [M]; omega)
              have h6 := sch_k_le 3 3 (max K.formSize (max s₀.formSize s₁.formSize) + 1) M
                (by omega) (by simp [s₀, s₁, PForm.formSize]; dsimp only [M]; omega)
              have h7 := sch_k_le 2 2 (max H.formSize (v₁.iff v₀).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h8 := sch_k_le 5 5 (max H.formSize (2 * v₁.formSize + 2 * v₀.formSize + 8) + 1) M
                (by omega) (by simp [v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h9 := sch_k_le 3 3 (max K.formSize (max H.formSize (v₀.imp v₁).formSize) + 1) M
                (by omega) (by simp [v₀, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h10 := sch_k_le 3 3 (max K.formSize (max v₀.formSize v₁.formSize) + 1) M
                (by omega) (by simp [v₀, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h11 := sch_k_le 3 3 (max K.formSize (max s₁.formSize v₁.formSize) + 1) M
                (by omega) (by simp [s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h12 := sch_k_le 2 2 (max A.formSize (max H.formSize (s₁.and v₁).formSize) + 1) M
                (by omega) (by simp [PForm.and, PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, K, s₀, v₀, s₁, v₁, S, M] at *
              omega
          | neg =>
              simp only [annoVarPForm]
              let A := s₀.and v₀.neg
              have hmv₀n : v₀.neg.maxVarSucc ≤ base + defs'.length := by simp [PForm.neg, PForm.maxVarSucc, hmv₀]
              have hmv₁n : v₁.neg.maxVarSucc ≤ base + defs'.length := by simp [PForm.neg, PForm.maxVarSucc, hmv₁]
              have hmA : A.maxVarSucc ≤ base + defs'.length := by
                simp only [A, PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₀, Nat.max_le.mpr ⟨hmv₀n, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              let K := A.and H
              have hmK : K.maxVarSucc ≤ base + defs'.length := by
                simp only [K, PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK
              have hK_A := qef_and_left_under hK_ref hmK hmA hmH
              have hK_H := qef_and_right_under hK_ref hmK hmA hmH
              have hK_s0 := qef_and_left_under hK_A hmK hms₀ hmv₀n
              have hK_v0n := qef_and_right_under hK_A hmK hms₀ hmv₀n
              have hK_s01 := qef_imp_trans hK_H hH_s01 hmK hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hms₀, hms₁⟩)
              have hK_s1 := qef_mp_under hK_s01 hK_s0 hmK hms₀ hms₁
              have hH_v0n1 := qef_imp_contrapose_under hH_v10 hmH hmv₁ hmv₀
              have hK_v0n1 := qef_imp_trans hK_H hH_v0n1 hmK hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmv₀n, hmv₁n⟩)
              have hK_v1n := qef_mp_under hK_v0n1 hK_v0n hmK hmv₀n hmv₁n
              have hK_pair := qef_and_intro_under hK_s1 hK_v1n hmK hms₁ hmv₁n
              have hfin := qef_and_curry_rev hK_pair hmA hmH (by
                simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₁, Nat.max_le.mpr ⟨hmv₁n, Nat.zero_le _⟩⟩, Nat.zero_le _⟩)
              refine hfin.mono (fun _ h => h) ?_
              have hsA : A.formSize = 9 := by simp [A, PForm.and, PForm.neg, s₀, v₀, PForm.formSize]
              have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 17 := by
                have : K.formSize = A.formSize + H.formSize + 5 := by
                  simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
                omega
              have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h2 := sch_k_le 4 4 (max K.formSize (s₀.formSize + v₀.neg.formSize + 6) + 1) M
                (by omega) (by simp [PForm.neg, s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h3 := sch_k_le 2 2 (max H.formSize (s₁.iff s₀).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
              have h4 := sch_k_le 5 5 (max H.formSize (2 * s₁.formSize + 2 * s₀.formSize + 8) + 1) M
                (by omega) (by simp [s₁, s₀, PForm.formSize]; dsimp only [M]; omega)
              have h5 := sch_k_le 3 3 (max K.formSize (max H.formSize (s₀.imp s₁).formSize) + 1) M
                (by omega) (by simp [s₀, s₁, PForm.formSize]; dsimp only [M]; omega)
              have h6 := sch_k_le 3 3 (max K.formSize (max s₀.formSize s₁.formSize) + 1) M
                (by omega) (by simp [s₀, s₁, PForm.formSize]; dsimp only [M]; omega)
              have h7 := sch_k_le 2 2 (max H.formSize (v₁.iff v₀).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h8 := sch_k_le 5 5 (max H.formSize (2 * v₁.formSize + 2 * v₀.formSize + 8) + 1) M
                (by omega) (by simp [v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h9 := sch_k_le 56 56 (H.formSize + v₁.formSize + v₀.formSize + 20) M
                (by omega) (by simp [v₁, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h10 := sch_k_le 3 3 (max K.formSize (max H.formSize (v₀.neg.imp v₁.neg).formSize) + 1) M
                (by omega) (by simp [PForm.neg, v₀, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h11 := sch_k_le 3 3 (max K.formSize (max v₀.neg.formSize v₁.neg.formSize) + 1) M
                (by omega) (by simp [PForm.neg, v₀, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h12 := sch_k_le 3 3 (max K.formSize (max s₁.formSize v₁.neg.formSize) + 1) M
                (by omega) (by simp [PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h13 := sch_k_le 2 2 (max A.formSize (max H.formSize (s₁.and v₁.neg).formSize) + 1) M
                (by omega) (by simp [PForm.and, PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, K, s₀, v₀, s₁, v₁, S, M] at *
              omega
  | some pol =>
      dsimp only [instLDPair] at hs_def hv_def
      rw [hσ] at hs_def hv_def
      let dflt := match pol with | .pos => PForm.top | _ => PForm.bot
      have hmd : dflt.maxVarSucc ≤ base + defs'.length := by
        cases pol <;> simp [dflt, PForm.top, PForm.maxVarSucc]
      have hsd : dflt.formSize ≤ 3 := by cases pol <;> simp [dflt, PForm.top, PForm.formSize]
      let it := s₀.iteForm v₀ dflt
      have hmit : it.maxVarSucc ≤ base + defs'.length := by
        simp [it, PForm.iteForm, PForm.and, PForm.neg, PForm.maxVarSucc, hms₀, hmv₀, hmd]
      have hsit : it.formSize ≤ 20 := by
        have : it.formSize = 2 * s₀.formSize + v₀.formSize + dflt.formSize + 9 := by
          simp [it, PForm.iteForm, PForm.and, PForm.neg, PForm.formSize]; omega
        simp [s₀, v₀, PForm.formSize] at this; omega
      have h_it_sz : 2 * it.formSize + 9 ≤ S := by
        have : 2 * it.formSize + 9 ≤ M := by dsimp only [M]; omega
        exact Nat.le_trans this (Nat.le_mul_of_pos_left M hpos)
      have hs_def' : QEFDerives Φ base defs' avail (s₁.iff PForm.top) (2 * PForm.top.formSize + 9) := by
        cases pol <;> exact hs_def
      have hv_def' : QEFDerives Φ base defs' avail (v₁.iff it) (2 * it.formSize + 9) := by
        cases pol <;> exact hv_def
      have hH_s1 := qef_iff_bool_under true (H := H) hs_def' hmH hms₁
      simp only [↓reduceIte] at hH_s1
      have hm_hv : (v₁.iff it).maxVarSucc ≤ base + defs'.length := by
        simp [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, hmv₁, hmit]
      have hH_vdef := qef_imp_const hv_def' hmH hm_hv
      have hH_v1_it := qef_iff_mp_under hH_vdef hmH hmv₁ hmit
      have hH_it_v1 := qef_iff_mpr_under hH_vdef hmH hmv₁ hmit
      have hm_ann0 : ∀ q : Option LDPol, (annoVarPForm (P₀.setAt i) (P₀.valAt i) q).maxVarSucc ≤
          base + defs'.length := fun q => maxVarSucc_annoVarPForm_le (hp₀'.setVars_lt i hi) (hp₀'.valVars_lt i hi)
      cases hτ : irmLookup τ u with
      | some a =>
          cases a with
          | star =>
              simp only [annoVarPForm]
              have hfin := qef_imp_const_under hH_s1 hmH hms₀ hms₁
              refine hfin.mono (fun _ h => h) ?_
              have ha := sch_k_le 16 16 (H.formSize + 2 * s₁.formSize + 25) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have hb := sch_k_le 12 12 (H.formSize + s₀.formSize + s₁.formSize + 15) M
                (by omega) (by simp [s₀, s₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, s₀, s₁, S, M] at *
              omega
          | pos =>
              simp only [annoVarPForm]
              let A := s₀.and v₀
              have hmA : A.maxVarSucc ≤ base + defs'.length := hm_ann0 (some .pos)
              let K := A.and H
              have hmK : K.maxVarSucc ≤ base + defs'.length := by
                simp only [K, PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK
              have hK_A := qef_and_left_under hK_ref hmK hmA hmH
              have hK_H := qef_and_right_under hK_ref hmK hmA hmH
              have hK_s0 := qef_and_left_under hK_A hmK hms₀ hmv₀
              have hK_v0 := qef_and_right_under hK_A hmK hms₀ hmv₀
              have hK_s1 := qef_imp_trans hK_H hH_s1 hmK hmH hms₁
              have hK_it := qef_ite_mpr_true hK_s0 hK_v0 hmK hms₀ hmv₀ hmd
              have hK_it_v1 := qef_imp_trans hK_H hH_it_v1 hmK hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmit, hmv₁⟩)
              have hK_v1 := qef_mp_under hK_it_v1 hK_it hmK hmit hmv₁
              have hK_pair := qef_and_intro_under hK_s1 hK_v1 hmK hms₁ hmv₁
              have hfin := qef_and_curry_rev hK_pair hmA hmH (by
                simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₁, Nat.max_le.mpr ⟨hmv₁, Nat.zero_le _⟩⟩, Nat.zero_le _⟩)
              refine hfin.mono (fun _ h => h) ?_
              have hsA : A.formSize = 7 := by simp [A, PForm.and, PForm.neg, s₀, v₀, PForm.formSize]
              have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 15 := by
                have : K.formSize = A.formSize + H.formSize + 5 := by
                  simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
                omega
              have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h2 := sch_k_le 4 4 (max K.formSize (s₀.formSize + v₀.formSize + 6) + 1) M
                (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h3 := sch_k_le 16 16 (H.formSize + 2 * s₁.formSize + 25) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h4 := sch_k_le 3 3 (max K.formSize (max H.formSize s₁.formSize) + 1) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h5 := sch_k_le 24 24 (max K.formSize (2 * s₀.formSize + v₀.formSize + dflt.formSize + 15) + 1) M
                (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h6 := sch_k_le 2 2 (max H.formSize (v₁.iff it).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h7 := sch_k_le 5 5 (max H.formSize (2 * v₁.formSize + 2 * it.formSize + 8) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h8 := sch_k_le 3 3 (max K.formSize (max H.formSize (it.imp v₁).formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h9 := sch_k_le 3 3 (max K.formSize (max it.formSize v₁.formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h10 := sch_k_le 3 3 (max K.formSize (max s₁.formSize v₁.formSize) + 1) M
                (by omega) (by simp [s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h11 := sch_k_le 2 2 (max A.formSize (max H.formSize (s₁.and v₁).formSize) + 1) M
                (by omega) (by simp [PForm.and, PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, K, s₀, v₀, s₁, v₁, it, dflt, S, M] at *
              omega
          | neg =>
              simp only [annoVarPForm]
              let A := s₀.and v₀.neg
              have hmv₀n : v₀.neg.maxVarSucc ≤ base + defs'.length := by simp [PForm.neg, PForm.maxVarSucc, hmv₀]
              have hmv₁n : v₁.neg.maxVarSucc ≤ base + defs'.length := by simp [PForm.neg, PForm.maxVarSucc, hmv₁]
              have hmA : A.maxVarSucc ≤ base + defs'.length := hm_ann0 (some .neg)
              let K := A.and H
              have hmK : K.maxVarSucc ≤ base + defs'.length := by
                simp only [K, PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK
              have hK_A := qef_and_left_under hK_ref hmK hmA hmH
              have hK_H := qef_and_right_under hK_ref hmK hmA hmH
              have hK_s0 := qef_and_left_under hK_A hmK hms₀ hmv₀n
              have hK_v0n := qef_and_right_under hK_A hmK hms₀ hmv₀n
              have hK_s1 := qef_imp_trans hK_H hH_s1 hmK hmH hms₁
              let K' := v₁.and K
              have hmK' : K'.maxVarSucc ≤ base + defs'.length := by
                simp only [K', PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmv₁, Nat.max_le.mpr ⟨hmK, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              have hK'_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K' hmK'
              have hK'_v1 := qef_and_left_under hK'_ref hmK' hmv₁ hmK
              have hK'_K := qef_and_right_under hK'_ref hmK' hmv₁ hmK
              have hK'_s0 := qef_imp_trans hK'_K hK_s0 hmK' hmK hms₀
              have hK'_v0n := qef_imp_trans hK'_K hK_v0n hmK' hmK hmv₀n
              have hK'_H := qef_imp_trans hK'_K hK_H hmK' hmK hmH
              have hK'_v1_it := qef_imp_trans hK'_H hH_v1_it hmK' hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmv₁, hmit⟩)
              have hK'_it := qef_mp_under hK'_v1_it hK'_v1 hmK' hmv₁ hmit
              have hK'_v0 := qef_ite_mp_true hK'_it hK'_s0 hmK' hms₀ hmv₀ hmd
              have hK'_bot := qef_ex_falso_under hK'_v0 hK'_v0n hmK' hmv₀ (B := PForm.bot) (by
                simp [PForm.maxVarSucc])
              have hK_v1n : QEFDerives Φ base defs' avail (K.imp v₁.neg) _ :=
                qef_and_curry_rev hK'_bot hmv₁ hmK (by simp [PForm.maxVarSucc])
              have hK_pair := qef_and_intro_under hK_s1 hK_v1n hmK hms₁ hmv₁n
              have hfin := qef_and_curry_rev hK_pair hmA hmH (by
                simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₁, Nat.max_le.mpr ⟨hmv₁n, Nat.zero_le _⟩⟩, Nat.zero_le _⟩)
              refine hfin.mono (fun _ h => h) ?_
              have hsA : A.formSize = 9 := by simp [A, PForm.and, PForm.neg, s₀, v₀, PForm.formSize]
              have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 17 := by
                have : K.formSize = A.formSize + H.formSize + 5 := by
                  simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
                omega
              have hsK' : K'.formSize ≤ Φ.qprefix.length * 18 + 23 := by
                have : K'.formSize = v₁.formSize + K.formSize + 5 := by
                  simp [K', PForm.and, PForm.neg, PForm.formSize]; omega
                simp [v₁, PForm.formSize] at this; omega
              have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h0' := sch_mul_le (a := K'.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h2 := sch_k_le 4 4 (max K.formSize (s₀.formSize + v₀.neg.formSize + 6) + 1) M
                (by omega) (by simp [PForm.neg, s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h3 := sch_k_le 16 16 (H.formSize + 2 * s₁.formSize + 25) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h4 := sch_k_le 3 3 (max K.formSize (max H.formSize s₁.formSize) + 1) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h5 := sch_k_le 4 4 (max K'.formSize (v₁.formSize + K.formSize + 6) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h6 := sch_k_le 3 3 (max K'.formSize (max K.formSize s₀.formSize) + 1) M
                (by omega) (by simp [s₀, PForm.formSize]; dsimp only [M]; omega)
              have h7 := sch_k_le 3 3 (max K'.formSize (max K.formSize v₀.neg.formSize) + 1) M
                (by omega) (by simp [PForm.neg, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h8 := sch_k_le 3 3 (max K'.formSize (max K.formSize H.formSize) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h9 := sch_k_le 2 2 (max H.formSize (v₁.iff it).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h10 := sch_k_le 5 5 (max H.formSize (2 * v₁.formSize + 2 * it.formSize + 8) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h11 := sch_k_le 3 3 (max K'.formSize (max H.formSize (v₁.imp it).formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h12 := sch_k_le 3 3 (max K'.formSize (max v₁.formSize it.formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h13 := sch_k_le 12 12 (max K'.formSize (2 * s₀.formSize + v₀.formSize + dflt.formSize + 15) + 1) M
                (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h14 := sch_k_le 16 16 (max K'.formSize (v₀.formSize + PForm.bot.formSize + 6) + 1) M
                (by omega) (by simp [v₀, PForm.formSize]; dsimp only [M]; omega)
              have h15 := sch_k_le 2 2 (max v₁.formSize (max K.formSize PForm.bot.formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h16 := sch_k_le 3 3 (max K.formSize (max s₁.formSize v₁.neg.formSize) + 1) M
                (by omega) (by simp [PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h17 := sch_k_le 2 2 (max A.formSize (max H.formSize (s₁.and v₁.neg).formSize) + 1) M
                (by omega) (by simp [PForm.and, PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, K, K', s₀, v₀, s₁, v₁, it, dflt, S, M] at *
              omega
      | none =>
          simp only [annoVarPForm]
          let A := s₀.neg
          have hmA : A.maxVarSucc ≤ base + defs'.length := hm_ann0 none
          let K := A.and H
          have hmK : K.maxVarSucc ≤ base + defs'.length := by
            simp only [K, PForm.and, PForm.neg, PForm.maxVarSucc]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmA, Nat.max_le.mpr ⟨hmH, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
          have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK
          have hK_s0n := qef_and_left_under hK_ref hmK hmA hmH
          have hK_H := qef_and_right_under hK_ref hmK hmA hmH
          have hK_s1 := qef_imp_trans hK_H hH_s1 hmK hmH hms₁
          cases pol with
          | star =>
              have hfin := qef_imp_const_under hH_s1 hmH hmA hms₁
              refine hfin.mono (fun _ h => h) ?_
              have ha := sch_k_le 16 16 (H.formSize + 2 * s₁.formSize + 25) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have hb := sch_k_le 12 12 (H.formSize + A.formSize + s₁.formSize + 15) M
                (by omega) (by simp [A, PForm.neg, s₀, s₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, s₀, s₁, S, M] at *
              omega
          | pos =>
              have hd_eq : dflt = PForm.top := rfl
              have hK_top := qef_imp_const (qef_top (Φ := Φ) (base := base) (defs := defs') (avail := avail))
                hmK (by simp [PForm.top, PForm.maxVarSucc])
              have hK_it := qef_ite_mpr_false hK_s0n (hd_eq ▸ hK_top) hmK hms₀ hmv₀ hmd
              have hK_it_v1 := qef_imp_trans hK_H hH_it_v1 hmK hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmit, hmv₁⟩)
              have hK_v1 := qef_mp_under hK_it_v1 hK_it hmK hmit hmv₁
              have hK_pair := qef_and_intro_under hK_s1 hK_v1 hmK hms₁ hmv₁
              have hfin := qef_and_curry_rev hK_pair hmA hmH (by
                simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₁, Nat.max_le.mpr ⟨hmv₁, Nat.zero_le _⟩⟩, Nat.zero_le _⟩)
              refine hfin.mono (fun _ h => h) ?_
              have hsA : A.formSize = 3 := by simp [A, PForm.neg, s₀, PForm.formSize]
              have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 11 := by
                have : K.formSize = A.formSize + H.formSize + 5 := by
                  simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
                omega
              have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h2 := sch_k_le 16 16 (H.formSize + 2 * s₁.formSize + 25) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h3 := sch_k_le 3 3 (max K.formSize (max H.formSize s₁.formSize) + 1) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h4 := sch_mul_le (a := 1) (b := M) (by dsimp only [M]; omega)
              have h5 := sch_k_le 2 2 (max K.formSize PForm.top.formSize + 1) M
                (by omega) (by simp [PForm.top, PForm.formSize]; dsimp only [M]; omega)
              have h6 := sch_k_le 24 24 (max K.formSize (2 * s₀.formSize + v₀.formSize + dflt.formSize + 15) + 1) M
                (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h7 := sch_k_le 2 2 (max H.formSize (v₁.iff it).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h8 := sch_k_le 5 5 (max H.formSize (2 * v₁.formSize + 2 * it.formSize + 8) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h9 := sch_k_le 3 3 (max K.formSize (max H.formSize (it.imp v₁).formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h10 := sch_k_le 3 3 (max K.formSize (max it.formSize v₁.formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h11 := sch_k_le 3 3 (max K.formSize (max s₁.formSize v₁.formSize) + 1) M
                (by omega) (by simp [s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h12 := sch_k_le 2 2 (max A.formSize (max H.formSize (s₁.and v₁).formSize) + 1) M
                (by omega) (by simp [PForm.and, PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, K, s₀, v₀, s₁, v₁, it, dflt, S, M] at *
              omega
          | neg =>
              have hd_eq : dflt = PForm.bot := rfl
              have hmv₁n : v₁.neg.maxVarSucc ≤ base + defs'.length := by simp [PForm.neg, PForm.maxVarSucc, hmv₁]
              let K' := v₁.and K
              have hmK' : K'.maxVarSucc ≤ base + defs'.length := by
                simp only [K', PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hmv₁, Nat.max_le.mpr ⟨hmK, Nat.zero_le _⟩⟩, Nat.zero_le _⟩
              have hK'_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K' hmK'
              have hK'_v1 := qef_and_left_under hK'_ref hmK' hmv₁ hmK
              have hK'_K := qef_and_right_under hK'_ref hmK' hmv₁ hmK
              have hK'_s0n := qef_imp_trans hK'_K hK_s0n hmK' hmK hmA
              have hK'_H := qef_imp_trans hK'_K hK_H hmK' hmK hmH
              have hK'_v1_it := qef_imp_trans hK'_H hH_v1_it hmK' hmH (by
                simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmv₁, hmit⟩)
              have hK'_it := qef_mp_under hK'_v1_it hK'_v1 hmK' hmv₁ hmit
              have hK'_bot_raw := qef_ite_mp_false hK'_it hK'_s0n hmK' hms₀ hmv₀ hmd
              have hK'_bot : QEFDerives Φ base defs' avail (K'.imp PForm.bot) _ := hd_eq ▸ hK'_bot_raw
              have hK_v1n : QEFDerives Φ base defs' avail (K.imp v₁.neg) _ :=
                qef_and_curry_rev hK'_bot hmv₁ hmK (by simp [PForm.maxVarSucc])
              have hK_pair := qef_and_intro_under hK_s1 hK_v1n hmK hms₁ hmv₁n
              have hfin := qef_and_curry_rev hK_pair hmA hmH (by
                simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
                exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hms₁, Nat.max_le.mpr ⟨hmv₁n, Nat.zero_le _⟩⟩, Nat.zero_le _⟩)
              refine hfin.mono (fun _ h => h) ?_
              have hsA : A.formSize = 3 := by simp [A, PForm.neg, s₀, PForm.formSize]
              have hsK : K.formSize ≤ Φ.qprefix.length * 18 + 11 := by
                have : K.formSize = A.formSize + H.formSize + 5 := by
                  simp [K, PForm.and, PForm.neg, PForm.formSize]; omega
                omega
              have hsK' : K'.formSize ≤ Φ.qprefix.length * 18 + 17 := by
                have : K'.formSize = v₁.formSize + K.formSize + 5 := by
                  simp [K', PForm.and, PForm.neg, PForm.formSize]; omega
                simp [v₁, PForm.formSize] at this; omega
              have h0 := sch_mul_le (a := K.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h0' := sch_mul_le (a := K'.formSize + 1) (b := M) (by dsimp only [M]; omega)
              have h1 := sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h2 := sch_k_le 16 16 (H.formSize + 2 * s₁.formSize + 25) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h3 := sch_k_le 3 3 (max K.formSize (max H.formSize s₁.formSize) + 1) M
                (by omega) (by simp [s₁, PForm.formSize]; dsimp only [M]; omega)
              have h4 := sch_k_le 4 4 (max K'.formSize (v₁.formSize + K.formSize + 6) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h5 := sch_k_le 3 3 (max K'.formSize (max K.formSize A.formSize) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h6 := sch_k_le 3 3 (max K'.formSize (max K.formSize H.formSize) + 1) M
                (by omega) (by dsimp only [M]; omega)
              have h7 := sch_k_le 2 2 (max H.formSize (v₁.iff it).formSize + 1) M
                (by omega) (by simp [PForm.iff, PForm.and, PForm.neg, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h8 := sch_k_le 5 5 (max H.formSize (2 * v₁.formSize + 2 * it.formSize + 8) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h9 := sch_k_le 3 3 (max K'.formSize (max H.formSize (v₁.imp it).formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h10 := sch_k_le 3 3 (max K'.formSize (max v₁.formSize it.formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h11 := sch_k_le 12 12 (max K'.formSize (2 * s₀.formSize + v₀.formSize + dflt.formSize + 15) + 1) M
                (by omega) (by simp [s₀, v₀, PForm.formSize]; dsimp only [M]; omega)
              have h12 := sch_k_le 2 2 (max v₁.formSize (max K.formSize dflt.formSize) + 1) M
                (by omega) (by simp [v₁, PForm.formSize]; dsimp only [M]; omega)
              have h13 := sch_k_le 3 3 (max K.formSize (max s₁.formSize v₁.neg.formSize) + 1) M
                (by omega) (by simp [PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              have h14 := sch_k_le 2 2 (max A.formSize (max H.formSize (s₁.and v₁.neg).formSize) + 1) M
                (by omega) (by simp [PForm.and, PForm.neg, s₁, v₁, PForm.formSize]; dsimp only [M]; omega)
              dsimp only [P₁, A, K, K', s₀, v₀, s₁, v₁, it, dflt, S, M] at *
              omega

private theorem cs24_le_add_one_mul (m n : Nat) : m ≤ (n + 1) * m := by
  simpa [Nat.succ_eq_add_one] using Nat.le_mul_of_pos_left m (Nat.succ_pos n)

/-- General `IR(M)` instantiation transport step (`c_out ≡ irmInstClauseLD σ c_in`), deriving
`polConj P₁ → conClause P₁ c_out` from `polConj P₀ → conClause P₀ c_in`. -/
theorem qef_instLD_step {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀) (σ : List (Nat × LDPol))
    {c_in c_out : IRMClause}
    (hwf_in : irmClauseWF Φ.qprefix c_in = true) (hwf_out : irmClauseWF Φ.qprefix c_out = true)
    (heq : irmClauseEq c_out (irmInstClauseLD Φ.qprefix σ c_in) = true)
    (hc_in : ((polConj Φ P₀).imp (conClausePForm Φ P₀ c_in)) ∈ avail) :
    let defs' := defs ++ instLDPolicyDefs Φ P₀ σ
    let P₁ := instLDPolicy Φ (base + defs.length)
    pefExtValid base defs' ∧
    PolicyValid Φ base defs' P₁ ∧
    QEFDerives Φ base defs' avail ((polConj Φ P₁).imp (conClausePForm Φ P₁ c_out))
      ((c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (50000 * (schemaMaxTree * ((c_in.length + c_out.length + 1) * (Φ.qprefix.length + 1) + 4))))))) := by
  intro defs' P₁
  have hnew := pefExtValid_instLDPolicyDefs hp₀ σ
  have hvalid' := pefExtValid_append base defs _ hvalid hnew
  have hp₁ := policyValid_instLDPolicy hvalid hp₀ σ
  have hp₀' := hp₀.append_right hvalid hvalid'
  refine ⟨hvalid', hp₁, ?_⟩
  let H := polConj Φ P₁
  let H₀ := polConj Φ P₀
  let C_in := conClausePForm Φ P₀ c_in
  let C_out := conClausePForm Φ P₁ c_out
  have hmH : H.maxVarSucc ≤ base + defs'.length := maxVarSucc_polConj_le hge hp₁
  have hmH₀ : H₀.maxVarSucc ≤ base + defs'.length := maxVarSucc_polConj_le hge hp₀'
  have hmCin : C_in.maxVarSucc ≤ base + defs'.length := maxVarSucc_conClausePForm_le hge hp₀' hwf_in
  have hmCout : C_out.maxVarSucc ≤ base + defs'.length := maxVarSucc_conClausePForm_le hge hp₁ hwf_out
  have hsH : H.formSize ≤ Φ.qprefix.length * 18 + 3 :=
    Nat.le_trans (formSize_polConj_le Φ P₁) (by have := univVarsAsc_length_le Φ; omega)
  have hsH₀ : H₀.formSize ≤ Φ.qprefix.length * 18 + 3 :=
    Nat.le_trans (formSize_polConj_le Φ P₀) (by have := univVarsAsc_length_le Φ; omega)
  have hsCin : C_in.formSize ≤ c_in.length * (Φ.qprefix.length * 14 + 14) + 1 :=
    cs24_conClausePForm_formSize_le Φ P₀ c_in
  have hsCout : C_out.formSize ≤ c_out.length * (Φ.qprefix.length * 14 + 14) + 1 :=
    cs24_conClausePForm_formSize_le Φ P₁ c_out
  have hH_H₀ := qef_instLD_polConj_imp (avail := avail) hge hvalid hp₀ σ
  have h0_in : QEFDerives Φ base defs' avail (H₀.imp C_in) 0 := QEFDerives.of_avail hc_in
  have hH_in := qef_imp_trans hH_H₀ h0_in hmH hmH₀ hmCin
  let cLit := (Φ.qprefix.length + 1) *
    (220 * (schemaMaxTree * (Φ.qprefix.length * 18 + 60)) +
      250 * schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20))
  have hmap : ∀ l₁ ∈ c_in, ∃ l₂ ∈ c_out, l₁.var = l₂.var ∧ l₁.sign = l₂.sign ∧
      QEFDerives Φ base defs' avail
        (H.imp ((annoPForm Φ l₁.var P₀ l₁.annot).imp (annoPForm Φ l₂.var P₁ l₂.annot))) cLit := by
    intro l₁ hl₁
    let l₂ := irmInstLitLD Φ.qprefix σ l₁
    have hl₂_mem : l₂ ∈ c_out :=
      irmClauseEq_mem_symm heq l₂ (List.mem_map.mpr ⟨l₁, hl₁, rfl⟩)
    refine ⟨l₂, hl₂_mem, rfl, rfl, ?_⟩
    refine qef_annoPForm_pointwise hmH hp₀' hp₁ ?_
    intro u i hi us hueq hlt
    dsimp only [us] at hueq
    have hmem : u ∈ univVarsAsc Φ := by rw [← hueq]; exact List.getElem_mem hi
    have hu_m := mem_univVarsAsc_iff.mp hmem
    change QEFDerives Φ base defs' avail
      (H.imp ((annoVarPForm (P₀.setAt i) (P₀.valAt i) (irmLookup l₁.annot u)).imp
        (annoVarPForm (P₁.setAt i) (P₁.valAt i) (irmLookup (irmCanonAnnot Φ.qprefix l₁.var (l₁.annot ++ σ)) u)))) _
    rw [irmLookup_irmCanonAnnot_lt (l₁.annot ++ σ) hu_m hlt]
    exact qef_instLD_annoVar_imp hge hvalid hp₀ σ l₁.annot hi hueq
  have htr := qef_conClause_transport hmH hge hp₀' hp₁ hwf_in hwf_out hmap
  have hfin := qef_mp_under htr hH_in hmH hmCin hmCout
  refine hfin.mono (fun _ h => h) ?_
  let M := (c_in.length + c_out.length + 1) * (Φ.qprefix.length + 1) + 4
  let S := schemaMaxTree * M
  have hCin_le : C_in.formSize ≤ 14 * (c_in.length * (Φ.qprefix.length + 1)) + 1 := by
    have : c_in.length * (Φ.qprefix.length * 14 + 14) = 14 * (c_in.length * (Φ.qprefix.length + 1)) := by ring
    omega
  have hCout_le : C_out.formSize ≤ 14 * (c_out.length * (Φ.qprefix.length + 1)) + 1 := by
    have : c_out.length * (Φ.qprefix.length * 14 + 14) = 14 * (c_out.length * (Φ.qprefix.length + 1)) := by ring
    omega
  have hM_eq : M = c_in.length * (Φ.qprefix.length + 1) + c_out.length * (Φ.qprefix.length + 1) +
      (Φ.qprefix.length + 1) + 4 := by dsimp only [M]; ring
  have hS_bd : ∀ {a k : Nat}, a ≤ k * M → schemaMaxTree * a ≤ k * S := fun h =>
    Nat.le_trans (sch_mul_le h) (Nat.le_of_eq (by dsimp only [S]; ring))
  have h_q36 : Φ.qprefix.length * 36 + 60 ≤ 36 * M := by omega
  have h_trM : H.formSize + c_in.length * (Φ.qprefix.length * 14 + 14) +
      c_out.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 28 + 50 ≤ 50 * M := by
    have h1 : c_in.length * (Φ.qprefix.length * 14 + 14) = 14 * (c_in.length * (Φ.qprefix.length + 1)) := by ring
    have h2 : c_out.length * (Φ.qprefix.length * 14 + 14) = 14 * (c_out.length * (Φ.qprefix.length + 1)) := by ring
    omega
  have hS_pol : 500 * schemaMaxTree * (Φ.qprefix.length * 36 + 60) ≤ 18000 * S :=
    Nat.le_trans (Nat.le_of_eq (by ring))
      (Nat.le_trans (Nat.mul_le_mul_left 500 (hS_bd h_q36)) (Nat.le_of_eq (by ring)))
  have hS_tr1 := hS_bd (a := max H.formSize (max H₀.formSize C_in.formSize) + 1) (k := 36) (by omega)
  have hS_av1 := hS_bd (k := 36) (by omega : Φ.qprefix.length * 18 + 60 ≤ 36 * M)
  have hS_av2 := hS_bd (k := 36) (by omega : H.formSize + Φ.qprefix.length * 14 + 20 ≤ 36 * M)
  have hS_tr2 := hS_bd h_trM
  have hS_mp := hS_bd (a := max H.formSize (max C_in.formSize C_out.formSize) + 1) (k := 36) (by omega)
  have h_cLit : cLit ≤ (Φ.qprefix.length + 1) * (17000 * S) := by
    refine Nat.mul_le_mul_left _ ?_
    have ha := Nat.mul_le_mul_left 220 hS_av1
    have hb : 250 * schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20) ≤ 9000 * S :=
      Nat.le_trans (Nat.le_of_eq (by ring))
        (Nat.le_trans (Nat.mul_le_mul_left 250 hS_av2) (Nat.le_of_eq (by ring)))
    omega
  have h_in_tr : cLit + (c_out.length + 1) * (110 * schemaMaxTree * (H.formSize +
      c_in.length * (Φ.qprefix.length * 14 + 14) + c_out.length * (Φ.qprefix.length * 14 + 14) +
      Φ.qprefix.length * 28 + 50)) ≤
      (c_out.length + 1) * ((Φ.qprefix.length + 1) * (23000 * S)) := by
    have ha := Nat.le_trans h_cLit (cs24_le_add_one_mul _ c_out.length)
    have hb : (c_out.length + 1) * (110 * schemaMaxTree * (H.formSize +
        c_in.length * (Φ.qprefix.length * 14 + 14) + c_out.length * (Φ.qprefix.length * 14 + 14) +
        Φ.qprefix.length * 28 + 50)) ≤
        (c_out.length + 1) * ((Φ.qprefix.length + 1) * (5500 * S)) := by
      refine Nat.mul_le_mul_left _ ?_
      have h1 : 110 * schemaMaxTree * (H.formSize + c_in.length * (Φ.qprefix.length * 14 + 14) +
          c_out.length * (Φ.qprefix.length * 14 + 14) + Φ.qprefix.length * 28 + 50) ≤ 5500 * S :=
        Nat.le_trans (Nat.le_of_eq (by ring))
          (Nat.le_trans (Nat.mul_le_mul_left 110 hS_tr2) (Nat.le_of_eq (by ring)))
      exact Nat.le_trans h1 (cs24_le_add_one_mul _ Φ.qprefix.length)
    have hsum_eq : (c_out.length + 1) * ((Φ.qprefix.length + 1) * (17000 * S)) +
        (c_out.length + 1) * ((Φ.qprefix.length + 1) * (5500 * S)) =
        (c_out.length + 1) * ((Φ.qprefix.length + 1) * (22500 * S)) := by ring
    have hd := Nat.mul_le_mul_left (c_out.length + 1) (Nat.mul_le_mul_left (Φ.qprefix.length + 1)
      (Nat.mul_le_mul_right S (by omega : 22500 ≤ 23000)))
    exact Nat.le_trans (Nat.add_le_add ha hb) (by rw [hsum_eq]; exact hd)
  have h_tr_full : (c_in.length + 1) * (cLit + (c_out.length + 1) * (110 * schemaMaxTree * (H.formSize +
      c_in.length * (Φ.qprefix.length * 14 + 14) + c_out.length * (Φ.qprefix.length * 14 + 14) +
      Φ.qprefix.length * 28 + 50))) ≤
      (c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (23000 * S)))) :=
    Nat.mul_le_mul_left _ (Nat.le_trans h_in_tr (Nat.mul_le_mul_left (c_out.length + 1)
      (Nat.mul_le_mul_left (Φ.qprefix.length + 1) (cs24_le_add_one_mul _ Φ.qprefix.length))))
  have h_rem : ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
      (500 * schemaMaxTree * (Φ.qprefix.length * 36 + 60))) + 0 +
      3 * (schemaMaxTree * (max H.formSize (max H₀.formSize C_in.formSize) + 1))) +
      3 * (schemaMaxTree * (max H.formSize (max C_in.formSize C_out.formSize) + 1)) ≤
      (c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (27000 * S)))) := by
    have h_a : ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (500 * schemaMaxTree * (Φ.qprefix.length * 36 + 60))) + 0 +
        3 * (schemaMaxTree * (max H.formSize (max H₀.formSize C_in.formSize) + 1))) +
        3 * (schemaMaxTree * (max H.formSize (max C_in.formSize C_out.formSize) + 1)) ≤
        (Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) * (27000 * S)) := by
      have hx1 := Nat.mul_le_mul_left (Φ.qprefix.length + 1) (Nat.mul_le_mul_left (Φ.qprefix.length + 1) hS_pol)
      have h3s : 3 * (schemaMaxTree * (max H.formSize (max H₀.formSize C_in.formSize) + 1)) +
          3 * (schemaMaxTree * (max H.formSize (max C_in.formSize C_out.formSize) + 1)) ≤ 9000 * S := by
        have := Nat.mul_le_mul_left 3 hS_tr1; have := Nat.mul_le_mul_left 3 hS_mp; omega
      have hx2 := Nat.le_trans h3s (Nat.le_trans (cs24_le_add_one_mul _ Φ.qprefix.length)
        (cs24_le_add_one_mul _ Φ.qprefix.length))
      have hsum_q : (Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) * (18000 * S)) +
          (Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) * (9000 * S)) =
          (Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) * (27000 * S)) := by ring
      omega
    exact Nat.le_trans h_a (Nat.le_trans (cs24_le_add_one_mul _ c_out.length)
      (cs24_le_add_one_mul _ c_in.length))
  have hsum : (c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (23000 * S)))) +
      (c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (27000 * S)))) =
      (c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (50000 * S)))) := by ring
  have hres := Nat.add_le_add h_tr_full h_rem
  rw [hsum] at hres
  rw [Nat.add_assoc]
  exact hres

/-- Boolean pre-instantiation step (`splitLDAnnotBool σ`, `[CS24-PREINST]`). -/
theorem qef_preinst_bool_step {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀) (σ : List (Nat × LDPol))
    {c_in c_out : IRMClause}
    (hwf_in : irmClauseWF Φ.qprefix c_in = true) (hwf_out : irmClauseWF Φ.qprefix c_out = true)
    (heq : irmClauseEq c_out (irmInstClause Φ.qprefix (splitLDAnnotBool σ) c_in) = true)
    (hc_in : ((polConj Φ P₀).imp (conClausePForm Φ P₀ c_in)) ∈ avail) :
    let ξB := irmBoolAnnot (splitLDAnnotBool σ)
    let defs' := defs ++ instLDPolicyDefs Φ P₀ ξB
    let P₁ := instLDPolicy Φ (base + defs.length)
    pefExtValid base defs' ∧
    PolicyValid Φ base defs' P₁ ∧
    QEFDerives Φ base defs' avail ((polConj Φ P₁).imp (conClausePForm Φ P₁ c_out))
      ((c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (50000 * (schemaMaxTree * ((c_in.length + c_out.length + 1) * (Φ.qprefix.length + 1) + 4))))))) :=
  qef_instLD_step hge hvalid hp₀ (irmBoolAnnot (splitLDAnnotBool σ)) hwf_in hwf_out heq hc_in

/-- `*`-pre-instantiation step (`splitLDAnnotStar σ`, `[CS24-PREINST]`). -/
theorem qef_preinst_star_step {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    {P₀ : PolicyVars} (hp₀ : PolicyValid Φ base defs P₀) (σ : List (Nat × LDPol))
    {c_in c_out : IRMClause}
    (hwf_in : irmClauseWF Φ.qprefix c_in = true) (hwf_out : irmClauseWF Φ.qprefix c_out = true)
    (heq : irmClauseEq c_out (irmInstClauseLD Φ.qprefix (splitLDAnnotStar σ) c_in) = true)
    (hc_in : ((polConj Φ P₀).imp (conClausePForm Φ P₀ c_in)) ∈ avail) :
    let defs' := defs ++ instLDPolicyDefs Φ P₀ (splitLDAnnotStar σ)
    let P₁ := instLDPolicy Φ (base + defs.length)
    pefExtValid base defs' ∧
    PolicyValid Φ base defs' P₁ ∧
    QEFDerives Φ base defs' avail ((polConj Φ P₁).imp (conClausePForm Φ P₁ c_out))
      ((c_in.length + 1) * ((c_out.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (50000 * (schemaMaxTree * ((c_in.length + c_out.length + 1) * (Φ.qprefix.length + 1) + 4))))))) :=
  qef_instLD_step hge hvalid hp₀ (splitLDAnnotStar σ) hwf_in hwf_out heq hc_in

/-- Simulation of `IRMStep.inst` in `EF + ∀-red`. -/
theorem qef_simulates_irmStep_inst {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {prev : List IRMClause} {idx : Nat} {ξ : List (Nat × Bool)} {c : IRMClause}
    {c₀ : IRMClause} {P₀ : PolicyVars}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hget : prev[idx]? = some c₀)
    (hwf₀ : irmClauseWF Φ.qprefix c₀ = true)
    (hp₀ : PolicyValid Φ base defs P₀)
    (hc₀ : ((polConj Φ P₀).imp (conClausePForm Φ P₀ c₀)) ∈ avail)
    (hstep : IRMStep.isValid Φ prev (.inst idx ξ c) = true) :
    let defs' := defs ++ instLDPolicyDefs Φ P₀ (irmBoolAnnot ξ)
    let P₁ := instLDPolicy Φ (base + defs.length)
    pefExtValid base defs' ∧
    PolicyValid Φ base defs' P₁ ∧
    QEFDerives Φ base defs' avail ((polConj Φ P₁).imp (conClausePForm Φ P₁ c))
      ((c₀.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) * ((Φ.qprefix.length + 1) *
        (50000 * (schemaMaxTree * ((c₀.length + c.length + 1) * (Φ.qprefix.length + 1) + 4))))))) := by
  simp only [IRMStep.isValid, Bool.and_eq_true] at hstep
  obtain ⟨hwf_c, heq⟩ := hstep
  rw [hget] at heq
  exact qef_instLD_step hge hvalid hp₀ (irmBoolAnnot ξ) hwf₀ hwf_c heq hc₀

/-! ## Section 4: `IRMStep.merge` Simulation -/

private theorem irmlit_eq_of_beq {a b : IRMLit} (h : (a == b) = true) : a = b :=
  eq_of_beq h

private theorem cs24_merge_anno_imp {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P₀ : PolicyVars} {v : Nat} {τ₁ τ₂ : List (Nat × LDPol)}
    (hge : pcnfVarBound Φ ≤ base) (hp₀ : PolicyValid Φ base defs P₀)
    (hsame_fst : τ₁.map Prod.fst = τ₂.map Prod.fst) :
    let H := polConj Φ P₀
    let cM := (Φ.qprefix.length + 1) * (10 * (schemaMaxTree * (H.formSize + 25)) +
      250 * schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 20))
    QEFDerives Φ base defs avail
      (H.imp ((annoPForm Φ v P₀ τ₁).imp (annoPForm Φ v P₀ (irmMergeAnnot Φ.qprefix v τ₁ τ₂)))) cM ∧
    QEFDerives Φ base defs avail
      (H.imp ((annoPForm Φ v P₀ τ₂).imp (annoPForm Φ v P₀ (irmMergeAnnot Φ.qprefix v τ₁ τ₂)))) cM := by
  intro H cM
  have hmH : H.maxVarSucc ≤ base + defs.length := maxVarSucc_polConj_le hge hp₀
  have hmerge_pt : ∀ (u i : Nat) (hi : i < (univVarsAsc Φ).length),
      let us := univVarsAsc Φ
      us[i]'hi = u → levelOf Φ.qprefix u < levelOf Φ.qprefix v →
      QEFDerives Φ base defs avail
        (H.imp ((annoVarPForm (P₀.setAt i) (P₀.valAt i) (irmLookup τ₁ u)).imp
          (annoVarPForm (P₀.setAt i) (P₀.valAt i) (irmLookup (irmMergeAnnot Φ.qprefix v τ₁ τ₂) u))))
        (10 * (schemaMaxTree * (H.formSize + 25))) ∧
      QEFDerives Φ base defs avail
        (H.imp ((annoVarPForm (P₀.setAt i) (P₀.valAt i) (irmLookup τ₂ u)).imp
          (annoVarPForm (P₀.setAt i) (P₀.valAt i) (irmLookup (irmMergeAnnot Φ.qprefix v τ₁ τ₂) u))))
        (10 * (schemaMaxTree * (H.formSize + 25))) := by
    intro u i hi us hueq hlt
    dsimp only [us] at hueq
    have hmem : u ∈ univVarsAsc Φ := by rw [← hueq]; exact List.getElem_mem hi
    have hu_m := mem_univVarsAsc_iff.mp hmem
    have hlkp := irmLookup_irmMergeAnnot Φ.qprefix Φ.wf_prefix v u τ₁ τ₂
    simp only [isUnivVar, hu_m, beq_self_eq_true, hlt] at hlkp
    rw [hlkp]
    have hsome := irmLookup_isSome_of_map_fst hsame_fst u
    have hms₀ : (PForm.var (P₀.setAt i)).maxVarSucc ≤ base + defs.length := by
      simp [PForm.maxVarSucc]; exact hp₀.setVars_lt i hi
    have hmv₀ : (PForm.var (P₀.valAt i)).maxVarSucc ≤ base + defs.length := by
      simp [PForm.maxVarSucc]; exact hp₀.valVars_lt i hi
    have h_to_star : ∀ a : LDPol,
        QEFDerives Φ base defs avail
          (H.imp ((annoVarPForm (P₀.setAt i) (P₀.valAt i) (some a)).imp
            (annoVarPForm (P₀.setAt i) (P₀.valAt i) (some .star))))
          (10 * (schemaMaxTree * (H.formSize + 25))) := by
      intro a
      let s₀ := PForm.var (P₀.setAt i); let v₀ := PForm.var (P₀.valAt i)
      have h_and_left : ∀ (w : PForm), w.maxVarSucc ≤ base + defs.length → w.formSize ≤ 3 →
          QEFDerives Φ base defs avail (H.imp ((s₀.and w).imp s₀)) (10 * (schemaMaxTree * (H.formSize + 25))) := by
        intro w hmw hsw
        let K := s₀.and w
        have hmK : K.maxVarSucc ≤ base + defs.length := by
          dsimp only [K, s₀]
          simp only [PForm.and, PForm.neg, PForm.maxVarSucc]
          have := hp₀.setVars_lt i hi
          omega
        have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
        have hl := qef_and_left_under href hmK hms₀ hmw
        have hfin := qef_imp_const hl hmH (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmK, hms₀⟩)
        refine hfin.mono (fun _ h => h) ?_
        have hsK : K.formSize ≤ 9 := by simp [K, PForm.and, PForm.neg, s₀, PForm.formSize]; omega
        have ha := sch_mul_le (a := K.formSize + 1) (b := H.formSize + 25) (by omega)
        have hb := sch_k_le 4 4 (max K.formSize (s₀.formSize + w.formSize + 6) + 1) (H.formSize + 25)
          (by omega) (by simp [s₀, PForm.formSize]; omega)
        have hc := sch_k_le 2 2 (max H.formSize (K.imp s₀).formSize + 1) (H.formSize + 25)
          (by omega) (by simp [s₀, PForm.formSize]; omega)
        dsimp only [K, s₀] at *; omega
      cases a with
      | star =>
          have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) s₀ hms₀
          have hfin := qef_imp_const href hmH (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hms₀, hms₀⟩)
          refine hfin.mono (fun _ h => h) ?_
          have ha := sch_mul_le (a := s₀.formSize + 1) (b := H.formSize + 25) (by simp [s₀, PForm.formSize])
          have hb := sch_k_le 2 2 (max H.formSize (s₀.imp s₀).formSize + 1) (H.formSize + 25)
            (by omega) (by simp [s₀, PForm.formSize])
          dsimp only [s₀] at *; omega
      | pos => exact h_and_left v₀ hmv₀ (by simp [v₀, PForm.formSize])
      | neg =>
          exact h_and_left v₀.neg
            (by simp only [PForm.neg, PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmv₀, Nat.zero_le _⟩)
            (by simp [PForm.neg, v₀, PForm.formSize])
    have h_refl : ∀ (q : Option LDPol),
        QEFDerives Φ base defs avail
          (H.imp ((annoVarPForm (P₀.setAt i) (P₀.valAt i) q).imp
            (annoVarPForm (P₀.setAt i) (P₀.valAt i) q)))
          (10 * (schemaMaxTree * (H.formSize + 25))) := by
      intro q
      let A := annoVarPForm (P₀.setAt i) (P₀.valAt i) q
      have hmA : A.maxVarSucc ≤ base + defs.length := maxVarSucc_annoVarPForm_le hms₀ hmv₀
      have hsA : A.formSize ≤ 9 := formSize_annoVarPForm_le_nine _ _ _
      have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) A hmA
      have hfin := qef_imp_const href hmH (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmA, hmA⟩)
      refine hfin.mono (fun _ h => h) ?_
      have ha := sch_mul_le (a := A.formSize + 1) (b := H.formSize + 25) (by omega)
      have hb := sch_k_le 2 2 (max H.formSize (A.imp A).formSize + 1) (H.formSize + 25)
        (by omega) (by simp [PForm.formSize]; omega)
      dsimp only [A] at *; omega
    cases h1 : irmLookup τ₁ u <;> cases h2 : irmLookup τ₂ u
    · exact ⟨h_refl none, h_refl none⟩
    · rw [h1, h2] at hsome; cases hsome
    · rw [h1, h2] at hsome; cases hsome
    · rename_i a₁ a₂
      cases a₁ <;> cases a₂ <;> simp only [mergeLDPol]
      · exact ⟨h_refl (some .pos), h_refl (some .pos)⟩
      · exact ⟨h_to_star .pos, h_to_star .neg⟩
      · exact ⟨h_to_star .pos, h_to_star .star⟩
      · exact ⟨h_to_star .neg, h_to_star .pos⟩
      · exact ⟨h_refl (some .neg), h_refl (some .neg)⟩
      · exact ⟨h_to_star .neg, h_to_star .star⟩
      · exact ⟨h_to_star .star, h_to_star .pos⟩
      · exact ⟨h_to_star .star, h_to_star .neg⟩
      · exact ⟨h_refl (some .star), h_refl (some .star)⟩
  refine ⟨qef_annoPForm_pointwise (x := v) (P₁ := P₀) (P₂ := P₀) (τ₁ := τ₁)
      (τ₂ := irmMergeAnnot Φ.qprefix v τ₁ τ₂) hmH hp₀ hp₀
      (fun u i hi hueq hlt => (hmerge_pt u i hi hueq hlt).1),
    qef_annoPForm_pointwise (x := v) (P₁ := P₀) (P₂ := P₀) (τ₁ := τ₂)
      (τ₂ := irmMergeAnnot Φ.qprefix v τ₁ τ₂) hmH hp₀ hp₀
      (fun u i hi hueq hlt => (hmerge_pt u i hi hueq hlt).2)⟩

private theorem cs24_merge_branch_bound (q c₀len clen hsz gsz psz pMsz M S : Nat)
    (hM : M = c₀len * (q + 1) + clen * (q + 1) + (q + 1) + 4)
    (hS : S = schemaMaxTree * M)
    (hh : hsz ≤ q * 18 + 3) (hg : gsz ≤ clen * (q * 14 + 14) + 1)
    (hp : psz ≤ q * 14 + 11) (hpM : pMsz ≤ q * 14 + 11) :
    (q + 1) * (10 * (schemaMaxTree * (hsz + 25)) + 250 * schemaMaxTree * (hsz + q * 14 + 20)) +
      36 * (schemaMaxTree * (hsz + q * 28 + 30)) +
      (clen * (6 * schemaMaxTree * (clen * (q * 14 + 11 + 3) + (q * 14 + 11) + 10)) +
        2 * (schemaMaxTree * (max hsz (1 + pMsz + gsz) + 1))) +
      36 * (schemaMaxTree * (hsz + psz + pMsz + gsz + 15)) ≤
      (clen + 1) * ((q + 1) * (12000 * S)) := by
  have hcm1 : clen * (q * 14 + 14) = 14 * (clen * (q + 1)) := by ring
  have hcm2 : clen * (q * 14 + 11 + 3) = 14 * (clen * (q + 1)) := by ring
  have hS_bd : ∀ {a k : Nat}, a ≤ k * M → schemaMaxTree * a ≤ k * S := fun h =>
    Nat.le_trans (sch_mul_le h) (Nat.le_of_eq (by rw [hS]; ring))
  have hs1 := hS_bd (k := 32) (by omega : hsz + 25 ≤ 32 * M)
  have hs2 := hS_bd (k := 32) (by omega : hsz + q * 14 + 20 ≤ 32 * M)
  have hs3 := hS_bd (k := 46) (by omega : hsz + q * 28 + 30 ≤ 46 * M)
  have hs4 := hS_bd (k := 14) (by omega : clen * (q * 14 + 11 + 3) + (q * 14 + 11) + 10 ≤ 14 * M)
  have hs5 := hS_bd (k := 18) (by omega : max hsz (1 + pMsz + gsz) + 1 ≤ 18 * M)
  have hs6 := hS_bd (k := 50) (by omega : hsz + psz + pMsz + gsz + 15 ≤ 50 * M)
  have ha : (q + 1) * (10 * (schemaMaxTree * (hsz + 25)) + 250 * schemaMaxTree * (hsz + q * 14 + 20)) ≤
      (q + 1) * (8320 * S) := by
    refine Nat.mul_le_mul_left _ ?_
    have h1 : 250 * schemaMaxTree * (hsz + q * 14 + 20) ≤ 8000 * S :=
      Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.le_trans (Nat.mul_le_mul_left 250 hs2) (Nat.le_of_eq (by ring)))
    omega
  have hb : clen * (6 * schemaMaxTree * (clen * (q * 14 + 11 + 3) + (q * 14 + 11) + 10)) ≤ clen * (84 * S) :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq (by ring))
      (Nat.le_trans (Nat.mul_le_mul_left 6 hs4) (Nat.le_of_eq (by ring))))
  have ha' := Nat.le_trans ha (cs24_le_add_one_mul _ clen)
  have hb' := Nat.le_trans hb (Nat.le_trans (Nat.mul_le_mul_right (84 * S) (by omega : clen ≤ clen + 1))
    (Nat.mul_le_mul_left (clen + 1) (cs24_le_add_one_mul _ q)))
  have hrest : 36 * (schemaMaxTree * (hsz + q * 28 + 30)) +
      2 * (schemaMaxTree * (max hsz (1 + pMsz + gsz) + 1)) +
      36 * (schemaMaxTree * (hsz + psz + pMsz + gsz + 15)) ≤ (clen + 1) * ((q + 1) * (3596 * S)) :=
    Nat.le_trans (by omega : _ ≤ 3596 * S) (Nat.le_trans (cs24_le_add_one_mul _ q) (cs24_le_add_one_mul _ clen))
  have hsum : (clen + 1) * ((q + 1) * (8320 * S)) + (clen + 1) * ((q + 1) * (84 * S)) +
      (clen + 1) * ((q + 1) * (3596 * S)) = (clen + 1) * ((q + 1) * (12000 * S)) := by ring
  omega

private theorem cs24_merge_other_bound (q c₀len clen hsz gsz lsz M S : Nat)
    (hM : M = c₀len * (q + 1) + clen * (q + 1) + (q + 1) + 4)
    (hS : S = schemaMaxTree * M)
    (hh : hsz ≤ q * 18 + 3) (hg : gsz ≤ clen * (q * 14 + 14) + 1) (hl : lsz ≤ q * 14 + 11) :
    clen * (6 * schemaMaxTree * (clen * (q * 14 + 11 + 3) + (q * 14 + 11) + 10)) +
      2 * (schemaMaxTree * (max hsz (1 + lsz + gsz) + 1)) ≤
      (clen + 1) * ((q + 1) * (12000 * S)) := by
  have hcm1 : clen * (q * 14 + 14) = 14 * (clen * (q + 1)) := by ring
  have hcm2 : clen * (q * 14 + 11 + 3) = 14 * (clen * (q + 1)) := by ring
  have hS_bd : ∀ {a k : Nat}, a ≤ k * M → schemaMaxTree * a ≤ k * S := fun h =>
    Nat.le_trans (sch_mul_le h) (Nat.le_of_eq (by rw [hS]; ring))
  have hs4 := hS_bd (k := 14) (by omega : clen * (q * 14 + 11 + 3) + (q * 14 + 11) + 10 ≤ 14 * M)
  have hs5 := hS_bd (k := 18) (by omega : max hsz (1 + lsz + gsz) + 1 ≤ 18 * M)
  have h0 : 6 * schemaMaxTree * (clen * (q * 14 + 11 + 3) + (q * 14 + 11) + 10) ≤ 84 * S :=
    Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.le_trans (Nat.mul_le_mul_left 6 hs4) (Nat.le_of_eq (by ring)))
  have hb' := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left clen h0)
      (Nat.mul_le_mul_right (84 * S) (by omega : clen ≤ clen + 1)))
    (Nat.mul_le_mul_left (clen + 1) (cs24_le_add_one_mul _ q))
  have hconst : 2 * (schemaMaxTree * (max hsz (1 + lsz + gsz) + 1)) ≤ (clen + 1) * ((q + 1) * (36 * S)) :=
    Nat.le_trans (by omega : _ ≤ 36 * S) (Nat.le_trans (cs24_le_add_one_mul _ q) (cs24_le_add_one_mul _ clen))
  have heq' : (clen + 1) * ((q + 1) * (84 * S)) + (clen + 1) * ((q + 1) * (36 * S)) =
      (clen + 1) * ((q + 1) * (120 * S)) := by ring
  have h120 : (clen + 1) * ((q + 1) * (120 * S)) ≤ (clen + 1) * ((q + 1) * (12000 * S)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega)))
  exact Nat.le_trans (Nat.le_trans (Nat.add_le_add hb' hconst) (Nat.le_of_eq heq')) h120

private theorem cs24_merge_final_bound (q c₀len clen hsz gsz c₀sz M S : Nat)
    (hM : M = c₀len * (q + 1) + clen * (q + 1) + (q + 1) + 4)
    (hS : S = schemaMaxTree * M)
    (hh : hsz ≤ q * 18 + 3) (hg : gsz ≤ clen * (q * 14 + 14) + 1) (hc₀ : c₀sz ≤ c₀len * (q * 14 + 14) + 1) :
    (c₀len + 1) * ((clen + 1) * ((q + 1) * (12000 * S)) +
      24 * schemaMaxTree * (hsz + gsz + c₀len * (q * 14 + 11 + 3) + (q * 14 + 11) + 10)) +
      0 + 3 * (schemaMaxTree * (max hsz (max c₀sz gsz) + 1)) ≤
      (c₀len + 1) * ((clen + 1) * ((q + 1) * (14000 * S))) := by
  have hc_mul : clen * (q * 14 + 14) = 14 * (clen * (q + 1)) := by ring
  have hc0_mul : c₀len * (q * 14 + 14) = 14 * (c₀len * (q + 1)) := by ring
  have hc0_mul' : c₀len * (q * 14 + 11 + 3) = 14 * (c₀len * (q + 1)) := by ring
  have hS_bd : ∀ {a k : Nat}, a ≤ k * M → schemaMaxTree * a ≤ k * S := fun h =>
    Nat.le_trans (sch_mul_le h) (Nat.le_of_eq (by rw [hS]; ring))
  have h_el := hS_bd (k := 32) (by omega : hsz + gsz + c₀len * (q * 14 + 11 + 3) + (q * 14 + 11) + 10 ≤ 32 * M)
  have h_mp := hS_bd (k := 18) (by omega : max hsz (max c₀sz gsz) + 1 ≤ 18 * M)
  have h24 : 24 * schemaMaxTree * (hsz + gsz + c₀len * (q * 14 + 11 + 3) + (q * 14 + 11) + 10) ≤
      (clen + 1) * ((q + 1) * (1000 * S)) := by
    have h1 : 24 * schemaMaxTree * (hsz + gsz + c₀len * (q * 14 + 11 + 3) + (q * 14 + 11) + 10) ≤ 768 * S :=
      Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.le_trans (Nat.mul_le_mul_left 24 h_el) (Nat.le_of_eq (by ring)))
    exact Nat.le_trans h1 (Nat.le_trans (by omega : 768 * S ≤ 1000 * S)
      (Nat.le_trans (cs24_le_add_one_mul _ q) (cs24_le_add_one_mul _ clen)))
  have h_cstep_plus : (c₀len + 1) * ((clen + 1) * ((q + 1) * (12000 * S)) +
      24 * schemaMaxTree * (hsz + gsz + c₀len * (q * 14 + 11 + 3) + (q * 14 + 11) + 10)) ≤
      (c₀len + 1) * ((clen + 1) * ((q + 1) * (13000 * S))) := by
    refine Nat.mul_le_mul_left (c₀len + 1) ?_
    have heq' : (clen + 1) * ((q + 1) * (12000 * S)) + (clen + 1) * ((q + 1) * (1000 * S)) =
        (clen + 1) * ((q + 1) * (13000 * S)) := by ring
    exact Nat.le_trans (Nat.add_le_add_left h24 _) (Nat.le_of_eq heq')
  have h3mp : 3 * (schemaMaxTree * (max hsz (max c₀sz gsz) + 1)) ≤
      (c₀len + 1) * ((clen + 1) * ((q + 1) * (1000 * S))) := by
    have h54 : 3 * (schemaMaxTree * (max hsz (max c₀sz gsz) + 1)) ≤ 1000 * S := by
      have := Nat.mul_le_mul_left 3 h_mp; omega
    exact Nat.le_trans h54 (Nat.le_trans (cs24_le_add_one_mul _ q)
      (Nat.le_trans (cs24_le_add_one_mul _ clen) (cs24_le_add_one_mul _ c₀len)))
  have hsum : (c₀len + 1) * ((clen + 1) * ((q + 1) * (13000 * S))) +
      (c₀len + 1) * ((clen + 1) * ((q + 1) * (1000 * S))) =
      (c₀len + 1) * ((clen + 1) * ((q + 1) * (14000 * S))) := by ring
  omega

/-- Simulation of `IRMStep.merge` in `EF + ∀-red` (reuses `P₀` with zero new extension definitions). -/
theorem qef_simulates_irmStep_merge {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {prev : List IRMClause} {idx v : Nat} {s : Bool} {τ₁ τ₂ : List (Nat × LDPol)}
    {c c₀ : IRMClause} {P₀ : PolicyVars}
    (hge : pcnfVarBound Φ ≤ base) (_hvalid : pefExtValid base defs)
    (hget : prev[idx]? = some c₀)
    (hwf₀ : irmClauseWF Φ.qprefix c₀ = true)
    (hp₀ : PolicyValid Φ base defs P₀)
    (hc₀ : ((polConj Φ P₀).imp (conClausePForm Φ P₀ c₀)) ∈ avail)
    (hstep : IRMStep.isValid Φ prev (.merge idx v s τ₁ τ₂ c) = true) :
    QEFDerives Φ base defs avail ((polConj Φ P₀).imp (conClausePForm Φ P₀ c))
      ((c₀.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) *
        (14000 * (schemaMaxTree * ((c₀.length + c.length + 1) * (Φ.qprefix.length + 1) + 4)))))) := by
  simp only [IRMStep.isValid, Bool.and_eq_true, and_assoc] at hstep
  obtain ⟨_, hsame, hwf_c, hrem⟩ := hstep
  rw [hget] at hrem
  simp only [Bool.and_eq_true, and_assoc] at hrem
  obtain ⟨_, _, heq⟩ := hrem
  let p₁ : IRMLit := { var := v, sign := s, annot := τ₁ }
  let p₂ : IRMLit := { var := v, sign := s, annot := τ₂ }
  let pM : IRMLit := { var := v, sign := s, annot := irmMergeAnnot Φ.qprefix v τ₁ τ₂ }
  change irmClauseEq c (c₀.filter (fun l => l != p₁ && l != p₂) ++ [pM]) = true at heq
  have hsame_fst : τ₁.map Prod.fst = τ₂.map Prod.fst := by
    simp only [irmSameDomain, Bool.and_eq_true, decide_eq_true_eq] at hsame; exact hsame.2
  let H := polConj Φ P₀; let G := conClausePForm Φ P₀ c
  have hmH : H.maxVarSucc ≤ base + defs.length := maxVarSucc_polConj_le hge hp₀
  have hmG : G.maxVarSucc ≤ base + defs.length := maxVarSucc_conClausePForm_le hge hp₀ hwf_c
  have hsH : H.formSize ≤ Φ.qprefix.length * 18 + 3 :=
    Nat.le_trans (formSize_polConj_le Φ P₀) (by have := univVarsAsc_length_le Φ; omega)
  have hsG : G.formSize ≤ c.length * (Φ.qprefix.length * 14 + 14) + 1 := cs24_conClausePForm_formSize_le Φ P₀ c
  have hm_pM_c : pM ∈ c := irmClauseEq_mem_symm heq pM (List.mem_append_right _ (List.mem_singleton_self _))
  have hex_v : isExistVar Φ.qprefix v = true := (irmClauseWF_mem hwf_c hm_pM_c).1
  have hlt_v : v < base + defs.length :=
    Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp hex_v)))
      (by omega)
  obtain ⟨h_a1, h_a2⟩ := cs24_merge_anno_imp (v := v) hge hp₀ hsame_fst
  have h_l1 := qef_conLit_of_anno_imp (l₁ := p₁) (l₂ := pM) rfl rfl h_a1 hmH hp₀ hp₀ hlt_v
  have h_l2 := qef_conLit_of_anno_imp (l₁ := p₂) (l₂ := pM) rfl rfl h_a2 hmH hp₀ hp₀ hlt_v
  let fs_c := c.map (conLitPForm Φ P₀)
  have hm_fsc : ∀ g ∈ fs_c, g.maxVarSucc ≤ base + defs.length := by
    intro g hg; rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp₀ (irmClauseWF_mem hwf_c hx).1
  have hk_fsc : ∀ g ∈ fs_c, g.formSize ≤ Φ.qprefix.length * 14 + 11 := by
    intro g hg; rcases List.mem_map.mp hg with ⟨x, _, rfl⟩; exact cs24_conLitPForm_formSize_le Φ P₀ x
  have hfsc_len : fs_c.length = c.length := List.length_map ..
  have hmem_pM : QEFDerives Φ base defs avail ((conLitPForm Φ P₀ pM).imp G)
      (c.length * (6 * schemaMaxTree * (c.length * (Φ.qprefix.length * 14 + 11 + 3) +
        (Φ.qprefix.length * 14 + 11) + 10))) := by
    rw [← hfsc_len]
    exact qef_wrapOr_mem (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      fs_c (List.mem_map.mpr ⟨pM, hm_pM_c, rfl⟩) hm_fsc hk_fsc
  have hm_p1 : (conLitPForm Φ P₀ p₁).maxVarSucc ≤ base + defs.length := maxVarSucc_conLitPForm_le hge hp₀ hex_v
  have hm_p2 : (conLitPForm Φ P₀ p₂).maxVarSucc ≤ base + defs.length := maxVarSucc_conLitPForm_le hge hp₀ hex_v
  have hm_pM : (conLitPForm Φ P₀ pM).maxVarSucc ≤ base + defs.length := maxVarSucc_conLitPForm_le hge hp₀ hex_v
  have hH_pM_G := qef_imp_const hmem_pM hmH (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hm_pM, hmG⟩)
  have h_p1_G := qef_imp_trans_under h_l1 hH_pM_G hmH hm_p1 hm_pM hmG
  have h_p2_G := qef_imp_trans_under h_l2 hH_pM_G hmH hm_p2 hm_pM hmG
  let fs₀ := c₀.map (conLitPForm Φ P₀)
  have hm_fs₀ : ∀ g ∈ fs₀, g.maxVarSucc ≤ base + defs.length := by
    intro g hg; rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp₀ (irmClauseWF_mem hwf₀ hx).1
  have hk_fs₀ : ∀ g ∈ fs₀, g.formSize ≤ Φ.qprefix.length * 14 + 11 := by
    intro g hg; rcases List.mem_map.mp hg with ⟨x, _, rfl⟩; exact cs24_conLitPForm_formSize_le Φ P₀ x
  let M := (c₀.length + c.length + 1) * (Φ.qprefix.length + 1) + 4
  let S := schemaMaxTree * M
  have hM_eq : M = c₀.length * (Φ.qprefix.length + 1) + c.length * (Φ.qprefix.length + 1) +
      (Φ.qprefix.length + 1) + 4 := by dsimp only [M]; ring
  have hstep : ∀ g ∈ fs₀, QEFDerives Φ base defs avail (H.imp (g.imp G))
      ((c.length + 1) * ((Φ.qprefix.length + 1) * (12000 * S))) := by
    intro g hg; rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    by_cases h1 : (l == p₁) = true
    · rw [irmlit_eq_of_beq h1]
      refine h_p1_G.mono (fun _ x => x) ?_
      simpa only [PForm.formSize] using cs24_merge_branch_bound Φ.qprefix.length c₀.length c.length
        H.formSize G.formSize (conLitPForm Φ P₀ p₁).formSize (conLitPForm Φ P₀ pM).formSize M S
        hM_eq rfl hsH hsG (cs24_conLitPForm_formSize_le Φ P₀ p₁) (cs24_conLitPForm_formSize_le Φ P₀ pM)
    · by_cases h2 : (l == p₂) = true
      · rw [irmlit_eq_of_beq h2]
        refine h_p2_G.mono (fun _ x => x) ?_
        simpa only [PForm.formSize] using cs24_merge_branch_bound Φ.qprefix.length c₀.length c.length
          H.formSize G.formSize (conLitPForm Φ P₀ p₂).formSize (conLitPForm Φ P₀ pM).formSize M S
          hM_eq rfl hsH hsG (cs24_conLitPForm_formSize_le Φ P₀ p₂) (cs24_conLitPForm_formSize_le Φ P₀ pM)
      · have hfilt : l ∈ c₀.filter (fun x => x != p₁ && x != p₂) := by
          refine List.mem_filter.mpr ⟨hl, ?_⟩; simp [bne, h1, h2]
        have hl_c : l ∈ c := irmClauseEq_mem_symm heq l (List.mem_append_left _ hfilt)
        have hmem_l : QEFDerives Φ base defs avail ((conLitPForm Φ P₀ l).imp G)
            (c.length * (6 * schemaMaxTree * (c.length * (Φ.qprefix.length * 14 + 11 + 3) +
              (Φ.qprefix.length * 14 + 11) + 10))) := by
          rw [← hfsc_len]
          exact qef_wrapOr_mem (Φ := Φ) (base := base) (defs := defs) (avail := avail)
            fs_c (List.mem_map.mpr ⟨l, hl_c, rfl⟩) hm_fsc hk_fsc
        have hml : (conLitPForm Φ P₀ l).maxVarSucc ≤ base + defs.length :=
          maxVarSucc_conLitPForm_le hge hp₀ (irmClauseWF_mem hwf₀ hl).1
        have hfin := qef_imp_const hmem_l hmH (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hml, hmG⟩)
        refine hfin.mono (fun _ x => x) ?_
        simpa only [PForm.formSize] using cs24_merge_other_bound Φ.qprefix.length c₀.length c.length
          H.formSize G.formSize (conLitPForm Φ P₀ l).formSize M S hM_eq rfl
          hsH hsG (cs24_conLitPForm_formSize_le Φ P₀ l)
  have helim := qef_wrapOr_elim_under H G hmH hmG fs₀ hm_fs₀ hk_fs₀ hstep
  have hfin := qef_mp_under helim (QEFDerives.of_avail hc₀) hmH
    (maxVarSucc_conClausePForm_le hge hp₀ hwf₀) hmG
  refine hfin.mono (fun _ x => x) ?_
  have hfs0 : fs₀.length = c₀.length := List.length_map ..
  rw [hfs0]
  exact cs24_merge_final_bound Φ.qprefix.length c₀.length c.length
    H.formSize G.formSize (conClausePForm Φ P₀ c₀).formSize M S hM_eq rfl
    hsH hsG (cs24_conClausePForm_formSize_le Φ P₀ c₀)

end PNP.CS24IRMRuleSim
