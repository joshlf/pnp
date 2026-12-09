/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.Rossman19CriticalityCore

/-!
# Switching Lemma and Average Sensitivity for Unbounded-Width Size-`m` DNFs (Rossman 2019)

This module formalizes Section 4 (Lemmas 16–17 and Corollary 18) and Appendix A (Theorem 31 and
its sharpness witness) of Benjamin Rossman, *Criticality of Regular Formulas*, 34th Computational
Complexity Conference (CCC 2019), LIPIcs Vol. 137, pp. 1:1–1:28 (`doi:10.4230/LIPIcs.CCC.2019.1`).

## Main Results

1. **Normalized DNF Terms and Canonical Decision Tree (`Section 1`):**
   - `termToRestr`, `CanonDNF`, and `normDNF`: normalize any `DNF n` (from
     `PNP.Boppana97DNFInfluenceBoundCore`) into a list of at most `F.length` non-contradictory
     minimal satisfying restrictions `β : Restriction n`.
   - `sizeDNFCDT`: Rossman's canonical decision tree `CDT(F, ρ)` for unbounded-width DNFs,
     together with `sizeDNFCDT_eval` and `dtDepth_restrictBool_le_sizeDNFCDT`.
2. **Convexity-Based DNF Switching Lemma and Criticality (`Section 2`, Lemmas 16–17, Cor. 18):**
   - `rossman19_lemma16_unpack`: unpacks `(sizeDNFCDT F ρ).depth = s` into a composition
     `s₁ + ... + s_r = s` and a valid trace `[(ℓ₁, Q₁, α₁), ..., (ℓ_r, Q_r, α_r)]`.
   - `restrict_completeAssign_independent`: exact independence of `Stars(R_p)` and uniform
     completion `completeAssign ρ y`.
   - `rossman19_lemma17_size_dnf_switching`: for every size-`m` DNF (`1 ≤ m`), `p ∈ [0, 1]`, and
     `s ≥ 1`, `Pr_{ρ ~ R_p}[(sizeDNFCDT (normDNF F) ρ).depth = s] ≤ (8 e p log₂(e m))^s`,
     invoking the nonnegative-exponent repair of Lemma 12 (`lemma12_convexity_subdist`).
   - `rossman19_cor18_size_dnf_criticality` and `rossman19_cor18_size_cnf_criticality`: every
     size-`m` DNF or CNF (`1 ≤ m`) has criticality at most `16 e log₂(e m)` (and `1` when `m = 0`).
3. **Appendix A Entropy Bound on Size-`m` DNF Average Sensitivity (`Section 3`, Theorem 31):**
   - `gibbs_entropy_bound`: elementary Gibbs inequality via `Real.log_le_sub_one_of_pos`.
   - `rossman19_theorem31_dnf_avgSens`: every size-`m` DNF `F` with `lam = acceptProb (DNF.eval F)`
     satisfies `avgSens (DNF.eval F) ≤ 2 log₂(m + 1)` and, when `0 < lam`,
     `avgSens (DNF.eval F) ≤ 2 lam log₂(m / lam)` (with `avgSens = 0` when `lam = 0`).
   - `rossman19_theorem31_sharpness_witness`: for all `k ≥ 1` and `t : ℕ`, `PARITY_k ∧ AND_t`
     is computed by an explicit size-`2^{k - 1}` DNF with `acceptProb = 2^{-(t + 1)}` (`1 / 2` at
     `t = 0`) and exact `avgSens = (k + t) 2^{-t} = 2 lam log₂(m / lam)`.
-/

set_option autoImplicit false

namespace PNP.Rossman19SizeDNFSwitchingAndAvgSensCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Rossman19CriticalityCore

/-! ## Section 1: Normalized DNF Representation and Canonical Decision Tree (`CDT`) -/

/-- The all-star empty restriction leaving every coordinate unrestricted. -/
def emptyRestr {n : ℕ} : Restriction n :=
  fun _ => none

/-- Fold a conjunction of literals `T : Term n` into its unique minimal satisfying restriction,
returning `none` when `T` contains contradictory literals `x_i` and `¬x_i`. -/
def termToRestr {n : ℕ} : Term n → Option (Restriction n)
  | [] => some emptyRestr
  | l :: ls =>
      match termToRestr ls with
      | none => none
      | some β =>
          match β l.var with
          | none => some (Function.update β l.var (some l.pos))
          | some b => if b = l.pos then some β else none

/-- A Boolean assignment `x` satisfies a restriction term `β` iff it agrees on every fixed bit. -/
def agreesWith {n : ℕ} (β : Restriction n) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, β i = some b → x i = b

instance instDecidableAgreesWith {n : ℕ} (β : Restriction n) (x : Fin n → Bool) :
    Decidable (agreesWith β x) := by
  unfold agreesWith
  infer_instance

/-- If `termToRestr T = none`, then `T` is unsatisfiable (`Term.eval x T = false` for all `x`). -/
theorem termToRestr_none {n : ℕ} :
    ∀ (T : Term n), termToRestr T = none → ∀ x : Fin n → Bool, Term.eval x T = false
  | [], h, _ => by simp [termToRestr] at h
  | l :: ls, h, x => by
      simp only [termToRestr] at h
      cases hls : termToRestr ls with
      | none =>
          simp only [Term.eval, List.all_cons]
          have hfalse := termToRestr_none ls hls x
          unfold Term.eval at hfalse
          rw [hfalse, Bool.and_false]
      | some β =>
          rw [hls] at h; dsimp only at h
          cases hβ : β l.var with
          | none => simp [hβ] at h
          | some b =>
              rw [hβ] at h; dsimp only at h
              by_cases hbp : b = l.pos
              · simp [hbp] at h
              · have heq_ls : ∀ y, Term.eval y ls = true → agreesWith β y := by
                  intro y hy
                  exact (termToRestr_some_aux ls β hls).1 y |>.mp hy
                simp only [Term.eval, List.all_cons]
                by_cases hyl : Lit.eval x l = true
                · by_cases hys : ls.all (Lit.eval x) = true
                  · have hag := heq_ls x hys l.var b hβ
                    have hx : x l.var = l.pos := by
                      cases hp : l.pos <;> simp [Lit.eval, hp] at hyl <;> exact hyl
                    exact absurd (hag.symm.trans hx) hbp
                  · simp [hys]
                · simp [hyl]
where
  termToRestr_some_aux :
      ∀ (T : Term n) (β : Restriction n), termToRestr T = some β →
        (∀ x : Fin n → Bool, Term.eval x T = true ↔ agreesWith β x) ∧ restrDom β = T.vars
    | [], β, h => by
        simp only [termToRestr, Option.some.injEq] at h
        subst h
        refine ⟨fun x => ?_, ?_⟩
        · simp [Term.eval, agreesWith, emptyRestr]
        · ext i; simp [restrDom, emptyRestr, Term.vars]
    | l :: ls, β, h => by
        simp only [termToRestr] at h
        cases hls : termToRestr ls with
        | none => rw [hls] at h; cases h
        | some β' =>
            rw [hls] at h; dsimp only at h
            have ih := termToRestr_some_aux ls β' hls
            cases hβ' : β' l.var with
            | none =>
                rw [hβ'] at h; dsimp only at h
                simp only [Option.some.injEq] at h
                subst h
                refine ⟨fun x => ?_, ?_⟩
                · simp only [Term.eval, List.all_cons, Bool.and_eq_true]
                  constructor
                  · rintro ⟨hl, hrest⟩ i b hib
                    by_cases hiv : i = l.var
                    · subst hiv
                      simp only [Function.update_self, Option.some.injEq] at hib
                      subst hib
                      cases hp : l.pos <;> simp [Lit.eval, hp] at hl <;> exact hl
                    · rw [Function.update_of_ne hiv] at hib
                      exact (ih.1 x).mp hrest i b hib
                  · intro hag
                    refine ⟨?_, (ih.1 x).mpr (fun i b hib => ?_)⟩
                    · have hx := hag l.var l.pos (by simp)
                      cases hp : l.pos <;> simp [Lit.eval, hp, hx]
                    · by_cases hiv : i = l.var
                      · subst hiv; rw [hβ'] at hib; cases hib
                      · exact hag i b (by rw [Function.update_of_ne hiv]; exact hib)
                · ext i
                  simp only [restrDom, Finset.mem_filter, Finset.mem_univ, true_and, Term.vars,
                    List.map_cons, List.toFinset_cons, Finset.mem_insert]
                  by_cases hiv : i = l.var
                  · subst hiv; simp
                  · rw [Function.update_of_ne hiv]
                    have hmem := Finset.ext_iff.mp ih.2 i
                    simpa [restrDom, Term.vars, hiv] using hmem
            | some b =>
                rw [hβ'] at h; dsimp only at h
                by_cases hbp : b = l.pos
                · simp only [hbp, ↓reduceIte, Option.some.injEq] at h
                  subst h; subst hbp
                  refine ⟨fun x => ?_, ?_⟩
                  · simp only [Term.eval, List.all_cons, Bool.and_eq_true]
                    constructor
                    · rintro ⟨_, hrest⟩; exact (ih.1 x).mp hrest
                    · intro hag
                      have hx := hag l.var l.pos hβ'
                      refine ⟨?_, (ih.1 x).mpr hag⟩
                      cases hp : l.pos <;> simp [Lit.eval, hp, hx]
                  · ext i
                    simp only [Term.vars, List.map_cons, List.toFinset_cons, Finset.mem_insert]
                    have hmem := Finset.ext_iff.mp ih.2 i
                    simp only [Term.vars] at hmem
                    rw [hmem]
                    constructor
                    · intro hi; exact Or.inr hi
                    · rintro (rfl | hi)
                      · rw [← hmem]; simp [restrDom, hβ']
                      · exact hi
                · simp [hbp] at h

/-- If `termToRestr T = some β`, then `β` characterizes `Term.eval x T = true` and has exact
fixed domain `restrDom β = T.vars`. -/
theorem termToRestr_some {n : ℕ} {T : Term n} {β : Restriction n} (h : termToRestr T = some β) :
    (∀ x : Fin n → Bool, Term.eval x T = true ↔ agreesWith β x) ∧ restrDom β = T.vars :=
  termToRestr_none.termToRestr_some_aux T β h

/-- A canonical DNF is an ordered list of non-contradictory minimal satisfying restrictions. -/
abbrev CanonDNF (n : ℕ) := List (Restriction n)

/-- Normalize an arbitrary `DNF n` into a `CanonDNF n` by dropping contradictory terms. -/
def normDNF {n : ℕ} (F : DNF n) : CanonDNF n :=
  F.filterMap termToRestr

/-- Normalization never increases the number of terms. -/
theorem normDNF_length_le {n : ℕ} (F : DNF n) : (normDNF F).length ≤ F.length :=
  List.length_filterMap_le termToRestr F

/-- Boolean evaluation of a canonical DNF `F : CanonDNF n`. -/
def canonDNFEval {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) : Bool :=
  decide (∃ β ∈ F, agreesWith β x)

/-- `normDNF F` computes the exact same Boolean function as `F`. -/
theorem canonDNFEval_normDNF {n : ℕ} (F : DNF n) (x : Fin n → Bool) :
    canonDNFEval (normDNF F) x = DNF.eval F x := by
  apply Bool.eq_iff_iff.mpr
  simp only [canonDNFEval, decide_eq_true_eq, DNF.eval, List.any_eq_true, normDNF,
    List.mem_filterMap]
  constructor
  · rintro ⟨β, ⟨T, hTF, hTβ⟩, hag⟩
    exact ⟨T, hTF, (termToRestr_some hTβ).1 x |>.mpr hag⟩
  · rintro ⟨T, hTF, hTx⟩
    cases hT : termToRestr T with
    | none => exact absurd (termToRestr_none T hT x) (by simp [hTx])
    | some β => exact ⟨β, ⟨T, hTF, hT⟩, (termToRestr_some hT).1 x |>.mp hTx⟩

/-- Restriction `ρ` satisfies term `β` (`β ⊆ ρ`). -/
def restrSatTerm {n : ℕ} (ρ β : Restriction n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, β i = some b → ρ i = some b

instance instDecidableRestrSatTerm {n : ℕ} (ρ β : Restriction n) :
    Decidable (restrSatTerm ρ β) := by
  unfold restrSatTerm; infer_instance

/-- Restriction `ρ` falsifies term `β` (some coordinate fixed by both disagrees). -/
def restrFalsTerm {n : ℕ} (ρ β : Restriction n) : Prop :=
  ∃ i : Fin n, ∃ b₁ b₂ : Bool, β i = some b₁ ∧ ρ i = some b₂ ∧ b₁ ≠ b₂

instance instDecidableRestrFalsTerm {n : ℕ} (ρ β : Restriction n) :
    Decidable (restrFalsTerm ρ β) := by
  unfold restrFalsTerm; infer_instance

/-- If `ρ` satisfies `β`, every completion `completeAssign ρ x` satisfies `β`. -/
theorem agreesWith_completeAssign_of_sat {n : ℕ} {ρ β : Restriction n} (h : restrSatTerm ρ β)
    (x : Fin n → Bool) : agreesWith β (completeAssign ρ x) := by
  intro i b hβ
  simp [completeAssign, h i b hβ]

/-- If `ρ` falsifies `β`, no completion `completeAssign ρ x` satisfies `β`. -/
theorem not_agreesWith_completeAssign_of_fals {n : ℕ} {ρ β : Restriction n} (h : restrFalsTerm ρ β)
    (x : Fin n → Bool) : ¬ agreesWith β (completeAssign ρ x) := by
  intro hag
  obtain ⟨i, b₁, b₂, hβ, hρ, hne⟩ := h
  have hx := hag i b₁ hβ
  simp [completeAssign, hρ] at hx
  exact hne hx.symm

/-- If `ρ` neither satisfies nor falsifies `β`, then `restrDom β ∩ stars ρ` is nonempty. -/
theorem inter_stars_nonempty_of_not_sat_not_fals {n : ℕ} {ρ β : Restriction n}
    (hsat : ¬ restrSatTerm ρ β) (hfals : ¬ restrFalsTerm ρ β) :
    (restrDom β ∩ stars ρ).Nonempty := by
  unfold restrSatTerm at hsat
  push Not at hsat
  obtain ⟨i, b, hβ, hne⟩ := hsat
  cases hρ : ρ i with
  | none =>
      refine ⟨i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp [restrDom, hβ]
      · simp [stars, hρ]
  | some b₂ =>
      exfalso; apply hfals
      refine ⟨i, b, b₂, hβ, hρ, ?_⟩
      intro heq; subst heq; exact hne hρ

/-- Override a restriction `ρ` on a list of coordinates `vs` according to `x`. -/
def overrideList {n : ℕ} (ρ : Restriction n) (vs : List (Fin n)) (x : Fin n → Bool) :
    Restriction n :=
  vs.foldl (fun acc v => Function.update acc v (some (x v))) ρ

/-- Build a complete decision tree querying variables `vs` in order and running `cont` at each
updated restriction. -/
def branchOnVars {n : ℕ} : List (Fin n) → (Restriction n → DTree n) → Restriction n → DTree n
  | [], cont, ρ => cont ρ
  | v :: vs, cont, ρ =>
      .branch v
        (branchOnVars vs cont (Function.update ρ v (some false)))
        (branchOnVars vs cont (Function.update ρ v (some true)))

/-- Evaluation of `branchOnVars vs cont ρ` equals evaluation of `cont (overrideList ρ vs x)`. -/
theorem branchOnVars_eval {n : ℕ} :
    ∀ (vs : List (Fin n)) (cont : Restriction n → DTree n) (ρ : Restriction n) (x : Fin n → Bool),
      (branchOnVars vs cont ρ).eval x = (cont (overrideList ρ vs x)).eval x
  | [], _, _, _ => rfl
  | v :: vs, cont, ρ, x => by
      simp only [branchOnVars, DTree.eval, overrideList, List.foldl_cons]
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact branchOnVars_eval vs cont _ x
      | true =>
          simp only [↓reduceIte]
          exact branchOnVars_eval vs cont _ x

/-- Depth unpacking for `branchOnVars`: if `(branchOnVars vs cont ρ).depth = d`, then
`vs.length ≤ d` and there exists `a : Fin n → Bool` (supported on `vs`) with
`(cont (overrideList ρ vs a)).depth = d - vs.length`. -/
theorem branchOnVars_depth_eq_imp {n : ℕ} :
    ∀ (vs : List (Fin n)) (cont : Restriction n → DTree n) (ρ : Restriction n) (d : ℕ),
      vs.Nodup → (branchOnVars vs cont ρ).depth = d →
      vs.length ≤ d ∧ ∃ a : Fin n → Bool,
        (∀ v, v ∉ vs → a v = false) ∧ (cont (overrideList ρ vs a)).depth = d - vs.length
  | [], cont, ρ, d, _, hd => by
      refine ⟨Nat.zero_le d, fun _ => false, fun _ _ => rfl, ?_⟩
      simpa [branchOnVars, overrideList] using hd
  | v :: vs, cont, ρ, d, hnd, hd => by
      simp only [List.nodup_cons] at hnd
      obtain ⟨hv_not, hnd'⟩ := hnd
      simp only [branchOnVars, DTree.depth] at hd
      have hle_max :
          max (branchOnVars vs cont (Function.update ρ v (some false))).depth
              (branchOnVars vs cont (Function.update ρ v (some true))).depth = d - 1 := by omega
      have h1_le_d : 1 ≤ d := by omega
      rcases max_choice
          (branchOnVars vs cont (Function.update ρ v (some false))).depth
          (branchOnVars vs cont (Function.update ρ v (some true))).depth with hlo | hhi
      · rw [hlo] at hle_max
        obtain ⟨hlen, a, hsupp, hdep⟩ := branchOnVars_depth_eq_imp vs cont _ (d - 1) hnd' hle_max
        refine ⟨by simp; omega, a, fun w hw => hsupp w (fun h => hw (List.mem_cons_of_mem v h)), ?_⟩
        have hav : a v = false := hsupp v hv_not
        simp only [overrideList, List.foldl_cons, hav, List.length_cons]
        have hsub : d - (vs.length + 1) = d - 1 - vs.length := by omega
        rwa [hsub]
      · rw [hhi] at hle_max
        obtain ⟨hlen, a, hsupp, hdep⟩ := branchOnVars_depth_eq_imp vs cont _ (d - 1) hnd' hle_max
        let a' : Fin n → Bool := Function.update a v true
        refine ⟨by simp; omega, a', ?_, ?_⟩
        · intro w hw
          simp only [List.mem_cons, not_or] at hw
          simp [a', hw.1, hsupp w hw.2]
        · have hover : overrideList ρ (v :: vs) a' =
              overrideList (Function.update ρ v (some true)) vs a := by
            simp only [overrideList, List.foldl_cons, a', Function.update_self]
            have hfold : ∀ (ws : List (Fin n)) (r : Restriction n), v ∉ ws →
                ws.foldl (fun acc w => Function.update acc w (some (Function.update a v true w))) r =
                  ws.foldl (fun acc w => Function.update acc w (some (a w))) r := by
              intro ws
              induction ws with
              | nil => intro _ _; rfl
              | cons u us ih =>
                  intro r hvu
                  simp only [List.mem_cons, not_or] at hvu
                  simp only [List.foldl_cons, Function.update_of_ne (Ne.symm hvu.1)]
                  exact ih _ hvu.2
            exact hfold vs _ hv_not
          rw [hover, List.length_cons]
          have hsub : d - (vs.length + 1) = d - 1 - vs.length := by omega
          rwa [hsub]

/-- `overrideList ρ vs x` leaves coordinates outside `vs` untouched and sets `v ∈ vs` to `some (x v)`. -/
theorem overrideList_apply {n : ℕ} :
    ∀ (vs : List (Fin n)) (ρ : Restriction n) (x : Fin n → Bool) (i : Fin n),
      overrideList ρ vs x i = if i ∈ vs then some (x i) else ρ i
  | [], _, _, _ => rfl
  | v :: vs, ρ, x, i => by
      change overrideList (Function.update ρ v (some (x v))) vs x i = _
      rw [overrideList_apply vs (Function.update ρ v (some (x v))) x i]
      by_cases hivs : i ∈ vs
      · simp [hivs]
      · by_cases hiv : i = v
        · subst hiv; simp [hivs]
        · simp [hivs, hiv]

/-- `completeAssign (overrideList ρ vs x) x = completeAssign ρ x` whenever `vs ⊆ stars ρ`. -/
theorem completeAssign_overrideList_self {n : ℕ} {ρ : Restriction n} {vs : List (Fin n)}
    (hsub : ∀ v ∈ vs, ρ v = none) (x : Fin n → Bool) :
    completeAssign (overrideList ρ vs x) x = completeAssign ρ x := by
  funext i
  rw [completeAssign, completeAssign, overrideList_apply]
  by_cases hi : i ∈ vs
  · simp [hi, hsub i hi]
  · simp [hi]

/-- First index `ℓ : Fin F.length` whose term is not falsified by `ρ`. -/
def firstUnfalsified {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) : Option (Fin F.length) :=
  (List.finRange F.length).find? (fun ℓ => decide (¬ restrFalsTerm ρ (F.get ℓ)))

/-- Specification of `firstUnfalsified`: when it returns `none`, every term is falsified;
when it returns `some ℓ`, term `ℓ` is unfalsified and every earlier term `ℓ' < ℓ` is falsified. -/
theorem firstUnfalsified_none {n : ℕ} {F : CanonDNF n} {ρ : Restriction n}
    (h : firstUnfalsified F ρ = none) :
    ∀ ℓ : Fin F.length, restrFalsTerm ρ (F.get ℓ) := by
  intro ℓ
  unfold firstUnfalsified at h
  have hall := List.find?_eq_none.mp h ℓ (List.mem_finRange ℓ)
  simpa using hall

/-- Specification of `firstUnfalsified` in the `some ℓ` case. -/
theorem firstUnfalsified_some {n : ℕ} {F : CanonDNF n} {ρ : Restriction n} {ℓ : Fin F.length}
    (h : firstUnfalsified F ρ = some ℓ) :
    ¬ restrFalsTerm ρ (F.get ℓ) ∧ ∀ ℓ' : Fin F.length, ℓ'.val < ℓ.val →
      restrFalsTerm ρ (F.get ℓ') := by
  unfold firstUnfalsified at h
  have h1 := List.find?_some h
  have hsat : ¬ restrFalsTerm ρ (F.get ℓ) := by simpa using h1
  refine ⟨hsat, fun ℓ' hlt => ?_⟩
  by_contra hnf
  have hmem : (List.finRange F.length)[ℓ'.val]'(by simp [ℓ'.isLt]) = ℓ' := by
    simp
  have hidx := List.find?_eq_some_iff_getElem.mp h
  obtain ⟨_, i, hi, hget, hbefore⟩ := hidx
  have hi_eq : i = ℓ.val := by
    have : (List.finRange F.length)[i]'hi = ⟨i, by simpa using hi⟩ := by simp
    rw [this] at hget
    exact congrArg Fin.val hget
  have hlti : ℓ'.val < i := by omega
  have hnot := hbefore ℓ'.val hlti
  have hget' : (List.finRange F.length)[ℓ'.val]'(by omega) = ℓ' := by simp
  rw [hget'] at hnot
  simp at hnot
  exact hnf (by simpa using hnot)

/-- Fuel-indexed canonical decision tree `CDT(F, ρ)` of Rossman (2019), Section 4. -/
def sizeDNFCDTAux {n : ℕ} : ℕ → CanonDNF n → Restriction n → DTree n
  | 0, F, ρ =>
      if ∃ β ∈ F, restrSatTerm ρ β then .leaf true else .leaf false
  | fuel + 1, F, ρ =>
      if ∃ β ∈ F, restrSatTerm ρ β then .leaf true
      else
        match firstUnfalsified F ρ with
        | none => .leaf false
        | some ℓ =>
            let Q := (restrDom (F.get ℓ) ∩ stars ρ).sort (· ≤ ·)
            branchOnVars Q (fun ρ' => sizeDNFCDTAux fuel F ρ') ρ

/-- Canonical decision tree `CDT(F, ρ)` for a canonical DNF `F` under restriction `ρ`. -/
def sizeDNFCDT {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) : DTree n :=
  sizeDNFCDTAux (stars ρ).card F ρ

/-- Helper: `overrideList ρ vs x` reduces `|stars ρ|` by `vs.length` when `vs` are distinct stars. -/
private theorem stars_card_overrideList {n : ℕ} {ρ : Restriction n} {vs : List (Fin n)}
    (hnd : vs.Nodup) (hsub : ∀ v ∈ vs, ρ v = none) (x : Fin n → Bool) :
    (stars (overrideList ρ vs x)).card + vs.length = (stars ρ).card := by
  have hset : stars (overrideList ρ vs x) = stars ρ \ vs.toFinset := by
    ext i
    simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      List.mem_toFinset, overrideList_apply]
    by_cases hi : i ∈ vs <;> simp [hi]
  have hsub' : vs.toFinset ⊆ stars ρ := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub v (List.mem_toFinset.mp hv)⟩
  rw [hset, ← List.toFinset_card_of_nodup hnd, Finset.card_sdiff_add_card_eq_card hsub']

/-- `sizeDNFCDTAux` computes `restrictBool (canonDNFEval F) ρ` whenever `(stars ρ).card ≤ fuel`. -/
theorem sizeDNFCDTAux_eval {n : ℕ} :
    ∀ (fuel : ℕ) (F : CanonDNF n) (ρ : Restriction n), (stars ρ).card ≤ fuel →
      ∀ x : Fin n → Bool, (sizeDNFCDTAux fuel F ρ).eval x = restrictBool (canonDNFEval F) ρ x
  | 0, F, ρ, hfuel, x => by
      simp only [sizeDNFCDTAux]
      have hstars : stars ρ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
      split_ifs with hsat
      · obtain ⟨β, hβF, hβsat⟩ := hsat
        simp only [DTree.eval, restrictBool, canonDNFEval]
        symm; exact decide_eq_true ⟨β, hβF, agreesWith_completeAssign_of_sat hβsat x⟩
      · simp only [DTree.eval, restrictBool, canonDNFEval]
        symm; apply decide_eq_false
        rintro ⟨β, hβF, hag⟩
        apply hsat; refine ⟨β, hβF, fun i b hβi => ?_⟩
        cases hρi : ρ i with
        | none =>
            have hi : i ∈ stars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hρi⟩
            rw [hstars] at hi; simp at hi
        | some b₂ =>
            have hx := hag i b hβi
            simp [completeAssign, hρi] at hx
            rw [hx]
  | fuel + 1, F, ρ, hfuel, x => by
      simp only [sizeDNFCDTAux]
      split_ifs with hsat
      · obtain ⟨β, hβF, hβsat⟩ := hsat
        simp only [DTree.eval, restrictBool, canonDNFEval]
        symm; exact decide_eq_true ⟨β, hβF, agreesWith_completeAssign_of_sat hβsat x⟩
      · cases hfu : firstUnfalsified F ρ with
        | none =>
            simp only [DTree.eval, restrictBool, canonDNFEval]
            symm; apply decide_eq_false
            rintro ⟨β, hβF, hag⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hβF
            have hfals := firstUnfalsified_none hfu ⟨i, hi⟩
            exact not_agreesWith_completeAssign_of_fals hfals x hag
        | some ℓ =>
            let Q := (restrDom (F.get ℓ) ∩ stars ρ).sort (· ≤ ·)
            have hQsub : ∀ v ∈ Q, ρ v = none := by
              intro v hv
              have hv' := (Finset.mem_sort (r := (· ≤ ·))).mp hv
              exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv').2).2
            have hQnd : Q.Nodup := Finset.sort_nodup _ (r := (· ≤ ·))
            have hQne : 1 ≤ Q.length := by
              have hne : (restrDom (F.get ℓ) ∩ stars ρ).Nonempty :=
                inter_stars_nonempty_of_not_sat_not_fals
                  (fun h => hsat ⟨F.get ℓ, List.get_mem F ℓ, h⟩)
                  (firstUnfalsified_some hfu).1
              have hlen : Q.length = (restrDom (F.get ℓ) ∩ stars ρ).card :=
                Finset.length_sort (· ≤ ·)
              rw [hlen]; exact Finset.card_pos.mpr hne
            have hcard : (stars (overrideList ρ Q x)).card ≤ fuel := by
              have := stars_card_overrideList hQnd hQsub x
              omega
            rw [branchOnVars_eval, sizeDNFCDTAux_eval fuel F _ hcard x]
            simp only [restrictBool, completeAssign_overrideList_self hQsub x]

/-- `sizeDNFCDT F ρ` computes `restrictBool (canonDNFEval F) ρ`. -/
theorem sizeDNFCDT_eval {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) :
    (sizeDNFCDT F ρ).eval = restrictBool (canonDNFEval F) ρ :=
  funext (sizeDNFCDTAux_eval (stars ρ).card F ρ (le_refl _))

/-- Decision-tree depth of `F|_ρ` is at most `(sizeDNFCDT F ρ).depth`. -/
theorem dtDepth_restrictBool_le_sizeDNFCDT {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) :
    dtDepth (restrictBool (canonDNFEval F) ρ) ≤ (sizeDNFCDT F ρ).depth :=
  dtDepth_le_of_eval (sizeDNFCDT_eval F ρ)

/-! ## Section 2: Convexity Switching Lemma and Size-`m` DNF/CNF Criticality (`Lemmas 16–17`, `Cor. 18`) -/

/-- All positive integer compositions `cs` summing to `s`. -/
def compositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 =>
      (Finset.range (s + 1)).attach.biUnion fun ⟨j, hj⟩ =>
        (compositions j).image (fun cs => (s + 1 - j) :: cs)
termination_by s => s
decreasing_by exact Finset.mem_range.mp hj

/-- Every positive composition summing to `s` belongs to `compositions s`. -/
theorem mem_compositions_of_sum :
    ∀ (s : ℕ) (cs : List ℕ), (∀ x ∈ cs, 1 ≤ x) → cs.sum = s → cs ∈ compositions s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro cs hpos hsum
      cases cs with
      | nil =>
          simp only [List.sum_nil] at hsum
          subst hsum; simp [compositions]
      | cons a rest =>
          simp only [List.sum_cons] at hsum
          have ha : 1 ≤ a := hpos a (List.mem_cons_self ..)
          cases s with
          | zero => omega
          | succ s' =>
              rw [compositions]
              simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
                Subtype.exists, Finset.mem_range]
              refine ⟨rest.sum, by omega, rest, ?_, by congr 1; omega⟩
              exact ih rest.sum (by omega) rest
                (fun x hx => hpos x (List.mem_cons_of_mem a hx)) rfl

/-- Cardinality of `compositions s` is at most `2 ^ s`. -/
theorem card_compositions_le : ∀ s : ℕ, (compositions s).card ≤ 2 ^ s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      cases s with
      | zero => rw [compositions]; simp
      | succ s' =>
          have h1 : (compositions (s' + 1)).card ≤
              ∑ j ∈ Finset.range (s' + 1), (compositions j).card := by
            rw [compositions]
            refine (Finset.card_biUnion_le).trans ?_
            have hle :
                ∑ j ∈ (Finset.range (s' + 1)).attach,
                    ((compositions j.1).image (fun cs => (s' + 1 - j.1) :: cs)).card ≤
                  ∑ j ∈ (Finset.range (s' + 1)).attach, (compositions j.1).card :=
              Finset.sum_le_sum (fun j _ => Finset.card_image_le)
            refine hle.trans (le_of_eq ?_)
            exact Finset.sum_attach (Finset.range (s' + 1)) (fun j => (compositions j).card)
          have h2 : ∑ j ∈ Finset.range (s' + 1), (compositions j).card ≤
              ∑ j ∈ Finset.range (s' + 1), 2 ^ j := by
            apply Finset.sum_le_sum; intro j hj
            exact ih j (Finset.mem_range.mp hj)
          have hgeom : ∑ j ∈ Finset.range (s' + 1), 2 ^ j = 2 ^ (s' + 1) - 1 := by
            clear h1 h2 ih
            induction s' with
            | zero => simp
            | succ k ihk =>
                rw [Finset.sum_range_succ, ihk, pow_succ']
                have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
                omega
          have hle_all : (compositions (s' + 1)).card ≤ 2 ^ (s' + 1) - 1 :=
            h1.trans (h2.trans (le_of_eq hgeom))
          exact hle_all.trans (Nat.sub_le _ _)

/-- Every element of `compositions s` consists of positive entries summing to `s`. -/
theorem mem_compositions_spec :
    ∀ (s : ℕ) (cs : List ℕ), cs ∈ compositions s → (∀ x ∈ cs, 1 ≤ x) ∧ cs.sum = s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind k ih =>
      intro cs hcs
      cases k with
      | zero =>
          rw [compositions] at hcs
          simp only [Finset.mem_singleton] at hcs
          subst hcs; exact ⟨fun _ h => (by cases h), rfl⟩
      | succ k' =>
          rw [compositions] at hcs
          obtain ⟨⟨j, hj⟩, _, hmem⟩ := Finset.mem_biUnion.mp hcs
          obtain ⟨rest, hrest, rfl⟩ := Finset.mem_image.mp hmem
          have hlt : j < k' + 1 := Finset.mem_range.mp hj
          obtain ⟨hp, hsum⟩ := ih j hlt rest hrest
          refine ⟨fun x hx => ?_, ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · exact hp x hx
          · simp only [List.sum_cons]; omega

/-- Boolean functions `a : Fin n → Bool` vanishing outside `Q` (canonical encoding of `Q → Bool`). -/
def supportedBools {n : ℕ} (Q : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a : Fin n → Bool => ∀ v : Fin n, v ∉ Q → a v = false)

/-- Exact cardinality `(supportedBools Q).card = 2 ^ Q.card`. -/
theorem card_supportedBools {n : ℕ} (Q : Finset (Fin n)) :
    (supportedBools Q).card = 2 ^ Q.card := by
  let e : {a : Fin n → Bool // a ∈ supportedBools Q} ≃ ({v : Fin n // v ∈ Q} → Bool) :=
    { toFun := fun a v => a.1 v.1
      invFun := fun g =>
        ⟨fun v => if hv : v ∈ Q then g ⟨v, hv⟩ else false,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext; funext v
        by_cases hv : v ∈ Q
        · simp [hv]
        · simp [hv, (Finset.mem_filter.mp ha).2 v hv]
      right_inv := fun g => by
        funext ⟨v, hv⟩; simp [hv] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hc
  exact hc

/-- Override restriction `ρ` on a finite set `Q` using bit function `a : Fin n → Bool`. -/
def overrideSet {n : ℕ} (ρ : Restriction n) (Q : Finset (Fin n)) (a : Fin n → Bool) :
    Restriction n :=
  fun i => if i ∈ Q then some (a i) else ρ i

/-- One step `(ℓ, Q, a)` of an unpacked canonical-decision-tree trace. -/
abbrev DNFTraceStep (m n : ℕ) := Fin m × Finset (Fin n) × (Fin n → Bool)

/-- Restriction-side unpacking condition (`Lemma 16` `(i)–(iii)`) for a trace `tr`. -/
def ValidTraceOnRestr {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) :
    Restriction n → Finset (Fin n) → ℕ → List (DNFTraceStep F.length n) → Prop
  | _, _, _, [] => True
  | α, used, lo, (ℓ, Q, a) :: rest =>
      lo ≤ ℓ.val ∧
      Q ⊆ restrDom (F.get ℓ) \ used ∧
      1 ≤ Q.card ∧
      a ∈ supportedBools Q ∧
      (∀ ℓ' : Fin F.length, ℓ'.val < ℓ.val → restrFalsTerm (refineRestr α ρ) (F.get ℓ')) ∧
      ¬ restrFalsTerm (refineRestr α ρ) (F.get ℓ) ∧
      restrDom (F.get ℓ) ∩ stars (refineRestr α ρ) = Q ∧
      ValidTraceOnRestr F ρ (overrideSet α Q a) (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) rest

/-- Input-side unpacking condition (`Lemma 17` `(i')–(ii')`) for a trace `tr` on input `x`. -/
def ValidTraceOnInput {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) :
    Restriction n → List (DNFTraceStep F.length n) → Prop
  | _, [] => True
  | α, (ℓ, Q, a) :: rest =>
      (∀ ℓ' : Fin F.length, ℓ'.val < ℓ.val → ¬ agreesWith (F.get ℓ') (completeAssign α x)) ∧
      agreesWith (F.get ℓ) (completeAssign α x) ∧
      ValidTraceOnInput F x (overrideSet α Q a) rest

/-- Input probability `μ(tr) = Pr_x[ValidTraceOnInput F x emptyRestr tr]`. -/
noncomputable def muTrace {n : ℕ} (F : CanonDNF n) (tr : List (DNFTraceStep F.length n)) : ℝ :=
  by classical exact
    (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool =>
      ValidTraceOnInput F x emptyRestr tr)).card : ℝ)

/-- `muTrace` is nonnegative. -/
theorem muTrace_nonneg {n : ℕ} (F : CanonDNF n) (tr : List (DNFTraceStep F.length n)) :
    0 ≤ muTrace F tr := by
  classical unfold muTrace; positivity

/-- Total queried variables `Q_1 ∪ ... ∪ Q_r` of a trace `tr`. -/
def traceQueried {m n : ℕ} : List (DNFTraceStep m n) → Finset (Fin n)
  | [] => ∅
  | (_, Q, _) :: rest => Q ∪ traceQueried rest

/-- List of step cardinalities `[|Q_1|, ..., |Q_r|]` of a trace `tr`. -/
def traceSizes {m n : ℕ} : List (DNFTraceStep m n) → List ℕ
  | [] => []
  | (_, Q, _) :: rest => Q.card :: traceSizes rest

/-- **Lemma 16 (Rossman 2019, Generalized Unpacking of `sizeDNFCDTAux`):**
If `(sizeDNFCDTAux fuel F (refineRestr α ρ)).depth = s` (`1 ≤ s`) under the invariant that
`restrDom α ⊆ used`, `used ∩ stars (refineRestr α ρ) = ∅`, and every term `< lo` is falsified by
`refineRestr α ρ`, then there exists a trace `tr` satisfying `ValidTraceOnRestr F ρ α used lo tr`
with `(traceSizes tr).sum = s` and every entry of `traceSizes tr` at least `1`. -/
theorem rossman19_lemma16_unpack_aux {n : ℕ} :
    ∀ (fuel : ℕ) (F : CanonDNF n) (ρ α : Restriction n) (used : Finset (Fin n)) (lo s : ℕ),
      1 ≤ s →
      restrDom α ⊆ used →
      used ∩ stars (refineRestr α ρ) = ∅ →
      (∀ ℓ' : Fin F.length, ℓ'.val < lo → restrFalsTerm (refineRestr α ρ) (F.get ℓ')) →
      (sizeDNFCDTAux fuel F (refineRestr α ρ)).depth = s →
      ∃ tr : List (DNFTraceStep F.length n),
        (∀ x ∈ traceSizes tr, 1 ≤ x) ∧ (traceSizes tr).sum = s ∧
        ValidTraceOnRestr F ρ α used lo tr
  | 0, F, ρ, α, _, _, s, hs, _, _, _, hd => by
      simp only [sizeDNFCDTAux] at hd
      split_ifs at hd <;> simp [DTree.depth] at hd <;> omega
  | fuel + 1, F, ρ, α, used, lo, s, hs, hdomα, hdisj, hlo, hd => by
      simp only [sizeDNFCDTAux] at hd
      split_ifs at hd with hsat
      · simp [DTree.depth] at hd; omega
      · cases hfu : firstUnfalsified F (refineRestr α ρ) with
        | none => rw [hfu] at hd; simp [DTree.depth] at hd; omega
        | some ℓ =>
            rw [hfu] at hd
            let Qfin : Finset (Fin n) := restrDom (F.get ℓ) ∩ stars (refineRestr α ρ)
            let Qlist : List (Fin n) := Qfin.sort (· ≤ ·)
            have hQnd : Qlist.Nodup := Finset.sort_nodup _ (r := (· ≤ ·))
            have hQlen : Qlist.length = Qfin.card := Finset.length_sort (· ≤ ·)
            obtain ⟨hnf, hbefore⟩ := firstUnfalsified_some hfu
            have hlo_le : lo ≤ ℓ.val := by
              by_contra hlt; exact hnf (hlo ℓ (by omega))
            have hQne : 1 ≤ Qfin.card := by
              exact Finset.card_pos.mpr
                (inter_stars_nonempty_of_not_sat_not_fals
                  (fun h => hsat ⟨F.get ℓ, List.get_mem F ℓ, h⟩) hnf)
            have hQsub : Qfin ⊆ restrDom (F.get ℓ) \ used := by
              intro v hv
              have hv' := Finset.mem_inter.mp hv
              refine Finset.mem_sdiff.mpr ⟨hv'.1, fun hvu => ?_⟩
              have hmem : v ∈ used ∩ stars (refineRestr α ρ) :=
                Finset.mem_inter.mpr ⟨hvu, hv'.2⟩
              rw [hdisj] at hmem; simp at hmem
            obtain ⟨hlen_le, a, ha_supp, hdep_rem⟩ :=
              branchOnVars_depth_eq_imp Qlist _ _ s hQnd hd
            have ha_mem : a ∈ supportedBools Qfin := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ha_supp v ?_⟩
              intro hmem; exact hv ((Finset.mem_sort (r := (· ≤ ·))).mp hmem)
            have hstep_eq : overrideList (refineRestr α ρ) Qlist a =
                refineRestr (overrideSet α Qfin a) ρ := by
              funext i
              rw [overrideList_apply]
              have hmem_iff : i ∈ Qlist ↔ i ∈ Qfin := Finset.mem_sort (r := (· ≤ ·))
              by_cases hi : i ∈ Qfin
              · simp [hmem_iff.mpr hi, overrideSet, hi, refineRestr]
              · simp [mt hmem_iff.mp hi, overrideSet, hi, refineRestr]
            rw [hstep_eq, hQlen] at hdep_rem
            by_cases hrem : s - Qfin.card = 0
            · refine ⟨[(ℓ, Qfin, a)], ?_, ?_, ?_⟩
              · intro x hx; simp [traceSizes] at hx; subst hx; exact hQne
              · simp [traceSizes]; omega
              · exact ⟨hlo_le, hQsub, hQne, ha_mem, hbefore, hnf, rfl, trivial⟩
            · have hs' : 1 ≤ s - Qfin.card := by omega
              have hdomα' : restrDom (overrideSet α Qfin a) ⊆ used ∪ restrDom (F.get ℓ) := by
                intro v hv
                have hv' : overrideSet α Qfin a v ≠ none := (Finset.mem_filter.mp hv).2
                by_cases hvQ : v ∈ Qfin
                · exact Finset.mem_union_right _ (Finset.mem_inter.mp hvQ).1
                · have hvα : α v ≠ none := by simpa [overrideSet, hvQ] using hv'
                  exact Finset.mem_union_left _
                    (hdomα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvα⟩))
              have hdisj' :
                  (used ∪ restrDom (F.get ℓ)) ∩ stars (refineRestr (overrideSet α Qfin a) ρ) = ∅ := by
                ext v
                simp only [Finset.mem_inter, Finset.mem_union, stars, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
                intro hvu hstar
                have hstar0 : v ∈ stars (refineRestr α ρ) := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
                  by_cases hvQ : v ∈ Qfin
                  · simp [refineRestr, overrideSet, hvQ] at hstar
                  · simpa [refineRestr, overrideSet, hvQ] using hstar
                rcases hvu with h1 | h2
                · have hm : v ∈ used ∩ stars (refineRestr α ρ) := Finset.mem_inter.mpr ⟨h1, hstar0⟩
                  rw [hdisj] at hm; simp at hm
                · have hvQ : v ∈ Qfin := Finset.mem_inter.mpr ⟨h2, hstar0⟩
                  simp [refineRestr, overrideSet, hvQ] at hstar
              have hlo' : ∀ ℓ' : Fin F.length, ℓ'.val < ℓ.val + 1 →
                  restrFalsTerm (refineRestr (overrideSet α Qfin a) ρ) (F.get ℓ') := by
                intro ℓ' hlt
                by_cases heq : ℓ'.val = ℓ.val
                · have hℓ' : ℓ' = ℓ := Fin.ext heq
                  rw [hℓ']
                  by_contra hnf'
                  have hsat_all : restrSatTerm (refineRestr (overrideSet α Qfin a) ρ) (F.get ℓ) := by
                    intro i b hbi
                    cases hr : refineRestr (overrideSet α Qfin a) ρ i with
                    | none =>
                        have hi_dom : i ∈ restrDom (F.get ℓ) := by
                          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
                          rw [hbi]; simp
                        have hmem : i ∈ (used ∪ restrDom (F.get ℓ)) ∩
                            stars (refineRestr (overrideSet α Qfin a) ρ) :=
                          Finset.mem_inter.mpr
                            ⟨Finset.mem_union_right _ hi_dom, by simp [stars, hr]⟩
                        rw [hdisj'] at hmem; simp at hmem
                    | some b₂ =>
                        by_cases hbb : b = b₂
                        · rw [hbb]
                        · exfalso; exact hnf' ⟨i, b, b₂, hbi, hr, hbb⟩
                  cases fuel with
                  | zero =>
                      simp only [sizeDNFCDTAux] at hdep_rem
                      split_ifs at hdep_rem <;> simp [DTree.depth] at hdep_rem <;> omega
                  | succ fuel' =>
                      simp only [sizeDNFCDTAux] at hdep_rem
                      have hex : ∃ β ∈ F, restrSatTerm (refineRestr (overrideSet α Qfin a) ρ) β :=
                        ⟨F.get ℓ, List.get_mem F ℓ, hsat_all⟩
                      simp only [hex, ↓reduceIte, DTree.depth] at hdep_rem
                      omega
                · obtain ⟨i, b₁, b₂, hbi, hρi, hne⟩ := hbefore ℓ' (by omega)
                  refine ⟨i, b₁, b₂, hbi, ?_, hne⟩
                  have hi_notQ : i ∉ Qfin := by
                    intro hiQ
                    have hst := (Finset.mem_filter.mp (Finset.mem_inter.mp hiQ).2).2
                    rw [hρi] at hst; cases hst
                  simp only [refineRestr, overrideSet, hi_notQ, ↓reduceIte]
                  exact hρi
              obtain ⟨rest, hrest_pos, hrest_sum, hrest_valid⟩ :=
                rossman19_lemma16_unpack_aux fuel F ρ (overrideSet α Qfin a)
                  (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) (s - Qfin.card)
                  hs' hdomα' hdisj' hlo' hdep_rem
              refine ⟨(ℓ, Qfin, a) :: rest, ?_, ?_, ?_⟩
              · intro x hx
                simp only [traceSizes, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hQne
                · exact hrest_pos x hx
              · simp only [traceSizes, List.sum_cons]; omega
              · exact ⟨hlo_le, hQsub, hQne, ha_mem, hbefore, hnf, rfl, hrest_valid⟩

/-- **Lemma 16 (Rossman 2019):** If `(sizeDNFCDT F ρ).depth = s` (`1 ≤ s`), there exists a
composition `cs ∈ compositions s` and a valid trace `tr` with `traceSizes tr = cs`. -/
theorem rossman19_lemma16_unpack {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) {s : ℕ} (hs : 1 ≤ s)
    (hd : (sizeDNFCDT F ρ).depth = s) :
    ∃ cs ∈ compositions s, ∃ tr : List (DNFTraceStep F.length n),
      traceSizes tr = cs ∧ ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr := by
  have heq : refineRestr emptyRestr ρ = ρ := by funext i; simp [refineRestr, emptyRestr]
  have hd' : (sizeDNFCDTAux (stars ρ).card F (refineRestr emptyRestr ρ)).depth = s := by
    rw [heq]; exact hd
  obtain ⟨tr, hpos, hsum, hval⟩ :=
    rossman19_lemma16_unpack_aux (stars ρ).card F ρ emptyRestr ∅ 0 s hs
      (by intro v hv; simp [restrDom, emptyRestr] at hv)
      (by simp)
      (fun _ h => by omega)
      hd'
  exact ⟨traceSizes tr, mem_compositions_of_sum s (traceSizes tr) hpos hsum, tr, rfl, hval⟩

/-- **Exact Independence of `Stars(R_p)` and Uniform Completion `completeAssign ρ y`:**
For every real `p`, every predicate `A` on star sets, and every predicate `B` on Boolean inputs,
the joint expectation under `ρ ~ R_p` and independent uniform `y ∈ {0, 1}^n` factors as
`Pr_{R_p}[A (stars ρ)] * Pr_x[B x]`. -/
theorem restrict_completeAssign_independent {n : ℕ} (p : ℝ)
    (A : Finset (Fin n) → Prop) (B : (Fin n → Bool) → Prop)
    [DecidablePred A] [DecidablePred B] :
    ∑ ρ : Restriction n, restrictPMF p ρ *
        ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
          if A (stars ρ) ∧ B (completeAssign ρ y) then (1 : ℝ) else 0) =
      restrictProb p (fun ρ => A (stars ρ)) *
        ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, if B x then (1 : ℝ) else 0) := by
  have hfiber_pmf : ∀ (S : Finset (Fin n)) (ρ : Restriction n), stars ρ = S →
      restrictPMF p ρ = p ^ S.card * ((1 - p) / 2) ^ (n - S.card) := by
    intro S ρ hS
    unfold restrictPMF
    have hrew : ∀ i : Fin n, coordPMF p (ρ i) = if i ∈ S then p else (1 - p) / 2 := by
      intro i
      by_cases hi : i ∈ S
      · have hi' : i ∈ stars ρ := hS.symm ▸ hi
        have hnone := (Finset.mem_filter.mp hi').2
        simp [hi, hnone, coordPMF]
      · have hi' : i ∉ stars ρ := by rwa [hS]
        cases hρi : ρ i with
        | none =>
            exfalso; exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρi⟩)
        | some b => cases b <;> simp [coordPMF, hi]
    simp_rw [hrew, Finset.prod_ite, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
      congr 1; ext i; simp
    have h2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
      have hc : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
      rw [hc, Finset.card_compl, Fintype.card_fin]
    rw [h1, h2]
  have hfiber_sum : ∀ S : Finset (Fin n),
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
          restrictPMF p ρ * ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
            if B (completeAssign ρ y) then (1 : ℝ) else 0) =
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ) *
          ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, if B x then (1 : ℝ) else 0) := by
    intro S
    have hconst_lhs :
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
            restrictPMF p ρ * ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
              if B (completeAssign ρ y) then (1 : ℝ) else 0) =
          (p ^ S.card * ((1 - p) / 2) ^ (n - S.card)) * (2 : ℝ)⁻¹ ^ n *
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
              ∑ y : Fin n → Bool, if B (completeAssign ρ y) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ρ hρ
      rw [hfiber_pmf S ρ (Finset.mem_filter.mp hρ).2]; ring
    have hconst_rhs :
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ =
          (p ^ S.card * ((1 - p) / 2) ^ (n - S.card)) * (2 : ℝ) ^ (n - S.card) := by
      have h1 :
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ =
            ∑ _ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
              (p ^ S.card * ((1 - p) / 2) ^ (n - S.card)) :=
        Finset.sum_congr rfl (fun ρ hρ => hfiber_pmf S ρ (Finset.mem_filter.mp hρ).2)
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      let eR : {ρ : Restriction n // stars ρ = S} ≃ ({i : Fin n // i ∉ S} → Bool) :=
        { toFun := fun ⟨ρ, _⟩ ⟨i, _⟩ => (ρ i).getD false
          invFun := fun g =>
            ⟨fun i => if hi : i ∈ S then none else some (g ⟨i, hi⟩), by
              ext i; simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S <;> simp [hi]⟩
          left_inv := fun ⟨ρ, hρ⟩ => by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              have hi' : i ∈ stars ρ := hρ.symm ▸ hi
              exact (Finset.mem_filter.mp hi').2.symm
            · simp only [hi, ↓reduceDIte]
              cases h : ρ i with
              | none =>
                  exfalso
                  exact hi (hρ ▸ show i ∈ stars ρ from Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              | some b => rfl
          right_inv := fun g => by
            funext ⟨i, hi⟩
            change (if h : i ∈ S then none else some (g ⟨i, h⟩)).getD false = g ⟨i, hi⟩
            rw [dite_eq_right hi]; rfl }
      have hcard := Fintype.card_congr eR
      rw [Fintype.card_fun, Fintype.card_bool] at hcard
      have hcompl : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      rw [hcompl] at hcard
      have hfilt : (Finset.univ.filter (fun ρ : Restriction n => stars ρ = S)).card =
          Fintype.card {ρ : Restriction n // stars ρ = S} := (Fintype.card_subtype _).symm
      rw [hfilt, hcard]
      push_cast; rfl
    have hbij_sum :
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
            ∑ y : Fin n → Bool, (if B (completeAssign ρ y) then (1 : ℝ) else 0) =
          (2 : ℝ) ^ (n - S.card) * ∑ x : Fin n → Bool, if B x then (1 : ℝ) else 0 := by
      let eB : {ρ : Restriction n // stars ρ = S} × (Fin n → Bool) ≃
          (Fin n → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
        { toFun := fun ⟨⟨ρ, _⟩, y⟩ => (completeAssign ρ y, fun ⟨i, _⟩ => y i)
          invFun := fun ⟨x, z⟩ =>
            (⟨fun i => if i ∈ S then none else some (x i), by
              ext i; simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S <;> simp [hi]⟩,
             fun i => if hi : i ∈ S then x i else z ⟨i, hi⟩)
          left_inv := fun ⟨⟨ρ, hρ⟩, y⟩ => by
            apply Prod.ext
            · apply Subtype.ext; funext i
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceIte]
                have hi' : i ∈ stars ρ := hρ.symm ▸ hi
                exact (Finset.mem_filter.mp hi').2.symm
              · simp only [hi, ↓reduceIte]
                cases h : ρ i with
                | none =>
                    exfalso
                    exact hi (hρ ▸ show i ∈ stars ρ from Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                | some b => simp [completeAssign, h]
            · funext i
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceDIte]
                have hi' : i ∈ stars ρ := hρ.symm ▸ hi
                simp [completeAssign, (Finset.mem_filter.mp hi').2]
              · simp [hi]
          right_inv := fun ⟨x, z⟩ => by
            apply Prod.ext
            · funext i; by_cases hi : i ∈ S <;> simp [completeAssign, hi]
            · funext ⟨i, hi⟩; simp [hi] }
      have hsub :
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
              ∑ y : Fin n → Bool, (if B (completeAssign ρ y) then (1 : ℝ) else 0) =
            ∑ p' : {ρ : Restriction n // stars ρ = S} × (Fin n → Bool),
              if B (completeAssign p'.1.1 p'.2) then (1 : ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_subtype (Finset.univ.filter (fun ρ : Restriction n => stars ρ = S))
          (p := fun ρ : Restriction n => stars ρ = S) (fun ρ => by simp)
          (fun ρ => ∑ y : Fin n → Bool, if B (completeAssign ρ y) then (1 : ℝ) else 0)
      rw [hsub]
      rw [Fintype.sum_equiv eB
        (fun p' => if B (completeAssign p'.1.1 p'.2) then (1 : ℝ) else 0)
        (fun q => if B q.1 then (1 : ℝ) else 0)
        (fun ⟨⟨_, _⟩, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      have hcard_fn : Fintype.card ({i : Fin n // i ∉ S} → Bool) = 2 ^ (n - S.card) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_fin]
      have hinner_z : ∀ x : Fin n → Bool,
          ∑ _z : {i : Fin n // i ∉ S} → Bool, (if B x then (1 : ℝ) else 0) =
            (2 : ℝ) ^ (n - S.card) * (if B x then (1 : ℝ) else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fn]
        push_cast; rfl
      rw [Finset.sum_congr rfl (fun x _ => hinner_z x), ← Finset.mul_sum]
    rw [hconst_lhs, hconst_rhs, hbij_sum]; ring
  have hpart_lhs :
      ∑ ρ : Restriction n, restrictPMF p ρ *
          ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
            if A (stars ρ) ∧ B (completeAssign ρ y) then (1 : ℝ) else 0) =
        ∑ S : Finset (Fin n),
          if A S then
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
              restrictPMF p ρ * ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
                if B (completeAssign ρ y) then (1 : ℝ) else 0)
          else 0 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Restriction n)) stars]
    apply Finset.sum_congr rfl; intro S _
    by_cases hA : A S
    · rw [ite_eq_left hA]
      apply Finset.sum_congr rfl; intro ρ hρ
      have hS := (Finset.mem_filter.mp hρ).2
      congr 2; apply Finset.sum_congr rfl; intro y _; simp [hS, hA]
    · rw [ite_eq_right hA]
      apply Finset.sum_eq_zero; intro ρ hρ
      have hS := (Finset.mem_filter.mp hρ).2
      have h0 : ∑ y : Fin n → Bool,
          (if A (stars ρ) ∧ B (completeAssign ρ y) then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro y _; simp [hS, hA]
      rw [h0, mul_zero, mul_zero]
  have hpart_rhs :
      restrictProb p (fun ρ => A (stars ρ)) =
        ∑ S : Finset (Fin n),
          if A S then
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ
          else 0 := by
    unfold restrictProb
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Restriction n)) stars]
    apply Finset.sum_congr rfl; intro S _
    by_cases hA : A S
    · rw [ite_eq_left hA]
      apply Finset.sum_congr rfl; intro ρ hρ
      have hS := (Finset.mem_filter.mp hρ).2
      simp [hS, hA]
    · rw [ite_eq_right hA]
      apply Finset.sum_eq_zero; intro ρ hρ
      have hS := (Finset.mem_filter.mp hρ).2
      simp [hS, hA]
  rw [hpart_lhs, hpart_rhs, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro S _
  split_ifs
  · exact hfiber_sum S
  · simp

/-- Exact probability that `Q ⊆ stars ρ` under `R_p` equals `p ^ Q.card`. -/
theorem restrictProb_subset_stars {n : ℕ} (p : ℝ) (Q : Finset (Fin n)) :
    restrictProb p (fun ρ : Restriction n => Q ⊆ stars ρ) = p ^ Q.card := by
  classical
  have hrew :
      restrictProb p (fun ρ : Restriction n => Q ⊆ stars ρ) =
        ∑ ρ : Restriction n,
          ∏ i : Fin n, if (i ∈ Q → ρ i = none) then coordPMF p (ρ i) else 0 := by
    unfold restrictProb
    apply Finset.sum_congr rfl; intro ρ _
    have hiff : Q ⊆ stars ρ ↔ ∀ i : Fin n, i ∈ Q → ρ i = none := by
      simp [Finset.subset_iff, stars]
    by_cases hs : Q ⊆ stars ρ
    · rw [ite_eq_left hs]
      unfold restrictPMF
      exact Finset.prod_congr rfl (fun i _ => by rw [ite_eq_left (hiff.mp hs i)])
    · rw [ite_eq_right hs]
      have hnot : ¬ ∀ i : Fin n, i ∈ Q → ρ i = none := fun hall => hs (hiff.mpr hall)
      push Not at hnot
      obtain ⟨i, hiQ, hine⟩ := hnot
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ite_eq_right (fun h => hine (h hiQ))]
  rw [hrew, ← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
    if (i ∈ Q → o = none) then coordPMF p o else 0)]
  have hterm : ∀ i : Fin n,
      ∑ o : Option Bool, (if (i ∈ Q → o = none) then coordPMF p o else 0) =
        if i ∈ Q then p else 1 := by
    intro i
    by_cases hi : i ∈ Q
    · rw [ite_eq_left hi, Fintype.sum_option, Fintype.sum_bool]; simp [hi, coordPMF]
    · rw [ite_eq_right hi]; simpa [hi] using sum_coordPMF p
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ Q)).card = Q.card := by
    congr 1; ext i; simp
  rw [hcard]

/-- Extracting the satisfying bit of term `β` at coordinate `v` (default `false`). -/
def termBit {n : ℕ} (β : Restriction n) (v : Fin n) : Bool :=
  (β v).getD false

/-- Combined satisfying bit assignment `σ` on `traceQueried tr`. -/
def traceTargetBits {n : ℕ} (F : CanonDNF n) : List (DNFTraceStep F.length n) → Fin n → Bool
  | [] => fun _ => false
  | (ℓ, Q, _) :: rest => fun v => if v ∈ Q then termBit (F.get ℓ) v else traceTargetBits F rest v

/-- Helper: if `ValidTraceOnRestr F ρ α used lo tr` holds with `restrDom α ⊆ used`,
then the sets `Q_i` are pairwise disjoint and contained in `stars ρ \ used`, and
`traceQueried tr` has cardinality `(traceSizes tr).sum`. -/
private theorem validTraceOnRestr_queried_props {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) :
    ∀ (tr : List (DNFTraceStep F.length n)) (α : Restriction n) (used : Finset (Fin n)) (lo : ℕ),
      restrDom α ⊆ used →
      ValidTraceOnRestr F ρ α used lo tr →
      traceQueried tr ⊆ stars ρ ∧ Disjoint (traceQueried tr) used ∧
        (traceQueried tr).card = (traceSizes tr).sum
  | [], _, _, _, _, _ => by simp [traceQueried, traceSizes]
  | (ℓ, Q, a) :: rest, α, used, lo, hdomα, hval => by
      obtain ⟨_, hQsub, _, _, _, _, hQeq, hrest⟩ := hval
      have hQstars : Q ⊆ stars ρ := by
        intro v hv
        rw [← hQeq] at hv
        have hst := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hαv : α v with
        | some b => simp [refineRestr, hαv] at hst
        | none => simpa [refineRestr, hαv] using hst
      have hQdisj : Disjoint Q used := by
        rw [Finset.disjoint_left]
        intro v hvQ hvu
        exact (Finset.mem_sdiff.mp (hQsub hvQ)).2 hvu
      have hdomα' : restrDom (overrideSet α Q a) ⊆ used ∪ restrDom (F.get ℓ) := by
        intro v hv
        have hv' : overrideSet α Q a v ≠ none := (Finset.mem_filter.mp hv).2
        by_cases hvQ : v ∈ Q
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQsub hvQ)).1
        · have hvα : α v ≠ none := by simpa [overrideSet, hvQ] using hv'
          exact Finset.mem_union_left _ (hdomα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvα⟩))
      obtain ⟨hr_stars, hr_disj, hr_card⟩ :=
        validTraceOnRestr_queried_props F ρ rest (overrideSet α Q a) (used ∪ restrDom (F.get ℓ))
          (ℓ.val + 1) hdomα' hrest
      have hQ_disj_rest : Disjoint Q (traceQueried rest) := by
        rw [Finset.disjoint_left]
        intro v hvQ hvR
        exact Finset.disjoint_left.mp hr_disj hvR
          (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQsub hvQ)).1)
      refine ⟨Finset.union_subset hQstars hr_stars, ?_, ?_⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨hQdisj, Finset.disjoint_of_subset_right Finset.subset_union_left hr_disj⟩
      · simp only [traceQueried, traceSizes, List.sum_cons]
        rw [Finset.card_union_of_disjoint hQ_disj_rest, hr_card]

/-- Helper: `(ValidTraceOnRestr ∧ σ ⊆ y)` implies `ValidTraceOnInput` on `completeAssign ρ y`. -/
private theorem validTraceOnInput_of_restr_and_bits {n : ℕ} (F : CanonDNF n) (ρ : Restriction n)
    (y : Fin n → Bool) :
    ∀ (tr : List (DNFTraceStep F.length n)) (α : Restriction n) (used : Finset (Fin n)) (lo : ℕ),
      restrDom α ⊆ used →
      ValidTraceOnRestr F ρ α used lo tr →
      (∀ v ∈ traceQueried tr, y v = traceTargetBits F tr v) →
      ValidTraceOnInput F (completeAssign ρ y) α tr
  | [], _, _, _, _, _, _ => trivial
  | (ℓ, Q, a) :: rest, α, used, lo, hdomα, hval, hy => by
      obtain ⟨_, hQsub, _, _, hbefore, hnf, hQeq, hrest⟩ := hval
      have hdomα' : restrDom (overrideSet α Q a) ⊆ used ∪ restrDom (F.get ℓ) := by
        intro v hv
        have hv' : overrideSet α Q a v ≠ none := (Finset.mem_filter.mp hv).2
        by_cases hvQ : v ∈ Q
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQsub hvQ)).1
        · have hvα : α v ≠ none := by simpa [overrideSet, hvQ] using hv'
          exact Finset.mem_union_left _ (hdomα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvα⟩))
      obtain ⟨_, hr_disj, _⟩ :=
        validTraceOnRestr_queried_props F ρ rest (overrideSet α Q a) (used ∪ restrDom (F.get ℓ))
          (ℓ.val + 1) hdomα' hrest
      have hQ_disj_rest : Disjoint Q (traceQueried rest) := by
        rw [Finset.disjoint_left]
        intro v hvQ hvR
        exact Finset.disjoint_left.mp hr_disj hvR
          (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQsub hvQ)).1)
      refine ⟨?_, ?_, ?_⟩
      · intro ℓ' hlt
        rw [← completeAssign_refineRestr]
        exact not_agreesWith_completeAssign_of_fals (hbefore ℓ' hlt) y
      · intro i b hbi
        rw [← completeAssign_refineRestr]
        cases hr : refineRestr α ρ i with
        | some b₂ =>
            by_cases hbb : b = b₂
            · simp [completeAssign, hr, hbb]
            · exfalso; exact hnf ⟨i, b, b₂, hbi, hr, hbb⟩
        | none =>
            have hiQ : i ∈ Q := by
              rw [← hQeq]
              refine Finset.mem_inter.mpr ⟨?_, by simp [stars, hr]⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              rw [hbi]; simp
            have hyi := hy i (Finset.mem_union_left _ hiQ)
            simp only [traceTargetBits, hiQ, ↓reduceIte, termBit, hbi, Option.getD_some] at hyi
            simp [completeAssign, hr, hyi]
      · refine validTraceOnInput_of_restr_and_bits F ρ y rest (overrideSet α Q a)
          (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) hdomα' hrest ?_
        intro v hvR
        have hv_notQ : v ∉ Q := Finset.disjoint_right.mp hQ_disj_rest hvR
        have hyv := hy v (Finset.mem_union_right _ hvR)
        simpa [traceTargetBits, hv_notQ] using hyv

/-- Exact count of Boolean assignments agreeing with `target` on `Q` is `2 ^ (n - Q.card)`. -/
private theorem card_agrees_on_finset {n : ℕ} (Q : Finset (Fin n)) (target : Fin n → Bool) :
    (Finset.univ.filter (fun y : Fin n → Bool => ∀ v ∈ Q, y v = target v)).card =
      2 ^ (n - Q.card) := by
  let e : {y : Fin n → Bool // ∀ v ∈ Q, y v = target v} ≃ ({v : Fin n // v ∉ Q} → Bool) :=
    { toFun := fun ⟨y, _⟩ ⟨v, _⟩ => y v
      invFun := fun g =>
        ⟨fun v => if hv : v ∈ Q then target v else g ⟨v, hv⟩, fun v hv => by simp [hv]⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; funext v
        by_cases hv : v ∈ Q
        · simp [hv, hy v hv]
        · simp [hv]
      right_inv := fun g => by funext ⟨v, hv⟩; simp [hv] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin] at hc
  simpa [Fintype.card_subtype] using hc

/-- **Per-Trace Coupling Bound (`Lemma 17` Step 1):**
For every trace `tr` with total step size `s = (traceSizes tr).sum` and every `p ∈ [0, 1]`,
`Pr_{ρ ~ R_p}[ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr] ≤ (2 * p)^s * muTrace F tr`. -/
theorem restrictProb_validTrace_le {n : ℕ} (F : CanonDNF n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (tr : List (DNFTraceStep F.length n)) :
    restrictProb p (fun ρ => ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr) ≤
      (2 * p) ^ (traceSizes tr).sum * muTrace F tr := by
  classical
  by_cases hcard : (traceQueried tr).card = (traceSizes tr).sum
  · let Qall := traceQueried tr
    let target := traceTargetBits F tr
    have hprob_y :
        (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
            (if ∀ v ∈ Qall, y v = target v then (1 : ℝ) else 0) =
          (2 : ℝ)⁻¹ ^ (traceSizes tr).sum := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_agrees_on_finset]
      have hQle : Qall.card ≤ n := (Finset.card_le_univ Qall).trans (by simp)
      have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - Qall.card) * (2 : ℝ) ^ Qall.card := by
        rw [← pow_add, Nat.sub_add_cancel hQle]
      rw [hcard] at hsplit ⊢
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2s : (0 : ℝ) < (2 : ℝ) ^ (traceSizes tr).sum := by positivity
      push_cast
      rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_eq_iff (ne_of_gt h2n), hsplit]
      field_simp [ne_of_gt h2s]
    have hstep1 :
        restrictProb p (fun ρ => ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr) =
          (2 : ℝ) ^ (traceSizes tr).sum *
            ∑ ρ : Restriction n, restrictPMF p ρ *
              ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
                if ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr ∧
                    (∀ v ∈ Qall, y v = target v) then (1 : ℝ) else 0) := by
      have hpull :
          ∑ ρ : Restriction n, restrictPMF p ρ *
              ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
                if ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr ∧
                    (∀ v ∈ Qall, y v = target v) then (1 : ℝ) else 0) =
            (2 : ℝ)⁻¹ ^ (traceSizes tr).sum *
              restrictProb p (fun ρ => ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr) := by
        unfold restrictProb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ρ _
        by_cases hV : ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr
        · simp only [hV, true_and, ↓reduceIte]
          rw [hprob_y, mul_comm]
        · simp only [hV, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      rw [hpull, ← mul_assoc, ← mul_pow]
      norm_num
    have hstep2 :
        ∑ ρ : Restriction n, restrictPMF p ρ *
            ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
              if ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr ∧
                  (∀ v ∈ Qall, y v = target v) then (1 : ℝ) else 0) ≤
          ∑ ρ : Restriction n, restrictPMF p ρ *
            ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
              if Qall ⊆ stars ρ ∧ ValidTraceOnInput F (completeAssign ρ y) emptyRestr tr
              then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum; intro ρ _
      apply mul_le_mul_of_nonneg_left _ (restrictPMF_nonneg hp0 hp1 ρ)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro y _
      split_ifs with h1 h2
      · exact le_refl 1
      · exfalso; apply h2
        have hdom : restrDom (emptyRestr : Restriction n) ⊆ ∅ := by
          intro v hv; simp [restrDom, emptyRestr] at hv
        exact ⟨(validTraceOnRestr_queried_props F ρ tr emptyRestr ∅ 0 hdom h1.1).1,
          validTraceOnInput_of_restr_and_bits F ρ y tr emptyRestr ∅ 0 hdom h1.1 h1.2⟩
      · norm_num
      · exact le_refl 0
    have hindep := restrict_completeAssign_independent p
      (fun S : Finset (Fin n) => Qall ⊆ S)
      (fun x : Fin n → Bool => ValidTraceOnInput F x emptyRestr tr)
    have hmu :
        (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            (if ValidTraceOnInput F x emptyRestr tr then (1 : ℝ) else 0) =
          muTrace F tr := by
      unfold muTrace
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hstep1]
    calc
      (2 : ℝ) ^ (traceSizes tr).sum *
          ∑ ρ : Restriction n, restrictPMF p ρ *
            ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
              if ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr ∧
                  (∀ v ∈ Qall, y v = target v) then (1 : ℝ) else 0)
          ≤ (2 : ℝ) ^ (traceSizes tr).sum *
              (restrictProb p (fun ρ => Qall ⊆ stars ρ) * muTrace F tr) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← hmu, ← hindep]
            exact hstep2
      _ = (2 * p) ^ (traceSizes tr).sum * muTrace F tr := by
            rw [restrictProb_subset_stars p Qall, hcard, mul_pow]; ring
  · have hzero : restrictProb p (fun ρ => ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr) = 0 := by
      unfold restrictProb
      apply Finset.sum_eq_zero; intro ρ _
      have hnot : ¬ ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr := by
        intro hval
        have hdom : restrDom (emptyRestr : Restriction n) ⊆ ∅ := by
          intro v hv; simp [restrDom, emptyRestr] at hv
        exact hcard (validTraceOnRestr_queried_props F ρ tr emptyRestr ∅ 0 hdom hval).2.2
      simp [hnot]
    rw [hzero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (muTrace_nonneg F tr)

/-- All strictly increasing index lists of length `r` in `Fin m` with entries `≥ lo`. -/
def incLists (m : ℕ) : ℕ → ℕ → Finset (List (Fin m))
  | _, 0 => {[]}
  | lo, r + 1 =>
      ((Finset.univ : Finset (Fin m)).filter (fun ℓ => lo ≤ ℓ.val)).biUnion fun ℓ =>
        (incLists m (ℓ.val + 1) r).image (fun tail => ℓ :: tail)

/-- Cardinality of `incLists m lo r` is at most `m ^ r`. -/
theorem card_incLists_le (m : ℕ) : ∀ (r lo : ℕ), (incLists m lo r).card ≤ m ^ r
  | 0, _ => by simp [incLists]
  | r + 1, lo => by
      unfold incLists
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ ℓ ∈ (Finset.univ : Finset (Fin m)).filter (fun ℓ => lo ≤ ℓ.val),
            ((incLists m (ℓ.val + 1) r).image (fun tail => ℓ :: tail)).card
            ≤ ∑ _ℓ ∈ (Finset.univ : Finset (Fin m)).filter (fun ℓ => lo ≤ ℓ.val), m ^ r := by
              apply Finset.sum_le_sum; intro ℓ _
              exact Finset.card_image_le.trans (card_incLists_le m r (ℓ.val + 1))
        _ ≤ m * m ^ r := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
        _ = m ^ (r + 1) := by rw [pow_succ']

/-- All candidate traces matching composition `cs` from `used` and index lower bound `lo`. -/
def validTracesAux {n : ℕ} (F : CanonDNF n) :
    Finset (Fin n) → ℕ → List ℕ → Finset (List (DNFTraceStep F.length n))
  | _, _, [] => {[]}
  | used, lo, s₁ :: rest =>
      ((Finset.univ : Finset (Fin F.length)).filter (fun ℓ => lo ≤ ℓ.val)).biUnion fun ℓ =>
        ((restrDom (F.get ℓ) \ used).powersetCard s₁).biUnion fun Q =>
          (supportedBools Q).biUnion fun a =>
            (validTracesAux F (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) rest).image
              (fun tail => (ℓ, Q, a) :: tail)

/-- Every trace satisfying `ValidTraceOnRestr` belongs to `validTracesAux`. -/
theorem mem_validTracesAux_of_valid {n : ℕ} (F : CanonDNF n) (ρ : Restriction n) :
    ∀ (tr : List (DNFTraceStep F.length n)) (α : Restriction n) (used : Finset (Fin n)) (lo : ℕ),
      ValidTraceOnRestr F ρ α used lo tr →
      tr ∈ validTracesAux F used lo (traceSizes tr)
  | [], _, _, _, _ => by simp [validTracesAux, traceSizes]
  | (ℓ, Q, a) :: rest, α, used, lo, hval => by
      obtain ⟨hlo, hQsub, _, ha, _, _, _, hrest⟩ := hval
      simp only [traceSizes, validTracesAux, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.mem_image]
      exact ⟨ℓ, hlo, Q, ⟨hQsub, rfl⟩, a, ha, rest,
        mem_validTracesAux_of_valid F ρ rest (overrideSet α Q a) (used ∪ restrDom (F.get ℓ))
          (ℓ.val + 1) hrest, rfl⟩

/-- Every trace in `validTracesAux F used lo cs` has `traceSizes tr = cs`. -/
theorem traceSizes_of_mem_validTracesAux {n : ℕ} (F : CanonDNF n) :
    ∀ (cs : List ℕ) (used : Finset (Fin n)) (lo : ℕ) (tr : List (DNFTraceStep F.length n)),
      tr ∈ validTracesAux F used lo cs → traceSizes tr = cs
  | [], _, _, tr, htr => by
      simp only [validTracesAux, Finset.mem_singleton] at htr; subst htr; rfl
  | s₁ :: rest, used, lo, tr, htr => by
      simp only [validTracesAux, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_powersetCard, Finset.mem_image] at htr
      obtain ⟨ℓ, _, Q, ⟨_, hQcard⟩, a, _, tail, htail, rfl⟩ := htr
      simp only [traceSizes, hQcard]
      rw [traceSizes_of_mem_validTracesAux F rest _ _ tail htail]

/-- Deterministic history-dependent strategy choosing `(Q_i, a_i)` from the prefix of term indices. -/
abbrev DNFStrategy (m n : ℕ) := List (Fin m) → Finset (Fin n) × (Fin n → Bool)

/-- Apply strategy `strat` to an index list `ls` starting after prefix `pref`. -/
def applyStrat {m n : ℕ} (strat : DNFStrategy m n) :
    List (Fin m) → List (Fin m) → List (DNFTraceStep m n)
  | _, [] => []
  | pref, ℓ :: rest =>
      let qa := strat (pref ++ [ℓ])
      (ℓ, qa.1, qa.2) :: applyStrat strat (pref ++ [ℓ]) rest

/-- Product of binomial choices `∏ C(|V_{ℓ_i} \ used_i|, s_i)` along `(cs, ls)`. -/
def prodChoose {n : ℕ} (F : CanonDNF n) : Finset (Fin n) → List ℕ → List (Fin F.length) → ℕ
  | _, [], _ => 1
  | _, _ :: _, [] => 0
  | used, s₁ :: rest, ℓ :: ls =>
      Nat.choose (restrDom (F.get ℓ) \ used).card s₁ *
        prodChoose F (used ∪ restrDom (F.get ℓ)) rest ls

/-- Union of variable domains `V_{ℓ_1} ∪ ... ∪ V_{ℓ_r}` for an index list `ls`. -/
def unionVarsOfList {n : ℕ} (F : CanonDNF n) : List (Fin F.length) → Finset (Fin n)
  | [] => ∅
  | ℓ :: ls => restrDom (F.get ℓ) ∪ unionVarsOfList F ls

/-- Strategy `strat` chooses valid `Q_i ⊆ V_{ℓ_i} \ used_i` whenever `prodChoose ≠ 0`. -/
def ValidStratOn {n : ℕ} (F : CanonDNF n) (strat : DNFStrategy F.length n) :
    Finset (Fin n) → List ℕ → List (Fin F.length) → List (Fin F.length) → Prop
  | _, [], _, _ => True
  | _, _ :: _, _, [] => True
  | used, s₁ :: rest, pref, ℓ :: ls =>
      (s₁ ≤ (restrDom (F.get ℓ) \ used).card →
        (strat (pref ++ [ℓ])).1 ⊆ restrDom (F.get ℓ) \ used ∧
        (strat (pref ++ [ℓ])).1.card = s₁ ∧
        (strat (pref ++ [ℓ])).2 ∈ supportedBools (strat (pref ++ [ℓ])).1) ∧
      ValidStratOn F strat (used ∪ restrDom (F.get ℓ)) rest (pref ++ [ℓ]) ls

/-- Vandermonde inequality: `C(a, s₁) * C(b, s₂) ≤ C(a + b, s₁ + s₂)`. -/
theorem choose_mul_choose_le : ∀ (a b s₁ s₂ : ℕ),
    Nat.choose a s₁ * Nat.choose b s₂ ≤ Nat.choose (a + b) (s₁ + s₂)
  | 0, b, 0, s₂ => by simp
  | 0, b, _ + 1, s₂ => by simp
  | a + 1, b, 0, s₂ => by
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact Nat.choose_le_choose s₂ (Nat.le_add_left b (a + 1))
  | a + 1, b, s₁ + 1, s₂ => by
      have h1 := choose_mul_choose_le a b s₁ s₂
      have h2 := choose_mul_choose_le a b (s₁ + 1) s₂
      have hadd1 : a + 1 + b = (a + b) + 1 := by omega
      have hadd2 : s₁ + 1 + s₂ = (s₁ + s₂) + 1 := by omega
      rw [hadd1, hadd2, Nat.choose_succ_succ a s₁, Nat.choose_succ_succ (a + b) (s₁ + s₂), add_mul]
      exact Nat.add_le_add h1 (by simpa [Nat.succ_add] using h2)

/-- `prodChoose F used cs ls ≤ Nat.choose ((unionVarsOfList F ls \ used).card) cs.sum`. -/
theorem prodChoose_le_choose_union {n : ℕ} (F : CanonDNF n) :
    ∀ (cs : List ℕ) (ls : List (Fin F.length)) (used : Finset (Fin n)),
      prodChoose F used cs ls ≤ Nat.choose ((unionVarsOfList F ls \ used).card) cs.sum
  | [], _, _ => by simp [prodChoose]
  | _ :: _, [], _ => by simp [prodChoose]
  | s₁ :: rest, ℓ :: ls, used => by
      simp only [prodChoose, unionVarsOfList, List.sum_cons]
      have ih := prodChoose_le_choose_union F rest ls (used ∪ restrDom (F.get ℓ))
      have hcard :
          (restrDom (F.get ℓ) \ used).card +
              (unionVarsOfList F ls \ (used ∪ restrDom (F.get ℓ))).card =
            ((restrDom (F.get ℓ) ∪ unionVarsOfList F ls) \ used).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp; tauto
        · rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; exact h2.2.2 h1.1
      calc
        Nat.choose (restrDom (F.get ℓ) \ used).card s₁ *
            prodChoose F (used ∪ restrDom (F.get ℓ)) rest ls
            ≤ Nat.choose (restrDom (F.get ℓ) \ used).card s₁ *
                Nat.choose (unionVarsOfList F ls \ (used ∪ restrDom (F.get ℓ))).card rest.sum :=
              Nat.mul_le_mul_left _ ih
        _ ≤ Nat.choose ((restrDom (F.get ℓ) \ used).card +
              (unionVarsOfList F ls \ (used ∪ restrDom (F.get ℓ))).card) (s₁ + rest.sum) :=
              choose_mul_choose_le _ _ _ _
        _ = Nat.choose (((restrDom (F.get ℓ) ∪ unionVarsOfList F ls) \ used).card)
              (s₁ + rest.sum) := by rw [hcard]

/-- Helper: sum over a `biUnion` is at most the double sum when summands are nonnegative. -/
private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ x ∈ t a ∪ s'.biUnion t, f x ≤
          ∑ x ∈ t a, f x + ∑ x ∈ s'.biUnion t, f x := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
        have hinter : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
        linarith
      linarith

/-- **Backward Optimal-Strategy Extraction (`Lemma 17` Step 2):**
For any composition `cs` and any nonnegative weight function `w` on traces, there exists a
deterministic history-dependent strategy `strat` pulling all `(Q_i, a_i)` maximizations outside
the sum over increasing index sequences `ls ∈ incLists F.length lo cs.length`. -/
theorem exists_optimal_dnf_strategy {n : ℕ} (F : CanonDNF n) :
    ∀ (cs : List ℕ) (used : Finset (Fin n)) (lo : ℕ) (pref : List (Fin F.length))
      (w : List (DNFTraceStep F.length n) → ℝ),
      (∀ tr, 0 ≤ w tr) →
      ∃ strat : DNFStrategy F.length n,
        (∀ ls ∈ incLists F.length lo cs.length, ValidStratOn F strat used cs pref ls) ∧
        ∑ tr ∈ validTracesAux F used lo cs, w tr ≤
          (2 : ℝ) ^ cs.sum *
            ∑ ls ∈ incLists F.length lo cs.length,
              (prodChoose F used cs ls : ℝ) * w (applyStrat strat pref ls)
  | [], used, lo, pref, w, _ => by
      refine ⟨fun _ => (∅, fun _ => false), fun _ _ => trivial, ?_⟩
      simp [validTracesAux, incLists, prodChoose, applyStrat]
  | s₁ :: rest, used, lo, pref, w, hw => by
      classical
      have hih_each :
          ∀ (ℓ : Fin F.length) (Q : Finset (Fin n)) (a : Fin n → Bool),
            ∃ strat' : DNFStrategy F.length n,
              (∀ ls' ∈ incLists F.length (ℓ.val + 1) rest.length,
                ValidStratOn F strat' (used ∪ restrDom (F.get ℓ)) rest (pref ++ [ℓ]) ls') ∧
              ∑ tail ∈ validTracesAux F (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) rest,
                  w ((ℓ, Q, a) :: tail) ≤
                (2 : ℝ) ^ rest.sum *
                  ∑ ls' ∈ incLists F.length (ℓ.val + 1) rest.length,
                    (prodChoose F (used ∪ restrDom (F.get ℓ)) rest ls' : ℝ) *
                      w ((ℓ, Q, a) :: applyStrat strat' (pref ++ [ℓ]) ls') := by
        intro ℓ Q a
        exact exists_optimal_dnf_strategy F rest (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1)
          (pref ++ [ℓ]) (fun tail => w ((ℓ, Q, a) :: tail)) (fun tail => hw _)
      choose subStrat hsub_valid hsub_bound using hih_each
      let pairsOf : Fin F.length → Finset (Finset (Fin n) × (Fin n → Bool)) := fun ℓ =>
        ((restrDom (F.get ℓ) \ used).powersetCard s₁).biUnion fun Q =>
          (supportedBools Q).image (fun a => (Q, a))
      let scoreOf : Fin F.length → Finset (Fin n) × (Fin n → Bool) → ℝ := fun ℓ qa =>
        ∑ ls' ∈ incLists F.length (ℓ.val + 1) rest.length,
          (prodChoose F (used ∪ restrDom (F.get ℓ)) rest ls' : ℝ) *
            w ((ℓ, qa.1, qa.2) :: applyStrat (subStrat ℓ qa.1 qa.2) (pref ++ [ℓ]) ls')
      let bestQA : Fin F.length → Finset (Fin n) × (Fin n → Bool) := fun ℓ =>
        if hne : (pairsOf ℓ).Nonempty then
          Classical.choose (Finset.exists_max_image (pairsOf ℓ) (scoreOf ℓ) hne)
        else (∅, fun _ => false)
      have hbest_mem : ∀ ℓ : Fin F.length, s₁ ≤ (restrDom (F.get ℓ) \ used).card →
          bestQA ℓ ∈ pairsOf ℓ ∧ ∀ qa ∈ pairsOf ℓ, scoreOf ℓ qa ≤ scoreOf ℓ (bestQA ℓ) := by
        intro ℓ hle
        obtain ⟨Q₀, hQ₀sub, hQ₀card⟩ := Finset.exists_subset_card_eq hle
        have hne : (pairsOf ℓ).Nonempty := by
          refine ⟨(Q₀, fun _ => false), ?_⟩
          simp only [pairsOf, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
          exact ⟨Q₀, ⟨hQ₀sub, hQ₀card⟩, fun _ => false,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, rfl⟩
        have hspec := Classical.choose_spec (Finset.exists_max_image (pairsOf ℓ) (scoreOf ℓ) hne)
        simpa only [bestQA, dite_eq_left hne] using hspec
      let strat : DNFStrategy F.length n := fun hist =>
        if hist.length = pref.length + 1 then
          match hist[pref.length]? with
          | some ℓ => bestQA ℓ
          | none => (∅, fun _ => false)
        else
          match hist[pref.length]? with
          | some ℓ => subStrat ℓ (bestQA ℓ).1 (bestQA ℓ).2 hist
          | none => (∅, fun _ => false)
      have hstrat_head : ∀ ℓ : Fin F.length, strat (pref ++ [ℓ]) = bestQA ℓ := by
        intro ℓ
        simp only [strat, List.length_append, List.length_singleton, ↓reduceIte,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have hstrat_tail : ∀ (ℓ : Fin F.length) (extra : List (Fin F.length)),
          extra ≠ [] →
          strat ((pref ++ [ℓ]) ++ extra) = subStrat ℓ (bestQA ℓ).1 (bestQA ℓ).2 ((pref ++ [ℓ]) ++ extra) := by
        intro ℓ extra hex
        have hlen : ((pref ++ [ℓ]) ++ extra).length ≠ pref.length + 1 := by
          have : 0 < extra.length := List.length_pos_iff.mpr hex
          simp; omega
        have hget : ((pref ++ [ℓ]) ++ extra)[pref.length]? = some ℓ := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
          simp
        change (if ((pref ++ [ℓ]) ++ extra).length = pref.length + 1 then _ else _) = _
        rw [ite_eq_right hlen, hget]
      have happly_eq : ∀ (ℓ : Fin F.length) (ls' : List (Fin F.length)),
          applyStrat strat (pref ++ [ℓ]) ls' =
            applyStrat (subStrat ℓ (bestQA ℓ).1 (bestQA ℓ).2) (pref ++ [ℓ]) ls' := by
        intro ℓ ls'
        have hgen : ∀ (mid : List (Fin F.length)) (rest' : List (Fin F.length)),
            applyStrat strat ((pref ++ [ℓ]) ++ mid) rest' =
              applyStrat (subStrat ℓ (bestQA ℓ).1 (bestQA ℓ).2) ((pref ++ [ℓ]) ++ mid) rest' := by
          intro mid rest'
          induction rest' generalizing mid with
          | nil => rfl
          | cons ℓ' tail ih =>
              simp only [applyStrat]
              have h1 : ((pref ++ [ℓ]) ++ mid) ++ [ℓ'] = (pref ++ [ℓ]) ++ (mid ++ [ℓ']) := by
                simp [List.append_assoc]
              rw [h1, hstrat_tail ℓ (mid ++ [ℓ']) (by simp)]
              congr 1
              exact ih (mid ++ [ℓ'])
        simpa using hgen [] ls'
      have hvalid_tail : ∀ (ℓ : Fin F.length) (used' : Finset (Fin n)) (cs' : List ℕ)
          (mid ls' : List (Fin F.length)),
          ValidStratOn F (subStrat ℓ (bestQA ℓ).1 (bestQA ℓ).2) used' cs' ((pref ++ [ℓ]) ++ mid) ls' →
          ValidStratOn F strat used' cs' ((pref ++ [ℓ]) ++ mid) ls' := by
        intro ℓ used' cs'
        induction cs' generalizing used' with
        | nil => intro _ _ _; trivial
        | cons s₂ r₂ ih =>
            intro mid ls' hv
            cases ls' with
            | nil => trivial
            | cons ℓ' tail =>
                obtain ⟨h1, h2⟩ := hv
                have heq1 : ((pref ++ [ℓ]) ++ mid) ++ [ℓ'] = (pref ++ [ℓ]) ++ (mid ++ [ℓ']) := by
                  simp [List.append_assoc]
                refine ⟨?_, ?_⟩
                · rw [heq1, hstrat_tail ℓ (mid ++ [ℓ']) (by simp)]
                  simpa [heq1] using h1
                · rw [heq1]
                  exact ih (used' ∪ restrDom (F.get ℓ')) (mid ++ [ℓ']) tail (by simpa [heq1] using h2)
      refine ⟨strat, ?_, ?_⟩
      · intro ls hls
        simp only [List.length_cons, incLists, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image] at hls
        obtain ⟨ℓ, _, ls', hls', rfl⟩ := hls
        refine ⟨?_, ?_⟩
        · intro hle
          rw [hstrat_head ℓ]
          have hmem := (hbest_mem ℓ hle).1
          simp only [pairsOf, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hmem
          obtain ⟨Q, ⟨hQsub, hQcard⟩, a, ha, heq⟩ := hmem
          rw [← heq]; exact ⟨hQsub, hQcard, ha⟩
        · have hv := hsub_valid ℓ (bestQA ℓ).1 (bestQA ℓ).2 ls' hls'
          simpa using hvalid_tail ℓ (used ∪ restrDom (F.get ℓ)) rest [] ls' (by simpa using hv)
      · have hlhs_le :
            ∑ tr ∈ validTracesAux F used lo (s₁ :: rest), w tr ≤
              ∑ ℓ ∈ (Finset.univ : Finset (Fin F.length)).filter (fun ℓ => lo ≤ ℓ.val),
                ∑ Q ∈ (restrDom (F.get ℓ) \ used).powersetCard s₁,
                  ∑ a ∈ supportedBools Q,
                    ∑ tail ∈ validTracesAux F (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) rest,
                      w ((ℓ, Q, a) :: tail) := by
          rw [validTracesAux]
          refine (sum_biUnion_le_of_nonneg _ _ w hw).trans ?_
          apply Finset.sum_le_sum; intro ℓ _
          refine (sum_biUnion_le_of_nonneg _ _ w hw).trans ?_
          apply Finset.sum_le_sum; intro Q _
          refine (sum_biUnion_le_of_nonneg _ _ w hw).trans ?_
          apply Finset.sum_le_sum; intro a _
          rw [Finset.sum_image]
          intro x _ y _ heq; exact (List.cons.inj heq).2
        have hstep_ℓ : ∀ ℓ ∈ (Finset.univ : Finset (Fin F.length)).filter (fun ℓ => lo ≤ ℓ.val),
            ∑ Q ∈ (restrDom (F.get ℓ) \ used).powersetCard s₁,
                ∑ a ∈ supportedBools Q,
                  ∑ tail ∈ validTracesAux F (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) rest,
                    w ((ℓ, Q, a) :: tail) ≤
              (2 : ℝ) ^ (s₁ + rest.sum) *
                ∑ ls' ∈ incLists F.length (ℓ.val + 1) rest.length,
                  (prodChoose F used (s₁ :: rest) (ℓ :: ls') : ℝ) *
                    w (applyStrat strat pref (ℓ :: ls')) := by
          intro ℓ _
          by_cases hle : s₁ ≤ (restrDom (F.get ℓ) \ used).card
          · obtain ⟨_, hmax⟩ := hbest_mem ℓ hle
            have hinner :
                ∑ Q ∈ (restrDom (F.get ℓ) \ used).powersetCard s₁,
                    ∑ a ∈ supportedBools Q,
                      ∑ tail ∈ validTracesAux F (used ∪ restrDom (F.get ℓ)) (ℓ.val + 1) rest,
                        w ((ℓ, Q, a) :: tail) ≤
                  ∑ Q ∈ (restrDom (F.get ℓ) \ used).powersetCard s₁,
                    ∑ _a ∈ supportedBools Q, (2 : ℝ) ^ rest.sum * scoreOf ℓ (bestQA ℓ) := by
              apply Finset.sum_le_sum; intro Q hQ
              apply Finset.sum_le_sum; intro a ha
              refine (hsub_bound ℓ Q a).trans ?_
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply hmax (Q, a)
              simp only [pairsOf, Finset.mem_biUnion, Finset.mem_image]
              exact ⟨Q, hQ, a, ha, rfl⟩
            have hconst :
                ∑ Q ∈ (restrDom (F.get ℓ) \ used).powersetCard s₁,
                    ∑ _a ∈ supportedBools Q, (2 : ℝ) ^ rest.sum * scoreOf ℓ (bestQA ℓ) =
                  (2 : ℝ) ^ (s₁ + rest.sum) *
                    ((Nat.choose (restrDom (F.get ℓ) \ used).card s₁ : ℝ) *
                      scoreOf ℓ (bestQA ℓ)) := by
              have hQsum : ∀ Q ∈ (restrDom (F.get ℓ) \ used).powersetCard s₁,
                  ∑ _a ∈ supportedBools Q, ((2 : ℝ) ^ rest.sum * scoreOf ℓ (bestQA ℓ)) =
                    (2 : ℝ) ^ s₁ * ((2 : ℝ) ^ rest.sum * scoreOf ℓ (bestQA ℓ)) := by
                intro Q hQ
                rw [Finset.sum_const, nsmul_eq_mul, card_supportedBools,
                  (Finset.mem_powersetCard.mp hQ).2]
                push_cast; rfl
              rw [Finset.sum_congr rfl hQsum, Finset.sum_const, Finset.card_powersetCard,
                nsmul_eq_mul, pow_add]
              ring
            refine hinner.trans (le_of_eq ?_)
            rw [hconst]
            congr 1
            dsimp only [scoreOf]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ls' _
            simp only [prodChoose, Nat.cast_mul, applyStrat, hstrat_head ℓ, happly_eq ℓ ls']
            ring
          · have hempty : (restrDom (F.get ℓ) \ used).powersetCard s₁ = ∅ := by
              ext Q; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
              intro hsub hcard
              exact hle (hcard ▸ Finset.card_le_card hsub)
            rw [hempty, Finset.sum_empty]
            apply mul_nonneg (by positivity)
            apply Finset.sum_nonneg; intro ls' _
            exact mul_nonneg (Nat.cast_nonneg _) (hw _)
        have hrhs_eq :
            ∑ ls ∈ incLists F.length lo (s₁ :: rest).length,
                (prodChoose F used (s₁ :: rest) ls : ℝ) * w (applyStrat strat pref ls) =
              ∑ ℓ ∈ (Finset.univ : Finset (Fin F.length)).filter (fun ℓ => lo ≤ ℓ.val),
                ∑ ls' ∈ incLists F.length (ℓ.val + 1) rest.length,
                  (prodChoose F used (s₁ :: rest) (ℓ :: ls') : ℝ) *
                    w (applyStrat strat pref (ℓ :: ls')) := by
          simp only [List.length_cons, incLists]
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro ℓ _
            rw [Finset.sum_image]
            intro a _ b _ heq; exact (List.cons.inj heq).2
          · intro ℓ₁ _ ℓ₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x h1 h2
            obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨t₂, _, hcons⟩ := Finset.mem_image.mp h2
            exact hne (List.cons.inj hcons).1.symm
        calc
          ∑ tr ∈ validTracesAux F used lo (s₁ :: rest), w tr
              ≤ ∑ ℓ ∈ (Finset.univ : Finset (Fin F.length)).filter (fun ℓ => lo ≤ ℓ.val),
                  (2 : ℝ) ^ (s₁ + rest.sum) *
                    ∑ ls' ∈ incLists F.length (ℓ.val + 1) rest.length,
                      (prodChoose F used (s₁ :: rest) (ℓ :: ls') : ℝ) *
                        w (applyStrat strat pref (ℓ :: ls')) :=
                hlhs_le.trans (Finset.sum_le_sum hstep_ℓ)
          _ = (2 : ℝ) ^ (s₁ :: rest).sum *
                ∑ ls ∈ incLists F.length lo (s₁ :: rest).length,
                  (prodChoose F used (s₁ :: rest) ls : ℝ) * w (applyStrat strat pref ls) := by
                rw [← Finset.mul_sum, hrhs_eq, List.sum_cons]

/-- **Observation 1 (`Lemma 17` Disjointness):** For any deterministic strategy `strat`, each
input `x : Fin n → Bool` satisfies `ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls)` for
at most one strictly increasing `ls ∈ incLists F.length 0 r`. -/
theorem validTraceOnInput_strategy_unique {n : ℕ} (F : CanonDNF n) (strat : DNFStrategy F.length n)
    (x : Fin n → Bool) :
    ∀ (r : ℕ) (pref : List (Fin F.length)) (α : Restriction n) (ls₁ ls₂ : List (Fin F.length)),
      ls₁.length = r → ls₂.length = r →
      ValidTraceOnInput F x α (applyStrat strat pref ls₁) →
      ValidTraceOnInput F x α (applyStrat strat pref ls₂) →
      ls₁ = ls₂
  | 0, _, _, ls₁, ls₂, h1, h2, _, _ => by
      cases ls₁ <;> cases ls₂ <;> simp_all
  | r + 1, pref, α, ls₁, ls₂, h1, h2, hv1, hv2 => by
      cases ls₁ with
      | nil => simp at h1
      | cons ℓ₁ t₁ =>
          cases ls₂ with
          | nil => simp at h2
          | cons ℓ₂ t₂ =>
              simp only [applyStrat, ValidTraceOnInput] at hv1 hv2
              have hℓ : ℓ₁ = ℓ₂ := by
                apply Fin.ext
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact hv2.1 ℓ₁ hlt hv1.2.1
                · exact hv1.1 ℓ₂ hgt hv2.2.1
              subst hℓ
              congr 1
              exact validTraceOnInput_strategy_unique F strat x r (pref ++ [ℓ₁])
                (overrideSet α (strat (pref ++ [ℓ₁])).1 (strat (pref ++ [ℓ₁])).2) t₁ t₂
                (by simpa using h1) (by simpa using h2) hv1.2.2 hv2.2.2

/-- Total probability `∑ ls, muTrace F (applyStrat strat [] ls) ≤ 1` for any strategy. -/
theorem sum_muTrace_strategy_le_one {n : ℕ} (F : CanonDNF n) (strat : DNFStrategy F.length n)
    (r : ℕ) :
    ∑ ls ∈ incLists F.length 0 r, muTrace F (applyStrat strat [] ls) ≤ 1 := by
  classical
  have hlen : ∀ ls ∈ incLists F.length 0 r, ls.length = r := by
    intro ls hls
    clear strat
    induction r generalizing ls with
    | zero =>
        simp only [incLists, Finset.mem_singleton] at hls; subst hls; rfl
    | succ k ih =>
        have hgen : ∀ (lo : ℕ) (ls' : List (Fin F.length)),
            ls' ∈ incLists F.length lo (k + 1) → ls'.length = k + 1 := by
          intro lo ls' hls'
          have haux : ∀ (j lo' : ℕ) (u : List (Fin F.length)),
              u ∈ incLists F.length lo' j → u.length = j := by
            intro j
            induction j with
            | zero => intro _ u hu; simp [incLists] at hu; subst hu; rfl
            | succ j' ihj =>
                intro lo' u hu
                simp only [incLists, Finset.mem_biUnion, Finset.mem_image] at hu
                obtain ⟨ℓ, _, t, ht, rfl⟩ := hu
                simp [ihj (ℓ.val + 1) t ht]
          exact haux (k + 1) lo ls' hls'
        exact hgen 0 ls hls
  unfold muTrace
  rw [← Finset.mul_sum]
  have hcards :
      ∑ ls ∈ incLists F.length 0 r,
          ((Finset.univ.filter (fun x : Fin n → Bool =>
            ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls))).card : ℝ) ≤
        (2 : ℝ) ^ n := by
    have hnat :
        ∑ ls ∈ incLists F.length 0 r,
            (Finset.univ.filter (fun x : Fin n → Bool =>
              ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls))).card ≤ 2 ^ n := by
      rw [← Finset.card_biUnion]
      · exact (Finset.card_le_univ _).trans (by rw [card_boolFun])
      · intro ls₁ h1 ls₂ h2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne (validTraceOnInput_strategy_unique F strat x r [] emptyRestr ls₁ ls₂
          (hlen ls₁ h1) (hlen ls₂ h2)
          (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2)
    exact_mod_cast hnat
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ ls ∈ incLists F.length 0 r,
        ((Finset.univ.filter (fun x : Fin n → Bool =>
          ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls))).card : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hcards (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- **Observation 2 (`Lemma 17` Satisfying-Assignment Density Bound):**
If `strat` satisfies `ValidStratOn F strat ∅ cs [] ls` with `prodChoose F ∅ cs ls ≠ 0`, then
every variable in `unionVarsOfList F ls` is uniquely forced by the first term mentioning it,
so `muTrace F (applyStrat strat [] ls) ≤ (2 : ℝ)⁻¹ ^ (unionVarsOfList F ls).card`. -/
theorem muTrace_le_inv_two_pow_union {n : ℕ} (F : CanonDNF n) (strat : DNFStrategy F.length n)
    (cs : List ℕ) (ls : List (Fin F.length)) (hlen : ls.length = cs.length)
    (hvalid : ValidStratOn F strat ∅ cs [] ls) (hnz : prodChoose F ∅ cs ls ≠ 0) :
    muTrace F (applyStrat strat [] ls) ≤ (2 : ℝ)⁻¹ ^ (unionVarsOfList F ls).card := by
  classical
  have hforced :
      ∀ (cs' : List ℕ) (ls' : List (Fin F.length)) (used : Finset (Fin n)) (α : Restriction n)
        (pref : List (Fin F.length)),
        ls'.length = cs'.length →
        restrDom α ⊆ used →
        ValidStratOn F strat used cs' pref ls' →
        prodChoose F used cs' ls' ≠ 0 →
        ∃ target : Fin n → Bool, ∀ x : Fin n → Bool,
          ValidTraceOnInput F x α (applyStrat strat pref ls') →
          ∀ v ∈ unionVarsOfList F ls' \ used, x v = target v := by
    intro cs'
    induction cs' with
    | nil =>
        intro ls' used α pref hlen' _ _ _
        cases ls' with
        | nil => exact ⟨fun _ => false, fun _ _ v hv => by simp [unionVarsOfList] at hv⟩
        | cons _ _ => simp at hlen'
    | cons s₁ rest ih =>
        intro ls' used α pref hlen' hdomα hv hnz'
        cases ls' with
        | nil => simp at hlen'
        | cons ℓ tail =>
            simp only [prodChoose] at hnz'
            have hch_nz : Nat.choose (restrDom (F.get ℓ) \ used).card s₁ ≠ 0 :=
              left_ne_zero_of_mul hnz'
            have hrest_nz : prodChoose F (used ∪ restrDom (F.get ℓ)) rest tail ≠ 0 :=
              right_ne_zero_of_mul hnz'
            have hle : s₁ ≤ (restrDom (F.get ℓ) \ used).card := by
              by_contra hlt
              exact hch_nz (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
            obtain ⟨hstep, hrest_v⟩ := hv
            obtain ⟨hQsub, _, _⟩ := hstep hle
            have hdomα' : restrDom (overrideSet α (strat (pref ++ [ℓ])).1 (strat (pref ++ [ℓ])).2) ⊆
                used ∪ restrDom (F.get ℓ) := by
              intro v hv'
              have hne' : overrideSet α (strat (pref ++ [ℓ])).1 (strat (pref ++ [ℓ])).2 v ≠ none :=
                (Finset.mem_filter.mp hv').2
              by_cases hvQ : v ∈ (strat (pref ++ [ℓ])).1
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQsub hvQ)).1
              · have hvα : α v ≠ none := by simpa [overrideSet, hvQ] using hne'
                exact Finset.mem_union_left _ (hdomα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvα⟩))
            obtain ⟨target', htarget'⟩ := ih tail (used ∪ restrDom (F.get ℓ))
              (overrideSet α (strat (pref ++ [ℓ])).1 (strat (pref ++ [ℓ])).2)
              (pref ++ [ℓ]) (by simpa using hlen') hdomα' hrest_v hrest_nz
            refine ⟨fun v => if v ∈ restrDom (F.get ℓ) \ used then termBit (F.get ℓ) v else target' v,
              fun x hx v hv => ?_⟩
            simp only [applyStrat, ValidTraceOnInput] at hx
            simp only [unionVarsOfList, Finset.mem_sdiff, Finset.mem_union] at hv
            by_cases hvℓ : v ∈ restrDom (F.get ℓ)
            · have hv_sdiff : v ∈ restrDom (F.get ℓ) \ used :=
                Finset.mem_sdiff.mpr ⟨hvℓ, hv.2⟩
              simp only [hv_sdiff, ↓reduceIte]
              have hαv : α v = none := by
                by_contra hne
                exact hv.2 (hdomα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
              cases hFv : F.get ℓ v with
              | none =>
                  have hne_none := (Finset.mem_filter.mp hvℓ).2
                  exact absurd hFv hne_none
              | some b =>
                  have hag := hx.2.1 v b hFv
                  simp only [completeAssign, hαv, Option.getD_none] at hag
                  unfold termBit; rw [hFv, Option.getD_some, hag]
            · have hv_not : v ∉ restrDom (F.get ℓ) \ used := fun h => hvℓ (Finset.mem_sdiff.mp h).1
              simp only [hv_not, ↓reduceIte]
              have hv_tail : v ∈ unionVarsOfList F tail := by
                rcases hv.1 with h1 | h2
                · exact absurd h1 hvℓ
                · exact h2
              exact htarget' x hx.2.2 v (Finset.mem_sdiff.mpr
                ⟨hv_tail, fun h => by
                  rcases Finset.mem_union.mp h with hu | hl
                  · exact hv.2 hu
                  · exact hvℓ hl⟩)
  have hdom0 : restrDom (emptyRestr : Restriction n) ⊆ ∅ := by
    intro v hv; simp [restrDom, emptyRestr] at hv
  obtain ⟨target, htarget⟩ := hforced cs ls ∅ emptyRestr [] hlen hdom0 hvalid hnz
  let U := unionVarsOfList F ls
  have hsub :
      Finset.univ.filter (fun x : Fin n → Bool =>
          ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls)) ⊆
        Finset.univ.filter (fun x : Fin n → Bool => ∀ v ∈ U, x v = target v) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    exact htarget x (Finset.mem_filter.mp hx).2 v (by simpa [U] using hv)
  have hcard :
      (Finset.univ.filter (fun x : Fin n → Bool =>
          ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls))).card ≤ 2 ^ (n - U.card) := by
    exact (Finset.card_le_card hsub).trans (le_of_eq (card_agrees_on_finset U target))
  have hUle : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
  have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - U.card) * (2 : ℝ) ^ U.card := by
    rw [← pow_add, Nat.sub_add_cancel hUle]
  unfold muTrace
  calc
    (2 : ℝ)⁻¹ ^ n *
        ((Finset.univ.filter (fun x : Fin n → Bool =>
          ValidTraceOnInput F x emptyRestr (applyStrat strat [] ls))).card : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n - U.card) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hcard
    _ = (2 : ℝ)⁻¹ ^ U.card := by
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h2U : (0 : ℝ) < (2 : ℝ) ^ U.card := by positivity
          rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_eq_iff (ne_of_gt h2n), hsplit]
          field_simp [ne_of_gt h2U]

/-- Elementary binomial-exponential inequality: `C(k, s) ≤ (e * k / s) ^ s` for `1 ≤ s`. -/
theorem choose_le_exp_div_pow (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose k s : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hdesc : (Nat.factorial s : ℝ) * (Nat.choose k s : ℝ) ≤ (k : ℝ) ^ s := by
    have h1 : Nat.factorial s * Nat.choose k s = Nat.descFactorial k s :=
      (Nat.descFactorial_eq_factorial_mul_choose k s).symm
    have h2 : Nat.descFactorial k s ≤ k ^ s := Nat.descFactorial_le_pow k s
    exact_mod_cast h1.le.trans h2
  have hexp_term : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ Real.exp (s : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 1)
    have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
    have hsingle : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤
        ∑ i ∈ Finset.range (s + 1), (s : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (s : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
    exact hsingle.trans hsum
  have hexp_eq : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
  have hch_le : (Nat.choose k s : ℝ) ≤ (k : ℝ) ^ s / (Nat.factorial s : ℝ) := by
    rw [le_div_iff₀ hfact_pos, mul_comm]; exact hdesc
  calc
    (Nat.choose k s : ℝ) ≤ (k : ℝ) ^ s / (Nat.factorial s : ℝ) := hch_le
    _ = ((k : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) := by
          rw [div_pow]; field_simp [ne_of_gt hs_pos, ne_of_gt hfact_pos]
    _ ≤ ((k : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ s := by
          rw [← hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * (k : ℝ) / (s : ℝ)) ^ s := by
          rw [← mul_pow]; congr 1; ring

/-- **Lemma 17 (Rossman 2019, Convexity Switching Lemma for Unbounded-Width Size-`m` DNFs):**
For every canonical DNF `F` with `1 ≤ F.length`, every `p ∈ [0, 1]`, and every `s ≥ 1`,
`Pr_{ρ ~ R_p}[(sizeDNFCDT F ρ).depth = s] ≤ (8 e p log₂(e m)) ^ s`.
The proof invokes the nonnegative-exponent repair of Lemma 12 (`lemma12_convexity_subdist`)
so width-1 terms (`ln 2 < 1`) are handled without gap. -/
theorem rossman19_lemma17_size_dnf_switching {n : ℕ} (F : CanonDNF n) (hm : 1 ≤ F.length)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : ℕ} (hs : 1 ≤ s) :
    restrictProb p (fun ρ => (sizeDNFCDT F ρ).depth = s) ≤
      (8 * Real.exp 1 * p * Real.logb 2 (Real.exp 1 * (F.length : ℝ))) ^ s := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hm_pos : (0 : ℝ) < (F.length : ℝ) := by exact_mod_cast hm
  have hln2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcomp_bound :
      ∀ cs ∈ compositions s,
        ∑ tr ∈ validTracesAux F ∅ 0 cs, muTrace F tr ≤
          (2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s := by
    intro cs hcs
    obtain ⟨hcs_pos, hcs_sum⟩ := mem_compositions_spec s cs hcs
    have hlen_le_s : cs.length ≤ s := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
            intro h
            have ha := h a (List.mem_cons_self ..)
            have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
            simp; omega
      exact (h1 cs hcs_pos).trans (le_of_eq hcs_sum)
    obtain ⟨strat, hstrat_valid, hstrat_le⟩ :=
      exists_optimal_dnf_strategy F cs ∅ 0 [] (muTrace F) (muTrace_nonneg F)
    rw [hcs_sum] at hstrat_le
    let I := incLists F.length 0 cs.length
    have hlen_I : ∀ ls ∈ I, ls.length = cs.length := by
      intro ls hls
      have haux : ∀ (j lo : ℕ) (u : List (Fin F.length)),
          u ∈ incLists F.length lo j → u.length = j := by
        intro j
        induction j with
        | zero => intro _ u hu; simp [incLists] at hu; subst hu; rfl
        | succ j' ihj =>
            intro lo u hu
            simp only [incLists, Finset.mem_biUnion, Finset.mem_image] at hu
            obtain ⟨ℓ, _, t, ht, rfl⟩ := hu
            simp [ihj (ℓ.val + 1) t ht]
      exact haux cs.length 0 ls hls
    let μ : List (Fin F.length) → ℝ := fun ls =>
      if prodChoose F ∅ cs ls = 0 then 0 else muTrace F (applyStrat strat [] ls)
    let t : List (Fin F.length) → ℝ := fun ls =>
      ((unionVarsOfList F ls).card : ℝ) * Real.log 2
    have hμ_nn : ∀ ls ∈ I, 0 ≤ μ ls := by
      intro ls _; dsimp only [μ]; split_ifs
      · exact le_refl 0
      · exact muTrace_nonneg F _
    have ht_nn : ∀ ls ∈ I, 0 ≤ t ls := fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hln2_pos)
    have hμ_sum : ∑ ls ∈ I, μ ls ≤ 1 := by
      calc
        ∑ ls ∈ I, μ ls
            ≤ ∑ ls ∈ I, muTrace F (applyStrat strat [] ls) := by
              apply Finset.sum_le_sum; intro ls _
              dsimp only [μ]; split_ifs
              · exact muTrace_nonneg F _
              · exact le_refl _
        _ ≤ 1 := sum_muTrace_strategy_le_one F strat cs.length
    let M : ℝ := (F.length : ℝ) ^ s
    have hM1 : 1 ≤ M := by
      dsimp only [M]
      exact one_le_pow₀ (by exact_mod_cast hm)
    have hexp_sum : ∑ ls ∈ I, Real.exp (t ls) * μ ls ≤ M := by
      have hterm : ∀ ls ∈ I, Real.exp (t ls) * μ ls ≤ 1 := by
        intro ls hls
        dsimp only [t, μ]
        split_ifs with hnz
        · simp
        · have hmu := muTrace_le_inv_two_pow_union F strat cs ls (hlen_I ls hls)
            (hstrat_valid ls hls) hnz
          have hexp2 : Real.exp (((unionVarsOfList F ls).card : ℝ) * Real.log 2) =
              (2 : ℝ) ^ (unionVarsOfList F ls).card := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [hexp2]
          calc
            (2 : ℝ) ^ (unionVarsOfList F ls).card * muTrace F (applyStrat strat [] ls)
                ≤ (2 : ℝ) ^ (unionVarsOfList F ls).card *
                    (2 : ℝ)⁻¹ ^ (unionVarsOfList F ls).card :=
                  mul_le_mul_of_nonneg_left hmu (by positivity)
            _ = 1 := by rw [← mul_pow]; norm_num
      calc
        ∑ ls ∈ I, Real.exp (t ls) * μ ls
            ≤ ∑ _ls ∈ I, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (I.card : ℝ) := by simp
        _ ≤ (F.length : ℝ) ^ cs.length := by
              exact_mod_cast card_incLists_le F.length cs.length 0
        _ ≤ (F.length : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast hm) hlen_le_s
    have hlem12 := lemma12_convexity_subdist I hμ_nn hμ_sum ht_nn
      (by exact_mod_cast hs : (1 : ℝ) ≤ (s : ℝ)) hM1 hexp_sum
    have hlogM : (1 / (s : ℝ)) * Real.log M + 1 = Real.log (Real.exp 1 * (F.length : ℝ)) := by
      dsimp only [M]
      rw [Real.log_pow, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hm_pos),
        Real.log_exp]
      field_simp [ne_of_gt hs_pos]; ring
    rw [hlogM] at hlem12
    have hchoose_bound :
        ∑ ls ∈ I, (prodChoose F ∅ cs ls : ℝ) * muTrace F (applyStrat strat [] ls) ≤
          (Real.exp 1 / Real.log 2) ^ s * ∑ ls ∈ I, (t ls / (s : ℝ)) ^ (s : ℝ) * μ ls := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro ls _
      dsimp only [μ, t]
      by_cases hnz : prodChoose F ∅ cs ls = 0
      · simp [hnz]
      · simp only [hnz, ↓reduceIte]
        have hpc : (prodChoose F ∅ cs ls : ℝ) ≤
            (Nat.choose (unionVarsOfList F ls).card s : ℝ) := by
          have := prodChoose_le_choose_union F cs ls ∅
          rw [Finset.sdiff_empty, hcs_sum] at this
          exact_mod_cast this
        have hch := choose_le_exp_div_pow (unionVarsOfList F ls).card hs
        have hrewrite :
            (Real.exp 1 * ((unionVarsOfList F ls).card : ℝ) / (s : ℝ)) ^ s =
              (Real.exp 1 / Real.log 2) ^ s *
                (((unionVarsOfList F ls).card : ℝ) * Real.log 2 / (s : ℝ)) ^ (s : ℝ) := by
          rw [Real.rpow_natCast, ← mul_pow]
          congr 1; field_simp [ne_of_gt hln2_pos, ne_of_gt hs_pos]
        have hmu_nn := muTrace_nonneg F (applyStrat strat [] ls)
        calc
          (prodChoose F ∅ cs ls : ℝ) * muTrace F (applyStrat strat [] ls)
              ≤ (Real.exp 1 * ((unionVarsOfList F ls).card : ℝ) / (s : ℝ)) ^ s *
                  muTrace F (applyStrat strat [] ls) :=
                mul_le_mul_of_nonneg_right (hpc.trans hch) hmu_nn
          _ = (Real.exp 1 / Real.log 2) ^ s *
                ((((unionVarsOfList F ls).card : ℝ) * Real.log 2 / (s : ℝ)) ^ (s : ℝ) *
                  muTrace F (applyStrat strat [] ls)) := by
                rw [hrewrite, mul_assoc]
    have hlem12_nat :
        ∑ ls ∈ I, (t ls / (s : ℝ)) ^ (s : ℝ) * μ ls ≤
          (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s := by
      simpa [Real.rpow_natCast] using hlem12
    calc
      ∑ tr ∈ validTracesAux F ∅ 0 cs, muTrace F tr
          ≤ (2 : ℝ) ^ s *
              ∑ ls ∈ I, (prodChoose F ∅ cs ls : ℝ) * muTrace F (applyStrat strat [] ls) := hstrat_le
      _ ≤ (2 : ℝ) ^ s * ((Real.exp 1 / Real.log 2) ^ s *
            ∑ ls ∈ I, (t ls / (s : ℝ)) ^ (s : ℝ) * μ ls) :=
            mul_le_mul_of_nonneg_left hchoose_bound (by positivity)
      _ ≤ (2 : ℝ) ^ s * ((Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hlem12_nat (by positivity)
      _ = (2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s := by ring
  have hsub_ev :
      ∀ ρ : Restriction n, (sizeDNFCDT F ρ).depth = s →
        ∃ cs ∈ compositions s, ∃ tr ∈ validTracesAux F ∅ 0 cs,
          ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr := by
    intro ρ hd
    obtain ⟨cs, hcs, tr, hsz, hval⟩ := rossman19_lemma16_unpack F ρ hs hd
    refine ⟨cs, hcs, tr, ?_, hval⟩
    rw [← hsz]
    exact mem_validTracesAux_of_valid F ρ tr emptyRestr ∅ 0 hval
  have h1 := restrictProb_mono hp0 hp1 hsub_ev
  have h2 := restrictProb_exists_le_sum hp0 hp1 (compositions s)
    (fun cs ρ => ∃ tr ∈ validTracesAux F ∅ 0 cs, ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr)
  have h3 :
      ∑ cs ∈ compositions s,
          restrictProb p (fun ρ => ∃ tr ∈ validTracesAux F ∅ 0 cs,
            ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr) ≤
        ∑ cs ∈ compositions s,
          (2 * p) ^ s * ((2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s) := by
    apply Finset.sum_le_sum; intro cs hcs
    have hcs_sum : cs.sum = s := (mem_compositions_spec s cs hcs).2
    calc
      restrictProb p (fun ρ => ∃ tr ∈ validTracesAux F ∅ 0 cs,
            ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr)
          ≤ ∑ tr ∈ validTracesAux F ∅ 0 cs,
              restrictProb p (fun ρ => ValidTraceOnRestr F ρ emptyRestr ∅ 0 tr) :=
            restrictProb_exists_le_sum hp0 hp1 (validTracesAux F ∅ 0 cs) _
      _ ≤ ∑ tr ∈ validTracesAux F ∅ 0 cs, (2 * p) ^ s * muTrace F tr := by
            apply Finset.sum_le_sum; intro tr htr
            have hsz := traceSizes_of_mem_validTracesAux F cs ∅ 0 tr htr
            simpa [hsz, hcs_sum] using restrictProb_validTrace_le F hp0 hp1 tr
      _ = (2 * p) ^ s * ∑ tr ∈ validTracesAux F ∅ 0 cs, muTrace F tr := by
            rw [← Finset.mul_sum]
      _ ≤ (2 * p) ^ s * ((2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s) :=
            mul_le_mul_of_nonneg_left (hcomp_bound cs hcs) (by positivity)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (F.length : ℝ)) := by
    apply Real.log_nonneg
    have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hm1 : (1 : ℝ) ≤ (F.length : ℝ) := by exact_mod_cast hm
    nlinarith
  calc
    restrictProb p (fun ρ => (sizeDNFCDT F ρ).depth = s)
        ≤ ∑ cs ∈ compositions s,
            (2 * p) ^ s * ((2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
              (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s) := (h1.trans h2).trans h3
    _ = ((compositions s).card : ℝ) *
          ((2 * p) ^ s * ((2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ s *
          ((2 * p) ^ s * ((2 : ℝ) ^ s * (Real.exp 1 / Real.log 2) ^ s *
            (Real.log (Real.exp 1 * (F.length : ℝ))) ^ s)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_compositions_le s)
          positivity
    _ = (8 * Real.exp 1 * p * Real.logb 2 (Real.exp 1 * (F.length : ℝ))) ^ s := by
          unfold Real.logb
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1; ring

/-- **Corollary 18 (Rossman 2019, Size-`m` DNF Criticality):**
Every size-`m` DNF formula (`1 ≤ F.length`) is `16 * e * log₂(e * m)`-critical. -/
theorem rossman19_cor18_size_dnf_criticality {n : ℕ} (F : DNF n) (hm : 1 ≤ F.length) :
    IsCritical (DNF.eval F) (16 * Real.exp 1 * Real.logb 2 (Real.exp 1 * (F.length : ℝ))) := by
  let L : ℝ := Real.logb 2 (Real.exp 1 * (F.length : ℝ))
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hm1 : (1 : ℝ) ≤ (F.length : ℝ) := by exact_mod_cast hm
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]; unfold Real.logb
    rw [le_div_iff₀ hln2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by nlinarith)
  have hlam_ge1 : 1 ≤ 16 * Real.exp 1 * L := by nlinarith
  refine ⟨hlam_ge1, fun p hp0 hp1 t => ?_⟩
  cases t with
  | zero => simpa using restrictProb_le_one hp0 hp1 _
  | succ t' =>
      let t : ℕ := t' + 1
      by_cases hbig : 1 ≤ p * (16 * Real.exp 1 * L)
      · exact (restrictProb_le_one hp0 hp1 _).trans (one_le_pow₀ hbig)
      · push Not at hbig
        let F' := normDNF F
        by_cases hF'0 : F'.length = 0
        · have hconst : DNF.eval F = fun _ => false := by
            funext x
            rw [← canonDNFEval_normDNF F x]
            change canonDNFEval F' x = false
            cases hnil : F' with
            | nil => simp [canonDNFEval]
            | cons _ _ => simp [hnil] at hF'0
          rw [hconst]
          have hprob0 : restrictProb p (fun ρ =>
              t ≤ dtDepth (restrictBool (fun _ : Fin n → Bool => false) ρ)) = 0 := by
            classical
            unfold restrictProb
            apply Finset.sum_eq_zero; intro ρ _
            have hd0 : dtDepth (restrictBool (fun _ : Fin n → Bool => false) ρ) = 0 := by
              exact Nat.eq_zero_of_le_zero (dtDepth_le_of_eval (t := .leaf false) rfl)
            have hnot : ¬ (t ≤ dtDepth (restrictBool (fun _ : Fin n → Bool => false) ρ)) := by
              omega
            simp [hnot]
          rw [hprob0]; positivity
        · have hm' : 1 ≤ F'.length := Nat.pos_of_ne_zero hF'0
          have hm'_le : (F'.length : ℝ) ≤ (F.length : ℝ) := by
            exact_mod_cast normDNF_length_le F
          have hL'_le : Real.logb 2 (Real.exp 1 * (F'.length : ℝ)) ≤ L := by
            dsimp only [L]; unfold Real.logb
            apply div_le_div_of_nonneg_right _ (le_of_lt hln2_pos)
            exact Real.log_le_log (by positivity) (by nlinarith)
          let r : ℝ := 8 * Real.exp 1 * p * L
          have hr0 : 0 ≤ r := by dsimp only [r]; positivity
          have hr_half : r ≤ 1 / 2 := by dsimp only [r]; linarith
          have hCDT_le_n : ∀ ρ : Restriction n, (sizeDNFCDT F' ρ).depth ≤ n := by
            intro ρ
            have haux : ∀ (fuel : ℕ) (ρ' : Restriction n),
                (stars ρ').card ≤ fuel → (sizeDNFCDTAux fuel F' ρ').depth ≤ (stars ρ').card := by
              intro fuel
              induction fuel with
              | zero =>
                  intro ρ' _
                  simp only [sizeDNFCDTAux]; split_ifs <;> simp [DTree.depth]
              | succ fl ih =>
                  intro ρ' hfl
                  simp only [sizeDNFCDTAux]
                  split_ifs
                  · simp [DTree.depth]
                  · cases hfu : firstUnfalsified F' ρ' with
                    | none => simp [DTree.depth]
                    | some ℓ =>
                        let Q := (restrDom (F'.get ℓ) ∩ stars ρ').sort (· ≤ ·)
                        have hQnd : Q.Nodup := Finset.sort_nodup _ (r := (· ≤ ·))
                        have hQsub : ∀ v ∈ Q, ρ' v = none := by
                          intro v hv
                          have hv' := (Finset.mem_sort (r := (· ≤ ·))).mp hv
                          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv').2).2
                        have hbr : ∀ (vs : List (Fin n)) (r' : Restriction n),
                            vs.Nodup → (∀ v ∈ vs, r' v = none) →
                            (∀ a : Fin n → Bool,
                              (sizeDNFCDTAux fl F' (overrideList r' vs a)).depth ≤
                                (stars (overrideList r' vs a)).card) →
                            (branchOnVars vs (fun ρ'' => sizeDNFCDTAux fl F' ρ'') r').depth ≤
                              (stars r').card := by
                          intro vs
                          induction vs with
                          | nil =>
                              intro r' _ _ hcont
                              simpa [branchOnVars, overrideList] using hcont (fun _ => false)
                          | cons v vs' ihv =>
                              intro r' hnd hsub hcont
                              simp only [List.nodup_cons] at hnd
                              simp only [branchOnVars, DTree.depth]
                              have hv_none : r' v = none := hsub v (List.mem_cons_self ..)
                              have hsub_b : ∀ b : Bool, ∀ w ∈ vs', Function.update r' v (some b) w = none := by
                                intro b w hw
                                have hne : w ≠ v := fun h => hnd.1 (h ▸ hw)
                                rw [Function.update_of_ne hne]; exact hsub w (List.mem_cons_of_mem v hw)
                              have hst_b : ∀ b : Bool, (stars (Function.update r' v (some b))).card + 1 =
                                  (stars r').card := by
                                intro b
                                have heq : stars (Function.update r' v (some b)) = (stars r').erase v := by
                                  ext i
                                  simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and,
                                    Finset.mem_erase]
                                  by_cases hi : i = v
                                  · subst hi; simp
                                  · simp [hi]
                                rw [heq]
                                exact Finset.card_erase_add_one
                                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_none⟩)
                              have hlo := ihv (Function.update r' v (some false)) hnd.2 (hsub_b false)
                                (fun a => by
                                  have h1 := hcont (Function.update a v false)
                                  have hfold : overrideList r' (v :: vs') (Function.update a v false) =
                                      overrideList (Function.update r' v (some false)) vs' a := by
                                    funext i; rw [overrideList_apply, overrideList_apply]
                                    by_cases hi : i ∈ vs'
                                    · have hne : i ≠ v := fun h => hnd.1 (h ▸ hi)
                                      simp [hi, hne]
                                    · by_cases hiv : i = v
                                      · subst hiv; simp [hi]
                                      · simp [hi, hiv]
                                  rwa [hfold] at h1)
                              have hhi := ihv (Function.update r' v (some true)) hnd.2 (hsub_b true)
                                (fun a => by
                                  have h1 := hcont (Function.update a v true)
                                  have hfold : overrideList r' (v :: vs') (Function.update a v true) =
                                      overrideList (Function.update r' v (some true)) vs' a := by
                                    funext i; rw [overrideList_apply, overrideList_apply]
                                    by_cases hi : i ∈ vs'
                                    · have hne : i ≠ v := fun h => hnd.1 (h ▸ hi)
                                      simp [hi, hne]
                                    · by_cases hiv : i = v
                                      · subst hiv; simp [hi]
                                      · simp [hi, hiv]
                                  rwa [hfold] at h1)
                              have h1 := hst_b false
                              have h2 := hst_b true
                              omega
                        apply hbr Q ρ' hQnd hQsub
                        intro a
                        have hQne : 1 ≤ Q.length := by
                          have hne : (restrDom (F'.get ℓ) ∩ stars ρ').Nonempty :=
                            inter_stars_nonempty_of_not_sat_not_fals
                              (fun h => by rename_i hns; exact hns ⟨F'.get ℓ, List.get_mem F' ℓ, h⟩)
                              (firstUnfalsified_some hfu).1
                          rw [Finset.length_sort]; exact Finset.card_pos.mpr hne
                        have hsc := stars_card_overrideList hQnd hQsub a
                        exact ih (overrideList ρ' Q a) (by omega)
            exact (haux (stars ρ).card ρ (le_refl _)).trans ((Finset.card_le_univ _).trans (by simp))
          have heval_eq : DNF.eval F = canonDNFEval F' :=
            funext (fun x => (canonDNFEval_normDNF F x).symm)
          rw [heval_eq]
          have hsub : ∀ ρ : Restriction n,
              t ≤ dtDepth (restrictBool (canonDNFEval F') ρ) →
                ∃ s ∈ Finset.Icc t n, (sizeDNFCDT F' ρ).depth = s := by
            intro ρ hle
            exact ⟨(sizeDNFCDT F' ρ).depth,
              Finset.mem_Icc.mpr ⟨hle.trans (dtDepth_restrictBool_le_sizeDNFCDT F' ρ), hCDT_le_n ρ⟩,
              rfl⟩
          have hsum_geom : ∑ s ∈ Finset.Icc t n, r ^ s ≤ 2 * r ^ t := by
            have hshift : ∑ s ∈ Finset.Icc t n, r ^ s =
                r ^ t * ∑ j ∈ Finset.range (n + 1 - t), r ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun s _ => s - t) ?_ ?_ ?_ ?_
              · intro s hs; simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega
              · intro s₁ h1 s₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
              · intro j hj; simp only [Finset.mem_range] at hj
                exact ⟨j + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro s hs; simp only [Finset.mem_Icc] at hs
                rw [← pow_add, Nat.add_sub_of_le hs.1]
            rw [hshift, mul_comm]
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 t)
            have hle_half : ∑ j ∈ Finset.range (n + 1 - t), r ^ j ≤
                ∑ j ∈ Finset.range (n + 1 - t), ((1 : ℝ) / 2) ^ j :=
              Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ hr0 hr_half j)
            have hhalf_le2 : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j ≤ 2 := by
              intro k
              have heq : ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ k := by
                induction k with
                | zero => norm_num
                | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
              rw [heq]
              have h2nn : (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ k := by positivity
              linarith
            exact hle_half.trans (hhalf_le2 _)
          calc
            restrictProb p (fun ρ => t ≤ dtDepth (restrictBool (canonDNFEval F') ρ))
                ≤ ∑ s ∈ Finset.Icc t n, restrictProb p (fun ρ => (sizeDNFCDT F' ρ).depth = s) :=
                  (restrictProb_mono hp0 hp1 hsub).trans
                    (restrictProb_exists_le_sum hp0 hp1 (Finset.Icc t n) _)
            _ ≤ ∑ s ∈ Finset.Icc t n, r ^ s := by
                  apply Finset.sum_le_sum; intro s hs
                  have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
                  have h17 := rossman19_lemma17_size_dnf_switching F' hm' hp0 hp1 hs1
                  have hbase : 8 * Real.exp 1 * p * Real.logb 2 (Real.exp 1 * (F'.length : ℝ)) ≤ r := by
                    dsimp only [r]
                    exact mul_le_mul_of_nonneg_left hL'_le (by positivity)
                  exact h17.trans (pow_le_pow_left₀ (by
                    have hL'_nn : 0 ≤ Real.logb 2 (Real.exp 1 * (F'.length : ℝ)) := by
                      unfold Real.logb
                      apply div_nonneg _ (le_of_lt hln2_pos)
                      apply Real.log_nonneg
                      have : (1 : ℝ) ≤ (F'.length : ℝ) := by exact_mod_cast hm'
                      nlinarith
                    positivity) hbase s)
            _ ≤ 2 * r ^ t := hsum_geom
            _ ≤ (2 * r) ^ t := by
                  have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
                    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos t')
                    simpa using this
                  have hmul := mul_le_mul_of_nonneg_right h2t (pow_nonneg hr0 t)
                  rw [← mul_pow] at hmul
                  exact hmul
            _ = (p * (16 * Real.exp 1 * L)) ^ t := by dsimp only [r]; congr 1; ring

/-- **Corollary 18 Dual (Size-`m` CNF Criticality):**
Every size-`m` CNF formula (`1 ≤ F.length`) is `16 * e * log₂(e * m)`-critical. -/
theorem rossman19_cor18_size_cnf_criticality {n : ℕ} (F : CNF n) (hm : 1 ≤ F.length) :
    IsCritical (CNF.eval F) (16 * Real.exp 1 * Real.logb 2 (Real.exp 1 * (F.length : ℝ))) := by
  have hm' : 1 ≤ F.negToDNF.length := by simpa using hm
  have hdnf := rossman19_cor18_size_dnf_criticality F.negToDNF hm'
  rw [CNF.length_negToDNF] at hdnf
  refine ⟨hdnf.1, fun p hp0 hp1 t => ?_⟩
  have heq :
      restrictProb p (fun ρ => t ≤ dtDepth (restrictBool (CNF.eval F) ρ)) =
        restrictProb p (fun ρ => t ≤ dtDepth (restrictBool (DNF.eval F.negToDNF) ρ)) := by
    have hfun : ∀ ρ : Restriction n,
        dtDepth (restrictBool (CNF.eval F) ρ) =
          dtDepth (restrictBool (DNF.eval F.negToDNF) ρ) := by
      intro ρ
      have hneg : restrictBool (DNF.eval F.negToDNF) ρ =
          fun x => !(restrictBool (CNF.eval F) ρ x) := by
        funext x; simp [restrictBool, CNF.eval_negToDNF]
      rw [hneg, dtDepth_neg]
    simp_rw [hfun]
  rw [heq]
  exact hdnf.2 p hp0 hp1 t

/-! ## Section 3: Appendix A Entropy Bound (`Theorem 31`) and Sharpness Witness -/

/-- **Elementary Gibbs Entropy Inequality:**
For any finite index set `I`, nonnegative weights `p : I → ℝ` with total mass `P = ∑ i ∈ I, p i > 0`,
`∑ i ∈ I.filter (fun i => 0 < p i), p i * log₂(1 / p i) ≤ P * log₂(I.card / P)`. -/
theorem gibbs_entropy_bound {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℝ)
    (hnn : ∀ i ∈ I, 0 ≤ p i) (hP : 0 < ∑ i ∈ I, p i) :
    ∑ i ∈ I.filter (fun i => 0 < p i), p i * Real.logb 2 (1 / p i) ≤
      (∑ i ∈ I, p i) * Real.logb 2 ((I.card : ℝ) / (∑ i ∈ I, p i)) := by
  let P : ℝ := ∑ i ∈ I, p i
  let Ipos := I.filter (fun i => 0 < p i)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hIpos_ne : Ipos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : P = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hnot : ¬ (0 < p i) := by
        intro hp
        have hm : i ∈ Ipos := Finset.mem_filter.mpr ⟨hi, hp⟩
        rw [hempty] at hm; simp at hm
      exact le_antisymm (not_lt.mp hnot) (hnn i hi)
    linarith
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by
    have : 0 < I.card := Finset.card_pos.mpr (hIpos_ne.mono (Finset.filter_subset _ _))
    exact_mod_cast this
  have hP_pos : 0 < P := hP
  have hP_eq : ∑ i ∈ Ipos, p i = P := by
    dsimp only [Ipos, P]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i hi
    by_cases hp : 0 < p i
    · simp [hp]
    · simp [le_antisymm (not_lt.mp hp) (hnn i hi)]
  have hlog_sum :
      ∑ i ∈ Ipos, p i * Real.log ((P / (I.card : ℝ)) / p i) ≤ 0 := by
    calc
      ∑ i ∈ Ipos, p i * Real.log ((P / (I.card : ℝ)) / p i)
          ≤ ∑ i ∈ Ipos, p i * ((P / (I.card : ℝ)) / p i - 1) := by
            apply Finset.sum_le_sum; intro i hi
            have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (div_pos hP_pos hcard_pos) hpi))
              (le_of_lt hpi)
      _ = ∑ i ∈ Ipos, (P / (I.card : ℝ) - p i) := by
            apply Finset.sum_congr rfl; intro i hi
            have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
            field_simp [ne_of_gt hpi]
      _ = (Ipos.card : ℝ) * (P / (I.card : ℝ)) - P := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hP_eq]
      _ ≤ (I.card : ℝ) * (P / (I.card : ℝ)) - P := by
            have hcle : (Ipos.card : ℝ) ≤ (I.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            have hdiv_nn : 0 ≤ P / (I.card : ℝ) := le_of_lt (div_pos hP_pos hcard_pos)
            nlinarith
      _ = 0 := by field_simp [ne_of_gt hcard_pos]; ring
  have hrew :
      ∑ i ∈ Ipos, p i * Real.log ((P / (I.card : ℝ)) / p i) =
        (∑ i ∈ Ipos, p i * Real.log (1 / p i)) - P * Real.log ((I.card : ℝ) / P) := by
    have hterm : ∀ i ∈ Ipos,
        p i * Real.log ((P / (I.card : ℝ)) / p i) =
          p i * Real.log (1 / p i) - p i * Real.log ((I.card : ℝ) / P) := by
      intro i hi
      have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
      rw [Real.log_div (ne_of_gt (div_pos hP_pos hcard_pos)) (ne_of_gt hpi),
        Real.log_div (ne_of_gt hP_pos) (ne_of_gt hcard_pos),
        Real.log_div (by norm_num) (ne_of_gt hpi), Real.log_one,
        Real.log_div (ne_of_gt hcard_pos) (ne_of_gt hP_pos)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_eq]
  have hln_bound :
      ∑ i ∈ Ipos, p i * Real.log (1 / p i) ≤ P * Real.log ((I.card : ℝ) / P) := by linarith
  unfold Real.logb
  have hdiv :
      ∑ i ∈ Ipos, p i * (Real.log (1 / p i) / Real.log 2) =
        (∑ i ∈ Ipos, p i * Real.log (1 / p i)) / Real.log 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hdiv, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hln_bound (le_of_lt hln2)

/-- First-witness function `F̃(x) ∈ Fin (F.length + 1)`: index of the first satisfied term of `F`,
or `F.length` if `F` is falsified on `x`. -/
def firstWitness {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) : Fin (F.length + 1) :=
  match (List.finRange F.length).find? (fun ℓ => decide (agreesWith (F.get ℓ) x)) with
  | some ℓ => ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  | none => ⟨F.length, Nat.lt_succ_self F.length⟩

/-- If `firstWitness F x = ⟨ℓ, _⟩` with `ℓ < F.length`, then `x` satisfies term `ℓ`. -/
theorem firstWitness_sat {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) {ℓ : Fin F.length}
    (h : (firstWitness F x).val = ℓ.val) : agreesWith (F.get ℓ) x := by
  unfold firstWitness at h
  cases hf : (List.finRange F.length).find? (fun j => decide (agreesWith (F.get j) x)) with
  | none => rw [hf] at h; simp at h; omega
  | some j =>
      rw [hf] at h
      have hj : j = ℓ := Fin.ext (by simpa using h)
      subst hj
      simpa using List.find?_some hf

/-- If `x` satisfies term `ℓ`, then `(firstWitness F x).val ≤ ℓ.val`. -/
theorem firstWitness_le_of_sat {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) {ℓ : Fin F.length}
    (hsat : agreesWith (F.get ℓ) x) : (firstWitness F x).val ≤ ℓ.val := by
  unfold firstWitness
  cases hf : (List.finRange F.length).find? (fun j => decide (agreesWith (F.get j) x)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf ℓ (List.mem_finRange ℓ)
      exact hnone (by simpa using hsat)
  | some j =>
      by_contra hgt
      push Not at hgt
      obtain ⟨_, i, hi, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
      have hi_eq : i = j.val := by
        have : (List.finRange F.length)[i]'hi = ⟨i, by simpa using hi⟩ := by simp
        rw [this] at hget; exact congrArg Fin.val hget
      have hlti : ℓ.val < i := by
        have hjv : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (F.length + 1)).val = j.val := rfl
        omega
      have hnot := hbefore ℓ.val hlti
      have hget' : (List.finRange F.length)[ℓ.val]'(by omega) = ℓ := by simp
      rw [hget'] at hnot
      simp at hnot
      exact hnot (by simpa using hsat)

/-- `canonDNFEval F x = true` iff `(firstWitness F x).val < F.length`. -/
theorem canonDNFEval_eq_true_iff_firstWitness_lt {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) :
    canonDNFEval F x = true ↔ (firstWitness F x).val < F.length := by
  constructor
  · intro hx
    simp only [canonDNFEval, decide_eq_true_eq] at hx
    obtain ⟨β, hβF, hag⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hβF
    exact lt_of_le_of_lt (firstWitness_le_of_sat F x (ℓ := ⟨i, hi⟩) hag) hi
  · intro hlt
    simp only [canonDNFEval, decide_eq_true_eq]
    exact ⟨F.get ⟨(firstWitness F x).val, hlt⟩, List.get_mem F _,
      firstWitness_sat F x (ℓ := ⟨(firstWitness F x).val, hlt⟩) rfl⟩

/-- Directed sensitivity `S_<(F̃, x) = |{i : F̃(x) < F̃(x ⊕ e_i)}|`. -/
def sLt {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    (firstWitness F x).val < (firstWitness F (flipBit x i)).val)).card

/-- Average directed sensitivity `AS_<(F̃) = 𝔼_x[S_<(F̃, x)]`. -/
noncomputable def asLt {n : ℕ} (F : CanonDNF n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (sLt F x : ℝ)

/-- Average sensitivity is at most twice `asLt F`. -/
theorem avgSens_le_two_mul_asLt {n : ℕ} (F : CanonDNF n) :
    avgSens (canonDNFEval F) ≤ 2 * asLt F := by
  rw [avgSens_eq_two_mul_true_sens]
  unfold asLt
  have hle :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => canonDNFEval F x = true),
          (pointSens (canonDNFEval F) x : ℝ) ≤
        ∑ x : Fin n → Bool, (sLt F x : ℝ) := by
    calc
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => canonDNFEval F x = true),
          (pointSens (canonDNFEval F) x : ℝ)
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => canonDNFEval F x = true),
              (sLt F x : ℝ) := by
            apply Finset.sum_le_sum; intro x hx
            have hxtrue : canonDNFEval F x = true := (Finset.mem_filter.mp hx).2
            have hlt : (firstWitness F x).val < F.length :=
              (canonDNFEval_eq_true_iff_firstWitness_lt F x).mp hxtrue
            have hsub :
                Finset.univ.filter (fun i : Fin n =>
                    canonDNFEval F (flipBit x i) ≠ canonDNFEval F x) ⊆
                  Finset.univ.filter (fun i : Fin n =>
                    (firstWitness F x).val < (firstWitness F (flipBit x i)).val) := by
              intro i hi
              have hne : canonDNFEval F (flipBit x i) ≠ true := by
                have := (Finset.mem_filter.mp hi).2; rwa [hxtrue] at this
              have hge : F.length ≤ (firstWitness F (flipBit x i)).val := by
                by_contra hlt'
                exact hne ((canonDNFEval_eq_true_iff_firstWitness_lt F _).mpr (Nat.lt_of_not_ge hlt'))
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ x : Fin n → Bool, (sLt F x : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ n)
  linarith

/-- Pointwise bound: on fiber `F̃(x) = ℓ`, `sLt F x ≤ (restrDom (F.get ℓ)).card`. -/
theorem sLt_le_term_width {n : ℕ} (F : CanonDNF n) (x : Fin n → Bool) {ℓ : Fin F.length}
    (h : (firstWitness F x).val = ℓ.val) :
    sLt F x ≤ (restrDom (F.get ℓ)).card := by
  have hsat := firstWitness_sat F x h
  have hsub :
      Finset.univ.filter (fun i : Fin n =>
          (firstWitness F x).val < (firstWitness F (flipBit x i)).val) ⊆
        restrDom (F.get ℓ) := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hnone : F.get ℓ i = none := by
      cases hFi : F.get ℓ i with
      | none => rfl
      | some b =>
          exfalso; apply hnot
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          rw [hFi]; simp
    have hsat' : agreesWith (F.get ℓ) (flipBit x i) := by
      intro j b hjb
      have hji : j ≠ i := fun heq => by rw [heq, hnone] at hjb; cases hjb
      rw [flipBit_ne x hji]
      exact hsat j b hjb
    have hle := firstWitness_le_of_sat F (flipBit x i) hsat'
    omega
  exact Finset.card_le_card hsub

/-- **Theorem 31 (Rossman 2019, Appendix A — Entropy Bound for Size-`m` DNF Average Sensitivity):**
For every `DNF n` formula `F` of size `m = F.length` and acceptance probability
`lam = acceptProb (DNF.eval F)`:
1. `avgSens (DNF.eval F) ≤ 2 * Real.logb 2 ((m : ℝ) + 1)` unconditionally;
2. `0 < lam → avgSens (DNF.eval F) ≤ 2 * lam * Real.logb 2 ((m : ℝ) / lam)` (and `lam = 0 → avgSens = 0`);
3. `0 < lam → avgSens (DNF.eval F) ≤ min (2 * Real.logb 2 ((m : ℝ) + 1)) (2 * lam * Real.logb 2 ((m : ℝ) / lam))`. -/
theorem rossman19_theorem31_dnf_avgSens {n : ℕ} (F : DNF n) :
    let m : ℕ := F.length
    let lam : ℝ := acceptProb (DNF.eval F)
    avgSens (DNF.eval F) ≤ 2 * Real.logb 2 ((m : ℝ) + 1) ∧
    (lam = 0 → avgSens (DNF.eval F) = 0) ∧
    (0 < lam → avgSens (DNF.eval F) ≤ 2 * lam * Real.logb 2 ((m : ℝ) / lam)) ∧
    (0 < lam → avgSens (DNF.eval F) ≤
      min (2 * Real.logb 2 ((m : ℝ) + 1)) (2 * lam * Real.logb 2 ((m : ℝ) / lam))) := by
  dsimp only
  let F' := normDNF F
  have hev : DNF.eval F = canonDNFEval F' := funext (fun x => (canonDNFEval_normDNF F x).symm)
  rw [hev]
  let m' : ℕ := F'.length
  have hm'_le : m' ≤ F.length := normDNF_length_le F
  let μ : Fin (m' + 1) → ℝ := fun j =>
    (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool => firstWitness F' x = j)).card : ℝ)
  have hμ_nn : ∀ j, 0 ≤ μ j := fun _ => by dsimp only [μ]; positivity
  have hμ_sum1 : ∑ j : Fin (m' + 1), μ j = 1 := by
    dsimp only [μ]
    rw [← Finset.mul_sum]
    have hcard :
        ∑ j : Fin (m' + 1),
            (Finset.univ.filter (fun x : Fin n → Bool => firstWitness F' x = j)).card = 2 ^ n := by
      rw [← Finset.card_biUnion]
      · have huniv :
            (Finset.univ : Finset (Fin (m' + 1))).biUnion
              (fun j => Finset.univ.filter (fun x : Fin n → Bool => firstWitness F' x = j)) =
              Finset.univ := by
          ext x; simp
        rw [huniv, Finset.card_univ, card_boolFun]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcast :
        ∑ j : Fin (m' + 1),
            ((Finset.univ.filter (fun x : Fin n → Bool => firstWitness F' x = j)).card : ℝ) =
          (2 : ℝ) ^ n := by exact_mod_cast hcard
    rw [hcast, ← mul_pow]; norm_num
  have hμ_acc :
      ∑ ℓ : Fin m', μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ = acceptProb (canonDNFEval F') := by
    dsimp only [μ]; unfold acceptProb
    rw [← Finset.mul_sum]
    congr 1
    have hcard :
        ∑ ℓ : Fin m',
            (Finset.univ.filter (fun x : Fin n → Bool =>
              firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)).card =
          (Finset.univ.filter (fun x : Fin n → Bool => canonDNFEval F' x = true)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        rw [canonDNFEval_eq_true_iff_firstWitness_lt]
        constructor
        · rintro ⟨ℓ, hℓ⟩; rw [hℓ]; exact ℓ.isLt
        · intro hlt; exact ⟨⟨(firstWitness F' x).val, hlt⟩, Fin.ext rfl⟩
      · intro ℓ₁ _ ℓ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        have h := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        exact hne (Fin.ext (congrArg (Fin.val (n := m' + 1)) h))
    exact_mod_cast hcard
  have hμ_density : ∀ ℓ : Fin m',
      μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ ≤ (2 : ℝ)⁻¹ ^ (restrDom (F'.get ℓ)).card := by
    intro ℓ
    let β := F'.get ℓ
    have hsub :
        Finset.univ.filter (fun x : Fin n → Bool =>
            firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) ⊆
          Finset.univ.filter (fun x : Fin n → Bool =>
            ∀ v ∈ restrDom β, x v = termBit β v) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      have hsat := firstWitness_sat F' x (ℓ := ℓ) (congrArg Fin.val (Finset.mem_filter.mp hx).2)
      cases hβv : β v with
      | none => simp [restrDom, hβv] at hv
      | some b => simpa [termBit, hβv] using hsat v b hβv
    have hcard := (Finset.card_le_card hsub).trans
      (le_of_eq (card_agrees_on_finset (restrDom β) (termBit β)))
    have hdom_le : (restrDom β).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - (restrDom β).card) * (2 : ℝ) ^ (restrDom β).card := by
      rw [← pow_add, Nat.sub_add_cancel hdom_le]
    dsimp only [μ]
    calc
      (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter _).card : ℝ)
          ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n - (restrDom β).card) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (restrDom β).card := by
            have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have h2d : (0 : ℝ) < (2 : ℝ) ^ (restrDom β).card := by positivity
            rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_eq_iff (ne_of_gt h2n), hsplit]
            field_simp [ne_of_gt h2d]
  have hasLt_le :
      asLt F' ≤
        ∑ ℓ ∈ (Finset.univ : Finset (Fin m')).filter
          (fun ℓ => 0 < μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩),
          μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ *
            Real.logb 2 (1 / μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) := by
    have hpart :
        asLt F' =
          ∑ ℓ : Fin m',
            (2 : ℝ)⁻¹ ^ n *
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩), (sLt F' x : ℝ) := by
      unfold asLt
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → Bool)) (firstWitness F')]
      rw [Fin.sum_univ_castSucc]
      have hlast :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => firstWitness F' x = Fin.last m'),
              (sLt F' x : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hfx : (firstWitness F' x).val = m' := congrArg Fin.val (Finset.mem_filter.mp hx).2
        have h0 : sLt F' x = 0 := by
          unfold sLt
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          have hle := (firstWitness F' (flipBit x i)).isLt
          omega
        simp [h0]
      rw [hlast, add_zero]
      rfl
    rw [hpart, Finset.sum_filter]
    apply Finset.sum_le_sum; intro ℓ _
    by_cases hpos : 0 < μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
    · rw [ite_eq_left hpos]
      have hwidth :
          (2 : ℝ)⁻¹ ^ n *
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩), (sLt F' x : ℝ) ≤
            μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ * ((restrDom (F'.get ℓ)).card : ℝ) := by
        dsimp only [μ]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩), (sLt F' x : ℝ)
              ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩),
                  ((restrDom (F'.get ℓ)).card : ℝ) := by
                apply Finset.sum_le_sum; intro x hx
                exact_mod_cast sLt_le_term_width F' x (congrArg Fin.val (Finset.mem_filter.mp hx).2)
          _ = ((Finset.univ.filter _).card : ℝ) * ((restrDom (F'.get ℓ)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hlog_ge : ((restrDom (F'.get ℓ)).card : ℝ) ≤
          Real.logb 2 (1 / μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) := by
        have hdens := hμ_density ℓ
        have hinv : (2 : ℝ) ^ (restrDom (F'.get ℓ)).card ≤
            1 / μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
          rw [le_div_iff₀ hpos]
          have h1 := mul_le_mul_of_nonneg_left hdens
            (by positivity : 0 ≤ (2 : ℝ) ^ (restrDom (F'.get ℓ)).card)
          have hmul : (2 : ℝ) ^ (restrDom (F'.get ℓ)).card *
              (2 : ℝ)⁻¹ ^ (restrDom (F'.get ℓ)).card = 1 := by rw [← mul_pow]; norm_num
          linarith
        have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold Real.logb
        rw [le_div_iff₀ hln2]
        have hlog_le := Real.log_le_log (by positivity) hinv
        rwa [Real.log_pow] at hlog_le
      exact hwidth.trans (mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hpos))
    · rw [ite_eq_right hpos]
      have hcard0 : (Finset.univ.filter (fun x : Fin n → Bool =>
          firstWitness F' x = ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)).card = 0 := by
        have h0 : μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ = 0 :=
          le_antisymm (not_lt.mp hpos) (hμ_nn _)
        dsimp only [μ] at h0
        have hpow : (2 : ℝ)⁻¹ ^ n ≠ 0 := by positivity
        have hc0 : ((Finset.univ.filter _).card : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_left hpow
        exact_mod_cast hc0
      rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty, mul_zero]
  have hbound1 : avgSens (canonDNFEval F') ≤ 2 * Real.logb 2 ((F.length : ℝ) + 1) := by
    have hμ_le1 : ∀ j : Fin (m' + 1), μ j ≤ 1 := by
      intro j
      calc
        μ j ≤ ∑ i : Fin (m' + 1), μ i :=
          Finset.single_le_sum (fun i _ => hμ_nn i) (Finset.mem_univ j)
        _ = 1 := hμ_sum1
    have hinc :
        ∑ ℓ ∈ (Finset.univ : Finset (Fin m')).filter
            (fun ℓ => 0 < μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩),
            μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ *
              Real.logb 2 (1 / μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) ≤
          ∑ j ∈ (Finset.univ : Finset (Fin (m' + 1))).filter (fun j => 0 < μ j),
            μ j * Real.logb 2 (1 / μ j) := by
      have himg :
          ∑ ℓ ∈ (Finset.univ : Finset (Fin m')).filter
              (fun ℓ => 0 < μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩),
              μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ *
                Real.logb 2 (1 / μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) =
            ∑ j ∈ ((Finset.univ : Finset (Fin m')).filter
                (fun ℓ => 0 < μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)).image Fin.castSucc,
              μ j * Real.logb 2 (1 / μ j) := by
        rw [Finset.sum_image]
        · rfl
        · intro a _ b _ h; exact Fin.castSucc_injective m' h
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
      · intro j hj _
        have hpos : 0 < μ j := (Finset.mem_filter.mp hj).2
        have h1div : 1 ≤ 1 / μ j := (one_le_div hpos).mpr (hμ_le1 j)
        exact mul_nonneg (le_of_lt hpos) (Real.logb_nonneg (by norm_num) h1div)
    have hgibbs := gibbs_entropy_bound (Finset.univ : Finset (Fin (m' + 1))) μ
      (fun j _ => hμ_nn j) (by rw [hμ_sum1]; norm_num)
    rw [hμ_sum1, one_mul, div_one, Finset.card_univ, Fintype.card_fin] at hgibbs
    have hmono : Real.logb 2 ((m' + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((F.length : ℝ) + 1) := by
      unfold Real.logb
      apply div_le_div_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num)))
      apply Real.log_le_log (by positivity)
      push_cast; exact_mod_cast Nat.add_le_add_right hm'_le 1
    exact (avgSens_le_two_mul_asLt F').trans
      (mul_le_mul_of_nonneg_left (hasLt_le.trans (hinc.trans (hgibbs.trans hmono))) (by norm_num))
  have hzero : acceptProb (canonDNFEval F') = 0 → avgSens (canonDNFEval F') = 0 := by
    intro h0
    unfold acceptProb at h0
    have hcard0 : (Finset.univ.filter (fun x : Fin n → Bool => canonDNFEval F' x = true)).card = 0 := by
      have hpow : (2 : ℝ)⁻¹ ^ n ≠ 0 := by positivity
      exact_mod_cast (mul_eq_zero.mp h0).resolve_left hpow
    have hfalse : ∀ x, canonDNFEval F' x = false := by
      intro x
      cases h : canonDNFEval F' x with
      | false => rfl
      | true =>
          have hm : x ∈ Finset.univ.filter (fun y => canonDNFEval F' y = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [Finset.card_eq_zero.mp hcard0] at hm; simp at hm
    rw [avgSens_congr hfalse, avgSens_const]
  have hbound2 : 0 < acceptProb (canonDNFEval F') →
      avgSens (canonDNFEval F') ≤
        2 * acceptProb (canonDNFEval F') *
          Real.logb 2 ((F.length : ℝ) / acceptProb (canonDNFEval F')) := by
    intro hpos
    have hgibbs := gibbs_entropy_bound (Finset.univ : Finset (Fin m'))
      (fun ℓ => μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)
      (fun ℓ _ => hμ_nn _) (by rwa [hμ_acc])
    rw [hμ_acc, Finset.card_univ, Fintype.card_fin] at hgibbs
    have hm'_pos : 0 < m' := by
      by_contra h0
      have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
      rw [← hμ_acc] at hpos
      have hsum0 : ∑ ℓ : Fin m', μ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ = 0 := by
        apply Finset.sum_eq_zero; intro ℓ _
        have hlt := ℓ.isLt; omega
      linarith
    have hmono :
        Real.logb 2 ((m' : ℝ) / acceptProb (canonDNFEval F')) ≤
          Real.logb 2 ((F.length : ℝ) / acceptProb (canonDNFEval F')) := by
      unfold Real.logb
      apply div_le_div_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num)))
      apply Real.log_le_log (div_pos (by exact_mod_cast hm'_pos) hpos)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm'_le) (le_of_lt hpos)
    calc
      avgSens (canonDNFEval F') ≤ 2 * asLt F' := avgSens_le_two_mul_asLt F'
      _ ≤ 2 * (acceptProb (canonDNFEval F') *
            Real.logb 2 ((m' : ℝ) / acceptProb (canonDNFEval F'))) :=
            mul_le_mul_of_nonneg_left (hasLt_le.trans hgibbs) (by norm_num)
      _ ≤ 2 * (acceptProb (canonDNFEval F') *
            Real.logb 2 ((F.length : ℝ) / acceptProb (canonDNFEval F'))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
      _ = 2 * acceptProb (canonDNFEval F') *
            Real.logb 2 ((F.length : ℝ) / acceptProb (canonDNFEval F')) := by ring
  exact ⟨hbound1, hzero, hbound2, fun hpos => le_min hbound1 (hbound2 hpos)⟩

/-- Sharpness witness Boolean function `PARITY_k(x_0, ..., x_{k-1}) ∧ AND_t(x_k, ..., x_{k+t-1})`. -/
def parityAndFun (k t : ℕ) (x : Fin (k + t) → Bool) : Bool :=
  parityVec (fun i : Fin k => x ⟨i.val, by omega⟩) &&
    (List.finRange t).all (fun j => x ⟨k + j.val, by omega⟩)

/-- Explicit size-`2^(k - 1)` DNF computing `parityAndFun k t` for `1 ≤ k`. -/
noncomputable def parityAndDNF (k t : ℕ) (hk : 1 ≤ k) : DNF (k + t) :=
  (Finset.univ : Finset (Fin (k - 1) → Bool)).toList.map fun a =>
    let lastBit : Bool := !(parityVec a)
    let prefLits : List (Lit (k + t)) :=
      (List.finRange (k - 1)).map (fun i => ⟨⟨i.val, by omega⟩, a i⟩)
    let midLit : Lit (k + t) := ⟨⟨k - 1, by omega⟩, lastBit⟩
    let andLits : List (Lit (k + t)) :=
      (List.finRange t).map (fun j => ⟨⟨k + j.val, by omega⟩, true⟩)
    prefLits ++ [midLit] ++ andLits

/-- Helper: splitting `parityVec` on `Fin k` (`1 ≤ k`) into its first `k - 1` bits and last bit. -/
private theorem parityVec_split_last {k : ℕ} (hk : 1 ≤ k) (y : Fin k → Bool) :
    parityVec y = xor (parityVec (fun i : Fin (k - 1) => y ⟨i.val, by omega⟩))
      (y ⟨k - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  let y' : Fin m → Bool := fun i => y ⟨i.val, by omega⟩
  change parityVec y = xor (parityVec y') (y ⟨m, by omega⟩)
  unfold parityVec
  have hcard :
      (Finset.univ.filter (fun i : Fin (m + 1) => y i = true)).card =
        (Finset.univ.filter (fun i : Fin m => y' i = true)).card +
          if y ⟨m, by omega⟩ = true then 1 else 0 := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rfl
  rw [hcard]
  cases hy : y ⟨m, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.xor_false]
  · simp only [↓reduceIte, Bool.xor_true]
    have hmod :
        ((Finset.univ.filter (fun i : Fin m => y' i = true)).card + 1) % 2 = 1 ↔
          ¬ ((Finset.univ.filter (fun i : Fin m => y' i = true)).card % 2 = 1) := by
      omega
    cases h : decide ((Finset.univ.filter (fun i : Fin m => y' i = true)).card % 2 = 1)
    · simp only [decide_eq_false_iff_not] at h
      simp [hmod.mpr h]
    · simp only [decide_eq_true_eq] at h
      simp [mt hmod.mp (not_not.mpr h)]

/-- **Sharpness Witness for Rossman (2019) Theorem 31 (`PARITY_k ∧ AND_t`):**
For every `k ≥ 1` and `t : ℕ`, `parityAndDNF k t hk` has exact size `m = 2^(k - 1)`, computes
`parityAndFun k t`, has exact acceptance probability `lam = 2^{-(t + 1)}` (hence `1 / 2` at
`t = 0`), and achieves exact equality `avgSens = (k + t) * 2^{-t} = 2 * lam * log₂(m / lam)`. -/
theorem rossman19_theorem31_sharpness_witness {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (parityAndDNF k t hk).length = 2 ^ (k - 1) ∧
    (∀ x, (parityAndDNF k t hk).eval x = parityAndFun k t x) ∧
    acceptProb (parityAndFun k t) = (2 : ℝ)⁻¹ ^ (t + 1) ∧
    avgSens (parityAndFun k t) = ((k + t : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ t ∧
    avgSens (parityAndFun k t) =
      2 * acceptProb (parityAndFun k t) *
        Real.logb 2 (((parityAndDNF k t hk).length : ℝ) / acceptProb (parityAndFun k t)) := by
  have hlen : (parityAndDNF k t hk).length = 2 ^ (k - 1) := by
    unfold parityAndDNF
    rw [List.length_map, Finset.length_toList, Finset.card_univ, card_boolFun]
  have heval : ∀ x, (parityAndDNF k t hk).eval x = parityAndFun k t x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [DNF.eval, parityAndDNF, List.any_map, List.any_eq_true, Finset.mem_toList,
      Finset.mem_univ, true_and, Function.comp_def, Term.eval, List.all_append, List.all_map,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, parityAndFun]
    have hlit : ∀ (i : Fin (k + t)) (b : Bool), Lit.eval x ⟨i, b⟩ = true ↔ x i = b := by
      intro i b; cases b <;> simp [Lit.eval]
    constructor
    · rintro ⟨a, ⟨hpref, hmid⟩, hand⟩
      refine ⟨?_, ?_⟩
      · rw [parityVec_split_last hk]
        have ha : (fun i : Fin (k - 1) => x ⟨i.val, by omega⟩) = a := by
          funext i
          have hi := List.all_eq_true.mp hpref i (List.mem_finRange i)
          exact (hlit ⟨i.val, by omega⟩ (a i)).mp hi
        have hlast : x ⟨k - 1, by omega⟩ = !(parityVec a) := (hlit _ _).mp hmid
        rw [ha, hlast]
        cases parityVec a <;> rfl
      · rw [List.all_eq_true] at hand ⊢
        intro j hj
        exact (hlit ⟨k + j.val, by omega⟩ true).mp (hand j hj)
    · rintro ⟨hpar, hand⟩
      refine ⟨fun i : Fin (k - 1) => x ⟨i.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [List.all_eq_true]; intro i _
        exact (hlit ⟨i.val, by omega⟩ _).mpr rfl
      · rw [parityVec_split_last hk] at hpar
        apply (hlit _ _).mpr
        cases h1 : parityVec (fun i : Fin (k - 1) => x ⟨i.val, by omega⟩) <;>
          cases h2 : x ⟨k - 1, by omega⟩ <;> simp_all
      · rw [List.all_eq_true] at hand ⊢
        intro j hj
        exact (hlit ⟨k + j.val, by omega⟩ true).mpr (hand j hj)
  have hacc : acceptProb (parityAndFun k t) = (2 : ℝ)⁻¹ ^ (t + 1) := by
    let e : {x : Fin (k + t) → Bool // parityAndFun k t x = true} ≃ (Fin (k - 1) → Bool) :=
      { toFun := fun ⟨x, _⟩ i => x ⟨i.val, by omega⟩
        invFun := fun a =>
          ⟨fun i =>
            if hi : i.val < k - 1 then a ⟨i.val, hi⟩
            else if i.val = k - 1 then !(parityVec a)
            else true, by
            simp only [parityAndFun, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [parityVec_split_last hk]
              have h1 : (fun i : Fin (k - 1) =>
                  if hi : i.val < k - 1 then a ⟨i.val, hi⟩
                  else if i.val = k - 1 then !parityVec a else true) = a := by
                funext i; simp [i.isLt]
              rw [h1]
              have h2 : ¬ (k - 1 < k - 1) := lt_irrefl _
              simp only [h2, ↓reduceDIte, ↓reduceIte]
              cases parityVec a <;> rfl
            · rw [List.all_eq_true]; intro j _
              have h1 : ¬ (k + j.val < k - 1) := by omega
              have h2 : ¬ (k + j.val = k - 1) := by omega
              simp [h1, h2]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext i
          simp only [parityAndFun, Bool.and_eq_true] at hx
          by_cases h1 : i.val < k - 1
          · simp [h1]
          · by_cases h2 : i.val = k - 1
            · dsimp only
              rw [dite_eq_right h1, ite_eq_left h2]
              have hpar := hx.1
              rw [parityVec_split_last hk] at hpar
              have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext h2
              rw [hi_eq]
              cases ha : parityVec (fun j : Fin (k - 1) => x ⟨j.val, by omega⟩) <;>
                cases hb : x ⟨k - 1, by omega⟩ <;> simp_all
            · dsimp only
              rw [dite_eq_right h1, ite_eq_right h2]
              have hj_lt : i.val - k < t := by omega
              have hj := List.all_eq_true.mp hx.2 ⟨i.val - k, hj_lt⟩ (List.mem_finRange _)
              have hi_eq : (⟨k + (i.val - k), by omega⟩ : Fin (k + t)) = i :=
                Fin.ext (by dsimp only; omega)
              rw [hi_eq] at hj
              exact hj.symm
        right_inv := fun a => by funext i; simp [i.isLt] }
    have hcard : (Finset.univ.filter (fun x : Fin (k + t) → Bool => parityAndFun k t x = true)).card =
        2 ^ (k - 1) := by
      have hc := Fintype.card_congr e
      rw [card_boolFun] at hc
      simpa [Fintype.card_subtype] using hc
    unfold acceptProb
    rw [hcard]
    have hsplit : (2 : ℝ) ^ (k + t) = (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (t + 1) := by
      rw [← pow_add]; congr 1; omega
    have h2kt : (0 : ℝ) < (2 : ℝ) ^ (k + t) := by positivity
    have h2t1 : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    push_cast
    rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_eq_iff (ne_of_gt h2kt), hsplit]
    field_simp [ne_of_gt h2t1]
  have hsens : avgSens (parityAndFun k t) = ((k + t : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ t := by
    rw [avgSens_eq_two_mul_true_sens]
    have hpt : ∀ x : Fin (k + t) → Bool, parityAndFun k t x = true →
        pointSens (parityAndFun k t) x = k + t := by
      intro x hx
      unfold pointSens
      have hall : Finset.univ.filter (fun i : Fin (k + t) =>
          parityAndFun k t (flipBit x i) ≠ parityAndFun k t x) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hx]
        simp only [parityAndFun, Bool.and_eq_true] at hx ⊢
        by_cases hik : i.val < k
        · have hflip_par : parityVec (fun j : Fin k => flipBit x i ⟨j.val, by omega⟩) =
              !(parityVec (fun j : Fin k => x ⟨j.val, by omega⟩)) := by
            have heq : (fun j : Fin k => flipBit x i ⟨j.val, by omega⟩) =
                flipBit (fun j : Fin k => x ⟨j.val, by omega⟩) ⟨i.val, hik⟩ := by
              funext j
              by_cases hj : j.val = i.val
              · have h1 : (⟨j.val, by omega⟩ : Fin (k + t)) = i := Fin.ext hj
                have h2 : j = ⟨i.val, hik⟩ := Fin.ext hj
                rw [h1, h2, flipBit_self, flipBit_self]
              · have h1 : (⟨j.val, by omega⟩ : Fin (k + t)) ≠ i := fun h => hj (congrArg Fin.val h)
                have h2 : j ≠ ⟨i.val, hik⟩ := fun h => hj (congrArg Fin.val h)
                rw [flipBit_ne _ h1, flipBit_ne _ h2]
            rw [heq, parityVec_flipBit]
          rw [hflip_par, hx.1]; simp
        · have hflip_and : (List.finRange t).all (fun j => flipBit x i ⟨k + j.val, by omega⟩) = false := by
            rw [List.all_eq_false]
            refine ⟨⟨i.val - k, by omega⟩, List.mem_finRange _, ?_⟩
            have hi_eq : (⟨k + (i.val - k), by omega⟩ : Fin (k + t)) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hi_eq, flipBit_self]
            have hxi := List.all_eq_true.mp hx.2 ⟨i.val - k, by omega⟩ (List.mem_finRange _)
            rw [hi_eq] at hxi
            simp [hxi]
          rw [hflip_and]; simp
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hsum :
        ∑ x ∈ Finset.univ.filter (fun x : Fin (k + t) → Bool => parityAndFun k t x = true),
            (pointSens (parityAndFun k t) x : ℝ) =
          ((Finset.univ.filter (fun x : Fin (k + t) → Bool => parityAndFun k t x = true)).card : ℝ) *
            ((k + t : ℕ) : ℝ) := by
      have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x : Fin (k + t) → Bool => parityAndFun k t x = true),
              (pointSens (parityAndFun k t) x : ℝ) =
            ∑ _x ∈ Finset.univ.filter (fun x : Fin (k + t) → Bool => parityAndFun k t x = true),
              ((k + t : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun x hx => by exact_mod_cast hpt x (Finset.mem_filter.mp hx).2)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hacc' : (2 : ℝ)⁻¹ ^ (k + t) *
        ((Finset.univ.filter (fun x : Fin (k + t) → Bool => parityAndFun k t x = true)).card : ℝ) =
          (2 : ℝ)⁻¹ ^ (t + 1) := hacc
    calc
      2 * (2 : ℝ)⁻¹ ^ (k + t) *
          (((Finset.univ.filter (fun x => parityAndFun k t x = true)).card : ℝ) *
            ((k + t : ℕ) : ℝ))
          = 2 * ((2 : ℝ)⁻¹ ^ (k + t) *
              ((Finset.univ.filter (fun x => parityAndFun k t x = true)).card : ℝ)) *
              ((k + t : ℕ) : ℝ) := by ring
      _ = 2 * (2 : ℝ)⁻¹ ^ (t + 1) * ((k + t : ℕ) : ℝ) := by rw [hacc']
      _ = ((k + t : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ t := by rw [pow_succ']; ring
  have htight :
      avgSens (parityAndFun k t) =
        2 * acceptProb (parityAndFun k t) *
          Real.logb 2 (((parityAndDNF k t hk).length : ℝ) / acceptProb (parityAndFun k t)) := by
    rw [hsens, hlen, hacc]
    have hdiv : ((2 ^ (k - 1) : ℕ) : ℝ) / (2 : ℝ)⁻¹ ^ (t + 1) = (2 : ℝ) ^ (k + t) := by
      push_cast
      rw [inv_pow, div_inv_eq_mul, ← pow_add]
      congr 1; omega
    rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, pow_succ']
    ring
  exact ⟨hlen, heval, hacc, hsens, htight⟩

end PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
