/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sch82UniformDiagonalizationCore

/-!
# Schöning (1982): Sharpness Counterexamples and Executable `decide` Witnesses

This module proves that every major hypothesis of Schöning's Uniform Diagonalization Theorem
(Uwe Schöning, *Theor. Comput. Sci.* **18**(1):95–103, 1982, `doi:10.1016/0304-3975(82)90114-1`)
is structurally indispensable, and supplies four kernel-checked `decide` witnesses exercising
lookback interval parity, finite-variation table patching, 3-CNF gap intersection, and the
explicit many-one reduction `D ≤_m^p A₁ ⊕ A₂`.

This standalone clocked `WordProg` sharpness and witness suite complements `cslib-frontier`'s
`Classes/{RecursivelyPresentable,UniformDiagonalization,Ladner}.lean` with concrete structural
counterexamples and executable `decide` certificates.

## Main Contents

1. **Sharpness Contrasts (`Section 1`):**
   - `sch82_non_finvar_class_escape`: Omitting `ClosedUnderFiniteVar` makes Schöning's uniform
     diagonalization literally false: `inPFixedEmpty false` and `inPFixedEmpty true` are both
     `RecPresentable`, exclude `fullLang` and `emptyLang` respectively, fail
     `ClosedUnderFiniteVar`, and together trap `sch82DiagLang fullLang emptyLang G` for *every*
     `G ∈ InP`.
   - `sch82_non_rec_presentable_escape`: Omitting `RecPresentable` also makes the theorem literally
     false: `notFinVarFull` and `finVarFull` are both `ClosedUnderFiniteVar`, exclude `fullLang`
     and `emptyLang` respectively, `¬ RecPresentable notFinVarFull` (by Cantor diagonalization),
     and together trap `sch82DiagLang fullLang emptyLang G` for *every* gap set `G`.
   - `sch82_collapse_when_base_inside`: If `P = NP` (so `npCompleteLang ∈ InP`), then
     `sch82DiagLang npCompleteLang emptyLang G ∈ InP` for every `G ∈ InP` and `NP \ (P ∪ NPC)` is
     empty; more generally, whenever `A₁, A₂ ∈ InP`, `sch82DiagLang A₁ A₂ G ∈ InP` for all `G ∈ InP`.
2. **Executable `decide` Witnesses (`Section 2`):**
   - `sch82_witness_lookback_gap_parity`: Exact self-clocked lookback parity across lengths `0..15`.
   - `sch82_witness_finite_var_patch_agreement`: Exact `buildBoolTable`/`lookupBoolTable` agreement
     on `wordsUpTo 2` and untouched agreement on `wordsOfLen 3 ++ wordsOfLen 4`.
   - `sch82_witness_np_cnf3_gap_intersection`: Exact `evalCNF3` intersection with a polynomial-time
     length-parity gap indicator over `{0, 1}^3`.
   - `sch82_witness_disjoint_union_many_one_reduction`: Exact `sch82DiagLang A₁ A₂ G` reduction
     to `disjointUnion A₁ A₂` across all 8 strings in `{0, 1}^3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.Sch82

/-! ## Section 1: Three Structural Sharpness Counterexamples -/

/-- Subclass of `InP` whose languages take the fixed Boolean value `b` on the empty string `[]`. -/
def inPFixedEmpty (b : Bool) : LangClass := fun L => InP L ∧ L [] = b

/-- For any `b : Bool`, `inPFixedEmpty b` is recursively presentable. -/
theorem inPFixedEmpty_recPresentable (b : Bool) : RecPresentable (inPFixedEmpty b) := by
  obtain ⟨uP, eP, htot, hmem, hsurj⟩ := inP_recPresentable
  let u : WordProg := .iteP (.precompTrans .projRightT isEmptyProg) (.constB b) uP
  let enum : ℕ → Lang := fun i x => if x = [] then b else eP i x
  refine ⟨u, enum, fun i x => ?_, fun i => ?_, fun L ⟨hLP, hLb⟩ => ?_⟩
  · let w := pairWord (unary i) x
    have hpr : (evalTrans .projRightT w (w.length + 1)).1 = some x := by
      rw [evalTrans_eq]; simp [evalTransStep, w]
    have hcond := evalWP_precompTrans hpr (evalWP_isEmptyProg x (le_refl _)) (le_refl _)
    cases x with
    | nil =>
      have hbr : (evalWP (if true then .constB b else uP) w 1).1 = some b := by
        rw [evalWP_eq]; simp [evalWPStep]
      exact ⟨_, evalWP_iteP (by simpa using hcond) hbr (le_refl _)⟩
    | cons bit xs =>
      obtain ⟨f, hf⟩ := htot i (bit :: xs)
      have hne : bit :: xs ≠ [] := List.cons_ne_nil _ _
      have hbr : (evalWP (if false then .constB b else uP) w f).1 = some (eP i (bit :: xs)) := hf
      exact ⟨_, by
        simpa [enum, hne] using evalWP_iteP (by simpa [hne] using hcond) hbr (le_refl _)⟩
  · refine ⟨?_, by simp [enum]⟩
    have hdiff : FiniteSymmDiff (eP i) (enum i) := by
      refine ⟨0, fun x hx => ?_⟩
      have hne : x ≠ [] := fun h => by simp [h] at hx
      simp [enum, hne]
    exact (inP_closedUnderFiniteVar (eP i) (enum i) hdiff).mp (hmem i)
  · obtain ⟨i, hi⟩ := hsurj L hLP
    refine ⟨i, fun x => ?_⟩
    cases x with
    | nil => simp [enum, hLb]
    | cons bit xs => simp [enum, hi (bit :: xs)]

/-- Neither `inPFixedEmpty false` nor `inPFixedEmpty true` is closed under finite variations. -/
theorem inPFixedEmpty_not_closedUnderFiniteVar (b : Bool) :
    ¬ ClosedUnderFiniteVar (inPFixedEmpty b) := by
  intro hfv
  let L₁ : Lang := fun _ => b
  let L₂ : Lang := fun x => if x = [] then !b else b
  have hL₁ : inPFixedEmpty b L₁ := by
    refine ⟨⟨.constB b, 1, 0, le_refl 1, fun x => ?_⟩, rfl⟩
    rw [evalWP_eq]; simp [evalWPStep, L₁]
  have hdiff : FiniteSymmDiff L₁ L₂ := by
    refine ⟨0, fun x hx => ?_⟩
    have hne : x ≠ [] := fun h => by simp [h] at hx
    simp [L₁, L₂, hne]
  have hL₂ : inPFixedEmpty b L₂ := (hfv L₁ L₂ hdiff).mp hL₁
  have hcontra : (!b) = b := by simpa [L₂] using hL₂.2
  cases b <;> simp at hcontra

/-- **Sharpness Contrast 1 (`sch82_non_finvar_class_escape`):**
Omitting `ClosedUnderFiniteVar` invalidates Schöning's Uniform Diagonalization Theorem:
both `inPFixedEmpty false` and `inPFixedEmpty true` are `RecPresentable`, `fullLang ∉ inPFixedEmpty false`,
`emptyLang ∉ inPFixedEmpty true`, yet for **every** `G ∈ InP`, `D := sch82DiagLang fullLang emptyLang G`
falls into `inPFixedEmpty false ∪ inPFixedEmpty true`. -/
theorem sch82_non_finvar_class_escape :
    RecPresentable (inPFixedEmpty false) ∧
    RecPresentable (inPFixedEmpty true) ∧
    ¬ ClosedUnderFiniteVar (inPFixedEmpty false) ∧
    ¬ ClosedUnderFiniteVar (inPFixedEmpty true) ∧
    DecidableLang fullLang ∧
    DecidableLang emptyLang ∧
    ¬ inPFixedEmpty false fullLang ∧
    ¬ inPFixedEmpty true emptyLang ∧
    (∀ G : Lang, InP G →
      inPFixedEmpty false (sch82DiagLang fullLang emptyLang G) ∨
      inPFixedEmpty true (sch82DiagLang fullLang emptyLang G)) := by
  refine ⟨inPFixedEmpty_recPresentable false, inPFixedEmpty_recPresentable true,
    inPFixedEmpty_not_closedUnderFiniteVar false, inPFixedEmpty_not_closedUnderFiniteVar true,
    inP_subset_decidable fullLang_inP, inP_subset_decidable emptyLang_inP,
    fun h => by simp [inPFixedEmpty, fullLang] at h,
    fun h => by simp [inPFixedEmpty, emptyLang] at h,
    fun G hGP => ?_⟩
  have hDP : InP (sch82DiagLang fullLang emptyLang G) := inP_ite hGP fullLang_inP emptyLang_inP
  cases h0 : sch82DiagLang fullLang emptyLang G []
  · exact Or.inl ⟨hDP, h0⟩
  · exact Or.inr ⟨hDP, h0⟩

/-- Class of languages that are finite variations of `fullLang`. -/
def finVarFull : LangClass := fun L => FiniteSymmDiff L fullLang

/-- Complement class of languages that are *not* finite variations of `fullLang`. -/
def notFinVarFull : LangClass := fun L => ¬ FiniteSymmDiff L fullLang

/-- `finVarFull` is closed under finite variations. -/
theorem finVarFull_closedUnderFiniteVar : ClosedUnderFiniteVar finVarFull := by
  intro L₁ L₂ hdiff
  exact ⟨fun h => finiteSymmDiff_trans (finiteSymmDiff_symm hdiff) h,
         fun h => finiteSymmDiff_trans hdiff h⟩

/-- `notFinVarFull` is closed under finite variations. -/
theorem notFinVarFull_closedUnderFiniteVar : ClosedUnderFiniteVar notFinVarFull := by
  intro L₁ L₂ hdiff
  exact not_congr (finVarFull_closedUnderFiniteVar L₁ L₂ hdiff)

/-- `emptyLang ∉ finVarFull`: `emptyLang` and `fullLang` disagree on arbitrarily long words. -/
theorem emptyLang_not_finVarFull : ¬ finVarFull emptyLang := by
  rintro ⟨N, hN⟩
  have h := hN (unary (N + 1)) (by simp)
  simp [emptyLang, fullLang] at h

/-- `notFinVarFull` is NOT recursively presentable (by Cantor diagonalization on odd lengths). -/
theorem notFinVarFull_not_recPresentable : ¬ RecPresentable notFinVarFull := by
  rintro ⟨_, e, _, _, hsurj⟩
  let diagL : Lang := fun x => if x.length % 2 = 0 then false else !(e (x.length / 2) x)
  have hnotfv : notFinVarFull diagL := by
    rintro ⟨N, hN⟩
    let w := unary (2 * (N + 1))
    have hwlen : w.length = 2 * (N + 1) := unary_length _
    have hgt : N < w.length := by omega
    have h := hN w hgt
    have hev : w.length % 2 = 0 := by omega
    simp [diagL, fullLang, hev] at h
  obtain ⟨k, hk⟩ := hsurj diagL hnotfv
  let w := unary (2 * k + 1)
  have hwlen : w.length = 2 * k + 1 := unary_length _
  have hodd : w.length % 2 ≠ 0 := by omega
  have hdiv : w.length / 2 = k := by omega
  have h := hk w
  simp only [diagL, hodd, ↓reduceIte, hdiv] at h
  cases hb : e k w <;> simp [hb] at h

/-- **Sharpness Contrast 2 (`sch82_non_rec_presentable_escape`):**
Omitting `RecPresentable` invalidates Schöning's Uniform Diagonalization Theorem even when both
classes are closed under finite variations: `notFinVarFull` and `finVarFull` are both
`ClosedUnderFiniteVar`, `¬ RecPresentable notFinVarFull`, `fullLang ∉ notFinVarFull`,
`emptyLang ∉ finVarFull`, yet for **every** gap set `G : Lang`,
`D := sch82DiagLang fullLang emptyLang G` belongs to `notFinVarFull ∪ finVarFull`. -/
theorem sch82_non_rec_presentable_escape :
    ClosedUnderFiniteVar notFinVarFull ∧
    ClosedUnderFiniteVar finVarFull ∧
    ¬ RecPresentable notFinVarFull ∧
    DecidableLang fullLang ∧
    DecidableLang emptyLang ∧
    ¬ notFinVarFull fullLang ∧
    ¬ finVarFull emptyLang ∧
    (∀ G : Lang,
      notFinVarFull (sch82DiagLang fullLang emptyLang G) ∨
      finVarFull (sch82DiagLang fullLang emptyLang G)) :=
  ⟨notFinVarFull_closedUnderFiniteVar, finVarFull_closedUnderFiniteVar,
   notFinVarFull_not_recPresentable,
   inP_subset_decidable fullLang_inP, inP_subset_decidable emptyLang_inP,
   fun h => h (finiteSymmDiff_refl fullLang),
   emptyLang_not_finVarFull,
   fun G => (Classical.em (FiniteSymmDiff (sch82DiagLang fullLang emptyLang G) fullLang)).symm⟩

/-- **Sharpness Contrast 3 (`sch82_collapse_when_base_inside`):**
Both base-separation hypotheses (`A₁ ∉ 𝒞₁` and `A₂ ∉ 𝒞₂`) are necessary:
1. If `P = NP` (`∀ L, InNP L → InP L`, so `npCompleteLang ∈ InP`), then for **every** `G ∈ InP`,
   `sch82DiagLang npCompleteLang emptyLang G ∈ InP`, and `NP \ (P ∪ NPC)` is empty.
2. In general, whenever `A₁ ∈ InP` and `A₂ ∈ InP`, every `G ∈ InP` yields
   `sch82DiagLang A₁ A₂ G ∈ InP` (no escape from `InP`). -/
theorem sch82_collapse_when_base_inside :
    ((∀ L : Lang, InNP L → InP L) →
      (∀ G : Lang, InP G → InP (sch82DiagLang npCompleteLang emptyLang G)) ∧
      ¬ ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
    (∀ {A₁ A₂ G : Lang}, InP A₁ → InP A₂ → InP G → InP (sch82DiagLang A₁ A₂ G)) := by
  refine ⟨fun hPeqNP => ⟨fun G hGP => ?_, ?_⟩, fun h1 h2 hG => inP_ite hG h1 h2⟩
  · exact inP_ite hGP (hPeqNP npCompleteLang npCompleteLang_inNP) emptyLang_inP
  · rintro ⟨D, hDnp, hDnotP, _⟩
    exact hDnotP (hPeqNP D hDnp)

/-- Unified bundle of all three Schöning (1982) structural sharpness counterexamples. -/
theorem sch82_all_sharpness_contrasts :
    (RecPresentable (inPFixedEmpty false) ∧ RecPresentable (inPFixedEmpty true) ∧
      ¬ ClosedUnderFiniteVar (inPFixedEmpty false) ∧ ¬ ClosedUnderFiniteVar (inPFixedEmpty true) ∧
      ¬ inPFixedEmpty false fullLang ∧ ¬ inPFixedEmpty true emptyLang ∧
      ∀ G : Lang, InP G →
        inPFixedEmpty false (sch82DiagLang fullLang emptyLang G) ∨
        inPFixedEmpty true (sch82DiagLang fullLang emptyLang G)) ∧
    (ClosedUnderFiniteVar notFinVarFull ∧ ClosedUnderFiniteVar finVarFull ∧
      ¬ RecPresentable notFinVarFull ∧ ¬ notFinVarFull fullLang ∧ ¬ finVarFull emptyLang ∧
      ∀ G : Lang,
        notFinVarFull (sch82DiagLang fullLang emptyLang G) ∨
        finVarFull (sch82DiagLang fullLang emptyLang G)) ∧
    (((∀ L : Lang, InNP L → InP L) →
        (∀ G : Lang, InP G → InP (sch82DiagLang npCompleteLang emptyLang G)) ∧
        ¬ ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      (∀ {A₁ A₂ G : Lang}, InP A₁ → InP A₂ → InP G → InP (sch82DiagLang A₁ A₂ G))) :=
  ⟨⟨sch82_non_finvar_class_escape.1, sch82_non_finvar_class_escape.2.1,
    sch82_non_finvar_class_escape.2.2.1, sch82_non_finvar_class_escape.2.2.2.1,
    sch82_non_finvar_class_escape.2.2.2.2.2.2.1, sch82_non_finvar_class_escape.2.2.2.2.2.2.2.1,
    sch82_non_finvar_class_escape.2.2.2.2.2.2.2.2⟩,
   ⟨sch82_non_rec_presentable_escape.1, sch82_non_rec_presentable_escape.2.1,
    sch82_non_rec_presentable_escape.2.2.1, sch82_non_rec_presentable_escape.2.2.2.2.2.1,
    sch82_non_rec_presentable_escape.2.2.2.2.2.2.1,
    sch82_non_rec_presentable_escape.2.2.2.2.2.2.2⟩,
   sch82_collapse_when_base_inside⟩

/-! ## Section 2: Four Kernel-Checked Executable `decide` Witnesses -/

/-- Structural self-clocked lookback loop modeling Schöning's alternating stage transitions
(stage `s` advances after testing `s + 3` candidates). -/
def toyLookbackLoop : ℕ → ℕ → ℕ → Bool
  | 0, stage, _ => stage % 2 == 0
  | rem + 1, stage, cand =>
    if cand == stage + 2 then toyLookbackLoop rem (stage + 1) 0
    else toyLookbackLoop rem stage (cand + 1)

/-- Computable lookback parity indicator at input length `n`. -/
def toyLookbackGap (n : ℕ) : Bool := toyLookbackLoop n 0 0

/-- **Executable `decide` Witness 1 (`sch82_witness_lookback_gap_parity`):**
Verifies exact alternating stage parity across lengths `0..15`:
`[0, 3) ↦ true`, `[3, 7) ↦ false`, `[7, 12) ↦ true`, `[12, 16) ↦ false`. -/
theorem sch82_witness_lookback_gap_parity :
    (List.range 16).map toyLookbackGap =
      [true, true, true,
       false, false, false, false,
       true, true, true, true, true,
       false, false, false, false] := by
  decide

/-- Concrete base language (even-length words) for the finite-variation patch witness. -/
def witnessEvenLen : Lang := fun x => x.length % 2 == 0

/-- Concrete finite variation of `witnessEvenLen` flipped on all strings of length `< 3`. -/
def witnessPatchedEvenLen : Lang := fun x =>
  if x.length < 3 then !(witnessEvenLen x) else witnessEvenLen x

/-- **Executable `decide` Witness 2 (`sch82_witness_finite_var_patch_agreement`):**
Verifies that `buildBoolTable`/`lookupBoolTable` reproduces `witnessPatchedEvenLen` on every
string in `wordsUpTo 2` (all 7 strings of length `≤ 2`), that `witnessPatchedEvenLen` differs
from `witnessEvenLen` on `wordsUpTo 2`, and that both languages agree identically across the
entire interval `wordsOfLen 3 ++ wordsOfLen 4` (24 strings of lengths `3` and `4`). -/
theorem sch82_witness_finite_var_patch_agreement :
    (wordsUpTo 2).all (fun x =>
      lookupBoolTable (buildBoolTable witnessPatchedEvenLen 3) x == witnessPatchedEvenLen x) = true ∧
    (wordsUpTo 2).all (fun x => witnessPatchedEvenLen x != witnessEvenLen x) = true ∧
    (wordsOfLen 3 ++ wordsOfLen 4).all (fun x =>
      witnessPatchedEvenLen x == witnessEvenLen x) = true := by
  decide

/-- Concrete 2-clause 3-CNF instance `(x₀ ∨ x₁ ∨ ¬x₂) ∧ (¬x₀ ∨ x₁ ∨ x₂)` for Witness 3. -/
def witnessCNF3 : CNF3 :=
  [((0, true), (1, true), (2, false)), ((0, false), (1, true), (2, true))]

/-- **Executable `decide` Witness 3 (`sch82_witness_np_cnf3_gap_intersection`):**
Verifies `evalCNF3` on `witnessCNF3` intersected with the polynomial-time even-length gap tag
across all 8 Boolean assignments in `{0, 1}^3`: accepting on satisfying witnesses when the gap tag
is active (`|[true, false]| = 2`) and rejecting uniformly when the gap tag is inactive (`|[true]| = 1`). -/
theorem sch82_witness_np_cnf3_gap_intersection :
    evalCNF3 [true, true, false] witnessCNF3 = true ∧
    evalCNF3 [false, false, true] witnessCNF3 = false ∧
    (wordsOfLen 3).all (fun w =>
      (witnessEvenLen [true, false] && evalCNF3 w witnessCNF3) ==
        evalCNF3 w witnessCNF3) = true ∧
    (wordsOfLen 3).all (fun w =>
      (witnessEvenLen [true] && evalCNF3 w witnessCNF3) == false) = true := by
  decide

/-- Concrete base language `A₁` (head bit) for the `{0, 1}^3` reduction witness. -/
def witnessA1 : Lang
  | b :: _ => b
  | [] => false

/-- Concrete base language `A₂` (parity of `true` bits) for the `{0, 1}^3` reduction witness. -/
def witnessA2 : Lang := fun x => (x.count true) % 2 == 1

/-- Concrete gap indicator `G` (second bit) for the `{0, 1}^3` reduction witness. -/
def witnessG : Lang
  | _ :: b :: _ => b
  | _ => false

/-- **Executable `decide` Witness 4 (`sch82_witness_disjoint_union_many_one_reduction`):**
Verifies the explicit polynomial-time many-one reduction
`x ↦ (if G x then false :: x else true :: x)` from `sch82DiagLang witnessA1 witnessA2 witnessG`
to `disjointUnion witnessA1 witnessA2` across all 8 strings of `{0, 1}^3`, together with concrete
separating witnesses where `witnessA1` and `witnessA2` disagree. -/
theorem sch82_witness_disjoint_union_many_one_reduction :
    (wordsOfLen 3).all (fun x =>
      sch82DiagLang witnessA1 witnessA2 witnessG x ==
        disjointUnion witnessA1 witnessA2 (if witnessG x then false :: x else true :: x)) = true ∧
    sch82DiagLang witnessA1 witnessA2 witnessG [true, true, true] = true ∧
    sch82DiagLang witnessA1 witnessA2 witnessG [true, false, true] = false := by
  decide

/-- Combined bundle of all four kernel-checked `decide` witnesses. -/
theorem sch82_all_decide_witnesses :
    (List.range 16).map toyLookbackGap =
      [true, true, true, false, false, false, false,
       true, true, true, true, true, false, false, false, false] ∧
    (wordsOfLen 3 ++ wordsOfLen 4).all (fun x =>
      witnessPatchedEvenLen x == witnessEvenLen x) = true ∧
    evalCNF3 [true, true, false] witnessCNF3 = true ∧
    (wordsOfLen 3).all (fun x =>
      sch82DiagLang witnessA1 witnessA2 witnessG x ==
        disjointUnion witnessA1 witnessA2 (if witnessG x then false :: x else true :: x)) = true :=
  ⟨sch82_witness_lookback_gap_parity,
   sch82_witness_finite_var_patch_agreement.2.2,
   sch82_witness_np_cnf3_gap_intersection.1,
   sch82_witness_disjoint_union_many_one_reduction.1⟩

end PNP.Sch82
