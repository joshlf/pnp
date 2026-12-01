/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.T12ToG1BitNotStep

/-!
# DAG `G_1` Infrastructure, Krajíček–Pudlák Lemma 2.1, & `T¹₂` Axiom / Induction Compilers

This module builds the core DAG `G_1` compilation engine for Buss's bounded arithmetic `T¹₂`
(Krajíček & Pudlák 1990; Krajíček 1995, Ch. 9):

## Contents

1. **Section 1 — `T12BasicAxData` & Unified `G_1^*` Axiom Compiler:**
   Choice-free reification `t12BasicAx_to_nonempty_data` of all ten `T12BasicAx` schemas into
   `T12BasicAxData`, together with uniform polynomial `G_1^*` compilation `g1StarB_t12BasicAxData`.
2. **Section 2 — `GDAGBounded`, Append-Only `GDAGState`, & DAG Rule Combinators:**
   Polynomial-bounded DAG proof wrapper `GDAGBounded`, monotonic append-only line-table builder
   `GDAGState` with persistent line handles `GDAGHandle` (supporting zero-duplication reuse of any
   earlier line), derived `Σ^q_1 ∪ Π^q_1` cut, Tseitin circuit-definition elimination in `G_1`,
   and standalone `GDAGBounded 1` sequent combinators.
3. **Section 3 — Krajíček–Pudlák (1990) Lemma 2.1 (`G_1 ≡_p SG_1`):**
   Structural `G_1^*` atomic substitution congruence `g1Star_substOneFVar_equiv`, additive
   zero-duplication single-variable substitution `GDAGState.applySubstOne`, and capture-free
   two-phase simultaneous atom/constant substitution `GDAGState.applySubstSimult` on existing DAG
   lines.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: `T12BasicAxData` & Unified `G_1^*` Axiom Compiler -/

/-- Constructive `Type`-level reification of `T12BasicAx q` for choice-free proof compilation. -/
inductive T12BasicAxData (ctx : Nat) : PV1SharpFormula ctx → Type
  | pv1Eq {q : PV1QFFormula false ctx} (d : PV1EqAxData ctx q) :
      T12BasicAxData ctx (PV1SharpFormula.ofQF q)
  | leRefl (t : PV1Term false ctx) : T12BasicAxData ctx (.le t t)
  | zeroLe (t : PV1Term false ctx) : T12BasicAxData ctx (.le zeroTerm t)
  | leTrans (t₁ t₂ t₃ : PV1Term false ctx) :
      T12BasicAxData ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
  | leOrGt (t₁ t₂ : PV1Term false ctx) :
      T12BasicAxData ctx (.disj (.le t₁ t₂) (.le (succTerm t₂) t₁))
  | eqSymm (t₁ t₂ : PV1Term false ctx) :
      T12BasicAxData ctx (.impl (.eq t₁ t₂) (.eq t₂ t₁))
  | minLeLeft (t₁ t₂ : PV1Term false ctx) : T12BasicAxData ctx (.le (minTerm t₁ t₂) t₁)
  | minLeRight (t₁ t₂ : PV1Term false ctx) : T12BasicAxData ctx (.le (minTerm t₁ t₂) t₂)
  | bitNotStep (c x y a : PV1Term false ctx) :
      T12BasicAxData ctx (.impl
        (.conj (.le x c) (.conj (.le (succTerm y) x) (.le a (bitNotLenTerm c x))))
        (.conj (.le y c) (.le (succTerm a) (bitNotLenTerm c y))))
  | bitNotTop (c x : PV1Term false ctx) :
      T12BasicAxData ctx (.impl
        (.conj (.le x c) (.le (onesLenTerm c) (bitNotLenTerm c x)))
        (.eq x zeroTerm))

/-- Choice-free `Prop → Nonempty Type` reification of `T12BasicAx q`. -/
theorem t12BasicAx_to_nonempty_data {ctx : Nat} {q : PV1SharpFormula ctx}
    (h : T12BasicAx q) : Nonempty (T12BasicAxData ctx q) := by
  cases h with
  | pv1Eq hq =>
      rcases pv1EqAx_to_nonempty_data hq with ⟨d⟩
      exact ⟨.pv1Eq d⟩
  | leRefl t => exact ⟨.leRefl t⟩
  | zeroLe t => exact ⟨.zeroLe t⟩
  | leTrans t₁ t₂ t₃ => exact ⟨.leTrans t₁ t₂ t₃⟩
  | leOrGt t₁ t₂ => exact ⟨.leOrGt t₁ t₂⟩
  | eqSymm t₁ t₂ => exact ⟨.eqSymm t₁ t₂⟩
  | minLeLeft t₁ t₂ => exact ⟨.minLeLeft t₁ t₂⟩
  | minLeRight t₁ t₂ => exact ⟨.minLeRight t₁ t₂⟩
  | bitNotStep c x y a => exact ⟨.bitNotStep c x y a⟩
  | bitNotTop c x => exact ⟨.bitNotTop c x⟩

/-- Uniform `PolyBound` envelope for any `T12BasicAxData` schema. -/
def t12BasicAxPoly {ctx : Nat} {q : PV1SharpFormula ctx} : T12BasicAxData ctx q → PolyBound
  | .pv1Eq d => pv1EqAxPoly d
  | .leRefl t => proveLePoly (bussLeReflBodyPoly t) t t
  | .zeroLe t => proveLePoly (bussLeZeroBodyPoly t) zeroTerm t
  | .leTrans t₁ t₂ t₃ =>
      impConjLeWrapperPoly (proveLePoly (bussLeTransBodyPoly t₁ t₂ t₃) t₁ t₃) t₁ t₂ t₂ t₃ t₁ t₃
  | .leOrGt t₁ t₂ => t12LeOrGtPoly t₁ t₂
  | .eqSymm t₁ t₂ => t12EqSymmPoly t₁ t₂
  | .minLeLeft t₁ t₂ => t12MinLeLeftPoly t₁ t₂
  | .minLeRight t₁ t₂ => t12MinLeRightPoly t₁ t₂
  | .bitNotStep c x y a => t12BitNotStepPoly c x y a
  | .bitNotTop c x => t12BitNotTopPoly c x

/-- Unified `G_1^*` compilation of all ten `T12BasicAxData` axiom schemas within uniform
polynomial budget `(t12BasicAxPoly d).eval M`. -/
def g1StarB_t12BasicAxData {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    {q : PV1SharpFormula ctx} (d : T12BasicAxData ctx q) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateT12FormPol true m env (.sharp q) :: Δ)
      (polyCost ((t12BasicAxPoly d).eval M) Γ Δ) :=
  match d with
  | .pv1Eq (q := q₀) d₀ =>
      (g1StarB_pv1EqAxData env hA hM d₀ Γ Δ).castHeadR'
        (by
          dsimp only [translateT12FormPol, sigma1bToBussForm]
          rw [sharpToBussForm_ofQF q₀])
  | .leRefl t => g1StarB_buss_leRefl env hA hM t Γ Δ
  | .zeroLe t => g1StarB_buss_leZero env hA hM t Γ Δ
  | .leTrans t₁ t₂ t₃ => g1StarB_buss_leTrans env hA hM t₁ t₂ t₃ Γ Δ
  | .leOrGt t₁ t₂ => g1StarB_t12_leOrGt env hA hM t₁ t₂ Γ Δ
  | .eqSymm t₁ t₂ => g1StarB_t12_eqSymm env hA hM t₁ t₂ Γ Δ
  | .minLeLeft t₁ t₂ => g1StarB_t12_minLeLeft env hA hM t₁ t₂ Γ Δ
  | .minLeRight t₁ t₂ => g1StarB_t12_minLeRight env hA hM t₁ t₂ Γ Δ
  | .bitNotStep c x y a => g1StarB_t12_bitNotStep env hA hM c x y a Γ Δ
  | .bitNotTop c x => g1StarB_t12_bitNotTop env hA hM c x Γ Δ

/-! ## Section 2: `GDAGBounded`, Append-Only `GDAGState`, & DAG Rule Combinators -/

/-- Helper: `isSigOrPi i A = true` from `IsSigmaQ i A = true`. -/
theorem isSigOrPi_of_sig' {i : Nat} {A : QForm} (h : IsSigmaQ i A = true) :
    isSigOrPi i A = true :=
  Bool.or_eq_true_iff.mpr (Or.inl h)

/-- Helper: `isSigOrPi i A = true` from `IsPiQ i A = true`. -/
theorem isSigOrPi_of_pi' {i : Nat} {A : QForm} (h : IsPiQ i A = true) :
    isSigOrPi i A = true :=
  Bool.or_eq_true_iff.mpr (Or.inr h)

/-- Helper: `isSigOrPi 1 A = true` from `IsQFree A = true`. -/
theorem isSigOrPi1_of_isQFree {A : QForm} (h : IsQFree A = true) :
    isSigOrPi 1 A = true :=
  isSigOrPi_of_sig' (isSigmaQ_of_isQFree 1 h)

/-- Helper: `allSigOrPi 1` on cons. -/
theorem allSigOrPi1_cons {A : QForm} {l : List QForm}
    (hA : isSigOrPi 1 A = true) (hl : allSigOrPi 1 l = true) :
    allSigOrPi 1 (A :: l) = true :=
  Bool.and_eq_true_iff.mpr ⟨hA, hl⟩

/-- Helper: head of `allSigOrPi 1 (A :: l)`. -/
theorem allSigOrPi1_head {A : QForm} {l : List QForm} (h : allSigOrPi 1 (A :: l) = true) :
    isSigOrPi 1 A = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- Helper: tail of `allSigOrPi 1 (A :: l)`. -/
theorem allSigOrPi1_tail {A : QForm} {l : List QForm} (h : allSigOrPi 1 (A :: l) = true) :
    allSigOrPi 1 l = true :=
  (Bool.and_eq_true_iff.mp h).2

/-- Helper: `isSigOrPi 1 (.neg A) = isSigOrPi 1 A`. -/
theorem isSigOrPi1_neg (A : QForm) : isSigOrPi 1 (.neg A) = isSigOrPi 1 A := by
  simp only [isSigOrPi, isSigmaQ_neg, isPiQ_neg, Bool.or_comm]

/-- Helper: `allSigOrPi 1` of an append. -/
theorem allSigOrPi1_append {l₁ l₂ : List QForm}
    (h₁ : allSigOrPi 1 l₁ = true) (h₂ : allSigOrPi 1 l₂ = true) :
    allSigOrPi 1 (l₁ ++ l₂) = true := by
  rw [allSigOrPi_append]; exact Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

/-- Helper: `allSigOrPi 1` preserved by adjacent swap. -/
theorem allSigOrPi1_swap {l₁ l₂ : List QForm} {A B : QForm}
    (h : allSigOrPi 1 (l₁ ++ A :: B :: l₂) = true) :
    allSigOrPi 1 (l₁ ++ B :: A :: l₂) = true := by
  simp only [allSigOrPi_append, allSigOrPi_cons, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

/-- Helper: `allSigOrPi 1 (translateSeqPol true m env fs) = true` whenever `AllSigma1b fs` and
every bit-vector in `env` is atomic. -/
theorem allSigOrPi1_translateSeqPol {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {fs : List (BussForm ctx)} (hfs : AllSigma1b fs) :
    allSigOrPi 1 (translateSeqPol true m env fs) = true := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      rcases allSigma1b_cons_iff.mp hfs with ⟨hφ, hRest⟩
      simp only [translateSeqPol, List.map_cons, allSigOrPi_cons, Bool.and_eq_true]
      exact ⟨isSigOrPi_of_sig' (isSigmaQ1_translateBussFormPol_atom m env hA hφ), ih hRest⟩

/-- Size-bounded DAG quantified propositional proof `GDAGProof i Γ Δ` with `gDagSize ≤ B`. -/
structure GDAGBounded (i : Nat) (Γ Δ : List QForm) (B : Nat) : Type where
  proof : GDAGProof i Γ Δ
  size_le : gDagSize proof ≤ B

/-- Monotonically widen the size budget of a `GDAGBounded` proof. -/
def GDAGBounded.mono {i : Nat} {Γ Δ : List QForm} {B₁ B₂ : Nat}
    (d : GDAGBounded i Γ Δ B₁) (h : B₁ ≤ B₂) : GDAGBounded i Γ Δ B₂ :=
  ⟨d.proof, Nat.le_trans d.size_le h⟩

/-- Cast the LHS sequent of a `GDAGBounded` proof along an equality. -/
def GDAGBounded.castL {i : Nat} {Γ₁ Γ₂ Δ : List QForm} {B : Nat}
    (h : Γ₁ = Γ₂) (d : GDAGBounded i Γ₁ Δ B) : GDAGBounded i Γ₂ Δ B := by
  subst h; exact d

/-- Cast the RHS sequent of a `GDAGBounded` proof along an equality. -/
def GDAGBounded.castR {i : Nat} {Γ Δ₁ Δ₂ : List QForm} {B : Nat}
    (h : Δ₁ = Δ₂) (d : GDAGBounded i Γ Δ₁ B) : GDAGBounded i Γ Δ₂ B := by
  subst h; exact d

/-- Cast the leading LHS formula of a `GDAGBounded` proof along an equality. -/
def GDAGBounded.castHeadL {i : Nat} {A A' : QForm} {Γ Δ : List QForm} {B : Nat}
    (h : A = A') (d : GDAGBounded i (A :: Γ) Δ B) : GDAGBounded i (A' :: Γ) Δ B :=
  d.castL (congrArg (· :: Γ) h)

/-- Cast the leading RHS formula of a `GDAGBounded` proof along an equality. -/
def GDAGBounded.castHeadR {i : Nat} {A A' : QForm} {Γ Δ : List QForm} {B : Nat}
    (h : A = A') (d : GDAGBounded i Γ (A :: Δ) B) : GDAGBounded i Γ (A' :: Δ) B :=
  d.castR (congrArg (· :: Δ) h)

/-- Lift any `GStarBounded 1` tree-like proof into `GDAGBounded 1` with identical size. -/
def gStarBToGDagB {Γ Δ : List QForm} {B : Nat}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GStarBounded 1 Γ Δ B) : GDAGBounded 1 Γ Δ B :=
  ⟨gStarToGDag d.proof hΓ hΔ, by
    rw [(gStar_to_gDag_size d.proof hΓ hΔ).1]; exact d.size_le⟩

/-- Line-pair projection of a `GDAGLine` table. -/
def dagLinePairs (lines : List GDAGLine) : List (List QForm × List QForm) :=
  lines.map (fun x => (x.lhs, x.rhs))

/-- Monotonic append-only rank-`1` DAG line table (`G_1`), enabling zero-duplication sharing of
previously derived sequents across arbitrary downstream rules and cuts. -/
structure GDAGState : Type where
  lines : List GDAGLine
  valid : gDagLinesValid (some 1) [] lines = true

/-- Empty initial `GDAGState`. -/
def GDAGState.empty : GDAGState where
  lines := []
  valid := rfl

/-- Total syntactic proof size (`gDagLinesSize`) accumulated in a `GDAGState`. -/
def GDAGState.size (st : GDAGState) : Nat :=
  gDagLinesSize st.lines

/-- Prefix extension relation between two `GDAGState`s. -/
def GDAGState.Extends (st₁ st₂ : GDAGState) : Prop :=
  ∃ suf : List GDAGLine, st₂.lines = st₁.lines ++ suf

/-- Reflexivity of `GDAGState.Extends`. -/
theorem GDAGState.Extends.refl (st : GDAGState) : st.Extends st :=
  ⟨[], (List.append_nil st.lines).symm⟩

/-- Transitivity of `GDAGState.Extends`. -/
theorem GDAGState.Extends.trans {st₁ st₂ st₃ : GDAGState}
    (h₁ : st₁.Extends st₂) (h₂ : st₂.Extends st₃) : st₁.Extends st₃ := by
  rcases h₁ with ⟨s₁, hs₁⟩
  rcases h₂ with ⟨s₂, hs₂⟩
  exact ⟨s₁ ++ s₂, by rw [hs₂, hs₁, List.append_assoc]⟩

/-- Verified index pointing to a derived sequent `Γ ⊢ Δ` inside a `GDAGState`. -/
structure GDAGHandle (st : GDAGState) (Γ Δ : List QForm) : Type where
  idx : Nat
  lt : idx < st.lines.length
  lhs_eq : (st.lines.getD idx ⟨[], [], .botL⟩).lhs = Γ
  rhs_eq : (st.lines.getD idx ⟨[], [], .botL⟩).rhs = Δ

/-- Every `GDAGHandle` persists unchanged across any prefix extension `st₁.Extends st₂`. -/
def GDAGHandle.lift {st₁ st₂ : GDAGState} {Γ Δ : List QForm}
    (hExt : st₁.Extends st₂) (hd : GDAGHandle st₁ Γ Δ) : GDAGHandle st₂ Γ Δ :=
  ⟨hd.idx,
    by
      rcases hExt with ⟨suf, hEq⟩
      rw [hEq, List.length_append]
      have hlt := hd.lt; omega,
    by
      rcases hExt with ⟨suf, hEq⟩
      have hget : st₂.lines.getD hd.idx ⟨[], [], .botL⟩ = st₁.lines.getD hd.idx ⟨[], [], .botL⟩ := by
        rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_append_left hd.lt,
          ← List.getD_eq_getElem?_getD]
      rw [hget]; exact hd.lhs_eq,
    by
      rcases hExt with ⟨suf, hEq⟩
      have hget : st₂.lines.getD hd.idx ⟨[], [], .botL⟩ = st₁.lines.getD hd.idx ⟨[], [], .botL⟩ := by
        rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_append_left hd.lt,
          ← List.getD_eq_getElem?_getD]
      rw [hget]; exact hd.rhs_eq⟩

/-- Cast the LHS sequent of a `GDAGHandle`. -/
def GDAGHandle.castL {st : GDAGState} {Γ₁ Γ₂ Δ : List QForm}
    (h : Γ₁ = Γ₂) (hd : GDAGHandle st Γ₁ Δ) : GDAGHandle st Γ₂ Δ := by
  subst h; exact hd

/-- Cast the RHS sequent of a `GDAGHandle`. -/
def GDAGHandle.castR {st : GDAGState} {Γ Δ₁ Δ₂ : List QForm}
    (h : Δ₁ = Δ₂) (hd : GDAGHandle st Γ Δ₁) : GDAGHandle st Γ Δ₂ := by
  subst h; exact hd

/-- Pair lookup equation for any `GDAGHandle` inside `dagLinePairs st.lines`. -/
theorem GDAGHandle.pair_getD {st : GDAGState} {Γ Δ : List QForm} (hd : GDAGHandle st Γ Δ) :
    (dagLinePairs st.lines).getD hd.idx ([], []) = (Γ, Δ) := by
  have h1 := hd.lhs_eq
  have h2 := hd.rhs_eq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd.lt, Option.getD_some] at h1 h2
  simp only [dagLinePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hd.lt, Option.map_some, Option.getD_some]
  exact Prod.ext h1 h2

/-- Length bound of `hd.idx` inside `dagLinePairs st.lines`. -/
theorem GDAGHandle.lt_pairs {st : GDAGState} {Γ Δ : List QForm} (hd : GDAGHandle st Γ Δ) :
    hd.idx < (dagLinePairs st.lines).length := by
  simp only [dagLinePairs, List.length_map]; exact hd.lt

/-- Result bundle returned by appending lines to a `GDAGState` to produce a new handle. -/
structure GDAGStep (st : GDAGState) (Γ Δ : List QForm) (ΔSize : Nat) : Type where
  state : GDAGState
  ext : st.Extends state
  handle : GDAGHandle state Γ Δ
  size_le : state.size ≤ st.size + ΔSize

/-- Monotonically widen the added-size budget of a `GDAGStep`. -/
def GDAGStep.mono {st : GDAGState} {Γ Δ : List QForm} {B₁ B₂ : Nat}
    (s : GDAGStep st Γ Δ B₁) (h : B₁ ≤ B₂) : GDAGStep st Γ Δ B₂ :=
  ⟨s.state, s.ext, s.handle, Nat.le_trans s.size_le (Nat.add_le_add_left h st.size)⟩

/-- Cast the LHS sequent of a `GDAGStep`. -/
def GDAGStep.castL {st : GDAGState} {Γ₁ Γ₂ Δ : List QForm} {B : Nat}
    (h : Γ₁ = Γ₂) (s : GDAGStep st Γ₁ Δ B) : GDAGStep st Γ₂ Δ B := by
  subst h; exact s

/-- Cast the RHS sequent of a `GDAGStep`. -/
def GDAGStep.castR {st : GDAGState} {Γ Δ₁ Δ₂ : List QForm} {B : Nat}
    (h : Δ₁ = Δ₂) (s : GDAGStep st Γ Δ₁ B) : GDAGStep st Γ Δ₂ B := by
  subst h; exact s

/-- Append a single validated `GDAGLine` onto `st`, paying exactly `seqSize ln.lhs ln.rhs`. -/
def GDAGState.appendLine (st : GDAGState) (ln : GDAGLine)
    (hValid : ln.isValid (some 1) (dagLinePairs st.lines) = true) :
    GDAGStep st ln.lhs ln.rhs (seqSize ln.lhs ln.rhs) := by
  let lines' := st.lines ++ [ln]
  have hVal' : gDagLinesValid (some 1) [] lines' = true := by
    rw [gDagLinesValid_append, st.valid, Bool.true_and, List.nil_append]
    simp only [gDagLinesValid, Bool.and_true]
    exact hValid
  let st' : GDAGState := ⟨lines', hVal'⟩
  have hlt : st.lines.length < lines'.length := by
    simp only [lines', List.length_append, List.length_singleton]; omega
  have hget : lines'.getD st.lines.length ⟨[], [], .botL⟩ = ln := by
    simp only [lines', List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hSz : st'.size = st.size + seqSize ln.lhs ln.rhs := by
    dsimp only [GDAGState.size, st', lines']
    rw [gDagLinesSize_append]
    simp only [gDagLinesSize, Nat.add_zero]
  exact ⟨st', ⟨[ln], rfl⟩, ⟨st.lines.length, hlt, by rw [hget], by rw [hget]⟩, Nat.le_of_eq hSz⟩

/-- Append an entire `GDAGProof 1 Γ Δ` onto `st` by index-shifting, paying exactly `gDagSize p`. -/
def GDAGState.appendProof (st : GDAGState) {Γ Δ : List QForm} (p : GDAGProof 1 Γ Δ) :
    GDAGStep st Γ Δ (gDagSize p) := by
  let off := st.lines.length
  let shifted := p.lines.map (shiftLineIndices off)
  let lines' := st.lines ++ shifted
  have hVal' : gDagLinesValid (some 1) [] lines' = true := by
    rw [gDagLinesValid_append, st.valid, Bool.true_and, List.nil_append]
    have hsh := gDagLinesValid_shift_append (some 1) (dagLinePairs st.lines) [] p.lines p.valid
    simp only [List.append_nil, show (dagLinePairs st.lines).length = off from List.length_map _] at hsh
    exact hsh
  let st' : GDAGState := ⟨lines', hVal'⟩
  have hPos : 0 < p.lines.length := List.length_pos_of_ne_nil p.nonempty
  have hLastLt : p.lines.length - 1 < p.lines.length := Nat.sub_lt hPos Nat.zero_lt_one
  let idx := off + (p.lines.length - 1)
  have hlt : idx < lines'.length := by
    simp only [lines', shifted, idx, off, List.length_append, List.length_map]; omega
  have hget : lines'.getD idx ⟨[], [], .botL⟩ =
      shiftLineIndices off (p.lines.getD (p.lines.length - 1) ⟨[], [], .botL⟩) := by
    simp only [lines', shifted, idx, off, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hLastLt, Option.map_some, Option.getD_some]
  have hL : (lines'.getD idx ⟨[], [], .botL⟩).lhs = Γ := by
    rw [hget]; exact p.last_eq.1
  have hR : (lines'.getD idx ⟨[], [], .botL⟩).rhs = Δ := by
    rw [hget]; exact p.last_eq.2
  have hSz : st'.size = st.size + gDagSize p := by
    dsimp only [GDAGState.size, st', lines', shifted, gDagSize]
    rw [gDagLinesSize_append, gDagLinesSize_map_shift]
  exact ⟨st', ⟨shifted, rfl⟩, ⟨idx, hlt, hL, hR⟩, Nat.le_of_eq hSz⟩

/-- Append a `GDAGBounded 1 Γ Δ B` onto `st`. -/
def GDAGState.appendBounded (st : GDAGState) {Γ Δ : List QForm} {B : Nat}
    (d : GDAGBounded 1 Γ Δ B) : GDAGStep st Γ Δ B :=
  (st.appendProof d.proof).mono d.size_le

/-- Append a `GStarProof 1 Γ Δ` tree-like proof onto `st`. -/
def GDAGState.appendGStar (st : GDAGState) {Γ Δ : List QForm}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GStarProof 1 Γ Δ) : GDAGStep st Γ Δ (gStarSize d) :=
  (st.appendProof (gStarToGDag d hΓ hΔ)).mono (by rw [(gStar_to_gDag_size d hΓ hΔ).1])

/-- Append a `GStarBounded 1 Γ Δ B` tree-like proof onto `st`. -/
def GDAGState.appendGStarB (st : GDAGState) {Γ Δ : List QForm} {B : Nat}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GStarBounded 1 Γ Δ B) : GDAGStep st Γ Δ B :=
  st.appendBounded (gStarBToGDagB hΓ hΔ d)

/-- Prefix validity: any prefix `lines.take k` of a valid `GDAGLine` list is valid. -/
private theorem gDagLinesValid_take (bound : Option Nat) :
    ∀ (prev : List (List QForm × List QForm)) (lines : List GDAGLine) (k : Nat),
      gDagLinesValid bound prev lines = true →
      gDagLinesValid bound prev (lines.take k) = true
  | _, _, 0, _ => rfl
  | _, [], _ + 1, _ => rfl
  | prev, ln :: rest, k + 1, hv => by
      simp only [List.take_succ_cons, gDagLinesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨hv.1, gDagLinesValid_take bound (prev ++ [(ln.lhs, ln.rhs)]) rest k hv.2⟩

/-- Prefix size monotonicity: `gDagLinesSize (lines.take k) ≤ gDagLinesSize lines`. -/
private theorem gDagLinesSize_take_le :
    ∀ (lines : List GDAGLine) (k : Nat),
      gDagLinesSize (lines.take k) ≤ gDagLinesSize lines
  | _, 0 => Nat.zero_le _
  | [], _ + 1 => Nat.le_refl 0
  | ln :: rest, k + 1 => by
      simp only [List.take_succ_cons, gDagLinesSize]
      exact Nat.add_le_add_left (gDagLinesSize_take_le rest k) _

/-- Extract a standalone `GDAGBounded 1 Γ Δ st.size` from any handle `hd` inside `st` by slicing
`st.lines.take (hd.idx + 1)` with zero overhead. -/
def GDAGState.extract {st : GDAGState} {Γ Δ : List QForm} (hd : GDAGHandle st Γ Δ) :
    GDAGBounded 1 Γ Δ st.size := by
  let pref := st.lines.take (hd.idx + 1)
  have hlt := hd.lt
  have hLen : pref.length = hd.idx + 1 := by
    simp only [pref, List.length_take]; omega
  have hNe : pref ≠ [] := by
    intro h; rw [h] at hLen; simp only [List.length_nil] at hLen; omega
  have hLast : pref.getD (pref.length - 1) ⟨[], [], .botL⟩ = st.lines.getD hd.idx ⟨[], [], .botL⟩ := by
    rw [hLen, Nat.add_sub_cancel]
    simp only [pref, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self hd.idx)]
  exact ⟨{
    lines := pref
    valid := gDagLinesValid_take (some 1) [] st.lines (hd.idx + 1) st.valid
    nonempty := hNe
    last_eq := by rw [hLast]; exact ⟨hd.lhs_eq, hd.rhs_eq⟩
  }, gDagLinesSize_take_le st.lines (hd.idx + 1)⟩

/-- Single-line DAG `ax` step on `st`. -/
def GDAGState.ax (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) (hL : A ∈ Γ) (hR : A ∈ Δ) :
    GDAGStep st Γ Δ (seqSize Γ Δ) :=
  st.appendLine ⟨Γ, Δ, .ax A⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, hL, hR, decide_true, Bool.and_self])

/-- Single-line DAG `weakenL` step on an existing handle. -/
def GDAGState.weakenL (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st Γ Δ) : GDAGStep st (A :: Γ) Δ (seqSize (A :: Γ) Δ) :=
  st.appendLine ⟨A :: Γ, Δ, .weakenL hd.idx A⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi1_cons hA hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `weakenR` step on an existing handle. -/
def GDAGState.weakenR (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st Γ Δ) : GDAGStep st Γ (A :: Δ) (seqSize Γ (A :: Δ)) :=
  st.appendLine ⟨Γ, A :: Δ, .weakenR hd.idx A⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi1_cons hA hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `contractL` step on an existing handle. -/
def GDAGState.contractL (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hΓ : allSigOrPi 1 (A :: Γ) = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (A :: A :: Γ) Δ) : GDAGStep st (A :: Γ) Δ (seqSize (A :: Γ) Δ) :=
  st.appendLine ⟨A :: Γ, Δ, .contractL hd.idx A⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `contractR` step on an existing handle. -/
def GDAGState.contractR (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 (A :: Δ) = true)
    (hd : GDAGHandle st Γ (A :: A :: Δ)) : GDAGStep st Γ (A :: Δ) (seqSize Γ (A :: Δ)) :=
  st.appendLine ⟨Γ, A :: Δ, .contractR hd.idx A⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `exchangeL` step on an existing handle. -/
def GDAGState.exchangeL (st : GDAGState) {Γ₁ Γ₂ Δ : List QForm} (A B : QForm)
    (hΓ : allSigOrPi 1 (Γ₁ ++ B :: A :: Γ₂) = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (Γ₁ ++ A :: B :: Γ₂) Δ) :
    GDAGStep st (Γ₁ ++ B :: A :: Γ₂) Δ (seqSize (Γ₁ ++ B :: A :: Γ₂) Δ) :=
  st.appendLine ⟨Γ₁ ++ B :: A :: Γ₂, Δ, .exchangeL hd.idx Γ₁ Γ₂ A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `exchangeR` step on an existing handle. -/
def GDAGState.exchangeR (st : GDAGState) {Γ Δ₁ Δ₂ : List QForm} (A B : QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 (Δ₁ ++ B :: A :: Δ₂) = true)
    (hd : GDAGHandle st Γ (Δ₁ ++ A :: B :: Δ₂)) :
    GDAGStep st Γ (Δ₁ ++ B :: A :: Δ₂) (seqSize Γ (Δ₁ ++ B :: A :: Δ₂)) :=
  st.appendLine ⟨Γ, Δ₁ ++ B :: A :: Δ₂, .exchangeR hd.idx Δ₁ Δ₂ A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `negL` step on an existing handle. -/
def GDAGState.negL (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st Γ (A :: Δ)) :
    GDAGStep st (.neg A :: Γ) Δ (seqSize (.neg A :: Γ) Δ) :=
  st.appendLine ⟨.neg A :: Γ, Δ, .negL hd.idx A⟩ (by
    have hNeg : isSigOrPi 1 (.neg A) = true := by rw [isSigOrPi1_neg]; exact hA
    simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi1_cons hNeg hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `negR` step on an existing handle. -/
def GDAGState.negR (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (A :: Γ) Δ) :
    GDAGStep st Γ (.neg A :: Δ) (seqSize Γ (.neg A :: Δ)) :=
  st.appendLine ⟨Γ, .neg A :: Δ, .negR hd.idx A⟩ (by
    have hNeg : isSigOrPi 1 (.neg A) = true := by rw [isSigOrPi1_neg]; exact hA
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi1_cons hNeg hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `andL` step on an existing handle. -/
def GDAGState.andL (st : GDAGState) {Γ Δ : List QForm} (A B : QForm)
    (hAB : isSigOrPi 1 (.and A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (A :: B :: Γ) Δ) :
    GDAGStep st (.and A B :: Γ) Δ (seqSize (.and A B :: Γ) Δ) :=
  st.appendLine ⟨.and A B :: Γ, Δ, .andL hd.idx A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi1_cons hAB hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, List.drop, decide_true, Bool.and_self])

/-- Single-line DAG `andR` step between two existing handles. -/
def GDAGState.andR (st : GDAGState) {Γ Δ : List QForm} (A B : QForm)
    (hAB : isSigOrPi 1 (.and A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd₁ : GDAGHandle st Γ (A :: Δ)) (hd₂ : GDAGHandle st Γ (B :: Δ)) :
    GDAGStep st Γ (.and A B :: Δ) (seqSize Γ (.and A B :: Δ)) :=
  st.appendLine ⟨Γ, .and A B :: Δ, .andR hd₁.idx hd₂.idx A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi1_cons hAB hΔ,
      hd₁.lt_pairs, hd₂.lt_pairs, hd₁.pair_getD, hd₂.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `orL` step between two existing handles. -/
def GDAGState.orL (st : GDAGState) {Γ Δ : List QForm} (A B : QForm)
    (hAB : isSigOrPi 1 (.or A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd₁ : GDAGHandle st (A :: Γ) Δ) (hd₂ : GDAGHandle st (B :: Γ) Δ) :
    GDAGStep st (.or A B :: Γ) Δ (seqSize (.or A B :: Γ) Δ) :=
  st.appendLine ⟨.or A B :: Γ, Δ, .orL hd₁.idx hd₂.idx A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi1_cons hAB hΓ, hΔ,
      hd₁.lt_pairs, hd₂.lt_pairs, hd₁.pair_getD, hd₂.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `orR` step on an existing handle. -/
def GDAGState.orR (st : GDAGState) {Γ Δ : List QForm} (A B : QForm)
    (hAB : isSigOrPi 1 (.or A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st Γ (A :: B :: Δ)) :
    GDAGStep st Γ (.or A B :: Δ) (seqSize Γ (.or A B :: Δ)) :=
  st.appendLine ⟨Γ, .or A B :: Δ, .orR hd.idx A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi1_cons hAB hΔ,
      hd.lt_pairs, hd.pair_getD, List.drop, decide_true, Bool.and_self])

/-- Single-line DAG `impL` step between two existing handles. -/
def GDAGState.impL (st : GDAGState) {Γ Δ : List QForm} (A B : QForm)
    (hAB : isSigOrPi 1 (.imp A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd₁ : GDAGHandle st Γ (A :: Δ)) (hd₂ : GDAGHandle st (B :: Γ) Δ) :
    GDAGStep st (.imp A B :: Γ) Δ (seqSize (.imp A B :: Γ) Δ) :=
  st.appendLine ⟨.imp A B :: Γ, Δ, .impL hd₁.idx hd₂.idx A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi1_cons hAB hΓ, hΔ,
      hd₁.lt_pairs, hd₂.lt_pairs, hd₁.pair_getD, hd₂.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `impR` step on an existing handle. -/
def GDAGState.impR (st : GDAGState) {Γ Δ : List QForm} (A B : QForm)
    (hAB : isSigOrPi 1 (.imp A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (A :: Γ) (B :: Δ)) :
    GDAGStep st Γ (.imp A B :: Δ) (seqSize Γ (.imp A B :: Δ)) :=
  st.appendLine ⟨Γ, .imp A B :: Δ, .impR hd.idx A B⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi1_cons hAB hΔ,
      hd.lt_pairs, hd.pair_getD, decide_true, Bool.and_self])

/-- Single-line DAG `exL` step on an existing handle. -/
def GDAGState.exL (st : GDAGState) {Γ Δ : List QForm} (A : QForm) (q : Nat)
    (hEx : isSigOrPi 1 (.ex A) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hFresh : freshForSeq q Γ Δ A = true)
    (hd : GDAGHandle st (openQ 0 (.fvar q) A :: Γ) Δ) :
    GDAGStep st (.ex A :: Γ) Δ (seqSize (.ex A :: Γ) Δ) :=
  st.appendLine ⟨.ex A :: Γ, Δ, .exL hd.idx A q⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi1_cons hEx hΓ, hΔ,
      hd.lt_pairs, hd.pair_getD, hFresh, decide_true, Bool.and_self])

/-- Single-line DAG `Σ^q_1`-cut between any two existing handles (zero duplication). -/
def GDAGState.cutSig1 (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) (hSig : IsSigmaQ 1 A = true)
    (hd₁ : GDAGHandle st Γ (A :: Δ)) (hd₂ : GDAGHandle st (A :: Γ) Δ) :
    GDAGStep st Γ Δ (seqSize Γ Δ) :=
  st.appendLine ⟨Γ, Δ, .cut hd₁.idx hd₂.idx A⟩ (by
    simp only [GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, hΓ, hΔ, hSig,
      hd₁.lt_pairs, hd₂.lt_pairs, hd₁.pair_getD, hd₂.pair_getD, decide_true, Bool.and_self])

/-- Derived DAG `Σ^q_1 ∪ Π^q_1`-cut between any two existing handles in at most `3` DAG lines
(zero subproof duplication; negates `Π^q_1` cut formulas into `Σ^q_1`). -/
def GDAGState.cutSigOrPi (st : GDAGState) {Γ Δ : List QForm} (A : QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) (hA : isSigOrPi 1 A = true)
    (hd₁ : GDAGHandle st Γ (A :: Δ)) (hd₂ : GDAGHandle st (A :: Γ) Δ) :
    GDAGStep st Γ Δ (3 * seqSize Γ Δ + 2 * qSize A + 2) := by
  by_cases hSig : IsSigmaQ 1 A = true
  · exact (st.cutSig1 A hΓ hΔ hSig hd₁ hd₂).mono (by omega)
  · have hPi : IsPiQ 1 A = true := by
      rcases Bool.or_eq_true_iff.mp hA with hs | hp
      · exact absurd hs hSig
      · exact hp
    have hNegSig : IsSigmaQ 1 (.neg A) = true := by rw [isSigmaQ_neg]; exact hPi
    let s1 := st.negL A hA hΓ hΔ hd₁
    let s2 := s1.state.negR A hA hΓ hΔ (hd₂.lift s1.ext)
    let s3 := s2.state.cutSig1 (.neg A) hΓ hΔ hNegSig s2.handle (s1.handle.lift s2.ext)
    refine ⟨s3.state, s1.ext.trans (s2.ext.trans s3.ext), s3.handle, ?_⟩
    have hSz1 : seqSize (.neg A :: Γ) Δ = seqSize Γ Δ + qSize A + 1 := by
      simp only [seqSize, qListSize, qSize]; omega
    have hSz2 : seqSize Γ (.neg A :: Δ) = seqSize Γ Δ + qSize A + 1 := by
      simp only [seqSize, qListSize, qSize]; omega
    have hb1 := s1.size_le
    have hb2 := s2.size_le
    have hb3 := s3.size_le
    omega

/-- Pure `Nat` arithmetic helper for `bubbleAtLAux` / `bubbleAtRAux` (no `GDAGState` in scope). -/
private theorem bubble_step_arith {sz0 sz1 sz2 k S₁ S₂ S : Nat}
    (h1 : sz1 ≤ sz0 + S₁) (h2 : sz2 ≤ sz1 + k * S₂) (hE1 : S₁ = S) (hE2 : S₂ = S) :
    sz2 ≤ sz0 + (k + 1) * S := by
  subst hE1; subst hE2
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Helper: structural recursion for `GDAGState.bubbleAtL`. -/
private def bubbleAtLAux (A : QForm) :
    ∀ (rem : List QForm) (st : GDAGState) (done post Δ : List QForm),
      isSigOrPi 1 A = true → allSigOrPi 1 done = true →
      allSigOrPi 1 rem = true → allSigOrPi 1 post = true → allSigOrPi 1 Δ = true →
      GDAGHandle st (done ++ A :: (rem ++ post)) Δ →
      GDAGStep st ((done ++ rem) ++ A :: post) Δ
        (rem.length * seqSize (done ++ A :: (rem ++ post)) Δ)
  | [], st, done, post, Δ, _, _, _, _, _, hd =>
      ⟨st, .refl st, hd.castL (by simp only [List.append_nil, List.nil_append]), by
        simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | b :: rest, st, done, post, Δ, hA, hDone, hRem, hPost, hΔ, hd =>
      let hb := allSigOrPi1_head hRem
      let hRest := allSigOrPi1_tail hRem
      let hSwap : allSigOrPi 1 (done ++ b :: A :: (rest ++ post)) = true :=
        allSigOrPi1_append hDone (allSigOrPi1_cons hb (allSigOrPi1_cons hA
          (allSigOrPi1_append hRest hPost)))
      let s1 := st.exchangeL (Γ₁ := done) (Γ₂ := rest ++ post) A b hSwap hΔ hd
      have hEq2 : done ++ b :: A :: (rest ++ post) = (done ++ [b]) ++ A :: (rest ++ post) := by
        simp only [List.append_assoc, List.singleton_append]
      let hDone' : allSigOrPi 1 (done ++ [b]) = true :=
        allSigOrPi1_append hDone (allSigOrPi1_cons hb rfl)
      let s2 := bubbleAtLAux A rest s1.state (done ++ [b]) post Δ hA hDone' hRest hPost hΔ
        (s1.handle.castL hEq2)
      have hEqEnd : ((done ++ [b]) ++ rest) ++ A :: post = (done ++ b :: rest) ++ A :: post := by
        simp only [List.append_assoc, List.singleton_append]
      have hS1 : seqSize (done ++ b :: A :: (rest ++ post)) Δ =
          seqSize (done ++ A :: ((b :: rest) ++ post)) Δ := by
        simp only [seqSize, qListSize, qListSize_append, List.cons_append]; omega
      have hS2 : seqSize ((done ++ [b]) ++ A :: (rest ++ post)) Δ =
          seqSize (done ++ A :: ((b :: rest) ++ post)) Δ := by
        simp only [seqSize, qListSize, qListSize_append, List.cons_append]; omega
      ⟨s2.state, s1.ext.trans s2.ext, s2.handle.castL hEqEnd,
        bubble_step_arith s1.size_le s2.size_le hS1 hS2⟩

/-- Bubble a formula `A` past `rem` on the LHS (`done ++ A :: (rem ++ post) ↦ (done ++ rem) ++ A :: post`)
in `rem.length` DAG `exchangeL` lines. -/
def GDAGState.bubbleAtL (st : GDAGState) (A : QForm) (done rem post Δ : List QForm)
    (hA : isSigOrPi 1 A = true) (hDone : allSigOrPi 1 done = true)
    (hRem : allSigOrPi 1 rem = true) (hPost : allSigOrPi 1 post = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (done ++ A :: (rem ++ post)) Δ) :
    GDAGStep st ((done ++ rem) ++ A :: post) Δ
      (rem.length * seqSize (done ++ A :: (rem ++ post)) Δ) :=
  bubbleAtLAux A rem st done post Δ hA hDone hRem hPost hΔ hd

/-- Bubble the head formula `A` past a prefix `pre` on the LHS (`A :: (pre ++ post) ↦ pre ++ A :: post`). -/
def GDAGState.bubbleHeadL (st : GDAGState) (A : QForm) (pre post Δ : List QForm)
    (hA : isSigOrPi 1 A = true) (hPre : allSigOrPi 1 pre = true)
    (hPost : allSigOrPi 1 post = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (A :: (pre ++ post)) Δ) :
    GDAGStep st (pre ++ A :: post) Δ (pre.length * seqSize (A :: (pre ++ post)) Δ) :=
  st.bubbleAtL A [] pre post Δ hA rfl hPre hPost hΔ hd

/-- Helper: structural recursion for `GDAGState.bubbleAtR`. -/
private def bubbleAtRAux (A : QForm) (Γ : List QForm) :
    ∀ (rem : List QForm) (st : GDAGState) (done post : List QForm),
      isSigOrPi 1 A = true → allSigOrPi 1 Γ = true → allSigOrPi 1 done = true →
      allSigOrPi 1 rem = true → allSigOrPi 1 post = true →
      GDAGHandle st Γ (done ++ A :: (rem ++ post)) →
      GDAGStep st Γ ((done ++ rem) ++ A :: post)
        (rem.length * seqSize Γ (done ++ A :: (rem ++ post)))
  | [], st, done, post, _, _, _, _, _, hd =>
      ⟨st, .refl st, hd.castR (by simp only [List.append_nil, List.nil_append]), by
        simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | b :: rest, st, done, post, hA, hΓ, hDone, hRem, hPost, hd =>
      let hb := allSigOrPi1_head hRem
      let hRest := allSigOrPi1_tail hRem
      let hSwap : allSigOrPi 1 (done ++ b :: A :: (rest ++ post)) = true :=
        allSigOrPi1_append hDone (allSigOrPi1_cons hb (allSigOrPi1_cons hA
          (allSigOrPi1_append hRest hPost)))
      let s1 := st.exchangeR (Δ₁ := done) (Δ₂ := rest ++ post) A b hΓ hSwap hd
      have hEq2 : done ++ b :: A :: (rest ++ post) = (done ++ [b]) ++ A :: (rest ++ post) := by
        simp only [List.append_assoc, List.singleton_append]
      let hDone' : allSigOrPi 1 (done ++ [b]) = true :=
        allSigOrPi1_append hDone (allSigOrPi1_cons hb rfl)
      let s2 := bubbleAtRAux A Γ rest s1.state (done ++ [b]) post hA hΓ hDone' hRest hPost
        (s1.handle.castR hEq2)
      have hEqEnd : ((done ++ [b]) ++ rest) ++ A :: post = (done ++ b :: rest) ++ A :: post := by
        simp only [List.append_assoc, List.singleton_append]
      have hS1 : seqSize Γ (done ++ b :: A :: (rest ++ post)) =
          seqSize Γ (done ++ A :: ((b :: rest) ++ post)) := by
        simp only [seqSize, qListSize, qListSize_append, List.cons_append]; omega
      have hS2 : seqSize Γ ((done ++ [b]) ++ A :: (rest ++ post)) =
          seqSize Γ (done ++ A :: ((b :: rest) ++ post)) := by
        simp only [seqSize, qListSize, qListSize_append, List.cons_append]; omega
      ⟨s2.state, s1.ext.trans s2.ext, s2.handle.castR hEqEnd,
        bubble_step_arith s1.size_le s2.size_le hS1 hS2⟩

/-- Bubble a formula `A` past `rem` on the RHS (`done ++ A :: (rem ++ post) ↦ (done ++ rem) ++ A :: post`)
in `rem.length` DAG `exchangeR` lines. -/
def GDAGState.bubbleAtR (st : GDAGState) (A : QForm) (Γ done rem post : List QForm)
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hDone : allSigOrPi 1 done = true)
    (hRem : allSigOrPi 1 rem = true) (hPost : allSigOrPi 1 post = true)
    (hd : GDAGHandle st Γ (done ++ A :: (rem ++ post))) :
    GDAGStep st Γ ((done ++ rem) ++ A :: post)
      (rem.length * seqSize Γ (done ++ A :: (rem ++ post))) :=
  bubbleAtRAux A Γ rem st done post hA hΓ hDone hRem hPost hd

/-- Bubble the head formula `A` past a prefix `pre` on the RHS (`A :: (pre ++ post) ↦ pre ++ A :: post`). -/
def GDAGState.bubbleHeadR (st : GDAGState) (A : QForm) (Γ pre post : List QForm)
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true)
    (hPre : allSigOrPi 1 pre = true) (hPost : allSigOrPi 1 post = true)
    (hd : GDAGHandle st Γ (A :: (pre ++ post))) :
    GDAGStep st Γ (pre ++ A :: post) (pre.length * seqSize Γ (A :: (pre ++ post))) :=
  st.bubbleAtR A Γ [] pre post hA hΓ rfl hPre hPost hd

/-- Helper: structural recursion for `GDAGState.weakenListL`. -/
private def weakenListLAux :
    ∀ (es : List QForm) (st : GDAGState) {Γ Δ : List QForm},
      allSigOrPi 1 es = true → allSigOrPi 1 Γ = true → allSigOrPi 1 Δ = true →
      GDAGHandle st Γ Δ →
      GDAGStep st (es ++ Γ) Δ (es.length * (qListSize es + seqSize Γ Δ))
  | [], st, _, _, _, _, _, hd =>
      ⟨st, .refl st, hd, by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | e :: rest, st, Γ, Δ, hes, hΓ, hΔ, hd => by
      have he := allSigOrPi1_head hes
      have hRest := allSigOrPi1_tail hes
      let s1 := weakenListLAux rest st hRest hΓ hΔ hd
      let s2 := s1.state.weakenL e he (allSigOrPi1_append hRest hΓ) hΔ s1.handle
      refine ⟨s2.state, s1.ext.trans s2.ext, s2.handle, ?_⟩
      have hb1 := s1.size_le; have hb2 := s2.size_le
      have hSz : seqSize (e :: (rest ++ Γ)) Δ = qListSize (e :: rest) + seqSize Γ Δ := by
        simp only [seqSize, qListSize, qListSize_append]; omega
      have hMono : rest.length * (qListSize rest + seqSize Γ Δ) ≤
          rest.length * (qListSize (e :: rest) + seqSize Γ Δ) :=
        Nat.mul_le_mul_left _ (by simp only [qListSize]; omega)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Weaken a list of formulas `es` onto the front of the LHS of a handle in `GDAGState`. -/
def GDAGState.weakenListL (st : GDAGState) (es : List QForm) {Γ Δ : List QForm}
    (hes : allSigOrPi 1 es = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st Γ Δ) :
    GDAGStep st (es ++ Γ) Δ (es.length * (qListSize es + seqSize Γ Δ)) :=
  weakenListLAux es st hes hΓ hΔ hd

/-- Pure `Nat` arithmetic helper for `unpackConjLAux` (no `GDAGState` in scope). -/
private theorem unpackConj_step_arith {sz0 sz1 sz2 sz3 sz4 k sB sR sSw sAn S : Nat}
    (hb1 : sz1 ≤ sz0 + k * sB) (hb2 : sz2 ≤ sz1 + (k + 2) * (k + 2) * sR)
    (hb3 : sz3 ≤ sz2 + sSw) (hb4 : sz4 ≤ sz3 + sAn)
    (hB : sB ≤ S) (hR : sR ≤ S) (hSw : sSw ≤ S) (hAn : sAn ≤ S) :
    sz4 ≤ sz0 + (k + 3) * (k + 3) * S := by
  have h1 : k * sB ≤ k * S := Nat.mul_le_mul_left k hB
  have h2 : (k + 2) * (k + 2) * sR ≤ (k + 2) * (k + 2) * S := Nat.mul_le_mul_left _ hR
  have hCoef : k + (k + 2) * (k + 2) + 1 + 1 ≤ (k + 3) * (k + 3) := by
    have hE1 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hE2 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  have hm := Nat.mul_le_mul_right S hCoef
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul] at hm
  omega

/-- Pure `Nat` helper: `qSize (qConj xs) ≤ qListSize xs + xs.length + 1`. -/
private theorem qSize_qConj_le_local : ∀ xs : List QForm, qSize (qConj xs) ≤ qListSize xs + xs.length + 1
  | [] => by simp only [qConj, qSize, qListSize, List.length_nil]; decide
  | a :: bs => by
      have ih := qSize_qConj_le_local bs
      simp only [qConj, qSize, qListSize, List.length_cons]; omega

/-- Helper: `IsSigmaQ 1 (qConj xs) = true` when every element of `xs` is `Σ^q_1`. -/
private theorem isSigmaQ1_qConj_local : ∀ xs : List QForm,
    (∀ x ∈ xs, IsSigmaQ 1 x = true) → IsSigmaQ 1 (qConj xs) = true
  | [], _ => rfl
  | a :: bs, h => isSigmaQ_and_succ (h a List.mem_cons_self)
      (isSigmaQ1_qConj_local bs fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Helper: structural recursion for `GDAGState.unpackConjL`. -/
private def unpackConjLAux :
    ∀ (fs : List QForm) (st : GDAGState) {Γ Δ : List QForm},
      (∀ f ∈ fs, IsSigmaQ 1 f = true) →
      allSigOrPi 1 Γ = true → allSigOrPi 1 Δ = true →
      GDAGHandle st (fs ++ Γ) Δ →
      GDAGStep st (qConj fs :: Γ) Δ
        ((fs.length + 2) * (fs.length + 2) * (qListSize fs + seqSize Γ Δ + fs.length + 3))
  | [], st, Γ, Δ, _, hΓ, hΔ, hd =>
      (st.weakenL .top rfl hΓ hΔ hd).mono (by
        simp only [qConj, seqSize, qListSize, qSize, List.length_nil]; omega)
  | f :: tail, st, Γ, Δ, hfs, hΓ, hΔ, hd =>
      let hfS : IsSigmaQ 1 f = true := hfs f List.mem_cons_self
      let hf : isSigOrPi 1 f = true := isSigOrPi_of_sig' hfS
      let hTailS : ∀ x ∈ tail, IsSigmaQ 1 x = true := fun x hx => hfs x (List.mem_cons_of_mem _ hx)
      let hTailSig : IsSigmaQ 1 (qConj tail) = true := isSigmaQ1_qConj_local tail hTailS
      let hAndSig : IsSigmaQ 1 (.and f (qConj tail)) = true := isSigmaQ_and_succ hfS hTailSig
      let hTailAll : allSigOrPi 1 tail = true := by
        simp only [allSigOrPi, List.all_eq_true]
        exact fun x hx => isSigOrPi_of_sig' (hTailS x hx)
      let sBub := st.bubbleHeadL f tail Γ Δ hf hTailAll hΓ hΔ hd
      let sRec := unpackConjLAux tail sBub.state hTailS (allSigOrPi1_cons hf hΓ) hΔ sBub.handle
      let sSwap := sRec.state.exchangeL (Γ₁ := []) (Γ₂ := Γ) (qConj tail) f
        (allSigOrPi1_cons hf (allSigOrPi1_cons (isSigOrPi_of_sig' hTailSig) hΓ)) hΔ sRec.handle
      let sAnd := sSwap.state.andL f (qConj tail) (isSigOrPi_of_sig' hAndSig) hΓ hΔ sSwap.handle
      ⟨sAnd.state, sBub.ext.trans (sRec.ext.trans (sSwap.ext.trans sAnd.ext)), sAnd.handle,
        unpackConj_step_arith sBub.size_le sRec.size_le sSwap.size_le sAnd.size_le
          (by simp only [seqSize, qListSize, qListSize_append]; omega)
          (by simp only [seqSize, qListSize, List.length_cons]; omega)
          (by have hQ := qSize_qConj_le_local tail
              simp only [List.nil_append, seqSize, qListSize, List.length_cons] at hQ ⊢; omega)
          (by have hQ := qSize_qConj_le_local tail
              simp only [seqSize, qListSize, qSize, List.length_cons] at hQ ⊢; omega)⟩

/-- Peel a list of `Σ^q_1` formulas on the LHS into `qConj fs` in `GDAGState`. -/
def GDAGState.unpackConjL (st : GDAGState) (fs : List QForm) {Γ Δ : List QForm}
    (hfs : ∀ f ∈ fs, IsSigmaQ 1 f = true)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (fs ++ Γ) Δ) :
    GDAGStep st (qConj fs :: Γ) Δ
      ((fs.length + 2) * (fs.length + 2) * (qListSize fs + seqSize Γ Δ + fs.length + 3)) :=
  unpackConjLAux fs st hfs hΓ hΔ hd

/-- Closing variable `v` with `closeOne k v φ` eliminates all free occurrences of `v`. -/
private theorem usesVarQ_closeOne_self' (v : Nat) :
    ∀ (k : Nat) (φ : QForm), usesVarQ v (closeOne k v φ) = false
  | _, .bot | _, .top | _, .bvar _ => rfl
  | _, .fvar u => by
      dsimp only [closeOne]
      by_cases h : u = v
      · subst h; simp only [↓reduceIte, usesVarQ]
      · simp only [h, ↓reduceIte, usesVarQ, decide_false]
  | k, .neg φ => usesVarQ_closeOne_self' v k φ
  | k, .ex φ | k, .all φ => usesVarQ_closeOne_self' v (k + 1) φ
  | k, .and φ ψ | k, .or φ ψ | k, .imp φ ψ => by
      simp only [closeOne, usesVarQ, Bool.or_eq_false_iff]
      exact ⟨usesVarQ_closeOne_self' v k φ, usesVarQ_closeOne_self' v k ψ⟩

/-- Pure `Nat` arithmetic helper for `multiExLAux` (no `GDAGState` in scope). -/
private theorem multiExL_step_arith {sz0 sz1 sz2 k S S2 : Nat}
    (h1 : sz1 ≤ sz0 + k * (S + k)) (h2 : sz2 ≤ sz1 + S2) (hE : S2 = S + (k + 1)) :
    sz2 ≤ sz0 + (k + 1) * (S + (k + 1)) := by
  have hm : k * (S + k) ≤ k * (S + (k + 1)) := Nat.mul_le_mul_left k (by omega)
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Helper: structural recursion for `GDAGState.multiExL`. -/
private def multiExLAux {Γ Δ : List QForm} {φ : QForm}
    (hSig : IsSigmaQ 1 φ = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (vs : List Nat) (st : GDAGState),
      (∀ v ∈ vs, ∀ g ∈ Γ, usesVarQ v g = false) →
      (∀ v ∈ vs, ∀ d ∈ Δ, usesVarQ v d = false) →
      GDAGHandle st (φ :: Γ) Δ →
      GDAGStep st (closeExVars vs φ :: Γ) Δ
        (vs.length * (seqSize (φ :: Γ) Δ + vs.length))
  | [], st, _, _, hd =>
      ⟨st, .refl st, hd, by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | v :: rest, st, hFrΓ, hFrΔ, hd =>
      let hlc : lcQ 0 φ = true := (Bool.and_eq_true_iff.mp hSig).2
      let s1 := multiExLAux hSig hΓ hΔ rest st
        (fun u hu => hFrΓ u (List.mem_cons_of_mem _ hu))
        (fun u hu => hFrΔ u (List.mem_cons_of_mem _ hu)) hd
      let hExSig : IsSigmaQ 1 (closeExVars (v :: rest) φ) = true :=
        isSigmaQ_closeExVars hSig (v :: rest)
      let hFresh : freshForSeq v Γ Δ (closeOne 0 v (closeExVars rest φ)) = true :=
        freshForSeq_of_forall
          (hFrΓ v List.mem_cons_self)
          (hFrΔ v List.mem_cons_self)
          (usesVarQ_closeOne_self' v 0 (closeExVars rest φ))
      have hOpen : openQ 0 (.fvar v) (closeOne 0 v (closeExVars rest φ)) = closeExVars rest φ :=
        openQ_closeExVars_self v rest hlc
      let s2 := s1.state.exL (closeOne 0 v (closeExVars rest φ)) v
        (isSigOrPi_of_sig' hExSig) hΓ hΔ hFresh (s1.handle.castL (congrArg (· :: Γ) hOpen.symm))
      ⟨s2.state, s1.ext.trans s2.ext, s2.handle,
        multiExL_step_arith s1.size_le s2.size_le (by
          change seqSize (closeExVars (v :: rest) φ :: Γ) Δ = _
          simp only [seqSize, qListSize, qSize_closeExVars, List.length_cons]; omega)⟩

/-- Peel a block of closed existentials `closeExVars vs φ` on the LHS of a handle in `GDAGState`
using `vs.length` DAG `exL` lines. -/
def GDAGState.multiExL (st : GDAGState) {Γ Δ : List QForm} {φ : QForm}
    (hSig : IsSigmaQ 1 φ = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (vs : List Nat)
    (hFrΓ : ∀ v ∈ vs, ∀ g ∈ Γ, usesVarQ v g = false)
    (hFrΔ : ∀ v ∈ vs, ∀ d ∈ Δ, usesVarQ v d = false)
    (hd : GDAGHandle st (φ :: Γ) Δ) :
    GDAGStep st (closeExVars vs φ :: Γ) Δ
      (vs.length * (seqSize (φ :: Γ) Δ + vs.length)) :=
  multiExLAux hSig hΓ hΔ vs st hFrΓ hFrΔ hd

/-- Every formula in `circuitDefListAux b gs` is quantifier-free whenever `gatesInputsQFree gs = true`. -/
private theorem isQFree_of_mem_circuitDefListAux (b : Nat) :
    ∀ (gs : List GateOp), gatesInputsQFree gs = true →
      ∀ f ∈ circuitDefListAux b gs, IsQFree f = true
  | [], _, _, hf => nomatch hf
  | op :: prev, hqf, f, hf => by
      rcases Bool.and_eq_true_iff.mp hqf with ⟨hOp, hPrev⟩
      rcases List.mem_cons.mp hf with rfl | hMem
      · exact isQFree_qIff rfl (isQFree_gateOp_toQForm b hOp)
      · exact isQFree_of_mem_circuitDefListAux b prev hPrev f hMem

/-- Pure `Nat` budget collapse for `GDAGState.elimCircuitDef` (zero `QCircuit` / `GDAGState` in scope). -/
private theorem elimCircuitDef_arith
    {sz0 sz1 sz2 sz3 sz4 cSz cLeaf qDefL qDef totSz lenΓ lenΔ S : Nat}
    (hb1 : sz1 ≤ sz0 + (cSz + 2) * (cSz + 2) * (qDefL + S + cSz + 3))
    (hb2 : sz2 ≤ sz1 + cSz * (qDef + S + cSz))
    (hb3 : sz3 ≤ sz2 + totSz)
    (hb4 : sz4 ≤ sz3 + S)
    (hQ : qDefL ≤ cSz * (2 * cLeaf + 9))
    (hD : qDef ≤ cSz * (2 * cLeaf + 10) + 1)
    (hTot : totSz ≤ (cSz + 1) * (4 * cSz + 15) * (S + (cSz + 1) * (2 * cLeaf + 12))) :
    let P := (cSz + 1) * (12 * cLeaf + 80) + 120
    sz4 ≤ sz0 + (2 * P) * (lenΓ + lenΔ + 2 * P + 20) ^ 2 * (S + 2 * P + 20) := by
  intro P
  set N := lenΓ + lenΔ + 2 * P + 20
  set M := S + 2 * P + 20
  have hPge : 120 ≤ P := by dsimp only [P]; omega
  have hCs8 : 8 * (cSz + 1) ≤ P := by
    have h1 : (cSz + 1) * 8 ≤ (cSz + 1) * (12 * cLeaf + 80) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [P]; omega
  have hBig : cSz * (2 * cLeaf + 10) + cSz + 3 ≤ P := by
    have h1 : cSz * (2 * cLeaf + 10) + cSz = cSz * (2 * cLeaf + 11) := (Nat.mul_succ cSz _).symm
    have h2 : cSz * (2 * cLeaf + 11) ≤ (cSz + 1) * (12 * cLeaf + 80) :=
      Nat.mul_le_mul (Nat.le_succ _) (by omega)
    dsimp only [P]; omega
  have hQLe : qDefL + cSz + 3 ≤ 2 * P := by
    have h1 : cSz * (2 * cLeaf + 9) ≤ cSz * (2 * cLeaf + 10) := Nat.mul_le_mul_left cSz (by omega)
    omega
  have hDLe : qDef + cSz ≤ 2 * P := by omega
  have hLeafLe : (cSz + 1) * (2 * cLeaf + 12) ≤ P := by
    have h1 : (cSz + 1) * (2 * cLeaf + 12) ≤ (cSz + 1) * (12 * cLeaf + 80) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [P]; omega
  have hN1 : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
  have hNsq : (cSz + 2) * (cSz + 2) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have h1Le : (cSz + 2) * (cSz + 2) * (qDefL + S + cSz + 3) ≤ N * N * M :=
    Nat.mul_le_mul hNsq (by omega)
  have h2Le : cSz * (qDef + S + cSz) ≤ N * N * M := by
    have hc : cSz ≤ N * N := Nat.le_trans (by omega : cSz ≤ cSz + 2)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < cSz + 2)) hNsq)
    exact Nat.mul_le_mul hc (by omega)
  have hTotLe : totSz ≤ N * N * M := by
    have hA : (cSz + 1) * (4 * cSz + 15) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans hTot (Nat.mul_le_mul hA (by omega))
  have hCutLe : S ≤ N * N * M := Nat.le_trans (by omega : S ≤ M) (Nat.le_mul_of_pos_left M hN1)
  have h4Le : 4 * (N * N * M) ≤ (2 * P) * N ^ 2 * M := by
    rw [Nat.pow_two, ← Nat.mul_assoc 4 (N * N) M]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right (N * N) (by omega))
  omega

/-- Eliminate a fresh circuit's Tseitin gate equations `circuitDefList c b` from the LHS of any
`GDAGHandle` inside `GDAGState` (exact DAG analogue of `g1StarB_elimCircuitDef`). -/
def GDAGState.elimCircuitDef (st : GDAGState) (c : QCircuit) (b : Nat) (Γ Δ : List QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hFrΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hFrΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (hdCont : GDAGHandle st (circuitDefList c b ++ Γ) Δ) :
    GDAGStep st Γ Δ (polyCost (2 * circuitPackBudget c) Γ Δ) :=
  let hDefQF : IsQFree (circuitDef c b) = true := isQFree_circuitDef c b hqf
  let hDefSig : IsSigmaQ 1 (circuitDef c b) = true := isSigmaQ_of_isQFree 1 hDefQF
  let hTotSig : IsSigmaQ 1 (closeExVars (varRange b c.size) (circuitDef c b)) = true :=
    isSigmaQ_closeExVars hDefSig _
  let hDefMemSig : ∀ f ∈ circuitDefList c b, IsSigmaQ 1 f = true := fun f hf =>
    isSigmaQ_of_isQFree 1 (isQFree_of_mem_circuitDefListAux b c.gatesRev hqf f hf)
  let sUnp := st.unpackConjL (circuitDefList c b) hDefMemSig hΓ hΔ hdCont
  let sExL := sUnp.state.multiExL hDefSig hΓ hΔ (varRange b c.size)
    (fun v hv g hg => hFrΓ g hg v (mem_varRange_iff.mp hv).1)
    (fun v hv d hd => hFrΔ d hd v (mem_varRange_iff.mp hv).1) sUnp.handle
  let dTot := g1Star_circuit_totality c b Γ Δ hqf hb
    (fun g hg u hu _ => hFrΓ g hg u hu) (fun d hd u hu _ => hFrΔ d hd u hu)
  let sTot := sExL.state.appendGStar hΓ (allSigOrPi1_cons (isSigOrPi_of_sig' hTotSig) hΔ) dTot
  let sCut := sTot.state.cutSig1 (closeExVars (varRange b c.size) (circuitDef c b))
    hΓ hΔ hTotSig sTot.handle (sExL.handle.lift sTot.ext)
  ⟨sCut.state, sUnp.ext.trans (sExL.ext.trans (sTot.ext.trans sCut.ext)), sCut.handle,
    elimCircuitDef_arith
      (by
        have h := sUnp.size_le
        dsimp only [circuitDefList, QCircuit.size] at h ⊢
        simpa only [circuitDefListAux_length] using h)
      (by
        have hVR : (varRange b c.size).length = c.size := varRange_length b c.size
        have hSeq : seqSize (circuitDef c b :: Γ) Δ = qSize (circuitDef c b) + seqSize Γ Δ := by
          simp only [seqSize, qListSize]; omega
        simpa only [hVR, hSeq] using sExL.size_le)
      sTot.size_le sCut.size_le
      (qListSize_circuitDefListAux_le b c.gatesRev)
      (qSize_circuitDef_le c b)
      (g1Star_circuit_totality_size c b Γ Δ hqf hb
        (fun g hg u hu _ => hFrΓ g hg u hu) (fun d hd u hu _ => hFrΔ d hd u hu))⟩

/-- Automatic freshness-discharging `GDAGBounded 1` circuit-definition elimination (DAG twin of
`g1StarB_elimCircuitDef_auto`). -/
def gDagB_elimCircuitDef_auto (c : QCircuit) (Γ Δ : List QForm) (BCont : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hqf : c.inputsQFree = true)
    (dCont : GDAGBounded 1 (circuitDefList c (freshBase c Γ Δ) ++ Γ) Δ BCont) :
    GDAGBounded 1 Γ Δ (BCont + polyCost (2 * circuitPackBudget c) Γ Δ) := by
  let s0 := GDAGState.empty.appendBounded dCont
  let s1 := s0.state.elimCircuitDef c (freshBase c Γ Δ) Γ Δ hΓ hΔ hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    s0.handle
  exact (GDAGState.extract s1.handle).mono (by
    have h0 : GDAGState.empty.size = 0 := rfl
    have hb0 := s0.size_le; have hb1 := s1.size_le; omega)

/-! ### Standalone `polyCost`-Bounded `GDAGBounded 1` Sequent Rule Combinators -/

/-- Helper: `seqSize Γ Δ + polyCost P Γ Δ ≤ polyCost (P + 2) Γ Δ`. -/
theorem seqSize_add_polyCost_le (P : Nat) (Γ Δ : List QForm) :
    seqSize Γ Δ + polyCost P Γ Δ ≤ polyCost (P + 2) Γ Δ := by
  dsimp only [polyCost]
  have h1 : 1 ≤ (Γ.length + Δ.length + (P + 2) + 20) ^ 2 := one_le_sq_add20 _
  have hS : seqSize Γ Δ ≤ 1 * (Γ.length + Δ.length + (P + 2) + 20) ^ 2 *
      (seqSize Γ Δ + (P + 2) + 20) := by
    rw [Nat.one_mul]
    exact Nat.le_trans (by omega : seqSize Γ Δ ≤ seqSize Γ Δ + (P + 2) + 20)
      (Nat.le_mul_of_pos_left _ h1)
  have hP : P * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) ≤
      P * (Γ.length + Δ.length + (P + 2) + 20) ^ 2 * (seqSize Γ Δ + (P + 2) + 20) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hSum := Nat.add_le_add hS hP
  rw [← Nat.add_mul, ← Nat.add_mul] at hSum
  exact Nat.le_trans hSum (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Standalone DAG `weakenL` with `polyCost` accounting. -/
def gDagB_weakenL_poly {Γ Δ : List QForm} (A : QForm) {P : Nat}
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 Γ Δ (polyCost P Γ Δ)) :
    GDAGBounded 1 (A :: Γ) Δ (polyCost (P + 2) (A :: Γ) Δ) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.weakenL A hA hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P Γ Δ ≤ polyCost P (A :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize]; omega)
  exact Nat.le_trans (by omega : s1.state.size ≤ seqSize (A :: Γ) Δ + polyCost P (A :: Γ) Δ)
    (seqSize_add_polyCost_le P (A :: Γ) Δ)

/-- Standalone DAG `weakenR` with `polyCost` accounting. -/
def gDagB_weakenR_poly {Γ Δ : List QForm} (A : QForm) {P : Nat}
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 Γ Δ (polyCost P Γ Δ)) :
    GDAGBounded 1 Γ (A :: Δ) (polyCost (P + 2) Γ (A :: Δ)) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.weakenR A hA hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P Γ Δ ≤ polyCost P Γ (A :: Δ) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize]; omega)
  exact Nat.le_trans (by omega : s1.state.size ≤ seqSize Γ (A :: Δ) + polyCost P Γ (A :: Δ))
    (seqSize_add_polyCost_le P Γ (A :: Δ))

/-- Helper: contraction budget lemma
`polyCost P (A :: A :: Γ) Δ + seqSize (A :: Γ) Δ ≤ polyCost (2 * P + 6) (A :: Γ) Δ`. -/
private theorem polyCost_contractL_le (P : Nat) (A : QForm) (Γ Δ : List QForm) :
    polyCost P (A :: A :: Γ) Δ + seqSize (A :: Γ) Δ ≤ polyCost (2 * P + 6) (A :: Γ) Δ := by
  let L := (A :: Γ).length + Δ.length
  let S := seqSize (A :: Γ) Δ
  let N := L + (2 * P + 6) + 20
  let M := S + (2 * P + 6) + 20
  have hL : (A :: A :: Γ).length + Δ.length + P + 20 ≤ N := by
    simp only [N, L, List.length_cons]; omega
  have hS : seqSize (A :: A :: Γ) Δ + P + 20 ≤ 2 * M := by
    simp only [M, S, seqSize, qListSize]; omega
  have h1 : polyCost P (A :: A :: Γ) Δ ≤ 2 * P * N ^ 2 * M := by
    dsimp only [polyCost]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hL 2)) hS
    have hre : P * N ^ 2 * (2 * M) = 2 * P * N ^ 2 * M := by
      rw [Nat.mul_left_comm (P * N ^ 2) 2 M, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
    rwa [hre] at hm
  have hN1 : 1 ≤ N ^ 2 := one_le_sq_add20 _
  have h2 : S ≤ 1 * N ^ 2 * M := by
    rw [Nat.one_mul]; exact Nat.le_trans (by omega : S ≤ M) (Nat.le_mul_of_pos_left M hN1)
  have hSum := Nat.add_le_add h1 h2
  rw [← Nat.add_mul, ← Nat.add_mul] at hSum
  exact Nat.le_trans hSum (Nat.mul_le_mul_right M (Nat.mul_le_mul_right (N ^ 2) (by omega)))

/-- Standalone DAG `contractL` with `polyCost` accounting. -/
def gDagB_contractL_poly {Γ Δ : List QForm} (A : QForm) {P : Nat}
    (hΓ : allSigOrPi 1 (A :: Γ) = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 (A :: A :: Γ) Δ (polyCost P (A :: A :: Γ) Δ)) :
    GDAGBounded 1 (A :: Γ) Δ (polyCost (2 * P + 6) (A :: Γ) Δ) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.contractL A hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  exact Nat.le_trans (by omega) (polyCost_contractL_le P A Γ Δ)

/-- Standalone DAG `contractR` with `polyCost` accounting. -/
def gDagB_contractR_poly {Γ Δ : List QForm} (A : QForm) {P : Nat}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 (A :: Δ) = true)
    (d : GDAGBounded 1 Γ (A :: A :: Δ) (polyCost P Γ (A :: A :: Δ))) :
    GDAGBounded 1 Γ (A :: Δ) (polyCost (2 * P + 6) Γ (A :: Δ)) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.contractR A hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  let L := Γ.length + (A :: Δ).length
  let S := seqSize Γ (A :: Δ)
  let N := L + (2 * P + 6) + 20
  let M := S + (2 * P + 6) + 20
  have hL : Γ.length + (A :: A :: Δ).length + P + 20 ≤ N := by
    simp only [N, L, List.length_cons]; omega
  have hS : seqSize Γ (A :: A :: Δ) + P + 20 ≤ 2 * M := by
    simp only [M, S, seqSize, qListSize]; omega
  have h1 : polyCost P Γ (A :: A :: Δ) ≤ 2 * P * N ^ 2 * M := by
    dsimp only [polyCost]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hL 2)) hS
    have hre : P * N ^ 2 * (2 * M) = 2 * P * N ^ 2 * M := by
      rw [Nat.mul_left_comm (P * N ^ 2) 2 M, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
    rwa [hre] at hm
  have h2 : S ≤ 1 * N ^ 2 * M := by
    rw [Nat.one_mul]
    exact Nat.le_trans (by omega : S ≤ M) (Nat.le_mul_of_pos_left M (one_le_sq_add20 _))
  have hSum := Nat.add_le_add h1 h2
  rw [← Nat.add_mul, ← Nat.add_mul] at hSum
  exact Nat.le_trans (by omega) (Nat.le_trans hSum
    (Nat.mul_le_mul_right M (Nat.mul_le_mul_right (N ^ 2) (by omega))))

/-- Standalone DAG `exchangeL` with `polyCost` accounting. -/
def gDagB_exchangeL_poly {Γ₁ Γ₂ Δ : List QForm} (A B : QForm) {P : Nat}
    (hΓ : allSigOrPi 1 (Γ₁ ++ B :: A :: Γ₂) = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 (Γ₁ ++ A :: B :: Γ₂) Δ (polyCost P (Γ₁ ++ A :: B :: Γ₂) Δ)) :
    GDAGBounded 1 (Γ₁ ++ B :: A :: Γ₂) Δ (polyCost (P + 2) (Γ₁ ++ B :: A :: Γ₂) Δ) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.exchangeL A B hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hLen : (Γ₁ ++ A :: B :: Γ₂).length = (Γ₁ ++ B :: A :: Γ₂).length := by
    simp only [List.length_append, List.length_cons]
  have hSeq : seqSize (Γ₁ ++ A :: B :: Γ₂) Δ = seqSize (Γ₁ ++ B :: A :: Γ₂) Δ := by
    simp only [seqSize, qListSize, qListSize_append]; omega
  have hEq : polyCost P (Γ₁ ++ A :: B :: Γ₂) Δ = polyCost P (Γ₁ ++ B :: A :: Γ₂) Δ := by
    dsimp only [polyCost]; rw [hLen, hSeq]
  have hb0' : s0.state.size ≤ GDAGState.empty.size + polyCost P (Γ₁ ++ B :: A :: Γ₂) Δ :=
    Nat.le_trans hb0 (Nat.add_le_add_left (Nat.le_of_eq hEq) _)
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le P _ _)

/-- Standalone DAG `exchangeR` with `polyCost` accounting. -/
def gDagB_exchangeR_poly {Γ Δ₁ Δ₂ : List QForm} (A B : QForm) {P : Nat}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 (Δ₁ ++ B :: A :: Δ₂) = true)
    (d : GDAGBounded 1 Γ (Δ₁ ++ A :: B :: Δ₂) (polyCost P Γ (Δ₁ ++ A :: B :: Δ₂))) :
    GDAGBounded 1 Γ (Δ₁ ++ B :: A :: Δ₂) (polyCost (P + 2) Γ (Δ₁ ++ B :: A :: Δ₂)) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.exchangeR A B hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hLen : (Δ₁ ++ A :: B :: Δ₂).length = (Δ₁ ++ B :: A :: Δ₂).length := by
    simp only [List.length_append, List.length_cons]
  have hSeq : seqSize Γ (Δ₁ ++ A :: B :: Δ₂) = seqSize Γ (Δ₁ ++ B :: A :: Δ₂) := by
    simp only [seqSize, qListSize, qListSize_append]; omega
  have hEq : polyCost P Γ (Δ₁ ++ A :: B :: Δ₂) = polyCost P Γ (Δ₁ ++ B :: A :: Δ₂) := by
    dsimp only [polyCost]; rw [hLen, hSeq]
  have hb0' : s0.state.size ≤ GDAGState.empty.size + polyCost P Γ (Δ₁ ++ B :: A :: Δ₂) :=
    Nat.le_trans hb0 (Nat.add_le_add_left (Nat.le_of_eq hEq) _)
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le P _ _)

/-- Standalone DAG `negL` with `polyCost` accounting. -/
def gDagB_negL_poly {Γ Δ : List QForm} (A : QForm) {P : Nat}
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 Γ (A :: Δ) (polyCost P Γ (A :: Δ))) :
    GDAGBounded 1 (.neg A :: Γ) Δ (polyCost (P + 2) (.neg A :: Γ) Δ) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.negL A hA hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P Γ (A :: Δ) ≤ polyCost P (.neg A :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le P _ _)

/-- Standalone DAG `negR` with `polyCost` accounting. -/
def gDagB_negR_poly {Γ Δ : List QForm} (A : QForm) {P : Nat}
    (hA : isSigOrPi 1 A = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 (A :: Γ) Δ (polyCost P (A :: Γ) Δ)) :
    GDAGBounded 1 Γ (.neg A :: Δ) (polyCost (P + 2) Γ (.neg A :: Δ)) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.negR A hA hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P (A :: Γ) Δ ≤ polyCost P Γ (.neg A :: Δ) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le P _ _)

/-- Standalone DAG `andL` with `polyCost` accounting. -/
def gDagB_andL_poly2 {Γ Δ : List QForm} (A B : QForm) {P : Nat}
    (hAB : isSigOrPi 1 (.and A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 (A :: B :: Γ) Δ (polyCost P (A :: B :: Γ) Δ)) :
    GDAGBounded 1 (.and A B :: Γ) Δ (polyCost (P + 4) (.and A B :: Γ) Δ) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.andL A B hAB hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P (A :: B :: Γ) Δ ≤ polyCost (P + 1) (.and A B :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  exact Nat.le_trans (by omega) (Nat.le_trans (seqSize_add_polyCost_le (P + 1) _ _)
    (polyCost_mono (by omega) _ _))

/-- Standalone DAG `orR` with `polyCost` accounting. -/
def gDagB_orR_poly2 {Γ Δ : List QForm} (A B : QForm) {P : Nat}
    (hAB : isSigOrPi 1 (.or A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 Γ (A :: B :: Δ) (polyCost P Γ (A :: B :: Δ))) :
    GDAGBounded 1 Γ (.or A B :: Δ) (polyCost (P + 4) Γ (.or A B :: Δ)) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.orR A B hAB hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P Γ (A :: B :: Δ) ≤ polyCost (P + 1) Γ (.or A B :: Δ) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  exact Nat.le_trans (by omega) (Nat.le_trans (seqSize_add_polyCost_le (P + 1) _ _)
    (polyCost_mono (by omega) _ _))

/-- Standalone DAG `impR` with `polyCost` accounting. -/
def gDagB_impR_poly2 {Γ Δ : List QForm} (A B : QForm) {P : Nat}
    (hAB : isSigOrPi 1 (.imp A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d : GDAGBounded 1 (A :: Γ) (B :: Δ) (polyCost P (A :: Γ) (B :: Δ))) :
    GDAGBounded 1 Γ (.imp A B :: Δ) (polyCost (P + 4) Γ (.imp A B :: Δ)) := by
  let s0 := GDAGState.empty.appendBounded d
  let s1 := s0.state.impR A B hAB hΓ hΔ s0.handle
  refine (GDAGState.extract s1.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb0 := s0.size_le; have hb1 := s1.size_le
  have hMono : polyCost P (A :: Γ) (B :: Δ) ≤ polyCost (P + 1) Γ (.imp A B :: Δ) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  exact Nat.le_trans (by omega) (Nat.le_trans (seqSize_add_polyCost_le (P + 1) _ _)
    (polyCost_mono (by omega) _ _))

/-- Standalone DAG `andR` with `polyCost` accounting. -/
def gDagB_andR_poly {Γ Δ : List QForm} (A B : QForm) {P₁ P₂ : Nat}
    (hAB : isSigOrPi 1 (.and A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d₁ : GDAGBounded 1 Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GDAGBounded 1 Γ (B :: Δ) (polyCost P₂ Γ (B :: Δ))) :
    GDAGBounded 1 Γ (.and A B :: Δ) (polyCost (P₁ + P₂ + 2) Γ (.and A B :: Δ)) := by
  let s1 := GDAGState.empty.appendBounded d₁
  let s2 := s1.state.appendBounded d₂
  let s3 := s2.state.andR A B hAB hΓ hΔ (s1.handle.lift s2.ext) s2.handle
  refine (GDAGState.extract s3.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb1 := s1.size_le; have hb2 := s2.size_le; have hb3 := s3.size_le
  have hm1 : polyCost P₁ Γ (A :: Δ) ≤ polyCost P₁ Γ (.and A B :: Δ) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  have hm2 : polyCost P₂ Γ (B :: Δ) ≤ polyCost P₂ Γ (.and A B :: Δ) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  have hAdd := polyCost_add_self (P₁ := P₁) (P₂ := P₂) Γ (.and A B :: Δ)
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le (P₁ + P₂) _ _)

/-- Standalone DAG `orL` with `polyCost` accounting. -/
def gDagB_orL_poly {Γ Δ : List QForm} (A B : QForm) {P₁ P₂ : Nat}
    (hAB : isSigOrPi 1 (.or A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d₁ : GDAGBounded 1 (A :: Γ) Δ (polyCost P₁ (A :: Γ) Δ))
    (d₂ : GDAGBounded 1 (B :: Γ) Δ (polyCost P₂ (B :: Γ) Δ)) :
    GDAGBounded 1 (.or A B :: Γ) Δ (polyCost (P₁ + P₂ + 2) (.or A B :: Γ) Δ) := by
  let s1 := GDAGState.empty.appendBounded d₁
  let s2 := s1.state.appendBounded d₂
  let s3 := s2.state.orL A B hAB hΓ hΔ (s1.handle.lift s2.ext) s2.handle
  refine (GDAGState.extract s3.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb1 := s1.size_le; have hb2 := s2.size_le; have hb3 := s3.size_le
  have hm1 : polyCost P₁ (A :: Γ) Δ ≤ polyCost P₁ (.or A B :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  have hm2 : polyCost P₂ (B :: Γ) Δ ≤ polyCost P₂ (.or A B :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  have hAdd := polyCost_add_self (P₁ := P₁) (P₂ := P₂) (.or A B :: Γ) Δ
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le (P₁ + P₂) _ _)

/-- Standalone DAG `impL` with `polyCost` accounting. -/
def gDagB_impL_poly {Γ Δ : List QForm} (A B : QForm) {P₁ P₂ : Nat}
    (hAB : isSigOrPi 1 (.imp A B) = true) (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (d₁ : GDAGBounded 1 Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GDAGBounded 1 (B :: Γ) Δ (polyCost P₂ (B :: Γ) Δ)) :
    GDAGBounded 1 (.imp A B :: Γ) Δ (polyCost (P₁ + P₂ + 2) (.imp A B :: Γ) Δ) := by
  let s1 := GDAGState.empty.appendBounded d₁
  let s2 := s1.state.appendBounded d₂
  let s3 := s2.state.impL A B hAB hΓ hΔ (s1.handle.lift s2.ext) s2.handle
  refine (GDAGState.extract s3.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb1 := s1.size_le; have hb2 := s2.size_le; have hb3 := s3.size_le
  have hm1 : polyCost P₁ Γ (A :: Δ) ≤ polyCost P₁ (.imp A B :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  have hm2 : polyCost P₂ (B :: Γ) Δ ≤ polyCost P₂ (.imp A B :: Γ) Δ := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize, qSize]; omega)
  have hAdd := polyCost_add_self (P₁ := P₁) (P₂ := P₂) (.imp A B :: Γ) Δ
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le (P₁ + P₂) _ _)

/-- Standalone DAG `Σ^q_1`-cut with `polyCost` accounting. -/
def gDagB_cut_poly {Γ Δ : List QForm} (A : QForm) (Asz : Nat) {P₁ P₂ : Nat}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hSig : IsSigmaQ 1 A = true) (hSz : qSize A ≤ Asz)
    (d₁ : GDAGBounded 1 Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GDAGBounded 1 (A :: Γ) Δ (polyCost P₂ (A :: Γ) Δ)) :
    GDAGBounded 1 Γ Δ (polyCost (P₁ + P₂ + Asz + 6) Γ Δ) := by
  let s1 := GDAGState.empty.appendBounded d₁
  let s2 := s1.state.appendBounded d₂
  let s3 := s2.state.cutSig1 A hΓ hΔ hSig (s1.handle.lift s2.ext) s2.handle
  refine (GDAGState.extract s3.handle).mono ?_
  have h0 : GDAGState.empty.size = 0 := rfl
  have hb1 := s1.size_le; have hb2 := s2.size_le; have hb3 := s3.size_le
  let P := P₁ + P₂ + Asz + 4
  have h1 : polyCost P₁ Γ (A :: Δ) ≤ P₁ * (Γ.length + Δ.length + P + 20) ^ 2 *
      (seqSize Γ Δ + P + 20) := by
    dsimp only [polyCost, P]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize]; omega)
  have h2 : polyCost P₂ (A :: Γ) Δ ≤ P₂ * (Γ.length + Δ.length + P + 20) ^ 2 *
      (seqSize Γ Δ + P + 20) := by
    dsimp only [polyCost, P]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by simp only [seqSize, qListSize]; omega)
  have hSum : polyCost P₁ Γ (A :: Δ) + polyCost P₂ (A :: Γ) Δ ≤ polyCost P Γ Δ := by
    have ha := Nat.add_le_add h1 h2
    rw [← Nat.add_mul, ← Nat.add_mul] at ha
    exact Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [P]; omega)))
  exact Nat.le_trans (by omega) (seqSize_add_polyCost_le P Γ Δ)

/-- Standalone DAG `Σ^q_1`-cut onto a fresh RHS target `B` (`Γ ⊢ A :: Δ` and `A :: Γ ⊢ B :: Δ`
give `Γ ⊢ B :: Δ`). -/
def gDagB_cutR_poly {Γ Δ : List QForm} (A B : QForm) (Asz : Nat) {P₁ P₂ : Nat}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hSig : IsSigmaQ 1 A = true) (hB : isSigOrPi 1 B = true) (hSz : qSize A ≤ Asz)
    (d₁ : GDAGBounded 1 Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GDAGBounded 1 (A :: Γ) (B :: Δ) (polyCost P₂ (A :: Γ) (B :: Δ))) :
    GDAGBounded 1 Γ (B :: Δ) (polyCost (P₁ + P₂ + Asz + 10) Γ (B :: Δ)) := by
  have hA : isSigOrPi 1 A = true := isSigOrPi_of_sig' hSig
  let d1W := gDagB_exchangeR_poly (Δ₁ := []) (Δ₂ := Δ) B A hΓ
    (allSigOrPi1_cons hA (allSigOrPi1_cons hB hΔ))
    (gDagB_weakenR_poly B hB hΓ (allSigOrPi1_cons hA hΔ) d₁)
  exact (gDagB_cut_poly A Asz hΓ (allSigOrPi1_cons hB hΔ) hSig hSz d1W d₂).mono
    (polyCost_mono (by omega) _ _)

/-- Standalone DAG right-introduction of a finite conjunction `qConj fs` from proofs of each
conjunct `f ∈ fs` within uniform `polyCost P` budget. -/
def gDagB_qConjR {Γ Δ : List QForm} (P : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (fs : List QForm),
      (∀ f ∈ fs, IsSigmaQ 1 f = true) →
      (∀ f ∈ fs, GDAGBounded 1 Γ (f :: Δ) (polyCost P Γ (f :: Δ))) →
      GDAGBounded 1 Γ (qConj fs :: Δ) (polyCost ((fs.length + 1) * (P + 3) + 2) Γ (qConj fs :: Δ))
  | [], _, _ =>
      (gStarBToGDagB hΓ (allSigOrPi1_cons rfl hΔ) (gStarB_topR_poly List.mem_cons_self)).mono
        (polyCost_mono (by simp only [List.length_nil]; omega) _ _)
  | f :: rest, hSig, hMem => by
      have hfS := hSig f List.mem_cons_self
      have hRestS : ∀ x ∈ rest, IsSigmaQ 1 x = true := fun x hx => hSig x (List.mem_cons_of_mem _ hx)
      have hConjSig : ∀ xs : List QForm, (∀ x ∈ xs, IsSigmaQ 1 x = true) → IsSigmaQ 1 (qConj xs) = true := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a bs ih =>
            intro h
            exact isSigmaQ_and_succ (h a List.mem_cons_self)
              (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hAndS : IsSigmaQ 1 (.and f (qConj rest)) = true :=
        isSigmaQ_and_succ hfS (hConjSig rest hRestS)
      let d1 := hMem f List.mem_cons_self
      let d2 := gDagB_qConjR P hΓ hΔ rest hRestS (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
      refine (gDagB_andR_poly f (qConj rest) (isSigOrPi_of_sig' hAndS) hΓ hΔ d1 d2).mono
        (polyCost_mono ?_ _ _)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Standalone DAG left-elimination of a finite disjunction `qDisj fs` from proofs of each
disjunct `f ∈ fs` within uniform `polyCost P` budget. -/
def gDagB_qDisjL {Γ Δ : List QForm} (P : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (fs : List QForm),
      (∀ f ∈ fs, IsSigmaQ 1 f = true) →
      (∀ f ∈ fs, GDAGBounded 1 (f :: Γ) Δ (polyCost P (f :: Γ) Δ)) →
      GDAGBounded 1 (qDisj fs :: Γ) Δ (polyCost ((fs.length + 1) * (P + 3) + 2) (qDisj fs :: Γ) Δ)
  | [], _, _ =>
      (gStarBToGDagB (allSigOrPi1_cons rfl hΓ) hΔ (gStarB_botL_poly List.mem_cons_self)).mono
        (polyCost_mono (by simp only [List.length_nil]; omega) _ _)
  | f :: rest, hSig, hMem => by
      have hfS := hSig f List.mem_cons_self
      have hRestS : ∀ x ∈ rest, IsSigmaQ 1 x = true := fun x hx => hSig x (List.mem_cons_of_mem _ hx)
      have hDisjSig : ∀ xs : List QForm, (∀ x ∈ xs, IsSigmaQ 1 x = true) → IsSigmaQ 1 (qDisj xs) = true := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a bs ih =>
            intro h
            exact isSigmaQ_or_succ (h a List.mem_cons_self)
              (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hOrS : IsSigmaQ 1 (.or f (qDisj rest)) = true :=
        isSigmaQ_or_succ hfS (hDisjSig rest hRestS)
      let d1 := hMem f List.mem_cons_self
      let d2 := gDagB_qDisjL P hΓ hΔ rest hRestS (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
      refine (gDagB_orL_poly f (qDisj rest) (isSigOrPi_of_sig' hOrS) hΓ hΔ d1 d2).mono
        (polyCost_mono ?_ _ _)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-! ## Section 3: Krajíček–Pudlák (1990) Lemma 2.1 (`G_1 ≡_p SG_1`) -/

/-- Atomic substitution (`∀ v, qSize (σ v) = 1`) preserves `qSize` identically. -/
theorem qSize_substFVar_atom {σ : Nat → QForm} (hSz : ∀ v, qSize (σ v) = 1) :
    ∀ φ : QForm, qSize (substFVar σ φ) = qSize φ
  | .bot | .top | .bvar _ => rfl
  | .fvar v => hSz v
  | .neg φ | .ex φ | .all φ => congrArg (· + 1) (qSize_substFVar_atom hSz φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := qSize_substFVar_atom hSz φ
      have h2 := qSize_substFVar_atom hSz ψ
      simp only [substFVar, qSize]; omega

/-- Single atomic substitution (`qSize A = 1`) preserves `qSize` identically. -/
theorem qSize_substOneFVar_atom (p : Nat) {A : QForm} (hA : qSize A = 1) (φ : QForm) :
    qSize (substOneFVar p A φ) = qSize φ :=
  qSize_substFVar_atom (fun u => by by_cases h : u = p <;> simp [h, hA, qSize]) φ

/-- Opening with a size-`1` formula preserves `qSize` identically. -/
theorem qSize_openQ_atom {B : QForm} (hB : qSize B = 1) :
    ∀ (k : Nat) (φ : QForm), qSize (openQ k B φ) = qSize φ
  | _, .bot | _, .top | _, .fvar _ => rfl
  | k, .bvar j => by
      dsimp only [openQ]; split
      · exact hB
      · rfl
  | k, .neg φ => congrArg (· + 1) (qSize_openQ_atom hB k φ)
  | k, .ex φ | k, .all φ => congrArg (· + 1) (qSize_openQ_atom hB (k + 1) φ)
  | k, .and φ ψ | k, .or φ ψ | k, .imp φ ψ => by
      have h1 := qSize_openQ_atom hB k φ
      have h2 := qSize_openQ_atom hB k ψ
      simp only [openQ, qSize]; omega

/-- Opening a locally closed formula (`lcQ d φ = true`, `d ≤ k`) is a no-op. -/
theorem openQ_of_lcQ {B : QForm} :
    ∀ (d k : Nat) (φ : QForm), lcQ d φ = true → d ≤ k → openQ k B φ = φ
  | _, _, .bot, _, _ | _, _, .top, _, _ | _, _, .fvar _, _, _ => rfl
  | d, k, .bvar j, h, hdk => by
      have hlt : j < d := of_decide_eq_true h
      have hne : j ≠ k := by omega
      simp only [openQ, hne, ↓reduceIte]
  | d, k, .neg φ, h, hdk => congrArg QForm.neg (openQ_of_lcQ d k φ h hdk)
  | d, k, .ex φ, h, hdk => congrArg QForm.ex (openQ_of_lcQ (d + 1) (k + 1) φ h (Nat.succ_le_succ hdk))
  | d, k, .all φ, h, hdk => congrArg QForm.all (openQ_of_lcQ (d + 1) (k + 1) φ h (Nat.succ_le_succ hdk))
  | d, k, .and φ ψ, h, hdk => by
      rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
      exact congrArg₂ QForm.and (openQ_of_lcQ d k φ h1 hdk) (openQ_of_lcQ d k ψ h2 hdk)
  | d, k, .or φ ψ, h, hdk => by
      rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
      exact congrArg₂ QForm.or (openQ_of_lcQ d k φ h1 hdk) (openQ_of_lcQ d k ψ h2 hdk)
  | d, k, .imp φ ψ, h, hdk => by
      rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
      exact congrArg₂ QForm.imp (openQ_of_lcQ d k φ h1 hdk) (openQ_of_lcQ d k ψ h2 hdk)

/-- `substFVar` commutes with `openQ` when every image `σ v` is locally closed (`lcQ 0`). -/
theorem substFVar_openQ {σ : Nat → QForm} (hσ : ∀ v, lcQ 0 (σ v) = true) :
    ∀ (k : Nat) (B φ : QForm),
      substFVar σ (openQ k B φ) = openQ k (substFVar σ B) (substFVar σ φ)
  | _, _, .bot | _, _, .top => rfl
  | k, B, .fvar v => (openQ_of_lcQ 0 k (σ v) (hσ v) (Nat.zero_le k)).symm
  | k, B, .bvar j => by dsimp only [openQ, substFVar]; split <;> rfl
  | k, B, .neg φ => congrArg QForm.neg (substFVar_openQ hσ k B φ)
  | k, B, .ex φ => congrArg QForm.ex (substFVar_openQ hσ (k + 1) B φ)
  | k, B, .all φ => congrArg QForm.all (substFVar_openQ hσ (k + 1) B φ)
  | k, B, .and φ ψ => congrArg₂ QForm.and (substFVar_openQ hσ k B φ) (substFVar_openQ hσ k B ψ)
  | k, B, .or φ ψ => congrArg₂ QForm.or (substFVar_openQ hσ k B φ) (substFVar_openQ hσ k B ψ)
  | k, B, .imp φ ψ => congrArg₂ QForm.imp (substFVar_openQ hσ k B φ) (substFVar_openQ hσ k B ψ)

/-- `noQuant` is preserved by quantifier-free substitution `substFVar`. -/
private theorem noQuant_substFVar_qf {σ : Nat → QForm} (hσ : ∀ v, noQuant (σ v) = true) :
    ∀ φ : QForm, noQuant (substFVar σ φ) = noQuant φ
  | .bot | .top | .bvar _ | .ex _ | .all _ => rfl
  | .fvar v => hσ v
  | .neg φ => noQuant_substFVar_qf hσ φ
  | .and φ ψ | .or φ ψ | .imp φ ψ =>
      congrArg₂ Bool.and (noQuant_substFVar_qf hσ φ) (noQuant_substFVar_qf hσ ψ)

/-- Definitional reduction equations for `hasSigmaRank (i + 1)` and `hasPiRank (i + 1)`. -/
private theorem hasSigmaRank_neg_succ (i : Nat) (φ : QForm) :
    hasSigmaRank (i + 1) (.neg φ) = hasPiRank (i + 1) φ := rfl
private theorem hasPiRank_neg_succ (i : Nat) (φ : QForm) :
    hasPiRank (i + 1) (.neg φ) = hasSigmaRank (i + 1) φ := rfl
private theorem hasSigmaRank_and_succ (i : Nat) (φ ψ : QForm) :
    hasSigmaRank (i + 1) (.and φ ψ) = (hasSigmaRank (i + 1) φ && hasSigmaRank (i + 1) ψ) := rfl
private theorem hasPiRank_and_succ (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.and φ ψ) = (hasPiRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl
private theorem hasSigmaRank_or_succ (i : Nat) (φ ψ : QForm) :
    hasSigmaRank (i + 1) (.or φ ψ) = (hasSigmaRank (i + 1) φ && hasSigmaRank (i + 1) ψ) := rfl
private theorem hasPiRank_or_succ (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.or φ ψ) = (hasPiRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl
private theorem hasSigmaRank_imp_succ (i : Nat) (φ ψ : QForm) :
    hasSigmaRank (i + 1) (.imp φ ψ) = (hasPiRank (i + 1) φ && hasSigmaRank (i + 1) ψ) := rfl
private theorem hasPiRank_imp_succ (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.imp φ ψ) = (hasSigmaRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl
private theorem hasSigmaRank_ex_succ (i : Nat) (body : QForm) :
    hasSigmaRank (i + 1) (.ex body) = hasSigmaRank (i + 1) body := rfl
private theorem hasPiRank_ex_succ (i : Nat) (body : QForm) :
    hasPiRank (i + 1) (.ex body) = hasSigmaRank i (.ex body) := rfl
private theorem hasSigmaRank_all_succ (i : Nat) (body : QForm) :
    hasSigmaRank (i + 1) (.all body) = hasPiRank i (.all body) := rfl
private theorem hasPiRank_all_succ (i : Nat) (body : QForm) :
    hasPiRank (i + 1) (.all body) = hasPiRank (i + 1) body := rfl

/-- Quantifier-free substitution preserves `hasSigmaRank` and `hasPiRank` for every rank `i`. -/
private theorem hasRank_substFVar_qf {σ : Nat → QForm} (hσ : ∀ v, IsQFree (σ v) = true) :
    ∀ (i : Nat) (φ : QForm),
      hasSigmaRank i (substFVar σ φ) = hasSigmaRank i φ ∧
      hasPiRank i (substFVar σ φ) = hasPiRank i φ
  | 0, φ =>
      let hnq : ∀ v, noQuant (σ v) = true := fun v => (Bool.and_eq_true_iff.mp (hσ v)).1
      ⟨noQuant_substFVar_qf hnq φ, noQuant_substFVar_qf hnq φ⟩
  | i + 1, .bot | i + 1, .top | i + 1, .bvar _ => ⟨rfl, rfl⟩
  | i + 1, .fvar v =>
      ⟨(Bool.and_eq_true_iff.mp (isSigmaQ_of_isQFree (i + 1) (hσ v))).1,
       (Bool.and_eq_true_iff.mp (isPiQ_of_isQFree (i + 1) (hσ v))).1⟩
  | i + 1, .neg φ =>
      let ih := hasRank_substFVar_qf hσ (i + 1) φ
      ⟨ih.2, ih.1⟩
  | i + 1, .and φ ψ =>
      let ih1 := hasRank_substFVar_qf hσ (i + 1) φ
      let ih2 := hasRank_substFVar_qf hσ (i + 1) ψ
      ⟨congrArg₂ Bool.and ih1.1 ih2.1, congrArg₂ Bool.and ih1.2 ih2.2⟩
  | i + 1, .or φ ψ =>
      let ih1 := hasRank_substFVar_qf hσ (i + 1) φ
      let ih2 := hasRank_substFVar_qf hσ (i + 1) ψ
      ⟨congrArg₂ Bool.and ih1.1 ih2.1, congrArg₂ Bool.and ih1.2 ih2.2⟩
  | i + 1, .imp φ ψ =>
      let ih1 := hasRank_substFVar_qf hσ (i + 1) φ
      let ih2 := hasRank_substFVar_qf hσ (i + 1) ψ
      ⟨congrArg₂ Bool.and ih1.2 ih2.1, congrArg₂ Bool.and ih1.1 ih2.2⟩
  | i + 1, .ex body =>
      ⟨(hasRank_substFVar_qf hσ (i + 1) body).1, (hasRank_substFVar_qf hσ i (.ex body)).1⟩
  | i + 1, .all body =>
      ⟨(hasRank_substFVar_qf hσ i (.all body)).2, (hasRank_substFVar_qf hσ (i + 1) body).2⟩

/-- Quantifier-free `substFVar` preserves `IsSigmaQ`, `IsPiQ`, and `isSigOrPi` at every rank `i`. -/
theorem rank_substFVar_qf {σ : Nat → QForm} (hσ : ∀ v, IsQFree (σ v) = true) (i : Nat) (φ : QForm) :
    (IsSigmaQ i φ = true → IsSigmaQ i (substFVar σ φ) = true) ∧
    (IsPiQ i φ = true → IsPiQ i (substFVar σ φ) = true) ∧
    (isSigOrPi i φ = true → isSigOrPi i (substFVar σ φ) = true) := by
  have hlc : ∀ v, lcQ 0 (σ v) = true := fun v => (Bool.and_eq_true_iff.mp (hσ v)).2
  have hr := hasRank_substFVar_qf hσ i φ
  refine ⟨?_, ?_, ?_⟩
  · intro h; rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
    exact Bool.and_eq_true_iff.mpr ⟨hr.1.trans h1, lcQ_substFVar hlc 0 φ h2⟩
  · intro h; rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
    exact Bool.and_eq_true_iff.mpr ⟨hr.2.trans h1, lcQ_substFVar hlc 0 φ h2⟩
  · intro h; rcases Bool.or_eq_true_iff.mp h with hs | hp
    · rcases Bool.and_eq_true_iff.mp hs with ⟨h1, h2⟩
      exact isSigOrPi_of_sig' (Bool.and_eq_true_iff.mpr ⟨hr.1.trans h1, lcQ_substFVar hlc 0 φ h2⟩)
    · rcases Bool.and_eq_true_iff.mp hp with ⟨h1, h2⟩
      exact isSigOrPi_of_pi' (Bool.and_eq_true_iff.mpr ⟨hr.2.trans h1, lcQ_substFVar hlc 0 φ h2⟩)

/-- Quantifier-free `substOneFVar` preserves `isSigOrPi 1`. -/
theorem isSigOrPi1_substOneFVar {p : Nat} {A : QForm} (hA : IsQFree A = true)
    {φ : QForm} (hφ : isSigOrPi 1 φ = true) : isSigOrPi 1 (substOneFVar p A φ) = true :=
  (rank_substFVar_qf (fun u => by
    by_cases h : u = p
    · subst h; simp only [↓reduceIte]; exact hA
    · simp only [h, ↓reduceIte]; rfl) 1 φ).2.2 hφ

/-- Quantifier-free `substOneFVar` preserves `allSigOrPi 1` over formula lists. -/
theorem allSigOrPi1_map_substOneFVar {p : Nat} {A : QForm} (hA : IsQFree A = true)
    {l : List QForm} (hl : allSigOrPi 1 l = true) :
    allSigOrPi 1 (l.map (substOneFVar p A)) = true := by
  induction l with
  | nil => rfl
  | cons f rest ih =>
      exact allSigOrPi1_cons (isSigOrPi1_substOneFVar hA (allSigOrPi1_head hl))
        (ih (allSigOrPi1_tail hl))

/-- If `usesVarQ p A = false`, then `p` does not occur free in `substOneFVar p A φ`. -/
theorem usesVarQ_substOneFVar_self {p : Nat} {A : QForm} (hA : usesVarQ p A = false) :
    ∀ φ : QForm, usesVarQ p (substOneFVar p A φ) = false
  | .bot | .top | .bvar _ => rfl
  | .fvar v => by
      dsimp only [substOneFVar, substFVar]
      by_cases h : v = p
      · simp only [h, ↓reduceIte]; exact hA
      · simp only [h, ↓reduceIte, usesVarQ, decide_false]
  | .neg φ | .ex φ | .all φ => usesVarQ_substOneFVar_self hA φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [substOneFVar, substFVar, usesVarQ, Bool.or_eq_false_iff]
      exact ⟨usesVarQ_substOneFVar_self hA φ, usesVarQ_substOneFVar_self hA ψ⟩

/-- If `usesVarQ q A = false` and `usesVarQ q φ = false`, then `usesVarQ q (substOneFVar p A φ) = false`. -/
theorem usesVarQ_substOneFVar_other {p q : Nat} {A : QForm}
    (hA : usesVarQ q A = false) :
    ∀ φ : QForm, usesVarQ q φ = false → usesVarQ q (substOneFVar p A φ) = false
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, hv => by
      dsimp only [substOneFVar, substFVar]
      by_cases h : v = p
      · simp only [h, ↓reduceIte]; exact hA
      · simp only [h, ↓reduceIte]; exact hv
  | .neg φ, h | .ex φ, h | .all φ, h => usesVarQ_substOneFVar_other hA φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
      simp only [substOneFVar, substFVar, usesVarQ, Bool.or_eq_false_iff]
      exact ⟨usesVarQ_substOneFVar_other hA φ h1, usesVarQ_substOneFVar_other hA ψ h2⟩

/-- Helper: `isSigOrPi 1` inversion on binary connectives and quantifiers. -/
private theorem isSigOrPi1_and_inv {φ ψ : QForm} (h : isSigOrPi 1 (.and φ ψ) = true) :
    isSigOrPi 1 φ = true ∧ isSigOrPi 1 ψ = true := by
  simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank_and_succ, hasPiRank_and_succ,
    lcQ, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · exact ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩
  · exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩

private theorem isSigOrPi1_or_inv {φ ψ : QForm} (h : isSigOrPi 1 (.or φ ψ) = true) :
    isSigOrPi 1 φ = true ∧ isSigOrPi 1 ψ = true := by
  simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank_or_succ, hasPiRank_or_succ,
    lcQ, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · exact ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩
  · exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩

private theorem isSigOrPi1_imp_inv {φ ψ : QForm} (h : isSigOrPi 1 (.imp φ ψ) = true) :
    isSigOrPi 1 φ = true ∧ isSigOrPi 1 ψ = true := by
  simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank_imp_succ, hasPiRank_imp_succ,
    lcQ, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · exact ⟨Or.inr ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩
  · exact ⟨Or.inl ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩

private theorem isSigOrPi1_openQ_ex {body : QForm} (q : Nat)
    (h : isSigOrPi 1 (.ex body) = true) : isSigOrPi 1 (openQ 0 (.fvar q) body) = true := by
  rcases Bool.or_eq_true_iff.mp h with hs | hp
  · exact isSigOrPi_of_sig' (isSigmaQ_openQ_ex hs (B := .fvar q) rfl)
  · exact Bool.noConfusion hp

private theorem isSigOrPi1_openQ_all {body : QForm} (q : Nat)
    (h : isSigOrPi 1 (.all body) = true) : isSigOrPi 1 (openQ 0 (.fvar q) body) = true := by
  rcases Bool.or_eq_true_iff.mp h with hs | hp
  · exact Bool.noConfusion hs
  · exact isSigOrPi_of_pi' (isPiQ_openQ_all hp (B := .fvar q) rfl)

/-- Helper: `max (max (max (max a b) c) d) e + 1` dominates all five inputs and avoids `e`. -/
private theorem max5_ge (a b c d e : Nat) :
    let q := Nat.max (Nat.max (Nat.max (Nat.max a b) c) d) e + 1
    a ≤ q ∧ b ≤ q ∧ c ≤ q ∧ d ≤ q ∧ q ≠ e := by
  intro q
  have h1 : a ≤ Nat.max a b := Nat.le_max_left _ _
  have h2 : b ≤ Nat.max a b := Nat.le_max_right _ _
  have h3 : Nat.max a b ≤ Nat.max (Nat.max a b) c := Nat.le_max_left _ _
  have h4 : c ≤ Nat.max (Nat.max a b) c := Nat.le_max_right _ _
  have h5 : Nat.max (Nat.max a b) c ≤ Nat.max (Nat.max (Nat.max a b) c) d := Nat.le_max_left _ _
  have h6 : d ≤ Nat.max (Nat.max (Nat.max a b) c) d := Nat.le_max_right _ _
  have h7 : Nat.max (Nat.max (Nat.max a b) c) d ≤
      Nat.max (Nat.max (Nat.max (Nat.max a b) c) d) e := Nat.le_max_left _ _
  have h8 : e ≤ Nat.max (Nat.max (Nat.max (Nat.max a b) c) d) e := Nat.le_max_right _ _
  dsimp only [q]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Non-recursive `.fvar` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_fvar_step (p v : Nat) (A : QForm) (hASz : qSize A = 1) (Γ Δ : List QForm) :
    GStarBounded 1 (qIff (.fvar p) A :: .fvar v :: Γ) (substOneFVar p A (.fvar v) :: Δ)
      (20 * qSize (.fvar v) * (seqSize Γ Δ + 2 * qSize (.fvar v) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.fvar v) :: Γ) (.fvar v :: Δ)
      (20 * qSize (.fvar v) * (seqSize Γ Δ + 2 * qSize (.fvar v) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  by_cases hv : v = p
  · subst hv
    have hSub : substOneFVar v A (.fvar v) = A := by simp only [substOneFVar, substFVar, ↓reduceIte]
    let dF : GStarProof 1 (E :: .fvar v :: Γ) (A :: Δ) :=
      .andL (.imp (.fvar v) A) (.imp A (.fvar v))
        (.impL (.fvar v) A
          (.ax (.fvar v) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (.ax A List.mem_cons_self List.mem_cons_self))
    let dB : GStarProof 1 (E :: A :: Γ) (.fvar v :: Δ) :=
      .andL (.imp (.fvar v) A) (.imp A (.fvar v))
        (.exchangeL (Γ₁ := []) (.imp A (.fvar v)) (.imp (.fvar v) A)
          (.impL A (.fvar v)
            (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
            (.ax (.fvar v) List.mem_cons_self List.mem_cons_self)))
    have hSzF : gStarSize dF ≤ 20 * 1 * (seqSize Γ Δ + 2 * 1 + 25) := by
      simp only [dF, gStarSize, seqSize, qListSize, E, qIff, qSize, hASz]; omega
    have hSzB : gStarSize dB ≤ 20 * 1 * (seqSize Γ Δ + 2 * 1 + 25) := by
      simp only [dB, gStarSize, List.nil_append, seqSize, qListSize, E, qIff, qSize, hASz]; omega
    exact ⟨⟨gStarCastR (congrArg (· :: Δ) hSub.symm) dF, by rw [gStarSize_castR]; exact hSzF⟩,
      ⟨gStarCastL (congrArg (E :: · :: Γ) hSub.symm) dB, by rw [gStarSize_castL]; exact hSzB⟩⟩
  · have hSub : substOneFVar p A (.fvar v) = .fvar v := by
      simp only [substOneFVar, substFVar, hv, ↓reduceIte]
    let d : GStarProof 1 (E :: .fvar v :: Γ) (.fvar v :: Δ) :=
      .ax (.fvar v) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have hSz : gStarSize d ≤ 20 * 1 * (seqSize Γ Δ + 2 * 1 + 25) := by
      simp only [d, gStarSize, seqSize, qListSize, hESz, qSize]; omega
    exact ⟨⟨gStarCastR (congrArg (· :: Δ) hSub.symm) d, by rw [gStarSize_castR]; exact hSz⟩,
      ⟨gStarCastL (congrArg (E :: · :: Γ) hSub.symm) d, by rw [gStarSize_castL]; exact hSz⟩⟩

/-- Non-recursive `.neg` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_neg_step (p : Nat) (A : QForm) (hASz : qSize A = 1)
    (ψ : QForm) (Γ Δ : List QForm)
    (ih : GStarBounded 1 (qIff (.fvar p) A :: ψ :: Γ) (substOneFVar p A ψ :: Δ)
            (20 * qSize ψ * (seqSize Γ Δ + 2 * qSize ψ + 25)) ×
          GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A ψ :: Γ) (ψ :: Δ)
            (20 * qSize ψ * (seqSize Γ Δ + 2 * qSize ψ + 25))) :
    GStarBounded 1 (qIff (.fvar p) A :: .neg ψ :: Γ) (substOneFVar p A (.neg ψ) :: Δ)
      (20 * qSize (.neg ψ) * (seqSize Γ Δ + 2 * qSize (.neg ψ) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.neg ψ) :: Γ) (.neg ψ :: Δ)
      (20 * qSize (.neg ψ) * (seqSize Γ Δ + 2 * qSize (.neg ψ) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  let ψ' := substOneFVar p A ψ
  have hSzψ : qSize ψ' = qSize ψ := qSize_substOneFVar_atom p hASz ψ
  let dF : GStarProof 1 (E :: .neg ψ :: Γ) (.neg ψ' :: Δ) :=
    .negR ψ' (.exchangeL (Γ₁ := []) E ψ' (.exchangeL (Γ₁ := [E]) (.neg ψ) ψ'
      (.exchangeL (Γ₁ := []) (.neg ψ) E (.negL ψ ih.2.proof))))
  let dB : GStarProof 1 (E :: .neg ψ' :: Γ) (.neg ψ :: Δ) :=
    .negR ψ (.exchangeL (Γ₁ := []) E ψ (.exchangeL (Γ₁ := [E]) (.neg ψ') ψ
      (.exchangeL (Γ₁ := []) (.neg ψ') E (.negL ψ' ih.1.proof))))
  have hBnd : ∀ (b : Nat), b ≤ 20 * qSize ψ * (seqSize Γ Δ + 2 * qSize ψ + 25) →
      b + 6 * (seqSize Γ Δ + 2 * qSize ψ + 10) ≤
      20 * (qSize ψ + 1) * (seqSize Γ Δ + 2 * (qSize ψ + 1) + 25) := by
    intro b hd
    have hm := Nat.mul_le_mul_left (20 * qSize ψ)
      (by omega : seqSize Γ Δ + 2 * qSize ψ + 25 ≤ seqSize Γ Δ + 2 * (qSize ψ + 1) + 25)
    have hAdd : 20 * (qSize ψ + 1) * (seqSize Γ Δ + 2 * (qSize ψ + 1) + 25) =
        20 * qSize ψ * (seqSize Γ Δ + 2 * (qSize ψ + 1) + 25) +
        20 * (seqSize Γ Δ + 2 * (qSize ψ + 1) + 25) := by
      rw [Nat.mul_add 20, Nat.mul_one, Nat.add_mul]
    omega
  refine ⟨⟨dF, ?_⟩, ⟨dB, ?_⟩⟩
  · have h1 : gStarSize dF ≤ gStarSize ih.2.proof + 6 * (seqSize Γ Δ + 2 * qSize ψ + 10) := by
      simp only [dF, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', hSzψ]; omega
    exact Nat.le_trans h1 (hBnd _ ih.2.size_le)
  · have h1 : gStarSize dB ≤ gStarSize ih.1.proof + 6 * (seqSize Γ Δ + 2 * qSize ψ + 10) := by
      simp only [dB, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', hSzψ]; omega
    exact Nat.le_trans h1 (hBnd _ ih.1.size_le)

/-- Pure `Nat` binary-connective size helper for `g1Star_substOneFVar_equiv`. -/
private theorem substEquiv_bin_arith {b1 b2 s1 s2 S c : Nat} (hc : c ≤ 10)
    (h1 : b1 ≤ 20 * s1 * (S + s2 + 2 * s1 + 25))
    (h2 : b2 ≤ 20 * s2 * (S + s1 + 2 * s2 + 25)) :
    b1 + b2 + c * (S + 2 * (s1 + s2 + 1) + 25) ≤
      20 * (s1 + s2 + 1) * (S + 2 * (s1 + s2 + 1) + 25) := by
  set K := S + 2 * (s1 + s2 + 1) + 25
  have hm1 : b1 ≤ 20 * s1 * K := Nat.le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  have hm2 : b2 ≤ 20 * s2 * K := Nat.le_trans h2 (Nat.mul_le_mul_left _ (by omega))
  have hExp : 20 * (s1 + s2 + 1) * K = 20 * s1 * K + 20 * s2 * K + 20 * K := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  have hcK : c * K ≤ 20 * K := Nat.mul_le_mul_right K (by omega)
  rw [hExp]; omega

/-- Non-recursive `.and` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_and_step (p : Nat) (A : QForm) (hASz : qSize A = 1)
    (ψ θ : QForm) (Γ Δ : List QForm)
    (ih1F : GStarBounded 1 (qIff (.fvar p) A :: ψ :: θ :: Γ) (substOneFVar p A ψ :: Δ)
      (20 * qSize ψ * (seqSize (θ :: Γ) Δ + 2 * qSize ψ + 25)))
    (ih2F : GStarBounded 1 (qIff (.fvar p) A :: θ :: ψ :: Γ) (substOneFVar p A θ :: Δ)
      (20 * qSize θ * (seqSize (ψ :: Γ) Δ + 2 * qSize θ + 25)))
    (ih1B : GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A ψ :: substOneFVar p A θ :: Γ) (ψ :: Δ)
      (20 * qSize ψ * (seqSize (substOneFVar p A θ :: Γ) Δ + 2 * qSize ψ + 25)))
    (ih2B : GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A θ :: substOneFVar p A ψ :: Γ) (θ :: Δ)
      (20 * qSize θ * (seqSize (substOneFVar p A ψ :: Γ) Δ + 2 * qSize θ + 25))) :
    GStarBounded 1 (qIff (.fvar p) A :: .and ψ θ :: Γ) (substOneFVar p A (.and ψ θ) :: Δ)
      (20 * qSize (.and ψ θ) * (seqSize Γ Δ + 2 * qSize (.and ψ θ) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.and ψ θ) :: Γ) (.and ψ θ :: Δ)
      (20 * qSize (.and ψ θ) * (seqSize Γ Δ + 2 * qSize (.and ψ θ) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  let ψ' := substOneFVar p A ψ; let θ' := substOneFVar p A θ
  have hSzψ : qSize ψ' = qSize ψ := qSize_substOneFVar_atom p hASz ψ
  have hSzθ : qSize θ' = qSize θ := qSize_substOneFVar_atom p hASz θ
  let dF : GStarProof 1 (E :: .and ψ θ :: Γ) (.and ψ' θ' :: Δ) :=
    .exchangeL (Γ₁ := []) (.and ψ θ) E (.andL ψ θ (.andR ψ' θ'
      (.exchangeL (Γ₁ := [ψ]) E θ (.exchangeL (Γ₁ := []) E ψ ih1F.proof))
      (.exchangeL (Γ₁ := []) θ ψ (.exchangeL (Γ₁ := [θ]) E ψ
        (.exchangeL (Γ₁ := []) E θ ih2F.proof)))))
  let dB : GStarProof 1 (E :: .and ψ' θ' :: Γ) (.and ψ θ :: Δ) :=
    .exchangeL (Γ₁ := []) (.and ψ' θ') E (.andL ψ' θ' (.andR ψ θ
      (.exchangeL (Γ₁ := [ψ']) E θ' (.exchangeL (Γ₁ := []) E ψ' ih1B.proof))
      (.exchangeL (Γ₁ := []) θ' ψ' (.exchangeL (Γ₁ := [θ']) E ψ'
        (.exchangeL (Γ₁ := []) E θ' ih2B.proof)))))
  refine ⟨⟨dF, ?_⟩, ⟨dB, ?_⟩⟩
  · have hs1 : gStarSize ih1F.proof ≤ 20 * qSize ψ * (seqSize Γ Δ + qSize θ + 2 * qSize ψ + 25) :=
      Nat.le_trans ih1F.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize]; omega))
    have hs2 : gStarSize ih2F.proof ≤ 20 * qSize θ * (seqSize Γ Δ + qSize ψ + 2 * qSize θ + 25) :=
      Nat.le_trans ih2F.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize]; omega))
    have hAll : gStarSize dF ≤ gStarSize ih1F.proof + gStarSize ih2F.proof +
        8 * (seqSize Γ Δ + 2 * (qSize ψ + qSize θ + 1) + 25) := by
      simp only [dF, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', θ', hSzψ, hSzθ]; omega
    exact Nat.le_trans hAll (substEquiv_bin_arith (by decide) hs1 hs2)
  · have hs1 : gStarSize ih1B.proof ≤ 20 * qSize ψ * (seqSize Γ Δ + qSize θ + 2 * qSize ψ + 25) :=
      Nat.le_trans ih1B.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize, θ', hSzθ]; omega))
    have hs2 : gStarSize ih2B.proof ≤ 20 * qSize θ * (seqSize Γ Δ + qSize ψ + 2 * qSize θ + 25) :=
      Nat.le_trans ih2B.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize, ψ', hSzψ]; omega))
    have hAll : gStarSize dB ≤ gStarSize ih1B.proof + gStarSize ih2B.proof +
        8 * (seqSize Γ Δ + 2 * (qSize ψ + qSize θ + 1) + 25) := by
      simp only [dB, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', θ', hSzψ, hSzθ]; omega
    exact Nat.le_trans hAll (substEquiv_bin_arith (by decide) hs1 hs2)

/-- Non-recursive `.or` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_or_step (p : Nat) (A : QForm) (hASz : qSize A = 1)
    (ψ θ : QForm) (Γ Δ : List QForm)
    (ih1F : GStarBounded 1 (qIff (.fvar p) A :: ψ :: Γ) (substOneFVar p A ψ :: substOneFVar p A θ :: Δ)
      (20 * qSize ψ * (seqSize Γ (substOneFVar p A θ :: Δ) + 2 * qSize ψ + 25)))
    (ih2F : GStarBounded 1 (qIff (.fvar p) A :: θ :: Γ) (substOneFVar p A θ :: substOneFVar p A ψ :: Δ)
      (20 * qSize θ * (seqSize Γ (substOneFVar p A ψ :: Δ) + 2 * qSize θ + 25)))
    (ih1B : GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A ψ :: Γ) (ψ :: θ :: Δ)
      (20 * qSize ψ * (seqSize Γ (θ :: Δ) + 2 * qSize ψ + 25)))
    (ih2B : GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A θ :: Γ) (θ :: ψ :: Δ)
      (20 * qSize θ * (seqSize Γ (ψ :: Δ) + 2 * qSize θ + 25))) :
    GStarBounded 1 (qIff (.fvar p) A :: .or ψ θ :: Γ) (substOneFVar p A (.or ψ θ) :: Δ)
      (20 * qSize (.or ψ θ) * (seqSize Γ Δ + 2 * qSize (.or ψ θ) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.or ψ θ) :: Γ) (.or ψ θ :: Δ)
      (20 * qSize (.or ψ θ) * (seqSize Γ Δ + 2 * qSize (.or ψ θ) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  let ψ' := substOneFVar p A ψ; let θ' := substOneFVar p A θ
  have hSzψ : qSize ψ' = qSize ψ := qSize_substOneFVar_atom p hASz ψ
  have hSzθ : qSize θ' = qSize θ := qSize_substOneFVar_atom p hASz θ
  let dF : GStarProof 1 (E :: .or ψ θ :: Γ) (.or ψ' θ' :: Δ) :=
    .exchangeL (Γ₁ := []) (.or ψ θ) E (.orR ψ' θ' (.orL ψ θ
      (.exchangeL (Γ₁ := []) E ψ ih1F.proof)
      (.exchangeR (Δ₁ := []) θ' ψ' (.exchangeL (Γ₁ := []) E θ ih2F.proof))))
  let dB : GStarProof 1 (E :: .or ψ' θ' :: Γ) (.or ψ θ :: Δ) :=
    .exchangeL (Γ₁ := []) (.or ψ' θ') E (.orR ψ θ (.orL ψ' θ'
      (.exchangeL (Γ₁ := []) E ψ' ih1B.proof)
      (.exchangeR (Δ₁ := []) θ ψ (.exchangeL (Γ₁ := []) E θ' ih2B.proof))))
  refine ⟨⟨dF, ?_⟩, ⟨dB, ?_⟩⟩
  · have hs1 : gStarSize ih1F.proof ≤ 20 * qSize ψ * (seqSize Γ Δ + qSize θ + 2 * qSize ψ + 25) :=
      Nat.le_trans ih1F.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize, θ', hSzθ]; omega))
    have hs2 : gStarSize ih2F.proof ≤ 20 * qSize θ * (seqSize Γ Δ + qSize ψ + 2 * qSize θ + 25) :=
      Nat.le_trans ih2F.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize, ψ', hSzψ]; omega))
    have hAll : gStarSize dF ≤ gStarSize ih1F.proof + gStarSize ih2F.proof +
        6 * (seqSize Γ Δ + 2 * (qSize ψ + qSize θ + 1) + 25) := by
      simp only [dF, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', θ', hSzψ, hSzθ]; omega
    exact Nat.le_trans hAll (substEquiv_bin_arith (by decide) hs1 hs2)
  · have hs1 : gStarSize ih1B.proof ≤ 20 * qSize ψ * (seqSize Γ Δ + qSize θ + 2 * qSize ψ + 25) :=
      Nat.le_trans ih1B.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize]; omega))
    have hs2 : gStarSize ih2B.proof ≤ 20 * qSize θ * (seqSize Γ Δ + qSize ψ + 2 * qSize θ + 25) :=
      Nat.le_trans ih2B.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize]; omega))
    have hAll : gStarSize dB ≤ gStarSize ih1B.proof + gStarSize ih2B.proof +
        6 * (seqSize Γ Δ + 2 * (qSize ψ + qSize θ + 1) + 25) := by
      simp only [dB, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', θ', hSzψ, hSzθ]; omega
    exact Nat.le_trans hAll (substEquiv_bin_arith (by decide) hs1 hs2)

/-- Non-recursive `.imp` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_imp_step (p : Nat) (A : QForm) (hASz : qSize A = 1)
    (ψ θ : QForm) (Γ Δ : List QForm)
    (ih1B : GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A ψ :: Γ) (ψ :: substOneFVar p A θ :: Δ)
      (20 * qSize ψ * (seqSize Γ (substOneFVar p A θ :: Δ) + 2 * qSize ψ + 25)))
    (ih2F : GStarBounded 1 (qIff (.fvar p) A :: θ :: substOneFVar p A ψ :: Γ) (substOneFVar p A θ :: Δ)
      (20 * qSize θ * (seqSize (substOneFVar p A ψ :: Γ) Δ + 2 * qSize θ + 25)))
    (ih1F : GStarBounded 1 (qIff (.fvar p) A :: ψ :: Γ) (substOneFVar p A ψ :: θ :: Δ)
      (20 * qSize ψ * (seqSize Γ (θ :: Δ) + 2 * qSize ψ + 25)))
    (ih2B : GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A θ :: ψ :: Γ) (θ :: Δ)
      (20 * qSize θ * (seqSize (ψ :: Γ) Δ + 2 * qSize θ + 25))) :
    GStarBounded 1 (qIff (.fvar p) A :: .imp ψ θ :: Γ) (substOneFVar p A (.imp ψ θ) :: Δ)
      (20 * qSize (.imp ψ θ) * (seqSize Γ Δ + 2 * qSize (.imp ψ θ) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.imp ψ θ) :: Γ) (.imp ψ θ :: Δ)
      (20 * qSize (.imp ψ θ) * (seqSize Γ Δ + 2 * qSize (.imp ψ θ) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  let ψ' := substOneFVar p A ψ; let θ' := substOneFVar p A θ
  have hSzψ : qSize ψ' = qSize ψ := qSize_substOneFVar_atom p hASz ψ
  have hSzθ : qSize θ' = qSize θ := qSize_substOneFVar_atom p hASz θ
  let dF : GStarProof 1 (E :: .imp ψ θ :: Γ) (.imp ψ' θ' :: Δ) :=
    .exchangeL (Γ₁ := []) (.imp ψ θ) E (.impR ψ' θ' (.exchangeL (Γ₁ := []) (.imp ψ θ) ψ'
      (.impL ψ θ
        (.exchangeL (Γ₁ := []) E ψ' ih1B.proof)
        (.exchangeL (Γ₁ := [θ]) E ψ' (.exchangeL (Γ₁ := []) E θ ih2F.proof)))))
  let dB : GStarProof 1 (E :: .imp ψ' θ' :: Γ) (.imp ψ θ :: Δ) :=
    .exchangeL (Γ₁ := []) (.imp ψ' θ') E (.impR ψ θ (.exchangeL (Γ₁ := []) (.imp ψ' θ') ψ
      (.impL ψ' θ'
        (.exchangeL (Γ₁ := []) E ψ ih1F.proof)
        (.exchangeL (Γ₁ := [θ']) E ψ (.exchangeL (Γ₁ := []) E θ' ih2B.proof)))))
  refine ⟨⟨dF, ?_⟩, ⟨dB, ?_⟩⟩
  · have hs1 : gStarSize ih1B.proof ≤ 20 * qSize ψ * (seqSize Γ Δ + qSize θ + 2 * qSize ψ + 25) :=
      Nat.le_trans ih1B.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize, θ', hSzθ]; omega))
    have hs2 : gStarSize ih2F.proof ≤ 20 * qSize θ * (seqSize Γ Δ + qSize ψ + 2 * qSize θ + 25) :=
      Nat.le_trans ih2F.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize, ψ', hSzψ]; omega))
    have hAll : gStarSize dF ≤ gStarSize ih1B.proof + gStarSize ih2F.proof +
        7 * (seqSize Γ Δ + 2 * (qSize ψ + qSize θ + 1) + 25) := by
      simp only [dF, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', θ', hSzψ, hSzθ]; omega
    exact Nat.le_trans hAll (substEquiv_bin_arith (by decide) hs1 hs2)
  · have hs1 : gStarSize ih1F.proof ≤ 20 * qSize ψ * (seqSize Γ Δ + qSize θ + 2 * qSize ψ + 25) :=
      Nat.le_trans ih1F.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize]; omega))
    have hs2 : gStarSize ih2B.proof ≤ 20 * qSize θ * (seqSize Γ Δ + qSize ψ + 2 * qSize θ + 25) :=
      Nat.le_trans ih2B.size_le (Nat.mul_le_mul_left _ (by simp only [seqSize, qListSize]; omega))
    have hAll : gStarSize dB ≤ gStarSize ih1F.proof + gStarSize ih2B.proof +
        7 * (seqSize Γ Δ + 2 * (qSize ψ + qSize θ + 1) + 25) := by
      simp only [dB, gStarSize, List.nil_append, List.cons_append, seqSize, qListSize,
        qSize, hESz, ψ', θ', hSzψ, hSzθ]; omega
    exact Nat.le_trans hAll (substEquiv_bin_arith (by decide) hs1 hs2)

/-- Pure `Nat` quantifier-step size helper for `g1Star_substOneFVar_equiv`. -/
private theorem substEquiv_quant_arith {b s S : Nat}
    (hb : b ≤ 20 * s * (S + 2 * s + 25)) :
    b + 4 * (S + 2 * (s + 1) + 25) ≤ 20 * (s + 1) * (S + 2 * (s + 1) + 25) := by
  let K := S + 2 * (s + 1) + 25
  have hK : S + 2 * s + 25 ≤ K := by dsimp only [K]; omega
  have hm := Nat.le_trans hb (Nat.mul_le_mul_left _ hK)
  have hExp : 20 * (s + 1) * K = 20 * s * K + 20 * K := by
    rw [Nat.mul_add 20, Nat.mul_one, Nat.add_mul]
  rw [hExp]; omega

/-- Non-recursive `.ex` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_ex_step (p : Nat) (A : QForm) (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (body : QForm) (Γ Δ : List QForm)
    (ih : let q := Nat.max (Nat.max (Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
            (maxFVarQ body)) (maxFVarQ A)) p + 1
          GStarBounded 1 (qIff (.fvar p) A :: openQ 0 (.fvar q) body :: Γ)
            (substOneFVar p A (openQ 0 (.fvar q) body) :: Δ)
            (20 * qSize (openQ 0 (.fvar q) body) * (seqSize Γ Δ + 2 * qSize (openQ 0 (.fvar q) body) + 25)) ×
          GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (openQ 0 (.fvar q) body) :: Γ)
            (openQ 0 (.fvar q) body :: Δ)
            (20 * qSize (openQ 0 (.fvar q) body) * (seqSize Γ Δ + 2 * qSize (openQ 0 (.fvar q) body) + 25))) :
    GStarBounded 1 (qIff (.fvar p) A :: .ex body :: Γ) (substOneFVar p A (.ex body) :: Δ)
      (20 * qSize (.ex body) * (seqSize Γ Δ + 2 * qSize (.ex body) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.ex body) :: Γ) (.ex body :: Δ)
      (20 * qSize (.ex body) * (seqSize Γ Δ + 2 * qSize (.ex body) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  have hALc : lcQ 0 A = true := (Bool.and_eq_true_iff.mp hAQF).2
  let q := Nat.max (Nat.max (Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
    (maxFVarQ body)) (maxFVarQ A)) p + 1
  have ⟨hqLeΓ, hqLeΔ, hqLeBody, hqLeA, hqNeP⟩ :=
    max5_ge (maxFVarList Γ) (maxFVarList Δ) (maxFVarQ body) (maxFVarQ A) p
  have hqA : usesVarQ q A = false := usesVarQ_false_of_ge_maxFVarQ hqLeA
  have hqBody : usesVarQ q body = false := usesVarQ_false_of_ge_maxFVarQ hqLeBody
  have hqBody' : usesVarQ q (substOneFVar p A body) = false := usesVarQ_substOneFVar_other hqA body hqBody
  have hqE : usesVarQ q E = false := by
    have hdpq : decide (p = q) = false := decide_eq_false (Ne.symm hqNeP)
    simp only [E, qIff, usesVarQ, hdpq, hqA, Bool.or_self]
  have hqΓ : ∀ g ∈ Γ, usesVarQ q g = false := fun _ hg => usesVarQ_of_ge_maxFVarList hg hqLeΓ
  have hqΔ : ∀ d ∈ Δ, usesVarQ q d = false := fun _ hd => usesVarQ_of_ge_maxFVarList hd hqLeΔ
  have hOpenSz : qSize (openQ 0 (.fvar q) body) = qSize body := qSize_openQ_atom rfl 0 body
  have hComm : substOneFVar p A (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) (substOneFVar p A body) := by
    dsimp only [substOneFVar]
    rw [substFVar_openQ (fun u => by by_cases h : u = p <;> simp [h, hALc, lcQ]) 0 (.fvar q) body]
    have hne : q ≠ p := hqNeP
    simp only [substFVar, hne, ↓reduceIte]
  let body' := substOneFVar p A body
  have hSzB' : qSize body' = qSize body := qSize_substOneFVar_atom p hASz body
  have hFrF : freshForSeq q (E :: Γ) (.ex body' :: Δ) body = true :=
    freshForSeq_of_forall
      (fun g hg => by rcases List.mem_cons.mp hg with rfl | h'; exact hqE; exact hqΓ g h')
      (fun d hd => by rcases List.mem_cons.mp hd with rfl | h'; exact hqBody'; exact hqΔ d h')
      hqBody
  have hFrB : freshForSeq q (E :: Γ) (.ex body :: Δ) body' = true :=
    freshForSeq_of_forall
      (fun g hg => by rcases List.mem_cons.mp hg with rfl | h'; exact hqE; exact hqΓ g h')
      (fun d hd => by rcases List.mem_cons.mp hd with rfl | h'; exact hqBody; exact hqΔ d h')
      hqBody'
  let dF : GStarProof 1 (E :: .ex body :: Γ) (.ex body' :: Δ) :=
    .exchangeL (Γ₁ := []) (.ex body) E (.exL body q hFrF
      (.exchangeL (Γ₁ := []) E (openQ 0 (.fvar q) body)
        (.exR body' (.fvar q) rfl (gStarCastR (congrArg (· :: Δ) hComm) ih.1.proof))))
  let dB : GStarProof 1 (E :: .ex body' :: Γ) (.ex body :: Δ) :=
    .exchangeL (Γ₁ := []) (.ex body') E (.exL body' q hFrB
      (.exchangeL (Γ₁ := []) E (openQ 0 (.fvar q) body')
        (.exR body (.fvar q) rfl (gStarCastL (congrArg (E :: · :: Γ) hComm) ih.2.proof))))
  refine ⟨⟨dF, ?_⟩, ⟨dB, ?_⟩⟩
  · have h1 : gStarSize dF ≤ gStarSize ih.1.proof + 4 * (seqSize Γ Δ + 2 * (qSize body + 1) + 25) := by
      simp only [dF, gStarSize, gStarSize_castR, List.nil_append, seqSize, qListSize,
        qSize, hESz, hOpenSz, body', hSzB']; omega
    have hi : gStarSize ih.1.proof ≤ 20 * qSize body * (seqSize Γ Δ + 2 * qSize body + 25) :=
      Nat.le_trans ih.1.size_le (Nat.le_of_eq (by rw [hOpenSz]))
    exact Nat.le_trans h1 (substEquiv_quant_arith hi)
  · have h1 : gStarSize dB ≤ gStarSize ih.2.proof + 4 * (seqSize Γ Δ + 2 * (qSize body + 1) + 25) := by
      have hOpenSz' : qSize (openQ 0 (.fvar q) body') = qSize body := by
        rw [qSize_openQ_atom rfl 0 body', hSzB']
      simp only [dB, gStarSize, gStarSize_castL, List.nil_append, seqSize, qListSize,
        qSize, hESz, hOpenSz', body', hSzB']; omega
    have hi : gStarSize ih.2.proof ≤ 20 * qSize body * (seqSize Γ Δ + 2 * qSize body + 25) :=
      Nat.le_trans ih.2.size_le (Nat.le_of_eq (by rw [hOpenSz]))
    exact Nat.le_trans h1 (substEquiv_quant_arith hi)

/-- Non-recursive `.all` step builder for `g1Star_substOneFVar_equiv`. -/
private def substEquiv_all_step (p : Nat) (A : QForm) (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (body : QForm) (Γ Δ : List QForm)
    (ih : let q := Nat.max (Nat.max (Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
            (maxFVarQ body)) (maxFVarQ A)) p + 1
          GStarBounded 1 (qIff (.fvar p) A :: openQ 0 (.fvar q) body :: Γ)
            (substOneFVar p A (openQ 0 (.fvar q) body) :: Δ)
            (20 * qSize (openQ 0 (.fvar q) body) * (seqSize Γ Δ + 2 * qSize (openQ 0 (.fvar q) body) + 25)) ×
          GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (openQ 0 (.fvar q) body) :: Γ)
            (openQ 0 (.fvar q) body :: Δ)
            (20 * qSize (openQ 0 (.fvar q) body) * (seqSize Γ Δ + 2 * qSize (openQ 0 (.fvar q) body) + 25))) :
    GStarBounded 1 (qIff (.fvar p) A :: .all body :: Γ) (substOneFVar p A (.all body) :: Δ)
      (20 * qSize (.all body) * (seqSize Γ Δ + 2 * qSize (.all body) + 25)) ×
    GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A (.all body) :: Γ) (.all body :: Δ)
      (20 * qSize (.all body) * (seqSize Γ Δ + 2 * qSize (.all body) + 25)) := by
  let E := qIff (.fvar p) A
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  have hALc : lcQ 0 A = true := (Bool.and_eq_true_iff.mp hAQF).2
  let q := Nat.max (Nat.max (Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
    (maxFVarQ body)) (maxFVarQ A)) p + 1
  have ⟨hqLeΓ, hqLeΔ, hqLeBody, hqLeA, hqNeP⟩ :=
    max5_ge (maxFVarList Γ) (maxFVarList Δ) (maxFVarQ body) (maxFVarQ A) p
  have hqA : usesVarQ q A = false := usesVarQ_false_of_ge_maxFVarQ hqLeA
  have hqBody : usesVarQ q body = false := usesVarQ_false_of_ge_maxFVarQ hqLeBody
  have hqBody' : usesVarQ q (substOneFVar p A body) = false := usesVarQ_substOneFVar_other hqA body hqBody
  have hqE : usesVarQ q E = false := by
    have hdpq : decide (p = q) = false := decide_eq_false (Ne.symm hqNeP)
    simp only [E, qIff, usesVarQ, hdpq, hqA, Bool.or_self]
  have hqΓ : ∀ g ∈ Γ, usesVarQ q g = false := fun _ hg => usesVarQ_of_ge_maxFVarList hg hqLeΓ
  have hqΔ : ∀ d ∈ Δ, usesVarQ q d = false := fun _ hd => usesVarQ_of_ge_maxFVarList hd hqLeΔ
  have hOpenSz : qSize (openQ 0 (.fvar q) body) = qSize body := qSize_openQ_atom rfl 0 body
  have hComm : substOneFVar p A (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) (substOneFVar p A body) := by
    dsimp only [substOneFVar]
    rw [substFVar_openQ (fun u => by by_cases h : u = p <;> simp [h, hALc, lcQ]) 0 (.fvar q) body]
    have hne : q ≠ p := hqNeP
    simp only [substFVar, hne, ↓reduceIte]
  let body' := substOneFVar p A body
  have hSzB' : qSize body' = qSize body := qSize_substOneFVar_atom p hASz body
  have hFrF : freshForSeq q (.all body :: E :: Γ) Δ body' = true :=
    freshForSeq_of_forall
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | h1
        · exact hqBody
        · rcases List.mem_cons.mp h1 with rfl | h2; exact hqE; exact hqΓ g h2)
      hqΔ hqBody'
  have hFrB : freshForSeq q (.all body' :: E :: Γ) Δ body = true :=
    freshForSeq_of_forall
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | h1
        · exact hqBody'
        · rcases List.mem_cons.mp h1 with rfl | h2; exact hqE; exact hqΓ g h2)
      hqΔ hqBody
  let dF : GStarProof 1 (E :: .all body :: Γ) (.all body' :: Δ) :=
    .exchangeL (Γ₁ := []) (.all body) E (.allR body' q hFrF
      (.allL body (.fvar q) rfl
        (.exchangeL (Γ₁ := []) E (openQ 0 (.fvar q) body)
          (gStarCastR (congrArg (· :: Δ) hComm) ih.1.proof))))
  let dB : GStarProof 1 (E :: .all body' :: Γ) (.all body :: Δ) :=
    .exchangeL (Γ₁ := []) (.all body') E (.allR body q hFrB
      (.allL body' (.fvar q) rfl
        (.exchangeL (Γ₁ := []) E (openQ 0 (.fvar q) body')
          (gStarCastL (congrArg (E :: · :: Γ) hComm) ih.2.proof))))
  refine ⟨⟨dF, ?_⟩, ⟨dB, ?_⟩⟩
  · have h1 : gStarSize dF ≤ gStarSize ih.1.proof + 4 * (seqSize Γ Δ + 2 * (qSize body + 1) + 25) := by
      have hOpenSz' : qSize (openQ 0 (.fvar q) body') = qSize body := by
        rw [qSize_openQ_atom rfl 0 body', hSzB']
      simp only [dF, gStarSize, gStarSize_castR, List.nil_append, seqSize, qListSize,
        qSize, hESz, hOpenSz, hOpenSz', body', hSzB']; omega
    have hi : gStarSize ih.1.proof ≤ 20 * qSize body * (seqSize Γ Δ + 2 * qSize body + 25) :=
      Nat.le_trans ih.1.size_le (Nat.le_of_eq (by rw [hOpenSz]))
    exact Nat.le_trans h1 (substEquiv_quant_arith hi)
  · have h1 : gStarSize dB ≤ gStarSize ih.2.proof + 4 * (seqSize Γ Δ + 2 * (qSize body + 1) + 25) := by
      have hOpenSz' : qSize (openQ 0 (.fvar q) body') = qSize body := by
        rw [qSize_openQ_atom rfl 0 body', hSzB']
      simp only [dB, gStarSize, gStarSize_castL, List.nil_append, seqSize, qListSize,
        qSize, hESz, hOpenSz', body', hSzB']; omega
    have hi : gStarSize ih.2.proof ≤ 20 * qSize body * (seqSize Γ Δ + 2 * qSize body + 25) :=
      Nat.le_trans ih.2.size_le (Nat.le_of_eq (by rw [hOpenSz]))
    exact Nat.le_trans h1 (substEquiv_quant_arith hi)

/-- **Structural `G_1^*` Atomic Substitution Congruence (`g1Star_substOneFVar_equiv`):**
For any variable `p`, quantifier-free atomic formula `A` (`IsQFree A = true`, `qSize A = 1`),
and any `φ ∈ Σ^q_1 ∪ Π^q_1`, builds BOTH directions of `p ↔ A, φ ⊢ φ[p := A]` and
`p ↔ A, φ[p := A] ⊢ φ` in `G_1^*` with linear-in-`qSize φ` tree proof size
`≤ 20 * qSize φ * (seqSize Γ Δ + 2 * qSize φ + 25)`. -/
def g1Star_substOneFVar_equiv (p : Nat) (A : QForm) (hAQF : IsQFree A = true)
    (hASz : qSize A = 1) :
    ∀ (n : Nat) (φ : QForm), qSize φ ≤ n → isSigOrPi 1 φ = true →
      ∀ (Γ Δ : List QForm),
        GStarBounded 1 (qIff (.fvar p) A :: φ :: Γ) (substOneFVar p A φ :: Δ)
          (20 * qSize φ * (seqSize Γ Δ + 2 * qSize φ + 25)) ×
        GStarBounded 1 (qIff (.fvar p) A :: substOneFVar p A φ :: Γ) (φ :: Δ)
          (20 * qSize φ * (seqSize Γ Δ + 2 * qSize φ + 25))
  | 0, φ, hLe, _, _, _ => absurd (Nat.lt_of_lt_of_le (qSize_pos φ) hLe) (Nat.lt_irrefl 0)
  | _ + 1, .bot, _, _, Γ, Δ =>
      let d : GStarProof 1 (qIff (.fvar p) A :: .bot :: Γ) (.bot :: Δ) :=
        .ax .bot (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      have hSz : gStarSize d ≤ 20 * 1 * (seqSize Γ Δ + 2 * 1 + 25) := by
        simp only [d, gStarSize, seqSize, qListSize, qIff, qSize, hASz]; omega
      ⟨⟨d, hSz⟩, ⟨d, hSz⟩⟩
  | _ + 1, .top, _, _, Γ, Δ =>
      let d : GStarProof 1 (qIff (.fvar p) A :: .top :: Γ) (.top :: Δ) :=
        .ax .top (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      have hSz : gStarSize d ≤ 20 * 1 * (seqSize Γ Δ + 2 * 1 + 25) := by
        simp only [d, gStarSize, seqSize, qListSize, qIff, qSize, hASz]; omega
      ⟨⟨d, hSz⟩, ⟨d, hSz⟩⟩
  | _ + 1, .bvar _, _, hφ, _, _ =>
      absurd hφ (by
        simp only [isSigOrPi, IsSigmaQ, IsPiQ, lcQ, Nat.not_lt_zero, decide_false,
          Bool.and_false, Bool.or_false]
        decide)
  | _ + 1, .fvar v, _, _, Γ, Δ => substEquiv_fvar_step p v A hASz Γ Δ
  | n + 1, .neg ψ, hLe, hφ, Γ, Δ =>
      substEquiv_neg_step p A hASz ψ Γ Δ
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ (by simp only [qSize] at hLe; omega)
          (by rw [← isSigOrPi1_neg]; exact hφ) Γ Δ)
  | n + 1, .and ψ θ, hLe, hφ, Γ, Δ =>
      have ⟨hψ, hθ⟩ := isSigOrPi1_and_inv hφ
      have hLeψ : qSize ψ ≤ n := by have := qSize_pos θ; simp only [qSize] at hLe; omega
      have hLeθ : qSize θ ≤ n := by have := qSize_pos ψ; simp only [qSize] at hLe; omega
      substEquiv_and_step p A hASz ψ θ Γ Δ
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ hLeψ hψ (θ :: Γ) Δ).1
        (g1Star_substOneFVar_equiv p A hAQF hASz n θ hLeθ hθ (ψ :: Γ) Δ).1
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ hLeψ hψ (substOneFVar p A θ :: Γ) Δ).2
        (g1Star_substOneFVar_equiv p A hAQF hASz n θ hLeθ hθ (substOneFVar p A ψ :: Γ) Δ).2
  | n + 1, .or ψ θ, hLe, hφ, Γ, Δ =>
      have ⟨hψ, hθ⟩ := isSigOrPi1_or_inv hφ
      have hLeψ : qSize ψ ≤ n := by have := qSize_pos θ; simp only [qSize] at hLe; omega
      have hLeθ : qSize θ ≤ n := by have := qSize_pos ψ; simp only [qSize] at hLe; omega
      substEquiv_or_step p A hASz ψ θ Γ Δ
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ hLeψ hψ Γ (substOneFVar p A θ :: Δ)).1
        (g1Star_substOneFVar_equiv p A hAQF hASz n θ hLeθ hθ Γ (substOneFVar p A ψ :: Δ)).1
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ hLeψ hψ Γ (θ :: Δ)).2
        (g1Star_substOneFVar_equiv p A hAQF hASz n θ hLeθ hθ Γ (ψ :: Δ)).2
  | n + 1, .imp ψ θ, hLe, hφ, Γ, Δ =>
      have ⟨hψ, hθ⟩ := isSigOrPi1_imp_inv hφ
      have hLeψ : qSize ψ ≤ n := by have := qSize_pos θ; simp only [qSize] at hLe; omega
      have hLeθ : qSize θ ≤ n := by have := qSize_pos ψ; simp only [qSize] at hLe; omega
      substEquiv_imp_step p A hASz ψ θ Γ Δ
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ hLeψ hψ Γ (substOneFVar p A θ :: Δ)).2
        (g1Star_substOneFVar_equiv p A hAQF hASz n θ hLeθ hθ (substOneFVar p A ψ :: Γ) Δ).1
        (g1Star_substOneFVar_equiv p A hAQF hASz n ψ hLeψ hψ Γ (θ :: Δ)).1
        (g1Star_substOneFVar_equiv p A hAQF hASz n θ hLeθ hθ (ψ :: Γ) Δ).2
  | n + 1, .ex body, hLe, hφ, Γ, Δ =>
      let q := Nat.max (Nat.max (Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
        (maxFVarQ body)) (maxFVarQ A)) p + 1
      substEquiv_ex_step p A hAQF hASz body Γ Δ
        (g1Star_substOneFVar_equiv p A hAQF hASz n (openQ 0 (.fvar q) body)
          (by rw [qSize_openQ_atom rfl 0 body]; simp only [qSize] at hLe; omega)
          (isSigOrPi1_openQ_ex q hφ) Γ Δ)
  | n + 1, .all body, hLe, hφ, Γ, Δ =>
      let q := Nat.max (Nat.max (Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
        (maxFVarQ body)) (maxFVarQ A)) p + 1
      substEquiv_all_step p A hAQF hASz body Γ Δ
        (g1Star_substOneFVar_equiv p A hAQF hASz n (openQ 0 (.fvar q) body)
          (by rw [qSize_openQ_atom rfl 0 body]; simp only [qSize] at hLe; omega)
          (isSigOrPi1_openQ_all q hφ) Γ Δ)

/-- Helper: `qListSize (l.map (substOneFVar p A)) = qListSize l` when `qSize A = 1`. -/
theorem qListSize_map_substOneFVar_atom (p : Nat) {A : QForm} (hA : qSize A = 1) :
    ∀ l : List QForm, qListSize (l.map (substOneFVar p A)) = qListSize l
  | [] => rfl
  | f :: rest => by
      simp only [List.map_cons, qListSize, qSize_substOneFVar_atom p hA f,
        qListSize_map_substOneFVar_atom p hA rest]

/-- Helper: `seqSize (Γ.map (substOneFVar p A)) (Δ.map (substOneFVar p A)) = seqSize Γ Δ` when
`qSize A = 1`. -/
theorem seqSize_map_substOneFVar_atom (p : Nat) {A : QForm} (hA : qSize A = 1) (Γ Δ : List QForm) :
    seqSize (Γ.map (substOneFVar p A)) (Δ.map (substOneFVar p A)) = seqSize Γ Δ := by
  simp only [seqSize, qListSize_map_substOneFVar_atom p hA]

/-- Pure `Nat` step arithmetic helper for `substLeftLoopAux` and `substRightLoopAux` (zero
`GDAGState` values in scope). -/
private theorem substLoop_step_arith
    {sz0 sz1 sz2 sz3 sz4 sz5 sz6 sz7 lenR S S1 S2 S3 S4 S5 S6 SNext : Nat}
    (hb1 : sz1 ≤ sz0 + S1) (hb2 : sz2 ≤ sz1 + S2) (hb3 : sz3 ≤ sz2 + S3)
    (hb4 : sz4 ≤ sz3 + S4) (hb5 : sz5 ≤ sz4 + S5) (hb6 : sz6 ≤ sz5 + S6)
    (hb7 : sz7 ≤ sz6 + lenR * (50 * SNext * SNext))
    (hSge : 30 ≤ S) (h1 : S1 ≤ 2 * S) (h2 : S2 ≤ 2 * S) (h3 : S3 ≤ 40 * S * S)
    (h4 : S4 ≤ 2 * S * S) (h5 : S5 ≤ 5 * S) (h6 : S6 ≤ S * S) (hNext : SNext = S) :
    sz7 ≤ sz0 + (lenR + 1) * (50 * S * S) := by
  rw [hNext] at hb7
  have h30S : 30 * S ≤ S * S := Nat.mul_le_mul_right S hSge
  have h9S : 2 * S + 2 * S + 5 * S ≤ S * S := by omega
  have h40 : 40 * S * S = 40 * (S * S) := Nat.mul_assoc 40 S S
  have h2s : 2 * S * S = 2 * (S * S) := Nat.mul_assoc 2 S S
  have h50 : 50 * S * S = 50 * (S * S) := Nat.mul_assoc 50 S S
  have hStep : sz6 ≤ sz0 + 50 * S * S := by omega
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Pure `Nat` helper: `20 * a * b ≤ 40 * S * S` when `a ≤ S` and `b ≤ 2 * S`. -/
private theorem twenty_mul_le_forty_sq {a b S : Nat} (ha : a ≤ S) (hb : b ≤ 2 * S) :
    20 * a * b ≤ 40 * S * S := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 20 ha) hb
  have hre : 20 * S * (2 * S) = 40 * S * S := by
    rw [Nat.mul_left_comm (20 * S) 2 S, ← Nat.mul_assoc 2, Nat.mul_assoc 2 20 S]
  rwa [hre] at hm

/-- Helper: structural recursion for `GDAGState.substLeftLoop`. -/
private def substLeftLoopAux (p : Nat) (A : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1) :
    ∀ (rem : List QForm) (st : GDAGState) (done Δ : List QForm),
      allSigOrPi 1 rem = true → allSigOrPi 1 done = true → allSigOrPi 1 Δ = true →
      GDAGHandle st (rem ++ qIff (.fvar p) A :: done) Δ →
      GDAGStep st (qIff (.fvar p) A :: (done ++ rem.map (substOneFVar p A))) Δ
        (rem.length * (50 * (qListSize rem + qListSize done + qListSize Δ + 30) *
          (qListSize rem + qListSize done + qListSize Δ + 30)))
  | [], st, done, Δ, _, _, _, hd =>
      ⟨st, .refl st, hd.castL (by simp only [List.nil_append, List.map_nil, List.append_nil]), by
        simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | γ :: rest, st, done, Δ, hRem, hDone, hΔ, hd =>
      let E := qIff (.fvar p) A
      let hEQF : IsQFree E = true := isQFree_qIff rfl hAQF
      let hE1 : isSigOrPi 1 E = true := isSigOrPi1_of_isQFree hEQF
      have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
      let hγ := allSigOrPi1_head hRem
      let hRest := allSigOrPi1_tail hRem
      let γ' := substOneFVar p A γ
      let hγ' : isSigOrPi 1 γ' = true := isSigOrPi1_substOneFVar hAQF hγ
      have hγ'Sz : qSize γ' = qSize γ := qSize_substOneFVar_atom p hASz γ
      let hTailAll : allSigOrPi 1 (rest ++ E :: done) = true :=
        allSigOrPi1_append hRest (allSigOrPi1_cons hE1 hDone)
      let s1 := st.weakenL γ' hγ' (allSigOrPi1_cons hγ hTailAll) hΔ hd
      let s2 := s1.state.exchangeL (Γ₁ := []) (Γ₂ := rest ++ E :: done) γ' γ
        (allSigOrPi1_cons hγ (allSigOrPi1_cons hγ' hTailAll)) hΔ s1.handle
      let dEq := (g1Star_substOneFVar_equiv p A hAQF hASz (qSize γ) γ (Nat.le_refl _) hγ
        (rest ++ done) Δ).2
      let s3 := s2.state.appendGStarB
        (allSigOrPi1_cons hE1 (allSigOrPi1_cons hγ' (allSigOrPi1_append hRest hDone)))
        (allSigOrPi1_cons hγ hΔ) dEq
      let s4 := s3.state.bubbleHeadL E (γ' :: rest) done (γ :: Δ) hE1
        (allSigOrPi1_cons hγ' hRest) hDone (allSigOrPi1_cons hγ hΔ) s3.handle
      let s5 := s4.state.cutSigOrPi γ (allSigOrPi1_cons hγ' hTailAll) hΔ hγ
        s4.handle (s2.handle.lift (s3.ext.trans s4.ext))
      let s6 := s5.state.bubbleHeadL γ' (rest ++ E :: done) [] Δ hγ' hTailAll rfl hΔ
        (s5.handle.castL (by simp only [List.append_nil]))
      have hEqMid : (rest ++ E :: done) ++ [γ'] = rest ++ E :: (done ++ [γ']) := by
        simp only [List.append_assoc, List.cons_append]
      let s7 := substLeftLoopAux p A hAQF hASz rest s6.state (done ++ [γ']) Δ hRest
        (allSigOrPi1_append hDone (allSigOrPi1_cons hγ' rfl)) hΔ (s6.handle.castL hEqMid)
      have hEqEnd : E :: ((done ++ [γ']) ++ rest.map (substOneFVar p A)) =
          E :: (done ++ (γ :: rest).map (substOneFVar p A)) := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append, γ']
      ⟨s7.state,
        s1.ext.trans (s2.ext.trans (s3.ext.trans (s4.ext.trans (s5.ext.trans (s6.ext.trans s7.ext))))),
        s7.handle.castL hEqEnd,
        substLoop_step_arith s1.size_le s2.size_le s3.size_le s4.size_le s5.size_le s6.size_le s7.size_le
          (by omega)
          (by simp only [seqSize, qListSize, qListSize_append, hESz, hγ'Sz]; omega)
          (by simp only [List.nil_append, seqSize, qListSize, qListSize_append, hESz, hγ'Sz]; omega)
          (twenty_mul_le_forty_sq
            (by simp only [qListSize]; omega)
            (by simp only [seqSize, qListSize, qListSize_append]; omega))
          (by
            have hLenR := length_le_qListSize rest
            have hm := Nat.mul_le_mul
              (by simp only [List.length_cons, qListSize]; omega :
                (γ' :: rest).length ≤ qListSize (γ :: rest) + qListSize done + qListSize Δ + 30)
              (by simp only [seqSize, qListSize, qListSize_append, hESz, hγ'Sz]; omega :
                seqSize (E :: ((γ' :: rest) ++ done)) (γ :: Δ) ≤
                  2 * (qListSize (γ :: rest) + qListSize done + qListSize Δ + 30))
            have hre : (qListSize (γ :: rest) + qListSize done + qListSize Δ + 30) *
                (2 * (qListSize (γ :: rest) + qListSize done + qListSize Δ + 30)) =
                2 * (qListSize (γ :: rest) + qListSize done + qListSize Δ + 30) *
                (qListSize (γ :: rest) + qListSize done + qListSize Δ + 30) := by
              rw [Nat.mul_left_comm, ← Nat.mul_assoc]
            rwa [hre] at hm)
          (by simp only [seqSize, qListSize, qListSize_append, hESz, hγ'Sz]; omega)
          (by
            have hLenR := length_le_qListSize rest
            have hLenD := length_le_qListSize done
            exact Nat.mul_le_mul
              (by simp only [List.length_append, List.length_cons, qListSize]; omega)
              (by simp only [seqSize, qListSize, qListSize_append, List.append_nil, hESz, hγ'Sz]; omega))
          (by simp only [qListSize, qListSize_append, hγ'Sz]; omega)⟩

/-- Helper: replace every antecedent formula in `rem` on an existing handle `rem ++ E :: done ⊢ Δ`
by its `substOneFVar p A` image without duplicating the underlying DAG proof. -/
private def GDAGState.substLeftLoop (st : GDAGState) (p : Nat) (A : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1) (rem done Δ : List QForm)
    (hRem : allSigOrPi 1 rem = true) (hDone : allSigOrPi 1 done = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (rem ++ qIff (.fvar p) A :: done) Δ) :
    GDAGStep st (qIff (.fvar p) A :: (done ++ rem.map (substOneFVar p A))) Δ
      (rem.length * (50 * (qListSize rem + qListSize done + qListSize Δ + 30) *
        (qListSize rem + qListSize done + qListSize Δ + 30))) :=
  substLeftLoopAux p A hAQF hASz rem st done Δ hRem hDone hΔ hd

/-- Helper: structural recursion for `GDAGState.substRightLoop`. -/
private def substRightLoopAux (p : Nat) (A : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1) (Γ : List QForm) :
    ∀ (rem : List QForm) (st : GDAGState) (done : List QForm),
      allSigOrPi 1 Γ = true → allSigOrPi 1 rem = true → allSigOrPi 1 done = true →
      GDAGHandle st (qIff (.fvar p) A :: Γ) (rem ++ done) →
      GDAGStep st (qIff (.fvar p) A :: Γ) (done ++ rem.map (substOneFVar p A))
        (rem.length * (50 * (qListSize Γ + qListSize rem + qListSize done + 30) *
          (qListSize Γ + qListSize rem + qListSize done + 30)))
  | [], st, done, _, _, _, hd =>
      ⟨st, .refl st, hd.castR (by simp only [List.nil_append, List.map_nil, List.append_nil]), by
        simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | δ :: rest, st, done, hΓ, hRem, hDone, hd =>
      let E := qIff (.fvar p) A
      let hEQF : IsQFree E = true := isQFree_qIff rfl hAQF
      let hE1 : isSigOrPi 1 E = true := isSigOrPi1_of_isQFree hEQF
      have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
      let hδ := allSigOrPi1_head hRem
      let hRest := allSigOrPi1_tail hRem
      let δ' := substOneFVar p A δ
      let hδ' : isSigOrPi 1 δ' = true := isSigOrPi1_substOneFVar hAQF hδ
      have hδ'Sz : qSize δ' = qSize δ := qSize_substOneFVar_atom p hASz δ
      let hTailAll : allSigOrPi 1 (rest ++ done) = true := allSigOrPi1_append hRest hDone
      let hEΓ : allSigOrPi 1 (E :: Γ) = true := allSigOrPi1_cons hE1 hΓ
      let s1 := st.weakenR δ' hδ' hEΓ (allSigOrPi1_cons hδ hTailAll) hd
      let s2 := s1.state.exchangeR (Δ₁ := []) (Δ₂ := rest ++ done) δ' δ hEΓ
        (allSigOrPi1_cons hδ (allSigOrPi1_cons hδ' hTailAll)) s1.handle
      let dEq := (g1Star_substOneFVar_equiv p A hAQF hASz (qSize δ) δ (Nat.le_refl _) hδ
        Γ (rest ++ done)).1
      let s3 := s2.state.appendGStarB (allSigOrPi1_cons hE1 (allSigOrPi1_cons hδ hΓ))
        (allSigOrPi1_cons hδ' hTailAll) dEq
      let s4 := s3.state.exchangeL (Γ₁ := []) (Γ₂ := Γ) E δ
        (allSigOrPi1_cons hδ hEΓ) (allSigOrPi1_cons hδ' hTailAll) s3.handle
      let s5 := s4.state.cutSigOrPi δ hEΓ (allSigOrPi1_cons hδ' hTailAll) hδ
        (s2.handle.lift (s3.ext.trans s4.ext)) s4.handle
      let s6 := s5.state.bubbleHeadR δ' (E :: Γ) (rest ++ done) [] hδ' hEΓ hTailAll rfl
        (s5.handle.castR (by simp only [List.append_nil]))
      have hEqMid : (rest ++ done) ++ [δ'] = rest ++ (done ++ [δ']) := List.append_assoc rest done [δ']
      let s7 := substRightLoopAux p A hAQF hASz Γ rest s6.state (done ++ [δ']) hΓ hRest
        (allSigOrPi1_append hDone (allSigOrPi1_cons hδ' rfl)) (s6.handle.castR hEqMid)
      have hEqEnd : (done ++ [δ']) ++ rest.map (substOneFVar p A) =
          done ++ (δ :: rest).map (substOneFVar p A) := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append, δ']
      ⟨s7.state,
        s1.ext.trans (s2.ext.trans (s3.ext.trans (s4.ext.trans (s5.ext.trans (s6.ext.trans s7.ext))))),
        s7.handle.castR hEqEnd,
        substLoop_step_arith s1.size_le s2.size_le s3.size_le s4.size_le s5.size_le s6.size_le s7.size_le
          (by omega)
          (by simp only [seqSize, qListSize, qListSize_append, hESz, hδ'Sz]; omega)
          (by simp only [List.nil_append, seqSize, qListSize, qListSize_append, hESz, hδ'Sz]; omega)
          (twenty_mul_le_forty_sq
            (by simp only [qListSize]; omega)
            (by simp only [seqSize, qListSize, qListSize_append]; omega))
          (by
            have h1 : seqSize ([] ++ δ :: E :: Γ) (δ' :: (rest ++ done)) ≤
                2 * (qListSize Γ + qListSize (δ :: rest) + qListSize done + 30) := by
              simp only [List.nil_append, seqSize, qListSize, qListSize_append, hESz, hδ'Sz]; omega
            exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega)))
          (by simp only [seqSize, qListSize, qListSize_append, hESz, hδ'Sz]; omega)
          (by
            have hLenR := length_le_qListSize rest
            have hLenD := length_le_qListSize done
            exact Nat.mul_le_mul
              (by simp only [List.length_append, qListSize]; omega)
              (by simp only [seqSize, qListSize, qListSize_append, List.append_nil, hESz, hδ'Sz]; omega))
          (by simp only [qListSize, qListSize_append, hδ'Sz]; omega)⟩

/-- Helper: replace every succedent formula in `rem` on an existing handle `E :: Γ ⊢ rem ++ done`
by its `substOneFVar p A` image without duplicating the underlying DAG proof. -/
private def GDAGState.substRightLoop (st : GDAGState) (p : Nat) (A : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1) (Γ rem done : List QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hRem : allSigOrPi 1 rem = true) (hDone : allSigOrPi 1 done = true)
    (hd : GDAGHandle st (qIff (.fvar p) A :: Γ) (rem ++ done)) :
    GDAGStep st (qIff (.fvar p) A :: Γ) (done ++ rem.map (substOneFVar p A))
      (rem.length * (50 * (qListSize Γ + qListSize rem + qListSize done + 30) *
        (qListSize Γ + qListSize rem + qListSize done + 30))) :=
  substRightLoopAux p A hAQF hASz Γ rem st done hΓ hRem hDone hd

/-- Pure `Nat` arithmetic helper for `GDAGState.applySubstOne` (zero `GDAGState` in scope). -/
private theorem applySubstOne_arith
    {sz0 sz1 sz2 sz3 sz4 sz5 sz6 sz7 lenΓ lenΔ S S1 S2 S3 S4 S5 S6 S7 : Nat}
    (hb1 : sz1 ≤ sz0 + S1) (hb2 : sz2 ≤ sz1 + S2) (hb3 : sz3 ≤ sz2 + S3)
    (hb4 : sz4 ≤ sz3 + S4) (hb5 : sz5 ≤ sz4 + S5) (hb6 : sz6 ≤ sz5 + S6)
    (hb7 : sz7 ≤ sz6 + S7)
    (hSge : 30 ≤ S) (hLen : lenΓ + lenΔ ≤ S)
    (h1 : S1 ≤ S) (h2 : S2 ≤ S * S)
    (h3 : S3 ≤ lenΓ * (50 * S * S)) (h4 : S4 ≤ lenΔ * (50 * S * S))
    (h5 : S5 ≤ S) (h6 : S6 ≤ 6 * S) (h7 : S7 ≤ S) :
    sz7 ≤ sz0 + 60 * S * S * S := by
  have h30S : 30 * S ≤ S * S := Nat.mul_le_mul_right S hSge
  have hS2Le3 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right (S * S) (by omega)
  have hB34 : lenΓ * (50 * S * S) + lenΔ * (50 * S * S) ≤ 50 * S * S * S := by
    rw [← Nat.add_mul]
    have hm := Nat.mul_le_mul_right (50 * S * S) hLen
    have hre : S * (50 * S * S) = 50 * S * S * S := by
      rw [Nat.mul_comm S, Nat.mul_assoc 50, Nat.mul_assoc 50]
    rwa [hre] at hm
  have hRest : S + S * S + S + 6 * S + S ≤ 10 * S * S * S := by
    have h9S : 9 * S ≤ S * S := by omega
    have h2S2 : 2 * (S * S) ≤ 10 * S * S * S := by
      have hm1 : 2 * (S * S) ≤ 2 * (S * S * S) := Nat.mul_le_mul_left 2 hS2Le3
      have hm2 : 2 * (S * S * S) = 2 * S * S * S := by simp only [Nat.mul_assoc]
      have hm3 : 2 * S * S * S ≤ 10 * S * S * S :=
        Nat.mul_le_mul_right S (Nat.mul_le_mul_right S (Nat.mul_le_mul_right S (by decide)))
      omega
    omega
  have hTot : 50 * S * S * S + 10 * S * S * S = 60 * S * S * S := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  omega

/-- **Krajíček–Pudlák (1990) Lemma 2.1 (`G_1 ≡_p SG_1`, single-variable substitution on existing DAG
line):** Given ANY derived handle `hd : GDAGHandle st Γ Δ` and an atomic target `A`
(`IsQFree A = true`, `qSize A = 1`, `usesVarQ p A = false`), derives a new DAG handle for
`Γ.map (substOneFVar p A) ⊢ Δ.map (substOneFVar p A)` in strictly additive size
`≤ 60 * (seqSize Γ Δ + 30) ^ 3` with ZERO duplication of `st`! -/
def GDAGState.applySubstOne (st : GDAGState) {Γ Δ : List QForm} (p : Nat) (A : QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1) (hNotP : usesVarQ p A = false)
    (hd : GDAGHandle st Γ Δ) :
    GDAGStep st (Γ.map (substOneFVar p A)) (Δ.map (substOneFVar p A))
      (60 * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30)) :=
  let E := qIff (.fvar p) A
  let Γ' := Γ.map (substOneFVar p A)
  let Δ' := Δ.map (substOneFVar p A)
  let hEQF : IsQFree E = true := isQFree_qIff rfl hAQF
  let hE1 : isSigOrPi 1 E = true := isSigOrPi1_of_isQFree hEQF
  have hESz : qSize E = 7 := by dsimp only [E, qIff]; simp only [qSize, hASz]
  have hALc : lcQ 0 A = true := (Bool.and_eq_true_iff.mp hAQF).2
  let hΓ' : allSigOrPi 1 Γ' = true := allSigOrPi1_map_substOneFVar hAQF hΓ
  let hΔ' : allSigOrPi 1 Δ' = true := allSigOrPi1_map_substOneFVar hAQF hΔ
  let s1 := st.weakenL E hE1 hΓ hΔ hd
  let s2 := s1.state.bubbleHeadL E Γ [] Δ hE1 hΓ rfl hΔ (s1.handle.castL (by simp only [List.append_nil]))
  let s3 := s2.state.substLeftLoop p A hAQF hASz Γ [] Δ hΓ rfl hΔ s2.handle
  let s4 := s3.state.substRightLoop p A hAQF hASz Γ' Δ [] hΓ' hΔ rfl
    (s3.handle.castL (by simp only [List.nil_append, Γ']) |>.castR (by simp only [List.append_nil]))
  let exBody := qIff (.bvar 0) A
  have hOpenP : openQ 0 (.fvar p) exBody = E := by
    have hOA : openQ 0 (.fvar p) A = A := openQ_of_lcQ 0 0 A hALc (Nat.le_refl 0)
    simp only [exBody, E, qIff, openQ, beq_self_eq_true, ↓reduceIte, hOA]
  have hOpenA : openQ 0 A exBody = qIff A A := by
    have hOA : openQ 0 A A = A := openQ_of_lcQ 0 0 A hALc (Nat.le_refl 0)
    simp only [exBody, qIff, openQ, beq_self_eq_true, ↓reduceIte, hOA]
  have hExSig : IsSigmaQ 1 (.ex exBody) = true := by
    have hSigA : hasSigmaRank 1 A = true := (Bool.and_eq_true_iff.mp (isSigmaQ_of_isQFree 1 hAQF)).1
    have hPiA : hasPiRank 1 A = true := (Bool.and_eq_true_iff.mp (isPiQ_of_isQFree 1 hAQF)).1
    have hRank : hasSigmaRank 1 (.ex exBody) = true := by
      change ((true && hasSigmaRank 1 A) && (hasPiRank 1 A && true)) = true
      simp only [hSigA, hPiA, Bool.and_self]
    have hLc1 : lcQ 1 exBody = true := by
      have hlcA := lcQ_mono (Nat.zero_le 1) A hALc
      simp only [exBody, qIff, lcQ, hlcA, Bool.and_self]; decide
    exact Bool.and_eq_true_iff.mpr ⟨hRank, hLc1⟩
  have hFresh : freshForSeq p Γ' Δ' exBody = true :=
    freshForSeq_of_forall
      (fun g hg => by
        rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
        exact usesVarQ_substOneFVar_self hNotP g₀)
      (fun d hd => by
        rcases List.mem_map.mp hd with ⟨d₀, _, rfl⟩
        exact usesVarQ_substOneFVar_self hNotP d₀)
      (by simp only [exBody, qIff, usesVarQ, hNotP, Bool.or_self])
  let s5 := s4.state.exL exBody p (isSigOrPi_of_sig' hExSig) hΓ' hΔ' hFresh
    ((s4.handle.castR (by simp only [List.nil_append, Δ'])).castL (congrArg (· :: Γ') hOpenP.symm))
  let dId : GStarProof 1 Γ' (.imp A A :: Δ') :=
    .impR A A (.ax A List.mem_cons_self List.mem_cons_self)
  let dIff : GStarProof 1 Γ' (qIff A A :: Δ') := .andR (.imp A A) (.imp A A) dId dId
  let dEx : GStarProof 1 Γ' (.ex exBody :: Δ') :=
    .exR exBody A hAQF (gStarCastR (congrArg (· :: Δ') hOpenA.symm) dIff)
  let s6 := s5.state.appendGStar hΓ' (allSigOrPi1_cons (isSigOrPi_of_sig' hExSig) hΔ') dEx
  let s7 := s6.state.cutSig1 (.ex exBody) hΓ' hΔ' hExSig s6.handle (s5.handle.lift s6.ext)
  ⟨s7.state,
    s1.ext.trans (s2.ext.trans (s3.ext.trans (s4.ext.trans (s5.ext.trans (s6.ext.trans s7.ext))))),
    s7.handle,
    applySubstOne_arith (lenΓ := Γ.length) (lenΔ := Δ.length) (S := seqSize Γ Δ + 30)
      s1.size_le s2.size_le s3.size_le s4.size_le s5.size_le s6.size_le s7.size_le
      (by omega)
      (by
        have hLenΓ := length_le_qListSize Γ
        have hLenΔ := length_le_qListSize Δ
        simp only [seqSize]; omega)
      (by simp only [seqSize, qListSize, hESz]; omega)
      (by
        have hLenΓ := length_le_qListSize Γ
        exact Nat.mul_le_mul (by simp only [seqSize]; omega)
          (by simp only [seqSize, qListSize, List.append_nil, hESz]; omega))
      (by
        have hLe : qListSize Γ + qListSize [] + qListSize Δ + 30 ≤ seqSize Γ Δ + 30 := by
          simp only [seqSize, qListSize]; omega
        exact Nat.mul_le_mul_left Γ.length
          (Nat.mul_le_mul (Nat.mul_le_mul_left 50 hLe) hLe))
      (by
        have hSzΓ' : qListSize Γ' = qListSize Γ := qListSize_map_substOneFVar_atom p hASz Γ
        have hLe : qListSize Γ' + qListSize Δ + qListSize [] + 30 ≤ seqSize Γ Δ + 30 := by
          simp only [seqSize, qListSize, hSzΓ']; omega
        exact Nat.mul_le_mul_left Δ.length
          (Nat.mul_le_mul (Nat.mul_le_mul_left 50 hLe) hLe))
      (by
        have hSzΓ' : qListSize Γ' = qListSize Γ := qListSize_map_substOneFVar_atom p hASz Γ
        have hSzΔ' : qListSize Δ' = qListSize Δ := qListSize_map_substOneFVar_atom p hASz Δ
        have hExSz : qSize (.ex exBody) = 8 := by dsimp only [exBody, qIff]; simp only [qSize, hASz]
        simp only [seqSize, qListSize, hExSz, hSzΓ', hSzΔ']; omega)
      (by
        have hSzΓ' : qListSize Γ' = qListSize Γ := qListSize_map_substOneFVar_atom p hASz Γ
        have hSzΔ' : qListSize Δ' = qListSize Δ := qListSize_map_substOneFVar_atom p hASz Δ
        have hExSz : qSize (.ex exBody) = 8 := by dsimp only [exBody, qIff]; simp only [qSize, hASz]
        have hCast : gStarSize (gStarCastR (congrArg (· :: Δ') hOpenA.symm) dIff) = gStarSize dIff :=
          gStarSize_castR (congrArg (· :: Δ') hOpenA.symm) dIff
        have hDEx : gStarSize dEx = seqSize Γ' (.ex exBody :: Δ') + gStarSize dIff := by
          change seqSize Γ' (.ex exBody :: Δ') +
            gStarSize (gStarCastR (congrArg (· :: Δ') hOpenA.symm) dIff) = _
          rw [hCast]
        rw [hDEx]
        simp only [dIff, dId, gStarSize, seqSize, qListSize, exBody, qIff,
          qSize, hASz, hExSz, hSzΓ', hSzΔ']; omega)
      (by
        have hSzΓ' : qListSize Γ' = qListSize Γ := qListSize_map_substOneFVar_atom p hASz Γ
        have hSzΔ' : qListSize Δ' = qListSize Δ := qListSize_map_substOneFVar_atom p hASz Δ
        simp only [seqSize, hSzΓ', hSzΔ']; omega)⟩

/-- Helper: structural recursion for `GDAGState.applySubstList`. -/
private def substListAux :
    ∀ (ps : List (Nat × QForm)) (st : GDAGState) {Γ Δ : List QForm},
      allSigOrPi 1 Γ = true → allSigOrPi 1 Δ = true →
      (∀ pa ∈ ps, IsQFree pa.2 = true ∧ qSize pa.2 = 1 ∧ usesVarQ pa.1 pa.2 = false) →
      GDAGHandle st Γ Δ →
      GDAGStep st
        (ps.foldl (fun l pa => l.map (substOneFVar pa.1 pa.2)) Γ)
        (ps.foldl (fun l pa => l.map (substOneFVar pa.1 pa.2)) Δ)
        (ps.length * (60 * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30)))
  | [], st, _, _, _, _, _, hd =>
      ⟨st, .refl st, hd, by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | (p, A) :: rest, st, Γ, Δ, hΓ, hΔ, hps, hd =>
      let hpa := hps (p, A) List.mem_cons_self
      let hRest := fun pa h => hps pa (List.mem_cons_of_mem _ h)
      let s1 := st.applySubstOne p A hΓ hΔ hpa.1 hpa.2.1 hpa.2.2 hd
      let s2 := substListAux rest s1.state
        (allSigOrPi1_map_substOneFVar hpa.1 hΓ) (allSigOrPi1_map_substOneFVar hpa.1 hΔ)
        hRest s1.handle
      ⟨s2.state, s1.ext.trans s2.ext, s2.handle,
        bubble_step_arith s1.size_le s2.size_le rfl
          (by rw [seqSize_map_substOneFVar_atom p hpa.2.1 Γ Δ])⟩

/-- Apply a sequential list of single-variable atomic substitutions `ps : List (Nat × QForm)` to an
existing DAG handle inside `GDAGState`. -/
def GDAGState.applySubstList (st : GDAGState) (ps : List (Nat × QForm)) {Γ Δ : List QForm}
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hps : ∀ pa ∈ ps, IsQFree pa.2 = true ∧ qSize pa.2 = 1 ∧ usesVarQ pa.1 pa.2 = false)
    (hd : GDAGHandle st Γ Δ) :
    GDAGStep st
      (ps.foldl (fun l pa => l.map (substOneFVar pa.1 pa.2)) Γ)
      (ps.foldl (fun l pa => l.map (substOneFVar pa.1 pa.2)) Δ)
      (ps.length * (60 * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30))) :=
  substListAux ps st hΓ hΔ hps hd

/-- Fold of `List.map (substOneFVar pa.1 pa.2)` equals mapping the folded formula substitution. -/
private theorem foldl_map_substOneFVar :
    ∀ (ps : List (Nat × QForm)) (l : List QForm),
      ps.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2)) l =
        l.map (fun φ => ps.foldl (fun f pa => substOneFVar pa.1 pa.2 f) φ)
  | [], l => by simp only [List.foldl_nil, List.map_id']
  | (p, A) :: rest, l => by
      simp only [List.foldl_cons]
      rw [foldl_map_substOneFVar rest (l.map (substOneFVar p A)), List.map_map]
      rfl

/-- Applying a single `substOneFVar` commutes with `substFVar` on the left via `substFVar_comp`. -/
private theorem foldl_substOneFVar_eq_substFVar (ps : List (Nat × QForm)) :
    ∀ φ : QForm,
      ps.foldl (fun f pa => substOneFVar pa.1 pa.2 f) φ =
        substFVar (fun u => ps.foldl (fun f pa => substOneFVar pa.1 pa.2 f) (.fvar u)) φ := by
  induction ps with
  | nil => intro φ; simp only [List.foldl_nil]; exact (substFVar_id φ).symm
  | cons pa rest ih =>
      intro φ
      simp only [List.foldl_cons]
      rw [ih (substOneFVar pa.1 pa.2 φ)]
      refine (substFVar_comp _ _ φ).trans ?_
      congr 1; funext u
      exact (ih (substOneFVar pa.1 pa.2 (.fvar u))).symm

/-- Lookup index of `u` inside a `Nodup` list `vs` when rewriting via Phase 1 (`vs[j] ↦ base + j`). -/
private theorem phase1_foldl_fvar :
    ∀ (vs : List Nat) (b u : Nat),
      vs.Nodup → (∀ v ∈ vs, v < b) → u < b →
      ((List.range vs.length).map fun j => (vs.getD j 0, QForm.fvar (b + j))).foldl
          (fun f pa => substOneFVar pa.1 pa.2 f) (.fvar u) =
        match vs.idxOf? u with
        | some j => .fvar (b + j)
        | none => .fvar u
  | [], b, u, _, _, _ => rfl
  | v :: rest, b, u, hNd, hLt, huLt => by
      have ⟨hvNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
      have hRestLt : ∀ w ∈ rest, w < b + 1 := fun w hw =>
        Nat.lt_trans (hLt w (List.mem_cons_of_mem _ hw)) (Nat.lt_succ_self b)
      have hMapEq : ((List.range (v :: rest).length).map fun j => ((v :: rest).getD j 0, QForm.fvar (b + j))) =
          (v, QForm.fvar b) :: ((List.range rest.length).map fun j => (rest.getD j 0, QForm.fvar ((b + 1) + j))) := by
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          Nat.add_zero, List.getD_cons_zero]
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, List.getD_cons_succ]
        congr 1; congr 1; omega
      rw [hMapEq, List.foldl_cons]
      by_cases huv : u = v
      · subst huv
        have hStep1 : substOneFVar u (.fvar b) (.fvar u) = .fvar b := by
          simp only [substOneFVar, substFVar, ↓reduceIte]
        rw [hStep1]
        have hNoHit : ∀ (ps : List (Nat × QForm)), (∀ pa ∈ ps, pa.1 < b) →
            ps.foldl (fun f pa => substOneFVar pa.1 pa.2 f) (.fvar b) = .fvar b := by
          intro ps
          induction ps with
          | nil => intro _; rfl
          | cons pa ps' ihp =>
              intro h
              have hne : b ≠ pa.1 := by have := h pa List.mem_cons_self; omega
              simp only [List.foldl_cons, substOneFVar, substFVar, hne, ↓reduceIte]
              exact ihp (fun x hx => h x (List.mem_cons_of_mem _ hx))
        rw [hNoHit _ (fun pa hpa => by
          rcases List.mem_map.mp hpa with ⟨j, hj, rfl⟩
          have hjLt : j < rest.length := List.mem_range.mp hj
          have hMem : rest.getD j 0 ∈ rest := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
            exact List.getElem_mem hjLt
          exact hLt _ (List.mem_cons_of_mem _ hMem))]
        simp only [List.idxOf?_cons, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      · have hStep1 : substOneFVar v (.fvar b) (.fvar u) = .fvar u := by
          simp only [substOneFVar, substFVar, huv, ↓reduceIte]
        rw [hStep1, phase1_foldl_fvar rest (b + 1) u hRestNd hRestLt (Nat.lt_trans huLt (Nat.lt_succ_self b))]
        have hneBeq : (v == u) = false := beq_false_of_ne (Ne.symm huv)
        simp only [List.idxOf?_cons, hneBeq]
        cases hIdx : rest.idxOf? u with
        | none => rfl
        | some j =>
            simp only [Option.map_some]
            congr 1; omega

/-- Phase 2 (`b + j ↦ σ (vs[j])`) acts as the identity on variables `< b` and maps `b + j ↦ σ (vs[j])`. -/
private theorem phase2_foldl_fvar (σ : Nat → QForm) (b : Nat) :
    ∀ (vs : List Nat) (k : Nat) (u : Nat),
      (∀ v ∈ vs, maxFVarQ (σ v) ≤ b) → b ≤ k →
      ((List.range vs.length).map fun j => (k + j, σ (vs.getD j 0))).foldl
          (fun f pa => substOneFVar pa.1 pa.2 f) (.fvar u) =
        if k ≤ u ∧ u < k + vs.length then σ (vs.getD (u - k) 0) else .fvar u
  | [], k, u, _, _ => by
      simp only [List.length_nil, Nat.add_zero, List.range_zero, List.map_nil, List.foldl_nil]
      have h : ¬(k ≤ u ∧ u < k) := by omega
      simp only [h, ↓reduceIte]
  | v :: rest, k, u, hMax, hbk => by
      have hMapEq : ((List.range (v :: rest).length).map fun j => (k + j, σ ((v :: rest).getD j 0))) =
          (k, σ v) :: ((List.range rest.length).map fun j => ((k + 1) + j, σ (rest.getD j 0))) := by
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          Nat.add_zero, List.getD_cons_zero]
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, List.getD_cons_succ]
        congr 1; omega
      rw [hMapEq, List.foldl_cons]
      have hFix : ∀ (ps : List (Nat × QForm)) (f : QForm),
          (∀ pa ∈ ps, usesVarQ pa.1 f = false) →
          ps.foldl (fun acc pa => substOneFVar pa.1 pa.2 acc) f = f := by
        intro ps
        induction ps with
        | nil => intro _ _; rfl
        | cons pa ps' ihp =>
            intro f h
            have h1 : substOneFVar pa.1 pa.2 f = f := by
              have hu := h pa List.mem_cons_self
              have hEq : substOneFVar pa.1 pa.2 f = substFVar QForm.fvar f := by
                apply substFVar_congr
                intro w hw
                have hne : w ≠ pa.1 := by
                  intro heq; subst heq; rw [hu] at hw; exact Bool.noConfusion hw
                simp only [hne, ↓reduceIte]
              rw [hEq, substFVar_id]
            simp only [List.foldl_cons, h1]
            exact ihp f (fun x hx => h x (List.mem_cons_of_mem _ hx))
      by_cases huk : u = k
      · subst huk
        have hStep : substOneFVar u (σ v) (.fvar u) = σ v := by
          simp only [substOneFVar, substFVar, ↓reduceIte]
        rw [hStep]
        rw [hFix _ (σ v) (fun pa hpa => by
          rcases List.mem_map.mp hpa with ⟨j, _, rfl⟩
          exact usesVarQ_false_of_ge_maxFVarQ
            (Nat.le_trans (hMax v List.mem_cons_self) (by omega)))]
        have hIn : u ≤ u ∧ u < u + (v :: rest).length := by simp only [List.length_cons]; omega
        simp only [hIn, and_self, ↓reduceIte, Nat.sub_self, List.getD_cons_zero]
      · have hStep : substOneFVar k (σ v) (.fvar u) = .fvar u := by
          simp only [substOneFVar, substFVar, huk, ↓reduceIte]
        rw [hStep, phase2_foldl_fvar σ b rest (k + 1) u
          (fun w hw => hMax w (List.mem_cons_of_mem _ hw)) (by omega)]
        by_cases hIn : k + 1 ≤ u ∧ u < k + 1 + rest.length
        · have hIn' : k ≤ u ∧ u < k + (v :: rest).length := by simp only [List.length_cons]; omega
          simp only [hIn, hIn', and_self, ↓reduceIte]
          have hSub : u - k = (u - (k + 1)) + 1 := by omega
          rw [hSub]; rfl
        · have hOut' : ¬(k ≤ u ∧ u < k + (v :: rest).length) := by
            simp only [List.length_cons]; omega
          simp only [hIn, hOut', ↓reduceIte]

/-- Helper: if `vs.idxOf? u = some j`, then `j < vs.length` and `vs.getD j 0 = u`. -/
private theorem idxOf?_some_spec :
    ∀ (vs : List Nat) (u j : Nat), vs.idxOf? u = some j → j < vs.length ∧ vs.getD j 0 = u
  | [], _, _, h => nomatch h
  | v :: rest, u, j, h => by
      simp only [List.idxOf?_cons] at h
      by_cases hvu : v = u
      · subst hvu
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, rfl⟩
      · have hne : (v == u) = false := beq_false_of_ne hvu
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : rest.idxOf? u with
        | none => rw [hr] at h; exact nomatch h
        | some j' =>
            rw [hr, Option.map_some, Option.some.injEq] at h
            subst h
            have ih := idxOf?_some_spec rest u j' hr
            exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

/-- **Capture-Free Simultaneous Atomic Substitution on Existing DAG Handles
(`GDAGState.applySubstSimult`, Krajíček–Pudlák 1990 Lemma 2.1):**
For any finite `Nodup` support `vs : List Nat` and any simultaneous atomic substitution
`σ : Nat → QForm` satisfying `∀ v ∈ vs, IsQFree (σ v) = true ∧ qSize (σ v) = 1` and
`∀ u ∉ vs, σ u = .fvar u`, derives `Γ.map (substFVar σ) ⊢ Δ.map (substFVar σ)` from any
existing handle `hd : GDAGHandle st Γ Δ` in strictly additive DAG size
`≤ 2 * vs.length * (60 * (seqSize Γ Δ + 30) ^ 3)` with ZERO duplication of `st`! -/
def GDAGState.applySubstSimult (st : GDAGState) {Γ Δ : List QForm}
    (vs : List Nat) (σ : Nat → QForm)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hNd : vs.Nodup)
    (hAtom : ∀ v ∈ vs, IsQFree (σ v) = true ∧ qSize (σ v) = 1)
    (hOutside : ∀ u, u ∉ vs → σ u = .fvar u)
    (hd : GDAGHandle st Γ Δ) :
    GDAGStep st (Γ.map (substFVar σ)) (Δ.map (substFVar σ))
      (2 * vs.length * (60 * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30))) := by
  let maxVs := vs.foldl Nat.max 0
  let maxIm := vs.foldl (fun acc v => Nat.max acc (maxFVarQ (σ v))) 0
  let b := Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ)) (Nat.max maxVs maxIm) + 1
  have hVsLt : ∀ v ∈ vs, v < b := by
    have hFold : ∀ (xs : List Nat) (init : Nat), ∀ v ∈ xs, v ≤ xs.foldl Nat.max init := by
      intro xs
      induction xs with
      | nil => intro _ _ h; exact absurd h List.not_mem_nil
      | cons a rest ih =>
          intro init v hv
          have hInit : ∀ (ys : List Nat) (x : Nat), x ≤ ys.foldl Nat.max x := by
            intro ys; induction ys with
            | nil => intro _; exact Nat.le_refl _
            | cons y ys' ihy => intro x; exact Nat.le_trans (Nat.le_max_left x y) (ihy _)
          rcases List.mem_cons.mp hv with rfl | hr
          · exact Nat.le_trans (Nat.le_max_right init v) (hInit rest _)
          · exact ih (Nat.max init a) v hr
    intro v hv
    have h1 := hFold vs 0 v hv
    have h2 : maxVs ≤ Nat.max maxVs maxIm := Nat.le_max_left _ _
    have h3 : Nat.max maxVs maxIm ≤ Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
        (Nat.max maxVs maxIm) := Nat.le_max_right _ _
    dsimp only [b, maxVs] at h2 h3 ⊢; omega
  have hImLe : ∀ v ∈ vs, maxFVarQ (σ v) ≤ b := by
    have hFold : ∀ (xs : List Nat) (init : Nat),
        ∀ v ∈ xs, maxFVarQ (σ v) ≤ xs.foldl (fun acc w => Nat.max acc (maxFVarQ (σ w))) init := by
      intro xs
      induction xs with
      | nil => intro _ _ h; exact absurd h List.not_mem_nil
      | cons a rest ih =>
          intro init v hv
          have hInit : ∀ (ys : List Nat) (x : Nat),
              x ≤ ys.foldl (fun acc w => Nat.max acc (maxFVarQ (σ w))) x := by
            intro ys; induction ys with
            | nil => intro _; exact Nat.le_refl _
            | cons y ys' ihy => intro x; exact Nat.le_trans (Nat.le_max_left x _) (ihy _)
          rcases List.mem_cons.mp hv with rfl | hr
          · exact Nat.le_trans (Nat.le_max_right init _) (hInit rest _)
          · exact ih _ v hr
    intro v hv
    have h1 := hFold vs 0 v hv
    have h2 : maxIm ≤ Nat.max maxVs maxIm := Nat.le_max_right _ _
    have h3 : Nat.max maxVs maxIm ≤ Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ))
        (Nat.max maxVs maxIm) := Nat.le_max_right _ _
    dsimp only [b, maxIm] at h2 h3 ⊢; omega
  let p1 : List (Nat × QForm) := (List.range vs.length).map fun j => (vs.getD j 0, .fvar (b + j))
  let p2 : List (Nat × QForm) := (List.range vs.length).map fun j => (b + j, σ (vs.getD j 0))
  have hp1Ok : ∀ pa ∈ p1, IsQFree pa.2 = true ∧ qSize pa.2 = 1 ∧ usesVarQ pa.1 pa.2 = false := by
    intro pa hpa
    rcases List.mem_map.mp hpa with ⟨j, hj, rfl⟩
    have hjLt : j < vs.length := List.mem_range.mp hj
    have hMem : vs.getD j 0 ∈ vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      exact List.getElem_mem hjLt
    have hlt := hVsLt _ hMem
    refine ⟨rfl, rfl, decide_eq_false (by omega)⟩
  have hp2Ok : ∀ pa ∈ p2, IsQFree pa.2 = true ∧ qSize pa.2 = 1 ∧ usesVarQ pa.1 pa.2 = false := by
    intro pa hpa
    rcases List.mem_map.mp hpa with ⟨j, hj, rfl⟩
    have hjLt : j < vs.length := List.mem_range.mp hj
    have hMem : vs.getD j 0 ∈ vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      exact List.getElem_mem hjLt
    have ha := hAtom _ hMem
    exact ⟨ha.1, ha.2, usesVarQ_false_of_ge_maxFVarQ (Nat.le_trans (hImLe _ hMem) (by omega))⟩
  let s1 := st.applySubstList p1 hΓ hΔ hp1Ok hd
  have hAll1 : ∀ (ps : List (Nat × QForm)) (l : List QForm),
      allSigOrPi 1 l = true →
      (∀ pa ∈ ps, IsQFree pa.2 = true) →
      allSigOrPi 1 (ps.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2)) l) = true := by
    intro ps
    induction ps with
    | nil => intro _ hl _; exact hl
    | cons pa rest ih =>
        intro l hl hp
        exact ih _ (allSigOrPi1_map_substOneFVar (hp pa List.mem_cons_self) hl)
          (fun x hx => hp x (List.mem_cons_of_mem _ hx))
  have hSz1 : ∀ (ps : List (Nat × QForm)) (l : List QForm),
      (∀ pa ∈ ps, qSize pa.2 = 1) →
      qListSize (ps.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2)) l) = qListSize l := by
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons pa rest ih =>
        intro l hp
        rw [List.foldl_cons, ih _ (fun x hx => hp x (List.mem_cons_of_mem _ hx)),
          qListSize_map_substOneFVar_atom pa.1 (hp pa List.mem_cons_self) l]
  let s2 := s1.state.applySubstList p2
    (hAll1 p1 Γ hΓ (fun pa h => (hp1Ok pa h).1))
    (hAll1 p1 Δ hΔ (fun pa h => (hp1Ok pa h).1))
    hp2Ok s1.handle
  have hFormEq : ∀ φ : QForm, maxFVarQ φ < b →
      p2.foldl (fun f pa => substOneFVar pa.1 pa.2 f)
        (p1.foldl (fun f pa => substOneFVar pa.1 pa.2 f) φ) = substFVar σ φ := by
    intro φ hφLt
    rw [foldl_substOneFVar_eq_substFVar p1 φ, foldl_substOneFVar_eq_substFVar p2, substFVar_comp]
    apply substFVar_congr
    intro u hu
    have huLt : u < b := Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ φ hu) (Nat.le_of_lt hφLt)
    rw [phase1_foldl_fvar vs b u hNd hVsLt huLt]
    cases hIdx : vs.idxOf? u with
    | none =>
        rw [← foldl_substOneFVar_eq_substFVar p2 (.fvar u),
          phase2_foldl_fvar σ b vs b u hImLe (Nat.le_refl b)]
        have hOut : ¬(b ≤ u ∧ u < b + vs.length) := by omega
        simp only [hOut, ↓reduceIte]
        have hNotMem : u ∉ vs := List.idxOf?_eq_none_iff.mp hIdx
        exact (hOutside u hNotMem).symm
    | some j =>
        rw [← foldl_substOneFVar_eq_substFVar p2 (.fvar (b + j)),
          phase2_foldl_fvar σ b vs b (b + j) hImLe (Nat.le_refl b)]
        have ⟨hjLt, hGet⟩ := idxOf?_some_spec vs u j hIdx
        have hIn : b ≤ b + j ∧ b + j < b + vs.length := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [hIn, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hGet]
  have hListEq : ∀ l : List QForm, maxFVarList l < b →
      p2.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2))
        (p1.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2)) l) = l.map (substFVar σ) := by
    intro l hlLt
    rw [foldl_map_substOneFVar p1 l, foldl_map_substOneFVar p2, List.map_map]
    apply List.map_congr_left
    intro φ hφ
    have hMemMax : ∀ (xs : List QForm), ∀ f ∈ xs, maxFVarQ f ≤ maxFVarList xs := by
      intro xs
      induction xs with
      | nil => intro _ h; exact absurd h List.not_mem_nil
      | cons a rest ih =>
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hr
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih f hr) (Nat.le_max_right _ _)
    exact hFormEq φ (Nat.lt_of_le_of_lt (hMemMax l φ hφ) hlLt)
  have hEqL := hListEq Γ (by
    have h1 : maxFVarList Γ ≤ Nat.max (maxFVarList Γ) (maxFVarList Δ) := Nat.le_max_left _ _
    have h2 : Nat.max (maxFVarList Γ) (maxFVarList Δ) ≤
        Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ)) (Nat.max maxVs maxIm) := Nat.le_max_left _ _
    dsimp only [b]; omega)
  have hEqR := hListEq Δ (by
    have h1 : maxFVarList Δ ≤ Nat.max (maxFVarList Γ) (maxFVarList Δ) := Nat.le_max_right _ _
    have h2 : Nat.max (maxFVarList Γ) (maxFVarList Δ) ≤
        Nat.max (Nat.max (maxFVarList Γ) (maxFVarList Δ)) (Nat.max maxVs maxIm) := Nat.le_max_left _ _
    dsimp only [b]; omega)
  refine ⟨s2.state, s1.ext.trans s2.ext, (s2.handle.castL hEqL).castR hEqR, ?_⟩
  have hLen1 : p1.length = vs.length := by simp [p1]
  have hLen2 : p2.length = vs.length := by simp [p2]
  have hSeq1 : seqSize (p1.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2)) Γ)
      (p1.foldl (fun acc pa => acc.map (substOneFVar pa.1 pa.2)) Δ) = seqSize Γ Δ := by
    simp only [seqSize, hSz1 p1 Γ (fun pa h => (hp1Ok pa h).2.1),
      hSz1 p1 Δ (fun pa h => (hp1Ok pa h).2.1)]
  have hb1 : s1.state.size ≤ st.size +
      vs.length * (60 * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30)) := by
    simpa only [hLen1] using s1.size_le
  have hb2 : s2.state.size ≤ s1.state.size +
      vs.length * (60 * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30) * (seqSize Γ Δ + 30)) := by
    simpa only [hLen2, hSeq1] using s2.size_le
  exact (by
    have h2Mul : ∀ a b : Nat, 2 * a * b = a * b + a * b := fun a b => by
      rw [Nat.two_mul, Nat.add_mul]
    rw [h2Mul]
    exact Nat.le_trans hb2 (Nat.le_trans (Nat.add_le_add_right hb1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))))

end PNP.S12ToG1Star


