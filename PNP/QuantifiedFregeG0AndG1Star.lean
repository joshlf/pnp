import PNP.QuantifiedFregeGCore

/-!
# Propositional Equivalences `G_0 ≡_p Frege` and Forward `EF ≤_p G_1^*` (`QuantifiedFregeG0AndG1Star`)

This module mechanizes the propositional Frege equivalence and forward Extended Frege simulation
of Krajíček and Pudlák (1990), *Quantified propositional calculi and fragments of bounded
arithmetic*, over the quantified sequent calculi defined in `PNP.QuantifiedFregeGCore`:

1. **Formula Bridges & Reusable `ClosedFregeSchema` Library:**
   - Bidirectional translation (`fregeToQForm` / `qToFrege`) between quantifier-free `QForm` and
     `FregeFormula n`, plus choice-free truth-table compilation (`mkClosedSchema`) with explicit
     structural step bounds (`schemaStepBound`) for constant-arity Gentzen rule schemas.
2. **Theorem 1 (`g0_p_equiv_ef_frege` — `G_0 ≡_p Frege`):**
   - Bidirectional polynomial-size simulations between quantifier-free DAG `GDAGProof 0` (`G_0`/`PK`)
     and both extension-free `EFDeriv` and Hilbert `FregeProof` CNF refutations.
3. **Theorem 2 Direction 1 (`g1Star_p_simulates_ef`, `g1Star_p_simulates_efProof` — `EF ≤_p G_1^*`):**
   - Translates any `EFDeriv` (with extension definitions `e_j ↔ D_j`) into a right-linear tree-like
     `G_1^*` proof of linear step count `O(|π|)` via reverse-order `∃L`/`∃R`/`Σ^q_1`-cut elimination.
   - The reverse witnessing simulation `G_1^* ≤_p EF`, `g1Star_p_equiv_ef`, and bounded-arithmetic
     translations live in `PNP.QuantifiedFregeGEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuantifiedFregeG

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 3: Formula Bridges, Reusable `ClosedFregeSchema` Library, and `G_0 ≡_p Frege` -/

/-- Lift a finite Boolean assignment `a : Assignment n` to a total `Nat → Bool` environment. -/
def assignToEnv {n : Nat} (a : Assignment n) (v : Nat) : Bool :=
  if h : v < n then a ⟨v, h⟩ else false

/-- Syntactic AST size of a `FregeFormula n`. -/
def fregeFormulaSize {n : Nat} : FregeFormula n → Nat
  | .var _ | .falsum => 1
  | .imp φ ψ => fregeFormulaSize φ + fregeFormulaSize ψ + 1

/-- Every `FregeFormula n` has positive size. -/
theorem fregeFormulaSize_pos {n : Nat} (φ : FregeFormula n) : 1 ≤ fregeFormulaSize φ := by
  cases φ <;> simp only [fregeFormulaSize] <;> omega

/-- Embed a propositional `FregeFormula n` into quantifier-free `QForm`. -/
def fregeToQForm {n : Nat} : FregeFormula n → QForm
  | .var v => .fvar v.val
  | .falsum => .bot
  | .imp φ ψ => .imp (fregeToQForm φ) (fregeToQForm ψ)

/-- Every `fregeToQForm φ` is quantifier-free and locally closed (`IsQFree = true`). -/
theorem isQFree_fregeToQForm {n : Nat} : ∀ φ : FregeFormula n, IsQFree (fregeToQForm φ) = true
  | .var _ | .falsum => rfl
  | .imp φ ψ => by
      have h1 := isQFree_fregeToQForm φ; have h2 := isQFree_fregeToQForm ψ
      simp only [IsQFree, fregeToQForm, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Exact semantic agreement between `fregeToQForm` and `FregeFormula.eval`. -/
theorem qEval_fregeToQForm {n : Nat} (a : Assignment n) :
    ∀ φ : FregeFormula n, qEval (assignToEnv a) (fregeToQForm φ) = φ.eval a
  | .var v => by simp only [fregeToQForm, qEval, evalQ, assignToEnv, v.isLt, ↓reduceDIte, FregeFormula.eval]
  | .falsum => rfl
  | .imp φ ψ => by
      simp only [fregeToQForm, qEval, evalQ, FregeFormula.eval]
      exact congrArg₂ (fun x y => !x || y) (qEval_fregeToQForm a φ) (qEval_fregeToQForm a ψ)

/-- Exact size preservation of `fregeToQForm`. -/
theorem qSize_fregeToQForm {n : Nat} : ∀ φ : FregeFormula n, qSize (fregeToQForm φ) = fregeFormulaSize φ
  | .var _ | .falsum => rfl
  | .imp φ ψ => by
      simp only [fregeToQForm, qSize, fregeFormulaSize, qSize_fregeToQForm φ, qSize_fregeToQForm ψ]

/-- Check whether every free variable occurring in `φ : QForm` is strictly below `n`. -/
def qVarsLt (n : Nat) : QForm → Bool
  | .bot | .top | .bvar _ => true
  | .fvar v => decide (v < n)
  | .neg φ | .ex φ | .all φ => qVarsLt n φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => qVarsLt n φ && qVarsLt n ψ

/-- Every `fregeToQForm φ` uses only free variables `< n`. -/
theorem qVarsLt_fregeToQForm {n : Nat} : ∀ φ : FregeFormula n, qVarsLt n (fregeToQForm φ) = true
  | .var v => decide_eq_true v.isLt
  | .falsum => rfl
  | .imp φ ψ => by
      simp only [fregeToQForm, qVarsLt, qVarsLt_fregeToQForm φ, qVarsLt_fregeToQForm ψ, Bool.and_self]

/-- Translate a quantifier-free `QForm` (with free variables `< n`) into `FregeFormula n`. -/
def qToFrege (n : Nat) : QForm → FregeFormula n
  | .bot => .falsum
  | .top => fregeTop
  | .fvar v => if h : v < n then .var ⟨v, h⟩ else .falsum
  | .neg φ => (qToFrege n φ).neg
  | .and φ ψ => fregeAnd (qToFrege n φ) (qToFrege n ψ)
  | .or φ ψ => fregeOr (qToFrege n φ) (qToFrege n ψ)
  | .imp φ ψ => .imp (qToFrege n φ) (qToFrege n ψ)
  | .bvar _ | .ex _ | .all _ => .falsum

/-- `qToFrege n` is an exact left inverse to `fregeToQForm`. -/
theorem qToFrege_fregeToQForm {n : Nat} : ∀ φ : FregeFormula n, qToFrege n (fregeToQForm φ) = φ
  | .var v => by simp only [fregeToQForm, qToFrege, v.isLt, ↓reduceDIte]
  | .falsum => rfl
  | .imp φ ψ => congrArg₂ FregeFormula.imp (qToFrege_fregeToQForm φ) (qToFrege_fregeToQForm ψ)

/-- `qToFrege` maps `qConj` to `fregeConj`. -/
theorem qToFrege_qConj (n : Nat) : ∀ fs : List QForm, qToFrege n (qConj fs) = fregeConj (fs.map (qToFrege n))
  | [] => rfl
  | f :: rest => by simp only [qConj, qToFrege, List.map_cons, fregeConj, qToFrege_qConj n rest]

/-- `qToFrege` maps `qDisj` to `fregeDisj`. -/
theorem qToFrege_qDisj (n : Nat) : ∀ fs : List QForm, qToFrege n (qDisj fs) = fregeDisj (fs.map (qToFrege n))
  | [] => rfl
  | f :: rest => by simp only [qDisj, qToFrege, List.map_cons, fregeDisj, qToFrege_qDisj n rest]

/-- Exact semantic agreement between `qToFrege` and `qEval` on quantifier-free formulas with vars `< n`. -/
theorem qToFrege_eval {n : Nat} (a : Assignment n) :
    ∀ (φ : QForm), IsQFree φ = true → qVarsLt n φ = true →
      (qToFrege n φ).eval a = qEval (assignToEnv a) φ
  | .bot, _, _ => rfl
  | .top, _, _ => rfl
  | .fvar v, _, hv => by
      have hlt : v < n := of_decide_eq_true hv
      simp only [qToFrege, hlt, ↓reduceDIte, FregeFormula.eval, qEval, evalQ, assignToEnv]
  | .bvar _, hqf, _ => Bool.noConfusion hqf
  | .neg φ, hqf, hv => by
      have ih := qToFrege_eval a φ hqf hv
      simp only [qToFrege, FregeFormula.neg, FregeFormula.eval, Bool.or_false, ih, qEval, evalQ]
  | .and φ ψ, hqf, hv => by
      simp only [IsQFree, noQuant, lcQ, qVarsLt, Bool.and_eq_true] at hqf hv
      have h1 := qToFrege_eval a φ (by simp only [IsQFree, hqf.1.1, hqf.2.1, Bool.and_self]) hv.1
      have h2 := qToFrege_eval a ψ (by simp only [IsQFree, hqf.1.2, hqf.2.2, Bool.and_self]) hv.2
      simp only [qToFrege, fregeAnd, FregeFormula.neg, FregeFormula.eval, qEval, evalQ, h1, h2]
      cases evalQ [] (assignToEnv a) φ <;> cases evalQ [] (assignToEnv a) ψ <;> rfl
  | .or φ ψ, hqf, hv => by
      simp only [IsQFree, noQuant, lcQ, qVarsLt, Bool.and_eq_true] at hqf hv
      have h1 := qToFrege_eval a φ (by simp only [IsQFree, hqf.1.1, hqf.2.1, Bool.and_self]) hv.1
      have h2 := qToFrege_eval a ψ (by simp only [IsQFree, hqf.1.2, hqf.2.2, Bool.and_self]) hv.2
      simp only [qToFrege, fregeOr, FregeFormula.neg, FregeFormula.eval, qEval, evalQ, h1, h2]
      cases evalQ [] (assignToEnv a) φ <;> cases evalQ [] (assignToEnv a) ψ <;> rfl
  | .imp φ ψ, hqf, hv => by
      simp only [IsQFree, noQuant, lcQ, qVarsLt, Bool.and_eq_true] at hqf hv
      have h1 := qToFrege_eval a φ (by simp only [IsQFree, hqf.1.1, hqf.2.1, Bool.and_self]) hv.1
      have h2 := qToFrege_eval a ψ (by simp only [IsQFree, hqf.1.2, hqf.2.2, Bool.and_self]) hv.2
      simp only [qToFrege, FregeFormula.eval, qEval, evalQ, h1, h2]
  | .ex _, hqf, _ | .all _, hqf, _ => Bool.noConfusion hqf

private theorem liftFormula_zero_self {n : Nat} : ∀ φ : FregeFormula n, liftFormula 0 φ = φ
  | .var _ => rfl
  | .falsum => rfl
  | .imp φ ψ => congrArg₂ FregeFormula.imp (liftFormula_zero_self φ) (liftFormula_zero_self ψ)

private theorem allSigOrPi_zero_map_frege {n : Nat} (fs : List (FregeFormula n)) :
    allSigOrPi 0 (fs.map fregeToQForm) = true := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
      simp only [List.map_cons, allSigOrPi_cons, isSigOrPi_zero, isQFree_fregeToQForm, ih, Bool.and_self]

/-! ### Direction 1: `G_0` Polynomial Simulation of Propositional Frege (`Frege ≤_p G_0`) -/

private structure G0Acc (Γ : List QForm) where
  lines : List GDAGLine
  valid : gDagLinesValid (some 0) [] lines = true

private def G0Acc.HasLine {Γ : List QForm} (acc : G0Acc Γ) (idx : Nat) (φ : QForm) : Prop :=
  idx < acc.lines.length ∧
  (acc.lines.map (fun l => (l.lhs, l.rhs))).getD idx ([], []) = (Γ, [φ])

private def G0Acc.push {Γ : List QForm} (acc : G0Acc Γ) (ln : GDAGLine)
    (hv : ln.isValid (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs))) = true) : G0Acc Γ where
  lines := acc.lines ++ [ln]
  valid := by
    rw [gDagLinesValid_append, acc.valid, Bool.true_and]
    simp only [gDagLinesValid, List.nil_append, hv, Bool.and_true]

private theorem G0Acc.hasLine_push_old {Γ : List QForm} (acc : G0Acc Γ) (ln : GDAGLine) (hv)
    {i : Nat} {φ : QForm} (hi : acc.HasLine i φ) : (acc.push ln hv).HasLine i φ := by
  refine ⟨by simp only [G0Acc.push, List.length_append, List.length_singleton]; have := hi.1; omega, ?_⟩
  have hlt : i < (acc.lines.map (fun l => (l.lhs, l.rhs))).length := by
    simp only [List.length_map]; exact hi.1
  simp only [G0Acc.push, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  simpa only [List.getD_eq_getElem?_getD] using hi.2

private theorem G0Acc.hasLine_push_self {Γ : List QForm} (acc : G0Acc Γ) (ln : GDAGLine) (hv)
    {φ : QForm} (hL : ln.lhs = Γ) (hR : ln.rhs = [φ]) :
    (acc.push ln hv).HasLine acc.lines.length φ := by
  refine ⟨by simp only [G0Acc.push, List.length_append, List.length_singleton]; omega, ?_⟩
  have hle : (acc.lines.map (fun l => (l.lhs, l.rhs))).length ≤ acc.lines.length := by
    simp only [List.length_map]; exact Nat.le_refl _
  simp only [G0Acc.push, List.map_append, List.map_singleton, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hle, List.length_map, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some, hL, hR]

private def G0Acc.appendGStar {Γ : List QForm} (hΓ : allSigOrPi 0 Γ = true) (acc : G0Acc Γ)
    {φ : QForm} (hφ : IsQFree φ = true) (d : GStarProof 0 Γ [φ]) : G0Acc Γ :=
  let p := gStarToGDag d hΓ (by simp only [allSigOrPi_cons, isSigOrPi_zero, hφ]; rfl)
  { lines := acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)
    valid := by
      rw [gDagLinesValid_append, acc.valid, Bool.true_and]
      have hsh := gDagLinesValid_shift_append (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs)))
        [] p.lines p.valid
      simp only [List.append_nil, List.length_map] at hsh
      simpa only [List.nil_append] using hsh }

private theorem G0Acc.appendGStar_spec {Γ : List QForm} (hΓ : allSigOrPi 0 Γ = true) (acc : G0Acc Γ)
    {φ : QForm} (hφ : IsQFree φ = true) (d : GStarProof 0 Γ [φ]) :
    let acc' := acc.appendGStar hΓ hφ d
    acc'.lines.length = acc.lines.length + gStarStepCount d ∧
    acc'.HasLine (acc.lines.length + gStarStepCount d - 1) φ ∧
    ∀ i ψ, acc.HasLine i ψ → acc'.HasLine i ψ := by
  dsimp only [G0Acc.appendGStar]
  have hΔ : allSigOrPi 0 [φ] = true := by simp only [allSigOrPi_cons, isSigOrPi_zero, hφ]; rfl
  let p := gStarToGDag d hΓ hΔ
  have hsz : p.lines.length = gStarStepCount d := (gStar_to_gDag_size d hΓ hΔ).2
  have hlen : (acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)).length =
      acc.lines.length + gStarStepCount d := by
    simp only [List.length_append, List.length_map, hsz]
  have hpos : 1 ≤ gStarStepCount d := gStarStepCount_pos d
  refine ⟨hlen, ⟨by rw [hlen]; omega, ?_⟩, ?_⟩
  · have hle : (acc.lines.map (fun l => (l.lhs, l.rhs))).length ≤ acc.lines.length + gStarStepCount d - 1 := by
      simp only [List.length_map]; omega
    have hsub : acc.lines.length + gStarStepCount d - 1 - acc.lines.length = p.lines.length - 1 := by omega
    have hlt : p.lines.length - 1 < p.lines.length := by omega
    change ((acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)).map
      (fun l => (l.lhs, l.rhs))).getD (acc.lines.length + gStarStepCount d - 1) ([], []) = (Γ, [φ])
    simp only [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right hle,
      List.length_map, hsub, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some, shiftLineIndices]
    have hget : p.lines[p.lines.length - 1] = p.lines.getD (p.lines.length - 1) ⟨[], [], .botL⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]
    have hl := p.last_eq; dsimp only at hl
    exact Prod.ext hl.1 hl.2
  · intro i ψ hi
    refine ⟨by rw [hlen]; have := hi.1; omega, ?_⟩
    have hlt : i < (acc.lines.map (fun l => (l.lhs, l.rhs))).length := by
      simp only [List.length_map]; exact hi.1
    simp only [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simpa only [List.getD_eq_getElem?_getD] using hi.2

private theorem G0Acc.getD_push_self {Γ : List QForm} (acc : G0Acc Γ) (ln : GDAGLine) (hv) :
    ((acc.push ln hv).lines.map (fun l => (l.lhs, l.rhs))).getD acc.lines.length ([], []) =
      (ln.lhs, ln.rhs) := by
  have hle : (acc.lines.map (fun l => (l.lhs, l.rhs))).length ≤ acc.lines.length := by
    simp only [List.length_map]; exact Nat.le_refl _
  simp only [G0Acc.push, List.map_append, List.map_singleton, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hle, List.length_map, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private theorem G0Acc.getD_push_old {Γ : List QForm} (acc : G0Acc Γ) (ln : GDAGLine) (hv)
    {k : Nat} (hk : k < acc.lines.length) :
    ((acc.push ln hv).lines.map (fun l => (l.lhs, l.rhs))).getD k ([], []) =
      (acc.lines.map (fun l => (l.lhs, l.rhs))).getD k ([], []) := by
  have hlt : k < (acc.lines.map (fun l => (l.lhs, l.rhs))).length := by
    simp only [List.length_map]; exact hk
  simp only [G0Acc.push, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem allSigOrPi0_nil : allSigOrPi 0 [] = true := rfl

private def G0Acc.pushMP {Γ : List QForm} (hΓ : allSigOrPi 0 Γ = true) (acc : G0Acc Γ)
    {A B : QForm} (hA : IsQFree A = true) (hB : IsQFree B = true)
    (pi pj : Nat) (hpi : acc.HasLine pi A) (hpj : acc.HasLine pj (.imp A B)) :
    { acc' : G0Acc Γ //
      acc'.lines.length = acc.lines.length + 7 ∧
      acc'.HasLine (acc.lines.length + 6) B ∧
      ∀ k ψ, acc.HasLine k ψ → acc'.HasLine k ψ } := by
  have hImp : IsQFree (.imp A B) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hA hB ⊢
    exact ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩
  let k0 := acc.lines.length
  let ln0 : GDAGLine := ⟨Γ, [B, A], .weakenR pi B⟩
  have hv0 : ln0.isValid (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [ln0, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons, allSigOrPi0_nil,
      isSigOrPi_zero, hA, hB, List.length_map, hpi.1, hpi.2, decide_true, Bool.and_self]
  let acc1 := acc.push ln0 hv0
  have hlen1 : acc1.lines.length = k0 + 1 := by
    simp only [acc1, G0Acc.push, k0, List.length_append, List.length_singleton]
  have h0_1 : (acc1.lines.map (fun l => (l.lhs, l.rhs))).getD k0 ([], []) = (Γ, [B, A]) :=
    acc.getD_push_self ln0 hv0
  let ln1 : GDAGLine := ⟨Γ, [A, B], .exchangeR k0 [] [] B A⟩
  have hv1 : ln1.isValid (some 0) (acc1.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk0 : k0 < acc1.lines.length := by rw [hlen1]; omega
    simp only [ln1, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons, allSigOrPi0_nil,
      isSigOrPi_zero, hA, hB, List.length_map, hk0, h0_1, List.nil_append, decide_true, Bool.and_self]
  let acc2 := acc1.push ln1 hv1
  have hlen2 : acc2.lines.length = k0 + 2 := by
    simp only [acc2, G0Acc.push, List.length_append, List.length_singleton, hlen1]
  have h1_2 : (acc2.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 1) ([], []) = (Γ, [A, B]) := by
    simpa only [hlen1] using acc1.getD_push_self ln1 hv1
  let ln2 : GDAGLine := ⟨B :: Γ, [B], .ax B⟩
  have hv2 : ln2.isValid (some 0) (acc2.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [ln2, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons, allSigOrPi0_nil,
      isSigOrPi_zero, hB, List.mem_cons_self, decide_true, Bool.and_self]
  let acc3 := acc2.push ln2 hv2
  have hlen3 : acc3.lines.length = k0 + 3 := by
    simp only [acc3, G0Acc.push, List.length_append, List.length_singleton, hlen2]
  have h1_3 : (acc3.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 1) ([], []) = (Γ, [A, B]) := by
    rw [acc2.getD_push_old ln2 hv2 (by rw [hlen2]; omega), h1_2]
  have h2_3 : (acc3.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 2) ([], []) = (B :: Γ, [B]) := by
    simpa only [hlen2] using acc2.getD_push_self ln2 hv2
  let ln3 : GDAGLine := ⟨.imp A B :: Γ, [B], .impL (k0 + 1) (k0 + 2) A B⟩
  have hv3 : ln3.isValid (some 0) (acc3.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk1 : k0 + 1 < acc3.lines.length := by rw [hlen3]; omega
    have hk2 : k0 + 2 < acc3.lines.length := by rw [hlen3]; omega
    simp only [ln3, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons, allSigOrPi0_nil,
      isSigOrPi_zero, hImp, hB, List.length_map, hk1, hk2, h1_3, h2_3, decide_true, Bool.and_self]
  let acc4 := acc3.push ln3 hv3
  have hlen4 : acc4.lines.length = k0 + 4 := by
    simp only [acc4, G0Acc.push, List.length_append, List.length_singleton, hlen3]
  have hpj4 : acc4.HasLine pj (.imp A B) :=
    acc3.hasLine_push_old _ _ (acc2.hasLine_push_old _ _
      (acc1.hasLine_push_old _ _ (acc.hasLine_push_old _ _ hpj)))
  have h3_4 : (acc4.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 3) ([], []) = (.imp A B :: Γ, [B]) := by
    simpa only [hlen3] using acc3.getD_push_self ln3 hv3
  let ln4 : GDAGLine := ⟨Γ, [B, .imp A B], .weakenR pj B⟩
  have hv4 : ln4.isValid (some 0) (acc4.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [ln4, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons, allSigOrPi0_nil,
      isSigOrPi_zero, hImp, hB, List.length_map, hpj4.1, hpj4.2, decide_true, Bool.and_self]
  let acc5 := acc4.push ln4 hv4
  have hlen5 : acc5.lines.length = k0 + 5 := by
    simp only [acc5, G0Acc.push, List.length_append, List.length_singleton, hlen4]
  have h3_5 : (acc5.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 3) ([], []) = (.imp A B :: Γ, [B]) := by
    rw [acc4.getD_push_old ln4 hv4 (by rw [hlen4]; omega), h3_4]
  have h4_5 : (acc5.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 4) ([], []) = (Γ, [B, .imp A B]) := by
    simpa only [hlen4] using acc4.getD_push_self ln4 hv4
  let ln5 : GDAGLine := ⟨Γ, [.imp A B, B], .exchangeR (k0 + 4) [] [] B (.imp A B)⟩
  have hv5 : ln5.isValid (some 0) (acc5.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk4 : k0 + 4 < acc5.lines.length := by rw [hlen5]; omega
    simp only [ln5, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons, allSigOrPi0_nil,
      isSigOrPi_zero, hImp, hB, List.length_map, hk4, h4_5, List.nil_append, decide_true, Bool.and_self]
  let acc6 := acc5.push ln5 hv5
  have hlen6 : acc6.lines.length = k0 + 6 := by
    simp only [acc6, G0Acc.push, List.length_append, List.length_singleton, hlen5]
  have h3_6 : (acc6.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 3) ([], []) = (.imp A B :: Γ, [B]) := by
    rw [acc5.getD_push_old ln5 hv5 (by rw [hlen5]; omega), h3_5]
  have h5_6 : (acc6.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 5) ([], []) = (Γ, [.imp A B, B]) := by
    simpa only [hlen5] using acc5.getD_push_self ln5 hv5
  let ln6 : GDAGLine := ⟨Γ, [B], .cut (k0 + 5) (k0 + 3) (.imp A B)⟩
  have hv6 : ln6.isValid (some 0) (acc6.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk3 : k0 + 3 < acc6.lines.length := by rw [hlen6]; omega
    have hk5 : k0 + 5 < acc6.lines.length := by rw [hlen6]; omega
    simp only [ln6, GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, hΓ, allSigOrPi_cons,
      allSigOrPi0_nil, isSigOrPi_zero, isSigmaQ_zero, hImp, hB, List.length_map, hk3, hk5,
      h3_6, h5_6, decide_true, Bool.and_self]
  let acc7 := acc6.push ln6 hv6
  refine ⟨acc7, ?_, ?_, ?_⟩
  · simp only [acc7, G0Acc.push, List.length_append, List.length_singleton, hlen6, k0]
  · have hself := acc6.hasLine_push_self ln6 hv6 rfl rfl
    rwa [hlen6] at hself
  · intro k ψ hk
    exact acc6.hasLine_push_old _ _ (acc5.hasLine_push_old _ _ (acc4.hasLine_push_old _ _
      (acc3.hasLine_push_old _ _ (acc2.hasLine_push_old _ _ (acc1.hasLine_push_old _ _
        (acc.hasLine_push_old _ _ hk))))))

private def g0SimEF0Steps {n : Nat} (hyps : List (FregeFormula n)) :
    ∀ (ss : List (EFStep n 0)) (prev : List (FregeFormula (n + 0)))
      (acc : G0Acc (hyps.map fregeToQForm)) (pos : List Nat),
      efStepsValid hyps ([] : List (FregeFormula (n + 0))) prev ss = true →
      pos.length = prev.length →
      (∀ k < prev.length, acc.HasLine (pos.getD k 0) (fregeToQForm (prev.getD k .falsum))) →
      { r : G0Acc (hyps.map fregeToQForm) × List Nat //
        r.1.lines.length ≤ acc.lines.length + 13 * ss.length ∧
        r.2.length = (efRun ([] : List (FregeFormula (n + 0))) prev ss).length ∧
        (∀ k < (efRun ([] : List (FregeFormula (n + 0))) prev ss).length,
          r.1.HasLine (r.2.getD k 0)
            (fregeToQForm ((efRun ([] : List (FregeFormula (n + 0))) prev ss).getD k .falsum))) ∧
        (ss ≠ [] → r.2.getD (r.2.length - 1) 0 = r.1.lines.length - 1) }
  | [], prev, acc, pos, _, hplen, hinv =>
      ⟨(acc, pos), by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _,
        hplen, hinv, fun h => False.elim (h rfl)⟩
  | s :: rest, prev, acc, pos, hval, hplen, hinv => by
      have hΓ : allSigOrPi 0 (hyps.map fregeToQForm) = true := allSigOrPi_zero_map_frege hyps
      simp only [efStepsValid, Bool.and_eq_true] at hval
      let appendAx := fun {F : FregeFormula (n + 0)} (d : GStarProof 0 (hyps.map fregeToQForm) [fregeToQForm F])
          (hcnt : gStarStepCount d ≤ 13) =>
        let hsp := acc.appendGStar_spec hΓ (isQFree_fregeToQForm F) d
        let hpos : 1 ≤ gStarStepCount d := gStarStepCount_pos d
        (⟨acc.appendGStar hΓ (isQFree_fregeToQForm F) d,
          by rw [hsp.1]; omega, by rw [hsp.1]; omega,
          by rw [hsp.1]; exact hsp.2.1, hsp.2.2⟩ :
          { r : G0Acc (hyps.map fregeToQForm) //
            r.lines.length ≤ acc.lines.length + 13 ∧ 0 < r.lines.length ∧
            r.HasLine (r.lines.length - 1) (fregeToQForm F) ∧
            ∀ k ψ, acc.HasLine k ψ → r.HasLine k ψ })
      have hstep : { r : G0Acc (hyps.map fregeToQForm) //
          r.lines.length ≤ acc.lines.length + 13 ∧
          0 < r.lines.length ∧
          r.HasLine (r.lines.length - 1) (fregeToQForm (s.formula [] prev)) ∧
          ∀ k ψ, acc.HasLine k ψ → r.HasLine k ψ } := by
        cases hs : s with
        | hyp φ =>
            have hmem : φ ∈ hyps := of_decide_eq_true (by simpa only [hs, EFStep.isValid] using hval.1)
            let qφ := fregeToQForm φ
            let ln : GDAGLine := ⟨hyps.map fregeToQForm, [qφ], .ax qφ⟩
            have hmemQ : qφ ∈ hyps.map fregeToQForm := List.mem_map.mpr ⟨φ, hmem, rfl⟩
            have hv : ln.isValid (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs))) = true := by
              simp only [ln, qφ, GDAGLine.isValid, lineFormulasAllowed, hΓ, allSigOrPi_cons,
                allSigOrPi0_nil, isSigOrPi_zero, isQFree_fregeToQForm, hmemQ, List.mem_cons_self,
                decide_true, Bool.and_self]
            refine ⟨acc.push ln hv, ?_, ?_, ?_, fun _ _ hk => acc.hasLine_push_old ln hv hk⟩
            · simp only [G0Acc.push, List.length_append, List.length_singleton]; omega
            · simp only [G0Acc.push, List.length_append, List.length_singleton]; omega
            · have hs1 := acc.hasLine_push_self ln hv rfl rfl
              have hlen : (acc.push ln hv).lines.length - 1 = acc.lines.length := by
                simp only [G0Acc.push, List.length_append, List.length_singleton, Nat.add_sub_cancel]
              rw [hlen]
              simpa only [EFStep.formula, liftFormula_zero_self, qφ] using hs1
        | extFwd i | extBwd i =>
            have hbad := hval.1; rw [hs] at hbad; simp only [EFStep.isValid] at hbad
            have : i < 0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hbad).1
            exact False.elim (Nat.not_lt_zero _ this)
        | axK φ ψ =>
            exact appendAx (F := .imp φ (.imp ψ φ))
              (gStarAxK (i := 0) (hyps.map fregeToQForm) [] (fregeToQForm φ) (fregeToQForm ψ))
              (by simp only [gStarAxK, gStarStepCount]; omega)
        | axS φ ψ χ =>
            exact appendAx (F := .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
              (gStarAxS (i := 0) (hyps.map fregeToQForm) []
                (fregeToQForm φ) (fregeToQForm ψ) (fregeToQForm χ))
              (by simp only [gStarAxS, gStarStepCount]; omega)
        | axDN φ =>
            exact appendAx (F := .imp φ.neg.neg φ)
              (gStarAxDN (i := 0) (hyps.map fregeToQForm) [] (fregeToQForm φ))
              (by simp only [gStarAxDN, gStarStepCount]; omega)
        | mp i j =>
            have hv := hval.1; rw [hs] at hv; dsimp only [EFStep.isValid] at hv
            cases hj : prev.getD j .falsum with
            | var _ | falsum => rw [hj] at hv; simp only [Bool.and_false] at hv; exact Bool.noConfusion hv
            | imp A B =>
                rw [hj] at hv
                simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hv
                have hi := hinv i hv.1; rw [hv.2.2] at hi
                have hj' := hinv j hv.2.1; rw [hj] at hj'
                have hmp := acc.pushMP hΓ (isQFree_fregeToQForm A) (isQFree_fregeToQForm B)
                  (pos.getD i 0) (pos.getD j 0) hi hj'
                refine ⟨hmp.1, by rw [hmp.2.1]; omega, by rw [hmp.2.1]; omega, ?_, hmp.2.2.2⟩
                have hlen : hmp.1.lines.length - 1 = acc.lines.length + 6 := by rw [hmp.2.1]; omega
                rw [hlen]
                simpa only [EFStep.formula, hj] using hmp.2.2.1
      let acc1 := hstep.1
      let idx1 := acc1.lines.length - 1
      let prev1 := prev ++ [s.formula [] prev]
      let pos1 := pos ++ [idx1]
      have hplen1 : pos1.length = prev1.length := by
        simp only [pos1, prev1, List.length_append, List.length_singleton, hplen]
      have hinv1 : ∀ k < prev1.length,
          acc1.HasLine (pos1.getD k 0) (fregeToQForm (prev1.getD k .falsum)) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · have hltP : k < pos.length := by omega
          simp only [pos1, prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hltP]
          exact hstep.2.2.2.2 _ _ (by simpa only [List.getD_eq_getElem?_getD] using hinv k hlt)
        · have heq : k = prev.length := by omega
          subst heq
          have hleP : pos.length ≤ prev.length := by omega
          simp only [pos1, prev1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right hleP, hplen, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, idx1]
          exact hstep.2.2.2.1
      match rest, hval.2 with
      | [], _ =>
          refine ⟨(acc1, pos1), ?_, hplen1, hinv1, ?_⟩
          · have := hstep.2.1; simp only [List.length_singleton]; omega
          · intro _
            have hleP : pos.length ≤ pos.length := Nat.le_refl _
            simp only [pos1, List.length_append, List.length_singleton, Nat.add_sub_cancel,
              List.getD_eq_getElem?_getD, List.getElem?_append_right hleP, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, idx1]
      | r :: rs, hv2 =>
          have hrec := g0SimEF0Steps hyps (r :: rs) prev1 acc1 pos1 hv2 hplen1 hinv1
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1, fun _ => hrec.2.2.2.2 (List.cons_ne_nil _ _)⟩
          have h1 := hrec.2.1; have h2 := hstep.2.1
          dsimp only [acc1] at h1; simp only [List.length_cons] at h1 ⊢; omega

/-- **Direction 1a (`g0_p_simulates_ef0`, `[propext, Quot.sound]`):** every extension-free
`EFDeriv hyps goal` compiles into a `G_0` (`GDAGProof 0`) derivation with at most `13 * d.size` lines. -/
def g0OfEF0 {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (d : EFDeriv hyps goal) (hd0 : d.extCount = 0) :
    GDAGProof 0 (hyps.map fregeToQForm) [fregeToQForm goal] := by
  rcases d with ⟨extCount, extDefs, extLen, extValid, steps, valid, nonempty, last_eq⟩
  dsimp only at hd0; subst hd0
  have hnil : extDefs = [] := List.eq_nil_of_length_eq_zero extLen; subst hnil
  have hres := g0SimEF0Steps hyps steps [] ⟨[], rfl⟩ [] valid rfl
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  have hrunLen : (efRun ([] : List (FregeFormula (n + 0))) [] steps).length = steps.length := by
    have h := efRun_length ([] : List (FregeFormula (n + 0))) [] steps
    simpa only [List.length_nil, Nat.zero_add] using h
  have hpos : 0 < steps.length := List.length_pos_of_ne_nil nonempty
  have hlast := hres.2.2.2.1 (steps.length - 1) (by rw [hrunLen]; omega)
  have hidx := hres.2.2.2.2 nonempty
  have hlen2 : hres.1.2.length = steps.length := hres.2.2.1.trans hrunLen
  rw [hlen2] at hidx
  rw [hidx, last_eq, liftFormula_zero_self] at hlast
  exact
    { lines := hres.1.1.lines
      valid := hres.1.1.valid
      nonempty := by
        intro hEmpty; have := hlast.1; rw [hEmpty] at this; exact Nat.not_lt_zero _ this
      last_eq := by
        have hlt := hlast.1
        have hget := hlast.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
          Option.map_some, Option.getD_some] at hget
        have h1 : hres.1.1.lines.getD (hres.1.1.lines.length - 1) ⟨[], [], .botL⟩ =
            hres.1.1.lines[hres.1.1.lines.length - 1] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [h1]
        exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩ }

/-- Linear step-count bound for `g0OfEF0` (`gDagStepCount ≤ 13 * d.size`). -/
theorem g0_p_simulates_ef0 {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (d : EFDeriv hyps goal) (hd0 : d.extCount = 0) :
    gDagStepCount (g0OfEF0 d hd0) ≤ 13 * d.size := by
  rcases d with ⟨extCount, extDefs, extLen, extValid, steps, valid, nonempty, last_eq⟩
  dsimp only at hd0; subst hd0
  have hnil : extDefs = [] := List.eq_nil_of_length_eq_zero extLen; subst hnil
  dsimp only [gDagStepCount, g0OfEF0, EFDeriv.size]
  have hres := (g0SimEF0Steps hyps steps [] ⟨[], rfl⟩ [] valid rfl
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))).2.1
  simp only [List.length_nil, Nat.zero_add] at hres ⊢
  exact hres

private def fregeStepToEF0 {n : Nat} : FregeStep n → EFStep n 0
  | .hyp c => .hyp (clauseToFrege c)
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j

private theorem fregeStepsToEF0_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (FregeStep n)) (prev : List (FregeFormula n)),
      fregeStepsValid cnf prev ss = true →
      efStepsValid (cnf.map clauseToFrege) ([] : List (FregeFormula (n + 0))) prev
        (ss.map fregeStepToEF0) = true ∧
      efRun ([] : List (FregeFormula (n + 0))) prev (ss.map fregeStepToEF0) = fregeRun prev ss
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: rest, prev, hv => by
      simp only [fregeStepsValid, Bool.and_eq_true] at hv
      have hsf : (fregeStepToEF0 s).formula ([] : List (FregeFormula (n + 0))) prev = s.formula prev := by
        cases s with
        | hyp c => exact liftFormula_zero_self (clauseToFrege c)
        | axK _ _ | axS _ _ _ | axDN _ => rfl
        | mp i j =>
            simp only [fregeStepToEF0, EFStep.formula, FregeStep.formula]
            cases prev.getD j .falsum <;> rfl
      have hsv : (fregeStepToEF0 s).isValid (cnf.map clauseToFrege)
          ([] : List (FregeFormula (n + 0))) prev = true := by
        cases s with
        | hyp c =>
            have hc : c ∈ cnf := of_decide_eq_true hv.1
            exact decide_eq_true (List.mem_map.mpr ⟨c, hc, rfl⟩)
        | axK _ _ | axS _ _ _ | axDN _ => rfl
        | mp i j =>
            have h1 := hv.1
            simp only [FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h1
            simp only [fregeStepToEF0, EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨h1.1, ?_⟩
            cases hj : prev.getD j .falsum with
            | var _ | falsum => rw [hj] at h1; exact Bool.noConfusion h1.2
            | imp A B =>
                rw [hj] at h1; simp only [decide_eq_true_eq] at h1 ⊢; exact h1.2
      have ih := fregeStepsToEF0_spec cnf rest (prev ++ [s.formula prev]) hv.2
      simp only [List.map_cons, efStepsValid, efRun, fregeRun, hsv, hsf, Bool.true_and]
      exact ih

/-- Direct 1-to-1 embedding of Hilbert `FregeProof cnf` into extension-free `EFDeriv`. -/
def fregeProofToEF0 {n : Nat} {cnf : CNF n} (π : FregeProof cnf) :
    EFDeriv (cnf.map clauseToFrege) .falsum where
  extCount := 0
  extDefs := []
  extLen := rfl
  extValid := rfl
  steps := π.steps.map fregeStepToEF0
  valid := (fregeStepsToEF0_spec cnf π.steps [] π.valid).1
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    rw [(fregeStepsToEF0_spec cnf π.steps [] π.valid).2, List.length_map]
    exact π.last_falsum

private theorem fregeProofToEF0_ext0 {n : Nat} {cnf : CNF n} (π : FregeProof cnf) :
    (fregeProofToEF0 π).extCount = 0 := rfl

private theorem map_clause_fregeToQForm {n : Nat} (cnf : CNF n) :
    (cnf.map clauseToFrege).map fregeToQForm =
      cnf.map (fun c => fregeToQForm (clauseToFrege c)) :=
  List.map_map

private def castG0Bot {n : Nat} {l₁ l₂ : List QForm} (h : l₁ = l₂)
    (p : GDAGProof 0 l₁ [fregeToQForm (FregeFormula.falsum : FregeFormula n)]) :
    GDAGProof 0 l₂ [.bot] :=
  h ▸ p

private theorem gDagStepCount_castG0Bot {n : Nat} {l₁ l₂ : List QForm} (h : l₁ = l₂)
    (p : GDAGProof 0 l₁ [fregeToQForm (FregeFormula.falsum : FregeFormula n)]) :
    gDagStepCount (castG0Bot h p) = gDagStepCount p := by
  cases h; rfl

/-- **Direction 1b (`g0_p_simulates_frege`, `[propext, Quot.sound]`):** every Hilbert
`FregeProof cnf` compiles into a `G_0` (`GDAGProof 0`) refutation with `gDagStepCount ≤ 13 * π.size + 2`. -/
def g0OfFregeProof {n : Nat} {cnf : CNF n} (π : FregeProof cnf) :
    GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [] := by
  have hΓ : allSigOrPi 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) = true := by
    have h := allSigOrPi_zero_map_frege (cnf.map clauseToFrege)
    rwa [List.map_map] at h
  let dBot : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [.bot] :=
    castG0Bot (map_clause_fregeToQForm cnf) (g0OfEF0 (fregeProofToEF0 π) (fregeProofToEF0_ext0 π))
  let p1 : GDAGProof 0 (.bot :: cnf.map (fun c => fregeToQForm (clauseToFrege c))) [] :=
    ⟨[⟨.bot :: cnf.map (fun c => fregeToQForm (clauseToFrege c)), [], .botL⟩],
      by simp only [gDagLinesValid, GDAGLine.isValid, lineFormulasAllowed, allSigOrPi_cons,
          allSigOrPi0_nil, isSigOrPi_zero, IsQFree, noQuant, lcQ, hΓ, List.mem_cons_self,
          decide_true, Bool.and_self],
      List.cons_ne_nil _ _, ⟨rfl, rfl⟩⟩
  refine gDagAppendBinary _ [] hΓ allSigOrPi0_nil dBot p1 (.cut · · .bot) ?_
  intro i1 i2 hi1 hi2 hs1 hs2
  simp only [GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, hΓ, allSigOrPi0_nil,
    isSigmaQ_zero, IsQFree, noQuant, lcQ, List.length_append, List.length_map,
    hs1, hs2, decide_true, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega⟩

/-- Exact linear step-count bound for `g0OfFregeProof` (`gDagStepCount ≤ 13 * π.size + 2`). -/
theorem g0_p_simulates_frege {n : Nat} {cnf : CNF n} (π : FregeProof cnf) :
    gDagStepCount (g0OfFregeProof π) ≤ 13 * π.size + 2 := by
  unfold g0OfFregeProof
  rw [gDagAppendBinary_size.2, gDagStepCount_castG0Bot]
  have h1 : gDagStepCount (g0OfEF0 (fregeProofToEF0 π) (fregeProofToEF0_ext0 π)) ≤
      13 * (fregeProofToEF0 π).size :=
    g0_p_simulates_ef0 (fregeProofToEF0 π) (fregeProofToEF0_ext0 π)
  have hsz : (fregeProofToEF0 π).size = π.size := by
    simp only [fregeProofToEF0, EFDeriv.size, FregeProof.size, List.length_map, Nat.zero_add]
  change gDagStepCount (g0OfEF0 (fregeProofToEF0 π) (fregeProofToEF0_ext0 π)) + 1 + 1 ≤ _
  omega

/-! ### Reusable `ClosedFregeSchema` Library and Direction 2 (`G_0 ≤_p Frege`) -/

private theorem efDeriv_weaken_extCount {n : Nat} {h₁ h₂ : List (FregeFormula n)} {φ : FregeFormula n}
    (hsub : ∀ x ∈ h₁, x ∈ h₂) (π : EFDeriv h₁ φ) :
    (efDeriv_weaken hsub π).extCount = π.extCount := rfl

private theorem efDeriv_weaken_steps {n : Nat} {h₁ h₂ : List (FregeFormula n)} {φ : FregeFormula n}
    (hsub : ∀ x ∈ h₁, x ∈ h₂) (π : EFDeriv h₁ φ) :
    (efDeriv_weaken hsub π).steps.length = π.steps.length := rfl

private theorem ef_deduction_extCount {n : Nat} {φ : FregeFormula n} {hyps : List (FregeFormula n)}
    {goal : FregeFormula n} (π : EFDeriv (φ :: hyps) goal) :
    (ef_deduction π).extCount = π.extCount := rfl

private theorem efDeriv_mp_extCount {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n}
    (d₁ : EFDeriv hyps φ) (d₂ : EFDeriv hyps (.imp φ ψ)) :
    (efDeriv_mp d₁ d₂).extCount = d₁.extCount + d₂.extCount := rfl

private theorem ef_deduction_steps_le {n : Nat} {φ : FregeFormula n} {hyps : List (FregeFormula n)}
    {goal : FregeFormula n} (π : EFDeriv (φ :: hyps) goal) :
    (ef_deduction π).steps.length ≤ 5 * π.steps.length := by
  have h := ef_deduction_size π
  simp only [EFDeriv.size] at h
  have hext : (ef_deduction π).extCount = π.extCount := rfl
  omega

private theorem efDeriv_mp_steps {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n}
    (d₁ : EFDeriv hyps φ) (d₂ : EFDeriv hyps (.imp φ ψ)) :
    (efDeriv_mp d₁ d₂).steps.length = d₁.steps.length + d₂.steps.length + 1 := by
  have h := efDeriv_mp_size d₁ d₂
  simp only [EFDeriv.size] at h
  have hext : (efDeriv_mp d₁ d₂).extCount = d₁.extCount + d₂.extCount := rfl
  omega

private theorem efDeriv_syllogism_steps_le {n : Nat} {hyps : List (FregeFormula n)}
    {φ ψ χ : FregeFormula n}
    (d₁ : EFDeriv hyps (.imp φ ψ)) (d₂ : EFDeriv hyps (.imp ψ χ)) :
    (efDeriv_syllogism d₁ d₂).steps.length ≤ 5 * (d₁.steps.length + d₂.steps.length + 3) := by
  dsimp only [efDeriv_syllogism]
  have h1 := ef_deduction_steps_le (efDeriv_mp (efDeriv_mp (efDeriv_hyp (φ :: hyps) φ List.mem_cons_self)
    (efDeriv_weaken (fun _ hx => List.mem_cons_of_mem _ hx) d₁))
    (efDeriv_weaken (fun _ hx => List.mem_cons_of_mem _ hx) d₂))
  rw [efDeriv_mp_steps, efDeriv_mp_steps] at h1
  have ha : (efDeriv_hyp (φ :: hyps) φ List.mem_cons_self).steps.length = 1 := rfl
  have hb : (efDeriv_weaken (hyps₁ := hyps) (hyps₂ := φ :: hyps)
    (fun _ hx => List.mem_cons_of_mem _ hx) d₁).steps.length = d₁.steps.length := rfl
  have hc : (efDeriv_weaken (hyps₁ := hyps) (hyps₂ := φ :: hyps)
    (fun _ hx => List.mem_cons_of_mem _ hx) d₂).steps.length = d₂.steps.length := rfl
  omega

private def ef0CaseSplit {n : Nat} (hyps : List (FregeFormula n)) (p q : FregeFormula n) :
    { d : EFDeriv hyps (.imp (.imp p q) (.imp (.imp p.neg q) q)) //
      d.extCount = 0 ∧ d.steps.length ≤ 4000 } :=
  let hyps3 : List (FregeFormula n) := [p, q.neg, p.neg.imp q, p.imp q]
  let hp := efDeriv_hyp hyps3 p List.mem_cons_self
  let hnq := efDeriv_hyp hyps3 q.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hpq := efDeriv_hyp hyps3 (p.imp q)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let mp1 := efDeriv_mp hp hpq
  let mp2 := efDeriv_mp mp1 hnq
  let hnp := ef_deduction mp2
  let hnpq := efDeriv_hyp [q.neg, p.neg.imp q, p.imp q] (p.neg.imp q)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  let hnq2 := efDeriv_hyp [q.neg, p.neg.imp q, p.imp q] q.neg List.mem_cons_self
  let mp3 := efDeriv_mp hnp hnpq
  let mp4 := efDeriv_mp mp3 hnq2
  let hdn := ef_deduction mp4
  let hax := efDeriv_axDN [p.neg.imp q, p.imp q] q
  let mp5 := efDeriv_mp hdn hax
  let d1 := ef_deduction mp5
  let d2 := ef_deduction d1
  ⟨efDeriv_weaken (fun _ h => False.elim (List.not_mem_nil h)) d2,
    by
      rw [efDeriv_weaken_extCount]
      have e1 : mp1.extCount = 0 := efDeriv_mp_extCount hp hpq
      have e2 : mp2.extCount = 0 := by rw [efDeriv_mp_extCount mp1 hnq, e1]; rfl
      have e3 : hnp.extCount = 0 := by rw [ef_deduction_extCount mp2, e2]
      have e4 : mp3.extCount = 0 := by rw [efDeriv_mp_extCount hnp hnpq, e3]; rfl
      have e5 : mp4.extCount = 0 := by rw [efDeriv_mp_extCount mp3 hnq2, e4]; rfl
      have e6 : hdn.extCount = 0 := by rw [ef_deduction_extCount mp4, e5]
      have e7 : mp5.extCount = 0 := by rw [efDeriv_mp_extCount hdn hax, e6]; rfl
      have e8 : d1.extCount = 0 := by rw [ef_deduction_extCount mp5, e7]
      rw [ef_deduction_extCount d1, e8],
    by
      rw [efDeriv_weaken_steps]
      have a1 : hp.steps.length = 1 := rfl; have a2 : hpq.steps.length = 1 := rfl
      have a3 : hnq.steps.length = 1 := rfl; have a4 : hnpq.steps.length = 1 := rfl
      have a5 : hnq2.steps.length = 1 := rfl; have a6 : hax.steps.length = 1 := rfl
      have m1 : mp1.steps.length = hp.steps.length + hpq.steps.length + 1 := efDeriv_mp_steps hp hpq
      have m2 : mp2.steps.length = mp1.steps.length + hnq.steps.length + 1 := efDeriv_mp_steps mp1 hnq
      have s1 : hnp.steps.length ≤ 5 * mp2.steps.length := ef_deduction_steps_le mp2
      have m3 : mp3.steps.length = hnp.steps.length + hnpq.steps.length + 1 := efDeriv_mp_steps hnp hnpq
      have m4 : mp4.steps.length = mp3.steps.length + hnq2.steps.length + 1 := efDeriv_mp_steps mp3 hnq2
      have s2 : hdn.steps.length ≤ 5 * mp4.steps.length := ef_deduction_steps_le mp4
      have m5 : mp5.steps.length = hdn.steps.length + hax.steps.length + 1 := efDeriv_mp_steps hdn hax
      have s3 : d1.steps.length ≤ 5 * mp5.steps.length := ef_deduction_steps_le mp5
      have s4 : d2.steps.length ≤ 5 * d1.steps.length := ef_deduction_steps_le d1
      omega⟩

private def ttAssignHyps (n : Nat) : Nat → Assignment n → List (FregeFormula n)
  | 0, _ => []
  | k + 1, a =>
      if h : k < n then
        (if a ⟨k, h⟩ then FregeFormula.var ⟨k, h⟩ else (FregeFormula.var ⟨k, h⟩).neg) :: ttAssignHyps n k a
      else ttAssignHyps n k a

private theorem mem_ttAssignHyps {n : Nat} :
    ∀ (k : Nat) (a : Assignment n) (v : Fin n), v.val < k →
      (if a v then FregeFormula.var v else (FregeFormula.var v).neg) ∈ ttAssignHyps n k a
  | 0, _, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | k + 1, a, v, hv => by
      dsimp only [ttAssignHyps]
      by_cases hlt : k < n
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : v.val = k
        · have hfin : (⟨k, hlt⟩ : Fin n) = v := Fin.ext heq.symm
          rw [hfin]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_ttAssignHyps k a v (by omega))
      · simp only [hlt, ↓reduceDIte]; exact mem_ttAssignHyps k a v (by omega)

private theorem ttAssignHyps_setBit {n : Nat} (k : Nat) (a : Assignment n) (b : Bool) :
    ∀ m ≤ k, ttAssignHyps n m (fun v => if v.val = k then b else a v) = ttAssignHyps n m a
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [ttAssignHyps]
      by_cases hmn : m < n
      · have hne : m ≠ k := by omega
        simp only [hmn, ↓reduceDIte, Fin.val_mk, hne, ↓reduceIte, ttAssignHyps_setBit k a b m (by omega)]
      · simp only [hmn, ↓reduceDIte, ttAssignHyps_setBit k a b m (by omega)]

private def ef0EvalAssign {n : Nat} (a : Assignment n) : (φ : FregeFormula n) →
    { d : EFDeriv (ttAssignHyps n n a) (if φ.eval a then φ else φ.neg) //
      d.extCount = 0 ∧ d.steps.length ≤ 8 ^ fregeFormulaSize φ }
  | .var v =>
      ⟨efDeriv_hyp (ttAssignHyps n n a)
        (if (FregeFormula.var v).eval a then FregeFormula.var v else (FregeFormula.var v).neg)
        (mem_ttAssignHyps n a v v.isLt), rfl, by change 1 ≤ 8; omega⟩
  | .falsum => ⟨efDeriv_id (ttAssignHyps n n a) .falsum, rfl, by change 5 ≤ 8; omega⟩
  | .imp α β =>
      let ihα := ef0EvalAssign a α
      let ihβ := ef0EvalAssign a β
      have hpa : 8 ≤ 8 ^ fregeFormulaSize α := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < 8) (fregeFormulaSize_pos α)
      have hpb : 8 ≤ 8 ^ fregeFormulaSize β := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < 8) (fregeFormulaSize_pos β)
      have hpow : 8 ^ fregeFormulaSize (.imp α β) =
          8 ^ fregeFormulaSize α * 8 ^ fregeFormulaSize β * 8 := by
        simp only [fregeFormulaSize, Nat.pow_succ, Nat.pow_add]
      have hga : 8 * 8 ^ fregeFormulaSize α ≤ 8 ^ fregeFormulaSize α * 8 ^ fregeFormulaSize β := by
        rw [Nat.mul_comm 8]; exact Nat.mul_le_mul_left _ hpb
      have hgb : 8 * 8 ^ fregeFormulaSize β ≤ 8 ^ fregeFormulaSize α * 8 ^ fregeFormulaSize β :=
        Nat.mul_le_mul_right _ hpa
      match hα : α.eval a, hβ : β.eval a with
      | false, _ =>
          have ihα' : { d : EFDeriv (ttAssignHyps n n a) α.neg //
              d.extCount = 0 ∧ d.steps.length ≤ 8 ^ fregeFormulaSize α } := by
            rw [hα] at ihα; exact ihα
          let d := efDeriv_syllogism ihα'.1 (efDeriv_exFalso (ttAssignHyps n n a) β)
          have h0 : d.extCount = 0 := by
            change (0 + ihα'.1.extCount) + 0 = 0; rw [ihα'.2.1]
          have hlen : d.steps.length ≤ 8 ^ fregeFormulaSize (.imp α β) := by
            dsimp only [d]
            have h1 := efDeriv_syllogism_steps_le ihα'.1 (efDeriv_exFalso (ttAssignHyps n n a) β)
            have hex : (efDeriv_exFalso (ttAssignHyps n n a) β).steps.length = 7 := rfl
            have := ihα'.2.2; omega
          have hgoal : (if (FregeFormula.imp α β).eval a then α.imp β else (α.imp β).neg) = α.imp β := by
            simp only [FregeFormula.eval, hα, Bool.not_false, Bool.true_or, ↓reduceIte]
          hgoal.symm ▸ ⟨d, h0, hlen⟩
      | true, true =>
          have ihβ' : { d : EFDeriv (ttAssignHyps n n a) β //
              d.extCount = 0 ∧ d.steps.length ≤ 8 ^ fregeFormulaSize β } := by
            rw [hβ] at ihβ; exact ihβ
          let d := efDeriv_mp ihβ'.1 (efDeriv_axK (ttAssignHyps n n a) β α)
          have h0 : d.extCount = 0 := by change ihβ'.1.extCount + 0 = 0; rw [ihβ'.2.1]
          have hlen : d.steps.length ≤ 8 ^ fregeFormulaSize (.imp α β) := by
            dsimp only [d]
            have h1 := efDeriv_mp_steps ihβ'.1 (efDeriv_axK (ttAssignHyps n n a) β α)
            have hax : (efDeriv_axK (ttAssignHyps n n a) β α).steps.length = 1 := rfl
            have := ihβ'.2.2; omega
          have hgoal : (if (FregeFormula.imp α β).eval a then α.imp β else (α.imp β).neg) = α.imp β := by
            simp only [FregeFormula.eval, hα, hβ, Bool.or_true, ↓reduceIte]
          hgoal.symm ▸ ⟨d, h0, hlen⟩
      | true, false =>
          have ihα' : { d : EFDeriv (ttAssignHyps n n a) α //
              d.extCount = 0 ∧ d.steps.length ≤ 8 ^ fregeFormulaSize α } := by
            rw [hα] at ihα; exact ihα
          have ihβ' : { d : EFDeriv (ttAssignHyps n n a) β.neg //
              d.extCount = 0 ∧ d.steps.length ≤ 8 ^ fregeFormulaSize β } := by
            rw [hβ] at ihβ; exact ihβ
          let hyps' := (α.imp β) :: ttAssignHyps n n a
          let himp := efDeriv_hyp hyps' (α.imp β) List.mem_cons_self
          let hαw := efDeriv_weaken (hyps₁ := ttAssignHyps n n a) (hyps₂ := hyps')
            (fun _ h => List.mem_cons_of_mem _ h) ihα'.1
          let hβw := efDeriv_weaken (hyps₁ := ttAssignHyps n n a) (hyps₂ := hyps')
            (fun _ h => List.mem_cons_of_mem _ h) ihβ'.1
          let d := ef_deduction (efDeriv_mp (efDeriv_mp hαw himp) hβw)
          have h0 : d.extCount = 0 := by
            change ihα'.1.extCount + 0 + ihβ'.1.extCount = 0; rw [ihα'.2.1, ihβ'.2.1]
          have hlen : d.steps.length ≤ 8 ^ fregeFormulaSize (.imp α β) := by
            dsimp only [d]
            have h1 := ef_deduction_steps_le (efDeriv_mp (efDeriv_mp hαw himp) hβw)
            have m1 := efDeriv_mp_steps (efDeriv_mp hαw himp) hβw
            have m2 := efDeriv_mp_steps hαw himp
            have ha : hαw.steps.length = ihα'.1.steps.length := rfl
            have hb : hβw.steps.length = ihβ'.1.steps.length := rfl
            have hc : himp.steps.length = 1 := rfl
            have := ihα'.2.2; have := ihβ'.2.2; omega
          have hgoal : (if (FregeFormula.imp α β).eval a then α.imp β else (α.imp β).neg) = (α.imp β).neg := by
            simp only [FregeFormula.eval, hα, hβ, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          hgoal.symm ▸ ⟨d, h0, hlen⟩

private def ef0ElimVars {n : Nat} (φ : FregeFormula n) :
    ∀ (k : Nat), k ≤ n → (B : Nat) →
      (∀ a : Assignment n, { d : EFDeriv (ttAssignHyps n k a) φ // d.extCount = 0 ∧ d.steps.length ≤ B }) →
      { d : EFDeriv [] φ // d.extCount = 0 ∧ d.steps.length ≤ 11 ^ k * (B + 5000) }
  | 0, _, B, h =>
      let r := h (fun _ => false)
      ⟨r.1, r.2.1, by have := r.2.2; simp only [Nat.pow_zero, Nat.one_mul]; omega⟩
  | k + 1, hk, B, h =>
      let recRes := ef0ElimVars φ k (by omega) (10 * B + 4002) (fun a =>
        let aT : Assignment n := fun v => if v.val = k then true else a v
        let aF : Assignment n := fun v => if v.val = k then false else a v
        have hT0 : ttAssignHyps n (k + 1) aT = FregeFormula.var ⟨k, by omega⟩ :: ttAssignHyps n k a := by
          simp only [ttAssignHyps, show k < n by omega, ↓reduceDIte, aT, Fin.val_mk, ↓reduceIte,
            ttAssignHyps_setBit k a true k (Nat.le_refl k)]
        have hF0 : ttAssignHyps n (k + 1) aF = (FregeFormula.var ⟨k, by omega⟩).neg :: ttAssignHyps n k a := by
          simp only [ttAssignHyps, show k < n by omega, ↓reduceDIte, aF, Fin.val_mk, ↓reduceIte,
            Bool.false_eq_true, ttAssignHyps_setBit k a false k (Nat.le_refl k)]
        let rT : { d : EFDeriv (FregeFormula.var ⟨k, by omega⟩ :: ttAssignHyps n k a) φ //
            d.extCount = 0 ∧ d.steps.length ≤ B } := hT0 ▸ h aT
        let rF : { d : EFDeriv ((FregeFormula.var ⟨k, by omega⟩).neg :: ttAssignHyps n k a) φ //
            d.extCount = 0 ∧ d.steps.length ≤ B } := hF0 ▸ h aF
        let dT := ef_deduction rT.1
        let dF := ef_deduction rF.1
        let cs := ef0CaseSplit (ttAssignHyps n k a) (FregeFormula.var ⟨k, by omega⟩) φ
        ⟨efDeriv_mp dF (efDeriv_mp dT cs.1),
          by change rF.1.extCount + (rT.1.extCount + cs.1.extCount) = 0; rw [rF.2.1, rT.2.1, cs.2.1],
          by dsimp only [dF, dT]; rw [efDeriv_mp_steps, efDeriv_mp_steps]
             have h1 := ef_deduction_steps_le rF.1; have h2 := ef_deduction_steps_le rT.1
             have := rF.2.2; have := rT.2.2; have := cs.2.2; omega⟩)
      ⟨recRes.1, recRes.2.1, by
        have h1 := recRes.2.2
        have hmul : 11 ^ k * (10 * B + 4002 + 5000) ≤ 11 ^ (k + 1) * (B + 5000) := by
          rw [Nat.pow_succ, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_trans h1 hmul⟩

/-- Structural upper bound on `mkClosedSchema` step count for `k`-variable formulas of size `sz`. -/
def schemaStepBound (k sz : Nat) : Nat := 11 ^ k * (8 ^ sz + 5000)

private theorem schemaStepBound_mono {k₁ k₂ sz₁ sz₂ : Nat} (hk : k₁ ≤ k₂) (hsz : sz₁ ≤ sz₂) :
    schemaStepBound k₁ sz₁ ≤ schemaStepBound k₂ sz₂ := by
  unfold schemaStepBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk)
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hsz) 5000)

/-- Compile any small propositional tautology (`k` variables) into a reusable zero-extension
`ClosedFregeSchema k φ` (`[propext, Quot.sound]`, choice-free). -/
def mkClosedSchema {k : Nat} (φ : FregeFormula k)
    (htaut : ∀ a : Assignment k, φ.eval a = true) :
    ClosedFregeSchema k φ :=
  let r := ef0ElimVars φ k (Nat.le_refl _) (8 ^ fregeFormulaSize φ) (fun a => by
    have h := ef0EvalAssign a φ; rw [htaut a] at h; exact h)
  ClosedFregeSchema.ofEFDeriv r.1 r.2.1

private theorem mkClosedSchema_steps_le {k : Nat} (φ : FregeFormula k)
    (htaut : ∀ a : Assignment k, φ.eval a = true) :
    (mkClosedSchema φ htaut).steps.length ≤ schemaStepBound k (fregeFormulaSize φ) := by
  dsimp only [mkClosedSchema, schemaStepBound]
  rw [ClosedFregeSchema.ofEFDeriv_length]
  exact (ef0ElimVars φ k (Nat.le_refl _) (8 ^ fregeFormulaSize φ) (fun a => by
    have h := ef0EvalAssign a φ; rw [htaut a] at h; exact h)).2.2

attribute [irreducible] mkClosedSchema

/-- Uniform step-count upper bound for any `≤ 4`-variable schema of AST size `≤ 100`. -/
theorem mkClosedSchema_le_bound {k : Nat} (φ : FregeFormula k)
    (htaut : ∀ a : Assignment k, φ.eval a = true)
    (hk : k ≤ 4 := by decide) (hsz : fregeFormulaSize φ ≤ 100 := by decide) :
    (mkClosedSchema φ htaut).steps.length ≤ schemaStepBound 4 100 :=
  Nat.le_trans (mkClosedSchema_steps_le φ htaut) (schemaStepBound_mono hk hsz)

/-- Substitution helper for `1`-variable schemas. -/
def sub1 {N : Nat} (a : FregeFormula N) : Fin 1 → FregeFormula N := fun _ => a

/-- Substitution helper for `2`-variable schemas. -/
def sub2 {N : Nat} (a b : FregeFormula N) : Fin 2 → FregeFormula N :=
  fun i => match i.val with | 0 => a | _ => b

/-- Substitution helper for `3`-variable schemas. -/
def sub3 {N : Nat} (a b c : FregeFormula N) : Fin 3 → FregeFormula N :=
  fun i => match i.val with | 0 => a | 1 => b | _ => c

/-- Substitution helper for `4`-variable schemas. -/
def sub4 {N : Nat} (a b c d : FregeFormula N) : Fin 4 → FregeFormula N :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d

private abbrev v0 {k : Nat} (h : 0 < k := by decide) : FregeFormula k := .var ⟨0, h⟩
private abbrev v1 {k : Nat} (h : 1 < k := by decide) : FregeFormula k := .var ⟨1, h⟩
private abbrev v2 {k : Nat} (h : 2 < k := by decide) : FregeFormula k := .var ⟨2, h⟩
private abbrev v3 {k : Nat} (h : 3 < k := by decide) : FregeFormula k := .var ⟨3, h⟩
private abbrev fNeg {k : Nat} (φ : FregeFormula k) : FregeFormula k := φ.neg

/-- Compiled closed Frege schema together with its structural step-count bound. -/
structure BoundedSchema (k : Nat) (φ : FregeFormula k) where
  sch : ClosedFregeSchema k φ
  hlen : sch.steps.length ≤ schemaStepBound 4 100

/-- Compile a 1-variable propositional tautology into a `BoundedSchema 1`. -/
def mkSch1 (φ : FregeFormula 1)
    (h : ∀ b0 : Bool, φ.eval (fun _ => b0) = true := by decide)
    (hsz : fregeFormulaSize φ ≤ 100 := by decide) : BoundedSchema 1 φ :=
  let htaut : ∀ a : Assignment 1, φ.eval a = true := fun a => by
    have heq : a = fun _ => a ⟨0, by decide⟩ := by
      funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
    rw [heq]; exact h _
  ⟨mkClosedSchema φ htaut, mkClosedSchema_le_bound φ htaut (by decide) hsz⟩

/-- Compile a 2-variable propositional tautology into a `BoundedSchema 2`. -/
def mkSch2 (φ : FregeFormula 2)
    (h : ∀ b0 b1 : Bool, φ.eval (fun i => match i.val with | 0 => b0 | _ => b1) = true := by decide)
    (hsz : fregeFormulaSize φ ≤ 100 := by decide) : BoundedSchema 2 φ :=
  let htaut : ∀ a : Assignment 2, φ.eval a = true := fun a => by
    have heq : a = fun i => match i.val with | 0 => a ⟨0, by decide⟩ | _ => a ⟨1, by decide⟩ := by
      funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
    rw [heq]; exact h _ _
  ⟨mkClosedSchema φ htaut, mkClosedSchema_le_bound φ htaut (by decide) hsz⟩

/-- Compile a 3-variable propositional tautology into a `BoundedSchema 3`. -/
def mkSch3 (φ : FregeFormula 3)
    (h : ∀ b0 b1 b2 : Bool,
      φ.eval (fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2) = true := by decide)
    (hsz : fregeFormulaSize φ ≤ 100 := by decide) : BoundedSchema 3 φ :=
  let htaut : ∀ a : Assignment 3, φ.eval a = true := fun a => by
    have heq : a = fun i => match i.val with
        | 0 => a ⟨0, by decide⟩ | 1 => a ⟨1, by decide⟩ | _ => a ⟨2, by decide⟩ := by
      funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    rw [heq]; exact h _ _ _
  ⟨mkClosedSchema φ htaut, mkClosedSchema_le_bound φ htaut (by decide) hsz⟩

/-- Compile a 4-variable propositional tautology into a `BoundedSchema 4`. -/
def mkSch4 (φ : FregeFormula 4)
    (h : ∀ b0 b1 b2 b3 : Bool,
      φ.eval (fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) = true := by decide)
    (hsz : fregeFormulaSize φ ≤ 100 := by decide) : BoundedSchema 4 φ :=
  let htaut : ∀ a : Assignment 4, φ.eval a = true := fun a => by
    have heq : a = fun i => match i.val with
        | 0 => a ⟨0, by decide⟩ | 1 => a ⟨1, by decide⟩
        | 2 => a ⟨2, by decide⟩ | _ => a ⟨3, by decide⟩ := by
      funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    rw [heq]; exact h _ _ _ _
  ⟨mkClosedSchema φ htaut, mkClosedSchema_le_bound φ htaut (by decide) hsz⟩

/-- Reusable closed schema for `v0 → v0`. -/
def csId := mkSch1 (.imp v0 v0)
/-- Reusable closed schema for `⊤`. -/
def csTop : BoundedSchema 0 fregeTop :=
  ⟨mkClosedSchema _ (fun _ => rfl), mkClosedSchema_le_bound _ (fun _ => rfl)⟩
/-- Reusable closed schema for `⊥ → v0`. -/
def csExFalso := mkSch1 (.imp .falsum v0)
/-- Reusable closed schema for `v0 → (v1 → v0)`. -/
def csAxK := mkSch2 (.imp v0 (.imp v1 v0))
/-- Reusable closed schema for hypothetical syllogism `(v0 → v1) → (v1 → v2) → (v0 → v2)`. -/
def csSyl := mkSch3 (.imp (.imp v0 v1) (.imp (.imp v1 v2) (.imp v0 v2)))
/-- Reusable closed schema for conjunction introduction `v0 → v1 → (v0 ∧ v1)`. -/
def csConjIntro := mkSch2 (.imp v0 (.imp v1 (fregeAnd v0 v1)))
/-- Reusable closed schema for left conjunction elimination `(v0 ∧ v1) → v0`. -/
def csConjElimL := mkSch2 (.imp (fregeAnd v0 v1) v0)
/-- Reusable closed schema for right conjunction elimination `(v0 ∧ v1) → v1`. -/
def csConjElimR := mkSch2 (.imp (fregeAnd v0 v1) v1)
/-- Reusable closed schema for left disjunction introduction `v0 → (v0 ∨ v1)`. -/
def csDisjIntroL := mkSch2 (.imp v0 (fregeOr v0 v1))
/-- Reusable closed schema for right disjunction introduction `v1 → (v0 ∨ v1)`. -/
def csDisjIntroR := mkSch2 (.imp v1 (fregeOr v0 v1))
private def csConjSwap := mkSch3 (.imp (fregeAnd v1 (fregeAnd v0 v2)) (fregeAnd v0 (fregeAnd v1 v2)))
private def csConjCongr := mkSch3 (.imp (.imp v0 v1) (.imp (fregeAnd v2 v0) (fregeAnd v2 v1)))
private def csDisjSwap := mkSch3 (.imp (fregeOr v0 (fregeOr v1 v2)) (fregeOr v1 (fregeOr v0 v2)))
private def csDisjCongr := mkSch3 (.imp (.imp v0 v1) (.imp (fregeOr v2 v0) (fregeOr v2 v1)))
/-- Reusable closed schema for left weakening. -/
def csWeakenL := mkSch3 (.imp (.imp v1 v2) (.imp (fregeAnd v0 v1) v2))
/-- Reusable closed schema for right weakening. -/
def csWeakenR := mkSch3 (.imp (.imp v1 v2) (.imp v1 (fregeOr v0 v2)))
/-- Reusable closed schema for left contraction. -/
def csContractL := mkSch3 (.imp (.imp (fregeAnd v0 (fregeAnd v0 v1)) v2) (.imp (fregeAnd v0 v1) v2))
/-- Reusable closed schema for right contraction. -/
def csContractR := mkSch3 (.imp (.imp v1 (fregeOr v0 (fregeOr v0 v2))) (.imp v1 (fregeOr v0 v2)))
/-- Reusable closed schema for left negation introduction. -/
def csNegL := mkSch3 (.imp (.imp v1 (fregeOr v0 v2)) (.imp (fregeAnd (fNeg v0) v1) v2))
/-- Reusable closed schema for right negation introduction. -/
def csNegR := mkSch3 (.imp (.imp (fregeAnd v0 v1) v2) (.imp v1 (fregeOr (fNeg v0) v2)))
/-- Reusable closed schema for left conjunction introduction. -/
def csAndL :=
  mkSch4 (.imp (.imp (fregeAnd v0 (fregeAnd v1 v2)) v3) (.imp (fregeAnd (fregeAnd v0 v1) v2) v3))
private def csAndR :=
  mkSch4 (.imp (.imp v2 (fregeOr v0 v3)) (.imp (.imp v2 (fregeOr v1 v3)) (.imp v2 (fregeOr (fregeAnd v0 v1) v3))))
private def csOrL :=
  mkSch4 (.imp (.imp (fregeAnd v0 v2) v3)
    (.imp (.imp (fregeAnd v1 v2) v3) (.imp (fregeAnd (fregeOr v0 v1) v2) v3)))
/-- Reusable closed schema for right disjunction introduction. -/
def csOrR := mkSch4 (.imp (.imp v2 (fregeOr v0 (fregeOr v1 v3))) (.imp v2 (fregeOr (fregeOr v0 v1) v3)))
private def csImpL :=
  mkSch4 (.imp (.imp v2 (fregeOr v0 v3)) (.imp (.imp (fregeAnd v1 v2) v3) (.imp (fregeAnd (.imp v0 v1) v2) v3)))
/-- Reusable closed schema for right implication introduction. -/
def csImpR := mkSch4 (.imp (.imp (fregeAnd v0 v2) (fregeOr v1 v3)) (.imp v2 (fregeOr (.imp v0 v1) v3)))
private def csCut := mkSch3 (.imp (.imp v1 (fregeOr v0 v2)) (.imp (.imp (fregeAnd v0 v1) v2) (.imp v1 v2)))

/-- Uniform constant upper bound on the step overhead of each `G_0` rule schema. -/
def g0SchemaMax : Nat := schemaStepBound 4 100 + 4

/-- Bound any compiled `BoundedSchema`'s step count (`+ 3`) by `g0SchemaMax`. -/
theorem g0Schema_le {k : Nat} {φ : FregeFormula k} (bs : BoundedSchema k φ) :
    bs.sch.steps.length + 3 ≤ g0SchemaMax := by
  have := bs.hlen; dsimp only [g0SchemaMax]; omega

/-- Emit a `BoundedSchema` into an `EFBuilder`, abstracting its step count behind `g0SchemaMax`. -/
def emitBS {n m k : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {φ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (bs : BoundedSchema k φ)
    (σ : Fin k → FregeFormula (n + m)) :
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length + 3 ≤ b.lines.length + g0SchemaMax ∧
      r.1.HasLine r.2 (substFormula σ φ) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  let b1 := emitClosedSchema b bs.sch σ
  have hs := emitClosedSchema_spec b bs.sch σ
  have hle := g0Schema_le bs
  have hb1 : b1.lines.length = b.lines.length + bs.sch.steps.length := hs.1
  exact ⟨(b1, b.lines.length + bs.sch.steps.length - 1), by dsimp only; omega, hs.2.1, hs.2.2⟩

/-- Emit `bs : BoundedSchema k (A → B)` and apply modus ponens to an existing line `iA : A`. -/
def emitBSMP1 {n m k : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {A B : FregeFormula k}
    (b : EFBuilder hyps extDefs) (bs : BoundedSchema k (.imp A B))
    (σ : Fin k → FregeFormula (n + m)) (iA : Nat)
    (hA : b.HasLine iA (substFormula σ A)) :
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length + 2 ≤ b.lines.length + g0SchemaMax ∧
      r.1.HasLine r.2 (substFormula σ B) ∧
      (∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ) ∧
      r.2 = r.1.lines.length - 1 ∧ 0 < r.1.lines.length } := by
  let r := emitSchemaMP1 b bs.sch σ iA hA
  have hs := emitSchemaMP1_spec b bs.sch σ iA hA
  have hle := g0Schema_le bs
  have h1 : r.1.lines.length = b.lines.length + bs.sch.steps.length + 1 := hs.1
  have h2 : r.2 = (emitClosedSchema b bs.sch σ).lines.length := by
    dsimp only [r]; unfold emitSchemaMP1; rfl
  have h3 : (emitClosedSchema b bs.sch σ).lines.length = b.lines.length + bs.sch.steps.length :=
    (emitClosedSchema_spec b bs.sch σ).1
  exact ⟨r, by omega, hs.2.1, hs.2.2, by omega, by omega⟩

/-- Emit `bs : BoundedSchema k (A → B → C)` and apply two modus ponens steps. -/
def emitBSMP2 {n m k : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {A B C : FregeFormula k}
    (b : EFBuilder hyps extDefs) (bs : BoundedSchema k (.imp A (.imp B C)))
    (σ : Fin k → FregeFormula (n + m)) (iA iB : Nat)
    (hA : b.HasLine iA (substFormula σ A)) (hB : b.HasLine iB (substFormula σ B)) :
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length + 1 ≤ b.lines.length + g0SchemaMax ∧
      r.1.HasLine r.2 (substFormula σ C) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  let r := emitSchemaMP2 b bs.sch σ iA iB hA hB
  have hs := emitSchemaMP2_spec b bs.sch σ iA iB hA hB
  have hle := g0Schema_le bs
  have h1 : r.1.lines.length = b.lines.length + bs.sch.steps.length + 2 := hs.1
  exact ⟨r, by omega, hs.2.1, hs.2.2⟩

/-- Emit a derivation of `fregeConj fs → f` for any member `f ∈ fs`. -/
def emitConjMem {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (f : FregeFormula (n + m)) :
    (fs : List (FregeFormula (n + m))) → f ∈ fs →
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + 2 * (fs.length + 1) * g0SchemaMax ∧
      r.1.HasLine r.2 (.imp (fregeConj fs) f) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ }
  | [], h => False.elim (List.not_mem_nil h)
  | g :: rest, h =>
      if hfg : f = g then by
        subst hfg
        have h1 := emitBS b csConjElimL (sub2 f (fregeConj rest))
        refine ⟨h1.1, ?_, h1.2.2.1, h1.2.2.2⟩
        have hb1 := h1.2.1
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
      else by
        have hrest : f ∈ rest := (List.mem_cons.mp h).resolve_left hfg
        have hr := emitConjMem b f rest hrest
        have h1 := emitBS hr.1.1 csConjElimR (sub2 g (fregeConj rest))
        have hrOld := h1.2.2.2 _ _ hr.2.2.1
        let σ := sub3 (fregeConj (g :: rest)) (fregeConj rest) f
        have h2 := emitBSMP2 h1.1.1 csSyl σ h1.1.2 hr.1.2 h1.2.2.1 hrOld
        refine ⟨h2.1, ?_, h2.2.2.1, fun j ψ hj => h2.2.2.2 j ψ (h1.2.2.2 j ψ (hr.2.2.2 j ψ hj))⟩
        have h0 := hr.2.1; have hb1 := h1.2.1; have hb2 := h2.2.1
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h0 ⊢; omega

/-- Emit a derivation of `f → fregeDisj fs` for any member `f ∈ fs`. -/
def emitDisjMem {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (f : FregeFormula (n + m)) :
    (fs : List (FregeFormula (n + m))) → f ∈ fs →
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + 2 * (fs.length + 1) * g0SchemaMax ∧
      r.1.HasLine r.2 (.imp f (fregeDisj fs)) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ }
  | [], h => False.elim (List.not_mem_nil h)
  | g :: rest, h =>
      if hfg : f = g then by
        subst hfg
        have h1 := emitBS b csDisjIntroL (sub2 f (fregeDisj rest))
        refine ⟨h1.1, ?_, h1.2.2.1, h1.2.2.2⟩
        have hb1 := h1.2.1
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
      else by
        have hrest : f ∈ rest := (List.mem_cons.mp h).resolve_left hfg
        have hr := emitDisjMem b f rest hrest
        have h1 := emitBS hr.1.1 csDisjIntroR (sub2 g (fregeDisj rest))
        have hrOld := h1.2.2.2 _ _ hr.2.2.1
        let σ := sub3 f (fregeDisj rest) (fregeDisj (g :: rest))
        have h2 := emitBSMP2 h1.1.1 csSyl σ hr.1.2 h1.1.2 hrOld h1.2.2.1
        refine ⟨h2.1, ?_, h2.2.2.1, fun j ψ hj => h2.2.2.2 j ψ (h1.2.2.2 j ψ (hr.2.2.2 j ψ hj))⟩
        have h0 := hr.2.1; have hb1 := h1.2.1; have hb2 := h2.2.1
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h0 ⊢; omega

/-- Emit a derivation swapping two adjacent conjuncts under a prefix `pref`. -/
def emitConjSwap {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (a b' : FregeFormula (n + m))
    (suf : List (FregeFormula (n + m))) :
    (pref : List (FregeFormula (n + m))) →
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + (pref.length + 1) * g0SchemaMax ∧
      r.1.HasLine r.2 (.imp (fregeConj (pref ++ b' :: a :: suf)) (fregeConj (pref ++ a :: b' :: suf))) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ }
  | [] => by
      have h1 := emitBS b csConjSwap (sub3 a b' (fregeConj suf))
      refine ⟨h1.1, ?_, h1.2.2.1, h1.2.2.2⟩
      have hb1 := h1.2.1
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
  | c :: rest => by
      have hr := emitConjSwap b a b' suf rest
      let σ := sub3 (fregeConj (rest ++ b' :: a :: suf)) (fregeConj (rest ++ a :: b' :: suf)) c
      have h1 := emitBSMP1 hr.1.1 csConjCongr σ hr.1.2 hr.2.2.1
      refine ⟨h1.1, ?_, h1.2.2.1, fun j ψ hj => h1.2.2.2.1 j ψ (hr.2.2.2 j ψ hj)⟩
      have h0 := hr.2.1; have hb1 := h1.2.1
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h0 ⊢; omega

/-- Emit a derivation swapping two adjacent disjuncts under a prefix `pref`. -/
def emitDisjSwap {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (a b' : FregeFormula (n + m))
    (suf : List (FregeFormula (n + m))) :
    (pref : List (FregeFormula (n + m))) →
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + (pref.length + 1) * g0SchemaMax ∧
      r.1.HasLine r.2 (.imp (fregeDisj (pref ++ a :: b' :: suf)) (fregeDisj (pref ++ b' :: a :: suf))) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ }
  | [] => by
      have h1 := emitBS b csDisjSwap (sub3 a b' (fregeDisj suf))
      refine ⟨h1.1, ?_, h1.2.2.1, h1.2.2.2⟩
      have hb1 := h1.2.1
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
  | c :: rest => by
      have hr := emitDisjSwap b a b' suf rest
      let σ := sub3 (fregeDisj (rest ++ a :: b' :: suf)) (fregeDisj (rest ++ b' :: a :: suf)) c
      have h1 := emitBSMP1 hr.1.1 csDisjCongr σ hr.1.2 hr.2.2.1
      refine ⟨h1.1, ?_, h1.2.2.1, fun j ψ hj => h1.2.2.2.1 j ψ (hr.2.2.2 j ψ hj)⟩
      have h0 := hr.2.1; have hb1 := h1.2.1
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h0 ⊢; omega

private def g0StepMP1 {n k : Nat} {lhs rhs : List QForm}
    (b : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))))
    {A B : FregeFormula k} (bs : BoundedSchema k (.imp A B))
    (σ : Fin k → FregeFormula (n + 0)) (idx : Nat) (hp : b.HasLine idx (substFormula σ A))
    (hGoal : substFormula σ B = qToFrege n (seqToForm lhs rhs)) :
    { r : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))) × Nat //
      r.1.lines.length ≤ b.lines.length + 5 * g0SchemaMax * seqSize lhs rhs ∧
      r.1.HasLine r.2 (qToFrege n (seqToForm lhs rhs)) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  have r := emitBSMP1 b bs σ idx hp
  have hSpos : 1 ≤ seqSize lhs rhs := by simp only [seqSize]; omega
  have hm : g0SchemaMax ≤ 5 * g0SchemaMax * seqSize lhs rhs :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hSpos)
  exact ⟨r.1, by have := r.2.1; omega, hGoal ▸ r.2.2.1, r.2.2.2.1⟩

private def g0StepMP2 {n k : Nat} {lhs rhs : List QForm}
    (b : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))))
    {A B C : FregeFormula k} (bs : BoundedSchema k (.imp A (.imp B C)))
    (σ : Fin k → FregeFormula (n + 0)) (i1 i2 : Nat)
    (h1 : b.HasLine i1 (substFormula σ A)) (h2 : b.HasLine i2 (substFormula σ B))
    (hGoal : substFormula σ C = qToFrege n (seqToForm lhs rhs)) :
    { r : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))) × Nat //
      r.1.lines.length ≤ b.lines.length + 5 * g0SchemaMax * seqSize lhs rhs ∧
      r.1.HasLine r.2 (qToFrege n (seqToForm lhs rhs)) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  have r := emitBSMP2 b bs σ i1 i2 h1 h2
  have hSpos : 1 ≤ seqSize lhs rhs := by simp only [seqSize]; omega
  have hm : g0SchemaMax ≤ 5 * g0SchemaMax * seqSize lhs rhs :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hSpos)
  exact ⟨r.1, by have := r.2.1; omega, hGoal ▸ r.2.2.1, r.2.2.2⟩

private def g0LineToEF {n : Nat} (prev : List (List QForm × List QForm))
    (b : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))))
    (pos : List Nat) (hinv : ∀ k < prev.length,
      b.HasLine (pos.getD k 0) (qToFrege n (seqToForm (prev.getD k ([], [])).1 (prev.getD k ([], [])).2)))
    (ln : GDAGLine) (hv : ln.isValid (some 0) prev = true) :
    { r : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))) × Nat //
      r.1.lines.length ≤ b.lines.length + 5 * g0SchemaMax * seqSize ln.lhs ln.rhs ∧
      r.1.HasLine r.2 (qToFrege n (seqToForm ln.lhs ln.rhs)) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  have hLlen : ln.lhs.length ≤ qListSize ln.lhs := list_length_le_qListSize ln.lhs
  have hRlen : ln.rhs.length ≤ qListSize ln.rhs := list_length_le_qListSize ln.rhs
  have hSpos : 1 ≤ seqSize ln.lhs ln.rhs := by simp only [seqSize]; omega
  simp only [GDAGLine.isValid, Bool.and_eq_true] at hv
  have hAll := hv.1; have hr := hv.2
  cases hrule : ln.rule with
  | ax A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have h1 := emitConjMem b (qToFrege n A) (ln.lhs.map (qToFrege n)) (List.mem_map.mpr ⟨A, hr.1, rfl⟩)
      have h2 := emitDisjMem h1.1.1 (qToFrege n A) (ln.rhs.map (qToFrege n)) (List.mem_map.mpr ⟨A, hr.2, rfl⟩)
      have h1' := h2.2.2.2 _ _ h1.2.2.1
      let σ := sub3 (fregeConj (ln.lhs.map (qToFrege n))) (qToFrege n A) (fregeDisj (ln.rhs.map (qToFrege n)))
      have r := emitBSMP2 h2.1.1 csSyl σ h1.1.2 h2.1.2 h1' h2.2.2.1
      refine ⟨r.1, ?_, by
        have h := r.2.2.1; simp only [σ, substFormula, sub3] at h
        simpa only [seqToForm, qToFrege, qToFrege_qConj, qToFrege_qDisj] using h,
        fun j ψ hj => r.2.2.2 j ψ (h2.2.2.2 j ψ (h1.2.2.2 j ψ hj))⟩
      have hb1 := h1.2.1; have hb2 := h2.2.1; have hb3 := r.2.1
      simp only [List.length_map] at hb1 hb2
      have h5 : 2 * (ln.lhs.length + 1) + 2 * (ln.rhs.length + 1) + 1 ≤ 5 * seqSize ln.lhs ln.rhs := by
        simp only [seqSize]; omega
      have hmul : (2 * (ln.lhs.length + 1) + 2 * (ln.rhs.length + 1) + 1) * g0SchemaMax ≤
          5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by
        calc _ ≤ (5 * seqSize ln.lhs ln.rhs) * g0SchemaMax := Nat.mul_le_mul_right _ h5
          _ = 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by rw [Nat.mul_right_comm]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hmul; omega
  | botL =>
      rw [hrule] at hr; have hbot : QForm.bot ∈ ln.lhs := of_decide_eq_true hr
      have h1 := emitConjMem b .falsum (ln.lhs.map (qToFrege n)) (List.mem_map.mpr ⟨.bot, hbot, rfl⟩)
      have h2 := emitBS h1.1.1 csExFalso (sub1 (fregeDisj (ln.rhs.map (qToFrege n))))
      let σ := sub3 (fregeConj (ln.lhs.map (qToFrege n))) .falsum (fregeDisj (ln.rhs.map (qToFrege n)))
      have r := emitBSMP2 h2.1.1 csSyl σ h1.1.2 h2.1.2 (h2.2.2.2 _ _ h1.2.2.1) h2.2.2.1
      refine ⟨r.1, ?_, by
        have h := r.2.2.1; simp only [σ, substFormula, sub3] at h
        simpa only [seqToForm, qToFrege, qToFrege_qConj, qToFrege_qDisj] using h,
        fun j ψ hj => r.2.2.2 j ψ (h2.2.2.2 j ψ (h1.2.2.2 j ψ hj))⟩
      have hb1 := h1.2.1; have hb2 := h2.2.1; have hb3 := r.2.1
      simp only [List.length_map] at hb1
      have h5 : 2 * (ln.lhs.length + 1) + 2 ≤ 5 * seqSize ln.lhs ln.rhs := by simp only [seqSize]; omega
      have hmul : (2 * (ln.lhs.length + 1) + 2) * g0SchemaMax ≤ 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by
        calc _ ≤ (5 * seqSize ln.lhs ln.rhs) * g0SchemaMax := Nat.mul_le_mul_right _ h5
          _ = 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by rw [Nat.mul_right_comm]
      rw [Nat.add_mul] at hmul; omega
  | topR =>
      rw [hrule] at hr; have htop : QForm.top ∈ ln.rhs := of_decide_eq_true hr
      have h1 := emitDisjMem b fregeTop (ln.rhs.map (qToFrege n)) (List.mem_map.mpr ⟨.top, htop, rfl⟩)
      have h2 := emitBS h1.1.1 csTop (fun i => Fin.elim0 i)
      have h1' := h2.2.2.2 _ _ h1.2.2.1
      have hmpV : EFStep.isValid ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0)))
          h2.1.1.lines (.mp h2.1.2 h1.1.2) = true := by
        dsimp only [EFStep.isValid]
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        refine ⟨⟨h2.2.2.1.1, h1'.1⟩, ?_⟩
        rw [h1'.2, h2.2.2.1.2]; exact decide_eq_true rfl
      let b3 := h2.1.1.push (.mp h2.1.2 h1.1.2) hmpV
      have h3Line : b3.HasLine h2.1.1.lines.length (fregeDisj (ln.rhs.map (qToFrege n))) := by
        have hself := h2.1.1.hasLine_push_self _ hmpV
        have hf : EFStep.formula ([] : List (FregeFormula (n + 0))) h2.1.1.lines (.mp h2.1.2 h1.1.2) =
            fregeDisj (ln.rhs.map (qToFrege n)) := by dsimp only [EFStep.formula]; rw [h1'.2]
        rwa [hf] at hself
      let σ := sub2 (fregeDisj (ln.rhs.map (qToFrege n))) (fregeConj (ln.lhs.map (qToFrege n)))
      have r := emitBSMP1 b3 csAxK σ h2.1.1.lines.length h3Line
      refine ⟨r.1, ?_, by
        have h := r.2.2.1; simp only [σ, substFormula, sub2] at h
        simpa only [seqToForm, qToFrege, qToFrege_qConj, qToFrege_qDisj] using h,
        fun j ψ hj => r.2.2.2.1 j ψ (h2.1.1.hasLine_push_old _ hmpV (h2.2.2.2 j ψ (h1.2.2.2 j ψ hj)))⟩
      have hb1 := h1.2.1; have hb2 := h2.2.1
      have hb3 : b3.lines.length = h2.1.1.lines.length + 1 := h2.1.1.push_lines_length _ hmpV
      have hb4 := r.2.1
      simp only [List.length_map] at hb1
      have h5 : 2 * (ln.rhs.length + 1) + 2 ≤ 5 * seqSize ln.lhs ln.rhs := by simp only [seqSize]; omega
      have hmul : (2 * (ln.rhs.length + 1) + 2) * g0SchemaMax ≤ 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by
        calc _ ≤ (5 * seqSize ln.lhs ln.rhs) * g0SchemaMax := Nat.mul_le_mul_right _ h5
          _ = 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by rw [Nat.mul_right_comm]
      rw [Nat.add_mul] at hmul; omega
  | weakenL idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [hr.2.1, hr.2.2]
      exact g0StepMP1 b csWeakenL
        (sub3 (qToFrege n A) (qToFrege n (qConj (prev.getD idx ([], [])).1))
          (qToFrege n (qDisj (prev.getD idx ([], [])).2))) (pos.getD idx 0) hp rfl
  | weakenR idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [hr.2.1, hr.2.2]
      exact g0StepMP1 b csWeakenR
        (sub3 (qToFrege n A) (qToFrege n (qConj (prev.getD idx ([], [])).1))
          (qToFrege n (qDisj (prev.getD idx ([], [])).2))) (pos.getD idx 0) hp rfl
  | contractL idx A =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => rw [hL] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons A' Γ =>
          rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hinv idx hr.1; rw [hr.2.2.1, ← hr.2.2.2] at hp; rw [hr.2.1]
          exact g0StepMP1 b csContractL
            (sub3 (qToFrege n A) (qToFrege n (qConj Γ)) (qToFrege n (qDisj ln.rhs)))
            (pos.getD idx 0) hp rfl
  | contractR idx A =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => rw [hR] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons A' Δ =>
          rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hinv idx hr.1; rw [← hr.2.2.1, hr.2.2.2] at hp; rw [hr.2.1]
          exact g0StepMP1 b csContractR
            (sub3 (qToFrege n A) (qToFrege n (qConj ln.lhs)) (qToFrege n (qDisj Δ)))
            (pos.getD idx 0) hp rfl
  | exchangeL idx Γ₁ Γ₂ A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [hr.2.1, ← hr.2.2.2] at hp
      have hsw := emitConjSwap b (qToFrege n A) (qToFrege n B) (Γ₂.map (qToFrege n)) (Γ₁.map (qToFrege n))
      have hp' : hsw.1.1.HasLine (pos.getD idx 0)
          (.imp (fregeConj (Γ₁.map (qToFrege n) ++ qToFrege n A :: qToFrege n B :: Γ₂.map (qToFrege n)))
            (qToFrege n (qDisj ln.rhs))) := by
        simpa only [seqToForm, qToFrege, qToFrege_qConj, List.map_append, List.map_cons] using hsw.2.2.2 _ _ hp
      let σ := sub3 (fregeConj (Γ₁.map (qToFrege n) ++ qToFrege n B :: qToFrege n A :: Γ₂.map (qToFrege n)))
        (fregeConj (Γ₁.map (qToFrege n) ++ qToFrege n A :: qToFrege n B :: Γ₂.map (qToFrege n)))
        (qToFrege n (qDisj ln.rhs))
      have r := emitBSMP2 hsw.1.1 csSyl σ hsw.1.2 (pos.getD idx 0) hsw.2.2.1 hp'
      have hΓ₁le : Γ₁.length ≤ ln.lhs.length := by
        rw [hr.2.2.1]; simp only [List.length_append, List.length_cons]; omega
      have h5 : Γ₁.length + 2 ≤ 5 * seqSize ln.lhs ln.rhs := by simp only [seqSize]; omega
      have hmul : (Γ₁.length + 2) * g0SchemaMax ≤ 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by
        calc _ ≤ (5 * seqSize ln.lhs ln.rhs) * g0SchemaMax := Nat.mul_le_mul_right _ h5
          _ = 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by rw [Nat.mul_right_comm]
      have hswB := hsw.2.1; simp only [List.length_map, Nat.add_mul, Nat.one_mul] at hswB
      have hrL := r.2.1
      rw [Nat.add_mul] at hmul
      refine ⟨r.1, by omega, ?_, fun j ψ hj => r.2.2.2 j ψ (hsw.2.2.2 j ψ hj)⟩
      rw [hr.2.2.1]
      have h := r.2.2.1; simp only [σ, substFormula, sub3] at h
      simpa only [seqToForm, qToFrege, qToFrege_qConj, List.map_append, List.map_cons] using h
  | exchangeR idx Δ₁ Δ₂ A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [← hr.2.1, hr.2.2.1] at hp
      have hsw := emitDisjSwap b (qToFrege n A) (qToFrege n B) (Δ₂.map (qToFrege n)) (Δ₁.map (qToFrege n))
      have hp' : hsw.1.1.HasLine (pos.getD idx 0)
          (.imp (qToFrege n (qConj ln.lhs))
            (fregeDisj (Δ₁.map (qToFrege n) ++ qToFrege n A :: qToFrege n B :: Δ₂.map (qToFrege n)))) := by
        simpa only [seqToForm, qToFrege, qToFrege_qDisj, List.map_append, List.map_cons] using hsw.2.2.2 _ _ hp
      let σ := sub3 (qToFrege n (qConj ln.lhs))
        (fregeDisj (Δ₁.map (qToFrege n) ++ qToFrege n A :: qToFrege n B :: Δ₂.map (qToFrege n)))
        (fregeDisj (Δ₁.map (qToFrege n) ++ qToFrege n B :: qToFrege n A :: Δ₂.map (qToFrege n)))
      have r := emitBSMP2 hsw.1.1 csSyl σ (pos.getD idx 0) hsw.1.2 hp' hsw.2.2.1
      have hΔ₁le : Δ₁.length ≤ ln.rhs.length := by
        rw [hr.2.2.2]; simp only [List.length_append, List.length_cons]; omega
      have h5 : Δ₁.length + 2 ≤ 5 * seqSize ln.lhs ln.rhs := by simp only [seqSize]; omega
      have hmul : (Δ₁.length + 2) * g0SchemaMax ≤ 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by
        calc _ ≤ (5 * seqSize ln.lhs ln.rhs) * g0SchemaMax := Nat.mul_le_mul_right _ h5
          _ = 5 * g0SchemaMax * seqSize ln.lhs ln.rhs := by rw [Nat.mul_right_comm]
      have hswB := hsw.2.1; simp only [List.length_map, Nat.add_mul, Nat.one_mul] at hswB
      have hrL := r.2.1
      rw [Nat.add_mul] at hmul
      refine ⟨r.1, by omega, ?_, fun j ψ hj => r.2.2.2 j ψ (hsw.2.2.2 j ψ hj)⟩
      rw [hr.2.2.2]
      have h := r.2.2.1; simp only [σ, substFormula, sub3] at h
      simpa only [seqToForm, qToFrege, qToFrege_qDisj, List.map_append, List.map_cons] using h
  | negL idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [hr.2.2] at hp; rw [hr.2.1]
      exact g0StepMP1 b csNegL
        (sub3 (qToFrege n A) (qToFrege n (qConj (prev.getD idx ([], [])).1)) (qToFrege n (qDisj ln.rhs)))
        (pos.getD idx 0) hp rfl
  | negR idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [hr.2.1] at hp; rw [hr.2.2]
      exact g0StepMP1 b csNegR
        (sub3 (qToFrege n A) (qToFrege n (qConj ln.lhs)) (qToFrege n (qDisj (prev.getD idx ([], [])).2)))
        (pos.getD idx 0) hp rfl
  | andL idx A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [hr.2.2.1, ← hr.2.2.2] at hp; rw [hr.2.1]
      exact g0StepMP1 b csAndL
        (sub4 (qToFrege n A) (qToFrege n B) (qToFrege n (qConj ((prev.getD idx ([], [])).1.drop 2)))
          (qToFrege n (qDisj ln.rhs))) (pos.getD idx 0) hp rfl
  | andR idx₁ idx₂ A B =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => rw [hR] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons f Δ => cases f with
        | and A' B' =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp1 := hinv idx₁ hr.1; have hp2 := hinv idx₂ hr.2.1
            rw [hr.2.2.1, hr.2.2.2.2.2.2.1] at hp1; rw [hr.2.2.2.1, hr.2.2.2.2.2.2.2] at hp2
            rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1]
            exact g0StepMP2 b csAndR
              (sub4 (qToFrege n A) (qToFrege n B) (qToFrege n (qConj ln.lhs)) (qToFrege n (qDisj Δ)))
              (pos.getD idx₁ 0) (pos.getD idx₂ 0) hp1 hp2 rfl
        | _ => rw [hR] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
  | orL idx₁ idx₂ A B =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => rw [hL] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons f Γ => cases f with
        | or A' B' =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp1 := hinv idx₁ hr.1; have hp2 := hinv idx₂ hr.2.1
            rw [hr.2.2.2.2.2.2.1, hr.2.2.1] at hp1; rw [hr.2.2.2.2.2.2.2, hr.2.2.2.1] at hp2
            rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1]
            exact g0StepMP2 b csOrL
              (sub4 (qToFrege n A) (qToFrege n B) (qToFrege n (qConj Γ)) (qToFrege n (qDisj ln.rhs)))
              (pos.getD idx₁ 0) (pos.getD idx₂ 0) hp1 hp2 rfl
        | _ => rw [hL] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
  | orR idx A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hinv idx hr.1; rw [← hr.2.1, hr.2.2.2] at hp; rw [hr.2.2.1]
      exact g0StepMP1 b csOrR
        (sub4 (qToFrege n A) (qToFrege n B) (qToFrege n (qConj ln.lhs))
          (qToFrege n (qDisj ((prev.getD idx ([], [])).2.drop 2)))) (pos.getD idx 0) hp rfl
  | impL idx₁ idx₂ A B =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => rw [hL] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons f Γ => cases f with
        | imp A' B' =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp1 := hinv idx₁ hr.1; have hp2 := hinv idx₂ hr.2.1
            rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1] at hp1; rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2] at hp2
            rw [hr.2.2.1, hr.2.2.2.1]
            exact g0StepMP2 b csImpL
              (sub4 (qToFrege n A) (qToFrege n B) (qToFrege n (qConj Γ)) (qToFrege n (qDisj ln.rhs)))
              (pos.getD idx₁ 0) (pos.getD idx₂ 0) hp1 hp2 rfl
        | _ => rw [hL] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
  | impR idx A B =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => rw [hR] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons f Δ => cases f with
        | imp A' B' =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hinv idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp; rw [hr.2.1, hr.2.2.1]
            exact g0StepMP1 b csImpR
              (sub4 (qToFrege n A) (qToFrege n B) (qToFrege n (qConj ln.lhs)) (qToFrege n (qDisj Δ)))
              (pos.getD idx 0) hp rfl
        | _ => rw [hR] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
  | exR _ _ _ | allR _ _ _ =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => rw [hR] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons f _ =>
          rw [hR] at hr hAll
          simp only [lineFormulasAllowed, allSigOrPi_cons, isSigOrPi_zero, IsQFree, Bool.and_eq_true] at hAll
          cases f <;> (try exact Bool.noConfusion hAll.2.1.1) <;>
            (simp only [Bool.and_false] at hr; exact Bool.noConfusion hr)
  | exL _ _ _ | allL _ _ _ =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => rw [hL] at hr; simp only [Bool.and_false] at hr; exact Bool.noConfusion hr
      | cons f _ =>
          rw [hL] at hr hAll
          simp only [lineFormulasAllowed, allSigOrPi_cons, isSigOrPi_zero, IsQFree, Bool.and_eq_true] at hAll
          cases f <;> (try exact Bool.noConfusion hAll.1.1.1) <;>
            (simp only [Bool.and_false] at hr; exact Bool.noConfusion hr)
  | cut idx₁ idx₂ A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp1 := hinv idx₁ hr.1; have hp2 := hinv idx₂ hr.2.1
      rw [hr.2.2.2.1, hr.2.2.2.2.1] at hp1; rw [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2] at hp2
      exact g0StepMP2 b csCut
        (sub3 (qToFrege n A) (qToFrege n (qConj ln.lhs)) (qToFrege n (qDisj ln.rhs)))
        (pos.getD idx₁ 0) (pos.getD idx₂ 0) hp1 hp2 rfl

private def g0LinesToEF {n : Nat} :
    ∀ (lines : List GDAGLine) (prev : List (List QForm × List QForm))
      (b : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0)))) (pos : List Nat),
      gDagLinesValid (some 0) prev lines = true → pos.length = prev.length →
      (∀ k < prev.length, b.HasLine (pos.getD k 0)
        (qToFrege n (seqToForm (prev.getD k ([], [])).1 (prev.getD k ([], [])).2))) →
      { r : EFBuilder ([] : List (FregeFormula n)) ([] : List (FregeFormula (n + 0))) × List Nat //
        r.1.lines.length ≤ b.lines.length + 5 * g0SchemaMax * gDagLinesSize lines ∧
        r.2.length = prev.length + lines.length ∧
        (∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ) ∧
        (∀ j < pos.length, r.2.getD j 0 = pos.getD j 0) ∧
        (∀ k < lines.length,
          let ln := lines.getD k ⟨[], [], .botL⟩
          r.1.HasLine (r.2.getD (prev.length + k) 0) (qToFrege n (seqToForm ln.lhs ln.rhs))) }
  | [], prev, b, pos, _, hplen, _ =>
      ⟨(b, pos), by simp only [gDagLinesSize, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _,
        by simp only [List.length_nil, Nat.add_zero, hplen], fun _ _ h => h, fun _ _ => rfl,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | ln :: rest, prev, b, pos, hv, hplen, hinv => by
      simp only [gDagLinesValid, Bool.and_eq_true] at hv
      have h1 := g0LineToEF prev b pos hinv ln hv.1
      let prev1 := prev ++ [(ln.lhs, ln.rhs)]
      let pos1 := pos ++ [h1.1.2]
      have hplen1 : pos1.length = prev1.length := by
        simp only [pos1, prev1, List.length_append, List.length_singleton, hplen]
      have hinv1 : ∀ k < prev1.length, h1.1.1.HasLine (pos1.getD k 0)
          (qToFrege n (seqToForm (prev1.getD k ([], [])).1 (prev1.getD k ([], [])).2)) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · have hltP : k < pos.length := by omega
          simp only [pos1, prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hltP]
          exact h1.2.2.2 _ _ (by simpa only [List.getD_eq_getElem?_getD] using hinv k hlt)
        · have heq : k = prev.length := by omega
          subst heq
          have hleP : pos.length ≤ prev.length := Nat.le_of_eq hplen
          simp only [pos1, prev1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right hleP, hplen, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          exact h1.2.2.1
      have hrec := g0LinesToEF rest prev1 h1.1.1 pos1 hv.2 hplen1 hinv1
      refine ⟨hrec.1, ?_, ?_, fun j ψ hj => hrec.2.2.2.1 j ψ (h1.2.2.2 j ψ hj), ?_, ?_⟩
      · have := h1.2.1; have := hrec.2.1; simp only [gDagLinesSize, Nat.mul_add]; omega
      · have hrl : hrec.1.2.length = prev1.length + rest.length := hrec.2.2.1
        have hp1 : prev1.length = prev.length + 1 := by
          simp only [prev1, List.length_append, List.length_singleton]
        simp only [List.length_cons]; omega
      · intro j hj
        have hj1 : j < pos1.length := by
          simp only [pos1, List.length_append, List.length_singleton]; omega
        rw [hrec.2.2.2.2.1 j hj1]
        simp only [pos1, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      · intro k hk
        cases k with
        | zero =>
            have hlt1 : prev.length < pos1.length := by
              simp only [pos1, List.length_append, List.length_singleton, hplen]; omega
            have hgetP : pos1.getD prev.length 0 = h1.1.2 := by
              have hleP : pos.length ≤ prev.length := Nat.le_of_eq hplen
              simp only [pos1, List.getD_eq_getElem?_getD, List.getElem?_append_right hleP,
                hplen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hidx : hrec.1.2.getD (prev.length + 0) 0 = h1.1.2 := by
              have h0 : prev.length + 0 = prev.length := Nat.add_zero prev.length
              rw [h0, hrec.2.2.2.2.1 prev.length hlt1, hgetP]
            change hrec.1.1.HasLine (hrec.1.2.getD (prev.length + 0) 0) (qToFrege n (seqToForm ln.lhs ln.rhs))
            rw [hidx]
            exact hrec.2.2.2.1 _ _ h1.2.2.1
        | succ k' =>
            have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
            have htail := hrec.2.2.2.2.2 k' hk'
            have hadd : prev1.length + k' = prev.length + (k' + 1) := by
              simp only [prev1, List.length_append, List.length_singleton]; omega
            rw [hadd] at htail
            exact htail

/-- **Direction 2a (`ef0OfG0`, `[propext, Quot.sound]`):** every `G_0` (`GDAGProof 0 Γ Δ`) proof
compiles into an extension-free `EFDeriv [] (qToFrege n (seqToForm Γ Δ))` of linear size. -/
def ef0OfG0 (n : Nat) {Γ Δ : List QForm} (π : GDAGProof 0 Γ Δ) :
    EFDeriv ([] : List (FregeFormula n)) (qToFrege n (seqToForm Γ Δ)) := by
  have hres := g0LinesToEF (n := n) π.lines [] (EFBuilder.empty [] []) [] π.valid rfl
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  have hpos : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  have hlast0 := hres.2.2.2.2.2 (π.lines.length - 1) (by omega)
  have h0 : ([] : List (List QForm × List QForm)).length + (π.lines.length - 1) = π.lines.length - 1 :=
    Nat.zero_add _
  have hlast : hres.1.1.HasLine (hres.1.2.getD (π.lines.length - 1) 0) (qToFrege n (seqToForm Γ Δ)) := by
    have heq := π.last_eq; dsimp only at heq hlast0
    rw [h0, heq.1, heq.2] at hlast0; exact hlast0
  have rFin := emitBSMP1 hres.1.1 csId (sub1 (qToFrege n (seqToForm Γ Δ)))
    (hres.1.2.getD (π.lines.length - 1) 0) hlast
  exact rFin.1.1.toDeriv rfl rfl (by
    intro hnil
    have hl : rFin.1.1.lines.length = 0 := by rw [rFin.1.1.lines_length, hnil]; rfl
    have hgt := rFin.2.2.2.2.2; omega)
    (by rw [← rFin.2.2.2.2.1, liftFormula_zero_self]; exact rFin.2.2.1)

/-- Linear size bound and zero-extension guarantee for `ef0OfG0`. -/
theorem ef0_p_simulates_g0 (n : Nat) {Γ Δ : List QForm} (π : GDAGProof 0 Γ Δ) :
    (ef0OfG0 n π).extCount = 0 ∧
    (ef0OfG0 n π).size ≤ 5 * g0SchemaMax * gDagSize π + g0SchemaMax := by
  dsimp only [ef0OfG0, EFDeriv.size, EFBuilder.toDeriv]
  refine ⟨rfl, ?_⟩
  have hpos : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  set hres := g0LinesToEF (n := n) π.lines [] (EFBuilder.empty [] []) [] π.valid rfl
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  have hlast : hres.1.1.HasLine (hres.1.2.getD (π.lines.length - 1) 0)
      (qToFrege n (seqToForm Γ Δ)) := by
    have h := hres.2.2.2.2.2 (π.lines.length - 1) (by omega)
    have h0 : ([] : List (List QForm × List QForm)).length + (π.lines.length - 1) = π.lines.length - 1 :=
      Nat.zero_add _
    have heq := π.last_eq; dsimp only at heq h; rwa [h0, heq.1, heq.2] at h
  set rFin := emitBSMP1 hres.1.1 csId (sub1 (qToFrege n (seqToForm Γ Δ)))
    (hres.1.2.getD (π.lines.length - 1) 0) hlast
  have hb := hres.2.1; have hr := rFin.2.1
  dsimp only [EFBuilder.empty, List.length_nil, Nat.zero_add] at hb
  rw [← rFin.1.1.lines_length]; dsimp only [gDagSize]; omega

private def findClauseOfFormula {n : Nat} (cnf : CNF n) (φ : FregeFormula n) : Option (Clause n) :=
  cnf.find? (fun c => decide (clauseToFrege c = φ))

private theorem findClauseOfFormula_spec {n : Nat} (φ : FregeFormula n) :
    ∀ cnf : CNF n, φ ∈ cnf.map clauseToFrege →
      ∃ c, findClauseOfFormula cnf φ = some c ∧ c ∈ cnf ∧ clauseToFrege c = φ
  | [], h => False.elim (List.not_mem_nil h)
  | c :: rest, h => by
      dsimp only [findClauseOfFormula, List.find?]
      by_cases heq : clauseToFrege c = φ
      · simp only [heq, decide_true]
        exact ⟨c, rfl, List.mem_cons_self, heq⟩
      · simp only [decide_eq_false heq]
        have hrest : φ ∈ rest.map clauseToFrege := (List.mem_cons.mp h).resolve_left (Ne.symm heq)
        obtain ⟨c', hf, hm, hcl⟩ := findClauseOfFormula_spec φ rest hrest
        exact ⟨c', hf, List.mem_cons_of_mem _ hm, hcl⟩

private def ef0StepToFrege {n : Nat} (cnf : CNF n) : EFStep n 0 → FregeStep n
  | .hyp φ => match findClauseOfFormula cnf φ with | some c => .hyp c | none => .axDN .falsum
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j
  | .extFwd _ | .extBwd _ => .axDN .falsum

private theorem ef0StepsToFrege_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (EFStep n 0)) (prev : List (FregeFormula n)),
      efStepsValid (cnf.map clauseToFrege) ([] : List (FregeFormula (n + 0))) prev ss = true →
      fregeStepsValid cnf prev (ss.map (ef0StepToFrege cnf)) = true ∧
      fregeRun prev (ss.map (ef0StepToFrege cnf)) = efRun ([] : List (FregeFormula (n + 0))) prev ss
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: rest, prev, hv => by
      simp only [efStepsValid, Bool.and_eq_true] at hv
      have hpair : (ef0StepToFrege cnf s).isValid cnf prev = true ∧
          (ef0StepToFrege cnf s).formula prev = s.formula ([] : List (FregeFormula (n + 0))) prev := by
        cases s with
        | hyp φ =>
            have hmem : φ ∈ cnf.map clauseToFrege := of_decide_eq_true hv.1
            obtain ⟨c, hf, hmc, hcl⟩ := findClauseOfFormula_spec φ cnf hmem
            simp only [ef0StepToFrege, hf, FregeStep.isValid, FregeStep.formula, EFStep.formula,
              liftFormula_zero_self, hcl]
            exact ⟨decide_eq_true hmc, trivial⟩
        | extFwd i | extBwd i =>
            have hbad := hv.1; simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hbad
            exact False.elim (Nat.not_lt_zero _ hbad.1)
        | axK _ _ | axS _ _ _ | axDN _ => exact ⟨rfl, rfl⟩
        | mp i j =>
            refine ⟨?_, ?_⟩
            · have h := hv.1
              simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
              simp only [ef0StepToFrege, FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨h.1, ?_⟩
              cases hj : prev.getD j .falsum with
              | var _ | falsum => rw [hj] at h; exact Bool.noConfusion h.2
              | imp A B => rw [hj] at h; simp only [decide_eq_true_eq] at h ⊢; exact h.2
            · simp only [ef0StepToFrege, FregeStep.formula, EFStep.formula]
              cases prev.getD j .falsum <;> rfl
      have ih := ef0StepsToFrege_spec cnf rest (prev ++ [s.formula ([] : List (FregeFormula (n + 0))) prev]) hv.2
      simp only [List.map_cons, fregeStepsValid, fregeRun, efRun, hpair.1, hpair.2, Bool.true_and]
      exact ih

/-- Direct 1-to-1 conversion of an extension-free `EFDeriv (cnf.map clauseToFrege) .falsum`
into a Hilbert `FregeProof cnf`. -/
def ef0RefutationToFregeProof {n : Nat} {cnf : CNF n}
    (d : EFDeriv (cnf.map clauseToFrege) .falsum) (hd0 : d.extCount = 0) : FregeProof cnf := by
  rcases d with ⟨extCount, extDefs, extLen, extValid, steps, valid, nonempty, last_eq⟩
  dsimp only at hd0; subst hd0
  have hnil : extDefs = [] := List.eq_nil_of_length_eq_zero extLen; subst hnil
  have hsp := ef0StepsToFrege_spec cnf steps [] valid
  exact
    { steps := steps.map (ef0StepToFrege cnf)
      valid := hsp.1
      nonempty := by intro h; exact nonempty (List.map_eq_nil_iff.mp h)
      last_falsum := by rw [hsp.2, List.length_map]; exact last_eq }

/-- Emit a derivation of the conjunction of all clauses in `cs` from the hypotheses `cnf`. -/
def emitClauseConj {n : Nat} (cnf : CNF n) :
    ∀ (cs : List (Clause n)), (∀ c ∈ cs, c ∈ cnf) →
      (b : EFBuilder (cnf.map clauseToFrege) ([] : List (FregeFormula (n + 0)))) →
      { r : EFBuilder (cnf.map clauseToFrege) ([] : List (FregeFormula (n + 0))) × Nat //
        r.1.lines.length ≤ b.lines.length + (cs.length + 1) * g0SchemaMax ∧
        r.1.HasLine r.2 (fregeConj (cs.map clauseToFrege)) }
  | [], _, b => by
      have h1 := emitBS b csTop (fun i => Fin.elim0 i)
      refine ⟨h1.1, ?_, h1.2.2.1⟩
      have hb1 := h1.2.1
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
  | c :: rest, hsub, b => by
      have hr := emitClauseConj cnf rest (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) b
      have hvH : EFStep.isValid (cnf.map clauseToFrege) ([] : List (FregeFormula (n + 0)))
          hr.1.1.lines (.hyp (clauseToFrege c)) = true :=
        decide_eq_true (List.mem_map.mpr ⟨c, hsub c List.mem_cons_self, rfl⟩)
      let b1 := hr.1.1.push (.hyp (clauseToFrege c)) hvH
      have hC : b1.HasLine hr.1.1.lines.length (clauseToFrege c) := by
        have hs := hr.1.1.hasLine_push_self (.hyp (clauseToFrege c)) hvH
        simpa only [EFStep.formula, liftFormula_zero_self] using hs
      have hRest := hr.1.1.hasLine_push_old _ hvH hr.2.2
      let σ := sub2 (clauseToFrege c) (fregeConj (rest.map clauseToFrege))
      have r2 := emitBSMP2 b1 csConjIntro σ hr.1.1.lines.length hr.1.2 hC hRest
      refine ⟨r2.1, ?_, r2.2.2.1⟩
      have h0 := hr.2.1
      have h1 : b1.lines.length = hr.1.1.lines.length + 1 := hr.1.1.push_lines_length _ hvH
      have h2 := r2.2.1
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h0 ⊢; omega

/-- Translating a CNF refutation sequent `cnf ⊢ []` via `qToFrege` yields `(⋀ cnf) → ⊥`. -/
theorem qToFrege_cnf_goal {n : Nat} (cnf : CNF n) :
    qToFrege n (seqToForm (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []) =
      .imp (fregeConj (cnf.map clauseToFrege)) .falsum := by
  simp only [seqToForm, qToFrege, qToFrege_qConj, qDisj, List.map_map]
  congr 1; congr 1
  apply List.map_congr_left
  intro c _; exact qToFrege_fregeToQForm (clauseToFrege c)

/-- **Direction 2b (`frege_p_simulates_g0`, `[propext, Quot.sound]`):** every `G_0` refutation of
a CNF formula compiles into a Hilbert `FregeProof cnf` of linear size. -/
def fregeOfG0Refutation {n : Nat} {cnf : CNF n}
    (π : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []) : FregeProof cnf := by
  let d0 := ef0OfG0 n π
  have hd0 : d0.extCount = 0 := (ef0_p_simulates_g0 n π).1
  let sch : ClosedFregeSchema n (.imp (fregeConj (cnf.map clauseToFrege)) .falsum) :=
    qToFrege_cnf_goal cnf ▸ ClosedFregeSchema.ofEFDeriv d0 hd0
  have hConj := emitClauseConj cnf cnf (fun _ h => h) (EFBuilder.empty (cnf.map clauseToFrege) [])
  let b1 := emitClosedSchema hConj.1.1 sch (fun i => .var i)
  have hs1 := emitClosedSchema_spec hConj.1.1 sch (fun i => .var i)
  have hSubId : ∀ φ : FregeFormula n, substFormula (fun i : Fin n => FregeFormula.var i) φ = φ := by
    intro φ; induction φ with
    | var _ => rfl
    | falsum => rfl
    | imp _ _ ih1 ih2 => exact congrArg₂ FregeFormula.imp ih1 ih2
  have hImp : b1.HasLine (hConj.1.1.lines.length + sch.steps.length - 1)
      (.imp (fregeConj (cnf.map clauseToFrege)) .falsum) := by
    have h := hs1.2.1; rwa [hSubId] at h
  have hConj1 := hs1.2.2 _ _ hConj.2.2
  have hmpV : EFStep.isValid (cnf.map clauseToFrege) ([] : List (FregeFormula (n + 0))) b1.lines
      (.mp hConj.1.2 (hConj.1.1.lines.length + sch.steps.length - 1)) = true := by
    dsimp only [EFStep.isValid]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨⟨hConj1.1, hImp.1⟩, ?_⟩
    rw [hImp.2, hConj1.2]; exact decide_eq_true rfl
  let b2 := b1.push (.mp hConj.1.2 (hConj.1.1.lines.length + sch.steps.length - 1)) hmpV
  have hFalsum : b2.HasLine (b2.lines.length - 1) (liftFormula 0 .falsum) := by
    have hself := b1.hasLine_push_self _ hmpV
    have hlen : b2.lines.length - 1 = b1.lines.length := by
      rw [b1.push_lines_length]; exact Nat.add_sub_cancel _ 1
    have hf : EFStep.formula ([] : List (FregeFormula (n + 0))) b1.lines
        (.mp hConj.1.2 (hConj.1.1.lines.length + sch.steps.length - 1)) = .falsum := by
      dsimp only [EFStep.formula]; rw [hImp.2]
    rw [hlen, liftFormula_zero_self]; rwa [hf] at hself
  let dFin : EFDeriv (cnf.map clauseToFrege) .falsum :=
    b2.toDeriv rfl rfl (by
      intro hnil; have hl := b2.lines_length; rw [hnil] at hl
      have hp : b2.lines.length = b1.lines.length + 1 := b1.push_lines_length _ hmpV
      dsimp only [List.length_nil] at hl; omega) hFalsum
  exact ef0RefutationToFregeProof dFin rfl

/-- Exact linear size bound for `fregeOfG0Refutation`. -/
theorem frege_p_simulates_g0 {n : Nat} {cnf : CNF n}
    (π : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []) :
    (fregeOfG0Refutation π).size ≤ 5 * g0SchemaMax * (gDagSize π + cnf.length + 1) + g0SchemaMax + 1 := by
  dsimp only [fregeOfG0Refutation, ef0RefutationToFregeProof, FregeProof.size, EFBuilder.toDeriv]
  rw [List.length_map]
  set d0 := ef0OfG0 n π
  have hsz0 : d0.size ≤ 5 * g0SchemaMax * gDagSize π + g0SchemaMax := (ef0_p_simulates_g0 n π).2
  have hd0 : d0.extCount = 0 := (ef0_p_simulates_g0 n π).1
  have hschLen : ∀ {φ ψ : FregeFormula n} (h : φ = ψ) (s : ClosedFregeSchema n φ),
      (h ▸ s).steps.length = s.steps.length := by intro _ _ h _; cases h; rfl
  set hConj := emitClauseConj cnf cnf (fun _ h => h) (EFBuilder.empty (cnf.map clauseToFrege) [])
  have h1 : hConj.1.1.lines.length ≤ (cnf.length + 1) * g0SchemaMax := by
    simpa only [EFBuilder.empty, List.length_nil, Nat.zero_add] using hConj.2.1
  set sch : ClosedFregeSchema n (.imp (fregeConj (cnf.map clauseToFrege)) .falsum) :=
    qToFrege_cnf_goal cnf ▸ ClosedFregeSchema.ofEFDeriv d0 hd0
  have hsch : sch.steps.length = d0.steps.length := by
    dsimp only [sch]; rw [hschLen, ClosedFregeSchema.ofEFDeriv_length]
  set b1 := emitClosedSchema hConj.1.1 sch (fun i => .var i)
  have hs1 : b1.lines.length = hConj.1.1.lines.length + sch.steps.length :=
    (emitClosedSchema_spec hConj.1.1 sch (fun i => .var i)).1
  have h2 := b1.push_lines_length (.mp hConj.1.2 (hConj.1.1.lines.length + sch.steps.length - 1))
  rw [← (b1.push _ _).lines_length, h2, hs1, hsch]
  have hd0sz : d0.steps.length ≤ 5 * g0SchemaMax * gDagSize π + g0SchemaMax := by
    dsimp only [EFDeriv.size] at hsz0; omega
  rw [Nat.mul_add, Nat.mul_add]
  have hleC : (cnf.length + 1) * g0SchemaMax ≤ 5 * g0SchemaMax * cnf.length + 5 * g0SchemaMax * 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_one]
    have : cnf.length * g0SchemaMax = g0SchemaMax * cnf.length := Nat.mul_comm _ _
    have : g0SchemaMax * cnf.length ≤ 5 * g0SchemaMax * cnf.length := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

/-- **Theorem 1 (`g0_p_equiv_ef_frege`, `[propext, Quot.sound]`, choice-free):**
`G_0` (`PK`, quantifier-free DAG sequent calculus `GDAGProof 0`) is constructively polynomially
equivalent (`≡_p`) to propositional Frege (both extension-free `EFDeriv` and Hilbert `FregeProof`). -/
theorem g0_p_equiv_ef_frege :
    (∀ {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
      (d : EFDeriv hyps goal), d.extCount = 0 →
      ∃ p : GDAGProof 0 (hyps.map fregeToQForm) [fregeToQForm goal],
        gDagStepCount p ≤ 13 * d.size) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : FregeProof cnf),
      ∃ p : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
        gDagStepCount p ≤ 13 * π.size + 2) ∧
    (∀ (n : Nat) {Γ Δ : List QForm} (π : GDAGProof 0 Γ Δ),
      ∃ d : EFDeriv ([] : List (FregeFormula n)) (qToFrege n (seqToForm Γ Δ)),
        d.extCount = 0 ∧ d.size ≤ 5 * g0SchemaMax * gDagSize π + g0SchemaMax) ∧
    (∀ {n : Nat} {cnf : CNF n}
      (π : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []),
      ∃ p : FregeProof cnf,
        p.size ≤ 5 * g0SchemaMax * (gDagSize π + cnf.length + 1) + g0SchemaMax + 1) :=
  ⟨fun d hd0 => ⟨g0OfEF0 d hd0, g0_p_simulates_ef0 d hd0⟩,
   fun π => ⟨g0OfFregeProof π, g0_p_simulates_frege π⟩,
   fun n _ _ π => ⟨ef0OfG0 n π, ef0_p_simulates_g0 n π⟩,
   fun π => ⟨fregeOfG0Refutation π, frege_p_simulates_g0 π⟩⟩


/-! ## Section 4: Krajíček–Pudlák (1990) Equivalence `G_1^* ≡_p Extended Frege` -/

/-! ### Direction 1: `G_1^*` Polynomial Simulation of Extended Frege (`EF ≤_p G_1^*`) -/

/-- `fregeToQForm` ignores `liftFormula m`, since both preserve underlying variable indices. -/
theorem fregeToQForm_liftFormula {n : Nat} (m : Nat) :
    ∀ φ : FregeFormula n, fregeToQForm (liftFormula m φ) = fregeToQForm φ
  | .var _ | .falsum => rfl
  | .imp φ ψ => congrArg₂ QForm.imp (fregeToQForm_liftFormula m φ) (fregeToQForm_liftFormula m ψ)

/-- If `formulaUsesVarsLt bound φ = true` and `bound ≤ q`, then `q` does not occur free in `fregeToQForm φ`. -/
theorem usesVarQ_fregeToQForm_of_varsLt {N bound q : Nat} (hq : bound ≤ q) :
    ∀ φ : FregeFormula N, formulaUsesVarsLt bound φ = true → usesVarQ q (fregeToQForm φ) = false
  | .var v, hv => by
      have hlt : v.val < bound := of_decide_eq_true hv
      have hne : v.val ≠ q := by omega
      exact decide_eq_false hne
  | .falsum, _ => rfl
  | .imp φ ψ, hv => by
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at hv
      simp only [fregeToQForm, usesVarQ,
        usesVarQ_fregeToQForm_of_varsLt hq φ hv.1, usesVarQ_fregeToQForm_of_varsLt hq ψ hv.2]
      rfl

/-- Every base formula `φ : FregeFormula n` avoids all variables `q ≥ n`. -/
theorem usesVarQ_fregeToQForm_ge {n q : Nat} (hq : n ≤ q) :
    ∀ φ : FregeFormula n, usesVarQ q (fregeToQForm φ) = false
  | .var v => by
      have hne : v.val ≠ q := by have := v.isLt; omega
      exact decide_eq_false hne
  | .falsum => rfl
  | .imp φ ψ => by
      simp only [fregeToQForm, usesVarQ,
        usesVarQ_fregeToQForm_ge hq φ, usesVarQ_fregeToQForm_ge hq ψ]
      rfl

private theorem extDefsValid_getD {n m : Nat} :
    ∀ (idx : Nat) (defs : List (FregeFormula (n + m))) (k : Nat),
      extDefsValid n m idx defs = true → k < defs.length →
      formulaUsesVarsLt (n + idx + k) (defs.getD k .falsum) = true
  | _, [], _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | idx, φ :: rest, 0, hv, _ => by
      simp only [extDefsValid, Bool.and_eq_true] at hv
      simpa only [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some] using hv.1
  | idx, _ :: rest, k + 1, hv, hk => by
      simp only [extDefsValid, Bool.and_eq_true] at hv
      simp only [List.length_cons] at hk
      have ih := extDefsValid_getD (idx + 1) rest k hv.2 (by omega)
      have heq : n + (idx + 1) + k = n + idx + (k + 1) := by omega
      rw [heq] at ih
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using ih

/-- Quantified propositional equivalence `e_j ↔ D_j` for extension index `j`. -/
def extEqQ {n m : Nat} (extDefs : List (FregeFormula (n + m))) (j : Nat) : QForm :=
  qIff (.fvar (n + j)) (fregeToQForm (extDefs.getD j .falsum))

/-- Prefix list `[extEqQ (k-1), ..., extEqQ 0]` of the first `k` extension equations (highest index first). -/
def extCtxQ {n m : Nat} (extDefs : List (FregeFormula (n + m))) : Nat → List QForm
  | 0 => []
  | k + 1 => extEqQ extDefs k :: extCtxQ extDefs k

private theorem extEqQ_mem_extCtxQ {n m : Nat} (extDefs : List (FregeFormula (n + m))) :
    ∀ {k j : Nat}, j < k → extEqQ extDefs j ∈ extCtxQ extDefs k
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, j, hj => by
      by_cases heq : j = k
      · subst heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (extEqQ_mem_extCtxQ extDefs (by omega))

private theorem isQFree_extEqQ {n m : Nat} (extDefs : List (FregeFormula (n + m))) (j : Nat) :
    IsQFree (extEqQ extDefs j) = true := by
  have hD := isQFree_fregeToQForm (extDefs.getD j .falsum)
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hD
  simp only [extEqQ, qIff, IsQFree, noQuant, lcQ, hD.1, hD.2, Bool.and_self]

private theorem usesVarQ_extCtxQ_ge {n m : Nat} (extDefs : List (FregeFormula (n + m)))
    (hlen : extDefs.length = m) (hval : extDefsValid n m 0 extDefs = true) :
    ∀ (k : Nat), k ≤ m → ∀ c ∈ extCtxQ extDefs k, ∀ q, n + k ≤ q → usesVarQ q c = false
  | 0, _, _, hc, _, _ => False.elim (List.not_mem_nil hc)
  | k + 1, hk, c, hc, q, hq => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · have hlt : k < extDefs.length := by omega
        have hD := extDefsValid_getD 0 extDefs k hval hlt
        simp only [Nat.add_zero] at hD
        have hDu := usesVarQ_fregeToQForm_of_varsLt (q := q) (by omega) _ hD
        have hne : decide (n + k = q) = false := decide_eq_false (by omega)
        simp only [extEqQ, qIff, usesVarQ, hne, hDu, Bool.or_false]
      · exact usesVarQ_extCtxQ_ge extDefs hlen hval k (by omega) c hc' q (by omega)

private theorem efRun_getD_mem_of_lt {n m : Nat} (extDefs : List (FregeFormula (n + m))) :
    ∀ (ss : List (EFStep n m)) (prev : List (FregeFormula (n + m))) (k : Nat),
      k < prev.length →
      (efRun extDefs prev ss).getD k .falsum = prev.getD k .falsum
  | [], _, _, _ => rfl
  | s :: rest, prev, k, hk => by
      have hk1 : k < (prev ++ [s.formula extDefs prev]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [efRun, efRun_getD_mem_of_lt extDefs rest _ k hk1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private def g1StarSimEFStep {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (goalQ : QForm)
    (prev : List (FregeFormula (n + m))) (ctx : List QForm)
    (hHyps : ∀ φ ∈ hyps, fregeToQForm φ ∈ ctx)
    (hExts : ∀ j < m, extEqQ extDefs j ∈ ctx)
    (hPrev : ∀ k < prev.length, fregeToQForm (prev.getD k .falsum) ∈ ctx)
    (s : EFStep n m) (hv : s.isValid hyps extDefs prev = true) :
    { d : GStarProof 1 ctx [fregeToQForm (s.formula extDefs prev), goalQ] //
      gStarStepCount d ≤ 13 } := by
  cases s with
  | hyp φ =>
      have hmem : fregeToQForm φ ∈ ctx := hHyps φ (of_decide_eq_true hv)
      rw [EFStep.formula, fregeToQForm_liftFormula]
      exact ⟨.ax _ hmem List.mem_cons_self, by simp only [gStarStepCount]; omega⟩
  | extFwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hEq : fregeToQForm ((EFStep.extFwd i : EFStep n m).formula extDefs prev) =
          .imp (.fvar (n + i)) (fregeToQForm (extDefs.getD i .falsum)) := by
        simp only [EFStep.formula, hv.1, ↓reduceDIte, fregeToQForm]
      rw [hEq]
      let A := QForm.imp (.fvar (n + i)) (fregeToQForm (extDefs.getD i .falsum))
      let B := QForm.imp (fregeToQForm (extDefs.getD i .falsum)) (.fvar (n + i))
      have hSig : IsSigmaQ 1 (.and A B) = true :=
        isSigmaQ_mono (Nat.zero_le 1) _ (isQFree_extEqQ extDefs i)
      refine ⟨.cut (.and A B) hSig (.ax (.and A B) (hExts i hv.1) List.mem_cons_self)
        (.andL A B (.ax A List.mem_cons_self List.mem_cons_self)), ?_⟩
      simp only [gStarStepCount]; omega
  | extBwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hEq : fregeToQForm ((EFStep.extBwd i : EFStep n m).formula extDefs prev) =
          .imp (fregeToQForm (extDefs.getD i .falsum)) (.fvar (n + i)) := by
        simp only [EFStep.formula, hv.1, ↓reduceDIte, fregeToQForm]
      rw [hEq]
      let A := QForm.imp (.fvar (n + i)) (fregeToQForm (extDefs.getD i .falsum))
      let B := QForm.imp (fregeToQForm (extDefs.getD i .falsum)) (.fvar (n + i))
      have hSig : IsSigmaQ 1 (.and A B) = true :=
        isSigmaQ_mono (Nat.zero_le 1) _ (isQFree_extEqQ extDefs i)
      refine ⟨.cut (.and A B) hSig (.ax (.and A B) (hExts i hv.1) List.mem_cons_self)
        (.andL A B (.ax B (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)), ?_⟩
      simp only [gStarStepCount]; omega
  | axK φ ψ =>
      exact ⟨gStarAxK ctx [goalQ] (fregeToQForm φ) (fregeToQForm ψ),
        by simp only [gStarAxK, gStarStepCount]; omega⟩
  | axS φ ψ χ =>
      exact ⟨gStarAxS ctx [goalQ] (fregeToQForm φ) (fregeToQForm ψ) (fregeToQForm χ),
        by simp only [gStarAxS, gStarStepCount]; omega⟩
  | axDN φ =>
      exact ⟨gStarAxDN ctx [goalQ] (fregeToQForm φ),
        by simp only [gStarAxDN, gStarStepCount]; omega⟩
  | mp i j =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hi, hj⟩, hm⟩
      cases hget : prev.getD j .falsum with
      | var _ | falsum => rw [hget] at hm; exact Bool.noConfusion hm
      | imp A B =>
          rw [hget] at hm
          have hAi : prev.getD i .falsum = A := of_decide_eq_true hm
          have hmemI : fregeToQForm A ∈ ctx := hAi ▸ hPrev i hi
          have hmemJ : .imp (fregeToQForm A) (fregeToQForm B) ∈ ctx := by
            have := hPrev j hj; rwa [hget] at this
          have hSig : IsSigmaQ 1 (.imp (fregeToQForm A) (fregeToQForm B)) = true :=
            isSigmaQ_mono (Nat.zero_le 1) _ (isQFree_fregeToQForm (.imp A B))
          have hF : fregeToQForm ((EFStep.mp i j : EFStep n m).formula extDefs prev) =
              fregeToQForm B := by simp only [EFStep.formula, hget]
          rw [hF]
          refine ⟨.cut (.imp (fregeToQForm A) (fregeToQForm B)) hSig
            (.ax _ hmemJ List.mem_cons_self)
            (.impL (fregeToQForm A) (fregeToQForm B)
              (.ax _ hmemI List.mem_cons_self)
              (.ax _ List.mem_cons_self List.mem_cons_self)), ?_⟩
          simp only [gStarStepCount]; omega

private def g1StarSimEFSteps {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (goal : FregeFormula n) :
    (ss : List (EFStep n m)) → (prev : List (FregeFormula (n + m))) → (ctx : List QForm) →
    (∀ φ ∈ hyps, fregeToQForm φ ∈ ctx) →
    (∀ j < m, extEqQ extDefs j ∈ ctx) →
    (∀ k < prev.length, fregeToQForm (prev.getD k .falsum) ∈ ctx) →
    efStepsValid hyps extDefs prev ss = true →
    (goalIdx : Nat) → goalIdx < prev.length + ss.length →
    (efRun extDefs prev ss).getD goalIdx .falsum = liftFormula m goal →
    { d : GStarProof 1 ctx [fregeToQForm goal] // gStarStepCount d ≤ 14 * ss.length + 1 }
  | [], prev, ctx, _, _, hPrev, _, goalIdx, hidx, heq => by
      simp only [efRun, List.length_nil, Nat.add_zero] at hidx heq
      have hmem : fregeToQForm goal ∈ ctx := by
        have := hPrev goalIdx hidx; rwa [heq, fregeToQForm_liftFormula] at this
      exact ⟨.ax _ hmem List.mem_cons_self, by simp only [gStarStepCount, List.length_nil]; omega⟩
  | s :: rest, prev, ctx, hHyps, hExts, hPrev, hval, goalIdx, hidx, heq => by
      simp only [efStepsValid, Bool.and_eq_true] at hval
      let F := fregeToQForm (s.formula extDefs prev)
      have dStep := g1StarSimEFStep hyps extDefs (fregeToQForm goal) prev ctx hHyps hExts hPrev s hval.1
      let prev1 := prev ++ [s.formula extDefs prev]
      have hPrev1 : ∀ k < prev1.length, fregeToQForm (prev1.getD k .falsum) ∈ F :: ctx := by
        intro k hk
        simp only [prev1, List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · simp only [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact List.mem_cons_of_mem _ (by simpa only [List.getD_eq_getElem?_getD] using hPrev k hlt)
        · have heq' : k = prev.length := by omega
          subst heq'
          simp only [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact List.mem_cons_self
      have hidx1 : goalIdx < prev1.length + rest.length := by
        simp only [prev1, List.length_append, List.length_singleton, List.length_cons] at hidx ⊢; omega
      have dRest := g1StarSimEFSteps hyps extDefs goal rest prev1 (F :: ctx)
        (fun φ hφ => List.mem_cons_of_mem _ (hHyps φ hφ))
        (fun j hj => List.mem_cons_of_mem _ (hExts j hj))
        hPrev1 hval.2 goalIdx hidx1 heq
      have hSig : IsSigmaQ 1 F = true := isSigmaQ_mono (Nat.zero_le 1) F (isQFree_fregeToQForm _)
      refine ⟨.cut F hSig dStep.1 dRest.1, ?_⟩
      simp only [gStarStepCount, List.length_cons]
      have := dStep.2; have := dRest.2; omega

private theorem hasSigmaRank1_and (φ ψ : QForm) :
    hasSigmaRank 1 (.and φ ψ) = (hasSigmaRank 1 φ && hasSigmaRank 1 ψ) := rfl
private theorem hasPiRank1_and (φ ψ : QForm) :
    hasPiRank 1 (.and φ ψ) = (hasPiRank 1 φ && hasPiRank 1 ψ) := rfl
private theorem hasSigmaRank1_or (φ ψ : QForm) :
    hasSigmaRank 1 (.or φ ψ) = (hasSigmaRank 1 φ && hasSigmaRank 1 ψ) := rfl
private theorem hasPiRank1_or (φ ψ : QForm) :
    hasPiRank 1 (.or φ ψ) = (hasPiRank 1 φ && hasPiRank 1 ψ) := rfl
private theorem hasSigmaRank1_imp (φ ψ : QForm) :
    hasSigmaRank 1 (.imp φ ψ) = (hasPiRank 1 φ && hasSigmaRank 1 ψ) := rfl
private theorem hasPiRank1_imp (φ ψ : QForm) :
    hasPiRank 1 (.imp φ ψ) = (hasSigmaRank 1 φ && hasPiRank 1 ψ) := rfl
private theorem hasSigmaRank1_ex (body : QForm) :
    hasSigmaRank 1 (.ex body) = hasSigmaRank 1 body := rfl
private theorem hasSigmaRank1_bvar (k : Nat) : hasSigmaRank 1 (.bvar k) = true := rfl
private theorem hasPiRank1_bvar (k : Nat) : hasPiRank 1 (.bvar k) = true := rfl

private def g1StarElimExts {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (goal : FregeFormula n)
    (hlen : extDefs.length = m) (hval : extDefsValid n m 0 extDefs = true) :
    ∀ (k : Nat), k ≤ m →
      (d : GStarProof 1 (extCtxQ extDefs k ++ hyps.map fregeToQForm) [fregeToQForm goal]) →
      { d' : GStarProof 1 (hyps.map fregeToQForm) [fregeToQForm goal] //
        gStarStepCount d' ≤ gStarStepCount d + 8 * k }
  | 0, _, d => ⟨d, by simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _⟩
  | k + 1, hk, d => by
      let D := fregeToQForm (extDefs.getD k .falsum)
      let body := qIff (.bvar 0) D
      let rest := extCtxQ extDefs k ++ hyps.map fregeToQForm
      have hDqf : IsQFree D = true := isQFree_fregeToQForm _
      have hDlc : lcQ 0 D = true := (by simpa only [IsQFree, Bool.and_eq_true] using hDqf : _ ∧ _).2
      have hOpenVar : openQ 0 (.fvar (n + k)) body = extEqQ extDefs k := by
        simp only [body, extEqQ, qIff, openQ, ↓reduceIte, openQ_id_of_lcQ (Nat.le_refl 0) _ D hDlc, D]
      have hOpenD : openQ 0 D body = qIff D D := by
        simp only [body, qIff, openQ, ↓reduceIte, openQ_id_of_lcQ (Nat.le_refl 0) _ D hDlc]
      have hFresh : freshForSeq (n + k) rest [fregeToQForm goal] body = true := by
        have hDu : usesVarQ (n + k) D = false := by
          have hlt : k < extDefs.length := by omega
          have hDv := extDefsValid_getD 0 extDefs k hval hlt
          simp only [Nat.add_zero] at hDv
          exact usesVarQ_fregeToQForm_of_varsLt (Nat.le_refl _) _ hDv
        simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · rw [usesVarQ_extCtxQ_ge extDefs hlen hval k (by omega) c hc1 (n + k) (Nat.le_refl _)]
            exact Bool.false_ne_true
          · rcases List.mem_map.mp hc2 with ⟨φ, _, rfl⟩
            rw [usesVarQ_fregeToQForm_ge (by omega) φ]; exact Bool.false_ne_true
        · intro c hc
          rcases List.mem_singleton.mp hc with rfl
          rw [usesVarQ_fregeToQForm_ge (by omega) goal]; exact Bool.false_ne_true
        · simp only [body, qIff, usesVarQ, hDu, Bool.or_false]
      have hSig : IsSigmaQ 1 (.ex body) = true := by
        have hDlc1 : lcQ 1 D = true := lcQ_mono (Nat.zero_le 1) D hDlc
        have hBlc1 : lcQ 1 body = true := by
          simp only [body, qIff, lcQ, hDlc1, Bool.and_self]; rfl
        have h1 : hasSigmaRank 1 D = true :=
          (by simpa only [IsSigmaQ, Bool.and_eq_true] using isSigmaQ_mono (Nat.zero_le 1) D hDqf : _ ∧ _).1
        have h2 : hasPiRank 1 D = true :=
          (by simpa only [IsPiQ, Bool.and_eq_true] using isPiQ_mono (Nat.zero_le 1) D hDqf : _ ∧ _).1
        simp only [IsSigmaQ, hasSigmaRank1_ex, lcQ, hBlc1, Bool.and_true]
        simp only [body, qIff, hasSigmaRank1_and, hasSigmaRank1_imp, hasSigmaRank1_bvar,
          hasPiRank1_bvar, h1, h2, Bool.and_self]
      let d' : GStarProof 1 (extEqQ extDefs k :: rest) [fregeToQForm goal] := d
      let dExL : GStarProof 1 (.ex body :: rest) [fregeToQForm goal] :=
        .exL body (n + k) hFresh (hOpenVar.symm ▸ d')
      let dExR : GStarProof 1 rest [.ex body, fregeToQForm goal] :=
        .exR body D hDqf (hOpenD.symm ▸ gStarIffRefl rest [fregeToQForm goal] D)
      let dCut : GStarProof 1 rest [fregeToQForm goal] := .cut (.ex body) hSig dExR dExL
      have hrec := g1StarElimExts hyps extDefs goal hlen hval k (by omega) dCut
      refine ⟨hrec.1, ?_⟩
      have hcastL : ∀ {f₁ f₂ : QForm} (h : f₁ = f₂) (p : GStarProof 1 (f₁ :: rest) [fregeToQForm goal]),
          gStarStepCount (h ▸ p) = gStarStepCount p := by intro _ _ h _; cases h; rfl
      have hcastR : ∀ {f₁ f₂ : QForm} (h : f₁ = f₂) (p : GStarProof 1 rest [f₁, fregeToQForm goal]),
          gStarStepCount (h ▸ p) = gStarStepCount p := by intro _ _ h _; cases h; rfl
      have hCutSz : gStarStepCount dCut = gStarStepCount d + 8 := by
        have h1 : gStarStepCount (hOpenVar.symm ▸ d') = gStarStepCount d := hcastL hOpenVar.symm d'
        have h2 : gStarStepCount (hOpenD.symm ▸ gStarIffRefl (i := 1) rest [fregeToQForm goal] D) = 5 := by
          rw [hcastR]; rfl
        have hd : gStarStepCount dCut = (5 + 1) + (gStarStepCount (hOpenVar.symm ▸ d') + 1) + 1 := by
          simp only [dCut, dExR, dExL, gStarStepCount, h2]
        rw [h1] at hd; omega
      exact Nat.le_trans hrec.2 (by rw [hCutSz]; omega)

/-- **Krajíček–Pudlák (1990) Forward Simulation (`EF ≤_p G_1^*`, `[propext, Quot.sound]`):**
compiles any Extended Frege derivation `d : EFDeriv hyps goal` (with arbitrary acyclic extension
definitions `e_j ↔ D_j`) into a tree-like `G_1^*` (`GStarProof 1`) derivation with strictly linear
step count `gStarStepCount ≤ 14 * d.size + 1`. -/
def g1StarOfEF {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (d : EFDeriv hyps goal) :
    GStarProof 1 (hyps.map fregeToQForm) [fregeToQForm goal] :=
  let ctx0 := extCtxQ d.extDefs d.extCount ++ hyps.map fregeToQForm
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  have hSim := g1StarSimEFSteps hyps d.extDefs goal d.steps [] ctx0
    (fun φ hφ => List.mem_append_right _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩))
    (fun j hj => List.mem_append_left _ (extEqQ_mem_extCtxQ d.extDefs hj))
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    d.valid (d.steps.length - 1) (by simp only [List.length_nil, Nat.zero_add]; omega) d.last_eq
  (g1StarElimExts hyps d.extDefs goal d.extLen d.extValid d.extCount (Nat.le_refl _) hSim.1).1

/-- Linear tree-like `G_1^*` step-count bound for `g1StarOfEF` (`gStarStepCount ≤ 14 * d.size + 1`). -/
theorem g1Star_p_simulates_ef {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (d : EFDeriv hyps goal) :
    gStarStepCount (g1StarOfEF d) ≤ 14 * d.size + 1 := by
  dsimp only [g1StarOfEF, EFDeriv.size]
  set ctx0 := extCtxQ d.extDefs d.extCount ++ hyps.map fregeToQForm
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  set hSim := g1StarSimEFSteps hyps d.extDefs goal d.steps [] ctx0
    (fun φ hφ => List.mem_append_right _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩))
    (fun j hj => List.mem_append_left _ (extEqQ_mem_extCtxQ d.extDefs hj))
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    d.valid (d.steps.length - 1) (by simp only [List.length_nil, Nat.zero_add]; omega) d.last_eq
  have h1 := (g1StarElimExts hyps d.extDefs goal d.extLen d.extValid d.extCount (Nat.le_refl _) hSim.1).2
  have h2 := hSim.2
  omega

private def castG1StarBot {n : Nat} {l₁ l₂ : List QForm} (h : l₁ = l₂)
    (p : GStarProof 1 l₁ [fregeToQForm (FregeFormula.falsum : FregeFormula n)]) :
    GStarProof 1 l₂ [.bot] :=
  h ▸ p

private theorem gStarStepCount_castG1StarBot {n : Nat} {l₁ l₂ : List QForm} (h : l₁ = l₂)
    (p : GStarProof 1 l₁ [fregeToQForm (FregeFormula.falsum : FregeFormula n)]) :
    gStarStepCount (castG1StarBot h p) = gStarStepCount p := by
  cases h; rfl

/-- Compile any Extended Frege CNF refutation `π : EFProof cnf` into a tree-like `G_1^*` refutation. -/
def g1StarOfEFProof {n : Nat} {cnf : CNF n} (π : EFProof cnf) :
    GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [] :=
  .cut .bot rfl (castG1StarBot (map_clause_fregeToQForm cnf) (g1StarOfEF π)) (.botL List.mem_cons_self)

/-- Linear tree-like `G_1^*` step-count bound for `g1StarOfEFProof` (`gStarStepCount ≤ 14 * π.size + 3`). -/
theorem g1Star_p_simulates_efProof {n : Nat} {cnf : CNF n} (π : EFProof cnf) :
    gStarStepCount (g1StarOfEFProof π) ≤ 14 * π.size + 3 := by
  dsimp only [g1StarOfEFProof, gStarStepCount, EFProof.size]
  rw [gStarStepCount_castG1StarBot]
  have h1 : gStarStepCount (g1StarOfEF π) ≤ 14 * EFDeriv.size π + 1 := g1Star_p_simulates_ef π
  omega

/-! ### Section 4b: Extended Frege Witnessing Primitives (`EFState`, `WitVal`, Guarded Congruence, MUX) -/

/-- Monotone variable-space embedding `FregeFormula N₁ → FregeFormula N₂` for `N₁ ≤ N₂`. -/
def liftF {N₁ N₂ : Nat} (h : N₁ ≤ N₂) : FregeFormula N₁ → FregeFormula N₂
  | .var v => .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt h⟩
  | .falsum => .falsum
  | .imp φ ψ => .imp (liftF h φ) (liftF h ψ)

/-- Identity law for `liftF`. -/
theorem liftF_refl {N : Nat} : ∀ φ : FregeFormula N, liftF (Nat.le_refl N) φ = φ
  | .var _ | .falsum => rfl
  | .imp φ ψ => congrArg₂ FregeFormula.imp (liftF_refl φ) (liftF_refl ψ)

/-- Composition law for `liftF`. -/
theorem liftF_comp {N₁ N₂ N₃ : Nat} (h₁ : N₁ ≤ N₂) (h₂ : N₂ ≤ N₃) :
    ∀ φ : FregeFormula N₁, liftF h₂ (liftF h₁ φ) = liftF (Nat.le_trans h₁ h₂) φ
  | .var _ | .falsum => rfl
  | .imp φ ψ => congrArg₂ FregeFormula.imp (liftF_comp h₁ h₂ φ) (liftF_comp h₁ h₂ ψ)

private theorem liftF_liftFormula {n m₁ m₂ : Nat} (h : n + m₁ ≤ n + m₂) :
    ∀ φ : FregeFormula n, liftF h (liftFormula m₁ φ) = liftFormula m₂ φ
  | .var _ | .falsum => rfl
  | .imp φ ψ => congrArg₂ FregeFormula.imp (liftF_liftFormula h φ) (liftF_liftFormula h ψ)

private theorem formulaUsesVarsLt_liftF {N₁ N₂ k : Nat} (h : N₁ ≤ N₂) :
    ∀ φ : FregeFormula N₁, formulaUsesVarsLt k (liftF h φ) = formulaUsesVarsLt k φ
  | .var _ | .falsum => rfl
  | .imp φ ψ => by
      simp only [liftF, formulaUsesVarsLt, formulaUsesVarsLt_liftF h φ, formulaUsesVarsLt_liftF h ψ]

private theorem formulaUsesVarsLt_self {N : Nat} : ∀ φ : FregeFormula N, formulaUsesVarsLt N φ = true
  | .var v => decide_eq_true v.isLt
  | .falsum => rfl
  | .imp φ ψ => by
      simp only [formulaUsesVarsLt, formulaUsesVarsLt_self φ, formulaUsesVarsLt_self ψ, Bool.and_self]

private def liftStep {n m₁ m₂ : Nat} (hm : m₁ ≤ m₂) : EFStep n m₁ → EFStep n m₂
  | .hyp φ => .hyp φ
  | .extFwd i => .extFwd i
  | .extBwd i => .extBwd i
  | .axK φ ψ => .axK (liftF (by omega) φ) (liftF (by omega) ψ)
  | .axS φ ψ χ => .axS (liftF (by omega) φ) (liftF (by omega) ψ) (liftF (by omega) χ)
  | .axDN φ => .axDN (liftF (by omega) φ)
  | .mp i j => .mp i j

private theorem extDefsValid_append_one {n m : Nat} (defF : FregeFormula (n + m)) :
    ∀ (idx : Nat) (defs : List (FregeFormula (n + m))),
      extDefsValid n m idx defs = true →
      idx + defs.length = m →
      extDefsValid n (m + 1) idx (defs.map (liftF (by omega)) ++ [liftF (by omega) defF]) = true
  | idx, [], _, hlen => by
      simp only [List.length_nil, Nat.add_zero] at hlen
      simp only [List.map_nil, List.nil_append, extDefsValid, Bool.and_true, formulaUsesVarsLt_liftF]
      rw [hlen]; exact formulaUsesVarsLt_self defF
  | idx, φ :: rest, hv, hlen => by
      simp only [extDefsValid, Bool.and_eq_true] at hv
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, List.cons_append, extDefsValid, Bool.and_eq_true, formulaUsesVarsLt_liftF]
      exact ⟨hv.1, extDefsValid_append_one defF (idx + 1) rest hv.2 (by omega)⟩

private theorem liftF_getD {N₁ N₂ : Nat} (h : N₁ ≤ N₂) (xs : List (FregeFormula N₁)) (i : Nat) :
    (xs.map (liftF h)).getD i .falsum = liftF h (xs.getD i .falsum) := by
  by_cases hi : i < xs.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  · have hge : xs.length ≤ i := by omega
    have hge' : (xs.map (liftF h)).length ≤ i := by simp only [List.length_map]; exact hge
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, List.getElem?_eq_none hge',
      Option.getD_none, liftF]

private theorem efStep_lift_spec {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (defF : FregeFormula (n + m))
    (hlen : extDefs.length = m) (prev : List (FregeFormula (n + m))) (s : EFStep n m)
    (hv : s.isValid hyps extDefs prev = true) :
    let extDefs' := extDefs.map (liftF (by omega : n + m ≤ n + (m + 1))) ++ [liftF (by omega) defF]
    let s' := liftStep (by omega : m ≤ m + 1) s
    s'.isValid hyps extDefs' (prev.map (liftF (by omega))) = true ∧
    s'.formula extDefs' (prev.map (liftF (by omega))) =
      liftF (by omega) (s.formula extDefs prev) := by
  dsimp only
  have hle : n + m ≤ n + (m + 1) := by omega
  have hExtGet : ∀ i < m, (extDefs.map (liftF hle) ++ [liftF hle defF]).getD i .falsum =
      liftF hle (extDefs.getD i .falsum) := fun i hi => by
    have hi' : i < (extDefs.map (liftF hle)).length := by simp only [List.length_map, hlen]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD, liftF_getD]
  cases s with
  | hyp φ => exact ⟨hv, by simp only [liftStep, EFStep.formula, liftF_liftFormula]⟩
  | extFwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi1 : i < m + 1 := by omega
      exact ⟨by simp only [liftStep, EFStep.isValid, List.length_append, List.length_map,
          List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩,
        by simp only [liftStep, EFStep.formula, hv.1, hi1, ↓reduceDIte, liftF, hExtGet i hv.1]⟩
  | extBwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi1 : i < m + 1 := by omega
      exact ⟨by simp only [liftStep, EFStep.isValid, List.length_append, List.length_map,
          List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩,
        by simp only [liftStep, EFStep.formula, hv.1, hi1, ↓reduceDIte, liftF, hExtGet i hv.1]⟩
  | axK _ _ | axS _ _ _ | axDN _ => exact ⟨rfl, rfl⟩
  | mp i j =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hi, hj⟩, hm⟩
      cases hget : prev.getD j .falsum with
      | var _ | falsum => rw [hget] at hm; exact Bool.noConfusion hm
      | imp A B =>
          rw [hget] at hm
          have hAi : prev.getD i .falsum = A := of_decide_eq_true hm
          have hget' : (prev.map (liftF hle)).getD j .falsum = .imp (liftF hle A) (liftF hle B) := by
            rw [liftF_getD, hget]; rfl
          have hgetI' : (prev.map (liftF hle)).getD i .falsum = liftF hle A := by
            rw [liftF_getD, hAi]
          exact ⟨by simp only [liftStep, EFStep.isValid, List.length_map, hi, hj, decide_true,
              Bool.true_and, hget', hgetI'],
            by simp only [liftStep, EFStep.formula, hget', hget]⟩

private theorem efStepsValid_lift {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (defF : FregeFormula (n + m))
    (hlen : extDefs.length = m) :
    ∀ (ss : List (EFStep n m)) (prev : List (FregeFormula (n + m))),
      efStepsValid hyps extDefs prev ss = true →
      let hle : n + m ≤ n + (m + 1) := by omega
      let extDefs' := extDefs.map (liftF hle) ++ [liftF hle defF]
      efStepsValid hyps extDefs' (prev.map (liftF hle)) (ss.map (liftStep (by omega))) = true ∧
      efRun extDefs' (prev.map (liftF hle)) (ss.map (liftStep (by omega))) =
        (efRun extDefs prev ss).map (liftF hle)
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: rest, prev, hv => by
      simp only [efStepsValid, Bool.and_eq_true] at hv
      have hst := efStep_lift_spec hyps extDefs defF hlen prev s hv.1
      have hrec := efStepsValid_lift hyps extDefs defF hlen rest (prev ++ [s.formula extDefs prev]) hv.2
      simp only [List.map_append, List.map_singleton] at hrec
      simp only [List.map_cons, efStepsValid, efRun, hst.1, hst.2, Bool.true_and]
      exact hrec

/-- Stateful Extended Frege builder carrying dynamic extension definitions and derived lines. -/
structure EFState (n : Nat) where
  m : Nat
  extDefs : List (FregeFormula (n + m))
  extLen : extDefs.length = m
  extValid : extDefsValid n m 0 extDefs = true
  b : EFBuilder ([] : List (FregeFormula n)) extDefs

/-- Empty initial `EFState` over `n` base propositional variables. -/
def EFState.init (n : Nat) : EFState n :=
  ⟨0, [], rfl, rfl, EFBuilder.empty [] []⟩

/-- Line membership predicate lifted to `EFState`. -/
def EFState.HasLine {n : Nat} (st : EFState n) (i : Nat) (φ : FregeFormula (n + st.m)) : Prop :=
  st.b.HasLine i φ

/-- Replace the builder component of `st` while keeping the same extension definitions. -/
def EFState.withB {n : Nat} (st : EFState n)
    (b' : EFBuilder ([] : List (FregeFormula n)) st.extDefs) : EFState n :=
  ⟨st.m, st.extDefs, st.extLen, st.extValid, b'⟩

private def EFState.liftExt {n : Nat} (st : EFState n) (defF : FregeFormula (n + st.m)) : EFState n :=
  let hle : n + st.m ≤ n + (st.m + 1) := by omega
  let extDefs' := st.extDefs.map (liftF hle) ++ [liftF hle defF]
  have hspec := efStepsValid_lift [] st.extDefs defF st.extLen st.b.steps [] st.b.valid
  { m := st.m + 1
    extDefs := extDefs'
    extLen := by simp only [extDefs', List.length_append, List.length_map, List.length_singleton, st.extLen]
    extValid := extDefsValid_append_one defF 0 st.extDefs st.extValid (by rw [Nat.zero_add, st.extLen])
    b := { steps := st.b.steps.map (liftStep (by omega))
           lines := st.b.lines.map (liftF hle)
           valid := hspec.1
           lines_eq := by rw [st.b.lines_eq, ← hspec.2]; rfl } }

private theorem EFState.liftExt_m {n : Nat} (st : EFState n) (defF : FregeFormula (n + st.m)) :
    (st.liftExt defF).m = st.m + 1 := rfl

private theorem EFState.liftExt_lines_len {n : Nat} (st : EFState n) (defF : FregeFormula (n + st.m)) :
    (st.liftExt defF).b.lines.length = st.b.lines.length := by
  simp only [EFState.liftExt, List.length_map]

private theorem EFState.liftExt_hasLine {n : Nat} (st : EFState n) (defF : FregeFormula (n + st.m))
    {i : Nat} {φ : FregeFormula (n + st.m)} (hi : st.HasLine i φ) :
    (st.liftExt defF).HasLine i (liftF (by rw [EFState.liftExt_m]; omega) φ) := by
  refine ⟨by simp only [EFState.liftExt, List.length_map]; exact hi.1, ?_⟩
  simp only [EFState.liftExt, liftF_getD, hi.2]

/-- Biconditional connective `(a → b) ∧ (b → a)` in `FregeFormula N`. -/
def fregeIff {N : Nat} (a b : FregeFormula N) : FregeFormula N :=
  fregeAnd (.imp a b) (.imp b a)

/-- If-then-else connective `(p → t) ∧ (¬p → f)` in `FregeFormula N`. -/
def fregeIte {N : Nat} (p t f : FregeFormula N) : FregeFormula N :=
  fregeAnd (.imp p t) (.imp p.neg f)

/-- `liftF` commutes with negation. -/
theorem liftF_neg {N₁ N₂ : Nat} (h : N₁ ≤ N₂) (φ : FregeFormula N₁) :
    liftF h φ.neg = (liftF h φ).neg := rfl

/-- `liftF` commutes with conjunction. -/
theorem liftF_fregeAnd {N₁ N₂ : Nat} (h : N₁ ≤ N₂) (φ ψ : FregeFormula N₁) :
    liftF h (fregeAnd φ ψ) = fregeAnd (liftF h φ) (liftF h ψ) := rfl

/-- `liftF` commutes with disjunction. -/
theorem liftF_fregeOr {N₁ N₂ : Nat} (h : N₁ ≤ N₂) (φ ψ : FregeFormula N₁) :
    liftF h (fregeOr φ ψ) = fregeOr (liftF h φ) (liftF h ψ) := rfl

/-- `liftF` commutes with biconditional. -/
theorem liftF_fregeIff {N₁ N₂ : Nat} (h : N₁ ≤ N₂) (φ ψ : FregeFormula N₁) :
    liftF h (fregeIff φ ψ) = fregeIff (liftF h φ) (liftF h ψ) := rfl

/-- `liftF` distributes over `fregeConj`. -/
theorem liftF_fregeConj {N₁ N₂ : Nat} (h : N₁ ≤ N₂) :
    ∀ fs : List (FregeFormula N₁), liftF h (fregeConj fs) = fregeConj (fs.map (liftF h))
  | [] => rfl
  | f :: rest => by
      simp only [fregeConj, List.map_cons, liftF_fregeAnd, liftF_fregeConj h rest]

/-- `liftF` distributes over `fregeDisj`. -/
theorem liftF_fregeDisj {N₁ N₂ : Nat} (h : N₁ ≤ N₂) :
    ∀ fs : List (FregeFormula N₁), liftF h (fregeDisj fs) = fregeDisj (fs.map (liftF h))
  | [] => rfl
  | f :: rest => by
      simp only [fregeDisj, List.map_cons, liftF_fregeOr, liftF_fregeDisj h rest]

private def csIffRefl := mkSch1 (fregeIff v0 v0)
/-- Reusable closed schema for biconditional symmetry `(v0 ↔ v1) → (v1 ↔ v0)`. -/
def csIffSymm := mkSch2 (.imp (fregeIff v0 v1) (fregeIff v1 v0))
private def csIffNeg := mkSch2 (.imp (fregeIff v0 v1) (fregeIff (fNeg v0) (fNeg v1)))
/-- Reusable closed schema for biconditional congruence over conjunction. -/
def csIffAnd :=
  mkSch4 (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff (fregeAnd v0 v2) (fregeAnd v1 v3))))
/-- Reusable closed schema for biconditional congruence over disjunction. -/
def csIffOr :=
  mkSch4 (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff (fregeOr v0 v2) (fregeOr v1 v3))))
private def csIffImp :=
  mkSch4 (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff (.imp v0 v2) (.imp v1 v3))))
private def csGuardMP1 := mkSch3 (.imp (.imp v1 v2) (.imp (.imp v0 v1) (.imp v0 v2)))
private def csGuardMP2 := mkSch4 (.imp (.imp v1 (.imp v2 v3)) (.imp (.imp v0 v1) (.imp (.imp v0 v2) (.imp v0 v3))))
private def csIteTrue := mkSch4 (.imp (fregeIff v3 (fregeIte v0 v1 v2)) (.imp v0 (fregeIff v1 v3)))
private def csIteFalse := mkSch4 (.imp (fregeIff v3 (fregeIte v0 v1 v2)) (.imp (fNeg v0) (fregeIff v2 v3)))
private def csCases := mkSch2 (.imp (.imp v0 v1) (.imp (.imp (fNeg v0) v1) v1))
private def csGuardSeqL :=
  mkSch4 (.imp (.imp v0 (fregeIff v1 v2)) (.imp (.imp v0 (.imp v1 v3)) (.imp v0 (.imp v2 v3))))
private def csGuardSeqR :=
  mkSch4 (.imp (.imp v0 (fregeIff v2 v3)) (.imp (.imp v0 (.imp v1 v2)) (.imp v0 (.imp v1 v3))))

/-- Uniform constant upper bound on the step overhead of each `G_1^*` witnessing schema. -/
def g1SchemaMax : Nat := g0SchemaMax + 6

/-- Monotonicity relation `g0SchemaMax + 6 ≤ g1SchemaMax`. -/
theorem g0_le_g1SchemaMax : g0SchemaMax + 6 ≤ g1SchemaMax := Nat.le_refl _

/-- Bound any compiled `BoundedSchema`'s step count (`+ 5`) by `g1SchemaMax`. -/
theorem g1Schema_le {k : Nat} {φ : FregeFormula k} (bs : BoundedSchema k φ) :
    bs.sch.steps.length + 5 ≤ g1SchemaMax := by
  have := bs.hlen; dsimp only [g1SchemaMax, g0SchemaMax]; omega

/-- Result bundle returned by `EFState.allocExt`. -/
structure AllocExtRes {n : Nat} (st : EFState n) (defF : FregeFormula (n + st.m)) where
  st' : EFState n
  idx : Nat
  hm : st'.m = st.m + 1
  hlen : st'.b.lines.length ≤ st.b.lines.length + g1SchemaMax
  hiff : st'.HasLine idx (fregeIff (.var ⟨n + st.m, by rw [hm]; omega⟩)
    (liftF (by rw [hm]; omega) defF))
  hold : ∀ j ψ, st.HasLine j ψ → st'.HasLine j (liftF (by rw [hm]; omega) ψ)

/-- Allocate a fresh extension variable `e ↔ defF` in `st` and derive its biconditional. -/
def EFState.allocExt {n : Nat} (st : EFState n) (defF : FregeFormula (n + st.m)) :
    AllocExtRes st defF := by
  let st1 := st.liftExt defF
  have hm1 : st1.m = st.m + 1 := rfl
  have hle : n + st.m ≤ n + st1.m := by rw [hm1]; omega
  have hLen1 : st1.extDefs.length = st.m + 1 := st1.extLen
  have hlt1 : st.m < st1.m := by rw [hm1]; omega
  have hGetLast : st1.extDefs.getD st.m .falsum = liftF hle defF := by
    have hlt : (st.extDefs.map (liftF (by omega : n + st.m ≤ n + (st.m + 1)))).length = st.m := by
      simp only [List.length_map, st.extLen]
    simp only [st1, EFState.liftExt, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq hlt), hlt, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  have hvFwd : EFStep.isValid ([] : List (FregeFormula n)) st1.extDefs st1.b.lines (.extFwd st.m) = true := by
    simp only [EFStep.isValid, hLen1, hm1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  let b2 := st1.b.push (.extFwd st.m) hvFwd
  have hFwd : b2.HasLine st1.b.lines.length
      (.imp (.var ⟨n + st.m, by rw [hm1]; omega⟩) (liftF hle defF)) := by
    have hs := st1.b.hasLine_push_self (.extFwd st.m) hvFwd
    have hf : (EFStep.extFwd st.m : EFStep n st1.m).formula st1.extDefs st1.b.lines =
        .imp (.var ⟨n + st.m, by rw [hm1]; omega⟩) (liftF hle defF) := by
      simp only [EFStep.formula, hlt1, ↓reduceDIte, hGetLast]
    change (st1.b.push (.extFwd st.m) hvFwd).HasLine _ _; rwa [hf] at hs
  have hvBwd : EFStep.isValid ([] : List (FregeFormula n)) st1.extDefs b2.lines (.extBwd st.m) = true := by
    simp only [EFStep.isValid, hLen1, hm1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  let b3 := b2.push (.extBwd st.m) hvBwd
  have hBwd : b3.HasLine b2.lines.length
      (.imp (liftF hle defF) (.var ⟨n + st.m, by rw [hm1]; omega⟩)) := by
    have hs := b2.hasLine_push_self (.extBwd st.m) hvBwd
    have hf : (EFStep.extBwd st.m : EFStep n st1.m).formula st1.extDefs b2.lines =
        .imp (liftF hle defF) (.var ⟨n + st.m, by rw [hm1]; omega⟩) := by
      simp only [EFStep.formula, hlt1, ↓reduceDIte, hGetLast]
    change (b2.push (.extBwd st.m) hvBwd).HasLine _ _; rwa [hf] at hs
  have hFwd3 : b3.HasLine st1.b.lines.length
      (.imp (.var ⟨n + st.m, by rw [hm1]; omega⟩) (liftF hle defF)) :=
    b2.hasLine_push_old _ hvBwd hFwd
  let σ := sub2 (.imp (.var ⟨n + st.m, by rw [hm1]; omega⟩) (liftF hle defF))
    (.imp (liftF hle defF) (.var ⟨n + st.m, by rw [hm1]; omega⟩))
  have r4 := emitBSMP2 b3 csConjIntro σ st1.b.lines.length b2.lines.length hFwd3 hBwd
  have h01 := g0_le_g1SchemaMax
  refine ⟨st1.withB r4.1.1, r4.1.2, hm1, ?_, r4.2.2.1, ?_⟩
  · have h1 : st1.b.lines.length = st.b.lines.length := st.liftExt_lines_len defF
    have h2 : b2.lines.length = st1.b.lines.length + 1 := st1.b.push_lines_length (.extFwd st.m) hvFwd
    have h3 : b3.lines.length = b2.lines.length + 1 := b2.push_lines_length (.extBwd st.m) hvBwd
    have h4 := r4.2.1
    dsimp only [EFState.withB]; omega
  · intro j ψ hj
    have h1 := st.liftExt_hasLine defF hj
    exact r4.2.2.2 j _ (b2.hasLine_push_old _ hvBwd (st1.b.hasLine_push_old _ hvFwd h1))

/-- Single witness slot value: `none` stands for `⊥`, `some v` for propositional variable `v`. -/
abbrev WitVal := Option Nat

/-- Translate a witness slot value `w : WitVal` into `FregeFormula N`. -/
def witToFrege (N : Nat) : WitVal → FregeFormula N
  | none => .falsum
  | some v => if h : v < N then .var ⟨v, h⟩ else .falsum

/-- Boundedness predicate asserting that any variable stored in `w : WitVal` is `< N`. -/
def witLt (N : Nat) : WitVal → Prop
  | none => True
  | some v => v < N

/-- Monotonicity of `witLt` in the variable bound `N`. -/
theorem witLt_mono {N₁ N₂ : Nat} (h : N₁ ≤ N₂) : ∀ {w : WitVal}, witLt N₁ w → witLt N₂ w
  | none, _ => trivial
  | some _, hw => Nat.lt_of_lt_of_le hw h

private theorem liftF_witToFrege {N₁ N₂ : Nat} (h : N₁ ≤ N₂) :
    ∀ {w : WitVal}, witLt N₁ w → liftF h (witToFrege N₁ w) = witToFrege N₂ w
  | none, _ => rfl
  | some v, hv => by
      have hv1 : v < N₁ := hv
      have hv2 : v < N₂ := Nat.lt_of_lt_of_le hv1 h
      simp only [witToFrege, hv1, hv2, ↓reduceDIte, liftF]

/-- Number of existential-polarity witness slots (`∃` when `pos = true`, `∀` when `pos = false`). -/
def witCount (pos : Bool) : QForm → Nat
  | .bot | .top | .fvar _ | .bvar _ => 0
  | .neg φ => witCount (!pos) φ
  | .and φ ψ | .or φ ψ => witCount pos φ + witCount pos ψ
  | .imp φ ψ => witCount (!pos) φ + witCount pos ψ
  | .ex body => if pos then 1 + witCount true body else 0
  | .all body => if !pos then 1 + witCount false body else 0

/-- Every formula has at most `qSize φ` witness slots. -/
theorem witCount_le_qSize : ∀ (pos : Bool) (φ : QForm), witCount pos φ ≤ qSize φ
  | _, .bot | _, .top | _, .fvar _ | _, .bvar _ => Nat.zero_le _
  | pos, .neg φ => Nat.le_trans (witCount_le_qSize (!pos) φ) (by simp only [qSize]; omega)
  | pos, .and φ ψ | pos, .or φ ψ => by
      have h1 := witCount_le_qSize pos φ; have h2 := witCount_le_qSize pos ψ
      simp only [witCount, qSize]; omega
  | pos, .imp φ ψ => by
      have h1 := witCount_le_qSize (!pos) φ; have h2 := witCount_le_qSize pos ψ
      simp only [witCount, qSize]; omega
  | pos, .ex body => by
      have h1 := witCount_le_qSize true body
      cases pos <;> simp only [witCount, qSize, ↓reduceIte, Bool.false_eq_true] <;> omega
  | pos, .all body => by
      have h1 := witCount_le_qSize false body
      cases pos <;>
        simp only [witCount, qSize, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
        omega

private theorem witCount_zero_of_noQuant :
    ∀ (pos : Bool) (φ : QForm), noQuant φ = true → witCount pos φ = 0
  | _, .bot, _ | _, .top, _ | _, .fvar _, _ | _, .bvar _, _ => rfl
  | pos, .neg φ, h => witCount_zero_of_noQuant (!pos) φ h
  | pos, .and φ ψ, h | pos, .or φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      simp only [witCount, witCount_zero_of_noQuant pos φ h.1, witCount_zero_of_noQuant pos ψ h.2]
  | pos, .imp φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      simp only [witCount, witCount_zero_of_noQuant (!pos) φ h.1, witCount_zero_of_noQuant pos ψ h.2]
  | _, .ex _, h | _, .all _, h => Bool.noConfusion h

/-- Opening a bound variable with a quantifier-free formula preserves `witCount`. -/
theorem witCount_openQ {B : QForm} (hB : noQuant B = true) :
    ∀ (pos : Bool) (k : Nat) (φ : QForm), witCount pos (openQ k B φ) = witCount pos φ
  | _, _, .bot | _, _, .top | _, _, .fvar _ => rfl
  | pos, k, .bvar m => by
      dsimp only [openQ]; split
      · exact witCount_zero_of_noQuant pos B hB
      · rfl
  | pos, k, .neg φ => witCount_openQ hB (!pos) k φ
  | pos, k, .and φ ψ | pos, k, .or φ ψ => by
      simp only [openQ, witCount, witCount_openQ hB pos k φ, witCount_openQ hB pos k ψ]
  | pos, k, .imp φ ψ => by
      simp only [openQ, witCount, witCount_openQ hB (!pos) k φ, witCount_openQ hB pos k ψ]
  | pos, k, .ex body => by
      cases pos
      · rfl
      · simp only [openQ, witCount, ↓reduceIte, witCount_openQ hB true (k + 1) body]
  | pos, k, .all body => by
      cases pos
      · simp only [openQ, witCount, Bool.not_false, ↓reduceIte, witCount_openQ hB false (k + 1) body]
      · rfl

/-- Translate a quantifier-free `QForm` into `FregeFormula N` under free-variable map `env`. -/
def qToFregeEnv (N : Nat) (env : Nat → WitVal) : QForm → FregeFormula N
  | .bot | .bvar _ | .ex _ | .all _ => .falsum
  | .top => fregeTop
  | .fvar v => witToFrege N (env v)
  | .neg φ => (qToFregeEnv N env φ).neg
  | .and φ ψ => fregeAnd (qToFregeEnv N env φ) (qToFregeEnv N env ψ)
  | .or φ ψ => fregeOr (qToFregeEnv N env φ) (qToFregeEnv N env ψ)
  | .imp φ ψ => .imp (qToFregeEnv N env φ) (qToFregeEnv N env ψ)

/-- Structurally recursive quantifier-free witnessing instantiation of a `Σ^q_1`/`Π^q_1` formula
using bound-variable stack `benv`, free-variable map `env`, and witness stream `ws`. -/
def instWitAux (N : Nat) (benv : List WitVal) (env : Nat → WitVal) :
    (pos : Bool) → QForm → List WitVal → FregeFormula N × List WitVal
  | _, .bot, ws => (.falsum, ws)
  | _, .top, ws => (fregeTop, ws)
  | _, .fvar v, ws => (witToFrege N (env v), ws)
  | _, .bvar k, ws => (witToFrege N (benv.getD k none), ws)
  | pos, .neg φ, ws =>
      let r := instWitAux N benv env (!pos) φ ws
      (r.1.neg, r.2)
  | pos, .and φ ψ, ws =>
      let r1 := instWitAux N benv env pos φ ws
      let r2 := instWitAux N benv env pos ψ r1.2
      (fregeAnd r1.1 r2.1, r2.2)
  | pos, .or φ ψ, ws =>
      let r1 := instWitAux N benv env pos φ ws
      let r2 := instWitAux N benv env pos ψ r1.2
      (fregeOr r1.1 r2.1, r2.2)
  | pos, .imp φ ψ, ws =>
      let r1 := instWitAux N benv env (!pos) φ ws
      let r2 := instWitAux N benv env pos ψ r1.2
      (.imp r1.1 r2.1, r2.2)
  | true, .ex body, ws =>
      match ws with
      | w :: rest => instWitAux N (w :: benv) env true body rest
      | [] => instWitAux N (none :: benv) env true body []
  | false, .ex _, ws => (.falsum, ws)
  | false, .all body, ws =>
      match ws with
      | w :: rest => instWitAux N (w :: benv) env false body rest
      | [] => instWitAux N (none :: benv) env false body []
  | true, .all _, ws => (.falsum, ws)

/-- Top-level witnessed quantifier-free instantiation of `φ` with witness vector `ws`. -/
def instWit (N : Nat) (env : Nat → WitVal) (pos : Bool) (φ : QForm) (ws : List WitVal) :
    FregeFormula N :=
  (instWitAux N [] env pos φ ws).1

/-- On locally closed quantifier-free formulas, `instWitAux` reduces to `qToFregeEnv` and consumes no witnesses. -/
theorem instWitAux_of_noQuant_lc {N : Nat} {benv : List WitVal} {env : Nat → WitVal} :
    ∀ (pos : Bool) (φ : QForm) (ws : List WitVal),
      noQuant φ = true → lcQ 0 φ = true →
      instWitAux N benv env pos φ ws = (qToFregeEnv N env φ, ws)
  | _, .bot, _, _, _ | _, .top, _, _, _ | _, .fvar _, _, _, _ => rfl
  | _, .bvar _, _, _, hlc => Bool.noConfusion hlc
  | pos, .neg φ, ws, hnq, hlc => by
      simp only [instWitAux, qToFregeEnv, instWitAux_of_noQuant_lc (!pos) φ ws hnq hlc]
  | pos, .and φ ψ, ws, hnq, hlc => by
      simp only [noQuant, lcQ, Bool.and_eq_true] at hnq hlc
      simp only [instWitAux, qToFregeEnv, instWitAux_of_noQuant_lc pos φ ws hnq.1 hlc.1,
        instWitAux_of_noQuant_lc pos ψ ws hnq.2 hlc.2]
  | pos, .or φ ψ, ws, hnq, hlc => by
      simp only [noQuant, lcQ, Bool.and_eq_true] at hnq hlc
      simp only [instWitAux, qToFregeEnv, instWitAux_of_noQuant_lc pos φ ws hnq.1 hlc.1,
        instWitAux_of_noQuant_lc pos ψ ws hnq.2 hlc.2]
  | pos, .imp φ ψ, ws, hnq, hlc => by
      simp only [noQuant, lcQ, Bool.and_eq_true] at hnq hlc
      simp only [instWitAux, qToFregeEnv, instWitAux_of_noQuant_lc (!pos) φ ws hnq.1 hlc.1,
        instWitAux_of_noQuant_lc pos ψ ws hnq.2 hlc.2]
  | _, .ex _, _, hnq, _ | _, .all _, _, hnq, _ => Bool.noConfusion hnq

private theorem instWitAux_append_tail (N : Nat) (env : Nat → WitVal) :
    ∀ (pos : Bool) (φ : QForm) (benv ws tail : List WitVal),
      witCount pos φ ≤ ws.length →
      (instWitAux N benv env pos φ (ws ++ tail)).1 = (instWitAux N benv env pos φ ws).1 ∧
      (instWitAux N benv env pos φ (ws ++ tail)).2 = (instWitAux N benv env pos φ ws).2 ++ tail ∧
      (instWitAux N benv env pos φ ws).2.length + witCount pos φ = ws.length
  | _, .bot, _, ws, tail, _ | _, .top, _, ws, tail, _
  | _, .fvar _, _, ws, tail, _ | _, .bvar _, _, ws, tail, _ =>
      ⟨rfl, rfl, Nat.add_zero ws.length⟩
  | pos, .neg φ, benv, ws, tail, hlen => by
      have ih := instWitAux_append_tail N env (!pos) φ benv ws tail hlen
      exact ⟨congrArg FregeFormula.neg ih.1, ih.2.1, ih.2.2⟩
  | pos, .and φ ψ, benv, ws, tail, hlen => by
      simp only [witCount] at hlen
      have h1 := instWitAux_append_tail N env pos φ benv ws tail (by omega)
      have h2 := instWitAux_append_tail N env pos ψ benv (instWitAux N benv env pos φ ws).2 tail (by omega)
      simp only [instWitAux, h1.1, h1.2.1, h2.1, h2.2.1, witCount]
      exact ⟨trivial, trivial, by omega⟩
  | pos, .or φ ψ, benv, ws, tail, hlen => by
      simp only [witCount] at hlen
      have h1 := instWitAux_append_tail N env pos φ benv ws tail (by omega)
      have h2 := instWitAux_append_tail N env pos ψ benv (instWitAux N benv env pos φ ws).2 tail (by omega)
      simp only [instWitAux, h1.1, h1.2.1, h2.1, h2.2.1, witCount]
      exact ⟨trivial, trivial, by omega⟩
  | pos, .imp φ ψ, benv, ws, tail, hlen => by
      simp only [witCount] at hlen
      have h1 := instWitAux_append_tail N env (!pos) φ benv ws tail (by omega)
      have h2 := instWitAux_append_tail N env pos ψ benv (instWitAux N benv env (!pos) φ ws).2 tail (by omega)
      simp only [instWitAux, h1.1, h1.2.1, h2.1, h2.2.1, witCount]
      exact ⟨trivial, trivial, by omega⟩
  | true, .ex body, benv, ws, tail, hlen => by
      cases ws with
      | nil => simp only [witCount, ↓reduceIte, List.length_nil] at hlen; omega
      | cons w rest =>
          simp only [witCount, List.length_cons, ↓reduceIte] at hlen ⊢
          have ih := instWitAux_append_tail N env true body (w :: benv) rest tail (by omega)
          exact ⟨ih.1, ih.2.1, by simp only [instWitAux]; omega⟩
  | false, .ex _, _, ws, tail, _ => ⟨rfl, rfl, Nat.add_zero ws.length⟩
  | false, .all body, benv, ws, tail, hlen => by
      cases ws with
      | nil => simp only [witCount, Bool.not_false, ↓reduceIte, List.length_nil] at hlen; omega
      | cons w rest =>
          simp only [witCount, List.length_cons, Bool.not_false, ↓reduceIte] at hlen ⊢
          have ih := instWitAux_append_tail N env false body (w :: benv) rest tail (by omega)
          exact ⟨ih.1, ih.2.1, by simp only [instWitAux]; omega⟩
  | true, .all _, _, ws, tail, _ => ⟨rfl, rfl, Nat.add_zero ws.length⟩

/-- Witness instantiation splits across conjunctions. -/
theorem instWit_and {N : Nat} (env : Nat → WitVal) (pos : Bool) (A B : QForm)
    (wA wB : List WitVal) (hA : wA.length = witCount pos A) :
    instWit N env pos (.and A B) (wA ++ wB) =
      fregeAnd (instWit N env pos A wA) (instWit N env pos B wB) := by
  have h := instWitAux_append_tail N env pos A [] wA wB (by omega)
  have hnil : (instWitAux N [] env pos A wA).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [instWit, instWitAux, h.1, h.2.1, hnil, List.nil_append]

/-- Witness instantiation splits across disjunctions. -/
theorem instWit_or {N : Nat} (env : Nat → WitVal) (pos : Bool) (A B : QForm)
    (wA wB : List WitVal) (hA : wA.length = witCount pos A) :
    instWit N env pos (.or A B) (wA ++ wB) =
      fregeOr (instWit N env pos A wA) (instWit N env pos B wB) := by
  have h := instWitAux_append_tail N env pos A [] wA wB (by omega)
  have hnil : (instWitAux N [] env pos A wA).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [instWit, instWitAux, h.1, h.2.1, hnil, List.nil_append]

/-- Witness instantiation splits across implications. -/
theorem instWit_imp {N : Nat} (env : Nat → WitVal) (pos : Bool) (A B : QForm)
    (wA wB : List WitVal) (hA : wA.length = witCount (!pos) A) :
    instWit N env pos (.imp A B) (wA ++ wB) =
      .imp (instWit N env (!pos) A wA) (instWit N env pos B wB) := by
  have h := instWitAux_append_tail N env (!pos) A [] wA wB (by omega)
  have hnil : (instWitAux N [] env (!pos) A wA).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [instWit, instWitAux, h.1, h.2.1, hnil, List.nil_append]

/-- `instWitAux` commutes with variable-space lifting `liftF`. -/
theorem liftF_instWitAux {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) :
    ∀ (pos : Bool) (φ : QForm) (benv ws : List WitVal),
      (∀ w ∈ benv, witLt N₁ w) → (∀ w ∈ ws, witLt N₁ w) →
      (instWitAux N₂ benv env pos φ ws).1 = liftF h (instWitAux N₁ benv env pos φ ws).1 ∧
      (instWitAux N₂ benv env pos φ ws).2 = (instWitAux N₁ benv env pos φ ws).2 ∧
      ∀ w ∈ (instWitAux N₁ benv env pos φ ws).2, witLt N₁ w
  | _, .bot, _, ws, _, hws => ⟨rfl, rfl, hws⟩
  | _, .top, _, ws, _, hws => ⟨rfl, rfl, hws⟩
  | _, .fvar v, _, ws, _, hws => ⟨(liftF_witToFrege h (henv v)).symm, rfl, hws⟩
  | _, .bvar k, benv, ws, hbenv, hws => by
      have hget : witLt N₁ (benv.getD k none) := by
        by_cases hk : k < benv.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact hbenv _ (List.getElem_mem hk)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact trivial
      exact ⟨(liftF_witToFrege h hget).symm, rfl, hws⟩
  | pos, .neg φ, benv, ws, hbenv, hws => by
      have ih := liftF_instWitAux h henv (!pos) φ benv ws hbenv hws
      exact ⟨by simp only [instWitAux, ih.1, liftF_neg], ih.2.1, ih.2.2⟩
  | pos, .and φ ψ, benv, ws, hbenv, hws => by
      have h1 := liftF_instWitAux h henv pos φ benv ws hbenv hws
      have h2 := liftF_instWitAux h henv pos ψ benv (instWitAux N₁ benv env pos φ ws).2 hbenv h1.2.2
      simp only [instWitAux, h1.1, h1.2.1, h2.1, h2.2.1, liftF_fregeAnd]
      exact ⟨trivial, trivial, h2.2.2⟩
  | pos, .or φ ψ, benv, ws, hbenv, hws => by
      have h1 := liftF_instWitAux h henv pos φ benv ws hbenv hws
      have h2 := liftF_instWitAux h henv pos ψ benv (instWitAux N₁ benv env pos φ ws).2 hbenv h1.2.2
      simp only [instWitAux, h1.1, h1.2.1, h2.1, h2.2.1, liftF_fregeOr]
      exact ⟨trivial, trivial, h2.2.2⟩
  | pos, .imp φ ψ, benv, ws, hbenv, hws => by
      have h1 := liftF_instWitAux h henv (!pos) φ benv ws hbenv hws
      have h2 := liftF_instWitAux h henv pos ψ benv (instWitAux N₁ benv env (!pos) φ ws).2 hbenv h1.2.2
      simp only [instWitAux, h1.1, h1.2.1, h2.1, h2.2.1, liftF]
      exact ⟨trivial, trivial, h2.2.2⟩
  | true, .ex body, benv, ws, hbenv, hws => by
      cases ws with
      | nil =>
          exact liftF_instWitAux h henv true body (none :: benv) []
            (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact trivial; exact hbenv w hw')
            (fun _ hw => False.elim (List.not_mem_nil hw))
      | cons w rest =>
          exact liftF_instWitAux h henv true body (w :: benv) rest
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hws x List.mem_cons_self
              · exact hbenv x hx')
            (fun x hx => hws x (List.mem_cons_of_mem _ hx))
  | false, .ex _, _, ws, _, hws => ⟨rfl, rfl, hws⟩
  | false, .all body, benv, ws, hbenv, hws => by
      cases ws with
      | nil =>
          exact liftF_instWitAux h henv false body (none :: benv) []
            (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact trivial; exact hbenv w hw')
            (fun _ hw => False.elim (List.not_mem_nil hw))
      | cons w rest =>
          exact liftF_instWitAux h henv false body (w :: benv) rest
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hws x List.mem_cons_self
              · exact hbenv x hx')
            (fun x hx => hws x (List.mem_cons_of_mem _ hx))
  | true, .all _, _, ws, _, hws => ⟨rfl, rfl, hws⟩

/-- `instWitAux` depends only on `env` values at free variables occurring in `φ`. -/
theorem instWitAux_env_congr (N : Nat) {env₁ env₂ : Nat → WitVal} :
    ∀ (pos : Bool) (φ : QForm) (benv ws : List WitVal),
      (∀ v, usesVarQ v φ = true → env₁ v = env₂ v) →
      instWitAux N benv env₁ pos φ ws = instWitAux N benv env₂ pos φ ws
  | _, .bot, _, _, _ | _, .top, _, _, _ | _, .bvar _, _, _, _ => rfl
  | _, .fvar v, _, _, h => by simp only [instWitAux, h v (decide_eq_true rfl)]
  | pos, .neg φ, benv, ws, h => by simp only [instWitAux, instWitAux_env_congr N (!pos) φ benv ws h]
  | pos, .and φ ψ, benv, ws, h => by
      have h1 := instWitAux_env_congr N pos φ benv ws (fun v hv => h v (by simp only [usesVarQ, hv, Bool.true_or]))
      have h2 := instWitAux_env_congr N pos ψ benv (instWitAux N benv env₂ pos φ ws).2
        (fun v hv => h v (by simp only [usesVarQ, hv, Bool.or_true]))
      simp only [instWitAux, h1, h2]
  | pos, .or φ ψ, benv, ws, h => by
      have h1 := instWitAux_env_congr N pos φ benv ws (fun v hv => h v (by simp only [usesVarQ, hv, Bool.true_or]))
      have h2 := instWitAux_env_congr N pos ψ benv (instWitAux N benv env₂ pos φ ws).2
        (fun v hv => h v (by simp only [usesVarQ, hv, Bool.or_true]))
      simp only [instWitAux, h1, h2]
  | pos, .imp φ ψ, benv, ws, h => by
      have h1 := instWitAux_env_congr N (!pos) φ benv ws
        (fun v hv => h v (by simp only [usesVarQ, hv, Bool.true_or]))
      have h2 := instWitAux_env_congr N pos ψ benv (instWitAux N benv env₂ (!pos) φ ws).2
        (fun v hv => h v (by simp only [usesVarQ, hv, Bool.or_true]))
      simp only [instWitAux, h1, h2]
  | true, .ex body, benv, ws, h => by
      cases ws with
      | nil => exact instWitAux_env_congr N true body (none :: benv) [] h
      | cons w rest => exact instWitAux_env_congr N true body (w :: benv) rest h
  | false, .ex _, _, _, _ => rfl
  | false, .all body, benv, ws, h => by
      cases ws with
      | nil => exact instWitAux_env_congr N false body (none :: benv) [] h
      | cons w rest => exact instWitAux_env_congr N false body (w :: benv) rest h
  | true, .all _, _, _, _ => rfl

/-- Opening a bound variable with `.fvar q` corresponds to appending `env q` to `benv`. -/
theorem instWitAux_openQ_fvar {N : Nat} (env : Nat → WitVal) (q : Nat) :
    ∀ (pos : Bool) (φ : QForm) (benv ws : List WitVal),
      lcQ (benv.length + 1) φ = true →
      instWitAux N benv env pos (openQ benv.length (.fvar q) φ) ws =
        instWitAux N (benv ++ [env q]) env pos φ ws
  | _, .bot, _, _, _ | _, .top, _, _, _ | _, .fvar _, _, _, _ => rfl
  | _, .bvar m, benv, ws, hlc => by
      have hm : m < benv.length + 1 := of_decide_eq_true hlc
      dsimp only [openQ]
      by_cases heq : m = benv.length
      · subst heq
        simp only [↓reduceIte, instWitAux, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      · have hlt : m < benv.length := by omega
        simp only [heq, ↓reduceIte, instWitAux, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  | pos, .neg φ, benv, ws, hlc => by
      simp only [openQ, instWitAux, instWitAux_openQ_fvar env q (!pos) φ benv ws hlc]
  | pos, .and φ ψ, benv, ws, hlc => by
      simp only [lcQ, Bool.and_eq_true] at hlc
      simp only [openQ, instWitAux, instWitAux_openQ_fvar env q pos φ benv ws hlc.1,
        instWitAux_openQ_fvar env q pos ψ benv _ hlc.2]
  | pos, .or φ ψ, benv, ws, hlc => by
      simp only [lcQ, Bool.and_eq_true] at hlc
      simp only [openQ, instWitAux, instWitAux_openQ_fvar env q pos φ benv ws hlc.1,
        instWitAux_openQ_fvar env q pos ψ benv _ hlc.2]
  | pos, .imp φ ψ, benv, ws, hlc => by
      simp only [lcQ, Bool.and_eq_true] at hlc
      simp only [openQ, instWitAux, instWitAux_openQ_fvar env q (!pos) φ benv ws hlc.1,
        instWitAux_openQ_fvar env q pos ψ benv _ hlc.2]
  | true, .ex body, benv, ws, hlc => by
      cases ws with
      | nil =>
          simpa only [openQ, instWitAux, List.length_cons, List.cons_append] using
            instWitAux_openQ_fvar env q true body (none :: benv) [] hlc
      | cons w rest =>
          simpa only [openQ, instWitAux, List.length_cons, List.cons_append] using
            instWitAux_openQ_fvar env q true body (w :: benv) rest hlc
  | false, .ex _, _, _, _ => rfl
  | false, .all body, benv, ws, hlc => by
      cases ws with
      | nil =>
          simpa only [openQ, instWitAux, List.length_cons, List.cons_append] using
            instWitAux_openQ_fvar env q false body (none :: benv) [] hlc
      | cons w rest =>
          simpa only [openQ, instWitAux, List.length_cons, List.cons_append] using
            instWitAux_openQ_fvar env q false body (w :: benv) rest hlc
  | true, .all _, _, _, _ => rfl

/-- Emit an `EF` proof of `instWitAux (benv ++ [e]) A ws ↔ instWitAux benv (openQ |benv| B A) ws`
from `e ↔ qToFregeEnv B` (`IsQFree B = true`), in `≤ 4 * qSize A * g1SchemaMax` steps. -/
def emitOpenBEquiv {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (env : Nat → WitVal) (e : WitVal) (B : QForm) (hB : IsQFree B = true)
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs) (idxE : Nat)
    (hE : b.HasLine idxE (fregeIff (witToFrege (n + m) e) (qToFregeEnv (n + m) env B))) :
    ∀ (pos : Bool) (A : QForm) (benv ws : List WitVal),
      lcQ (benv.length + 1) A = true →
      { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat //
        r.1.lines.length ≤ b.lines.length + 4 * qSize A * g1SchemaMax ∧
        r.1.HasLine r.2 (fregeIff (instWitAux (n + m) (benv ++ [e]) env pos A ws).1
          (instWitAux (n + m) benv env pos (openQ benv.length B A) ws).1) ∧
        (instWitAux (n + m) (benv ++ [e]) env pos A ws).2 =
          (instWitAux (n + m) benv env pos (openQ benv.length B A) ws).2 ∧
        ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ }
  | _, .bot, _, _, _ => by
      have r1 := emitBS b csIffRefl (sub1 .falsum); have h01 := g0_le_g1SchemaMax
      exact ⟨r1.1, by have := r1.2.1; simp only [qSize]; omega, r1.2.2.1, rfl, r1.2.2.2⟩
  | _, .top, _, _, _ => by
      have r1 := emitBS b csIffRefl (sub1 fregeTop); have h01 := g0_le_g1SchemaMax
      exact ⟨r1.1, by have := r1.2.1; simp only [qSize]; omega, r1.2.2.1, rfl, r1.2.2.2⟩
  | _, .fvar v, _, _, _ => by
      have r1 := emitBS b csIffRefl (sub1 (witToFrege (n + m) (env v))); have h01 := g0_le_g1SchemaMax
      exact ⟨r1.1, by have := r1.2.1; simp only [qSize]; omega, r1.2.2.1, rfl, r1.2.2.2⟩
  | pos, .bvar k, benv, ws, hlc => by
      have hk : k < benv.length + 1 := of_decide_eq_true hlc
      by_cases heq : k = benv.length
      · subst heq
        have hBn : noQuant B = true := (by simpa only [IsQFree, Bool.and_eq_true] using hB : _ ∧ _).1
        have hBl : lcQ 0 B = true := (by simpa only [IsQFree, Bool.and_eq_true] using hB : _ ∧ _).2
        have hInstB := instWitAux_of_noQuant_lc (N := n + m) (benv := benv) (env := env) pos B ws hBn hBl
        refine ⟨(b, idxE), Nat.le_add_right _ _, ?_, ?_, fun _ _ hj => hj⟩
        · simp only [openQ, ↓reduceIte, instWitAux, hInstB, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          exact hE
        · simp only [openQ, ↓reduceIte, instWitAux, hInstB]
      · have hlt : k < benv.length := by omega
        let f := witToFrege (n + m) (benv.getD k none)
        have r1 := emitBS b csIffRefl (sub1 f); have h01 := g0_le_g1SchemaMax
        refine ⟨r1.1, by have := r1.2.1; simp only [qSize]; omega, ?_, ?_, r1.2.2.2⟩
        · have hline : r1.1.1.HasLine r1.1.2 (fregeIff f f) := r1.2.2.1
          simp only [openQ, heq, ↓reduceIte, instWitAux, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt]
          simpa only [f, List.getD_eq_getElem?_getD] using hline
        · simp only [openQ, heq, ↓reduceIte, instWitAux]
  | pos, .neg φ, benv, ws, hlc => by
      have hr := emitOpenBEquiv env e B hB b idxE hE (!pos) φ benv ws hlc
      let σ := sub2 (instWitAux (n + m) (benv ++ [e]) env (!pos) φ ws).1
        (instWitAux (n + m) benv env (!pos) (openQ benv.length B φ) ws).1
      have r1 := emitBSMP1 hr.1.1 csIffNeg σ hr.1.2 hr.2.2.1; have h01 := g0_le_g1SchemaMax
      refine ⟨r1.1, ?_, r1.2.2.1, hr.2.2.2.1, fun j ψ hj => r1.2.2.2.1 j ψ (hr.2.2.2.2 j ψ hj)⟩
      have := hr.2.1; have := r1.2.1; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
  | pos, .and φ ψ, benv, ws, hlc => by
      simp only [lcQ, Bool.and_eq_true] at hlc
      have h1 := emitOpenBEquiv env e B hB b idxE hE pos φ benv ws hlc.1
      let p1 := instWitAux (n + m) (benv ++ [e]) env pos φ ws
      have h2 := emitOpenBEquiv env e B hB h1.1.1 idxE (h1.2.2.2.2 idxE _ hE) pos ψ benv p1.2 hlc.2
      let σ := sub4 p1.1 (instWitAux (n + m) benv env pos (openQ benv.length B φ) ws).1
        (instWitAux (n + m) (benv ++ [e]) env pos ψ p1.2).1
        (instWitAux (n + m) benv env pos (openQ benv.length B ψ) p1.2).1
      have r3 := emitBSMP2 h2.1.1 csIffAnd σ h1.1.2 h2.1.2 (h2.2.2.2.2 _ _ h1.2.2.1) h2.2.2.1
      have h01 := g0_le_g1SchemaMax; have h1l := h1.2.1; have h2l := h2.2.1; have h3l := r3.2.1
      refine ⟨r3.1, by simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        by simp only [openQ, instWitAux, ← h1.2.2.2.1]; exact r3.2.2.1,
        by simp only [openQ, instWitAux, ← h1.2.2.2.1]; exact h2.2.2.2.1,
        fun j ψ hj => r3.2.2.2 j ψ (h2.2.2.2.2 j ψ (h1.2.2.2.2 j ψ hj))⟩
  | pos, .or φ ψ, benv, ws, hlc => by
      simp only [lcQ, Bool.and_eq_true] at hlc
      have h1 := emitOpenBEquiv env e B hB b idxE hE pos φ benv ws hlc.1
      let p1 := instWitAux (n + m) (benv ++ [e]) env pos φ ws
      have h2 := emitOpenBEquiv env e B hB h1.1.1 idxE (h1.2.2.2.2 idxE _ hE) pos ψ benv p1.2 hlc.2
      let σ := sub4 p1.1 (instWitAux (n + m) benv env pos (openQ benv.length B φ) ws).1
        (instWitAux (n + m) (benv ++ [e]) env pos ψ p1.2).1
        (instWitAux (n + m) benv env pos (openQ benv.length B ψ) p1.2).1
      have r3 := emitBSMP2 h2.1.1 csIffOr σ h1.1.2 h2.1.2 (h2.2.2.2.2 _ _ h1.2.2.1) h2.2.2.1
      have h01 := g0_le_g1SchemaMax; have h1l := h1.2.1; have h2l := h2.2.1; have h3l := r3.2.1
      refine ⟨r3.1, by simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        by simp only [openQ, instWitAux, ← h1.2.2.2.1]; exact r3.2.2.1,
        by simp only [openQ, instWitAux, ← h1.2.2.2.1]; exact h2.2.2.2.1,
        fun j ψ hj => r3.2.2.2 j ψ (h2.2.2.2.2 j ψ (h1.2.2.2.2 j ψ hj))⟩
  | pos, .imp φ ψ, benv, ws, hlc => by
      simp only [lcQ, Bool.and_eq_true] at hlc
      have h1 := emitOpenBEquiv env e B hB b idxE hE (!pos) φ benv ws hlc.1
      let p1 := instWitAux (n + m) (benv ++ [e]) env (!pos) φ ws
      have h2 := emitOpenBEquiv env e B hB h1.1.1 idxE (h1.2.2.2.2 idxE _ hE) pos ψ benv p1.2 hlc.2
      let σ := sub4 p1.1 (instWitAux (n + m) benv env (!pos) (openQ benv.length B φ) ws).1
        (instWitAux (n + m) (benv ++ [e]) env pos ψ p1.2).1
        (instWitAux (n + m) benv env pos (openQ benv.length B ψ) p1.2).1
      have r3 := emitBSMP2 h2.1.1 csIffImp σ h1.1.2 h2.1.2 (h2.2.2.2.2 _ _ h1.2.2.1) h2.2.2.1
      have h01 := g0_le_g1SchemaMax; have h1l := h1.2.1; have h2l := h2.2.1; have h3l := r3.2.1
      refine ⟨r3.1, by simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        by simp only [openQ, instWitAux, ← h1.2.2.2.1]; exact r3.2.2.1,
        by simp only [openQ, instWitAux, ← h1.2.2.2.1]; exact h2.2.2.2.1,
        fun j ψ hj => r3.2.2.2 j ψ (h2.2.2.2.2 j ψ (h1.2.2.2.2 j ψ hj))⟩
  | true, .ex body, benv, [], hlc => by
      have hr := emitOpenBEquiv env e B hB b idxE hE true body (none :: benv) [] hlc
      exact ⟨hr.1, by have := hr.2.1; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  | true, .ex body, benv, w :: rest, hlc => by
      have hr := emitOpenBEquiv env e B hB b idxE hE true body (w :: benv) rest hlc
      exact ⟨hr.1, by have := hr.2.1; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  | false, .ex _, _, _, _ | true, .all _, _, _, _ => by
      have r1 := emitBS b csIffRefl (sub1 .falsum); have h01 := g0_le_g1SchemaMax
      exact ⟨r1.1, by have := r1.2.1; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        r1.2.2.1, rfl, r1.2.2.2⟩
  | false, .all body, benv, [], hlc => by
      have hr := emitOpenBEquiv env e B hB b idxE hE false body (none :: benv) [] hlc
      exact ⟨hr.1, by have := hr.2.1; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  | false, .all body, benv, w :: rest, hlc => by
      have hr := emitOpenBEquiv env e B hB b idxE hE false body (w :: benv) rest hlc
      exact ⟨hr.1, by have := hr.2.1; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
        hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

private theorem noQuant_of_sig1_pi1 :
    ∀ φ : QForm, hasSigmaRank 1 φ = true → hasPiRank 1 φ = true → noQuant φ = true
  | .bot, _, _ | .top, _, _ | .fvar _, _, _ | .bvar _, _, _ => rfl
  | .neg φ, hs, hp => noQuant_of_sig1_pi1 φ hp hs
  | .and φ ψ, hs, hp => by
      simp only [hasSigmaRank1_and, hasPiRank1_and, Bool.and_eq_true] at hs hp
      simp only [noQuant, noQuant_of_sig1_pi1 φ hs.1 hp.1, noQuant_of_sig1_pi1 ψ hs.2 hp.2, Bool.and_self]
  | .or φ ψ, hs, hp => by
      simp only [hasSigmaRank1_or, hasPiRank1_or, Bool.and_eq_true] at hs hp
      simp only [noQuant, noQuant_of_sig1_pi1 φ hs.1 hp.1, noQuant_of_sig1_pi1 ψ hs.2 hp.2, Bool.and_self]
  | .imp φ ψ, hs, hp => by
      simp only [hasSigmaRank1_imp, hasPiRank1_imp, Bool.and_eq_true] at hs hp
      simp only [noQuant, noQuant_of_sig1_pi1 φ hp.1 hs.1, noQuant_of_sig1_pi1 ψ hs.2 hp.2, Bool.and_self]
  | .ex _, _, hp => Bool.noConfusion hp
  | .all _, hs, _ => Bool.noConfusion hs

/-- Any formula that is simultaneously `Σ^q_1` and `Π^q_1` is quantifier-free (`IsQFree`). -/
theorem isQFree_of_sig1_pi1 {φ : QForm} (hs : IsSigmaQ 1 φ = true) (hp : IsPiQ 1 φ = true) :
    IsQFree φ = true := by
  simp only [IsSigmaQ, IsPiQ, Bool.and_eq_true] at hs hp
  simp only [IsQFree, noQuant_of_sig1_pi1 φ hs.1 hp.1, hs.2, Bool.and_self]

/-- Emit a single modus ponens step into `b` from lines `i : A` and `j : A → B`. -/
def emitMP {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {A B : FregeFormula (n + m)} (i j : Nat)
    (hi : b.HasLine i A) (hj : b.HasLine j (.imp A B)) :
    { r : EFBuilder hyps extDefs × Nat //
      r.1.lines.length = b.lines.length + 1 ∧ r.1.HasLine r.2 B ∧
      ∀ k ψ, b.HasLine k ψ → r.1.HasLine k ψ } := by
  have hv : EFStep.isValid hyps extDefs b.lines (.mp i j) = true := by
    dsimp only [EFStep.isValid]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨⟨hi.1, hj.1⟩, ?_⟩
    rw [hj.2, hi.2]; exact decide_eq_true rfl
  let b1 := b.push (.mp i j) hv
  have hB : b1.HasLine b.lines.length B := by
    have hs := b.hasLine_push_self (.mp i j) hv
    have hf : (EFStep.mp i j : EFStep n m).formula extDefs b.lines = B := by
      dsimp only [EFStep.formula]; rw [hj.2]
    rwa [hf] at hs
  exact ⟨(b1, b.lines.length), b.push_lines_length _ hv, hB, fun k ψ hk => b.hasLine_push_old _ hv hk⟩

/-- Combine two guarded equivalences `G → (A₁ ↔ A₂)` and `G → (B₁ ↔ B₂)` through a binary congruence schema. -/
def emitGuardBin {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    {G A₁ A₂ B₁ B₂ : FregeFormula (n + m)} {C₁ C₂ : FregeFormula 4}
    (bs : BoundedSchema 4 (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff C₁ C₂))))
    (hSub : substFormula (sub4 A₁ A₂ B₁ B₂)
        (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff C₁ C₂))) =
      .imp (fregeIff A₁ A₂) (.imp (fregeIff B₁ B₂) (fregeIff (substFormula (sub4 A₁ A₂ B₁ B₂) C₁)
        (substFormula (sub4 A₁ A₂ B₁ B₂) C₂))))
    (i1 i2 : Nat) (h1 : b.HasLine i1 (.imp G (fregeIff A₁ A₂)))
    (h2 : b.HasLine i2 (.imp G (fregeIff B₁ B₂))) :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + 2 * g1SchemaMax ∧
      r.1.HasLine r.2 (.imp G (fregeIff (substFormula (sub4 A₁ A₂ B₁ B₂) C₁)
        (substFormula (sub4 A₁ A₂ B₁ B₂) C₂))) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  let D := fregeIff (substFormula (sub4 A₁ A₂ B₁ B₂) C₁) (substFormula (sub4 A₁ A₂ B₁ B₂) C₂)
  have r1 := emitBS b bs (sub4 A₁ A₂ B₁ B₂)
  have hOp : r1.1.1.HasLine r1.1.2 (.imp (fregeIff A₁ A₂) (.imp (fregeIff B₁ B₂) D)) := hSub ▸ r1.2.2.1
  have r2 := emitBSMP2 r1.1.1 csGuardMP2 (sub4 G (fregeIff A₁ A₂) (fregeIff B₁ B₂) D) r1.1.2 i1
    hOp (r1.2.2.2 _ _ h1)
  have m3 := emitMP r2.1.1 i2 r2.1.2 (r2.2.2.2 _ _ (r1.2.2.2 _ _ h2)) r2.2.2.1
  have h01 := g0_le_g1SchemaMax
  refine ⟨m3.1, ?_, m3.2.2.1, fun j ψ hj => m3.2.2.2 j ψ (r2.2.2.2 j ψ (r1.2.2.2 j ψ hj))⟩
  have := r1.2.1; have := r2.2.1; have := m3.2.1; omega

private theorem drop_getD_eq {α : Type} (l : List α) (k1 k : Nat) (d : α) :
    (l.drop k1).getD k d = l.getD (k1 + k) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Emit the guarded reflexivity line `G → (f ↔ f)` in `≤ 2 * g1SchemaMax` steps. -/
def emitGuardRefl {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs) (G f : FregeFormula (n + m)) :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + 2 * g1SchemaMax ∧
      r.1.HasLine r.2 (.imp G (fregeIff f f)) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  have r1 := emitBS b csIffRefl (sub1 f)
  have r2 := emitBSMP1 r1.1.1 csAxK (sub2 (fregeIff f f) G) r1.1.2 r1.2.2.1
  have h01 := g0_le_g1SchemaMax
  exact ⟨r2.1, by have := r1.2.1; have := r2.2.1; omega, r2.2.2.1,
    fun j ψ hj => r2.2.2.2.1 j ψ (r1.2.2.2 j ψ hj)⟩

/-- Constructive result bundle for `emitGuardInstCongr`. -/
structure GuardCongrRes {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (G : FregeFormula (n + m)) (env : Nat → WitVal)
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    (pos : Bool) (φ : QForm) (benv₁ benv₂ ws₁ ws₂ : List WitVal) where
  b' : EFBuilder ([] : List (FregeFormula n)) extDefs
  idx : Nat
  kDrop : Nat
  hlen : b'.lines.length ≤ b.lines.length + 5 * qSize φ * g1SchemaMax
  hline : b'.HasLine idx (.imp G (fregeIff (instWitAux (n + m) benv₁ env pos φ ws₁).1
    (instWitAux (n + m) benv₂ env pos φ ws₂).1))
  hremLen : (instWitAux (n + m) benv₁ env pos φ ws₁).2.length =
    (instWitAux (n + m) benv₂ env pos φ ws₂).2.length
  hkLe : kDrop ≤ ws₁.length
  hd1 : (instWitAux (n + m) benv₁ env pos φ ws₁).2 = ws₁.drop kDrop
  hd2 : (instWitAux (n + m) benv₂ env pos φ ws₂).2 = ws₂.drop kDrop
  hold : ∀ j ψ, b.HasLine j ψ → b'.HasLine j ψ

private theorem substFormula_sub4_iff_bin {N : Nat} (A₁ A₂ B₁ B₂ : FregeFormula N)
    (C₁ C₂ : FregeFormula 4) :
    substFormula (sub4 A₁ A₂ B₁ B₂)
        (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff C₁ C₂))) =
      .imp (fregeIff A₁ A₂) (.imp (fregeIff B₁ B₂)
        (fregeIff (substFormula (sub4 A₁ A₂ B₁ B₂) C₁)
          (substFormula (sub4 A₁ A₂ B₁ B₂) C₂))) := by
  simp only [fregeIff, fregeAnd, FregeFormula.neg, substFormula, v0, v1, v2, v3, sub4, Fin.val_zero,
    Fin.val_one, Fin.val_two]

private abbrev HasGuardEq {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    (G : FregeFormula (n + m)) (idxs : List Nat) (xs ys : List WitVal) : Prop :=
  ∀ k < xs.length, b.HasLine (idxs.getD k 0)
    (.imp G (fregeIff (witToFrege (n + m) (xs.getD k none)) (witToFrege (n + m) (ys.getD k none))))

private def emitGuardCongrPair {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    {G : FregeFormula (n + m)} {env : Nat → WitVal}
    {b : EFBuilder ([] : List (FregeFormula n)) extDefs}
    {pos1 pos2 : Bool} {φ ψ : QForm} {benv₁ benv₂ ws₁ ws₂ : List WitVal}
    {bIdxs wIdxs : List Nat} {C₁ C₂ : FregeFormula 4}
    (bs : BoundedSchema 4 (.imp (fregeIff v0 v1) (.imp (fregeIff v2 v3) (fregeIff C₁ C₂))))
    (hb : HasGuardEq b G bIdxs benv₁ benv₂) (hwi : wIdxs.length = ws₁.length)
    (hw : HasGuardEq b G wIdxs ws₁ ws₂)
    (h1 : GuardCongrRes G env b pos1 φ benv₁ benv₂ ws₁ ws₂)
    (rec2 : ∀ (b' : EFBuilder ([] : List (FregeFormula n)) extDefs)
      (ws₁' ws₂' : List WitVal) (wI : List Nat),
      HasGuardEq b' G bIdxs benv₁ benv₂ → ws₁'.length = ws₂'.length → wI.length = ws₁'.length →
      HasGuardEq b' G wI ws₁' ws₂' → GuardCongrRes G env b' pos2 ψ benv₁ benv₂ ws₁' ws₂') :
    let p1₁ := instWitAux (n + m) benv₁ env pos1 φ ws₁
    let p1₂ := instWitAux (n + m) benv₂ env pos1 φ ws₂
    let p2₁ := instWitAux (n + m) benv₁ env pos2 ψ p1₁.2
    let p2₂ := instWitAux (n + m) benv₂ env pos2 ψ p1₂.2
    let σ := sub4 p1₁.1 p1₂.1 p2₁.1 p2₂.1
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat × Nat //
      r.1.lines.length ≤ b.lines.length + 5 * (qSize φ + qSize ψ + 1) * g1SchemaMax ∧
      r.1.HasLine r.2.1 (.imp G (fregeIff (substFormula σ C₁) (substFormula σ C₂))) ∧
      p2₁.2.length = p2₂.2.length ∧ r.2.2 ≤ ws₁.length ∧
      p2₁.2 = ws₁.drop r.2.2 ∧ p2₂.2 = ws₂.drop r.2.2 ∧
      ∀ j χ, b.HasLine j χ → r.1.HasLine j χ } := by
  have h2 := rec2 h1.b' (instWitAux (n + m) benv₁ env pos1 φ ws₁).2
    (instWitAux (n + m) benv₂ env pos1 φ ws₂).2 (wIdxs.drop h1.kDrop)
    (fun k hk => h1.hold _ _ (hb k hk)) h1.hremLen
    (by rw [h1.hd1, List.length_drop, List.length_drop, hwi])
    (fun k hk => by
      rw [h1.hd1] at hk ⊢; rw [h1.hd2]; simp only [List.length_drop] at hk
      rw [drop_getD_eq, drop_getD_eq, drop_getD_eq]
      exact h1.hold _ _ (hw (h1.kDrop + k) (by omega)))
  have hSub := substFormula_sub4_iff_bin
    (instWitAux (n + m) benv₁ env pos1 φ ws₁).1
    (instWitAux (n + m) benv₂ env pos1 φ ws₂).1
    (instWitAux (n + m) benv₁ env pos2 ψ (instWitAux (n + m) benv₁ env pos1 φ ws₁).2).1
    (instWitAux (n + m) benv₂ env pos2 ψ (instWitAux (n + m) benv₂ env pos1 φ ws₂).2).1 C₁ C₂
  rcases emitGuardBin h2.b' bs hSub h1.idx h2.idx (h2.hold _ _ h1.hline) h2.hline with
    ⟨⟨b3, i3⟩, h3len, h3line, h3old⟩
  refine ⟨(b3, i3, h1.kDrop + h2.kDrop), ?_, h3line, h2.hremLen, ?_, ?_, ?_,
    fun j χ hj => h3old j χ (h2.hold j χ (h1.hold j χ hj))⟩
  · have := h1.hlen; have := h2.hlen; dsimp only at h3len ⊢
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
  · have hlen1 : (instWitAux (n + m) benv₁ env pos1 φ ws₁).2.length = (ws₁.drop h1.kDrop).length :=
      congrArg List.length h1.hd1
    have h2k := h2.hkLe; rw [hlen1, List.length_drop] at h2k; have := h1.hkLe; dsimp only; omega
  · exact h2.hd1.trans ((congrArg (List.drop h2.kDrop) h1.hd1).trans (by rw [List.drop_drop]))
  · exact h2.hd2.trans ((congrArg (List.drop h2.kDrop) h1.hd2).trans (by rw [List.drop_drop]))

private def emitGuardCongrQuant {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (G : FregeFormula (n + m)) (env : Nat → WitVal) (body : QForm) (pos : Bool)
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    (benv₁ benv₂ ws₁ ws₂ : List WitVal) (bIdxs wIdxs : List Nat)
    (hbl : benv₁.length = benv₂.length) (hbi : bIdxs.length = benv₁.length)
    (hb : HasGuardEq b G bIdxs benv₁ benv₂)
    (hwl : ws₁.length = ws₂.length) (hwi : wIdxs.length = ws₁.length)
    (hw : HasGuardEq b G wIdxs ws₁ ws₂)
    (rec : ∀ (b' : EFBuilder ([] : List (FregeFormula n)) extDefs)
      (be₁ be₂ ws₁' ws₂' : List WitVal) (bI wI : List Nat),
      be₁.length = be₂.length → bI.length = be₁.length → HasGuardEq b' G bI be₁ be₂ →
      ws₁'.length = ws₂'.length → wI.length = ws₁'.length → HasGuardEq b' G wI ws₁' ws₂' →
      GuardCongrRes G env b' pos body be₁ be₂ ws₁' ws₂') :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat × Nat //
      r.1.lines.length ≤ b.lines.length + 5 * (qSize body + 1) * g1SchemaMax ∧
      let p₁ := match ws₁ with
        | [] => instWitAux (n + m) (none :: benv₁) env pos body []
        | w :: rest => instWitAux (n + m) (w :: benv₁) env pos body rest
      let p₂ := match ws₂ with
        | [] => instWitAux (n + m) (none :: benv₂) env pos body []
        | w :: rest => instWitAux (n + m) (w :: benv₂) env pos body rest
      r.1.HasLine r.2.1 (.imp G (fregeIff p₁.1 p₂.1)) ∧ p₁.2.length = p₂.2.length ∧
      r.2.2 ≤ ws₁.length ∧ p₁.2 = ws₁.drop r.2.2 ∧ p₂.2 = ws₂.drop r.2.2 ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  cases ws₁ with
  | nil =>
      have hnil2 : ws₂ = [] :=
        List.eq_nil_of_length_eq_zero (by simpa only [List.length_nil] using hwl.symm)
      subst hnil2
      rcases emitGuardRefl b G .falsum with ⟨⟨b0, i0⟩, h0len, h0line, h0old⟩
      rcases rec b0 (none :: benv₁) (none :: benv₂) [] [] (i0 :: bIdxs) []
        (by simp only [List.length_cons, hbl]) (by simp only [List.length_cons, hbi])
        (fun k hk => match k, hk with
          | 0, _ => h0line
          | k' + 1, hk => h0old _ _ (hb k' (by simp only [List.length_cons] at hk; omega)))
        rfl rfl (fun _ hk => False.elim (Nat.not_lt_zero _ hk)) with
        ⟨b', idx, kD, hlen, hline, hrem, hkLe, hd1, hd2, hold⟩
      refine ⟨(b', idx, kD), ?_, hline, hrem, hkLe, hd1, hd2, fun j ψ hj => hold j ψ (h0old j ψ hj)⟩
      dsimp only at h0len ⊢; simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
  | cons w1 r1 =>
      cases ws₂ with
      | nil => simp only [List.length_cons, List.length_nil] at hwl; omega
      | cons w2 r2 =>
          cases wIdxs with
          | nil => simp only [List.length_cons, List.length_nil] at hwi; omega
          | cons idx0 restI =>
              rcases rec b (w1 :: benv₁) (w2 :: benv₂) r1 r2 (idx0 :: bIdxs) restI
                (by simp only [List.length_cons, hbl]) (by simp only [List.length_cons, hbi])
                (fun k hk => match k, hk with
                  | 0, _ => hw 0 (by simp only [List.length_cons]; omega)
                  | k' + 1, hk => hb k' (by simp only [List.length_cons] at hk; omega))
                (by simp only [List.length_cons] at hwl; omega)
                (by simp only [List.length_cons] at hwi; omega)
                (fun k hk => hw (k + 1) (by simp only [List.length_cons]; omega)) with
                ⟨b', idx, kD, hlen, hline, hrem, hkLe, hd1, hd2, hold⟩
              refine ⟨(b', idx, kD + 1), ?_, hline, hrem,
                by simp only [List.length_cons]; omega,
                by simpa only [List.drop_succ_cons] using hd1,
                by simpa only [List.drop_succ_cons] using hd2, hold⟩
              dsimp only; simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

private def emitGuardInstCongrAux {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (G : FregeFormula (n + m)) (env : Nat → WitVal) (φ : QForm) :
    ∀ (pos : Bool) (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
      (benv₁ benv₂ ws₁ ws₂ : List WitVal) (bIdxs wIdxs : List Nat),
      benv₁.length = benv₂.length → bIdxs.length = benv₁.length → HasGuardEq b G bIdxs benv₁ benv₂ →
      ws₁.length = ws₂.length → wIdxs.length = ws₁.length → HasGuardEq b G wIdxs ws₁ ws₂ →
      GuardCongrRes G env b pos φ benv₁ benv₂ ws₁ ws₂ :=
  match φ with
  | .bot => fun _ b _ _ ws₁ ws₂ _ _ _ _ _ hwl _ _ => by
      rcases emitGuardRefl b G .falsum with ⟨⟨b', idx⟩, hlen, hline, hold⟩
      exact ⟨b', idx, 0, by dsimp only at hlen; simp only [qSize]; omega,
        hline, hwl, Nat.zero_le _, rfl, rfl, hold⟩
  | .top => fun _ b _ _ ws₁ ws₂ _ _ _ _ _ hwl _ _ => by
      rcases emitGuardRefl b G fregeTop with ⟨⟨b', idx⟩, hlen, hline, hold⟩
      exact ⟨b', idx, 0, by dsimp only at hlen; simp only [qSize]; omega,
        hline, hwl, Nat.zero_le _, rfl, rfl, hold⟩
  | .fvar v => fun _ b _ _ ws₁ ws₂ _ _ _ _ _ hwl _ _ => by
      rcases emitGuardRefl b G (witToFrege (n + m) (env v)) with ⟨⟨b', idx⟩, hlen, hline, hold⟩
      exact ⟨b', idx, 0, by dsimp only at hlen; simp only [qSize]; omega,
        hline, hwl, Nat.zero_le _, rfl, rfl, hold⟩
  | .bvar k => fun _ b benv₁ benv₂ ws₁ ws₂ bIdxs _ hbl _ hb hwl _ _ => by
      by_cases hk : k < benv₁.length
      · exact ⟨b, bIdxs.getD k 0, 0, Nat.le_add_right _ _, hb k hk, hwl, Nat.zero_le _, rfl, rfl,
          fun _ _ hj => hj⟩
      · have h1 : benv₁.getD k none = none := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have h2 : benv₂.getD k none = none := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rcases emitGuardRefl b G .falsum with ⟨⟨b', idx⟩, hlen, hline, hold⟩
        exact ⟨b', idx, 0, by dsimp only at hlen; simp only [qSize]; omega,
          by simp only [instWitAux, h1, h2, witToFrege]; exact hline, hwl, Nat.zero_le _, rfl, rfl, hold⟩
  | .neg φ => fun pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw => by
      rcases emitGuardInstCongrAux G env φ (!pos) b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs
        hbl hbi hb hwl hwi hw with ⟨b0, i0, kD, h0len, h0line, h0rem, h0kLe, h0d1, h0d2, h0old⟩
      let A1 := (instWitAux (n + m) benv₁ env (!pos) φ ws₁).1
      let A2 := (instWitAux (n + m) benv₂ env (!pos) φ ws₂).1
      rcases emitBS b0 csIffNeg (sub2 A1 A2) with ⟨⟨b1, i1⟩, h1len, h1line, h1old⟩
      let σ := sub3 G (fregeIff A1 A2) (fregeIff A1.neg A2.neg)
      rcases emitBSMP2 b1 csGuardMP1 σ i1 i0 h1line (h1old _ _ h0line) with ⟨⟨b2, i2⟩, h2len, h2line, h2old⟩
      have h01 := g0_le_g1SchemaMax
      refine ⟨b2, i2, kD, ?_, h2line, h0rem, h0kLe, h0d1, h0d2,
        fun j ψ hj => h2old j ψ (h1old j ψ (h0old j ψ hj))⟩
      dsimp only at h1len h2len; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ => fun pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw => by
      have h1 := emitGuardInstCongrAux G env φ pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw
      rcases emitGuardCongrPair csIffAnd hb hwi hw h1
        (fun b' w1 w2 wI hb' => emitGuardInstCongrAux G env ψ pos b' benv₁ benv₂ w1 w2 bIdxs wI hbl hbi hb') with
        ⟨⟨b3, i3, kD⟩, h3len, h3line, h3rem, h3kLe, h3d1, h3d2, h3old⟩
      refine ⟨b3, i3, kD, by dsimp only at h3len; rw [qSize]; exact h3len, ?_, h3rem, h3kLe, h3d1, h3d2, h3old⟩
      simpa only [instWitAux, fregeAnd, FregeFormula.neg, substFormula, v0, v1, v2, v3, sub4,
        Fin.val_zero, Fin.val_one, Fin.val_two] using h3line
  | .or φ ψ => fun pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw => by
      have h1 := emitGuardInstCongrAux G env φ pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw
      rcases emitGuardCongrPair csIffOr hb hwi hw h1
        (fun b' w1 w2 wI hb' => emitGuardInstCongrAux G env ψ pos b' benv₁ benv₂ w1 w2 bIdxs wI hbl hbi hb') with
        ⟨⟨b3, i3, kD⟩, h3len, h3line, h3rem, h3kLe, h3d1, h3d2, h3old⟩
      refine ⟨b3, i3, kD, by dsimp only at h3len; rw [qSize]; exact h3len, ?_, h3rem, h3kLe, h3d1, h3d2, h3old⟩
      simpa only [instWitAux, fregeOr, FregeFormula.neg, substFormula, v0, v1, v2, v3, sub4,
        Fin.val_zero, Fin.val_one, Fin.val_two] using h3line
  | .imp φ ψ => fun pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw => by
      have h1 := emitGuardInstCongrAux G env φ (!pos) b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw
      rcases emitGuardCongrPair csIffImp hb hwi hw h1
        (fun b' w1 w2 wI hb' => emitGuardInstCongrAux G env ψ pos b' benv₁ benv₂ w1 w2 bIdxs wI hbl hbi hb') with
        ⟨⟨b3, i3, kD⟩, h3len, h3line, h3rem, h3kLe, h3d1, h3d2, h3old⟩
      refine ⟨b3, i3, kD, by dsimp only at h3len; rw [qSize]; exact h3len, ?_, h3rem, h3kLe, h3d1, h3d2, h3old⟩
      simpa only [instWitAux, substFormula, v0, v1, v2, v3, sub4,
        Fin.val_zero, Fin.val_one, Fin.val_two] using h3line
  | .ex body => fun pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw => by
      cases pos with
      | false =>
          rcases emitGuardRefl b G .falsum with ⟨⟨b', idx⟩, hlen, hline, hold⟩
          exact ⟨b', idx, 0, by
              dsimp only at hlen; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
            hline, hwl, Nat.zero_le _, rfl, rfl, hold⟩
      | true =>
          rcases emitGuardCongrQuant G env body true b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs
            hbl hbi hb hwl hwi hw (fun b' => emitGuardInstCongrAux G env body true b') with
            ⟨⟨b', idx, kD⟩, hlen, hline, hrem, hkLe, hd1, hd2, hold⟩
          exact ⟨b', idx, kD, by dsimp only at hlen; rw [qSize]; exact hlen,
            by cases ws₁ <;> cases ws₂ <;> exact hline, by cases ws₁ <;> cases ws₂ <;> exact hrem,
            hkLe, by cases ws₁ <;> exact hd1, by cases ws₂ <;> exact hd2, hold⟩
  | .all body => fun pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw => by
      cases pos with
      | true =>
          rcases emitGuardRefl b G .falsum with ⟨⟨b', idx⟩, hlen, hline, hold⟩
          exact ⟨b', idx, 0, by
              dsimp only at hlen; simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega,
            hline, hwl, Nat.zero_le _, rfl, rfl, hold⟩
      | false =>
          rcases emitGuardCongrQuant G env body false b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs
            hbl hbi hb hwl hwi hw (fun b' => emitGuardInstCongrAux G env body false b') with
            ⟨⟨b', idx, kD⟩, hlen, hline, hrem, hkLe, hd1, hd2, hold⟩
          exact ⟨b', idx, kD, by dsimp only at hlen; rw [qSize]; exact hlen,
            by cases ws₁ <;> cases ws₂ <;> exact hline, by cases ws₁ <;> cases ws₂ <;> exact hrem,
            hkLe, by cases ws₁ <;> exact hd1, by cases ws₂ <;> exact hd2, hold⟩

/-- Emit a guarded equivalence `G → (instWitAux benv₁ φ ws₁ ↔ instWitAux benv₂ φ ws₂)` from
per-slot guarded witness equivalences, in `≤ 5 * qSize φ * g1SchemaMax` steps. -/
def emitGuardInstCongr {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (G : FregeFormula (n + m)) (env : Nat → WitVal)
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    (pos : Bool) (φ : QForm) (benv₁ benv₂ ws₁ ws₂ : List WitVal)
    (bIdxs wIdxs : List Nat)
    (hbl : benv₁.length = benv₂.length) (hbi : bIdxs.length = benv₁.length)
    (hb : ∀ k < benv₁.length, b.HasLine (bIdxs.getD k 0)
      (.imp G (fregeIff (witToFrege (n + m) (benv₁.getD k none))
        (witToFrege (n + m) (benv₂.getD k none)))))
    (hwl : ws₁.length = ws₂.length) (hwi : wIdxs.length = ws₁.length)
    (hw : ∀ k < ws₁.length, b.HasLine (wIdxs.getD k 0)
      (.imp G (fregeIff (witToFrege (n + m) (ws₁.getD k none))
        (witToFrege (n + m) (ws₂.getD k none))))) :
    GuardCongrRes G env b pos φ benv₁ benv₂ ws₁ ws₂ :=
  emitGuardInstCongrAux G env φ pos b benv₁ benv₂ ws₁ ws₂ bIdxs wIdxs hbl hbi hb hwl hwi hw

/-- Result bundle returned by `emitMuxVec` for a vector of `ite` witness MUX extension variables. -/
structure MuxVecRes {n : Nat} (st : EFState n) (P : FregeFormula (n + st.m))
    (wsT wsF : List WitVal) where
  st' : EFState n
  wsM : List WitVal
  idxsT : List Nat
  idxsF : List Nat
  hm : st'.m = st.m + wsT.length
  hlen : st'.b.lines.length ≤ st.b.lines.length + 3 * wsT.length * g1SchemaMax
  hmlen : wsM.length = wsT.length
  htlen : idxsT.length = wsT.length
  hflen : idxsF.length = wsT.length
  hmlt : ∀ w ∈ wsM, witLt (n + st'.m) w
  hT : ∀ k < wsT.length, st'.HasLine (idxsT.getD k 0)
    (.imp (liftF (by rw [hm]; omega) P)
      (fregeIff (witToFrege (n + st'.m) (wsT.getD k none))
        (witToFrege (n + st'.m) (wsM.getD k none))))
  hF : ∀ k < wsT.length, st'.HasLine (idxsF.getD k 0)
    (.imp (liftF (by rw [hm]; omega) P).neg
      (fregeIff (witToFrege (n + st'.m) (wsF.getD k none))
        (witToFrege (n + st'.m) (wsM.getD k none))))
  hold : ∀ j ψ, st.HasLine j ψ → st'.HasLine j (liftF (by rw [hm]; omega) ψ)

/-- Allocate `ite` MUX extension variables merging two witness vectors `wsT` and `wsF` on guard `P`. -/
def emitMuxVec {n : Nat} :
    (st : EFState n) → (P : FregeFormula (n + st.m)) → (wsT wsF : List WitVal) →
    wsT.length = wsF.length →
    (∀ w ∈ wsT, witLt (n + st.m) w) → (∀ w ∈ wsF, witLt (n + st.m) w) →
    MuxVecRes st P wsT wsF
  | st, P, [], [], _, _, _ =>
      { st' := st, wsM := [], idxsT := [], idxsF := [], hm := rfl,
        hlen := by simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        hmlen := rfl, htlen := rfl, hflen := rfl,
        hmlt := fun _ hw => False.elim (List.not_mem_nil hw),
        hT := fun _ hk => False.elim (Nat.not_lt_zero _ hk),
        hF := fun _ hk => False.elim (Nat.not_lt_zero _ hk),
        hold := fun _ _ hj => by simpa only [liftF_refl] using hj }
  | _, _, [], _ :: _, hlen, _, _ | _, _, _ :: _, [], hlen, _, _ => by
      simp only [List.length_nil, List.length_cons] at hlen; omega
  | st, P, wT :: rT, wF :: rF, hlen, hltT, hltF => by
      let defF := fregeIte P (witToFrege (n + st.m) wT) (witToFrege (n + st.m) wF)
      rcases st.allocExt defF with ⟨st1, alIdx, alHm, alHlen, alHiff, alHold⟩
      let eIdx := n + st.m
      have h1 : n + st.m ≤ n + st1.m := by rw [alHm]; omega
      let P1 := liftF h1 P
      have hWT1 : liftF h1 (witToFrege (n + st.m) wT) = witToFrege (n + st1.m) wT :=
        liftF_witToFrege h1 (hltT wT List.mem_cons_self)
      have hWF1 : liftF h1 (witToFrege (n + st.m) wF) = witToFrege (n + st1.m) wF :=
        liftF_witToFrege h1 (hltF wF List.mem_cons_self)
      have hDef1 : liftF h1 defF =
          fregeIte P1 (witToFrege (n + st1.m) wT) (witToFrege (n + st1.m) wF) := by
        simp only [defF, fregeIte, liftF_fregeAnd, liftF, liftF_neg, hWT1, hWF1, P1]
      have hIff1 : st1.b.HasLine alIdx
          (fregeIff (.var ⟨eIdx, by rw [alHm]; omega⟩)
            (fregeIte P1 (witToFrege (n + st1.m) wT) (witToFrege (n + st1.m) wF))) := by
        rwa [hDef1] at alHiff
      let σIte := sub4 P1 (witToFrege (n + st1.m) wT) (witToFrege (n + st1.m) wF)
        (.var ⟨eIdx, by rw [alHm]; omega⟩)
      rcases emitBSMP1 st1.b csIteTrue σIte alIdx hIff1 with ⟨⟨b1, idx1⟩, h1len, h1line, h1old, _, _⟩
      rcases emitBSMP1 b1 csIteFalse σIte alIdx (h1old _ _ hIff1) with ⟨⟨b2, idx2⟩, h2len, h2line, h2old, _, _⟩
      let st2 := st1.withB b2
      rcases emitMuxVec st2 P1 rT rF (by simp only [List.length_cons] at hlen; omega)
        (fun w hw => witLt_mono h1 (hltT w (List.mem_cons_of_mem _ hw)))
        (fun w hw => witLt_mono h1 (hltF w (List.mem_cons_of_mem _ hw))) with
        ⟨stFin, wsM, idxsT, idxsF, hrm, hrlen, hrmlen, hrtlen, hrflen, hrmlt, hrT, hrF, hrold⟩
      have hmFin : stFin.m = st.m + (wT :: rT).length := by
        dsimp only [st2, EFState.withB] at hrm; simp only [List.length_cons]; omega
      have h2 : n + st1.m ≤ n + stFin.m := by dsimp only [st2, EFState.withB] at hrm; omega
      have h01 := g0_le_g1SchemaMax
      have hliftP : liftF h2 (liftF h1 P) = liftF (by rw [hmFin]; omega) P := liftF_comp h1 h2 P
      have hltE : eIdx < n + stFin.m := by simp only [eIdx, hmFin, List.length_cons]; omega
      have hEqW : witToFrege (n + stFin.m) (some eIdx) = .var ⟨eIdx, hltE⟩ := by
        simp only [witToFrege, hltE, ↓reduceDIte]
      have hwLiftT : liftF h2 (witToFrege (n + st1.m) wT) = witToFrege (n + stFin.m) wT :=
        liftF_witToFrege h2 (witLt_mono h1 (hltT wT List.mem_cons_self))
      have hwLiftF : liftF h2 (witToFrege (n + st1.m) wF) = witToFrege (n + stFin.m) wF :=
        liftF_witToFrege h2 (witLt_mono h1 (hltF wF List.mem_cons_self))
      refine
        { st' := stFin, wsM := some eIdx :: wsM, idxsT := idx1 :: idxsT,
          idxsF := idx2 :: idxsF, hm := hmFin, hlen := ?_,
          hmlen := by simp only [List.length_cons, hrmlen],
          htlen := by simp only [List.length_cons, hrtlen],
          hflen := by simp only [List.length_cons, hrflen],
          hmlt := fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw'
            · simp only [witLt, eIdx, hmFin, List.length_cons]; omega
            · exact hrmlt w hw',
          hT := fun k hk => ?_, hF := fun k hk => ?_, hold := fun j ψ hj => ?_ }
      · dsimp only [st2, EFState.withB] at hrlen; dsimp only at h1len h2len
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul] at hrlen ⊢; omega
      · cases k with
        | zero =>
            have hr1 : b1.HasLine idx1
                (.imp P1 (fregeIff (witToFrege (n + st1.m) wT) (.var ⟨eIdx, by rw [alHm]; omega⟩))) := h1line
            have h0 := hrold idx1 _ (h2old _ _ hr1)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hEqW]
            change stFin.HasLine idx1 (liftF h2 (.imp (liftF h1 P)
              (fregeIff (witToFrege (n + st1.m) wT) (.var ⟨eIdx, by rw [alHm]; omega⟩)))) at h0
            rw [liftF, liftF_fregeIff, hliftP, hwLiftT] at h0; exact h0
        | succ k' =>
            simp only [List.length_cons] at hk
            have hk' := hrT k' (by omega)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            change stFin.HasLine (idxsT.getD k' 0) (.imp (liftF h2 (liftF h1 P)) _) at hk'
            rw [hliftP] at hk'; simpa only [List.getD_eq_getElem?_getD] using hk'
      · cases k with
        | zero =>
            have hr2 : b2.HasLine idx2
                (.imp P1.neg (fregeIff (witToFrege (n + st1.m) wF) (.var ⟨eIdx, by rw [alHm]; omega⟩))) :=
              h2line
            have h0 := hrold idx2 _ hr2
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hEqW]
            change stFin.HasLine idx2 (liftF h2 (.imp (liftF h1 P).neg
              (fregeIff (witToFrege (n + st1.m) wF) (.var ⟨eIdx, by rw [alHm]; omega⟩)))) at h0
            rw [liftF, liftF_neg, liftF_fregeIff, hliftP, hwLiftF] at h0; exact h0
        | succ k' =>
            simp only [List.length_cons] at hk
            have hk' := hrF k' (by omega)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            change stFin.HasLine (idxsF.getD k' 0) (.imp (liftF h2 (liftF h1 P)).neg _) at hk'
            rw [hliftP] at hk'; simpa only [List.getD_eq_getElem?_getD] using hk'
      · have h0 := hrold j _ (h2old _ _ (h1old _ _ (alHold j ψ hj)))
        have hlift : liftF h2 (liftF h1 ψ) = liftF (by rw [hmFin]; omega) ψ := liftF_comp h1 h2 ψ
        exact hlift ▸ h0

/-- Merge two guarded sequent implications under `P` and `¬P` into `LM → RM` via guarded equivalences. -/
def emitCaseMerge {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    {P LT LF LM RT RF RM : FregeFormula (n + m)}
    (iT iF iLT iRT iLF iRF : Nat)
    (hT : b.HasLine iT (.imp P (.imp LT RT))) (hF : b.HasLine iF (.imp P.neg (.imp LF RF)))
    (hLT : b.HasLine iLT (.imp P (fregeIff LT LM))) (hRT : b.HasLine iRT (.imp P (fregeIff RT RM)))
    (hLF : b.HasLine iLF (.imp P.neg (fregeIff LF LM))) (hRF : b.HasLine iRF (.imp P.neg (fregeIff RF RM))) :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat //
      r.1.lines.length ≤ b.lines.length + 5 * g1SchemaMax ∧
      r.1.HasLine r.2 (.imp LM RM) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  have r1 := emitBSMP2 b csGuardSeqL (sub4 P LT LM RT) iLT iT hLT hT
  have r2 := emitBSMP2 r1.1.1 csGuardSeqR (sub4 P LM RT RM) iRT r1.1.2 (r1.2.2.2 _ _ hRT) r1.2.2.1
  have r3 := emitBSMP2 r2.1.1 csGuardSeqL (sub4 P.neg LF LM RF) iLF iF
    (r2.2.2.2 _ _ (r1.2.2.2 _ _ hLF)) (r2.2.2.2 _ _ (r1.2.2.2 _ _ hF))
  have r4 := emitBSMP2 r3.1.1 csGuardSeqR (sub4 P.neg LM RF RM) iRF r3.1.2
    (r3.2.2.2 _ _ (r2.2.2.2 _ _ (r1.2.2.2 _ _ hRF))) r3.2.2.1
  have r5 := emitBSMP2 r4.1.1 csCases (sub2 P (.imp LM RM)) r2.1.2 r4.1.2
    (r4.2.2.2 _ _ (r3.2.2.2 _ _ r2.2.2.1)) r4.2.2.1
  have h01 := g0_le_g1SchemaMax
  refine ⟨r5.1, ?_, r5.2.2.1, fun j ψ hj =>
    r5.2.2.2 j ψ (r4.2.2.2 j ψ (r3.2.2.2 j ψ (r2.2.2.2 j ψ (r1.2.2.2 j ψ hj))))⟩
  have := r1.2.1; have := r2.2.1; have := r3.2.1; have := r4.2.1; have := r5.2.1; omega

end PNP.QuantifiedFregeG
