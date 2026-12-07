/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedBoundedArithmeticCore
import PNP.V0ExtSubstCong
import PNP.KNTConservationAndVTC0Search

/-!
# Bounded Replacement Schemas (`BB(Σ^b_0)`, `BB(Σ^b_1)`, `BB(Σ^B_0)`, `BB(Σ^B_1)`) and Weak Arithmetic

This module formalizes the Bounded Replacement (Collection) schemas of Cook & Thapen
(*ACM Trans. Comput. Logic* 7(4):749–764, 2006, `doi:10.1145/1183278.1183283`) in both first-order
(`PV₁`/`S¹₂`, pure and relativized) and second-order (`V⁰`/`VTC⁰`/`V¹`) bounded arithmetic, building
directly on the syntactic sequent calculi of `PNP.RelativizedBoundedArithmeticCore`,
`PNP.SecondOrderBoundedArithCalculi`, and `PNP.V0ExtSubstCong`.

## Architecture

1. **Section 1 — First-Order Bounded Replacement `BB(Σ^b_0)` and `BB(Σ^b_1)` & `S¹₂ ⊢ BB(Σ^b_1)`:**
   - Defines fixed-width sequence bounds (`relBBBound`) and entry projection (`relBBEntry`) over
     `RelPV1Term`, the syntactic replacement premise (`relBBPremise`), prenex conclusion
     (`relBBConclusion`), and implication schema (`relBBSchemaForm`), plus pure (oracle-free)
     lifting `liftPureTermToRel` / `liftPureBussForm`.
   - Defines the syntactic sequent calculi `RelPV1BBProof .bb0` (`PV₁(α) + BB(Σ^b_0(α))`) and
     `RelPV1BBProof .bb1` (`PV₁(α) + BB(Σ^b_1(α))`), proves **syntactically inside `S12AlphaProof`**
     that `S¹₂(α) ⊢ BB(Σ^b_1(α))` (`s12Alpha_proves_bbSigma1b`) via `Σ₁ᵇ(α)-PIND`, and establishes
     the syntactic tower `PV₁(α) ⊆ PV₁(α) + BB(Σ^b_0(α)) ⊆ PV₁(α) + BB(Σ^b_1(α)) ⊆ S¹₂(α)`.
2. **Section 2 — `C⁰_2` vs. `Δ^b_1-CR` (`TC⁰` Counting-Replacement Boundary):**
   - Formalizes `Δ^b_1` bit-comprehension / replacement (`delta1bCRBody`, `delta1bCRConclusion`),
     proves syntactically that `BB(Σ^b_0)` entails `Δ^b_1-CR` in `PV₁(α) + BB(Σ^b_0(α))` and
     `S¹₂(α)`, extracts exact characteristic bit-vectors (`delta1bCRConclusion_extracts_characteristic_bits`),
     and bridges to the second-order `V⁰ ⊊ VTC⁰ ⊆ V¹` counting boundary.
3. **Section 3 — Second-Order Bounded Replacement `BB(Σ^B_0)` and `BB(Σ^B_1)` & `V¹ ⊢ BB(Σ^B_1)`:**
   - Defines 2D flat-string row projection (`rowStrDef`), pair-row projection for `BB(Σ^B_1)`
     (`bb1RowLeftDef`, `bb1RowRightDef`), and the syntactic calculi `V0BB0Proof`
     (`V⁰ + BB(Σ^B_0)`) and `V0BB1Proof` (`V⁰ + BB(Σ^B_1)`).
   - Proves **syntactically inside `V1Proof`** using `indSigmaB1`, `comp`, and
     `v0Ext_substStr_extCong` that `V¹ ⊢ BB(Σ^B_0)` (`v1_proves_bbSigmaB0`) and `V¹ ⊢ BB(Σ^B_1)`
     (`v1_proves_bbSigmaB1`), yielding the syntactic tower
     `V⁰ ⊆ V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1) ⊆ V¹`.
4. **Section 4 — Exact Prenex Normal Form Equivalence:**
   - Proves syntactically in `RelPV1BBProof` (`relPV1BB_proves_bb_converse`) that prenex
     replacement conclusions always entail their non-prenex premises, while adding `BB(Σ^b_i)`
     yields exact equivalence (`relPV1BB_prenex_equiv`).
   - Defines `PrenexSharpSigma1b` (formulas built from `Σ^b_0` using `∧`, `∨`, `∃x ≤ t`, and
     sharply bounded `∀i ≤ |a| ∃x ≤ b`) and proves the full inductive prenex normal form theorem
     (`sharpClosedSigma1b_prenex_normal_form`), plus the exact second-order prenex equivalence
     (`so_prenex_normal_form_iff_bb`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.CookThapenReplacement

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPHHierarchy
open PNP.KNTSecondOrder

/-! ## Section 1: First-Order Bounded Replacement `BB(Σ^b_0)`, `BB(Σ^b_1)`, & `S¹₂ ⊢ BB(Σ^b_1)` -/

/-- Lift a term from context `ctx` into `ctx + 2` by shifting all free variables up by two. -/
def weakenRelTerm2 {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term (ctx + 2) :=
  weakenRelTerm (weakenRelTerm t)

/-- Lift a formula from context `ctx` into `ctx + 2` by shifting all free variables up by two. -/
def weakenRelForm2 {ctx : Nat} (φ : RelBussForm ctx) : RelBussForm (ctx + 2) :=
  weakenRelForm (weakenRelForm φ)

/-- Lift a term from context `ctx` into `ctx + 3` by shifting all free variables up by three. -/
def weakenRelTerm3 {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term (ctx + 3) :=
  weakenRelTerm (weakenRelTerm2 t)

/-- Context-shifting renaming `Fin ctx → Fin (ctx + r)` adding `r` to every variable index. -/
def shiftRen (ctx r : Nat) : Fin ctx → Fin (ctx + r) :=
  fun ⟨j, hj⟩ => ⟨j + r, by omega⟩

/-- Context-shifting renaming preserving the two innermost bound variables `0, 1` and shifting
outer variables by `r`. -/
def shift2Ren (ctx r : Nat) : Fin (ctx + 2) → Fin (ctx + r + 2) :=
  fun ⟨kv, hkv⟩ =>
    match kv with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨1, by omega⟩
    | j + 2 => ⟨j + r + 2, by omega⟩

/-- Simultaneous substitution sending variable `0 ↦ xTerm`, variable `1 ↦ iTerm`, and `k + 2 ↦ var k`. -/
def relSubstTwo {ctx : Nat} (xTerm iTerm : RelPV1Term ctx) : Fin (ctx + 2) → RelPV1Term ctx :=
  fun ⟨kv, hkv⟩ =>
    match kv with
    | 0 => xTerm
    | 1 => iTerm
    | j + 2 => .var ⟨j, by omega⟩

/-- Simultaneous substitution sending variable `0 ↦ xTerm`, variable `1 ↦ iTerm`, and
`k + 2 ↦ var (k + r)` into an extended context `ctx + r`. -/
def relSubstTwoShift {ctx r : Nat} (xTerm iTerm : RelPV1Term (ctx + r)) :
    Fin (ctx + 2) → RelPV1Term (ctx + r) :=
  fun ⟨kv, hkv⟩ =>
    match kv with
    | 0 => xTerm
    | 1 => iTerm
    | j + 2 => .var ⟨j + r, by omega⟩

/-- Semantics of `weakenRelTerm2` under two prepended variable bindings. -/
theorem evalRelTerm_weaken2 (α : Oracle) {ctx : Nat} (v₀ v₁ : Nat) (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) :
    evalRelTerm α (consEnv v₀ (consEnv v₁ ρ)) (weakenRelTerm2 t) = evalRelTerm α ρ t := by
  simp only [weakenRelTerm2, weakenRelTerm, evalRelTerm_weaken]

/-- Semantics of `weakenRelTerm3` under three prepended variable bindings. -/
theorem evalRelTerm_weaken3 (α : Oracle) {ctx : Nat} (v₀ v₁ v₂ : Nat) (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) :
    evalRelTerm α (consEnv v₀ (consEnv v₁ (consEnv v₂ ρ))) (weakenRelTerm3 t) =
      evalRelTerm α ρ t := by
  simp only [weakenRelTerm3, weakenRelTerm2, weakenRelTerm, evalRelTerm_weaken]

/-- Semantics of `relSubstTwo` on `RelBussForm`. -/
theorem relSat_substTwo (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (xTerm iTerm : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelSat α ρ (φ.subst (relSubstTwo xTerm iTerm)) ↔
      RelSat α (consEnv (evalRelTerm α ρ xTerm) (consEnv (evalRelTerm α ρ iTerm) ρ)) φ := by
  rw [relSat_subst]
  have henv : (fun k : Fin (ctx + 2) => evalRelTerm α ρ (relSubstTwo xTerm iTerm k)) =
      consEnv (evalRelTerm α ρ xTerm) (consEnv (evalRelTerm α ρ iTerm) ρ) := by
    funext ⟨kv, hkv⟩
    cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  rw [henv]

/-- Semantics of `relSubstTwoShift` at shift `r = 2` (`var 0 = i`, `var 1 = w`). -/
theorem relSat_substTwoShift2 (α : Oracle) {ctx : Nat} (v₀ v₁ : Nat) (ρ : Fin ctx → Nat)
    (xTerm iTerm : RelPV1Term (ctx + 2)) (φ : RelBussForm (ctx + 2)) :
    RelSat α (consEnv v₀ (consEnv v₁ ρ)) (φ.subst (relSubstTwoShift (r := 2) xTerm iTerm)) ↔
      RelSat α (consEnv (evalRelTerm α (consEnv v₀ (consEnv v₁ ρ)) xTerm)
        (consEnv (evalRelTerm α (consEnv v₀ (consEnv v₁ ρ)) iTerm) ρ)) φ := by
  rw [relSat_subst]
  have henv : (fun k : Fin (ctx + 2) =>
      evalRelTerm α (consEnv v₀ (consEnv v₁ ρ)) (relSubstTwoShift (r := 2) xTerm iTerm k)) =
      consEnv (evalRelTerm α (consEnv v₀ (consEnv v₁ ρ)) xTerm)
        (consEnv (evalRelTerm α (consEnv v₀ (consEnv v₁ ρ)) iTerm) ρ) := by
    funext ⟨kv, hkv⟩
    cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  rw [henv]
private theorem evalRelPV1_liftPure_local (α : Oracle) {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalRelPV1 α (liftPureToRel f) xs = evalPV1Pure f xs := by simp only [evalRelPV1, evalRelPV1WithQueries_liftPure]
private theorem evalRelTerm_relPair (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (a b : RelPV1Term ctx) :
    evalRelTerm α ρ (relPairTerm a b) = pairNat (evalRelTerm α ρ a) (evalRelTerm α ρ b) := by
  simp only [relPairTerm, evalRelTerm, evalRelPV1_liftPure_local, evalPV1Pure_pairPV1Func]; rfl
private theorem evalRelTerm_relFst (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (p : RelPV1Term ctx) :
    evalRelTerm α ρ (relFstTerm p) = fstNat (evalRelTerm α ρ p) := by
  simp only [relFstTerm, evalRelTerm, evalRelPV1_liftPure_local, evalPV1Pure_fstPV1Func]
private theorem evalRelTerm_relSnd (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (p : RelPV1Term ctx) :
    evalRelTerm α ρ (relSndTerm p) = sndNat (evalRelTerm α ρ p) := by
  simp only [relSndTerm, evalRelTerm, evalRelPV1_liftPure_local, evalPV1Pure_sndPV1Func]
private theorem evalRelTerm_relZero (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalRelTerm α ρ (relZeroTerm : RelPV1Term ctx) = 0 := rfl
private theorem evalRelTerm_relOne (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalRelTerm α ρ (relOneTerm : RelPV1Term ctx) = 1 := rfl
private theorem evalRelTerm_relSeqGet (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (s y : RelPV1Term ctx) :
    evalRelTerm α ρ (relSeqGetTerm s y) = seqGetNat (evalRelTerm α ρ s) (evalRelTerm α ρ y) := by
  simp only [relSeqGetTerm, evalRelTerm, evalRelPV1_liftPure_local, evalPV1Pure_seqGetPV1Func]; rfl

/-- Fixed-width polynomial array bound `smash (s1 a) b` (`= 2 ^ ((|a| + 1) * |b|)`) for packing
`|a| + 1` witnesses each bounded by `b`. -/
def relBBBound {ctx : Nat} (a b : RelPV1Term ctx) : RelPV1Term ctx :=
  relSmashTerm (relS1Term a) b

/-- Entry projection `[w]_i` decoding slot `i ≤ |a|` from fixed-width sequence `w` of entry width
`|b|` and index mask `a`. -/
def relBBEntry {ctx : Nat} (b a w i : RelPV1Term ctx) : RelPV1Term ctx :=
  relSeqGetTerm (relPairTerm (relPairTerm b a) w) i

/-- Replacement premise `∀i ≤ |a|, ∃x ≤ b, φ(i, x)` where `φ` has `var 0 = x` and `var 1 = i`. -/
def relBBPremise {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm ctx :=
  .allSharp a (.exB (weakenRelTerm b) φ)

/-- Inner entry verification body in context `ctx + 2` (`var 0 = i`, `var 1 = w`):
`[w]_i ≤ b ∧ φ(i, [w]_i)`. -/
def relBBEntryBody {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + 2) :=
  let b2 := weakenRelTerm2 b
  let a2 := weakenRelTerm2 a
  let entry := relBBEntry b2 a2 (.var 1) (.var 0)
  .conj (.le entry b2) (φ.subst (relSubstTwoShift (r := 2) entry (.var 0)))

/-- Prenex replacement conclusion `∃w ≤ smash (s1 a) b, ∀i ≤ |a|, [w]_i ≤ b ∧ φ(i, [w]_i)`. -/
def relBBConclusion {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm ctx :=
  .exB (relBBBound a b) (.allSharp (weakenRelTerm a) (relBBEntryBody a b φ))

/-- Full first-order Bounded Replacement schema implication `BB(φ; a, b)`:
`(∀i ≤ |a|, ∃x ≤ b, φ(i, x)) → (∃w ≤ smash (s1 a) b, ∀i ≤ |a|, [w]_i ≤ b ∧ φ(i, [w]_i))`. -/
def relBBSchemaForm {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm ctx :=
  .impl (relBBPremise a b φ) (relBBConclusion a b φ)

/-- Complexity level selector for Bounded Replacement schemas: `bb0` (`BB(Σ^b_0)`) and `bb1`
(`BB(Σ^b_1)`). -/
inductive RelBBLevel : Type where
  | bb0
  | bb1
  deriving DecidableEq, Repr

/-- Formula side-condition matching a `RelBBLevel` (`IsRelSigma0b` for `bb0`, `IsRelSigma1b` for
`bb1`). -/
def RelBBLevel.Allows (lvl : RelBBLevel) {ctx : Nat} (φ : RelBussForm ctx) : Prop :=
  match lvl with
  | .bb0 => IsRelSigma0b φ = true
  | .bb1 => IsRelSigma1b φ = true

/-- `IsRelSigma1b` is preserved by `relBBPremise`. -/
theorem isRelSigma1b_relBBPremise {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2))
    (hφ : IsRelSigma1b φ = true) : IsRelSigma1b (relBBPremise a b φ) = true := by
  simp only [relBBPremise, IsRelSigma1b, hφ]

/-- `IsRelSigma1b` is preserved by `relBBEntryBody`. -/
theorem isRelSigma1b_relBBEntryBody {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2))
    (hφ : IsRelSigma1b φ = true) : IsRelSigma1b (relBBEntryBody a b φ) = true := by
  simp only [relBBEntryBody, IsRelSigma1b, Bool.true_and]; rw [isRelSigma1b_subst]; exact hφ

/-- `IsRelSigma1b` is preserved by `relBBConclusion`. -/
theorem isRelSigma1b_relBBConclusion {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2))
    (hφ : IsRelSigma1b φ = true) : IsRelSigma1b (relBBConclusion a b φ) = true := by
  simp only [relBBConclusion, IsRelSigma1b]; exact isRelSigma1b_relBBEntryBody a b φ hφ

/-- Exact standard-model semantics of `relBBPremise`. -/
theorem relSat_relBBPremise (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelSat α ρ (relBBPremise a b φ) ↔
      ∀ i : Nat, i ≤ bitLen (evalRelTerm α ρ a) →
        ∃ x : Nat, x ≤ evalRelTerm α ρ b ∧ RelSat α (consEnv x (consEnv i ρ)) φ := by
  simp only [relBBPremise, RelSat, weakenRelTerm, evalRelTerm_weaken]

/-- Exact standard-model semantics of `relBBConclusion`. -/
theorem relSat_relBBConclusion (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelSat α ρ (relBBConclusion a b φ) ↔
      ∃ w : Nat, w ≤ smash (2 * evalRelTerm α ρ a + 1) (evalRelTerm α ρ b) ∧
        ∀ i : Nat, i ≤ bitLen (evalRelTerm α ρ a) →
          let e := seqGetNat (pairNat (pairNat (evalRelTerm α ρ b) (evalRelTerm α ρ a)) w) i
          e ≤ evalRelTerm α ρ b ∧ RelSat α (consEnv e (consEnv i ρ)) φ := by
  simp only [relBBConclusion, relBBBound, RelSat, weakenRelTerm, evalRelTerm_weaken]
  have hbound : evalRelTerm α ρ (relSmashTerm (relS1Term a) b) =
      smash (2 * evalRelTerm α ρ a + 1) (evalRelTerm α ρ b) := by
    simp only [relSmashTerm, relS1Term, evalRelTerm, evalRelPV1]; rfl
  rw [hbound]
  refine exists_congr fun w => and_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => ?_
  dsimp only [relBBEntryBody]; simp only [RelSat]; rw [relSat_substTwoShift2 α i w ρ _ (.var 0) φ]
  have hbi : evalRelTerm α (consEnv i (consEnv w ρ)) (weakenRelTerm2 b) = evalRelTerm α ρ b :=
    evalRelTerm_weaken2 α i w ρ b
  have hai : evalRelTerm α (consEnv i (consEnv w ρ)) (weakenRelTerm2 a) = evalRelTerm α ρ a :=
    evalRelTerm_weaken2 α i w ρ a
  have hentry : evalRelTerm α (consEnv i (consEnv w ρ))
      (relBBEntry (weakenRelTerm2 b) (weakenRelTerm2 a) (.var 1) (.var 0)) =
      seqGetNat (pairNat (pairNat (evalRelTerm α ρ b) (evalRelTerm α ρ a)) w) i := by
    simp only [relBBEntry, evalRelTerm_relSeqGet, evalRelTerm_relPair, hbi, hai]; rfl
  rw [hentry, hbi]; rfl

/-- Pure (oracle-free) lifting of a `PV1Term false` into `RelPV1Term`. -/
def liftPureTermToRel {ctx : Nat} : PV1Term false ctx → RelPV1Term ctx
  | .var i => .var i
  | .app f args => .app (liftPureToRel f) (fun i => liftPureTermToRel (args i))

/-- Evaluation of `liftPureTermToRel` is oracle-independent and agrees with `evalTermPure`. -/
theorem evalRelTerm_liftPure (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx, evalRelTerm α ρ (liftPureTermToRel t) = evalTermPure ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [liftPureTermToRel, evalRelTerm, evalRelPV1_liftPure_local, evalTermPure, evalTerm,
        evalPV1Pure]
      congr 1; funext i; exact evalRelTerm_liftPure α ρ (args i)

/-- Pure (oracle-free) lifting of a `BussForm` into `RelBussForm`. -/
def liftPureBussForm {ctx : Nat} : BussForm ctx → RelBussForm ctx
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (liftPureTermToRel t₁) (liftPureTermToRel t₂)
  | .le t₁ t₂ => .le (liftPureTermToRel t₁) (liftPureTermToRel t₂)
  | .neg φ => .neg (liftPureBussForm φ)
  | .conj φ ψ => .conj (liftPureBussForm φ) (liftPureBussForm ψ)
  | .disj φ ψ => .disj (liftPureBussForm φ) (liftPureBussForm ψ)
  | .impl φ ψ => .impl (liftPureBussForm φ) (liftPureBussForm ψ)
  | .exB t φ => .exB (liftPureTermToRel t) (liftPureBussForm φ)
  | .allB t φ => .allB (liftPureTermToRel t) (liftPureBussForm φ)
  | .exSharp t φ => .exSharp (liftPureTermToRel t) (liftPureBussForm φ)
  | .allSharp t φ => .allSharp (liftPureTermToRel t) (liftPureBussForm φ)

/-- `liftPureBussForm` preserves `Σ^b_0` classification. -/
theorem isRelSigma0b_liftPureBussForm {ctx : Nat} :
    ∀ φ : BussForm ctx, IsRelSigma0b (liftPureBussForm φ) = IsSigma0b φ
  | .bot | .top | .eq _ _ | .le _ _ | .exB _ _ | .allB _ _ => rfl
  | .neg φ | .exSharp _ φ | .allSharp _ φ => isRelSigma0b_liftPureBussForm φ
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by
      simp only [liftPureBussForm, IsRelSigma0b, IsSigma0b,
        isRelSigma0b_liftPureBussForm φ, isRelSigma0b_liftPureBussForm ψ]

/-- `liftPureBussForm` preserves `Σ^b_1` classification. -/
theorem isRelSigma1b_liftPureBussForm {ctx : Nat} :
    ∀ φ : BussForm ctx, IsRelSigma1b (liftPureBussForm φ) = IsSigma1b φ
  | .bot | .top | .eq _ _ | .le _ _ | .allB _ _ => rfl
  | .neg φ => isRelSigma0b_liftPureBussForm φ
  | .exB _ φ | .exSharp _ φ | .allSharp _ φ => isRelSigma1b_liftPureBussForm φ
  | .conj φ ψ | .disj φ ψ => by
      simp only [liftPureBussForm, IsRelSigma1b, IsSigma1b,
        isRelSigma1b_liftPureBussForm φ, isRelSigma1b_liftPureBussForm ψ]
  | .impl φ ψ => by
      simp only [liftPureBussForm, IsRelSigma1b, IsSigma1b,
        isRelSigma0b_liftPureBussForm φ, isRelSigma1b_liftPureBussForm ψ]

/-- Standard-model satisfaction of `liftPureBussForm` is oracle-independent and agrees identically
with `BussS12Witnessing.Sat`. -/
theorem relSat_liftPureBussForm (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
      RelSat α ρ (liftPureBussForm φ) ↔ Sat ρ φ
  | _, _, .bot => Iff.rfl
  | _, _, .top => Iff.rfl
  | _, ρ, .eq t₁ t₂ => by simp only [liftPureBussForm, RelSat, Sat, evalRelTerm_liftPure]
  | _, ρ, .le t₁ t₂ => by simp only [liftPureBussForm, RelSat, Sat, evalRelTerm_liftPure]
  | _, ρ, .neg φ => not_congr (relSat_liftPureBussForm α ρ φ)
  | _, ρ, .conj φ ψ => and_congr (relSat_liftPureBussForm α ρ φ) (relSat_liftPureBussForm α ρ ψ)
  | _, ρ, .disj φ ψ => or_congr (relSat_liftPureBussForm α ρ φ) (relSat_liftPureBussForm α ρ ψ)
  | _, ρ, .impl φ ψ => imp_congr (relSat_liftPureBussForm α ρ φ) (relSat_liftPureBussForm α ρ ψ)
  | _, ρ, .exB t φ => by
      simp only [liftPureBussForm, RelSat, Sat, evalRelTerm_liftPure]
      exact exists_congr fun y => and_congr_right fun _ => relSat_liftPureBussForm α _ φ
  | _, ρ, .allB t φ => by
      simp only [liftPureBussForm, RelSat, Sat, evalRelTerm_liftPure]
      exact forall_congr' fun y => imp_congr_right fun _ => relSat_liftPureBussForm α _ φ
  | _, ρ, .exSharp t φ => by
      simp only [liftPureBussForm, RelSat, Sat, evalRelTerm_liftPure]
      exact exists_congr fun y => and_congr_right fun _ => relSat_liftPureBussForm α _ φ
  | _, ρ, .allSharp t φ => by
      simp only [liftPureBussForm, RelSat, Sat, evalRelTerm_liftPure]
      exact forall_congr' fun y => imp_congr_right fun _ => relSat_liftPureBussForm α _ φ

/-! ### Subsection 1A: Term Substitution Algebra & `S¹₂(α) ⊢ BB(Σ^b_1(α))` -/

/-- Lift any `PV1AlphaSeqProof` (`PV₁(α)`) derivation into `S12AlphaProof` (`S¹₂(α)`). -/
def pv1AlphaSeq_to_s12Alpha :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PV1AlphaSeqProof ctx Γ Δ → S12AlphaProof ctx Γ Δ
  | _, _, _, .ax Γ Δ φ _ _ hΓ hΔ => .ax Γ Δ φ trivial trivial hΓ hΔ
  | _, _, _, .botL Γ Δ _ => .botL Γ Δ trivial
  | _, _, _, .topR Γ Δ _ => .topR Γ Δ trivial
  | _, _, _, .basicAx Γ Δ hb _ => .basicAx Γ Δ hb trivial
  | _, _, _, .weakenL Γ Δ φ _ p => .weakenL Γ Δ φ trivial (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .weakenR Γ Δ φ _ p => .weakenR Γ Δ φ trivial (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .exchangeL Δ hp p => .exchangeL Δ hp (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .exchangeR Γ hp p => .exchangeR Γ hp (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .contractL Γ Δ φ p => .contractL Γ Δ φ (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .contractR Γ Δ φ p => .contractR Γ Δ φ (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .negL Γ Δ φ hok p => .negL Γ Δ φ hok (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .negR Γ Δ φ hok p => .negR Γ Δ φ hok (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .conjL Γ Δ φ ψ p => .conjL Γ Δ φ ψ (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .conjR Γ Δ φ ψ _ p1 p2 =>
      .conjR Γ Δ φ ψ trivial (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .disjL Γ Δ φ ψ _ p1 p2 =>
      .disjL Γ Δ φ ψ trivial (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .disjR Γ Δ φ ψ _ p => .disjR Γ Δ φ ψ trivial (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .implL Γ Δ φ ψ hok p1 p2 =>
      .implL Γ Δ φ ψ hok (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .implR Γ Δ φ ψ hok p => .implR Γ Δ φ ψ hok.1 (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .eqSubst t₁ t₂ φ hok => .eqSubst t₁ t₂ φ (isRelSigma1b_of_isRelSigma0b hok)
  | _, _, _, .cut Γ Δ χ hok p1 p2 =>
      .cut Γ Δ χ (isRelSigma1b_of_isRelSigma0b hok)
        (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .pind Γ Δ φ hok t p1 p2 =>
      RelProof.pind (sys := .s12) Γ Δ φ (isRelSigma1b_of_isRelSigma0b hok.1) t
        (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, .exBL _ _ _ _ hok _ => False.elim (by rcases hok with h | h <;> cases h)
  | _, _, _, .exBR Γ Δ t u φ _ p1 p2 =>
      .exBR Γ Δ t u φ trivial (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .allBR Γ Δ t φ _ p => .allBR Γ Δ t φ trivial (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .exSharpL Γ Δ t φ _ p => .exSharpL Γ Δ t φ trivial (pv1AlphaSeq_to_s12Alpha p)
  | _, _, _, .exSharpR Γ Δ t u φ _ p1 p2 =>
      .exSharpR Γ Δ t u φ trivial (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .allSharpL Γ Δ t u φ _ p1 p2 =>
      .allSharpL Γ Δ t u φ trivial (pv1AlphaSeq_to_s12Alpha p1) (pv1AlphaSeq_to_s12Alpha p2)
  | _, _, _, .allSharpR Γ Δ t φ _ p => .allSharpR Γ Δ t φ trivial (pv1AlphaSeq_to_s12Alpha p)
private theorem relTerm_rename_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ args => by dsimp only [RelPV1Term.rename]; congr 1; funext i; exact relTerm_rename_id (args i)
private theorem relTerm_rename_rename {a b c : Nat} (r1 : Fin a → Fin b) (r2 : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r1).rename r2 = t.rename (r2 ∘ r1)
  | .var _ => rfl
  | .app _ args => by dsimp only [RelPV1Term.rename]; congr 1; funext i; exact relTerm_rename_rename r1 r2 (args i)
private theorem relTerm_subst_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ args => by dsimp only [RelPV1Term.subst]; congr 1; funext i; exact relTerm_subst_id (args i)
private theorem relTerm_subst_rename {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.rename r).subst σ = t.subst (σ ∘ r)
  | .var _ => rfl
  | .app _ args => by
      dsimp only [RelPV1Term.rename, RelPV1Term.subst]; congr 1; funext i; exact relTerm_subst_rename r σ (args i)
private theorem relTerm_rename_subst {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app _ args => by
      dsimp only [RelPV1Term.rename, RelPV1Term.subst]; congr 1; funext i; exact relTerm_rename_subst σ r (args i)
private theorem relTerm_subst_subst {a b c : Nat} (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app _ args => by dsimp only [RelPV1Term.subst]; congr 1; funext i; exact relTerm_subst_subst σ₁ σ₂ (args i)
private theorem liftRen_id {ctx : Nat} : liftRen (id : Fin ctx → Fin ctx) = id := by
  funext i; cases i using Fin.cases <;> rfl
private theorem liftRelSubst_var {ctx : Nat} :
    liftRelSubst (RelPV1Term.var : Fin ctx → RelPV1Term ctx) = RelPV1Term.var := by
  funext i; cases i using Fin.cases <;> rfl
private theorem liftRelSubst_comp_liftRen {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    liftRelSubst σ ∘ liftRen r = liftRelSubst (σ ∘ r) := by
  funext i; cases i using Fin.cases <;> rfl
private theorem liftRelSubst_rename {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    (fun i : Fin (a + 1) => (liftRelSubst σ i).rename (liftRen r)) =
      liftRelSubst (fun i => (σ i).rename r) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => simp only [liftRelSubst, Fin.cases_succ, relTerm_rename_rename]; congr 1
private theorem liftRelSubst_subst {a b c : Nat} (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    (fun i : Fin (a + 1) => (liftRelSubst σ₁ i).subst (liftRelSubst σ₂)) =
      liftRelSubst (fun i => (σ₁ i).subst σ₂) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => simp only [liftRelSubst, Fin.cases_succ, relTerm_subst_rename, relTerm_rename_subst]; rfl
private theorem relForm_rename_id {ctx : Nat} : ∀ φ : RelBussForm ctx, φ.rename id = φ
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.rename, relTerm_rename_id]
  | .neg φ => congrArg RelBussForm.neg (relForm_rename_id φ)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by simp only [RelBussForm.rename, relForm_rename_id]
  | .exB _ φ | .allB _ φ | .exSharp _ φ | .allSharp _ φ => by
      simp only [RelBussForm.rename, relTerm_rename_id, liftRen_id, relForm_rename_id]
private theorem relForm_subst_id {ctx : Nat} : ∀ φ : RelBussForm ctx, φ.subst RelPV1Term.var = φ
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.subst, relTerm_subst_id]
  | .neg φ => congrArg RelBussForm.neg (relForm_subst_id φ)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by simp only [RelBussForm.subst, relForm_subst_id]
  | .exB _ φ | .allB _ φ | .exSharp _ φ | .allSharp _ φ => by
      simp only [RelBussForm.subst, relTerm_subst_id, liftRelSubst_var, relForm_subst_id]
private theorem relForm_subst_rename {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.rename r).subst σ = φ.subst (σ ∘ r)
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.rename, RelBussForm.subst, relTerm_subst_rename]
  | .neg φ => congrArg RelBussForm.neg (relForm_subst_rename r σ φ)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by simp only [RelBussForm.rename, RelBussForm.subst, relForm_subst_rename]
  | .exB _ φ | .allB _ φ | .exSharp _ φ | .allSharp _ φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relTerm_subst_rename,
        relForm_subst_rename, liftRelSubst_comp_liftRen]
private theorem relForm_rename_subst {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ φ : RelBussForm a, (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.rename, RelBussForm.subst, relTerm_rename_subst]
  | .neg φ => congrArg RelBussForm.neg (relForm_rename_subst σ r φ)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by simp only [RelBussForm.rename, RelBussForm.subst, relForm_rename_subst]
  | .exB _ φ | .allB _ φ | .exSharp _ φ | .allSharp _ φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relTerm_rename_subst,
        relForm_rename_subst, liftRelSubst_rename]
private theorem relForm_subst_subst {a b c : Nat} (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.subst, relTerm_subst_subst]
  | .neg φ => congrArg RelBussForm.neg (relForm_subst_subst σ₁ σ₂ φ)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by simp only [RelBussForm.subst, relForm_subst_subst]
  | .exB _ φ | .allB _ φ | .exSharp _ φ | .allSharp _ φ => by
      simp only [RelBussForm.subst, relTerm_subst_subst, relForm_subst_subst, liftRelSubst_subst]

-- Term-constructor rename and substitution distribution lemmas (collapsing all term rewrites to 1 line).
private theorem relVec2_rename' {a b : Nat} (r : Fin a → Fin b) (x y : RelPV1Term a) :
    (fun j => (relVec2 x y j).rename r) = relVec2 (x.rename r) (y.rename r) :=
  funext fun j => by dsimp only [relVec2, vec2]; split_ifs <;> rfl
private theorem relVec2_subst' {a b : Nat} (σ : Fin a → RelPV1Term b) (x y : RelPV1Term a) :
    (fun j => (relVec2 x y j).subst σ) = relVec2 (x.subst σ) (y.subst σ) :=
  funext fun j => by dsimp only [relVec2, vec2]; split_ifs <;> rfl
private theorem relVec3_rename' {a b : Nat} (r : Fin a → Fin b) (x y z : RelPV1Term a) :
    (fun j => (relVec3 x y z j).rename r) = relVec3 (x.rename r) (y.rename r) (z.rename r) :=
  funext fun j => by fin_cases j <;> rfl
private theorem relVec3_subst' {a b : Nat} (σ : Fin a → RelPV1Term b) (x y z : RelPV1Term a) :
    (fun j => (relVec3 x y z j).subst σ) = relVec3 (x.subst σ) (y.subst σ) (z.subst σ) :=
  funext fun j => by fin_cases j <;> rfl
private theorem relNullary_rename (f : RelPV1Func 0) {a b : Nat} (r : Fin a → Fin b) :
    (RelPV1Term.app f Fin.elim0 : RelPV1Term a).rename r = .app f Fin.elim0 :=
  congrArg (RelPV1Term.app f) (funext fun i => Fin.elim0 i)
private theorem relNullary_subst (f : RelPV1Func 0) {a b : Nat} (σ : Fin a → RelPV1Term b) :
    (RelPV1Term.app f Fin.elim0 : RelPV1Term a).subst σ = .app f Fin.elim0 :=
  congrArg (RelPV1Term.app f) (funext fun i => Fin.elim0 i)
private theorem relOneTerm_rename_local {a b : Nat} (r : Fin a → Fin b) :
    (relOneTerm : RelPV1Term a).rename r = relOneTerm :=
  congrArg (RelPV1Term.app .s1) (funext fun _ => relNullary_rename (.zero 0) r)
private theorem relS1Term_rename {a b : Nat} (r : Fin a → Fin b) (t : RelPV1Term a) :
    (relS1Term t).rename r = relS1Term (t.rename r) := rfl
private theorem relS1Term_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (t : RelPV1Term a) :
    (relS1Term t).subst σ = relS1Term (t.subst σ) := rfl
private theorem relHalfTerm_rename {a b : Nat} (r : Fin a → Fin b) (t : RelPV1Term a) :
    (relHalfTerm t).rename r = relHalfTerm (t.rename r) := rfl
private theorem relHalfTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (t : RelPV1Term a) :
    (relHalfTerm t).subst σ = relHalfTerm (t.subst σ) := rfl
private theorem relSuccTerm_rename {a b : Nat} (r : Fin a → Fin b) (t : RelPV1Term a) :
    (relSuccTerm t).rename r = relSuccTerm (t.rename r) := rfl
private theorem relSuccTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (t : RelPV1Term a) :
    (relSuccTerm t).subst σ = relSuccTerm (t.subst σ) := rfl
private theorem relBitLenTerm_rename {a b : Nat} (r : Fin a → Fin b) (t : RelPV1Term a) :
    (relBitLenTerm t).rename r = relBitLenTerm (t.rename r) := rfl
private theorem relBitLenTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (t : RelPV1Term a) :
    (relBitLenTerm t).subst σ = relBitLenTerm (t.subst σ) := rfl
private theorem relSmashTerm_rename {a b : Nat} (r : Fin a → Fin b) (x y : RelPV1Term a) :
    (relSmashTerm x y).rename r = relSmashTerm (x.rename r) (y.rename r) :=
  congrArg (RelPV1Term.app .smash) (relVec2_rename' r x y)
private theorem relSmashTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (x y : RelPV1Term a) :
    (relSmashTerm x y).subst σ = relSmashTerm (x.subst σ) (y.subst σ) :=
  congrArg (RelPV1Term.app .smash) (relVec2_subst' σ x y)
private theorem relPairTerm_rename {a b : Nat} (r : Fin a → Fin b) (x y : RelPV1Term a) :
    (relPairTerm x y).rename r = relPairTerm (x.rename r) (y.rename r) :=
  congrArg (RelPV1Term.app (liftPureToRel pairPV1Func)) (relVec2_rename' r x y)
private theorem relPairTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (x y : RelPV1Term a) :
    (relPairTerm x y).subst σ = relPairTerm (x.subst σ) (y.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel pairPV1Func)) (relVec2_subst' σ x y)
private theorem relSeqGetTerm_rename {a b : Nat} (r : Fin a → Fin b) (x y : RelPV1Term a) :
    (relSeqGetTerm x y).rename r = relSeqGetTerm (x.rename r) (y.rename r) :=
  congrArg (RelPV1Term.app (liftPureToRel seqGetPV1Func)) (relVec2_rename' r x y)
private theorem relSeqGetTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (x y : RelPV1Term a) :
    (relSeqGetTerm x y).subst σ = relSeqGetTerm (x.subst σ) (y.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel seqGetPV1Func)) (relVec2_subst' σ x y)
private theorem relPadAppendTerm_rename {a b : Nat} (r : Fin a → Fin b) (x y z : RelPV1Term a) :
    (relPadAppendTerm x y z).rename r = relPadAppendTerm (x.rename r) (y.rename r) (z.rename r) :=
  congrArg (RelPV1Term.app (liftPureToRel padAppendPV1Func)) (relVec3_rename' r x y z)
private theorem relPadAppendTerm_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (x y z : RelPV1Term a) :
    (relPadAppendTerm x y z).subst σ = relPadAppendTerm (x.subst σ) (y.subst σ) (z.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel padAppendPV1Func)) (relVec3_subst' σ x y z)
private theorem relBBEntry_rename {a b : Nat} (r : Fin a → Fin b) (bt at_ w i : RelPV1Term a) :
    (relBBEntry bt at_ w i).rename r =
      relBBEntry (bt.rename r) (at_.rename r) (w.rename r) (i.rename r) := by
  simp only [relBBEntry, relSeqGetTerm_rename, relPairTerm_rename]
private theorem relBBEntry_subst {a b : Nat} (σ : Fin a → RelPV1Term b) (bt at_ w i : RelPV1Term a) :
    (relBBEntry bt at_ w i).subst σ =
      relBBEntry (bt.subst σ) (at_.subst σ) (w.subst σ) (i.subst σ) := by
  simp only [relBBEntry, relSeqGetTerm_subst, relPairTerm_subst]
private theorem relTerm_subst_weakenOne {ctx : Nat} (t u : RelPV1Term ctx) :
    (weakenRelTerm t).subst (relSubstOne u) = t := by
  simp only [weakenRelTerm, relTerm_subst_rename]; exact relTerm_subst_id t
private theorem liftSubst_relSubstOne_weaken {ctx : Nat} (u t : RelPV1Term ctx) :
    (weakenRelTerm2 t).subst (liftRelSubst (relSubstOne u)) = weakenRelTerm t := by
  simp only [weakenRelTerm2, weakenRelTerm, relTerm_subst_rename]
  have h : ((liftRelSubst (relSubstOne u) ∘ Fin.succ) ∘ Fin.succ) = fun i : Fin ctx => .var i.succ := by
    funext i; rfl
  rw [h]; exact (relTerm_subst_rename Fin.succ RelPV1Term.var t).symm.trans (relTerm_subst_id _)
private theorem liftSubst2_relSubstOne_weaken3 {ctx : Nat} (u t : RelPV1Term ctx) :
    (weakenRelTerm3 t).subst (liftRelSubst (liftRelSubst (relSubstOne u))) = weakenRelTerm2 t := by
  simp only [weakenRelTerm3, weakenRelTerm2, weakenRelTerm, relTerm_subst_rename]
  have h : (((liftRelSubst (liftRelSubst (relSubstOne u)) ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) =
      fun i : Fin ctx => .var i.succ.succ := by
    funext i; rfl
  rw [h]
  exact (relTerm_subst_rename (Fin.succ ∘ Fin.succ) RelPV1Term.var t).symm.trans (by
    rw [relTerm_subst_id, relTerm_rename_rename])
private theorem liftSubst_zeroInPlace_weaken {ctx : Nat} (u : RelPV1Term (ctx + 1)) (t : RelPV1Term ctx) :
    (weakenRelTerm t).subst (relSubstZeroInPlace u) = weakenRelTerm t := by
  simp only [weakenRelTerm, relTerm_subst_rename]
  have h : (relSubstZeroInPlace u ∘ Fin.succ) = fun i : Fin ctx => .var i.succ := by funext i; rfl
  rw [h]; exact (relTerm_subst_rename Fin.succ RelPV1Term.var t).symm.trans (relTerm_subst_id _)
private theorem liftSubst1_zeroInPlace_weaken2 {ctx : Nat} (u : RelPV1Term (ctx + 1)) (t : RelPV1Term ctx) :
    (weakenRelTerm2 t).subst (liftRelSubst (relSubstZeroInPlace u)) = weakenRelTerm2 t := by
  simp only [weakenRelTerm2, weakenRelTerm, relTerm_subst_rename]
  have h : ((liftRelSubst (relSubstZeroInPlace u) ∘ Fin.succ) ∘ Fin.succ) =
      fun i : Fin ctx => .var i.succ.succ := by
    funext i; rfl
  rw [h]
  exact (relTerm_subst_rename (Fin.succ ∘ Fin.succ) RelPV1Term.var t).symm.trans (by
    rw [relTerm_subst_id, relTerm_rename_rename])
private theorem liftSubst2_zeroInPlace_weaken3 {ctx : Nat} (u : RelPV1Term (ctx + 1)) (t : RelPV1Term ctx) :
    (weakenRelTerm3 t).subst (liftRelSubst (liftRelSubst (relSubstZeroInPlace u))) =
      weakenRelTerm3 t := by
  simp only [weakenRelTerm3, weakenRelTerm2, weakenRelTerm, relTerm_subst_rename]
  have h : (((liftRelSubst (liftRelSubst (relSubstZeroInPlace u)) ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) =
      fun i : Fin ctx => .var i.succ.succ.succ := by
    funext i; rfl
  rw [h]
  exact (relTerm_subst_rename (Fin.succ ∘ Fin.succ ∘ Fin.succ) RelPV1Term.var t).symm.trans (by
    rw [relTerm_subst_id]; simp only [relTerm_rename_rename])
private def s12WeakenLList {ctx : Nat} :
    ∀ (pre : List (RelBussForm ctx)) {Γ Δ : List (RelBussForm ctx)},
      S12AlphaProof ctx Γ Δ → S12AlphaProof ctx (pre ++ Γ) Δ
  | [], _, _, p => p
  | φ :: pre, _, _, p => .weakenL _ _ φ trivial (s12WeakenLList pre p)
private def s12WeakenRList {ctx : Nat} :
    ∀ (pre : List (RelBussForm ctx)) {Γ Δ : List (RelBussForm ctx)},
      S12AlphaProof ctx Γ Δ → S12AlphaProof ctx Γ (pre ++ Δ)
  | [], _, _, p => p
  | φ :: pre, _, _, p => .weakenR _ _ φ trivial (s12WeakenRList pre p)
private def s12SwapL {ctx : Nat} {a b : RelBussForm ctx} {Γ Δ : List (RelBussForm ctx)}
    (p : S12AlphaProof ctx (a :: b :: Γ) Δ) : S12AlphaProof ctx (b :: a :: Γ) Δ :=
  .exchangeL Δ (List.Perm.swap b a Γ) p
private def s12SwapR {ctx : Nat} {a b : RelBussForm ctx} {Γ Δ : List (RelBussForm ctx)}
    (p : S12AlphaProof ctx Γ (a :: b :: Δ)) : S12AlphaProof ctx Γ (b :: a :: Δ) :=
  .exchangeR Γ (List.Perm.swap b a Δ) p
private def s12BasicAxAt {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) {φ : RelBussForm ctx}
    (hb : RelBasicAx ctx φ) : S12AlphaProof ctx Γ (φ :: Δ) :=
  .basicAx Γ Δ hb trivial
private def s12ModusPonens {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {A B : RelBussForm ctx} (hA : IsRelSigma0b A = true) (hB : IsRelSigma1b B = true)
    (pImp : S12AlphaProof ctx Γ (.impl A B :: Δ))
    (pA : S12AlphaProof ctx Γ (A :: Δ)) :
    S12AlphaProof ctx Γ (B :: Δ) :=
  .cut Γ (B :: Δ) (.impl A B)
    (by change IsRelSigma1b (.impl A B) = true; simp only [IsRelSigma1b, hA, hB]; rfl)
    (s12SwapR (.weakenR Γ (.impl A B :: Δ) B trivial pImp))
    (.implL Γ (B :: Δ) A B hA
      (s12SwapR (.weakenR Γ (A :: Δ) B trivial pA))
      (.ax (B :: Γ) (B :: Δ) B trivial trivial List.mem_cons_self List.mem_cons_self))
private def s12LeTrans {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t₁ t₂ t₃ : RelPV1Term ctx}
    (p1 : S12AlphaProof ctx Γ (.le t₁ t₂ :: Δ))
    (p2 : S12AlphaProof ctx Γ (.le t₂ t₃ :: Δ)) :
    S12AlphaProof ctx Γ (.le t₁ t₃ :: Δ) :=
  s12ModusPonens rfl rfl (s12BasicAxAt Γ Δ (.leTrans t₁ t₂ t₃))
    (.conjR Γ Δ (.le t₁ t₂) (.le t₂ t₃) trivial p1 p2)
private def s12LeOfSuccLe {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t₁ t₂ : RelPV1Term ctx}
    (p : S12AlphaProof ctx Γ (.le (relSuccTerm t₁) t₂ :: Δ)) :
    S12AlphaProof ctx Γ (.le t₁ t₂ :: Δ) :=
  let hConj := s12ModusPonens rfl rfl (s12BasicAxAt Γ Δ (.succLeToLt t₁ t₂)) p
  .cut Γ (.le t₁ t₂ :: Δ) (.conj (.le t₁ t₂) (.neg (.eq t₁ t₂))) rfl
    (s12SwapR (.weakenR Γ _ (.le t₁ t₂) trivial hConj))
    (.conjL Γ (.le t₁ t₂ :: Δ) (.le t₁ t₂) (.neg (.eq t₁ t₂))
      (.ax _ _ (.le t₁ t₂) trivial trivial List.mem_cons_self List.mem_cons_self))
private def s12EqSubstRight {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigma1b φ = true)
    (pEq : S12AlphaProof ctx Γ (.eq t₁ t₂ :: Δ))
    (pΦ : S12AlphaProof ctx Γ (φ.subst (relSubstOne t₁) :: Δ)) :
    S12AlphaProof ctx Γ (φ.subst (relSubstOne t₂) :: Δ) := by
  have h1 : S12AlphaProof ctx (.eq t₁ t₂ :: φ.subst (relSubstOne t₁) :: Γ)
      (φ.subst (relSubstOne t₂) :: Δ) := by
    have base : S12AlphaProof ctx [.eq t₁ t₂, φ.subst (relSubstOne t₁)]
        [φ.subst (relSubstOne t₂)] := .eqSubst t₁ t₂ φ hφ
    have wR := s12WeakenRList Δ base
    have wR' : S12AlphaProof ctx [.eq t₁ t₂, φ.subst (relSubstOne t₁)]
        (φ.subst (relSubstOne t₂) :: Δ) :=
      .exchangeR _ (List.perm_append_comm (l₁ := Δ) (l₂ := [φ.subst (relSubstOne t₂)])) wR
    have wL := s12WeakenLList Γ wR'
    exact .exchangeL _
      (List.perm_append_comm (l₁ := Γ) (l₂ := [.eq t₁ t₂, φ.subst (relSubstOne t₁)])) wL
  have h2 : S12AlphaProof ctx (φ.subst (relSubstOne t₁) :: Γ)
      (φ.subst (relSubstOne t₂) :: Δ) :=
    .cut (φ.subst (relSubstOne t₁) :: Γ) (φ.subst (relSubstOne t₂) :: Δ) (.eq t₁ t₂) rfl
      (.weakenL Γ _ _ trivial (s12SwapR (.weakenR Γ _ _ trivial pEq))) h1
  exact .cut Γ (φ.subst (relSubstOne t₂) :: Δ) (φ.subst (relSubstOne t₁))
    (by change IsRelSigma1b _ = true; rw [isRelSigma1b_subst]; exact hφ)
    (s12SwapR (.weakenR Γ _ _ trivial pΦ)) h2
private def s12EqSymm {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t₁ t₂ : RelPV1Term ctx}
    (pEq : S12AlphaProof ctx Γ (.eq t₁ t₂ :: Δ)) :
    S12AlphaProof ctx Γ (.eq t₂ t₁ :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (.var 0) (weakenRelTerm t₁)
  have hsub1 : ψ.subst (relSubstOne t₁) = .eq t₁ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, relTerm_subst_weakenOne]; rfl
  have hsub2 : ψ.subst (relSubstOne t₂) = .eq t₂ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, relTerm_subst_weakenOne]; rfl
  rw [← hsub2]; exact s12EqSubstRight t₁ t₂ ψ rfl pEq (hsub1 ▸ s12BasicAxAt Γ Δ (.eqRefl t₁))
private def phiAtIdx {ctx r : Nat} (iT : RelPV1Term (ctx + r)) (φ : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + r + 1) :=
  φ.subst fun ⟨kv, hkv⟩ =>
    match kv with
    | 0 => .var 0
    | 1 => weakenRelTerm iT
    | j + 2 => .var ⟨j + r + 1, by omega⟩
private theorem isRelSigma1b_phiAtIdx {ctx r : Nat} (iT : RelPV1Term (ctx + r))
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigma1b φ = true) :
    IsRelSigma1b (phiAtIdx iT φ) = true := by
  dsimp only [phiAtIdx]; rw [isRelSigma1b_subst]; exact hφ
private theorem phiAtIdx_substOne {ctx r : Nat} (xT iT : RelPV1Term (ctx + r)) (φ : RelBussForm (ctx + 2)) :
    (phiAtIdx iT φ).subst (relSubstOne xT) = φ.subst (relSubstTwoShift (r := r) xT iT) := by
  dsimp only [phiAtIdx]; rw [relForm_subst_subst]; congr 1; funext ⟨kv, hkv⟩
  cases kv with | zero => rfl | succ kv' =>
      cases kv' with
      | zero => exact relTerm_subst_weakenOne iT xT
      | succ j => rfl

/-- Instantiate `relBBPremise` shifted by `r` at term `iT ≤ |a|` inside `S12AlphaProof`. -/
private def permOfIdx {α : Type} :
    ∀ (l : List α) (n : Nat) (x : α), l[n]? = some x → { l' : List α // l.Perm (x :: l') }
  | [], _, _, h => False.elim (by cases h)
  | y :: ys, 0, x, h => ⟨ys, by cases h; exact .refl _⟩
  | y :: ys, n + 1, x, h =>
      let ⟨l', hl'⟩ := permOfIdx ys n x h
      ⟨y :: l', (List.Perm.cons y hl').trans (List.Perm.swap x y l')⟩
private def s12ContractIdx {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx}
    (n : Nat) (hIdx : Γ[n]? = some φ) (p : S12AlphaProof ctx (φ :: Γ) Δ) : S12AlphaProof ctx Γ Δ :=
  let ⟨Γ', hP⟩ := permOfIdx Γ n φ hIdx
  .exchangeL Δ hP.symm (.contractL Γ' Δ φ (.exchangeL Δ (.cons φ hP) p))
private def s12BBPremiseAt {ctx r : Nat} {Γ Δ : List (RelBussForm (ctx + r))}
    (a b : RelPV1Term ctx) (iT : RelPV1Term (ctx + r)) (φ : RelBussForm (ctx + 2))
    (n : Nat)
    (hIdx : Γ[n]? = some (.allSharp (a.rename (shiftRen ctx r))
      (.exB (weakenRelTerm (b.rename (shiftRen ctx r))) (φ.rename (shift2Ren ctx r)))))
    (pLe : S12AlphaProof (ctx + r) Γ (.le iT (relBitLenTerm (a.rename (shiftRen ctx r))) :: Δ))
    (pCont : S12AlphaProof (ctx + r + 1)
      (.le (.var 0) (weakenRelTerm (b.rename (shiftRen ctx r))) ::
        phiAtIdx iT φ :: Γ.map weakenRelForm)
      (Δ.map weakenRelForm)) :
    S12AlphaProof (ctx + r) Γ Δ := by
  let aR := a.rename (shiftRen ctx r)
  let bR := b.rename (shiftRen ctx r)
  have hInst : (RelBussForm.exB (weakenRelTerm bR) (φ.rename (shift2Ren ctx r))).subst
      (relSubstOne iT) = .exB bR (phiAtIdx iT φ) := by
    simp only [RelBussForm.subst, relTerm_subst_weakenOne, relForm_subst_rename]
    congr 1; dsimp only [phiAtIdx]; congr 1; funext ⟨kv, hkv⟩
    cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  exact s12ContractIdx n hIdx (.allSharpL Γ Δ aR iT _ trivial pLe
    (hInst.symm ▸ .exBL Γ Δ bR (phiAtIdx iT φ) (Or.inl rfl) pCont))
private theorem weakenRelForm2_relBBPremise {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    weakenRelForm (weakenRelForm (relBBPremise a b φ)) =
      .allSharp (a.rename (shiftRen ctx 2))
        (.exB (weakenRelTerm (b.rename (shiftRen ctx 2))) (φ.rename (shift2Ren ctx 2))) := by
  simp only [weakenRelForm, relBBPremise, RelBussForm.rename, weakenRelTerm, relTerm_rename_rename]; congr 1
  congr 1; rw [relForm_rename_rename]; congr 1; funext ⟨kv, hkv⟩
  cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  where
    relForm_rename_rename {a b c : Nat} (r1 : Fin a → Fin b) (r2 : Fin b → Fin c) :
        ∀ ψ : RelBussForm a, (ψ.rename r1).rename r2 = ψ.rename (r2 ∘ r1)
      | .bot | .top => rfl
      | .eq _ _ | .le _ _ => by simp only [RelBussForm.rename, relTerm_rename_rename]
      | .neg ψ => congrArg RelBussForm.neg (relForm_rename_rename r1 r2 ψ)
      | .conj ψ₁ ψ₂ | .disj ψ₁ ψ₂ | .impl ψ₁ ψ₂ => by simp only [RelBussForm.rename, relForm_rename_rename]
      | .exB _ ψ | .allB _ ψ | .exSharp _ ψ | .allSharp _ ψ => by
          simp only [RelBussForm.rename, relTerm_rename_rename, relForm_rename_rename]
          congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Inductive `PIND` invariant `Φ(k)` in context `ctx + 1` (`var 0 = k`) for proving
`S¹₂(α) ⊢ BB(Σ^b_1(α))`:
`k ≤ a → ∃w ≤ smash (s1 k) b, (succ w ≤ smash (s1 k) b ∧ ∀j ≤ |k|, [w]_j ≤ b ∧ φ(j, [w]_j))`. -/
private def bbPindInv {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + 1) :=
  let e3 := relBBEntry (weakenRelTerm3 b) (.var 2) (.var 1) (.var 0)
  .impl (.le (.var 0) (weakenRelTerm a))
    (.exB (relSmashTerm (relS1Term (.var 0)) (weakenRelTerm b))
      (.conj (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (.var 1)) (weakenRelTerm2 b)))
        (.allSharp (.var 1)
          (.conj (.le e3 (weakenRelTerm3 b)) (φ.subst (relSubstTwoShift (r := 3) e3 (.var 0)))))))
private theorem isRelSigma1b_bbPindInv {ctx : Nat} (a b : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigma1b φ = true) :
    IsRelSigma1b (bbPindInv a b φ) = true := by
  simp only [bbPindInv, IsRelSigma1b, IsRelSigma0b, Bool.true_and]; rw [isRelSigma1b_subst]; exact hφ

/-- Result of substituting `k := u` into `bbPindInv`. -/
private def bbPindInvAt {ctx : Nat} (a b u : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm ctx :=
  let e2 := relBBEntry (weakenRelTerm2 b) (weakenRelTerm2 u) (.var 1) (.var 0)
  .impl (.le u a)
    (.exB (relSmashTerm (relS1Term u) b)
      (.conj (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (weakenRelTerm u)) (weakenRelTerm b)))
        (.allSharp (weakenRelTerm u)
          (.conj (.le e2 (weakenRelTerm2 b)) (φ.subst (relSubstTwoShift (r := 2) e2 (.var 0)))))))
private theorem bbPindInv_substOne {ctx : Nat} (a b u : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    (bbPindInv a b φ).subst (relSubstOne u) = bbPindInvAt a b u φ := by
  simp only [bbPindInv, bbPindInvAt, RelBussForm.subst, relSmashTerm_subst, relS1Term_subst,
    relSuccTerm_subst, relBBEntry_subst, relTerm_subst_weakenOne, liftSubst_relSubstOne_weaken,
    liftSubst2_relSubstOne_weaken3, relForm_subst_subst]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
  cases kv with
  | zero =>
      simp only [relSubstTwoShift, relBBEntry_subst, liftSubst2_relSubstOne_weaken3, RelPV1Term.subst]
      have h2 : liftRelSubst (liftRelSubst (relSubstOne u)) 2 = weakenRelTerm2 u := by
        change RelPV1Term.rename Fin.succ (RelPV1Term.rename Fin.succ u) =
          RelPV1Term.rename Fin.succ (RelPV1Term.rename Fin.succ u)
        rfl
      rw [h2]; rfl
  | succ kv' => cases kv' with | zero => rfl | succ j => rfl

/-- Result of substituting `k := half k` in-place inside `bbPindInv`. -/
private def bbPindInvHalf {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + 1) :=
  let e3 := relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0)
  .impl (.le (relHalfTerm (.var 0)) (weakenRelTerm a))
    (.exB (relSmashTerm (relS1Term (relHalfTerm (.var 0))) (weakenRelTerm b))
      (.conj (.le (relSuccTerm (.var 0))
          (relSmashTerm (relS1Term (relHalfTerm (.var 1))) (weakenRelTerm2 b)))
        (.allSharp (relHalfTerm (.var 1))
          (.conj (.le e3 (weakenRelTerm3 b)) (φ.subst (relSubstTwoShift (r := 3) e3 (.var 0)))))))
private theorem bbPindInv_substZeroInPlace_half {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    (bbPindInv a b φ).subst (relSubstZeroInPlace (relHalfTerm (.var 0))) =
      bbPindInvHalf a b φ := by
  simp only [bbPindInv, bbPindInvHalf, RelBussForm.subst, relSmashTerm_subst, relS1Term_subst,
    relSuccTerm_subst, relBBEntry_subst, liftSubst_zeroInPlace_weaken,
    liftSubst1_zeroInPlace_weaken2, liftSubst2_zeroInPlace_weaken3, relForm_subst_subst]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
  cases kv with
  | zero =>
      simp only [relSubstTwoShift, relBBEntry_subst, liftSubst2_zeroInPlace_weaken3,
        RelPV1Term.subst, liftRelSubst, relSubstZeroInPlace]; rfl
  | succ kv' => cases kv' with | zero => rfl | succ j => rfl

/-- **Main First-Order Syntactic Theorem (`s12Alpha_proves_bbSigma1b`):**
Buss's theory `S¹₂(α)` syntactically proves the Bounded Replacement schema `BB(Σ^b_1(α))` for
every `Σ^b_1(α)` formula `φ(i, x)` and term bounds `a, b`:
`[∀i ≤ |a|, ∃x ≤ b, φ(i, x)] ⊢_{S¹₂(α)} [∃w ≤ smash (s1 a) b, ∀i ≤ |a|, [w]_i ≤ b ∧ φ(i, [w]_i)]`. -/
def s12Alpha_proves_bbSigma1b {ctx : Nat} (a b : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigma1b φ = true) :
    S12AlphaProof ctx [relBBPremise a b φ] [relBBConclusion a b φ] := by
  -- Step 1: PIND base case (`k := 0`).
  have hBase : S12AlphaProof ctx [relBBPremise a b φ]
      [(bbPindInv a b φ).subst (relSubstOne relZeroTerm)] := by
    rw [bbPindInv_substOne]; dsimp only [bbPindInvAt]
    refine .implR [relBBPremise a b φ] [] _ _ rfl ?_
    let Γ0 : List (RelBussForm ctx) := [.le relZeroTerm a, relBBPremise a b φ]
    have hShift0 : shiftRen ctx 0 = id := funext fun i => Fin.ext (Nat.add_zero _)
    have hPremIdx : Γ0[1]? = some (.allSharp (a.rename (shiftRen ctx 0))
        (.exB (weakenRelTerm (b.rename (shiftRen ctx 0))) (φ.rename (shift2Ren ctx 0)))) := by
      have haid : a.rename (shiftRen ctx 0) = a := by rw [hShift0]; exact relTerm_rename_id a
      have hbid : b.rename (shiftRen ctx 0) = b := by rw [hShift0]; exact relTerm_rename_id b
      have hφid : φ.rename (shift2Ren ctx 0) = φ := by
        have hf : shift2Ren ctx 0 = id := by
          funext ⟨kv, hkv⟩; cases kv with
          | zero => rfl
          | succ kv' => cases kv' with | zero => rfl | succ j => rfl
        rw [hf]; exact relForm_rename_id φ
      rw [haid, hbid, hφid]; rfl
    refine s12BBPremiseAt (r := 0) a b relZeroTerm φ 1 hPremIdx (s12BasicAxAt Γ0 _ (.leZero _)) ?_
    have hbid : b.rename (shiftRen ctx 0) = b := by rw [hShift0]; exact relTerm_rename_id b
    rw [hbid]
    let b1 := weakenRelTerm b
    let arr0 : RelPV1Term (ctx + 1) := relPadAppendTerm b1 relZeroTerm (.var 0)
    let bound0 : RelPV1Term (ctx + 1) := relSmashTerm (relS1Term relZeroTerm) b1
    let Γ1 : List (RelBussForm (ctx + 1)) :=
      .le (.var 0) b1 :: phiAtIdx (r := 0) relZeroTerm φ :: Γ0.map weakenRelForm
    have hXLeB : S12AlphaProof (ctx + 1) Γ1 [.le (.var 0) b1] :=
      .ax Γ1 _ _ trivial trivial List.mem_cons_self List.mem_cons_self
    have hSuccLe : S12AlphaProof (ctx + 1) Γ1 [.le (relSuccTerm arr0) bound0] :=
      s12ModusPonens rfl rfl (s12BasicAxAt Γ1 [] (.padAppendZeroLtSmash b1 (.var 0))) hXLeB
    have hArrLe : S12AlphaProof (ctx + 1) Γ1 [.le arr0 bound0] := s12LeOfSuccLe hSuccLe
    have hTargetEq : (List.map weakenRelForm
        [.exB (relSmashTerm (relS1Term relZeroTerm) b)
          (.conj (.le (relSuccTerm (.var 0))
              (relSmashTerm (relS1Term (weakenRelTerm relZeroTerm)) (weakenRelTerm b)))
            (.allSharp (weakenRelTerm relZeroTerm)
              (.conj (.le (relBBEntry (weakenRelTerm2 b) (weakenRelTerm2 relZeroTerm) (.var 1) (.var 0))
                  (weakenRelTerm2 b))
                (φ.subst (relSubstTwoShift (r := 2)
                  (relBBEntry (weakenRelTerm2 b) (weakenRelTerm2 relZeroTerm) (.var 1) (.var 0))
                  (.var 0))))))]) =
        [.exB bound0
          (.conj (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term relZeroTerm) (weakenRelTerm2 b)))
            (.allSharp relZeroTerm
              (.conj (.le (relBBEntry (weakenRelTerm3 b) relZeroTerm (.var 1) (.var 0)) (weakenRelTerm3 b))
                (φ.subst (relSubstTwoShift (r := 3)
                  (relBBEntry (weakenRelTerm3 b) relZeroTerm (.var 1) (.var 0)) (.var 0))))))] := by
      simp only [List.map_cons, List.map_nil, weakenRelForm, RelBussForm.rename, bound0, b1,
        weakenRelTerm, weakenRelTerm2, weakenRelTerm3, relSmashTerm_rename, relS1Term_rename,
        relZeroTerm, relNullary_rename, relSuccTerm_rename, relBBEntry_rename, relForm_rename_subst,
        relTerm_rename_rename]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
      cases kv with
      | zero => simp only [relSubstTwoShift, relBBEntry_rename, relNullary_rename, relTerm_rename_rename]; rfl
      | succ kv' => cases kv' with | zero => rfl | succ j => rfl
    rw [hTargetEq]
    refine .exBR Γ1 [] bound0 arr0 _ trivial hArrLe ?_
    have hSubConj : (RelBussForm.conj
        (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term relZeroTerm) (weakenRelTerm2 b)))
        (.allSharp relZeroTerm
          (.conj (.le (relBBEntry (weakenRelTerm3 b) relZeroTerm (.var 1) (.var 0)) (weakenRelTerm3 b))
            (φ.subst (relSubstTwoShift (r := 3)
              (relBBEntry (weakenRelTerm3 b) relZeroTerm (.var 1) (.var 0)) (.var 0)))))).subst
        (relSubstOne arr0) =
      .conj (.le (relSuccTerm arr0) bound0)
        (.allSharp relZeroTerm
          (.conj (.le (relBBEntry (weakenRelTerm2 b) relZeroTerm (weakenRelTerm arr0) (.var 0))
              (weakenRelTerm2 b))
            (φ.subst (relSubstTwoShift (r := 2)
              (relBBEntry (weakenRelTerm2 b) relZeroTerm (weakenRelTerm arr0) (.var 0)) (.var 0))))) := by
      simp only [RelBussForm.subst, relSuccTerm_subst, relSmashTerm_subst, relS1Term_subst,
        relZeroTerm, relNullary_subst, relBBEntry_subst, relForm_subst_subst, bound0, b1,
        weakenRelTerm3, weakenRelTerm2, relTerm_subst_weakenOne]
      have hb3 : (weakenRelTerm (weakenRelTerm (weakenRelTerm b))).subst (liftRelSubst (relSubstOne arr0)) =
          weakenRelTerm (weakenRelTerm b) := liftSubst_relSubstOne_weaken arr0 (weakenRelTerm b)
      congr 1; congr 1; congr 1
      · rw [hb3]; rfl
      · congr 1; funext ⟨kv, hkv⟩
        cases kv with
        | zero => simp only [relSubstTwoShift, relBBEntry_subst, relNullary_subst, hb3]; rfl
        | succ kv' => cases kv' with | zero => rfl | succ j => rfl
    rw [hSubConj]
    refine .conjR Γ1 [] _ _ trivial hSuccLe ?_
    refine .allSharpR Γ1 [] relZeroTerm _ trivial ?_
    let Γ2 : List (RelBussForm (ctx + 2)) :=
      .le (.var 0) (relBitLenTerm (weakenRelTerm relZeroTerm)) :: Γ1.map weakenRelForm
    let b2 := weakenRelTerm2 b
    let e2 := relBBEntry b2 relZeroTerm (weakenRelTerm arr0) (.var 0)
    have hJLeLen0 : S12AlphaProof (ctx + 2) Γ2 [.le (.var 0) (relBitLenTerm relZeroTerm)] := by
      have hm : .le (.var 0) (relBitLenTerm relZeroTerm) ∈ Γ2 := by
        simp only [Γ2, weakenRelTerm, relZeroTerm, relNullary_rename]; exact List.mem_cons_self
      exact .ax Γ2 _ _ trivial trivial hm List.mem_cons_self
    have hJLe0 : S12AlphaProof (ctx + 2) Γ2 [.le (.var 0) relZeroTerm] := by
      let ψ : RelBussForm (ctx + 3) := .le (.var 1) (.var 0)
      exact s12EqSubstRight (relBitLenTerm relZeroTerm) relZeroTerm ψ rfl
        (s12BasicAxAt Γ2 [] .bitLenZero) hJLeLen0
    have hJEq0 : S12AlphaProof (ctx + 2) Γ2 [.eq (.var 0) relZeroTerm] :=
      s12ModusPonens rfl rfl (s12BasicAxAt Γ2 [] (.leAntisym (.var 0) relZeroTerm))
        (.conjR Γ2 [] _ _ trivial hJLe0 (s12BasicAxAt Γ2 [] (.leZero _)))
    have hX1LeB2 : S12AlphaProof (ctx + 2) Γ2 [.le (.var 1) b2] :=
      .ax Γ2 _ _ trivial trivial (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have hE2EqAt0 : S12AlphaProof (ctx + 2) Γ2
        [.eq (relBBEntry b2 relZeroTerm (weakenRelTerm arr0) relZeroTerm) (.var 1)] := by
      have hBaseAx : S12AlphaProof (ctx + 2) Γ2
          [.impl (.le (.var 1) b2)
            (.eq (relBBEntry b2 relZeroTerm (relPadAppendTerm b2 relZeroTerm (.var 1)) relZeroTerm)
              (.var 1))] :=
        s12BasicAxAt Γ2 [] (.seqGetBase b2 (.var 1))
      have harrW : weakenRelTerm arr0 = relPadAppendTerm b2 relZeroTerm (.var 1) := by
        simp only [arr0, weakenRelTerm, relPadAppendTerm_rename, relZeroTerm, relNullary_rename,
          b2, b1, weakenRelTerm2]; rfl
      rw [harrW]; exact s12ModusPonens rfl rfl hBaseAx hX1LeB2
    have hE2EqX : S12AlphaProof (ctx + 2) Γ2 [.eq e2 (.var 1)] := by
      let ψ : RelBussForm (ctx + 3) :=
        .eq (relBBEntry (weakenRelTerm b2) relZeroTerm (weakenRelTerm (weakenRelTerm arr0)) (.var 0))
          (.var 2)
      have hsubJ : ψ.subst (relSubstOne (.var 0)) = .eq e2 (.var 1) := by
        simp only [ψ, e2, RelBussForm.subst, relBBEntry_subst, relZeroTerm, relNullary_subst,
          relTerm_subst_weakenOne]; rfl
      have hsub0 : ψ.subst (relSubstOne relZeroTerm) =
          .eq (relBBEntry b2 relZeroTerm (weakenRelTerm arr0) relZeroTerm) (.var 1) := by
        simp only [ψ, RelBussForm.subst, relBBEntry_subst, relZeroTerm, relNullary_subst,
          relTerm_subst_weakenOne]; rfl
      rw [← hsubJ]; exact s12EqSubstRight relZeroTerm (.var 0) ψ rfl (s12EqSymm hJEq0) (hsub0 ▸ hE2EqAt0)
    have hE2LeB2 : S12AlphaProof (ctx + 2) Γ2 [.le e2 b2] := by
      let ψ : RelBussForm (ctx + 3) := .le (.var 0) (weakenRelTerm b2)
      have hsub1 : ψ.subst (relSubstOne (.var 1)) = .le (.var 1) b2 := by
        simp only [ψ, RelBussForm.subst, relTerm_subst_weakenOne]; rfl
      have hsub2 : ψ.subst (relSubstOne e2) = .le e2 b2 := by
        simp only [ψ, RelBussForm.subst, relTerm_subst_weakenOne]; rfl
      rw [← hsub2]; exact s12EqSubstRight (.var 1) e2 ψ rfl (s12EqSymm hE2EqX) (hsub1 ▸ hX1LeB2)
    have hPhi0X : S12AlphaProof (ctx + 2) Γ2 [φ.subst (relSubstTwoShift (r := 2) (.var 1) relZeroTerm)] := by
      have hmem : weakenRelForm (phiAtIdx (r := 0) relZeroTerm φ) ∈ Γ2 :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have heq : weakenRelForm (phiAtIdx (r := 0) relZeroTerm φ) =
          φ.subst (relSubstTwoShift (r := 2) (.var 1) relZeroTerm) := by
        simp only [weakenRelForm, phiAtIdx, relForm_rename_subst]; congr 1; funext ⟨kv, hkv⟩
        cases kv with | zero => rfl | succ kv' =>
            cases kv' with
            | zero => simp only [weakenRelTerm, relZeroTerm, relNullary_rename]; rfl
            | succ j => rfl
      rw [← heq]; exact .ax Γ2 _ _ trivial trivial hmem List.mem_cons_self
    have hPhiJX : S12AlphaProof (ctx + 2) Γ2 [φ.subst (relSubstTwoShift (r := 2) (.var 1) (.var 0))] := by
      let ψ : RelBussForm (ctx + 3) := φ.subst (relSubstTwoShift (r := 3) (.var 2) (.var 0))
      have hsub : ∀ u : RelPV1Term (ctx + 2), ψ.subst (relSubstOne u) =
          φ.subst (relSubstTwoShift (r := 2) (.var 1) u) := fun u => by
        dsimp only [ψ]; rw [relForm_subst_subst]; congr 1; funext ⟨kv, hkv⟩
        cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
      rw [← hsub (.var 0)]
      exact s12EqSubstRight relZeroTerm (.var 0) ψ (by dsimp only [ψ]; rw [isRelSigma1b_subst]; exact hφ)
        (s12EqSymm hJEq0) (hsub relZeroTerm ▸ hPhi0X)
    have hPhiJE : S12AlphaProof (ctx + 2) Γ2 [φ.subst (relSubstTwoShift (r := 2) e2 (.var 0))] := by
      rw [← phiAtIdx_substOne (r := 2) e2 (.var 0) φ]
      exact s12EqSubstRight (.var 1) e2 (phiAtIdx (r := 2) (.var 0) φ) (isRelSigma1b_phiAtIdx _ φ hφ)
        (s12EqSymm hE2EqX) (phiAtIdx_substOne (r := 2) (.var 1) (.var 0) φ ▸ hPhiJX)
    exact .conjR Γ2 [] _ _ trivial hE2LeB2 hPhiJE
  -- Step 2: PIND inductive step (`1 ≤ k, Φ(⌊k/2⌋), relBBPremise ⊢ Φ(k)`).
  have hStep : S12AlphaProof (ctx + 1)
      ((.le relOneTerm (.var 0)) ::
        ((bbPindInv a b φ).subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) ::
        [relBBPremise a b φ].map weakenRelForm)
      [bbPindInv a b φ] := by
    rw [bbPindInv_substZeroInPlace_half]; dsimp only [bbPindInv]
    refine .implR _ [] _ _ rfl ?_
    let Γs1 : List (RelBussForm (ctx + 1)) :=
      .le (.var 0) (weakenRelTerm a) :: .le relOneTerm (.var 0) ::
        bbPindInvHalf a b φ :: [relBBPremise a b φ].map weakenRelForm
    have hKLeA : S12AlphaProof (ctx + 1) Γs1 [.le (.var 0) (weakenRelTerm a)] :=
      .ax Γs1 _ _ trivial trivial List.mem_cons_self List.mem_cons_self
    have hHalfLeA : S12AlphaProof (ctx + 1) Γs1
        [.le (relHalfTerm (.var 0)) (weakenRelTerm a)] :=
      s12LeTrans (s12BasicAxAt Γs1 [] (.halfLe (.var 0))) hKLeA
    let halfEx : RelBussForm (ctx + 1) :=
      .exB (relSmashTerm (relS1Term (relHalfTerm (.var 0))) (weakenRelTerm b))
        (.conj (.le (relSuccTerm (.var 0))
            (relSmashTerm (relS1Term (relHalfTerm (.var 1))) (weakenRelTerm2 b)))
          (.allSharp (relHalfTerm (.var 1))
            (.conj (.le (relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0))
                (weakenRelTerm3 b))
              (φ.subst (relSubstTwoShift (r := 3)
                (relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0)) (.var 0))))))
    have hHalfEx1 : IsRelSigma1b halfEx = true := by
      simp only [halfEx, IsRelSigma1b, Bool.true_and]; rw [isRelSigma1b_subst]; exact hφ
    have hIH : S12AlphaProof (ctx + 1) Γs1 [halfEx] :=
      s12ModusPonens rfl hHalfEx1
        (.ax Γs1 _ _ trivial trivial
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self)
        hHalfLeA
    let goal1 : RelBussForm (ctx + 1) :=
      .exB (relSmashTerm (relS1Term (.var 0)) (weakenRelTerm b))
        (.conj (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (.var 1)) (weakenRelTerm2 b)))
          (.allSharp (.var 1)
            (.conj (.le (relBBEntry (weakenRelTerm3 b) (.var 2) (.var 1) (.var 0)) (weakenRelTerm3 b))
              (φ.subst (relSubstTwoShift (r := 3)
                (relBBEntry (weakenRelTerm3 b) (.var 2) (.var 1) (.var 0)) (.var 0))))))
    refine .cut Γs1 [goal1] halfEx hHalfEx1
      (s12SwapR (.weakenR Γs1 [halfEx] goal1 trivial hIH)) ?_
    refine .exBL Γs1 [goal1] _ _ (Or.inl rfl) ?_
    refine s12SwapL (.conjL _ _ _ _ ?_)
    let Γs2 : List (RelBussForm (ctx + 2)) :=
      .le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (relHalfTerm (.var 1))) (weakenRelTerm2 b)) ::
      .allSharp (relHalfTerm (.var 1))
        (.conj (.le (relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0)) (weakenRelTerm3 b))
          (φ.subst (relSubstTwoShift (r := 3)
            (relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0)) (.var 0)))) ::
      .le (.var 0) (weakenRelTerm (relSmashTerm (relS1Term (relHalfTerm (.var 0))) (weakenRelTerm b))) ::
      Γs1.map weakenRelForm
    have hPremIdx2 : Γs2[6]? = some (.allSharp (a.rename (shiftRen ctx 2))
        (.exB (weakenRelTerm (b.rename (shiftRen ctx 2))) (φ.rename (shift2Ren ctx 2)))) := by
      change some (weakenRelForm (weakenRelForm (relBBPremise a b φ))) = _
      rw [weakenRelForm2_relBBPremise]
    have hKLeA2 : S12AlphaProof (ctx + 2) Γs2 [.le (.var 1) (weakenRelTerm2 a)] :=
      .ax Γs2 _ _ trivial trivial
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        List.mem_cons_self
    have hLenKLeLenA : S12AlphaProof (ctx + 2) Γs2
        (.le (relBitLenTerm (.var 1)) (relBitLenTerm (a.rename (shiftRen ctx 2))) ::
          [goal1].map weakenRelForm) := by
      have haEq : a.rename (shiftRen ctx 2) = weakenRelTerm2 a := by
        simp only [weakenRelTerm2, weakenRelTerm, relTerm_rename_rename]; rfl
      rw [haEq]; exact s12ModusPonens rfl rfl (s12BasicAxAt Γs2 _ (.bitLenMono (.var 1) (weakenRelTerm2 a)))
        (s12SwapR (.weakenR Γs2 _ _ trivial hKLeA2))
    refine s12BBPremiseAt (r := 2) a b (relBitLenTerm (.var 1)) φ 6 hPremIdx2 hLenKLeLenA ?_
    have hb3Eq : weakenRelTerm (b.rename (shiftRen ctx 2)) = weakenRelTerm3 b := by
      simp only [weakenRelTerm3, weakenRelTerm2, weakenRelTerm, relTerm_rename_rename]; rfl
    rw [hb3Eq]
    let b3 := weakenRelTerm3 b
    let b4 : RelPV1Term (ctx + 4) := weakenRelTerm b3
    let b5 : RelPV1Term (ctx + 5) := weakenRelTerm b4
    let arrNew : RelPV1Term (ctx + 3) := relPadAppendTerm b3 (.var 1) (.var 0)
    let boundNew : RelPV1Term (ctx + 3) := relSmashTerm (relS1Term (.var 2)) b3
    let Γs3 : List (RelBussForm (ctx + 3)) :=
      .le (.var 0) b3 :: phiAtIdx (r := 2) (relBitLenTerm (.var 1)) φ :: Γs2.map weakenRelForm
    have hOneLeK3 : S12AlphaProof (ctx + 3) Γs3 [.le relOneTerm (.var 2)] := by
      have hm : .le relOneTerm (.var 2) ∈ Γs3 := by
        simp only [Γs3, Γs2, Γs1, List.map_cons, List.map_nil, weakenRelForm, RelBussForm.rename,
          relOneTerm_rename_local]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))))
      exact .ax Γs3 _ _ trivial trivial hm List.mem_cons_self
    have hYLeB3 : S12AlphaProof (ctx + 3) Γs3 [.le (.var 0) b3] :=
      .ax Γs3 _ _ trivial trivial List.mem_cons_self List.mem_cons_self
    have hSuccArrLe : S12AlphaProof (ctx + 3) Γs3
        [.le (relSuccTerm (.var 1)) (relSmashTerm (relS1Term (relHalfTerm (.var 2))) b3)] := by
      have hm : .le (relSuccTerm (.var 1))
          (relSmashTerm (relS1Term (relHalfTerm (.var 2))) b3) ∈ Γs3 := by
        have hEq : weakenRelForm (.le (relSuccTerm (.var 0))
            (relSmashTerm (relS1Term (relHalfTerm (.var 1))) (weakenRelTerm2 b))) =
          .le (relSuccTerm (.var 1)) (relSmashTerm (relS1Term (relHalfTerm (.var 2))) b3) := by
          simp only [weakenRelForm, RelBussForm.rename, relSuccTerm_rename, relSmashTerm_rename,
            relS1Term_rename, relHalfTerm_rename, b3, weakenRelTerm3, weakenRelTerm]; rfl
        rw [← hEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact .ax Γs3 _ _ trivial trivial hm List.mem_cons_self
    have hSuccNewLe : S12AlphaProof (ctx + 3) Γs3 [.le (relSuccTerm arrNew) boundNew] :=
      s12ModusPonens rfl rfl (s12BasicAxAt Γs3 [] (.padAppendStepLtSmash b3 (.var 2) (.var 1) (.var 0)))
        (.conjR Γs3 [] _ _ trivial hOneLeK3 (.conjR Γs3 [] _ _ trivial hYLeB3 hSuccArrLe))
    have hArrNewLe : S12AlphaProof (ctx + 3) Γs3 [.le arrNew boundNew] := s12LeOfSuccLe hSuccNewLe
    have hGoal3Eq : ([goal1].map weakenRelForm).map weakenRelForm =
        [.exB boundNew
          (.conj (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (.var 3)) b4))
            (.allSharp (.var 3)
              (.conj (.le (relBBEntry b5 (.var 4) (.var 1) (.var 0)) b5)
                (φ.subst (relSubstTwoShift (r := 5)
                  (relBBEntry b5 (.var 4) (.var 1) (.var 0)) (.var 0))))))] := by
      simp only [List.map_cons, List.map_nil, goal1, weakenRelForm, RelBussForm.rename, boundNew,
        b4, b5, b3, weakenRelTerm3, weakenRelTerm2, weakenRelTerm, relSmashTerm_rename,
        relS1Term_rename, relSuccTerm_rename, relBBEntry_rename, relForm_rename_subst,
        relTerm_rename_rename]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
      cases kv with
      | zero => simp only [relSubstTwoShift, relBBEntry_rename, relTerm_rename_rename]; rfl
      | succ kv' => cases kv' with | zero => rfl | succ j => rfl
    rw [hGoal3Eq]
    refine .exBR Γs3 [] boundNew arrNew _ trivial hArrNewLe ?_
    have hSubNew : (RelBussForm.conj
        (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (.var 3)) b4))
        (.allSharp (.var 3)
          (.conj (.le (relBBEntry b5 (.var 4) (.var 1) (.var 0)) b5)
            (φ.subst (relSubstTwoShift (r := 5)
              (relBBEntry b5 (.var 4) (.var 1) (.var 0)) (.var 0)))))).subst
        (relSubstOne arrNew) =
      .conj (.le (relSuccTerm arrNew) boundNew)
        (.allSharp (.var 2)
          (.conj (.le (relBBEntry b4 (.var 3) (weakenRelTerm arrNew) (.var 0)) b4)
            (φ.subst (relSubstTwoShift (r := 4)
              (relBBEntry b4 (.var 3) (weakenRelTerm arrNew) (.var 0)) (.var 0))))) := by
      simp only [RelBussForm.subst, relSuccTerm_subst, relSmashTerm_subst, relS1Term_subst,
        relBBEntry_subst, relForm_subst_subst, boundNew, b5, b4, relTerm_subst_weakenOne]
      have hb5 : (weakenRelTerm (weakenRelTerm b3)).subst (liftRelSubst (relSubstOne arrNew)) =
          weakenRelTerm b3 := liftSubst_relSubstOne_weaken arrNew b3
      congr 1; congr 1; congr 1
      · rw [hb5]; rfl
      · congr 1; funext ⟨kv, hkv⟩
        cases kv with
        | zero => simp only [relSubstTwoShift, relBBEntry_subst, hb5]; rfl
        | succ kv' => cases kv' with | zero => rfl | succ j => rfl
    rw [hSubNew]
    refine .conjR Γs3 [] _ _ trivial hSuccNewLe ?_
    refine .allSharpR Γs3 [] (.var 2) _ trivial ?_
    let Γs4 : List (RelBussForm (ctx + 4)) :=
      .le (.var 0) (relBitLenTerm (weakenRelTerm (.var 2))) :: Γs3.map weakenRelForm
    let eNew4 : RelPV1Term (ctx + 4) := relBBEntry b4 (.var 3) (weakenRelTerm arrNew) (.var 0)
    let target4 : RelBussForm (ctx + 4) :=
      .conj (.le eNew4 b4) (φ.subst (relSubstTwoShift (r := 4) eNew4 (.var 0)))
    have hArrNewW : weakenRelTerm arrNew = relPadAppendTerm b4 (.var 2) (.var 1) := by
      simp only [arrNew, weakenRelTerm, relPadAppendTerm_rename, b4]; rfl
    have hOneLeK4 : S12AlphaProof (ctx + 4) Γs4 [.le relOneTerm (.var 3)] := by
      have hm : .le relOneTerm (.var 3) ∈ Γs4 := by
        simp only [Γs4, Γs3, Γs2, Γs1, List.map_cons, List.map_nil, weakenRelForm, RelBussForm.rename,
          relOneTerm_rename_local]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))
      exact .ax Γs4 _ _ trivial trivial hm List.mem_cons_self
    have hJLeLenK4 : S12AlphaProof (ctx + 4) Γs4 [.le (.var 0) (relBitLenTerm (.var 3))] :=
      .ax Γs4 _ _ trivial trivial List.mem_cons_self List.mem_cons_self
    have hBitLenStep : S12AlphaProof (ctx + 4) Γs4
        [.eq (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3)))) (relBitLenTerm (.var 3))] :=
      s12ModusPonens rfl rfl (s12BasicAxAt Γs4 [] (.bitLenHalfSucc (.var 3))) hOneLeK4
    have hJLeSucc : S12AlphaProof (ctx + 4) Γs4
        [.le (.var 0) (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3))))] := by
      let ψ : RelBussForm (ctx + 5) := .le (.var 1) (.var 0)
      exact s12EqSubstRight (relBitLenTerm (.var 3))
        (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3)))) ψ rfl
        (s12EqSymm hBitLenStep) hJLeLenK4
    have hSplit : S12AlphaProof (ctx + 4) Γs4
        [.disj (.le (.var 0) (relBitLenTerm (relHalfTerm (.var 3))))
          (.eq (.var 0) (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3)))))] :=
      s12ModusPonens rfl rfl (s12BasicAxAt Γs4 [] (.leSuccIff (.var 0) _)) hJLeSucc
    refine .cut Γs4 [target4]
      (.disj (.le (.var 0) (relBitLenTerm (relHalfTerm (.var 3))))
        (.eq (.var 0) (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3))))))
      rfl (s12SwapR (.weakenR Γs4 _ target4 trivial hSplit))
      (.disjL Γs4 [target4] _ _ trivial ?_ ?_)
    · -- Case A: `j ≤ |⌊k/2⌋|`.
      let ΓA : List (RelBussForm (ctx + 4)) :=
        .le (.var 0) (relBitLenTerm (relHalfTerm (.var 3))) :: Γs4
      let eOld4 : RelPV1Term (ctx + 4) := relBBEntry b4 (relHalfTerm (.var 3)) (.var 2) (.var 0)
      have hJLeHalf : S12AlphaProof (ctx + 4) ΓA [.le (.var 0) (relBitLenTerm (relHalfTerm (.var 3)))] :=
        .ax ΓA _ _ trivial trivial List.mem_cons_self List.mem_cons_self
      have hOneA : S12AlphaProof (ctx + 4) ΓA [.le relOneTerm (.var 3)] :=
        .weakenL Γs4 _ _ trivial hOneLeK4
      have hEqOld : S12AlphaProof (ctx + 4) ΓA [.eq eNew4 eOld4] := by
        dsimp only [eNew4, eOld4]; rw [hArrNewW]; exact s12ModusPonens rfl rfl
          (s12BasicAxAt ΓA [] (.seqGetStepOld b4 (.var 3) (.var 2) (.var 1) (.var 0)))
          (.conjR ΓA [] _ _ trivial hOneA hJLeHalf)
      let allF : RelBussForm (ctx + 4) :=
        .allSharp (relHalfTerm (.var 3))
          (.conj (.le (relBBEntry b5 (relHalfTerm (.var 4)) (.var 3) (.var 0)) b5)
            (φ.subst (relSubstTwoShift (r := 5)
              (relBBEntry b5 (relHalfTerm (.var 4)) (.var 3) (.var 0)) (.var 0))))
      have hIHIdx : ΓA[5]? = some allF := by
        have hEqIH : weakenRelForm (weakenRelForm (.allSharp (relHalfTerm (.var 1))
            (.conj (.le (relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0))
                (weakenRelTerm3 b))
              (φ.subst (relSubstTwoShift (r := 3)
                (relBBEntry (weakenRelTerm3 b) (relHalfTerm (.var 2)) (.var 1) (.var 0)) (.var 0)))))) =
            allF := by
          simp only [allF, weakenRelForm, RelBussForm.rename, relHalfTerm_rename, relBBEntry_rename,
            relForm_rename_subst, b5, b4, b3, weakenRelTerm3, weakenRelTerm2, weakenRelTerm,
            relTerm_rename_rename]
          congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
          cases kv with
          | zero =>
              simp only [relSubstTwoShift, relBBEntry_rename, relHalfTerm_rename,
                relTerm_rename_rename]; rfl
          | succ kv' => cases kv' with | zero => rfl | succ j => rfl
        exact congrArg some hEqIH
      have hOldProp : S12AlphaProof (ctx + 4) ΓA
          [.conj (.le eOld4 b4) (φ.subst (relSubstTwoShift (r := 4) eOld4 (.var 0)))] := by
        have hSubOld : (RelBussForm.conj
            (.le (relBBEntry b5 (relHalfTerm (.var 4)) (.var 3) (.var 0)) b5)
            (φ.subst (relSubstTwoShift (r := 5)
              (relBBEntry b5 (relHalfTerm (.var 4)) (.var 3) (.var 0)) (.var 0)))).subst
            (relSubstOne (.var 0)) =
          .conj (.le eOld4 b4) (φ.subst (relSubstTwoShift (r := 4) eOld4 (.var 0))) := by
          simp only [RelBussForm.subst, relBBEntry_subst, relHalfTerm_subst, relForm_subst_subst,
            eOld4, b5, relTerm_subst_weakenOne]
          congr 1; congr 1; funext ⟨kv, hkv⟩
          cases kv with
          | zero =>
              simp only [relSubstTwoShift, relBBEntry_subst, relHalfTerm_subst,
                relTerm_subst_weakenOne]; rfl
          | succ kv' => cases kv' with | zero => rfl | succ j => rfl
        exact s12ContractIdx 5 hIHIdx (.allSharpL ΓA _ (relHalfTerm (.var 3)) (.var 0) _ trivial
          (s12SwapR (.weakenR ΓA _ _ trivial hJLeHalf))
          (hSubOld.symm ▸ .ax _ _ _ trivial trivial List.mem_cons_self List.mem_cons_self))
      let ψT : RelBussForm (ctx + 5) := .conj (.le (.var 0) b5) (phiAtIdx (r := 4) (.var 0) φ)
      have hψT1 : IsRelSigma1b ψT = true := by
        simp only [ψT, IsRelSigma1b, Bool.true_and]; exact isRelSigma1b_phiAtIdx _ φ hφ
      have hsubOld : ψT.subst (relSubstOne eOld4) =
          .conj (.le eOld4 b4) (φ.subst (relSubstTwoShift (r := 4) eOld4 (.var 0))) := by
        simp only [ψT, RelBussForm.subst, b5, relTerm_subst_weakenOne, phiAtIdx_substOne]; rfl
      have hsubNew : ψT.subst (relSubstOne eNew4) = target4 := by
        simp only [ψT, target4, RelBussForm.subst, b5, relTerm_subst_weakenOne, phiAtIdx_substOne]; rfl
      rw [← hsubNew]; exact s12EqSubstRight eOld4 eNew4 ψT hψT1 (s12EqSymm hEqOld) (hsubOld ▸ hOldProp)
    · -- Case B: `j = succ |⌊k/2⌋| = |k|`.
      let ΓB : List (RelBussForm (ctx + 4)) :=
        .eq (.var 0) (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3)))) :: Γs4
      have hJEqSucc : S12AlphaProof (ctx + 4) ΓB
          [.eq (.var 0) (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3))))] :=
        .ax ΓB _ _ trivial trivial List.mem_cons_self List.mem_cons_self
      have hBitLenStepB : S12AlphaProof (ctx + 4) ΓB
          [.eq (relSuccTerm (relBitLenTerm (relHalfTerm (.var 3)))) (relBitLenTerm (.var 3))] :=
        .weakenL Γs4 _ _ trivial hBitLenStep
      have hJEqLenK : S12AlphaProof (ctx + 4) ΓB [.eq (.var 0) (relBitLenTerm (.var 3))] := by
        let ψ : RelBussForm (ctx + 5) := .eq (.var 1) (.var 0)
        exact s12EqSubstRight _ (relBitLenTerm (.var 3)) ψ rfl hBitLenStepB hJEqSucc
      have hOneB : S12AlphaProof (ctx + 4) ΓB [.le relOneTerm (.var 3)] :=
        .weakenL Γs4 _ _ trivial hOneLeK4
      have hYLeB4 : S12AlphaProof (ctx + 4) ΓB [.le (.var 1) b4] :=
        .ax ΓB _ _ trivial trivial
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
      have hEqAtLenK : S12AlphaProof (ctx + 4) ΓB
          [.eq (relBBEntry b4 (.var 3) (weakenRelTerm arrNew) (relBitLenTerm (.var 3))) (.var 1)] := by
        rw [hArrNewW]; exact s12ModusPonens rfl rfl
          (s12BasicAxAt ΓB [] (.seqGetStepNew b4 (.var 3) (.var 2) (.var 1)))
          (.conjR ΓB [] _ _ trivial hOneB hYLeB4)
      have hEqY : S12AlphaProof (ctx + 4) ΓB [.eq eNew4 (.var 1)] := by
        let ψ : RelBussForm (ctx + 5) :=
          .eq (relBBEntry b5 (.var 4) (weakenRelTerm (weakenRelTerm arrNew)) (.var 0)) (.var 2)
        have hsubJ : ψ.subst (relSubstOne (.var 0)) = .eq eNew4 (.var 1) := by
          simp only [ψ, eNew4, RelBussForm.subst, relBBEntry_subst, b5, relTerm_subst_weakenOne]; rfl
        have hsubL : ψ.subst (relSubstOne (relBitLenTerm (.var 3))) =
            .eq (relBBEntry b4 (.var 3) (weakenRelTerm arrNew) (relBitLenTerm (.var 3))) (.var 1) := by
          simp only [ψ, RelBussForm.subst, relBBEntry_subst, b5, relTerm_subst_weakenOne]; rfl
        rw [← hsubJ]; exact s12EqSubstRight (relBitLenTerm (.var 3)) (.var 0) ψ rfl
          (s12EqSymm hJEqLenK) (hsubL ▸ hEqAtLenK)
      have hPhiLenKY : S12AlphaProof (ctx + 4) ΓB
          [φ.subst (relSubstTwoShift (r := 4) (.var 1) (relBitLenTerm (.var 3)))] := by
        have hm : weakenRelForm (phiAtIdx (r := 2) (relBitLenTerm (.var 1)) φ) ∈ ΓB :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have heq : weakenRelForm (phiAtIdx (r := 2) (relBitLenTerm (.var 1)) φ) =
            φ.subst (relSubstTwoShift (r := 4) (.var 1) (relBitLenTerm (.var 3))) := by
          simp only [weakenRelForm, phiAtIdx, relForm_rename_subst]; congr 1; funext ⟨kv, hkv⟩
          cases kv with | zero => rfl | succ kv' =>
              cases kv' with
              | zero => simp only [weakenRelTerm, relBitLenTerm_rename]; rfl
              | succ j => rfl
        rw [← heq]; exact .ax ΓB _ _ trivial trivial hm List.mem_cons_self
      have hPhiJY : S12AlphaProof (ctx + 4) ΓB
          [φ.subst (relSubstTwoShift (r := 4) (.var 1) (.var 0))] := by
        let ψ : RelBussForm (ctx + 5) := φ.subst (relSubstTwoShift (r := 5) (.var 2) (.var 0))
        have hsub : ∀ u : RelPV1Term (ctx + 4), ψ.subst (relSubstOne u) =
            φ.subst (relSubstTwoShift (r := 4) (.var 1) u) := fun u => by
          dsimp only [ψ]; rw [relForm_subst_subst]; congr 1; funext ⟨kv, hkv⟩
          cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
        rw [← hsub (.var 0)]
        exact s12EqSubstRight (relBitLenTerm (.var 3)) (.var 0) ψ
          (by dsimp only [ψ]; rw [isRelSigma1b_subst]; exact hφ) (s12EqSymm hJEqLenK)
          (hsub (relBitLenTerm (.var 3)) ▸ hPhiLenKY)
      let ψT : RelBussForm (ctx + 5) := .conj (.le (.var 0) b5) (phiAtIdx (r := 4) (.var 0) φ)
      have hsubT : ∀ u : RelPV1Term (ctx + 4), ψT.subst (relSubstOne u) =
          .conj (.le u b4) (φ.subst (relSubstTwoShift (r := 4) u (.var 0))) := fun u => by
        simp only [ψT, RelBussForm.subst, b5, relTerm_subst_weakenOne, phiAtIdx_substOne]; rfl
      rw [show target4 = ψT.subst (relSubstOne eNew4) from (hsubT eNew4).symm]
      exact s12EqSubstRight (.var 1) eNew4 ψT
        (by simp only [ψT, IsRelSigma1b, Bool.true_and]; exact isRelSigma1b_phiAtIdx _ φ hφ)
        (s12EqSymm hEqY) (hsubT (.var 1) ▸ .conjR ΓB [] _ _ trivial hYLeB4 hPhiJY)
  -- Step 3: Apply `Σ₁ᵇ(α)-PIND` at `t := a`, discharge `a ≤ a`, and project out `relBBConclusion`.
  have hPind : S12AlphaProof ctx [relBBPremise a b φ]
      [(bbPindInv a b φ).subst (relSubstOne a)] :=
    RelProof.pind (sys := .s12) [relBBPremise a b φ] [] (bbPindInv a b φ)
      (isRelSigma1b_bbPindInv a b φ hφ) a hBase hStep
  rw [bbPindInv_substOne] at hPind; dsimp only [bbPindInvAt] at hPind
  have hExStrong : S12AlphaProof ctx [relBBPremise a b φ]
      [.exB (relBBBound a b)
        (.conj (.le (relSuccTerm (.var 0)) (relSmashTerm (relS1Term (weakenRelTerm a)) (weakenRelTerm b)))
          (.allSharp (weakenRelTerm a) (relBBEntryBody a b φ)))] :=
    s12ModusPonens rfl
      (by simp only [IsRelSigma1b, Bool.true_and]; exact isRelSigma1b_relBBEntryBody a b φ hφ)
      hPind (s12BasicAxAt [relBBPremise a b φ] [] (.leRefl a))
  refine .cut [relBBPremise a b φ] [relBBConclusion a b φ] _
    (by
      change IsRelSigma1b _ = true
      simp only [IsRelSigma1b, Bool.true_and]; exact isRelSigma1b_relBBEntryBody a b φ hφ)
    (s12SwapR (.weakenR _ _ _ trivial hExStrong)) ?_
  refine .exBL [relBBPremise a b φ] [relBBConclusion a b φ] _ _ (Or.inl rfl) ?_
  refine s12SwapL (.conjL _ _ _ _ ?_)
  have hConclWeak : weakenRelForm (relBBConclusion a b φ) =
      .exB (weakenRelTerm (relBBBound a b))
        (.allSharp (weakenRelTerm2 a)
          (.conj (.le (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 1) (.var 0)) (weakenRelTerm3 b))
            (φ.subst (relSubstTwoShift (r := 3)
              (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 1) (.var 0)) (.var 0))))) := by
    simp only [weakenRelForm, relBBConclusion, relBBEntryBody, RelBussForm.rename, weakenRelTerm,
      weakenRelTerm2, weakenRelTerm3, relBBEntry_rename, relForm_rename_subst, relTerm_rename_rename]
    congr 1; congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
    cases kv with
    | zero => simp only [relSubstTwoShift, relBBEntry_rename, relTerm_rename_rename]; rfl
    | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  simp only [List.map_cons, List.map_nil]; rw [hConclWeak]
  refine .exBR _ [] (weakenRelTerm (relBBBound a b)) (.var 0) _ trivial
    (.ax _ _ _ trivial trivial (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self) ?_
  have hSubAll : (RelBussForm.allSharp (weakenRelTerm2 a)
      (.conj (.le (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 1) (.var 0)) (weakenRelTerm3 b))
        (φ.subst (relSubstTwoShift (r := 3)
          (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 1) (.var 0)) (.var 0))))).subst
      (relSubstOne (.var 0)) =
      .allSharp (weakenRelTerm a) (relBBEntryBody a b φ) := by
    simp only [RelBussForm.subst, relBBEntryBody, relBBEntry_subst, relForm_subst_subst,
      weakenRelTerm2, relTerm_subst_weakenOne]
    have hb3 : (weakenRelTerm3 b).subst (liftRelSubst (relSubstOne (.var 0))) = weakenRelTerm2 b :=
      liftSubst_relSubstOne_weaken (.var 0) (weakenRelTerm b)
    have ha3 : (weakenRelTerm3 a).subst (liftRelSubst (relSubstOne (.var 0))) = weakenRelTerm2 a :=
      liftSubst_relSubstOne_weaken (.var 0) (weakenRelTerm a)
    congr 1; congr 1
    · rw [hb3, ha3]; rfl
    · congr 1; funext ⟨kv, hkv⟩
      cases kv with
      | zero => simp only [relSubstTwoShift, relBBEntry_subst, hb3, ha3]; rfl
      | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  rw [hSubAll]; exact .ax _ _ _ trivial trivial (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

/-- Corollary: `S¹₂(α)` syntactically proves `BB(Σ^b_0(α))`. -/
def s12Alpha_proves_bbSigma0b {ctx : Nat} (a b : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigma0b φ = true) :
    S12AlphaProof ctx [relBBPremise a b φ] [relBBConclusion a b φ] :=
  s12Alpha_proves_bbSigma1b a b φ (isRelSigma1b_of_isRelSigma0b hφ)

/-- **Cook–Thapen Weak Arithmetic Sequent Calculus `PV₁(α) + BB(Σ^b_i(α))`:**
Extends `PV1AlphaSeqProof` (`PV₁(α)`) with the Bounded Replacement schema `bbAx` at level
`lvl ∈ {bb0, bb1}`, structural rules, `Σ^b_1(α)`-cut, and bounded/sharply-bounded quantifier rules. -/
inductive RelPV1BBProof (lvl : RelBBLevel) :
    (ctx : Nat) → List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ofPV1Seq {ctx} {Γ Δ : List (RelBussForm ctx)} : PV1AlphaSeqProof ctx Γ Δ → RelPV1BBProof lvl ctx Γ Δ
  | ax {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) (hL : φ ∈ Γ) (hR : φ ∈ Δ) :
      RelPV1BBProof lvl ctx Γ Δ
  | bbAx {ctx} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) (hok : lvl.Allows φ) :
      RelPV1BBProof lvl ctx [relBBPremise a b φ] [relBBConclusion a b φ]
  | weakenL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx Γ Δ → RelPV1BBProof lvl ctx (φ :: Γ) Δ
  | weakenR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx Γ Δ → RelPV1BBProof lvl ctx Γ (φ :: Δ)
  | exchangeL {ctx} {Γ Γ' : List (RelBussForm ctx)} (Δ : List (RelBussForm ctx)) (hp : Γ.Perm Γ') :
      RelPV1BBProof lvl ctx Γ Δ → RelPV1BBProof lvl ctx Γ' Δ
  | exchangeR {ctx} (Γ : List (RelBussForm ctx)) {Δ Δ' : List (RelBussForm ctx)} (hp : Δ.Perm Δ') :
      RelPV1BBProof lvl ctx Γ Δ → RelPV1BBProof lvl ctx Γ Δ'
  | contractL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx (φ :: φ :: Γ) Δ → RelPV1BBProof lvl ctx (φ :: Γ) Δ
  | contractR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx Γ (φ :: φ :: Δ) → RelPV1BBProof lvl ctx Γ (φ :: Δ)
  | cut {ctx} (Γ Δ : List (RelBussForm ctx)) (χ : RelBussForm ctx) (hχ : IsRelSigma1b χ = true) :
      RelPV1BBProof lvl ctx Γ (χ :: Δ) → RelPV1BBProof lvl ctx (χ :: Γ) Δ → RelPV1BBProof lvl ctx Γ Δ
  | conjL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx (φ :: ψ :: Γ) Δ → RelPV1BBProof lvl ctx (.conj φ ψ :: Γ) Δ
  | conjR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx Γ (φ :: Δ) → RelPV1BBProof lvl ctx Γ (ψ :: Δ) → RelPV1BBProof lvl ctx Γ (.conj φ ψ :: Δ)
  | disjL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx (φ :: Γ) Δ → RelPV1BBProof lvl ctx (ψ :: Γ) Δ → RelPV1BBProof lvl ctx (.disj φ ψ :: Γ) Δ
  | disjR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelPV1BBProof lvl ctx Γ (φ :: ψ :: Δ) → RelPV1BBProof lvl ctx Γ (.disj φ ψ :: Δ)
  | implL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) (hφ : IsRelSigma0b φ = true) :
      RelPV1BBProof lvl ctx Γ (φ :: Δ) → RelPV1BBProof lvl ctx (ψ :: Γ) Δ → RelPV1BBProof lvl ctx (.impl φ ψ :: Γ) Δ
  | implR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) (hφ : IsRelSigma0b φ = true) :
      RelPV1BBProof lvl ctx (φ :: Γ) (ψ :: Δ) → RelPV1BBProof lvl ctx Γ (.impl φ ψ :: Δ)
  | exBL {ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelPV1BBProof lvl (ctx + 1) ((.le (.var 0) (weakenRelTerm t)) :: φ :: Γ.map weakenRelForm)
        (Δ.map weakenRelForm) → RelPV1BBProof lvl ctx (.exB t φ :: Γ) Δ
  | exBR {ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelPV1BBProof lvl ctx Γ (.le u t :: Δ) → RelPV1BBProof lvl ctx Γ (φ.subst (relSubstOne u) :: Δ) →
      RelPV1BBProof lvl ctx Γ (.exB t φ :: Δ)
  | allBR {ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelPV1BBProof lvl (ctx + 1) ((.le (.var 0) (weakenRelTerm t)) :: Γ.map weakenRelForm)
        (φ :: Δ.map weakenRelForm) → RelPV1BBProof lvl ctx Γ (.allB t φ :: Δ)
  | allSharpL {ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelPV1BBProof lvl ctx Γ (.le u (relBitLenTerm t) :: Δ) →
      RelPV1BBProof lvl ctx (φ.subst (relSubstOne u) :: Γ) Δ → RelPV1BBProof lvl ctx (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelPV1BBProof lvl (ctx + 1) ((.le (.var 0) (relBitLenTerm (weakenRelTerm t))) :: Γ.map weakenRelForm)
        (φ :: Δ.map weakenRelForm) → RelPV1BBProof lvl ctx Γ (.allSharp t φ :: Δ)

/-- Shorthand for `PV₁(α) + BB(Σ^b_0(α))`. -/
abbrev PV1AlphaBB0Proof := RelPV1BBProof .bb0

/-- Shorthand for `PV₁(α) + BB(Σ^b_1(α))`. -/
abbrev PV1AlphaBB1Proof := RelPV1BBProof .bb1

/-- Syntactic inclusion `PV₁(α) + BB(Σ^b_0(α)) ⊆ PV₁(α) + BB(Σ^b_1(α))`. -/
def relPV1BB0_to_relPV1BB1 :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PV1AlphaBB0Proof ctx Γ Δ → PV1AlphaBB1Proof ctx Γ Δ
  | _, _, _, .ofPV1Seq p => .ofPV1Seq p
  | _, _, _, .ax Γ Δ φ hL hR => .ax Γ Δ φ hL hR
  | _, _, _, .bbAx a b φ hok => .bbAx a b φ (isRelSigma1b_of_isRelSigma0b hok)
  | _, _, _, .weakenL Γ Δ φ p => .weakenL Γ Δ φ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .weakenR Γ Δ φ p => .weakenR Γ Δ φ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .exchangeL Δ hp p => .exchangeL Δ hp (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .exchangeR Γ hp p => .exchangeR Γ hp (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .contractL Γ Δ φ p => .contractL Γ Δ φ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .contractR Γ Δ φ p => .contractR Γ Δ φ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .cut Γ Δ χ hχ p1 p2 => .cut Γ Δ χ hχ (relPV1BB0_to_relPV1BB1 p1) (relPV1BB0_to_relPV1BB1 p2)
  | _, _, _, .conjL Γ Δ φ ψ p => .conjL Γ Δ φ ψ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .conjR Γ Δ φ ψ p1 p2 => .conjR Γ Δ φ ψ (relPV1BB0_to_relPV1BB1 p1) (relPV1BB0_to_relPV1BB1 p2)
  | _, _, _, .disjL Γ Δ φ ψ p1 p2 => .disjL Γ Δ φ ψ (relPV1BB0_to_relPV1BB1 p1) (relPV1BB0_to_relPV1BB1 p2)
  | _, _, _, .disjR Γ Δ φ ψ p => .disjR Γ Δ φ ψ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .implL Γ Δ φ ψ hφ p1 p2 => .implL Γ Δ φ ψ hφ (relPV1BB0_to_relPV1BB1 p1) (relPV1BB0_to_relPV1BB1 p2)
  | _, _, _, .implR Γ Δ φ ψ hφ p => .implR Γ Δ φ ψ hφ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .exBL Γ Δ t φ p => .exBL Γ Δ t φ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .exBR Γ Δ t u φ p1 p2 => .exBR Γ Δ t u φ (relPV1BB0_to_relPV1BB1 p1) (relPV1BB0_to_relPV1BB1 p2)
  | _, _, _, .allBR Γ Δ t φ p => .allBR Γ Δ t φ (relPV1BB0_to_relPV1BB1 p)
  | _, _, _, .allSharpL Γ Δ t u φ p1 p2 =>
      .allSharpL Γ Δ t u φ (relPV1BB0_to_relPV1BB1 p1) (relPV1BB0_to_relPV1BB1 p2)
  | _, _, _, .allSharpR Γ Δ t φ p => .allSharpR Γ Δ t φ (relPV1BB0_to_relPV1BB1 p)

/-- **Syntactic Proof Translation `PV₁(α) + BB(Σ^b_i(α)) ⊆ S¹₂(α)` (`i ∈ {0, 1}`):**
Every derivation in `RelPV1BBProof lvl` compiles directly into a syntactic `S12AlphaProof`
derivation by expanding `bbAx` via `s12Alpha_proves_bbSigma1b`. -/
def relPV1BBProof_to_s12Alpha {lvl : RelBBLevel} :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}, RelPV1BBProof lvl ctx Γ Δ → S12AlphaProof ctx Γ Δ
  | _, _, _, .ofPV1Seq p => pv1AlphaSeq_to_s12Alpha p
  | _, _, _, .ax Γ Δ φ hL hR => .ax Γ Δ φ trivial trivial hL hR
  | _, _, _, .bbAx a b φ hok =>
      match lvl, hok with
      | .bb0, h0 => s12Alpha_proves_bbSigma0b a b φ h0
      | .bb1, h1 => s12Alpha_proves_bbSigma1b a b φ h1
  | _, _, _, .weakenL Γ Δ φ p => .weakenL Γ Δ φ trivial (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .weakenR Γ Δ φ p => .weakenR Γ Δ φ trivial (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .exchangeL Δ hp p => .exchangeL Δ hp (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .exchangeR Γ hp p => .exchangeR Γ hp (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .contractL Γ Δ φ p => .contractL Γ Δ φ (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .contractR Γ Δ φ p => .contractR Γ Δ φ (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .cut Γ Δ χ hχ p1 p2 => .cut Γ Δ χ hχ (relPV1BBProof_to_s12Alpha p1) (relPV1BBProof_to_s12Alpha p2)
  | _, _, _, .conjL Γ Δ φ ψ p => .conjL Γ Δ φ ψ (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .conjR Γ Δ φ ψ p1 p2 =>
      .conjR Γ Δ φ ψ trivial (relPV1BBProof_to_s12Alpha p1) (relPV1BBProof_to_s12Alpha p2)
  | _, _, _, .disjL Γ Δ φ ψ p1 p2 =>
      .disjL Γ Δ φ ψ trivial (relPV1BBProof_to_s12Alpha p1) (relPV1BBProof_to_s12Alpha p2)
  | _, _, _, .disjR Γ Δ φ ψ p => .disjR Γ Δ φ ψ trivial (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .implL Γ Δ φ ψ hφ p1 p2 =>
      .implL Γ Δ φ ψ hφ (relPV1BBProof_to_s12Alpha p1) (relPV1BBProof_to_s12Alpha p2)
  | _, _, _, .implR Γ Δ φ ψ hφ p => .implR Γ Δ φ ψ hφ (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .exBL Γ Δ t φ p => .exBL Γ Δ t φ (Or.inl rfl) (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .exBR Γ Δ t u φ p1 p2 =>
      .exBR Γ Δ t u φ trivial (relPV1BBProof_to_s12Alpha p1) (relPV1BBProof_to_s12Alpha p2)
  | _, _, _, .allBR Γ Δ t φ p => .allBR Γ Δ t φ trivial (relPV1BBProof_to_s12Alpha p)
  | _, _, _, .allSharpL Γ Δ t u φ p1 p2 =>
      .allSharpL Γ Δ t u φ trivial (relPV1BBProof_to_s12Alpha p1) (relPV1BBProof_to_s12Alpha p2)
  | _, _, _, .allSharpR Γ Δ t φ p => .allSharpR Γ Δ t φ trivial (relPV1BBProof_to_s12Alpha p)

/-- Standard-model soundness of `RelPV1BBProof lvl` for every oracle `α : Oracle`. -/
theorem relPV1BBProof_sound {lvl : RelBBLevel} (α : Oracle) {ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (π : RelPV1BBProof lvl ctx Γ Δ) :
    ∀ ρ : Fin ctx → Nat,
      (∀ γ ∈ Γ, RelSat α ρ γ) → ∃ δ ∈ Δ, RelSat α ρ δ :=
  relProof_sound α (relPV1BBProof_to_s12Alpha π)

/-- Pure (oracle-free) `BB(Σ^b_1)` provability in `S¹₂` over lifted `BussForm`. -/
def pureS12_proves_bbSigma1b {ctx : Nat} (a b : PV1Term false ctx)
    (φ : BussForm (ctx + 2)) (hφ : IsSigma1b φ = true) :
    S12AlphaProof ctx
      [relBBPremise (liftPureTermToRel a) (liftPureTermToRel b) (liftPureBussForm φ)]
      [relBBConclusion (liftPureTermToRel a) (liftPureTermToRel b) (liftPureBussForm φ)] :=
  s12Alpha_proves_bbSigma1b (liftPureTermToRel a) (liftPureTermToRel b) (liftPureBussForm φ)
    (by rw [isRelSigma1b_liftPureBussForm]; exact hφ)

/-! ## Section 2: `C⁰_2` vs. `Δ^b_1-CR` (`TC⁰` Counting-Replacement Boundary) -/

/-- Combined `Σ^b_0` body for reducing `Δ^b_1` bit-replacement (`Δ^b_1-CR`) to `BB(Σ^b_0)`:
a pair `p = (bit, wit)` certifying either `(bit = 1 ∧ wit ≤ b ∧ φPos(i, wit))` or
`(bit = 0 ∧ wit ≤ b ∧ φNeg(i, wit))`. -/
def delta1bCRBody {ctx : Nat} (b : RelPV1Term ctx)
    (φPos φNeg : RelBussForm (ctx + 2)) : RelBussForm (ctx + 2) :=
  let b2 := weakenRelTerm2 b
  let bitT := relFstTerm (.var 0)
  let witT := relSndTerm (.var 0)
  .disj
    (.conj (.eq bitT relOneTerm) (.conj (.le witT b2)
      (φPos.subst (relSubstTwoShift (r := 2) witT (.var 1)))))
    (.conj (.eq bitT relZeroTerm) (.conj (.le witT b2)
      (φNeg.subst (relSubstTwoShift (r := 2) witT (.var 1)))))

/-- `delta1bCRBody` is `Σ^b_0` whenever `φPos` and `φNeg` are `Σ^b_0`. -/
theorem isRelSigma0b_delta1bCRBody {ctx : Nat} (b : RelPV1Term ctx)
    (φPos φNeg : RelBussForm (ctx + 2))
    (hP : IsRelSigma0b φPos = true) (hN : IsRelSigma0b φNeg = true) :
    IsRelSigma0b (delta1bCRBody b φPos φNeg) = true := by
  simp only [delta1bCRBody, IsRelSigma0b, Bool.true_and]; rw [isRelSigma0b_subst, isRelSigma0b_subst, hP, hN]; rfl

/-- Pair bound `pair(1, b)` for `(bit, witness)` pairs in `Δ^b_1-CR`. -/
def delta1bCRPairBound {ctx : Nat} (b : RelPV1Term ctx) : RelPV1Term ctx :=
  relPairTerm relOneTerm b

/-- `Δ^b_1-CR` bit-witnessing collection conclusion over `delta1bCRBody`. -/
def delta1bCRConclusion {ctx : Nat} (a b : RelPV1Term ctx)
    (φPos φNeg : RelBussForm (ctx + 2)) : RelBussForm ctx :=
  relBBConclusion a (delta1bCRPairBound b) (delta1bCRBody b φPos φNeg)

/-- Monotonicity of fixed-width pairing on `(bit, x)` with `bit ≤ 1` and `x ≤ b`. -/
theorem pairNat_bit_le_pairNat_one (bit x b : Nat) (hbit : bit ≤ 1) (hx : x ≤ b) :
    pairNat bit x ≤ pairNat 1 b := by
  simp only [pairNat]
  have hmax : max bit x ≤ max 1 b := Nat.max_le.mpr ⟨Nat.le_trans hbit (Nat.le_max_left _ _),
    Nat.le_trans hx (Nat.le_max_right _ _)⟩
  have hlen : bitLen (max bit x) ≤ bitLen (max 1 b) := bitLen_mono hmax
  have hpow : 2 ^ bitLen (max bit x) ≤ 2 ^ bitLen (max 1 b) := Nat.pow_le_pow_right (by omega) hlen
  have hmul : (2 ^ bitLen (max bit x) + bit) * 2 ^ bitLen (max bit x) ≤
      (2 ^ bitLen (max 1 b) + 1) * 2 ^ bitLen (max 1 b) :=
    Nat.mul_le_mul (Nat.add_le_add hpow hbit) hpow
  exact Nat.add_le_add hmul hx

/-- Semantic `Δ^b_1-CR` characterization: for any complementary `Σ^b_1` pair `(φPos, φNeg)`, every
witness array `w` satisfying `delta1bCRConclusion` encodes the exact characteristic bit-vector
`i ↦ fst([w]_i) = 1 ↔ ∃x ≤ b, φPos(i, x)`. -/
theorem delta1bCRConclusion_extracts_characteristic_bits (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) (φPos φNeg : RelBussForm (ctx + 2))
    (hDisj : ∀ i ≤ bitLen (evalRelTerm α ρ a),
      ¬ ((∃ x ≤ evalRelTerm α ρ b, RelSat α (consEnv x (consEnv i ρ)) φPos) ∧
         (∃ x ≤ evalRelTerm α ρ b, RelSat α (consEnv x (consEnv i ρ)) φNeg)))
    (hConcl : RelSat α ρ (delta1bCRConclusion a b φPos φNeg)) :
    ∃ w : Nat,
      w ≤ smash (2 * evalRelTerm α ρ a + 1) (pairNat 1 (evalRelTerm α ρ b)) ∧
      ∀ i ≤ bitLen (evalRelTerm α ρ a),
        let entry := seqGetNat (pairNat (pairNat (pairNat 1 (evalRelTerm α ρ b)) (evalRelTerm α ρ a)) w) i
        (fstNat entry = 0 ∨ fstNat entry = 1) ∧
        (fstNat entry = 1 ↔ ∃ x ≤ evalRelTerm α ρ b, RelSat α (consEnv x (consEnv i ρ)) φPos) := by
  rw [delta1bCRConclusion, relSat_relBBConclusion] at hConcl
  rcases hConcl with ⟨w, hwB, hwAll⟩
  have hpairB : evalRelTerm α ρ (delta1bCRPairBound b) = pairNat 1 (evalRelTerm α ρ b) := by
    simp only [delta1bCRPairBound, evalRelTerm_relPair]; rfl
  rw [hpairB] at hwB; refine ⟨w, hwB, fun i hi => ?_⟩
  have hhi := hwAll i hi; rw [hpairB] at hhi; rcases hhi with ⟨_, hbody⟩
  dsimp only [delta1bCRBody, RelSat] at hbody
  set entry := seqGetNat (pairNat (pairNat (pairNat 1 (evalRelTerm α ρ b)) (evalRelTerm α ρ a)) w) i
  have hfst : evalRelTerm α (consEnv entry (consEnv i ρ)) (relFstTerm (.var 0)) = fstNat entry := by
    rw [evalRelTerm_relFst]; rfl
  have hsnd : evalRelTerm α (consEnv entry (consEnv i ρ)) (relSndTerm (.var 0)) = sndNat entry := by
    rw [evalRelTerm_relSnd]; rfl
  have hb2 : evalRelTerm α (consEnv entry (consEnv i ρ)) (weakenRelTerm2 b) = evalRelTerm α ρ b :=
    evalRelTerm_weaken2 α entry i ρ b
  rcases hbody with ⟨hbit1, hwitLe, hPos⟩ | ⟨hbit0, hwitLe, hNeg⟩
  · have hbit1' : fstNat entry = 1 := by simpa only [hfst, evalRelTerm_relOne] using hbit1
    rw [hsnd, hb2] at hwitLe
    have hPos' : RelSat α (consEnv (sndNat entry) (consEnv i ρ)) φPos := by
      have hsub := (relSat_substTwoShift2 α entry i ρ (relSndTerm (.var 0)) (.var 1) φPos).mp hPos
      simpa only [hsnd, show evalRelTerm α (consEnv entry (consEnv i ρ)) (.var 1) = i from rfl] using hsub
    exact ⟨Or.inr hbit1', ⟨fun _ => ⟨sndNat entry, hwitLe, hPos'⟩, fun _ => hbit1'⟩⟩
  · have hbit0' : fstNat entry = 0 := by simpa only [hfst, evalRelTerm_relZero] using hbit0
    rw [hsnd, hb2] at hwitLe
    have hNeg' : RelSat α (consEnv (sndNat entry) (consEnv i ρ)) φNeg := by
      have hsub := (relSat_substTwoShift2 α entry i ρ (relSndTerm (.var 0)) (.var 1) φNeg).mp hNeg
      simpa only [hsnd, show evalRelTerm α (consEnv entry (consEnv i ρ)) (.var 1) = i from rfl] using hsub
    exact ⟨Or.inl hbit0', ⟨fun h1 => absurd h1 (by omega), fun hPosEx =>
      False.elim (hDisj i hi ⟨hPosEx, ⟨sndNat entry, hwitLe, hNeg'⟩⟩)⟩⟩

/-- **Counting-Replacement (`C⁰_2` vs. `Δ^b_1-CR` / `VTC⁰`) Boundary Theorem:**
Assembles: (1) `BB(Σ^b_0(α))` syntactically entails `Δ^b_1-CR` collection in `PV₁(α) + BB(Σ^b_0(α))`;
(2) `PV₁(α) + BB(Σ^b_0(α)) ⊆ S¹₂(α)`; and (3) at the second-order `AC⁰` vs. `TC⁰` boundary,
`VTC⁰` proves running-parity prefix comprehension while `V⁰` cannot. -/
theorem counting_replacement_boundary_summary :
    (∀ {ctx : Nat} (a b : RelPV1Term ctx) (φPos φNeg : RelBussForm (ctx + 2)),
      IsRelSigma0b φPos = true → IsRelSigma0b φNeg = true →
      Nonempty (PV1AlphaBB0Proof ctx
        [relBBPremise a (delta1bCRPairBound b) (delta1bCRBody b φPos φNeg)]
        [delta1bCRConclusion a b φPos φNeg])) ∧
    (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      Nonempty (PV1AlphaBB0Proof ctx Γ Δ) → Nonempty (S12AlphaProof ctx Γ Δ)) ∧
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun a b φPos φNeg hP hN =>
      ⟨.bbAx a (delta1bCRPairBound b) (delta1bCRBody b φPos φNeg)
        (isRelSigma0b_delta1bCRBody b φPos φNeg hP hN)⟩,
   fun ⟨p⟩ => ⟨relPV1BBProof_to_s12Alpha p⟩,
   ⟨⟨vtc0_proves_parity_comprehension⟩, v0_strictly_below_vtc0.2.2.2.1⟩⟩

/-! ## Section 3: Second-Order Bounded Replacement `BB(Σ^B_0)`, `BB(Σ^B_1)`, & `V¹ ⊢ BB(Σ^B_1)` -/

/-- Row projection string definition `W^{[i]}`: extracts the `i`-th row of length `bTerm` from a
flat 2D bit-string `W` of length `aTerm * bTerm`, via `j ∈ W^{[i]} ↔ (i * bTerm + j) ∈ W`. -/
def rowStrDef (W : Nat) (iTerm bTerm : NumTerm) (jVar : Nat) : SigmaB0StrDef where
  lenTerm := bTerm
  bitVar := jVar
  bitForm := .mem (.add (.mul iTerm bTerm) (.var jVar)) W

/-- Identity string definition `idStrDef U t j`: length `t`, bit predicate `j ∈ U`. -/
def idStrDef (U : Nat) (t : NumTerm) (jVar : Nat) : SigmaB0StrDef where
  lenTerm := t
  bitVar := jVar
  bitForm := .mem (.var jVar) U

/-- Semantics of `rowStrDef`: extracts the slice of `w` at offset `i * b` of length `b`. -/
def evalRowWord (w : Word) (i b : Nat) : Word :=
  (List.range b).map fun j => OracleCircuit.lookup w (i * b + j)

/-- `evalRowWord` has exact length `b`. -/
theorem evalRowWord_length (w : Word) (i b : Nat) : (evalRowWord w i b).length = b := by
  simp only [evalRowWord, List.length_map, List.length_range]
private theorem numTerm_eval_congr_local (σ : Nat → Word) (ρ₁ ρ₂ : Nat → Nat) :
    ∀ t : NumTerm, (∀ v ≤ t.maxVar, ρ₁ v = ρ₂ v) → t.eval ρ₁ σ = t.eval ρ₂ σ
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var y, h => h y (Nat.le_refl y)
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.eval, NumTerm.evalLen, NumTerm.maxVar] at h ⊢
      have ha := numTerm_eval_congr_local σ ρ₁ ρ₂ a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))
      have hb := numTerm_eval_congr_local σ ρ₁ ρ₂ b (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))
      dsimp only [NumTerm.eval] at ha hb; rw [ha, hb]
private theorem numTerm_eval_updateStr_unused_local (W : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, t.hasStrVar W = false → t.eval ρ (updateEnv σ W w) = t.eval ρ σ
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar, NumTerm.eval, NumTerm.evalLen] at h ⊢
      have hXW : X ≠ W := by intro heq; subst heq; simp at h
      simp [updateEnv, hXW]
  | .add a b, h => by
      dsimp only [NumTerm.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      have ha := numTerm_eval_updateStr_unused_local W w ρ σ a h.1
      have hb := numTerm_eval_updateStr_unused_local W w ρ σ b h.2
      dsimp only [NumTerm.eval] at ha hb; rw [ha, hb]
  | .mul a b, h => by
      dsimp only [NumTerm.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      have ha := numTerm_eval_updateStr_unused_local W w ρ σ a h.1
      have hb := numTerm_eval_updateStr_unused_local W w ρ σ b h.2
      dsimp only [NumTerm.eval] at ha hb; rw [ha, hb]

/-- Evaluating `rowStrDef` via `SigmaB0StrDef.eval` agrees with `evalRowWord` when `jVar` is fresh. -/
theorem eval_rowStrDef (W : Nat) (iTerm bTerm : NumTerm) (jVar : Nat)
    (hi : iTerm.maxVar < jVar) (hb : bTerm.maxVar < jVar)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (rowStrDef W iTerm bTerm jVar).eval ρ σ =
      evalRowWord (σ W) (iTerm.eval ρ σ) (bTerm.eval ρ σ) := by
  simp only [SigmaB0StrDef.eval, rowStrDef, evalRowWord]; congr 1; funext j
  simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  have hiEq : iTerm.eval (updateEnv ρ jVar j) σ = iTerm.eval ρ σ :=
    numTerm_eval_congr_local σ _ _ iTerm fun v hv => by
      simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hi)]
  have hbEq : bTerm.eval (updateEnv ρ jVar j) σ = bTerm.eval ρ σ :=
    numTerm_eval_congr_local σ _ _ bTerm fun v hv => by
      simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hb)]
  dsimp only [NumTerm.eval] at hiEq hbEq; rw [hiEq, hbEq]

/-- Second-order `BB(Σ^B_0)` collection target formula:
`∃W (|W| = aTerm * bTerm), ∀i < aTerm, φ(i, W^{[i]})`. -/
def bbSOForm (W iVar Y jVar : Nat) (aTerm bTerm : NumTerm) (φ : SigmaB0Form) : SigmaB1Form :=
  .bExStr W (.mul aTerm bTerm) (.bAll iVar aTerm (φ.substStr Y (rowStrDef W (.var iVar) bTerm jVar)))
private theorem updateEnv_shadow_local {α : Type} (f : Nat → α) (k : Nat) (v₁ v₂ : α) :
    updateEnv (updateEnv f k v₁) k v₂ = updateEnv f k v₂ := by
  funext x; simp only [updateEnv]; split_ifs <;> rfl
private theorem updateEnv_comm_local {α : Type} (f : Nat → α) (k₁ k₂ : Nat) (v₁ v₂ : α) (hne : k₁ ≠ k₂) :
    updateEnv (updateEnv f k₂ v₂) k₁ v₁ = updateEnv (updateEnv f k₁ v₁) k₂ v₂ := by
  funext x; simp only [updateEnv]; split_ifs with h1 h2
  · exfalso; exact hne (h1.symm.trans h2)
  · rfl
  · rfl
  · rfl

/-- Exact standard two-sorted semantics of `bbSOForm`. -/
theorem satSigmaB1_bbSOForm (W iVar Y jVar : Nat) (aTerm bTerm : NumTerm) (φ : SigmaB0Form)
    (hWa : aTerm.hasStrVar W = false) (hWb : bTerm.hasStrVar W = false)
    (hWφ : W = Y ∨ φ.hasStrVar W = false)
    (hij : iVar < jVar) (hbj : bTerm.maxVar < jVar) (hib : bTerm.maxVar < iVar)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1 ρ σ (bbSOForm W iVar Y jVar aTerm bTerm φ) ↔
      ∃ w : Word, w.length = aTerm.eval ρ σ * bTerm.eval ρ σ ∧
        ∀ i < aTerm.eval ρ σ,
          satSigmaB0 (updateEnv ρ iVar i)
            (updateEnv σ Y (evalRowWord w i (bTerm.eval ρ σ))) φ = true := by
  simp only [bbSOForm, satSigmaB1]
  have hmul : (NumTerm.mul aTerm bTerm).eval ρ σ = aTerm.eval ρ σ * bTerm.eval ρ σ := rfl
  rw [hmul]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  have haW : aTerm.eval ρ (updateEnv σ W w) = aTerm.eval ρ σ :=
    numTerm_eval_updateStr_unused_local W w ρ σ aTerm hWa
  simp only [satSigmaB0]; change (List.range (aTerm.eval ρ (updateEnv σ W w))).all _ = true ↔ _
  rw [haW, List.all_eq_true]
  refine forall_congr' fun i => ?_
  rw [List.mem_range]
  refine imp_congr_right fun _ => ?_
  rw [satSigmaB0_substStr]
  have hrow : (rowStrDef W (.var iVar) bTerm jVar).eval (updateEnv ρ iVar i) (updateEnv σ W w) =
      evalRowWord w i (bTerm.eval ρ σ) := by
    rw [eval_rowStrDef W (.var iVar) bTerm jVar hij hbj]
    have hiEv : (NumTerm.var iVar).eval (updateEnv ρ iVar i) (updateEnv σ W w) = i := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    have hb1 : bTerm.eval (updateEnv ρ iVar i) (updateEnv σ W w) = bTerm.eval ρ (updateEnv σ W w) :=
      numTerm_eval_congr_local (updateEnv σ W w) _ _ bTerm fun v hv => by
        simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hib)]
    rw [hiEv, hb1, numTerm_eval_updateStr_unused_local W w ρ σ bTerm hWb, updateEnv_same]
  rw [hrow]
  rcases hWφ with rfl | hWφ'
  · rw [updateEnv_shadow_local]
  · by_cases hWY : W = Y
    · subst hWY; rw [updateEnv_shadow_local]
    · rw [updateEnv_comm_local σ Y W _ _ (Ne.symm hWY),
        satSigmaB0_updateStr_unused W w _ φ _ hWφ']

/-- Freshness hypotheses for a second-order `BB(Σ^B_0)` instance over context `(L, Γ, Δ)`. -/
structure SOBB0SideCond (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (W iVar Y jVar : Nat) (aTerm bTerm : NumTerm) (φ : SigmaB0Form) : Prop where
  hi_L : ∀ p ∈ L, p.2.maxVar < iVar
  hi_Γ : ∀ γ ∈ Γ, γ.maxVar < iVar
  hi_Δ : ∀ δ ∈ Δ, sigmaB1MaxNumVar δ < iVar
  hi_a : aTerm.maxVar < iVar
  hi_b : bTerm.maxVar < iVar
  hj : max iVar (max aTerm.maxVar (max bTerm.maxVar φ.maxVar)) < jVar
  hW_L : ∀ p ∈ L, p.1 ≠ W ∧ p.2.hasStrVar W = false
  hW_ab : aTerm.hasStrVar W = false ∧ bTerm.hasStrVar W = false
  hW_ΓΔ : (∀ γ ∈ Γ, γ.hasStrVar W = false) ∧ (∀ δ ∈ Δ, δ.hasStrVar W = false)
  hW_Yφ : W ≠ Y ∧ φ.hasStrVar W = false
  hY_ab : aTerm.hasStrVar Y = false ∧ bTerm.hasStrVar Y = false
private def freshStrAbove (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (W Y : Nat) (aTerm bTerm : NumTerm) (φ : SigmaB0Form) : Nat :=
  let mΔ := Δ.foldr (fun δ acc => max (sigmaB1MaxStrVar δ) acc) 0
  max (max (max (lenCtxMaxStrVar L) (listMaxStrVar Γ)) (max mΔ (max W Y)))
    (max (max (numTermMaxStrVar aTerm) (numTermMaxStrVar bTerm)) (sigmaB0MaxStrVar φ)) + 1
private theorem foldr_max_le_local {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : α), a ∈ l → f a ≤ l.foldr (fun q acc => max (f q) acc) 0
  | [], _, h => absurd h List.not_mem_nil
  | _ :: l, a, h => by
      dsimp only [List.foldr]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (foldr_max_le_local f l a h') (Nat.le_max_right _ _)
private theorem sigmaB1_hasStrVar_of_gt_local {δ : SigmaB1Form} {Z : Nat}
    (h : sigmaB1MaxStrVar δ < Z) : δ.hasStrVar Z = false := by
  cases δ with
  | s0 φ => exact sigmaB0_hasStrVar_of_gt φ h
  | bExStr Y t φ =>
      dsimp only [sigmaB1MaxStrVar, SigmaB1Form.hasStrVar] at h ⊢
      have ht : numTermMaxStrVar t < Z := by omega
      have hφ : sigmaB0MaxStrVar φ < Z := by omega
      have hYZ : Y ≠ Z := by omega
      simp [hYZ, numTerm_hasStrVar_of_gt t ht, sigmaB0_hasStrVar_of_gt φ hφ]
private theorem sigmaB0RenameStr_numTerm_unused (W Z : Nat) :
    ∀ t : NumTerm, t.hasStrVar W = false → numTermRenameStr W Z t = t
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar, numTermRenameStr] at h ⊢
      have hne : X ≠ W := by intro heq; subst heq; simp at h
      simp [hne]
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.hasStrVar, numTermRenameStr] at h ⊢; simp only [Bool.or_eq_false_iff] at h
      rw [sigmaB0RenameStr_numTerm_unused W Z a h.1, sigmaB0RenameStr_numTerm_unused W Z b h.2]
private theorem sigmaB0RenameStr_substNumRaw_comm (W Z x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form,
      sigmaB0RenameStr W Z (φ.substNumRaw x s) =
        (sigmaB0RenameStr W Z φ).substNumRaw x (numTermRenameStr W Z s) := by
  have hNum : ∀ t : NumTerm,
      numTermRenameStr W Z (t.substNum x s) =
        (numTermRenameStr W Z t).substNum x (numTermRenameStr W Z s) := by
    intro t; induction t with
    | zero | one | len _ => rfl
    | var _ => dsimp only [NumTerm.substNum, numTermRenameStr]; split_ifs <;> rfl
    | add _ _ iha ihb | mul _ _ iha ihb => dsimp only [NumTerm.substNum, numTermRenameStr]; rw [iha, ihb]
  intro φ; induction φ with
  | const _ => rfl
  | eq _ _ | le _ _ | lt _ _ => dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]; rw [hNum, hNum]
  | mem _ _ => dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]; split_ifs <;> simp [hNum]
  | neg _ ih => dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]; rw [ih]
  | and _ _ iha ihb | or _ _ iha ihb => dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]; rw [iha, ihb]
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]; rw [hNum]; split_ifs <;> simp [ih]
private theorem sigmaB0RenameStr_freshen_comm (W Z : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      ((sigmaB0RenameStr W Z φ).freshen ren next).1 =
        sigmaB0RenameStr W Z (φ.freshen ren next).1 ∧
      ((sigmaB0RenameStr W Z φ).freshen ren next).2 = (φ.freshen ren next).2 := by
  have hNum : ∀ t : NumTerm, ∀ ren : Nat → Nat,
      (numTermRenameStr W Z t).mapVar ren = numTermRenameStr W Z (t.mapVar ren) := by
    intro t ren; induction t with
    | zero | one | var _ | len _ => rfl
    | add _ _ iha ihb | mul _ _ iha ihb => dsimp only [numTermRenameStr, NumTerm.mapVar]; rw [iha, ihb]
  intro φ; induction φ with
  | const _ => intro _ _; exact ⟨rfl, rfl⟩
  | eq _ _ | le _ _ | lt _ _ =>
      intro ren next; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; rw [hNum, hNum]; exact ⟨rfl, rfl⟩
  | mem _ _ => intro ren next; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; split_ifs <;> simp [hNum]
  | neg _ ih =>
      intro ren next; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rcases ih ren next with ⟨h1, h2⟩; exact ⟨congrArg SigmaB0Form.neg h1, h2⟩
  | and a _ iha ihb | or a _ iha ihb =>
      intro ren next; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rcases iha ren next with ⟨h1, h2⟩
      rw [h2]; rcases ihb ren (a.freshen ren next).2 with ⟨h3, h4⟩; exact ⟨by rw [h1, h3], h4⟩
  | bAll y _ _ ih | bEx y _ _ ih =>
      intro ren next; dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [hNum]; rcases ih (updateEnv ren y next) (next + 1) with ⟨h1, h2⟩; exact ⟨by rw [h1], h2⟩
private theorem sigmaB0RenameStr_maxVar (W Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr W Z φ).maxVar = φ.maxVar := by
  have hNum : ∀ t : NumTerm, (numTermRenameStr W Z t).maxVar = t.maxVar := by
    intro t; induction t with
    | zero | one | var _ | len _ => rfl
    | add _ _ iha ihb | mul _ _ iha ihb => dsimp only [numTermRenameStr, NumTerm.maxVar]; rw [iha, ihb]
  intro φ; induction φ with
  | const _ => rfl
  | eq _ _ | le _ _ | lt _ _ => dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [hNum, hNum]
  | mem t _ => dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; exact hNum t
  | neg _ ih => exact ih
  | and _ _ iha ihb | or _ _ iha ihb => dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [iha, ihb]
  | bAll _ _ _ ih | bEx _ _ _ ih => dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [hNum, ih]
private theorem sigmaB0RenameStr_substNum_comm (W Z x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    sigmaB0RenameStr W Z (φ.substNum x s) =
      (sigmaB0RenameStr W Z φ).substNum x (numTermRenameStr W Z s) := by
  have hNumMax : (numTermRenameStr W Z s).maxVar = s.maxVar := by
    induction s with
    | zero | one | var _ | len _ => rfl
    | add _ _ iha ihb | mul _ _ iha ihb => dsimp only [numTermRenameStr, NumTerm.maxVar]; rw [iha, ihb]
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0RenameStr_substNumRaw_comm, ← (sigmaB0RenameStr_freshen_comm W Z φ id _).1,
    sigmaB0RenameStr_maxVar, hNumMax]
private theorem sigmaB0RenameStr_substStr_row (W Z Y jVar : Nat) (iTerm bTerm : NumTerm)
    (φ : SigmaB0Form) (hWφ : φ.hasStrVar W = false)
    (hWi : iTerm.hasStrVar W = false) (hWb : bTerm.hasStrVar W = false) :
    sigmaB0RenameStr W Z (φ.substStr Y (rowStrDef W iTerm bTerm jVar)) =
      φ.substStr Y (rowStrDef Z iTerm bTerm jVar) := by
  have hNumSub : ∀ t : NumTerm, t.hasStrVar W = false →
      numTermRenameStr W Z (t.substStrLen Y bTerm) = t.substStrLen Y bTerm := by
    intro t ht; induction t with
    | zero | one | var _ => rfl
    | len X =>
        dsimp only [NumTerm.substStrLen]
        by_cases hXY : X = Y
        · subst hXY; simp only [ite_true]; exact sigmaB0RenameStr_numTerm_unused W Z bTerm hWb
        · simp only [hXY, ite_false]
          dsimp only [NumTerm.hasStrVar] at ht
          have hXW : X ≠ W := by intro h; subst h; simp at ht
          simp [numTermRenameStr, hXW]
    | add a b iha ihb | mul a b iha ihb =>
        dsimp only [NumTerm.hasStrVar] at ht; simp only [Bool.or_eq_false_iff] at ht
        dsimp only [NumTerm.substStrLen, numTermRenameStr]; rw [iha ht.1, ihb ht.2]
  have hRaw : ∀ ψ : SigmaB0Form, ψ.hasStrVar W = false →
      sigmaB0RenameStr W Z (ψ.substStrRaw Y (rowStrDef W iTerm bTerm jVar)) =
        ψ.substStrRaw Y (rowStrDef Z iTerm bTerm jVar) := by
    intro ψ; induction ψ with
    | const _ => intro _; rfl
    | eq a b | le a b | lt a b =>
        intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
        dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr, rowStrDef]; rw [hNumSub a h.1, hNumSub b h.2]
    | mem t X =>
        intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
        have hXW : X ≠ W := by intro heq; subst heq; simp at h
        dsimp only [SigmaB0Form.substStrRaw, rowStrDef]
        by_cases hXY : X = Y
        · subst hXY
          simp only [ite_true, sigmaB0RenameStr, sigmaB0RenameStr_substNum_comm,
            hNumSub t h.1, sigmaB0RenameStr_numTerm_unused W Z bTerm hWb,
            sigmaB0RenameStr_numTerm_unused W Z iTerm hWi, numTermRenameStr]
        · simp only [hXY, ite_false, sigmaB0RenameStr, hXW, hNumSub t h.1]
    | neg _ ih => intro h; dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]; rw [ih h]
    | and a b iha ihb | or a b iha ihb =>
        intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
        dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]; rw [iha h.1, ihb h.2]
    | bAll _ b _ ih | bEx _ b _ ih =>
        intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
        dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
        rw [show (rowStrDef W iTerm bTerm jVar).lenTerm = bTerm from rfl,
          show (rowStrDef Z iTerm bTerm jVar).lenTerm = bTerm from rfl, hNumSub b h.1, ih h.2]
  dsimp only [SigmaB0Form.substStr]
  have hmax : (rowStrDef W iTerm bTerm jVar).maxVar = (rowStrDef Z iTerm bTerm jVar).maxVar := rfl
  rw [hmax]; exact hRaw _ (by rw [sigmaB0_hasStrVar_freshen]; exact hWφ)
private theorem numTerm_mapVar_id : ∀ t : NumTerm, t.mapVar id = t
  | .zero | .one | .var _ | .len _ => rfl
  | .add a b | .mul a b => by dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]
private def v0Use {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form} (h : φ ∈ Γ)
    (p : V0ExtProof [φ] [ψ]) : V0ExtProof Γ [ψ] :=
  .struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact h) (fun _ hm => hm) p
private def v0Use0 {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form} (p : V0ExtProof [φ] [ψ]) :
    V0ExtProof (φ :: Γ) [ψ] := v0Use List.mem_cons_self p
private def v0Weak1 {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form} (p : V0ExtProof Γ [ψ]) :
    V0ExtProof (φ :: Γ) [ψ] :=
  .struct (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) p
private def v0Ax {Γ : List SigmaB0Form} {φ : SigmaB0Form} (h : φ ∈ Γ) : V0ExtProof Γ [φ] :=
  v0Use h (.ax φ)
private theorem evalSub_congr_maxVar (t : NumTerm) (sub₁ sub₂ : Nat → NumTerm)
    (h : ∀ v ≤ t.maxVar, ∀ ρ L : Nat → Nat, (sub₁ v).evalLen ρ L = (sub₂ v).evalLen ρ L)
    (ρ L : Nat → Nat) : evalSub sub₁ ρ L t = evalSub sub₂ ρ L t := by
  induction t with
  | zero | one | len _ => rfl
  | var y => exact h y (Nat.le_refl y) ρ L
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at h; dsimp only [evalSub, NumTerm.evalLen]
      have ha := iha (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))
      have hb := ihb (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))
      dsimp only [evalSub] at ha hb; rw [ha, hb]
private theorem numTerm_evalSub_mapVar (t : NumTerm) (ren : Nat → Nat) (sub : Nat → NumTerm)
    (ρ L : Nat → Nat) : evalSub sub ρ L (t.mapVar ren) = evalSub (sub ∘ ren) ρ L t := by
  induction t with
  | zero | one | var _ | len _ => rfl
  | add _ _ iha ihb | mul _ _ iha ihb =>
      dsimp only [NumTerm.mapVar, evalSub, NumTerm.evalLen] at iha ihb ⊢; rw [iha, ihb]
private theorem sigmaB0_freshen_ge (r : Nat → Nat) : ∀ (φ : SigmaB0Form) (n : Nat), n ≤ (φ.freshen r n).2
  | .const _, _ | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ => Nat.le_refl _
  | .neg a, n => sigmaB0_freshen_ge r a n
  | .and a b, n | .or a b, n => Nat.le_trans (sigmaB0_freshen_ge r a n) (sigmaB0_freshen_ge r b (a.freshen r n).2)
  | .bAll y _ bd, n | .bEx y _ bd, n =>
      Nat.le_trans (Nat.le_succ n) (sigmaB0_freshen_ge (updateEnv r y n) bd (n + 1))
private theorem numTerm_substStrLen_eq_renameStr (Y U : Nat) :
    ∀ t : NumTerm, t.substStrLen Y (.len U) = numTermRenameStr Y U t
  | .zero | .one | .var _ => rfl
  | .len _ => by dsimp only [NumTerm.substStrLen, numTermRenameStr]; split_ifs <;> rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      rw [numTerm_substStrLen_eq_renameStr Y U a, numTerm_substStrLen_eq_renameStr Y U b]
private def v0AndL {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (p : V0ExtProof (a :: b :: Γ) Δ) : V0ExtProof (.and a b :: Γ) Δ :=
  v0Cut1 a (.struct (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h) (.andL₁ a b (.ax a)))
    (v0Cut1 b (.struct
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => h) (.andL₂ a b (.ax b)))
      (.struct (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h1; · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.mp h1 with rfl | h2; · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)))
        (fun _ h => h) p))
private theorem sameArithShapeEnv_freshen_pair :
    ∀ (φ : SigmaB0Form) (ren₁ ren₂ : Nat → Nat) (next₁ next₂ : Nat) (sub₁ sub₂ : Nat → NumTerm),
      (∀ v ≤ φ.maxVar, ren₁ v < next₁ ∧ ren₂ v < next₂ ∧
        ∀ ρ L : Nat → Nat, (sub₁ (ren₁ v)).evalLen ρ L = (sub₂ (ren₂ v)).evalLen ρ L) →
      SameArithShapeEnv [] sub₁ sub₂ (φ.freshen ren₁ next₁).1 (φ.freshen ren₂ next₂).1 := by
  have hT : ∀ (t : NumTerm) (ren₁ ren₂ : Nat → Nat) (sub₁ sub₂ : Nat → NumTerm),
      (∀ v ≤ t.maxVar, ∀ ρ L : Nat → Nat, (sub₁ (ren₁ v)).evalLen ρ L = (sub₂ (ren₂ v)).evalLen ρ L) →
      ∀ ρ L : Nat → Nat, evalSub sub₁ ρ L (t.mapVar ren₁) = evalSub sub₂ ρ L (t.mapVar ren₂) := by
    intro t ren₁ ren₂ sub₁ sub₂ h ρ L; rw [numTerm_evalSub_mapVar, numTerm_evalSub_mapVar]
    exact evalSub_congr_maxVar t (sub₁ ∘ ren₁) (sub₂ ∘ ren₂) h ρ L
  intro φ; induction φ with
  | const _ => intro _ _ _ _ _ _ _; trivial
  | eq a b | le a b | lt a b =>
      intro ren₁ ren₂ next₁ next₂ sub₁ sub₂ h
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]; intro ρ L _
      rw [hT a ren₁ ren₂ sub₁ sub₂ (fun v hv => (h v (Nat.le_trans hv (Nat.le_max_left _ _))).2.2) ρ L,
        hT b ren₁ ren₂ sub₁ sub₂ (fun v hv => (h v (Nat.le_trans hv (Nat.le_max_right _ _))).2.2) ρ L]
  | mem t _ =>
      intro ren₁ ren₂ next₁ next₂ sub₁ sub₂ h
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      exact ⟨rfl, fun ρ L _ => hT t ren₁ ren₂ sub₁ sub₂ (fun v hv => (h v hv).2.2) ρ L⟩
  | neg _ ih => intro ren₁ ren₂ next₁ next₂ sub₁ sub₂ h; exact ih ren₁ ren₂ next₁ next₂ sub₁ sub₂ h
  | and a _ iha ihb | or a _ iha ihb =>
      intro ren₁ ren₂ next₁ next₂ sub₁ sub₂ h
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      refine ⟨iha ren₁ ren₂ next₁ next₂ sub₁ sub₂
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ihb ren₁ ren₂ (a.freshen ren₁ next₁).2 (a.freshen ren₂ next₂).2 sub₁ sub₂ (fun v hv => ?_)⟩
      have hv' := h v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hv'.1 (sigmaB0_freshen_ge ren₁ a next₁),
        Nat.lt_of_lt_of_le hv'.2.1 (sigmaB0_freshen_ge ren₂ a next₂), hv'.2.2⟩
  | bAll y b _ ih | bEx y b _ ih =>
      intro ren₁ ren₂ next₁ next₂ sub₁ sub₂ h
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      refine ⟨fun ρ L _ => hT b ren₁ ren₂ sub₁ sub₂ (fun v hv => (h v (by omega)).2.2) ρ L, fun u => ?_⟩
      refine ih (updateEnv ren₁ y next₁) (updateEnv ren₂ y next₂) (next₁ + 1) (next₂ + 1)
        (updateEnv sub₁ next₁ u) (updateEnv sub₂ next₂ u) fun v hv => ?_
      by_cases hvy : v = y
      · subst hvy; exact ⟨by simp [updateEnv], by simp [updateEnv], fun _ _ => by simp [updateEnv]⟩
      · have hv' := h v (by omega)
        simp only [updateEnv, hvy, ite_false]; exact ⟨by omega, by omega, fun ρ L => by
          simp only [Nat.ne_of_lt hv'.1, Nat.ne_of_lt hv'.2.1, ite_false]; exact hv'.2.2 ρ L⟩
private theorem sameArithShapeEnv_substStrRaw_id_freshen (Y U jVar : Nat) :
    ∀ (φ : SigmaB0Form) (r₁ r₂ : Nat → Nat) (n₁ n₂ : Nat) (sub₁ sub₂ : Nat → NumTerm),
      (∀ v ≤ φ.maxVar, r₁ v < n₁ ∧ r₂ v < n₂ ∧
        ∀ ρ L : Nat → Nat, (sub₁ (r₁ v)).evalLen ρ L = (sub₂ (r₂ v)).evalLen ρ L) →
      SameArithShapeEnv [] sub₁ sub₂
        ((φ.freshen r₁ n₁).1.substStrRaw Y (idStrDef U (.len U) jVar))
        ((φ.freshen r₂ n₂).1.substStrRaw Y (idStrDef U (.len U) jVar)) := by
  have hT : ∀ (s : NumTerm) (r₁ r₂ : Nat → Nat) (sub₁ sub₂ : Nat → NumTerm),
      (∀ v ≤ s.maxVar, ∀ ρ L : Nat → Nat, (sub₁ (r₁ v)).evalLen ρ L = (sub₂ (r₂ v)).evalLen ρ L) →
      ∀ ρ L : Nat → Nat, evalSub sub₁ ρ L ((s.mapVar r₁).substStrLen Y (.len U)) =
        evalSub sub₂ ρ L ((s.mapVar r₂).substStrLen Y (.len U)) := by
    intro s r₁ r₂ sub₁ sub₂ h ρ L; induction s with
    | zero | one => rfl
    | var v => exact h v (Nat.le_refl v) ρ L
    | len X => dsimp only [NumTerm.mapVar, NumTerm.substStrLen]; split_ifs <;> rfl
    | add a b iha ihb | mul a b iha ihb =>
        dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.mapVar, NumTerm.substStrLen, evalSub, NumTerm.evalLen]
        have ha := iha (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))
        have hb := ihb (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))
        dsimp only [evalSub] at ha hb; rw [ha, hb]
  intro φ; induction φ with
  | const _ => intro _ _ _ _ _ _ _; trivial
  | eq a b | le a b | lt a b =>
      intro r₁ r₂ _ _ sub₁ sub₂ h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, idStrDef, SameArithShapeEnv]; intro ρ L _
      rw [hT a r₁ r₂ sub₁ sub₂ (fun v hv => (h v (Nat.le_trans hv (Nat.le_max_left _ _))).2.2) ρ L,
        hT b r₁ r₂ sub₁ sub₂ (fun v hv => (h v (Nat.le_trans hv (Nat.le_max_right _ _))).2.2) ρ L]
  | mem s X =>
      intro r₁ r₂ _ _ sub₁ sub₂ h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, idStrDef]
      by_cases hXY : X = Y
      · subst hXY
        have hSub : ∀ t : NumTerm, (SigmaB0Form.mem (.var jVar) U).substNum jVar t = .mem t U := fun t => by
          simp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
            NumTerm.mapVar, NumTerm.substNum, id, ite_true]
        simp only [ite_true, hSub]; dsimp only [SameArithShapeEnv]; exact ⟨fun ρ L _ => by
            rw [hT s r₁ r₂ sub₁ sub₂ (fun v hv => (h v hv).2.2) ρ L]; simp only [evalSub, NumTerm.evalLen],
          ⟨rfl, fun ρ L _ => hT s r₁ r₂ sub₁ sub₂ (fun v hv => (h v hv).2.2) ρ L⟩⟩
      · simp only [hXY, ite_false]; dsimp only [SameArithShapeEnv]
        exact ⟨rfl, fun ρ L _ => hT s r₁ r₂ sub₁ sub₂ (fun v hv => (h v hv).2.2) ρ L⟩
  | neg _ ih => intro r₁ r₂ n₁ n₂ sub₁ sub₂ h; exact ih r₁ r₂ n₁ n₂ sub₁ sub₂ h
  | and a _ iha ihb | or a _ iha ihb =>
      intro r₁ r₂ n₁ n₂ sub₁ sub₂ h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, SameArithShapeEnv]
      refine ⟨iha r₁ r₂ n₁ n₂ sub₁ sub₂ (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ihb r₁ r₂ (a.freshen r₁ n₁).2 (a.freshen r₂ n₂).2 sub₁ sub₂ (fun v hv => ?_)⟩
      have hv' := h v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hv'.1 (sigmaB0_freshen_ge r₁ a n₁),
        Nat.lt_of_lt_of_le hv'.2.1 (sigmaB0_freshen_ge r₂ a n₂), hv'.2.2⟩
  | bAll y b _ ih | bEx y b _ ih =>
      intro r₁ r₂ n₁ n₂ sub₁ sub₂ h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, idStrDef, SameArithShapeEnv]
      refine ⟨fun ρ L _ => hT b r₁ r₂ sub₁ sub₂ (fun v hv => (h v (by omega)).2.2) ρ L, fun u => ?_⟩
      refine ih (updateEnv r₁ y n₁) (updateEnv r₂ y n₂) (n₁ + 1) (n₂ + 1)
        (updateEnv sub₁ n₁ u) (updateEnv sub₂ n₂ u) fun v hv => ?_
      by_cases hvy : v = y
      · subst hvy; exact ⟨by simp [updateEnv], by simp [updateEnv], fun _ _ => by simp [updateEnv]⟩
      · have hv' := h v (by omega)
        simp only [updateEnv, hvy, ite_false]; exact ⟨by omega, by omega, fun ρ L => by
          simp only [Nat.ne_of_lt hv'.1, Nat.ne_of_lt hv'.2.1, ite_false]; exact hv'.2.2 ρ L⟩
private def v0Ext_substStr_idLen_bind (Y U jVar y n z : Nat) (bd : SigmaB0Form)
    (r : Nat → Nat) (hr : ∀ v ≤ bd.maxVar, v ≠ y → r v < n)
    (hbd : V0ExtProof [(bd.freshen (updateEnv r y z) (max (n + 1) (z + 1))).1.substStrRaw Y (idStrDef U (.len U) jVar)]
        [sigmaB0RenameStr Y U (bd.freshen (updateEnv r y z) (max (n + 1) (z + 1))).1] ×
      V0ExtProof [sigmaB0RenameStr Y U (bd.freshen (updateEnv r y z) (max (n + 1) (z + 1))).1]
        [(bd.freshen (updateEnv r y z) (max (n + 1) (z + 1))).1.substStrRaw Y (idStrDef U (.len U) jVar)]) :
    let l := (bd.freshen (updateEnv r y n) (n + 1)).1.substStrRaw Y (idStrDef U (.len U) jVar)
    let r' := sigmaB0RenameStr Y U (bd.freshen (updateEnv r y n) (n + 1)).1
    V0ExtProof [l.substNum n (.var z)] [r'.substNum n (.var z)] ×
    V0ExtProof [r'.substNum n (.var z)] [l.substNum n (.var z)] := by
  let n' := max (n + 1) (z + 1)
  have hMap : ∀ v ≤ bd.maxVar, updateEnv r y n v < n + 1 ∧ updateEnv r y z v < n' ∧
      ∀ ρ L : Nat → Nat, (updateEnv NumTerm.var n (.var z) (updateEnv r y n v)).evalLen ρ L =
        (NumTerm.var (updateEnv r y z v)).evalLen ρ L := fun v hv => by
    by_cases hvy : v = y
    · subst hvy; simp only [updateEnv_same]
      exact ⟨by omega, by dsimp only [n']; omega, fun _ _ => by simp⟩
    · have hvn := hr v hv hvy; simp only [updateEnv, hvy, ite_false]
      exact ⟨by omega, by dsimp only [n']; omega, fun _ _ => by simp [Nat.ne_of_lt hvn]⟩
  have hShL := v0SubstShape n (.var z) _ _
    (sameArithShapeEnv_substStrRaw_id_freshen Y U jVar bd (updateEnv r y n)
      (updateEnv r y z) (n + 1) n' (updateEnv NumTerm.var n (.var z)) NumTerm.var hMap)
  have hShR : V0ExtProof [(sigmaB0RenameStr Y U (bd.freshen (updateEnv r y n) (n + 1)).1).substNum n (.var z)]
      [sigmaB0RenameStr Y U (bd.freshen (updateEnv r y z) n').1] ×
      V0ExtProof [sigmaB0RenameStr Y U (bd.freshen (updateEnv r y z) n').1]
      [(sigmaB0RenameStr Y U (bd.freshen (updateEnv r y n) (n + 1)).1).substNum n (.var z)] := by
    rw [← (sigmaB0RenameStr_freshen_comm Y U bd (updateEnv r y n) (n + 1)).1,
      ← (sigmaB0RenameStr_freshen_comm Y U bd (updateEnv r y z) n').1]
    exact v0SubstShape n (.var z) _ _
      (sameArithShapeEnv_freshen_pair (sigmaB0RenameStr Y U bd) (updateEnv r y n)
        (updateEnv r y z) (n + 1) n' (updateEnv NumTerm.var n (.var z)) NumTerm.var
        fun v hv => hMap v (by rwa [sigmaB0RenameStr_maxVar] at hv))
  exact (v0Cut1 _ (v0Cut1 _ hShL.1 (v0Use0 hbd.1)) (v0Use0 hShR.2),
    v0Cut1 _ (v0Cut1 _ hShR.1 (v0Use0 hbd.2)) (v0Use0 hShL.2))
private def v0Ext_substStr_idLen_raw (Y U jVar : Nat) :
    ∀ (ψ : SigmaB0Form) (r : Nat → Nat) (n : Nat),
      (∀ v ≤ ψ.maxVar, r v < n) →
      V0ExtProof [(ψ.freshen r n).1.substStrRaw Y (idStrDef U (.len U) jVar)]
        [sigmaB0RenameStr Y U (ψ.freshen r n).1] ×
      V0ExtProof [sigmaB0RenameStr Y U (ψ.freshen r n).1]
        [(ψ.freshen r n).1.substStrRaw Y (idStrDef U (.len U) jVar)]
  | .const b, _, _, _ => (.ax (.const b), .ax (.const b))
  | .eq _ _, _, _, _ | .le _ _, _, _, _ | .lt _ _, _, _, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, sigmaB0RenameStr, idStrDef]
      rw [numTerm_substStrLen_eq_renameStr, numTerm_substStrLen_eq_renameStr]; exact (.ax _, .ax _)
  | .mem t X, r, _, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, sigmaB0RenameStr, idStrDef]
      by_cases hXY : X = Y
      · subst hXY; simp only [ite_true, numTerm_substStrLen_eq_renameStr]
        have hSub : (SigmaB0Form.mem (.var jVar) U).substNum jVar (numTermRenameStr X U (t.mapVar r)) =
            .mem (numTermRenameStr X U (t.mapVar r)) U := by
          simp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
            NumTerm.mapVar, NumTerm.substNum, id, ite_true]
        rw [hSub]; exact (.andL₂ _ _ (.ax _), .andR _ _ (.basicMemLtLen _ U) (.ax _))
      · simp only [hXY, ite_false, numTerm_substStrLen_eq_renameStr]; exact (.ax _, .ax _)
  | .neg a, r, n, hr =>
      let h := v0Ext_substStr_idLen_raw Y U jVar a r n hr
      (.negR _ (.struct (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1; · exact List.mem_cons_of_mem _ List.mem_cons_self
          rcases List.mem_singleton.mp h1 with rfl; exact List.mem_cons_self) (fun _ hm => hm) (.negL _ h.2)),
       .negR _ (.struct (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | h1; · exact List.mem_cons_of_mem _ List.mem_cons_self
          rcases List.mem_singleton.mp h1 with rfl; exact List.mem_cons_self) (fun _ hm => hm) (.negL _ h.1)))
  | .and a b, r, n, hr =>
      let ha := v0Ext_substStr_idLen_raw Y U jVar a r n (fun v hv => hr v (by dsimp only [SigmaB0Form.maxVar]; omega))
      let hb := v0Ext_substStr_idLen_raw Y U jVar b r (a.freshen r n).2
        (fun v hv => Nat.lt_of_lt_of_le (hr v (by dsimp only [SigmaB0Form.maxVar]; omega)) (sigmaB0_freshen_ge r a n))
      (v0AndL _ _ (.andR _ _ (v0Use0 ha.1) (v0Use (List.mem_cons_of_mem _ List.mem_cons_self) hb.1)),
       v0AndL _ _ (.andR _ _ (v0Use0 ha.2) (v0Use (List.mem_cons_of_mem _ List.mem_cons_self) hb.2)))
  | .or a b, r, n, hr =>
      let ha := v0Ext_substStr_idLen_raw Y U jVar a r n (fun v hv => hr v (by dsimp only [SigmaB0Form.maxVar]; omega))
      let hb := v0Ext_substStr_idLen_raw Y U jVar b r (a.freshen r n).2
        (fun v hv => Nat.lt_of_lt_of_le (hr v (by dsimp only [SigmaB0Form.maxVar]; omega)) (sigmaB0_freshen_ge r a n))
      (.orL _ _ (.orR₁ _ _ ha.1) (.orR₂ _ _ hb.1), .orL _ _ (.orR₁ _ _ ha.2) (.orR₂ _ _ hb.2))
  | .bAll y b bd, r, n, hr => by
      dsimp only [SigmaB0Form.maxVar] at hr
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [show (idStrDef U (.len U) jVar).lenTerm = .len U from rfl, numTerm_substStrLen_eq_renameStr]
      let b' := numTermRenameStr Y U (b.mapVar r)
      let l := (bd.freshen (updateEnv r y n) (n + 1)).1.substStrRaw Y (idStrDef U (.len U) jVar)
      let r' := sigmaB0RenameStr Y U (bd.freshen (updateEnv r y n) (n + 1)).1
      let z := max b'.maxVar (max l.maxVar (max r'.maxVar n)) + 1
      have hbd := v0Ext_substStr_idLen_raw Y U jVar bd (updateEnv r y z) (max (n + 1) (z + 1)) fun v hv => by
        by_cases hvy : v = y
        · subst hvy; simp only [updateEnv_same]; omega
        · simp only [updateEnv, hvy, ite_false]; have := hr v (by omega); omega
      have hB := v0Ext_substStr_idLen_bind Y U jVar y n z bd r (fun v hv _ => hr v (by omega)) hbd
      exact (.bAllR (Γ := [.bAll n b' l]) (Δ := []) n z b' r'
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
           (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp only [SigmaB0Form.maxVar, z]; omega),
           (fun _ h => by cases h)⟩ (.bAllL n b' (.var z) l (v0Use0 hB.1)),
        .bAllR (Γ := [.bAll n b' r']) (Δ := []) n z b' l
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
           (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp only [SigmaB0Form.maxVar, z]; omega),
           (fun _ h => by cases h)⟩ (.bAllL n b' (.var z) r' (v0Use0 hB.2)))
  | .bEx y b bd, r, n, hr => by
      dsimp only [SigmaB0Form.maxVar] at hr
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [show (idStrDef U (.len U) jVar).lenTerm = .len U from rfl, numTerm_substStrLen_eq_renameStr]
      let b' := numTermRenameStr Y U (b.mapVar r)
      let l := (bd.freshen (updateEnv r y n) (n + 1)).1.substStrRaw Y (idStrDef U (.len U) jVar)
      let r' := sigmaB0RenameStr Y U (bd.freshen (updateEnv r y n) (n + 1)).1
      let z := max b'.maxVar (max l.maxVar (max r'.maxVar n)) + 1
      have hbd := v0Ext_substStr_idLen_raw Y U jVar bd (updateEnv r y z) (max (n + 1) (z + 1)) fun v hv => by
        by_cases hvy : v = y
        · subst hvy; simp only [updateEnv_same]; omega
        · simp only [updateEnv, hvy, ite_false]; have := hr v (by omega); omega
      have hB := v0Ext_substStr_idLen_bind Y U jVar y n z bd r (fun v hv _ => hr v (by omega)) hbd
      exact (.bExL (Γ := []) (Δ := [.bEx n b' r']) n z b' l
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega, (fun _ h => by cases h),
           (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [SigmaB0Form.maxVar, z]; omega)⟩
          (.bExR n b' (.var z) r' (v0Use0 hB.1)),
        .bExL (Γ := []) (Δ := [.bEx n b' l]) n z b' r'
          ⟨by dsimp only [z]; omega, by dsimp only [z]; omega, (fun _ h => by cases h),
           (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [SigmaB0Form.maxVar, z]; omega)⟩
          (.bExR n b' (.var z) l (v0Use0 hB.2)))
private def v0Ext_substStr_idLen_iff (Y U jVar : Nat) (φ : SigmaB0Form) :
    V0ExtProof [φ.substStr Y (idStrDef U (.len U) jVar)] [sigmaB0RenameStr Y U φ] ×
    V0ExtProof [sigmaB0RenameStr Y U φ] [φ.substStr Y (idStrDef U (.len U) jVar)] := by
  dsimp only [SigmaB0Form.substStr]
  let next := max φ.maxVar (idStrDef U (.len U) jVar).maxVar + 1
  have hfr := sigmaB0RenameStr_freshen_comm Y U φ id next
  have h1 := v0Ext_substStr_idLen_raw Y U jVar φ id next (fun v hv => by dsimp only [id, next]; omega)
  rw [← hfr.1] at h1
  have h2 := v0Ext_freshen_iff (sigmaB0RenameStr Y U φ) next
    (by rw [sigmaB0RenameStr_maxVar]; dsimp only [next]; omega)
  exact (v0Cut1 _ h1.1 (v0Use0 h2.1), v0Cut1 _ h2.2 (v0Use0 h1.2))
private def hasFreeNumTerm (x : Nat) : NumTerm → Bool
  | .zero | .one | .len _ => false
  | .var y => decide (y = x)
  | .add a b | .mul a b => hasFreeNumTerm x a || hasFreeNumTerm x b
private def hasFreeNumForm (x : Nat) : SigmaB0Form → Bool
  | .const _ => false
  | .eq a b | .le a b | .lt a b => hasFreeNumTerm x a || hasFreeNumTerm x b
  | .mem t _ => hasFreeNumTerm x t
  | .neg a => hasFreeNumForm x a
  | .and a b | .or a b => hasFreeNumForm x a || hasFreeNumForm x b
  | .bAll y b bd | .bEx y b bd => hasFreeNumTerm x b || (if y = x then false else hasFreeNumForm x bd)
private theorem hasFreeNumTerm_substNum_ne (x y : Nat) (hxy : x ≠ y) :
    ∀ t : NumTerm, hasFreeNumTerm x (t.substNum x (.var y)) = false
  | .zero | .one | .len _ => rfl
  | .var z => by
      dsimp only [NumTerm.substNum]
      by_cases hzx : z = x
      · subst hzx; simp [hasFreeNumTerm, Ne.symm hxy]
      · simp [hzx, hasFreeNumTerm]
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, hasFreeNumTerm]
      rw [hasFreeNumTerm_substNum_ne x y hxy a, hasFreeNumTerm_substNum_ne x y hxy b]; rfl
private theorem hasFreeNumForm_substNum_ne (x y : Nat) (hxy : x ≠ y) (φ : SigmaB0Form) :
    hasFreeNumForm x (φ.substNum x (.var y)) = false := by
  have hRaw : ∀ ψ : SigmaB0Form, hasFreeNumForm x (ψ.substNumRaw x (.var y)) = false := by
    intro ψ; induction ψ with
    | const _ => rfl
    | eq a b | le a b | lt a b =>
        dsimp only [SigmaB0Form.substNumRaw, hasFreeNumForm]
        rw [hasFreeNumTerm_substNum_ne x y hxy a, hasFreeNumTerm_substNum_ne x y hxy b]; rfl
    | mem t _ => exact hasFreeNumTerm_substNum_ne x y hxy t
    | neg _ ih => exact ih
    | and _ _ iha ihb | or _ _ iha ihb => dsimp only [SigmaB0Form.substNumRaw, hasFreeNumForm]; rw [iha, ihb]; rfl
    | bAll z b _ ih | bEx z b _ ih =>
        dsimp only [SigmaB0Form.substNumRaw, hasFreeNumForm]
        by_cases hzx : z = x
        · simp [hzx, hasFreeNumTerm_substNum_ne x y hxy b]
        · simp [hzx, hasFreeNumTerm_substNum_ne x y hxy b, ih]
  exact hRaw _
private theorem sameArithShapeEnv_of_not_free (x : Nat) :
    ∀ (ψ : SigmaB0Form), hasFreeNumForm x ψ = false →
      ∀ (sub₁ sub₂ : Nat → NumTerm),
        (∀ v, v ≠ x → ∀ ρ L : Nat → Nat, (sub₁ v).evalLen ρ L = (sub₂ v).evalLen ρ L) →
        SameArithShapeEnv [] sub₁ sub₂ ψ ψ := by
  have hT : ∀ t : NumTerm, hasFreeNumTerm x t = false →
      ∀ (sub₁ sub₂ : Nat → NumTerm),
        (∀ v, v ≠ x → ∀ ρ L : Nat → Nat, (sub₁ v).evalLen ρ L = (sub₂ v).evalLen ρ L) →
        ∀ ρ L : Nat → Nat, evalSub sub₁ ρ L t = evalSub sub₂ ρ L t := by
    intro t ht sub₁ sub₂ hsub ρ L; induction t with
    | zero | one | len _ => rfl
    | var y =>
        dsimp only [hasFreeNumTerm] at ht
        have hy : y ≠ x := by intro heq; subst heq; simp at ht
        exact hsub y hy ρ L
    | add a b iha ihb | mul a b iha ihb =>
        dsimp only [hasFreeNumTerm] at ht; simp only [Bool.or_eq_false_iff] at ht
        dsimp only [evalSub, NumTerm.evalLen]
        have ha := iha ht.1; have hb := ihb ht.2; dsimp only [evalSub] at ha hb; rw [ha, hb]
  intro ψ; induction ψ with
  | const _ => intro _ _ _ _; trivial
  | eq a b | le a b | lt a b =>
      intro h sub₁ sub₂ hsub; dsimp only [hasFreeNumForm] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [SameArithShapeEnv]; intro ρ L _; rw [hT a h.1 sub₁ sub₂ hsub ρ L, hT b h.2 sub₁ sub₂ hsub ρ L]
  | mem t _ => intro h sub₁ sub₂ hsub; exact ⟨rfl, fun ρ L _ => hT t h sub₁ sub₂ hsub ρ L⟩
  | neg _ ih => intro h sub₁ sub₂ hsub; exact ih h sub₁ sub₂ hsub
  | and _ _ iha ihb | or _ _ iha ihb =>
      intro h sub₁ sub₂ hsub; dsimp only [hasFreeNumForm] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [SameArithShapeEnv]; exact ⟨iha h.1 sub₁ sub₂ hsub, ihb h.2 sub₁ sub₂ hsub⟩
  | bAll y b bd ih | bEx y b bd ih =>
      intro h sub₁ sub₂ hsub; dsimp only [hasFreeNumForm] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [SameArithShapeEnv]
      refine ⟨fun ρ L _ => hT b h.1 sub₁ sub₂ hsub ρ L, fun t => ?_⟩
      by_cases hyx : y = x
      · subst hyx
        exact sameArithShapeEnv_self [] bd (updateEnv sub₁ y t) (updateEnv sub₂ y t)
          fun v _ ρ L _ => by
            by_cases hvy : v = y
            · subst hvy; simp [updateEnv]
            · simp [updateEnv, hvy]; exact hsub v hvy ρ L
      · simp only [hyx, ite_false] at h
        exact ih h.2 (updateEnv sub₁ y t) (updateEnv sub₂ y t) fun v hv ρ L => by
          by_cases hvy : v = y
          · subst hvy; simp [updateEnv]
          · simp [updateEnv, hvy]; exact hsub v hv ρ L
private theorem freshen_substNumRaw_var (x z : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat), x < next →
      ((φ.freshen ren next).1).substNumRaw x (.var z) =
        (φ.freshen (fun v => if ren v = x then z else ren v) next).1 ∧
      (φ.freshen ren next).2 = (φ.freshen (fun v => if ren v = x then z else ren v) next).2 := by
  have hT : ∀ (t : NumTerm) (ren : Nat → Nat),
      (t.mapVar ren).substNum x (.var z) = t.mapVar (fun v => if ren v = x then z else ren v) := by
    intro t ren; induction t with
    | zero | one | len _ => rfl
    | var v => dsimp only [NumTerm.mapVar, NumTerm.substNum]; split_ifs <;> rfl
    | add _ _ iha ihb | mul _ _ iha ihb => dsimp only [NumTerm.mapVar, NumTerm.substNum]; rw [iha, ihb]
  intro φ; induction φ with
  | const _ => intro _ _ _; exact ⟨rfl, rfl⟩
  | eq _ _ | le _ _ | lt _ _ =>
      intro ren next _; dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]; rw [hT, hT]; exact ⟨rfl, rfl⟩
  | mem _ _ =>
      intro ren next _; dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]; rw [hT]; exact ⟨rfl, rfl⟩
  | neg _ ih => intro ren next hlt; rcases ih ren next hlt with ⟨h1, h2⟩; exact ⟨congrArg SigmaB0Form.neg h1, h2⟩
  | and a _ iha ihb | or a _ iha ihb =>
      intro ren next hlt
      rcases iha ren next hlt with ⟨h1, h2⟩
      have hlt2 : x < (a.freshen ren next).2 :=
        Nat.lt_of_lt_of_le hlt (sigmaB0_freshen_ge ren a next)
      rcases ihb ren (a.freshen ren next).2 hlt2 with ⟨h3, h4⟩
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]; rw [h1, ← h2, h3]; exact ⟨rfl, h4⟩
  | bAll y _ _ ih | bEx y _ _ ih =>
      intro ren next hlt; dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      have hne : next ≠ x := Nat.ne_of_gt hlt
      simp only [hne, ite_false, hT]
      have hfun : (fun v => if updateEnv ren y next v = x then z else updateEnv ren y next v) =
          updateEnv (fun v => if ren v = x then z else ren v) y next := by
        funext v; by_cases hvy : v = y
        · subst hvy; simp [updateEnv, hne]
        · simp [updateEnv, hvy]
      rcases ih (updateEnv ren y next) (next + 1) (by omega) with ⟨h1, h2⟩
      rw [hfun] at h1 h2; exact ⟨by rw [h1], h2⟩
private theorem numTerm_substNum_unused_lt (j : Nat) (u : NumTerm) :
    ∀ t : NumTerm, t.maxVar < j → t.substNum j u = t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var v, h => by dsimp only [NumTerm.maxVar] at h; simp [NumTerm.substNum, Nat.ne_of_lt h]
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused_lt j u a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_substNum_unused_lt j u b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]
private theorem sameArithShapeEnv_substStrRaw_row_freshen2 (W Y j₁ j₂ : Nat) (t₁ t₂ bTerm : NumTerm)
    (ht₁j : t₁.maxVar < j₁) (hbj₁ : bTerm.maxVar < j₁)
    (ht₂j : t₂.maxVar < j₂) (hbj₂ : bTerm.maxVar < j₂) :
    ∀ (φ : SigmaB0Form) (r₁ r₂ r₃ : Nat → Nat) (n₁ n₂ n₃ : Nat) (sub₁ sub₂ : Nat → NumTerm),
      max t₁.maxVar bTerm.maxVar < n₁ → max t₂.maxVar bTerm.maxVar < n₃ →
      (∀ ρ L : Nat → Nat, evalSub sub₁ ρ L t₁ = evalSub sub₂ ρ L t₂) →
      (∀ ρ L : Nat → Nat, evalSub sub₁ ρ L bTerm = evalSub sub₂ ρ L bTerm) →
      (∀ v ≤ φ.maxVar, r₁ v < n₁ ∧ r₂ v < n₂ ∧ r₃ (r₂ v) < n₃ ∧
        ∀ ρ L : Nat → Nat, (sub₁ (r₁ v)).evalLen ρ L = (sub₂ (r₃ (r₂ v))).evalLen ρ L) →
      SameArithShapeEnv [] sub₁ sub₂
        ((φ.freshen r₁ n₁).1.substStrRaw Y (rowStrDef W t₁ bTerm j₁))
        ((((φ.freshen r₂ n₂).1).freshen r₃ n₃).1.substStrRaw Y (rowStrDef W t₂ bTerm j₂)) := by
  have hSubLen : ∀ (s : NumTerm) (r₁ r₂ r₃ : Nat → Nat) (sub₁ sub₂ : Nat → NumTerm),
      (∀ ρ L : Nat → Nat, evalSub sub₁ ρ L bTerm = evalSub sub₂ ρ L bTerm) →
      (∀ v ≤ s.maxVar, ∀ ρ L : Nat → Nat, (sub₁ (r₁ v)).evalLen ρ L = (sub₂ (r₃ (r₂ v))).evalLen ρ L) →
      ∀ ρ L : Nat → Nat, evalSub sub₁ ρ L ((s.mapVar r₁).substStrLen Y bTerm) =
        evalSub sub₂ ρ L (((s.mapVar r₂).mapVar r₃).substStrLen Y bTerm) := by
    intro s r₁ r₂ r₃ sub₁ sub₂ hb h ρ L; induction s with
    | zero | one => rfl
    | var v => exact h v (Nat.le_refl v) ρ L
    | len X =>
        dsimp only [NumTerm.mapVar, NumTerm.substStrLen]; split_ifs
        · exact hb ρ L
        · rfl
    | add a b iha ihb | mul a b iha ihb =>
        dsimp only [NumTerm.maxVar] at h; dsimp only [NumTerm.mapVar, NumTerm.substStrLen, evalSub, NumTerm.evalLen]
        have ha := iha (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))
        have hb' := ihb (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))
        dsimp only [evalSub] at ha hb'; rw [ha, hb']
  have hRowSub : ∀ (t : NumTerm) (j : Nat) (u : NumTerm), t.maxVar < j → bTerm.maxVar < j →
      (SigmaB0Form.mem (.add (.mul t bTerm) (.var j)) W).substNum j u =
        .mem (.add (.mul t bTerm) u) W := fun t j u htj hbj => by
    simp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
      NumTerm.mapVar, numTerm_mapVar_id, NumTerm.substNum, id, ite_true,
      numTerm_substNum_unused_lt j u t htj, numTerm_substNum_unused_lt j u bTerm hbj]
  intro φ; induction φ with
  | const _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | eq a b | le a b | lt a b =>
      intro r₁ r₂ r₃ _ _ _ sub₁ sub₂ _ _ _ hb h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, rowStrDef, SameArithShapeEnv]; intro ρ L _
      rw [hSubLen a r₁ r₂ r₃ sub₁ sub₂ hb (fun v hv => (h v (Nat.le_trans hv (Nat.le_max_left _ _))).2.2.2) ρ L,
        hSubLen b r₁ r₂ r₃ sub₁ sub₂ hb (fun v hv => (h v (Nat.le_trans hv (Nat.le_max_right _ _))).2.2.2) ρ L]
  | mem s X =>
      intro r₁ r₂ r₃ _ _ _ sub₁ sub₂ _ _ ht hb h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, rowStrDef]
      by_cases hXY : X = Y
      · subst hXY
        simp only [ite_true, hRowSub t₁ j₁ _ ht₁j hbj₁, hRowSub t₂ j₂ _ ht₂j hbj₂]; dsimp only [SameArithShapeEnv]
        refine ⟨fun ρ L _ => by
            rw [hSubLen s r₁ r₂ r₃ sub₁ sub₂ hb (fun v hv => (h v hv).2.2.2) ρ L, hb ρ L],
          ⟨rfl, fun ρ L _ => ?_⟩⟩
        dsimp only [evalSub, NumTerm.evalLen]
        have ht' := ht ρ L; have hb' := hb ρ L
        have hs' := hSubLen s r₁ r₂ r₃ sub₁ sub₂ hb (fun v hv => (h v hv).2.2.2) ρ L
        dsimp only [evalSub] at ht' hb' hs'; rw [ht', hb', hs']
      · simp only [hXY, ite_false]; dsimp only [SameArithShapeEnv]
        exact ⟨rfl, fun ρ L _ => hSubLen s r₁ r₂ r₃ sub₁ sub₂ hb (fun v hv => (h v hv).2.2.2) ρ L⟩
  | neg _ ih =>
      intro r₁ r₂ r₃ n₁ n₂ n₃ sub₁ sub₂ hn₁ hn₃ ht hb h; exact ih r₁ r₂ r₃ n₁ n₂ n₃ sub₁ sub₂ hn₁ hn₃ ht hb h
  | and a _ iha ihb | or a _ iha ihb =>
      intro r₁ r₂ r₃ n₁ n₂ n₃ sub₁ sub₂ hn₁ hn₃ ht hb h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, SameArithShapeEnv]
      have hge1 := sigmaB0_freshen_ge r₁ a n₁
      have hge2 := sigmaB0_freshen_ge r₂ a n₂
      have hge3 := sigmaB0_freshen_ge r₃ (a.freshen r₂ n₂).1 n₃
      refine ⟨iha r₁ r₂ r₃ n₁ n₂ n₃ sub₁ sub₂ hn₁ hn₃ ht hb
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ihb r₁ r₂ r₃ _ _ _ sub₁ sub₂ (Nat.lt_of_lt_of_le hn₁ hge1)
          (Nat.lt_of_lt_of_le hn₃ hge3) ht hb (fun v hv => ?_)⟩
      have hv' := h v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hv'.1 hge1, Nat.lt_of_lt_of_le hv'.2.1 hge2,
        Nat.lt_of_lt_of_le hv'.2.2.1 hge3, hv'.2.2.2⟩
  | bAll y b _ ih | bEx y b _ ih =>
      intro r₁ r₂ r₃ n₁ n₂ n₃ sub₁ sub₂ hn₁ hn₃ ht hb h; dsimp only [SigmaB0Form.maxVar] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, rowStrDef, SameArithShapeEnv]
      refine ⟨fun ρ L _ => hSubLen b r₁ r₂ r₃ sub₁ sub₂ hb (fun v hv => (h v (by omega)).2.2.2) ρ L, fun u => ?_⟩
      have hUpd : ∀ (t : NumTerm) (sub : Nat → NumTerm) (n : Nat), t.maxVar < n →
          ∀ ρ L : Nat → Nat, evalSub (updateEnv sub n u) ρ L t = evalSub sub ρ L t :=
        fun t sub n htn ρ L => evalSub_congr_maxVar t (updateEnv sub n u) sub
          (fun v hv _ _ => by simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv htn)]) ρ L
      refine ih (updateEnv r₁ y n₁) (updateEnv r₂ y n₂) (updateEnv r₃ n₂ n₃)
        (n₁ + 1) (n₂ + 1) (n₃ + 1) (updateEnv sub₁ n₁ u) (updateEnv sub₂ n₃ u)
        (by omega) (by omega)
        (fun ρ L => by rw [hUpd t₁ sub₁ n₁ (by omega), hUpd t₂ sub₂ n₃ (by omega)]; exact ht ρ L)
        (fun ρ L => by rw [hUpd bTerm sub₁ n₁ (by omega), hUpd bTerm sub₂ n₃ (by omega)]; exact hb ρ L)
        fun v hv => ?_
      by_cases hvy : v = y
      · subst hvy; exact ⟨by simp [updateEnv], by simp [updateEnv], by simp [updateEnv],
          fun _ _ => by simp [updateEnv]⟩
      · have hv' := h v (by omega)
        simp only [updateEnv, hvy, ite_false, Nat.ne_of_lt hv'.2.1]
        exact ⟨by omega, by omega, by omega, fun ρ L => by
          simp only [Nat.ne_of_lt hv'.1, Nat.ne_of_lt hv'.2.2.1, ite_false]; exact hv'.2.2.2 ρ L⟩
private def v0Ext_substNum_row_comm (W Y iVar z j₁ j₂ : Nat) (bTerm : NumTerm) (φ : SigmaB0Form)
    (hiz : iVar < z) (hib : bTerm.maxVar < iVar) (hij₁ : iVar < j₁) (hbj₁ : bTerm.maxVar < j₁)
    (hzj₂ : z < j₂) (hbj₂ : bTerm.maxVar < j₂) (hφj₂ : φ.maxVar < j₂) :
    V0ExtProof [(φ.substStr Y (rowStrDef W (.var iVar) bTerm j₁)).substNum iVar (.var z)]
      [(φ.substNum iVar (.var z)).substStr Y (rowStrDef W (.var z) bTerm j₂)] ×
    V0ExtProof [(φ.substNum iVar (.var z)).substStr Y (rowStrDef W (.var z) bTerm j₂)]
      [(φ.substStr Y (rowStrDef W (.var iVar) bTerm j₁)).substNum iVar (.var z)] := by
  refine v0SubstShape iVar (.var z) (φ.substStr Y (rowStrDef W (.var iVar) bTerm j₁))
    ((φ.substNum iVar (.var z)).substStr Y (rowStrDef W (.var z) bTerm j₂)) ?_
  dsimp only [SigmaB0Form.substStr, SigmaB0Form.substNum]
  let n₀ := max φ.maxVar (NumTerm.var z).maxVar + 1
  have hfr0 := freshen_substNumRaw_var iVar z φ id n₀ (by dsimp only [n₀, NumTerm.maxVar]; omega)
  have hSub0 : (φ.freshen id n₀).1.substNumRaw iVar (.var z) =
      (φ.freshen (updateEnv id iVar z) n₀).1 := hfr0.1
  have hMax0 : ((φ.freshen id n₀).1.substNumRaw iVar (.var z)).maxVar =
      (φ.freshen (updateEnv id iVar z) n₀).1.maxVar := by rw [hSub0]
  rw [hMax0, hSub0]
  have hn1_max : max (NumTerm.var iVar).maxVar bTerm.maxVar <
      max φ.maxVar (rowStrDef W (.var iVar) bTerm j₁).maxVar + 1 := by
    dsimp only [rowStrDef, SigmaB0StrDef.maxVar, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hn3_max : max (NumTerm.var z).maxVar bTerm.maxVar <
      max (φ.freshen (updateEnv id iVar z) n₀).1.maxVar (rowStrDef W (.var z) bTerm j₂).maxVar + 1 := by
    dsimp only [rowStrDef, SigmaB0StrDef.maxVar, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  exact sameArithShapeEnv_substStrRaw_row_freshen2 W Y j₁ j₂ (.var iVar) (.var z) bTerm
    hij₁ hbj₁ hzj₂ hbj₂ φ id (updateEnv id iVar z) id _ n₀ _
    (updateEnv NumTerm.var iVar (.var z)) NumTerm.var hn1_max hn3_max
    (fun _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
    (fun ρ L => evalSub_congr_maxVar bTerm _ _
      (fun v hv _ _ => by simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hib)]) ρ L)
    fun v hv => by
      have hj2Le : j₂ ≤ (rowStrDef W (.var z) bTerm j₂).maxVar := by
        dsimp only [rowStrDef, SigmaB0StrDef.maxVar, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      have hvLt1 : v < max φ.maxVar (rowStrDef W (.var iVar) bTerm j₁).maxVar + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _))
      by_cases hvi : v = iVar
      · subst hvi
        exact ⟨hvLt1, by simp only [updateEnv_same, n₀, NumTerm.maxVar]; omega,
          by simp only [id, updateEnv_same]; omega, fun _ _ => by simp [updateEnv]⟩
      · exact ⟨hvLt1, by simp only [updateEnv, hvi, ite_false, id, n₀]; omega,
          by simp only [id, updateEnv, hvi, ite_false]; omega, fun _ _ => by simp [updateEnv, hvi]⟩
private def v0Ext_substNum_trans_fresh (iVar i' z : Nat) (θ : SigmaB0Form)
    (hθ : θ.maxVar < i') (hii' : iVar < i') (hi'z : i' < z) :
    V0ExtProof [(θ.substNum iVar (.var i')).substNum i' (.var z)] [θ.substNum iVar (.var z)] ×
    V0ExtProof [θ.substNum iVar (.var z)] [(θ.substNum iVar (.var i')).substNum i' (.var z)] := by
  refine v0SubstShape i' (.var z) (θ.substNum iVar (.var i')) (θ.substNum iVar (.var z)) ?_
  dsimp only [SigmaB0Form.substNum]
  let n₁ := max θ.maxVar (NumTerm.var i').maxVar + 1
  let n₂ := max θ.maxVar (NumTerm.var z).maxVar + 1
  have h1 := freshen_substNumRaw_var iVar i' θ id n₁ (by dsimp only [n₁, NumTerm.maxVar]; omega)
  have h2 := freshen_substNumRaw_var iVar z θ id n₂ (by dsimp only [n₂, NumTerm.maxVar]; omega)
  rw [h1.1, h2.1]; exact sameArithShapeEnv_freshen_pair θ (fun v => if v = iVar then i' else v)
    (fun v => if v = iVar then z else v) n₁ n₂ (updateEnv NumTerm.var i' (.var z)) NumTerm.var
    fun v hv => by
      by_cases hvi : v = iVar
      · subst hvi
        exact ⟨by dsimp only [n₁, NumTerm.maxVar]; simp,
          by dsimp only [n₂, NumTerm.maxVar]; simp, fun _ _ => by simp [updateEnv]⟩
      · have hvi' : v ≠ i' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hθ)
        exact ⟨by dsimp only [n₁, NumTerm.maxVar]; simp [hvi]; omega,
          by dsimp only [n₂, NumTerm.maxVar]; simp [hvi]; omega,
          fun _ _ => by simp [hvi, updateEnv, hvi']⟩
private def v0IffMk {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form}
    (h1 : V0ExtProof (φ :: Γ) [ψ]) (h2 : V0ExtProof (ψ :: Γ) [φ]) :
    V0ExtProof Γ [φ.iff ψ] :=
  have mkImp : ∀ a b : SigmaB0Form, V0ExtProof (a :: Γ) [b] → V0ExtProof Γ [a.imp b] := fun a b p => by
    have p2 : V0ExtProof Γ [.or (.neg a) b, b] := .orR₁ (.neg a) b (.negR a p)
    have p3 : V0ExtProof Γ [b, .or (.neg a) b] :=
      .struct (fun _ h => h) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self) p2
    exact .struct (fun _ h => h) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; exact h') (.orR₂ (.neg a) b p3)
  .andR (φ.imp ψ) (ψ.imp φ) (mkImp φ ψ h1) (mkImp ψ φ h2)
private def v0ImpMP (a b : SigmaB0Form) : V0ExtProof [a.imp b, a] [b] :=
  .orL (.neg a) b
    (.negL a (.struct (fun _ h => h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) (.ax a)))
    (v0Ax List.mem_cons_self)
private def v0CutPair {Γ : List SigmaB0Form} {a b c : SigmaB0Form}
    (ha : V0ExtProof Γ [a]) (hb : V0ExtProof Γ [b]) (h : V0ExtProof [a, b] [c]) : V0ExtProof Γ [c] :=
  v0Cut1 a ha (v0Cut1 b (v0Weak1 hb) (.struct (fun _ hx => by
    rcases List.mem_cons.mp hx with rfl | h1; · exact List.mem_cons_of_mem _ List.mem_cons_self
    rcases List.mem_singleton.mp h1 with rfl; exact List.mem_cons_self) (fun _ h => h) h))
private def v0IffElimFwd {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form}
    (hiff : V0ExtProof Γ [φ.iff ψ]) (hφ : V0ExtProof Γ [φ]) : V0ExtProof Γ [ψ] :=
  v0CutPair hiff hφ (.andL₁ (φ.imp ψ) (ψ.imp φ) (v0ImpMP φ ψ))
private def v0IffElimBwd {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form}
    (hiff : V0ExtProof Γ [φ.iff ψ]) (hψ : V0ExtProof Γ [ψ]) : V0ExtProof Γ [φ] :=
  v0CutPair hiff hψ (.andL₂ (φ.imp ψ) (ψ.imp φ) (v0ImpMP ψ φ))
private def v0ChainIff {Γ : List SigmaB0Form} {a b c d : SigmaB0Form}
    (ha : V0ExtProof [a] [b] × V0ExtProof [b] [a]) (hc : V0ExtProof [c] [d] × V0ExtProof [d] [c])
    (hFwd : V0ExtProof (b :: Γ) [c]) (hBwd : V0ExtProof (c :: Γ) [b]) : V0ExtProof Γ [a.iff d] :=
  let lift : ∀ {x y : SigmaB0Form}, V0ExtProof (x :: Γ) [y] → V0ExtProof (x :: a :: Γ) [y] := fun p =>
    .struct (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | h1; · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)) (fun _ h => h) p
  let lift2 : ∀ {x y : SigmaB0Form}, V0ExtProof (x :: Γ) [y] → V0ExtProof (x :: d :: Γ) [y] := fun p =>
    .struct (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | h1; · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)) (fun _ h => h) p
  v0IffMk (v0Cut1 c (v0Cut1 b (v0Use0 ha.1) (lift hFwd)) (v0Use0 hc.1))
    (v0Cut1 b (v0Cut1 c (v0Use0 hc.2) (lift2 hBwd)) (v0Use0 ha.2))
private theorem sigmaB0Form_hasStrVar_substStr (S Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (hφ : S = Y ∨ φ.hasStrVar S = false) (hlen : F.lenTerm.hasStrVar S = false)
    (hbit : F.bitForm.hasStrVar S = false) : (φ.substStr Y F).hasStrVar S = false := by
  have hN : ∀ t : NumTerm, (S = Y ∨ t.hasStrVar S = false) → (t.substStrLen Y F.lenTerm).hasStrVar S = false := by
    intro t; induction t with
    | zero | one | var _ => intro _; rfl
    | len X =>
        intro h; dsimp only [NumTerm.substStrLen]
        by_cases hXY : X = Y
        · subst hXY; simp [hlen]
        · rcases h with rfl | hS
          · simp [NumTerm.hasStrVar, hXY]
          · simp [hXY, hS]
    | add _ _ iha ihb | mul _ _ iha ihb =>
        intro h; dsimp only [NumTerm.substStrLen, NumTerm.hasStrVar]
        have ha : S = Y ∨ _ := h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).1
        have hb : S = Y ∨ _ := h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).2
        rw [iha ha, ihb hb]; rfl
  have hRaw : ∀ ψ : SigmaB0Form, (S = Y ∨ ψ.hasStrVar S = false) → (ψ.substStrRaw Y F).hasStrVar S = false := by
    intro ψ; induction ψ with
    | const _ => intro _; rfl
    | eq _ _ | le _ _ | lt _ _ =>
        intro h; dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar]
        rw [hN _ (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).1),
          hN _ (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).2)]; rfl
    | mem t X =>
        intro h; dsimp only [SigmaB0Form.substStrRaw]
        have ht := hN t (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).1)
        by_cases hXY : X = Y
        · subst hXY
          simp only [ite_true, SigmaB0Form.hasStrVar, ht, hlen, Bool.or_self,
            sigmaB0Form_hasStrVar_substNum S F.bitVar _ F.bitForm hbit ht]
        · rcases h with rfl | hS
          · simp [SigmaB0Form.hasStrVar, hXY, ht]
          · simp [SigmaB0Form.hasStrVar, hXY, ht, (Bool.or_eq_false_iff.mp hS).2]
    | neg _ ih => intro h; exact ih h
    | and _ _ iha ihb | or _ _ iha ihb =>
        intro h; dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar]
        rw [iha (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).1),
          ihb (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).2)]; rfl
    | bAll _ _ _ ih | bEx _ _ _ ih =>
        intro h; dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar]
        rw [hN _ (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).1),
          ih (h.imp_right fun hS => (Bool.or_eq_false_iff.mp hS).2)]; rfl
  have hFr : ∀ (ψ : SigmaB0Form) (r : Nat → Nat) (n : Nat),
      (ψ.freshen r n).1.hasStrVar S = ψ.hasStrVar S := by
    have hM : ∀ (t : NumTerm) (r : Nat → Nat), (t.mapVar r).hasStrVar S = t.hasStrVar S := by
      intro t r; induction t with
      | zero | one | var _ | len _ => rfl
      | add _ _ iha ihb | mul _ _ iha ihb => dsimp only [NumTerm.mapVar, NumTerm.hasStrVar]; rw [iha, ihb]
    intro ψ; induction ψ with
    | const _ => intro _ _; rfl
    | eq _ _ | le _ _ | lt _ _ => intro r _; dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]; rw [hM, hM]
    | mem _ _ => intro r _; dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]; rw [hM]
    | neg _ ih => intro r n; exact ih r n
    | and _ _ iha ihb | or _ _ iha ihb =>
        intro r n; dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]; rw [iha, ihb]
    | bAll _ _ _ ih | bEx _ _ _ ih =>
        intro r n; dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]; rw [hM, ih]
  dsimp only [SigmaB0Form.substStr]; exact hRaw _ (by rw [hFr]; exact hφ)
private theorem sigmaB0RenameStr_hasStrVar_ne (A B V : Nat) (hVB : V ≠ B) :
    ∀ φ : SigmaB0Form, φ.hasStrVar V = false → (sigmaB0RenameStr A B φ).hasStrVar V = false := by
  have hN : ∀ t : NumTerm, t.hasStrVar V = false → (numTermRenameStr A B t).hasStrVar V = false := by
    intro t; induction t with
    | zero | one | var _ => intro _; rfl
    | len X =>
        intro h; dsimp only [numTermRenameStr]; split_ifs
        · simp [NumTerm.hasStrVar, Ne.symm hVB]
        · exact h
    | add _ _ iha ihb | mul _ _ iha ihb =>
        intro h; dsimp only [NumTerm.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
        dsimp only [numTermRenameStr, NumTerm.hasStrVar]; rw [iha h.1, ihb h.2]; rfl
  intro φ; induction φ with
  | const _ => intro _; rfl
  | eq _ _ | le _ _ | lt _ _ =>
      intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar]; rw [hN _ h.1, hN _ h.2]; rfl
  | mem t _ =>
      intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]; split_ifs
      · simp [SigmaB0Form.hasStrVar, hN t h.1, Ne.symm hVB]
      · simp [SigmaB0Form.hasStrVar, hN t h.1, h.2]
  | neg _ ih => intro h; exact ih h
  | and _ _ iha ihb | or _ _ iha ihb =>
      intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar]; rw [iha h.1, ihb h.2]; rfl
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      intro h; dsimp only [SigmaB0Form.hasStrVar] at h; simp only [Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr, SigmaB0Form.hasStrVar]; rw [hN _ h.1, ih h.2]; rfl
private theorem freshStrAbove_spec (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (W Y : Nat) (aTerm bTerm : NumTerm) (φ : SigmaB0Form)
    (V : Nat) (hV : freshStrAbove L Γ Δ W Y aTerm bTerm φ ≤ V) :
    (∀ p ∈ L, p.1 ≠ V ∧ p.2.hasStrVar V = false) ∧
    aTerm.hasStrVar V = false ∧ bTerm.hasStrVar V = false ∧
    (∀ γ ∈ Γ, γ.hasStrVar V = false) ∧ (∀ δ ∈ Δ, δ.hasStrVar V = false) ∧
    V ≠ W ∧ V ≠ Y ∧ φ.hasStrVar V = false := by
  dsimp only [freshStrAbove] at hV; exact ⟨lenCtx_fresh_of_gt L (by omega),
    numTerm_hasStrVar_of_gt aTerm (by omega), numTerm_hasStrVar_of_gt bTerm (by omega),
    list_hasStrVar_of_gt Γ (by omega),
    fun δ hδ => sigmaB1_hasStrVar_of_gt_local
      (Nat.lt_of_le_of_lt (foldr_max_le_local sigmaB1MaxStrVar Δ δ hδ) (by omega)),
    by omega, by omega, sigmaB0_hasStrVar_of_gt φ (by omega)⟩

/-- **Main Second-Order Syntactic Theorem (`v1_proves_bbSigmaB0`):**
`V¹` (`SecondOrderProof .v1`) syntactically proves the Bounded Replacement rule `BB(Σ^B_0)`:
from a `V¹` derivation of `i < aTerm, Γ ⊢ ∃Y (|Y| = bTerm), φ(i, Y) :: Δ` (under standard variable
freshness `SOBB0SideCond`), construct a `V¹` derivation of
`Γ ⊢ ∃W (|W| = aTerm * bTerm), ∀i < aTerm, φ(i, W^{[i]}) :: Δ` via `indSigmaB1`, `comp`, and
`v0Ext_substStr_extCong`. -/
def v1_proves_bbSigmaB0 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    {W iVar Y jVar : Nat} {aTerm bTerm : NumTerm} {φ : SigmaB0Form}
    (sc : SOBB0SideCond L Γ Δ W iVar Y jVar aTerm bTerm φ)
    (hPrem : V1Proof L (.lt (.var iVar) aTerm :: Γ) (.bExStr Y bTerm φ :: Δ)) :
    V1Proof L Γ (bbSOForm W iVar Y jVar aTerm bTerm φ :: Δ) := by
  let lenW : NumTerm := .mul aTerm bTerm
  let baseRow (V : Nat) : SigmaB0Form := φ.substStr Y (rowStrDef V (.var iVar) bTerm jVar)
  let i' := max (baseRow W).maxVar (max iVar (max jVar (max aTerm.maxVar (max bTerm.maxVar φ.maxVar)))) + 2
  let pVar := i' + 2
  let kVar := pVar + 2
  let Z := freshStrAbove L Γ Δ W Y aTerm bTerm φ
  let U := Z + 1
  let W' := Z + 2
  let invV (V : Nat) : SigmaB0Form := .bAll i' (.var iVar) ((baseRow V).substNum iVar (.var i'))
  let inv : SigmaB0Form := invV W
  have hi'i : iVar < i' := by dsimp only [i']; omega
  have hBaseMax : ∀ V : Nat, (baseRow V).maxVar = (baseRow W).maxVar := fun V => by
    have hEq := sigmaB0RenameStr_substStr_row W V Y jVar (.var iVar) bTerm φ
      sc.hW_Yφ.2 rfl sc.hW_ab.2
    dsimp only [baseRow]; rw [← hEq, sigmaB0RenameStr_maxVar]
  have hZ := freshStrAbove_spec L Γ Δ W Y aTerm bTerm φ Z (Nat.le_refl _)
  have hU := freshStrAbove_spec L Γ Δ W Y aTerm bTerm φ U (by dsimp only [U]; omega)
  have hW' := freshStrAbove_spec L Γ Δ W Y aTerm bTerm φ W' (by dsimp only [W']; omega)
  have hRenInv : ∀ V : Nat, sigmaB0RenameStr W V inv = invV V := fun V => by
    simp only [inv, invV, sigmaB0RenameStr, numTermRenameStr]; congr 1; rw [sigmaB0RenameStr_substNum_comm]
    exact congrArg (·.substNum iVar (.var i'))
      (sigmaB0RenameStr_substStr_row W V Y jVar (.var iVar) bTerm φ sc.hW_Yφ.2 rfl sc.hW_ab.2)
  have hInvHasStr : ∀ V S : Nat, V ≠ S → aTerm.hasStrVar S = false → bTerm.hasStrVar S = false →
      φ.hasStrVar S = false → (invV V).hasStrVar S = false := fun V S hVS _ hSb hSφ => by
    simp only [invV, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, Bool.false_or]
    exact sigmaB0Form_hasStrVar_substNum S iVar (.var i') (baseRow V)
      (sigmaB0Form_hasStrVar_substStr S Y _ _ (Or.inr hSφ) hSb
        (by simp [rowStrDef, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hSb, hVS])) rfl
  have hInvSubstEquiv : ∀ (V : Nat) (t : NumTerm),
      V0ExtProof [(invV V).substNum iVar t] [.bAll i' t ((baseRow V).substNum iVar (.var i'))] ×
      V0ExtProof [.bAll i' t ((baseRow V).substNum iVar (.var i'))] [(invV V).substNum iVar t] :=
    fun V t => v0SubstShape iVar t (invV V) (.bAll i' t ((baseRow V).substNum iVar (.var i')))
      ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv], fun s =>
        sameArithShapeEnv_of_not_free iVar _
          (hasFreeNumForm_substNum_ne iVar i' (Nat.ne_of_lt hi'i) (baseRow V)) _ _
          fun v hv _ _ => by
            by_cases hvi' : v = i'
            · subst hvi'; simp [updateEnv]
            · simp [updateEnv, hvi', hv]⟩
  have hRenSubInv : ∀ (V : Nat) (t : NumTerm), t.hasStrVar W = false →
      sigmaB0RenameStr W V (inv.substNum iVar t) = (invV V).substNum iVar t := fun V t ht => by
    rw [sigmaB0RenameStr_substNum_comm, hRenInv V, sigmaB0RenameStr_numTerm_unused W V t ht]
  -- Step 1: Base case `iVar := 0`.
  have hBase : V1Proof L Γ (.bExStr W lenW (inv.substNum iVar .zero) :: Δ) := by
    have hComp : V1Proof L Γ
        (.bExStr W lenW (.bAll pVar lenW (.iff (.mem (.var pVar) W) (.const false))) :: Δ) :=
      .comp W lenW (.const false) pVar (by dsimp only [lenW, NumTerm.maxVar, pVar, i']; omega)
        (by simp [lenW, NumTerm.hasStrVar, sc.hW_ab.1, sc.hW_ab.2]) rfl
    refine .cutSigmaB1 W W' lenW (.bAll pVar lenW (.iff (.mem (.var pVar) W) (.const false)))
      hW'.1 (by simp [lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1]) hW'.2.2.2.1
      (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · simp [SigmaB1Form.hasStrVar, lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1,
            Ne.symm hW'.2.2.2.2.2.1,
            sigmaB0Form_hasStrVar_substNum W' iVar .zero inv
              (hInvHasStr W W' (Ne.symm hW'.2.2.2.2.2.1) hW'.2.1 hW'.2.2.1 hW'.2.2.2.2.2.2.2) rfl]
        · exact hW'.2.2.2.2.1 δ hδ')
      (Or.inr (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp, lenW,
        NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1, Ne.symm hW'.2.2.2.2.2.1]))
      (.exchR (Δ₁ := []) _ _ (.weakR (.bExStr W lenW (inv.substNum iVar .zero)) hComp)) ?_
    refine .exStrRename W W' lenW (inv.substNum iVar .zero) List.mem_cons_self ?_
    rw [hRenSubInv W' .zero rfl]
    let z0 := ((baseRow W').substNum iVar (.var i')).maxVar + 1
    have hVac : V0ExtProof [] [.bAll i' .zero ((baseRow W').substNum iVar (.var i'))] :=
      .bAllR (Γ := []) (Δ := []) i' z0 .zero _
        ⟨by dsimp only [NumTerm.maxVar, z0]; omega, by dsimp only [z0]; omega,
          (fun _ h => by cases h), (fun _ h => by cases h)⟩
        (.struct (fun _ h => h) (fun _ h => by cases h)
          (.basicArith (Γ := [.lt (.var z0) .zero]) (Δ := [])
            (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
            (fun ρ L h => by
              have hlt := h (.lt (.var z0) .zero) List.mem_cons_self
              simp only [satArithAtom, NumTerm.evalLen] at hlt
              exact absurd (of_decide_eq_true hlt) (Nat.not_lt_zero _))))
    exact soV0ExtSingle (.struct (fun _ h => by cases h) (fun _ h => h)
      (v0Cut1 _ hVac (v0Use0 (hInvSubstEquiv W' .zero).2)))
  -- Step 2: Inductive step `iVar → iVar + 1`.
  have hStep : V1Proof ((Z, lenW) :: L)
      (.lt (.var iVar) aTerm :: sigmaB0RenameStr W Z inv :: Γ)
      (.bExStr W lenW (inv.substNum iVar (.add (.var iVar) .one)) :: Δ) := by
    have hPremLifted : V1Proof ((Z, lenW) :: L)
        (.lt (.var iVar) aTerm :: sigmaB0RenameStr W Z inv :: Γ)
        (.bExStr Y bTerm φ :: .bExStr W lenW (inv.substNum iVar (.add (.var iVar) .one)) :: Δ) :=
      .exchR (Δ₁ := []) _ _ (.weakR _ (.exchL (Γ₁ := []) _ _
        (.weakL (sigmaB0RenameStr W Z inv) (.weakLen (Z, lenW) hPrem))))
    refine .cutSigmaB1 Y U bTerm φ
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨by dsimp only [U]; omega, by simp [lenW, NumTerm.hasStrVar, hU.2.1, hU.2.2.1]⟩
        · exact hU.1 p hp')
      hU.2.2.1
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ1
        · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hU.2.1]
        · rcases List.mem_cons.mp hγ1 with rfl | hγ2
          · rw [hRenInv Z]
            exact hInvHasStr Z U (by dsimp only [U]; omega) hU.2.1 hU.2.2.1 hU.2.2.2.2.2.2.2
          · exact hU.2.2.2.1 γ hγ2)
      (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · simp [SigmaB1Form.hasStrVar, lenW, NumTerm.hasStrVar, hU.2.1, hU.2.2.1,
            Ne.symm hU.2.2.2.2.2.1,
            sigmaB0Form_hasStrVar_substNum U iVar (.add (.var iVar) .one) inv
              (hInvHasStr W U (Ne.symm hU.2.2.2.2.2.1) hU.2.1 hU.2.2.1 hU.2.2.2.2.2.2.2) rfl]
        · exact hU.2.2.2.2.1 δ hδ')
      (Or.inr hU.2.2.2.2.2.2.2) hPremLifted ?_
    let stepBit : SigmaB0Form :=
      .or (.and (.lt (.var pVar) (.mul (.var iVar) bTerm)) (.mem (.var pVar) Z))
          (.bEx kVar bTerm (.and (.eq (.var pVar) (.add (.mul (.var iVar) bTerm) (.var kVar)))
            (.mem (.var kVar) U)))
    let compBody : SigmaB0Form := .bAll pVar lenW (.iff (.mem (.var pVar) W) stepBit)
    have hComp : V1Proof ((U, bTerm) :: (Z, lenW) :: L)
        (sigmaB0RenameStr Y U φ :: .lt (.var iVar) aTerm :: sigmaB0RenameStr W Z inv :: Γ)
        (.bExStr W lenW compBody :: .bExStr W lenW (inv.substNum iVar (.add (.var iVar) .one)) :: Δ) :=
      .comp W lenW stepBit pVar (by dsimp only [lenW, NumTerm.maxVar, pVar, i']; omega)
        (by simp [lenW, NumTerm.hasStrVar, sc.hW_ab.1, sc.hW_ab.2])
        (by simp [stepBit, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, sc.hW_ab.2,
          hZ.2.2.2.2.2.1, hU.2.2.2.2.2.1])
    refine .cutSigmaB1 W W' lenW compBody
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨by dsimp only [W', U]; omega, hW'.2.2.1⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨by dsimp only [W']; omega, by simp [lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1]⟩
          · exact hW'.1 p hp2)
      (by simp [lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1])
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ1
        · exact sigmaB0RenameStr_hasStrVar_ne Y U W' (by dsimp only [W', U]; omega) φ hW'.2.2.2.2.2.2.2
        · rcases List.mem_cons.mp hγ1 with rfl | hγ2
          · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hW'.2.1]
          · rcases List.mem_cons.mp hγ2 with rfl | hγ3
            · rw [hRenInv Z]
              exact hInvHasStr Z W' (by dsimp only [W']; omega) hW'.2.1 hW'.2.2.1 hW'.2.2.2.2.2.2.2
            · exact hW'.2.2.2.1 γ hγ3)
      (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · simp [SigmaB1Form.hasStrVar, lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1,
            Ne.symm hW'.2.2.2.2.2.1,
            sigmaB0Form_hasStrVar_substNum W' iVar (.add (.var iVar) .one) inv
              (hInvHasStr W W' (Ne.symm hW'.2.2.2.2.2.1) hW'.2.1 hW'.2.2.1 hW'.2.2.2.2.2.2.2) rfl]
        · exact hW'.2.2.2.2.1 δ hδ')
      (Or.inr (by simp [compBody, stepBit, SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp,
        lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1, Ne.symm hW'.2.2.2.2.2.1,
        show Z ≠ W' by dsimp only [W']; omega, show U ≠ W' by dsimp only [W', U]; omega])) hComp ?_
    refine .cutSigmaB0 (.eq (.len U) bTerm)
      (.lenAx U bTerm (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    refine .exStrRename W W' lenW (inv.substNum iVar (.add (.var iVar) .one)) List.mem_cons_self ?_
    let compW' : SigmaB0Form := .bAll pVar lenW (.iff (.mem (.var pVar) W') stepBit)
    have hCompEq : sigmaB0RenameStr W W' compBody = compW' := by
      have hSt : sigmaB0RenameStr W W' stepBit = stepBit := by
        simp only [stepBit, sigmaB0RenameStr, numTermRenameStr,
          sigmaB0RenameStr_numTerm_unused W W' bTerm sc.hW_ab.2,
          hZ.2.2.2.2.2.1, hU.2.2.2.2.2.1, ite_false]
      simp only [compBody, compW', SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, lenW,
        numTermRenameStr, sigmaB0RenameStr_numTerm_unused W W' aTerm sc.hW_ab.1,
        sigmaB0RenameStr_numTerm_unused W W' bTerm sc.hW_ab.2, hSt, ite_true]
    rw [hCompEq, hRenInv Z, hRenSubInv W' (.add (.var iVar) .one) rfl]
    let Γ0 : List SigmaB0Form :=
      [.eq (.len U) bTerm, compW', sigmaB0RenameStr Y U φ, .lt (.var iVar) aTerm, invV Z]
    let rowW'i' : SigmaB0Form := (baseRow W').substNum iVar (.var i')
    let rowZi' : SigmaB0Form := (baseRow Z).substNum iVar (.var i')
    have hCompInst : ∀ (Γc : List SigmaB0Form) (tTerm : NumTerm) (kF : Nat),
        tTerm.maxVar < kF → bTerm.maxVar < kF → iVar < kF →
        compW' ∈ Γc → V0ExtProof Γc [.lt tTerm lenW] →
        V0ExtProof Γc [(SigmaB0Form.mem tTerm W').iff
          (.or (.and (.lt tTerm (.mul (.var iVar) bTerm)) (.mem tTerm Z))
            (.bEx kF bTerm (.and (.eq tTerm (.add (.mul (.var iVar) bTerm) (.var kF)))
              (.mem (.var kF) U))))] := fun Γc tTerm kF htF hbF hiF hmem hlt => by
      have hInst := v0BAllElim pVar lenW tTerm (.iff (.mem (.var pVar) W') stepBit) (v0Ax hmem) hlt
      let rhsOr : SigmaB0Form :=
        .or (.and (.lt tTerm (.mul (.var iVar) bTerm)) (.mem tTerm Z))
          (.bEx kF bTerm (.and (.eq tTerm (.add (.mul (.var iVar) bTerm) (.var kF))) (.mem (.var kF) U)))
      have hBno : ∀ ρ L : Nat → Nat, evalSub (updateEnv NumTerm.var pVar tTerm) ρ L bTerm =
          evalSub NumTerm.var ρ L bTerm := fun ρ L =>
        evalSub_congr_maxVar bTerm _ _
          (fun v hv _ _ => by simp [updateEnv, show v ≠ pVar by dsimp only [pVar, i']; omega]) ρ L
      have hIno : ∀ ρ L : Nat → Nat, evalSub (updateEnv NumTerm.var pVar tTerm) ρ L (.var iVar) =
          evalSub NumTerm.var ρ L (.var iVar) := fun _ _ => by
        simp [evalSub, NumTerm.evalLen, updateEnv, show iVar ≠ pVar by dsimp only [pVar, i']; omega]
      have hStepSh : SameArithShapeEnv [] (updateEnv NumTerm.var pVar tTerm) NumTerm.var stepBit rhsOr := by
        dsimp only [stepBit, rhsOr, SameArithShapeEnv]
        refine ⟨⟨fun ρ L _ => ?_, ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩,
          ⟨fun ρ L _ => hBno ρ L, fun u => ⟨fun ρ L _ => ?_,
            ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩⟩⟩
        · have h1 := hIno ρ L; have h2 := hBno ρ L
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢; simp only [updateEnv_same, h1, h2]
        · have h0 : evalSub (updateEnv (updateEnv NumTerm.var pVar tTerm) kVar u) ρ L (.var pVar) =
              evalSub (updateEnv NumTerm.var kF u) ρ L tTerm := by
            simp only [evalSub, NumTerm.evalLen, updateEnv,
              show pVar ≠ kVar by dsimp only [kVar]; omega, ite_false, ite_true]
            exact (evalSub_congr_maxVar tTerm (updateEnv NumTerm.var kF u) NumTerm.var
              (fun v hv _ _ => by simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv htF)]) ρ L).symm
          have h1 : evalSub (updateEnv (updateEnv NumTerm.var pVar tTerm) kVar u) ρ L (.var iVar) =
              evalSub (updateEnv NumTerm.var kF u) ρ L (.var iVar) := by
            simp [evalSub, NumTerm.evalLen, updateEnv, show iVar ≠ kVar by dsimp only [kVar, pVar, i']; omega,
              show iVar ≠ pVar by dsimp only [pVar, i']; omega, Nat.ne_of_lt hiF]
          have h2 : evalSub (updateEnv (updateEnv NumTerm.var pVar tTerm) kVar u) ρ L bTerm =
              evalSub (updateEnv NumTerm.var kF u) ρ L bTerm :=
            evalSub_congr_maxVar bTerm _ _ (fun v hv _ _ => by
              simp [updateEnv, show v ≠ kVar by dsimp only [kVar, pVar, i']; omega,
                show v ≠ pVar by dsimp only [pVar, i']; omega,
                Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hbF)]) ρ L
          have h3 : evalSub (updateEnv (updateEnv NumTerm.var pVar tTerm) kVar u) ρ L (.var kVar) =
              evalSub (updateEnv NumTerm.var kF u) ρ L (.var kF) := by
            simp [evalSub, NumTerm.evalLen, updateEnv]
          dsimp only [evalSub, NumTerm.evalLen] at h0 h1 h2 h3 ⊢; rw [h0, h1, h2, h3]
      have hMemSh : SameArithShapeEnv [] (updateEnv NumTerm.var pVar tTerm) NumTerm.var
          (.mem (.var pVar) W') (.mem tTerm W') :=
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩
      have hSh := v0SubstShape pVar tTerm (.iff (.mem (.var pVar) W') stepBit)
        (.iff (.mem tTerm W') rhsOr) ⟨⟨hMemSh, hStepSh⟩, ⟨hStepSh, hMemSh⟩⟩
      exact v0Cut1 _ hInst (v0Use0 hSh.1)
    have hRowBitShape : ∀ (V : Nat) (iT s : NumTerm) (j : Nat), iT.maxVar < j → bTerm.maxVar < j →
        V0ExtProof [(rowStrDef V iT bTerm j).bitForm.substNum j s] [.mem (.add (.mul iT bTerm) s) V] ×
        V0ExtProof [.mem (.add (.mul iT bTerm) s) V] [(rowStrDef V iT bTerm j).bitForm.substNum j s] :=
      fun V iT s j hij hbj =>
        v0SubstShape j s (rowStrDef V iT bTerm j).bitForm (.mem (.add (.mul iT bTerm) s) V)
          ⟨rfl, fun ρ L _ => by
            dsimp only [rowStrDef, evalSub, NumTerm.evalLen]
            have h1 := evalSub_congr_maxVar iT (updateEnv NumTerm.var j s) NumTerm.var
              (fun v hv _ _ => by simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hij)]) ρ L
            have h2 := evalSub_congr_maxVar bTerm (updateEnv NumTerm.var j s) NumTerm.var
              (fun v hv _ _ => by simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hbj)]) ρ L
            dsimp only [evalSub] at h1 h2; rw [h1, h2]; simp [updateEnv]⟩
    have hSubstKF : ∀ (tTerm u : NumTerm) (kF : Nat),
        tTerm.maxVar < kF → bTerm.maxVar < kF → iVar < kF →
        let f := SigmaB0Form.and (.eq tTerm (.add (.mul (.var iVar) bTerm) (.var kF))) (.mem (.var kF) U)
        V0ExtProof [f.substNum kF u] [.and (.eq tTerm (.add (.mul (.var iVar) bTerm) u)) (.mem u U)] ×
        V0ExtProof [.and (.eq tTerm (.add (.mul (.var iVar) bTerm) u)) (.mem u U)] [f.substNum kF u] :=
      fun tTerm u kF htF hbF hiF => v0SubstShape kF u _ _
        (by dsimp only [SameArithShapeEnv]
            refine ⟨fun ρ L _ => ?_, ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩
            have ht' := evalSub_congr_maxVar tTerm (updateEnv NumTerm.var kF u) NumTerm.var
              (fun v hv _ _ => by simp [updateEnv, show v ≠ kF by omega]) ρ L
            have hb' := evalSub_congr_maxVar bTerm (updateEnv NumTerm.var kF u) NumTerm.var
              (fun v hv _ _ => by simp [updateEnv, show v ≠ kF by omega]) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at ht' hb' ⊢; rw [ht', hb']; simp [updateEnv, Nat.ne_of_lt hiF])
    have hMainV0 : V0ExtProof Γ0 [.bAll i' (.add (.var iVar) .one) rowW'i'] := by
      let z := max (listMaxVar Γ0) (max rowW'i'.maxVar (max rowZi'.maxVar (max pVar kVar))) + 2
      have hzi' : i' < z := by dsimp only [z, kVar, pVar]; omega
      have hziVar : iVar < z := Nat.lt_trans hi'i hzi'
      refine .bAllR (Γ := Γ0) (Δ := []) i' z (.add (.var iVar) .one) rowW'i'
        ⟨by dsimp only [NumTerm.maxVar]; omega, by dsimp only [z]; omega,
          (fun γ hγ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hγ) (by dsimp only [z]; omega)),
          (fun _ h => by cases h)⟩ ?_
      have hSplit : V0ExtProof (.lt (.var z) (.add (.var iVar) .one) :: Γ0)
          [.or (.lt (.var z) (.var iVar)) (.eq (.var z) (.var iVar))] := by
        have hAr : V0ExtProof [.lt (.var z) (.add (.var iVar) .one)]
            [.lt (.var z) (.var iVar), .eq (.var z) (.var iVar)] :=
          .basicArith (fun _ h => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;> rfl)
            (fun ρ L h => by
              have hlt := h (.lt (.var z) (.add (.var iVar) .one)) List.mem_cons_self
              simp only [satArithAtom, NumTerm.evalLen] at hlt
              have hlt' := of_decide_eq_true hlt
              by_cases h1 : ρ z < ρ iVar
              · exact ⟨.lt (.var z) (.var iVar), List.mem_cons_self, by
                  simp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true h1⟩
              · exact ⟨.eq (.var z) (.var iVar), List.mem_cons_of_mem _ List.mem_cons_self, by
                  simp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)
        have h1 : V0ExtProof [.lt (.var z) (.add (.var iVar) .one)]
            [.or (.lt (.var z) (.var iVar)) (.eq (.var z) (.var iVar)), .eq (.var z) (.var iVar)] :=
          V0ExtProof.orR₁ (.lt (.var z) (.var iVar)) (.eq (.var z) (.var iVar)) hAr
        have h1s : V0ExtProof [.lt (.var z) (.add (.var iVar) .one)]
            [.eq (.var z) (.var iVar), .or (.lt (.var z) (.var iVar)) (.eq (.var z) (.var iVar))] :=
          .struct (fun _ h => h) (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self) h1
        have h2 := V0ExtProof.orR₂ (.lt (.var z) (.var iVar)) (.eq (.var z) (.var iVar)) h1s
        exact v0Use0 (.struct (fun _ h => h) (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h'; exact List.mem_cons_self; exact h') h2)
      have hTrW' := v0Ext_substNum_trans_fresh iVar i' z (baseRow W')
        (by rw [hBaseMax W']; dsimp only [i']; omega) hi'i hzi'
      have hTrZ := v0Ext_substNum_trans_fresh iVar i' z (baseRow Z)
        (by rw [hBaseMax Z]; dsimp only [i']; omega) hi'i hzi'
      refine v0Cut1 (.or (.lt (.var z) (.var iVar)) (.eq (.var z) (.var iVar))) hSplit (.orL _ _ ?_ ?_)
      · -- Case 1: `z < iVar`.
        let Γ1 := .lt (.var z) (.var iVar) :: .lt (.var z) (.add (.var iVar) .one) :: Γ0
        let j' := max z (max φ.maxVar bTerm.maxVar) + 2
        let φZ := φ.substNum iVar (.var z)
        have hInvZ : V0ExtProof Γ1 [rowZi'.substNum i' (.var z)] :=
          v0BAllElim i' (.var iVar) (.var z) rowZi'
            (v0Ax (show .bAll i' (.var iVar) rowZi' ∈ Γ1 from
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self)))))))
            (v0Ax List.mem_cons_self)
        have hCommW' := v0Ext_substNum_row_comm W' Y iVar z jVar j' bTerm φ hziVar sc.hi_b
          (by have := sc.hj; omega) (by have := sc.hj; omega)
          (by dsimp only [j']; omega) (by dsimp only [j']; omega) (by dsimp only [j']; omega)
        have hCommZ := v0Ext_substNum_row_comm Z Y iVar z jVar j' bTerm φ hziVar sc.hi_b
          (by have := sc.hj; omega) (by have := sc.hj; omega)
          (by dsimp only [j']; omega) (by dsimp only [j']; omega) (by dsimp only [j']; omega)
        have hRowZZ : V0ExtProof Γ1 [φZ.substStr Y (rowStrDef Z (.var z) bTerm j')] :=
          v0Cut1 _ (v0Cut1 _ hInvZ (v0Use0 hTrZ.1)) (v0Use0 hCommZ.1)
        have hCong : V0ExtProof Γ1
            [(φZ.substStr Y (rowStrDef W' (.var z) bTerm j')).iff
              (φZ.substStr Y (rowStrDef Z (.var z) bTerm j'))] :=
          v0Ext_substStr_extCong Y (rowStrDef W' (.var z) bTerm j') (rowStrDef Z (.var z) bTerm j') Γ1
            (.struct (fun _ h => by cases h) (fun _ h => h)
              (.basicArith (Γ := []) (Δ := [.eq bTerm bTerm])
                (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                (fun _ _ _ => ⟨_, List.mem_cons_self, by simp [satArithAtom]⟩)))
            (fun s => by
              let tPos : NumTerm := .add (.mul (.var z) bTerm) s
              let kF := max tPos.maxVar (max bTerm.maxVar iVar) + 2
              have hPosLtLen : V0ExtProof (.lt s bTerm :: Γ1) [.lt tPos lenW] :=
                .struct (fun _ hψ => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
                  rcases hψ with rfl | rfl | rfl <;> simp only [Γ1, Γ0, List.mem_cons, true_or, or_true]) (fun _ h => h)
                  (.basicArith (Γ := [.lt s bTerm, .lt (.var z) (.var iVar), .lt (.var iVar) aTerm])
                    (Δ := [.lt tPos lenW])
                    (fun _ h => by
                      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> rfl)
                    (fun ρ L h => by
                      have hs := h (.lt s bTerm) List.mem_cons_self
                      have hzi := h (.lt (.var z) (.var iVar)) (List.mem_cons_of_mem _ List.mem_cons_self)
                      have hia := h (.lt (.var iVar) aTerm)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      simp only [satArithAtom, NumTerm.evalLen] at hs hzi hia
                      have hs' := of_decide_eq_true hs; have hzi' := of_decide_eq_true hzi
                      have hia' := of_decide_eq_true hia
                      have hmul : (ρ z + 1) * bTerm.evalLen ρ L ≤ aTerm.evalLen ρ L * bTerm.evalLen ρ L :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul
                      exact ⟨.lt tPos lenW, List.mem_cons_self, by
                        simp only [satArithAtom, tPos, lenW, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
              have hPosLtCut : V0ExtProof (.lt s bTerm :: Γ1) [.lt tPos (.mul (.var iVar) bTerm)] :=
                .struct (fun _ hψ => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
                  rcases hψ with rfl | rfl <;> simp only [Γ1, List.mem_cons, true_or, or_true]) (fun _ h => h)
                  (.basicArith (Γ := [.lt s bTerm, .lt (.var z) (.var iVar)]) (Δ := [.lt tPos (.mul (.var iVar) bTerm)])
                    (fun _ h => by
                      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl <;> rfl)
                    (fun ρ L h => by
                      have hs := h (.lt s bTerm) List.mem_cons_self
                      have hzi := h (.lt (.var z) (.var iVar)) (List.mem_cons_of_mem _ List.mem_cons_self)
                      simp only [satArithAtom, NumTerm.evalLen] at hs hzi
                      have hs' := of_decide_eq_true hs; have hzi' := of_decide_eq_true hzi
                      have hmul : (ρ z + 1) * bTerm.evalLen ρ L ≤ ρ iVar * bTerm.evalLen ρ L :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul
                      exact ⟨.lt tPos (.mul (.var iVar) bTerm), List.mem_cons_self, by
                        simp only [satArithAtom, tPos, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
              have hInst := hCompInst (.lt s bTerm :: Γ1) tPos kF
                (by dsimp only [kF]; omega) (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)
                (by simp only [Γ1, Γ0, List.mem_cons, true_or, or_true]) hPosLtLen
              let rhsEx : SigmaB0Form :=
                .bEx kF bTerm (.and (.eq tPos (.add (.mul (.var iVar) bTerm) (.var kF))) (.mem (.var kF) U))
              have hNoRight : V0ExtProof [rhsEx, .lt tPos (.mul (.var iVar) bTerm)] [] := by
                let w := max tPos.maxVar (max bTerm.maxVar (max iVar kF)) + 2
                refine .bExL (Γ := [.lt tPos (.mul (.var iVar) bTerm)]) (Δ := []) kF w bTerm _
                  ⟨by dsimp only [w]; omega, by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, w]; omega,
                   (fun _ hγ => by
                     rcases List.mem_singleton.mp hγ with rfl
                     dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, w]; omega),
                   (fun _ h => by cases h)⟩ ?_
                have hSub := hSubstKF tPos (.var w) kF
                  (by dsimp only [kF]; omega) (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)
                refine v0Cut1 (.and (.eq tPos (.add (.mul (.var iVar) bTerm) (.var w))) (.mem (.var w) U))
                  (v0Use (List.mem_cons_of_mem _ List.mem_cons_self) hSub.1)
                  (.andL₁ _ _ (.struct (fun ψ hψ => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
                    rcases hψ with rfl | rfl <;> simp only [List.mem_cons, true_or, or_true])
                    (fun _ h => by cases h)
                    (.basicArith (Γ := [.eq tPos (.add (.mul (.var iVar) bTerm) (.var w)),
                        .lt tPos (.mul (.var iVar) bTerm)]) (Δ := [])
                      (fun _ h => by
                        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
                        rcases h with rfl | rfl <;> rfl)
                      (fun ρ L h => by
                        have h1 := h (.eq tPos (.add (.mul (.var iVar) bTerm) (.var w))) List.mem_cons_self
                        have h2 := h (.lt tPos (.mul (.var iVar) bTerm)) (List.mem_cons_of_mem _ List.mem_cons_self)
                        simp only [satArithAtom, NumTerm.evalLen] at h1 h2
                        have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega))))
              have hBitW' := hRowBitShape W' (.var z) s j'
                (by dsimp only [NumTerm.maxVar, j']; omega) (by dsimp only [j']; omega)
              have hBitZ := hRowBitShape Z (.var z) s j'
                (by dsimp only [NumTerm.maxVar, j']; omega) (by dsimp only [j']; omega)
              have hFwd : V0ExtProof (.mem tPos W' :: .lt s bTerm :: Γ1) [.mem tPos Z] := by
                have hOr := v0IffElimFwd (v0Weak1 hInst) (v0Ax List.mem_cons_self)
                refine v0Cut1 _ hOr (.orL _ _ (.andL₂ _ _ (v0Ax List.mem_cons_self)) ?_)
                exact v0Cut1 (.lt tPos (.mul (.var iVar) bTerm)) (v0Weak1 (v0Weak1 hPosLtCut))
                  (.struct (fun ψ hψ => by
                    rcases List.mem_cons.mp hψ with rfl | h1; · exact List.mem_cons_of_mem _ List.mem_cons_self
                    rcases List.mem_singleton.mp h1 with rfl; exact List.mem_cons_self)
                    (fun _ h => by cases h) hNoRight)
              have hBwd : V0ExtProof (.mem tPos Z :: .lt s bTerm :: Γ1) [.mem tPos W'] :=
                v0IffElimBwd (v0Weak1 hInst)
                  (.orR₁ _ _ (.andR _ _ (v0Weak1 hPosLtCut) (v0Ax List.mem_cons_self)))
              exact v0ChainIff hBitW' (hBitZ.2, hBitZ.1) hFwd hBwd) φZ
        exact v0Cut1 _ (v0Cut1 _ (v0IffElimBwd hCong hRowZZ) (v0Use0 hCommW'.2)) (v0Use0 hTrW'.2)
      · -- Case 2: `z = iVar`.
        let Γ2 := .eq (.var z) (.var iVar) :: .lt (.var z) (.add (.var iVar) .one) :: Γ0
        have hCongU : V0ExtProof Γ2 [(baseRow W').iff (φ.substStr Y (idStrDef U (.len U) jVar))] :=
          v0Ext_substStr_extCong Y (rowStrDef W' (.var iVar) bTerm jVar) (idStrDef U (.len U) jVar) Γ2
            (v0Use (by simp only [Γ2, Γ0, List.mem_cons, true_or, or_true])
              (.basicArith (Γ := [.eq (.len U) bTerm]) (Δ := [.eq bTerm (.len U)])
                (fun _ h => by
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl <;> rfl)
                (fun ρ L h => by
                  have he := h (.eq (.len U) bTerm) List.mem_cons_self
                  simp only [satArithAtom, NumTerm.evalLen] at he ⊢
                  exact ⟨_, List.mem_cons_self, decide_eq_true (of_decide_eq_true he).symm⟩)))
            (fun s => by
              let tPos : NumTerm := .add (.mul (.var iVar) bTerm) s
              let kF := max tPos.maxVar (max s.maxVar (max bTerm.maxVar iVar)) + 2
              have hPosLtLen : V0ExtProof (.lt s bTerm :: Γ2) [.lt tPos lenW] :=
                .struct (fun _ hψ => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
                  rcases hψ with rfl | rfl <;> simp only [Γ2, Γ0, List.mem_cons, true_or, or_true]) (fun _ h => h)
                  (.basicArith (Γ := [.lt s bTerm, .lt (.var iVar) aTerm]) (Δ := [.lt tPos lenW])
                    (fun _ h => by
                      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl <;> rfl)
                    (fun ρ L h => by
                      have hs := h (.lt s bTerm) List.mem_cons_self
                      have hia := h (.lt (.var iVar) aTerm) (List.mem_cons_of_mem _ List.mem_cons_self)
                      simp only [satArithAtom, NumTerm.evalLen] at hs hia
                      have hs' := of_decide_eq_true hs; have hia' := of_decide_eq_true hia
                      have hmul : (ρ iVar + 1) * bTerm.evalLen ρ L ≤ aTerm.evalLen ρ L * bTerm.evalLen ρ L :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul
                      exact ⟨.lt tPos lenW, List.mem_cons_self, by
                        simp only [satArithAtom, tPos, lenW, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
              have hInst := hCompInst (.lt s bTerm :: Γ2) tPos kF
                (by dsimp only [kF]; omega) (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)
                (by simp only [Γ2, Γ0, List.mem_cons, true_or, or_true]) hPosLtLen
              have hBitW' := hRowBitShape W' (.var iVar) s jVar
                (by have := sc.hj; dsimp only [NumTerm.maxVar]; omega) (by have := sc.hj; omega)
              have hBitU : V0ExtProof [(idStrDef U (.len U) jVar).bitForm.substNum jVar s] [.mem s U] ×
                  V0ExtProof [.mem s U] [(idStrDef U (.len U) jVar).bitForm.substNum jVar s] :=
                v0SubstShape jVar s (idStrDef U (.len U) jVar).bitForm (.mem s U)
                  ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩
              have hFwd : V0ExtProof (.mem tPos W' :: .lt s bTerm :: Γ2) [.mem s U] := by
                have hOr := v0IffElimFwd (v0Weak1 hInst) (v0Ax List.mem_cons_self)
                refine v0Cut1 _ hOr (.orL _ _
                  (.andL₁ _ _ (.struct
                    (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact List.mem_cons_self)
                    (fun _ h => by cases h)
                    (.basicArith (Γ := [.lt tPos (.mul (.var iVar) bTerm)]) (Δ := [])
                      (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                      (fun ρ L h => by
                        have hlt := h (.lt tPos (.mul (.var iVar) bTerm)) List.mem_cons_self
                        simp only [satArithAtom, tPos, NumTerm.evalLen] at hlt
                        have := of_decide_eq_true hlt; omega)))) ?_)
                let w := max (listMaxVar (.mem tPos W' :: .lt s bTerm :: Γ2))
                  (max tPos.maxVar (max s.maxVar (max bTerm.maxVar (max iVar kF)))) + 2
                refine .bExL (Γ := .mem tPos W' :: .lt s bTerm :: Γ2) (Δ := [.mem s U]) kF w bTerm _
                  ⟨by dsimp only [w]; omega, by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, w]; omega,
                   (fun _ hγ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hγ) (by dsimp only [w]; omega)),
                   (fun _ hδ => by
                     rcases List.mem_singleton.mp hδ with rfl; dsimp only [SigmaB0Form.maxVar, w]; omega)⟩ ?_
                have hSub := hSubstKF tPos (.var w) kF
                  (by dsimp only [kF]; omega) (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)
                refine v0Cut1 (.and (.eq tPos (.add (.mul (.var iVar) bTerm) (.var w))) (.mem (.var w) U))
                  (v0Use (List.mem_cons_of_mem _ List.mem_cons_self) hSub.1)
                  (v0AndL _ _ (v0Cut1 (.eq (.var w) s)
                    (v0Use0 (.basicArith (Γ := [.eq tPos (.add (.mul (.var iVar) bTerm) (.var w))])
                      (Δ := [.eq (.var w) s])
                      (fun _ h => by
                        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
                        rcases h with rfl | rfl <;> rfl)
                      (fun ρ L h => by
                        have he := h (.eq tPos (.add (.mul (.var iVar) bTerm) (.var w))) List.mem_cons_self
                        simp only [satArithAtom, tPos, NumTerm.evalLen] at he; have := of_decide_eq_true he
                        exact ⟨_, List.mem_cons_self, by
                          simp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))
                    (.struct (fun _ hψ => by
                      rcases List.mem_cons.mp hψ with rfl | h1; · exact List.mem_cons_self
                      rcases List.mem_singleton.mp h1 with rfl
                      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      (fun _ h => h) (.basicMemCong (.var w) s U))))
              have hBwd : V0ExtProof (.mem s U :: .lt s bTerm :: Γ2) [.mem tPos W'] := by
                have hSubS := hSubstKF tPos s kF
                  (by dsimp only [kF]; omega) (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)
                have hBodyS : V0ExtProof (.mem s U :: .lt s bTerm :: Γ2)
                    [.and (.eq tPos (.add (.mul (.var iVar) bTerm) s)) (.mem s U)] :=
                  .andR _ _ (.struct (fun _ h => by cases h) (fun _ h => h)
                    (.basicArith (Γ := []) (Δ := [.eq tPos (.add (.mul (.var iVar) bTerm) s)])
                      (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                      (fun _ _ _ => ⟨_, List.mem_cons_self, by simp [satArithAtom, tPos]⟩)))
                    (v0Ax List.mem_cons_self)
                have hExS : V0ExtProof (.mem s U :: .lt s bTerm :: Γ2)
                    [.bEx kF bTerm (.and (.eq tPos (.add (.mul (.var iVar) bTerm) (.var kF))) (.mem (.var kF) U))] :=
                  .struct (fun _ hψ => by
                    rcases List.mem_cons.mp hψ with rfl | h1; · exact List.mem_cons_of_mem _ List.mem_cons_self
                    exact h1) (fun _ h => h) (.bExR kF bTerm s _ (v0Cut1 _ hBodyS (v0Use0 hSubS.2)))
                exact v0IffElimBwd (v0Weak1 hInst) (.orR₂ _ _ hExS)
              exact v0ChainIff hBitW' (hBitU.2, hBitU.1) hFwd hBwd) φ
        have hIdU : V0ExtProof Γ2 [φ.substStr Y (idStrDef U (.len U) jVar)] :=
          v0Use (by simp only [Γ2, Γ0, List.mem_cons, true_or, or_true]) (v0Ext_substStr_idLen_iff Y U jVar φ).2
        have hBaseW' : V0ExtProof Γ2 [baseRow W'] := v0IffElimBwd hCongU hIdU
        have hSubId : V0ExtProof [baseRow W'] [(baseRow W').substNum iVar (.var iVar)] :=
          (v0SubstShape iVar (.var iVar) (baseRow W') (baseRow W')
            (sameArithShapeEnv_self [] (baseRow W') (updateEnv NumTerm.var iVar (.var iVar)) NumTerm.var
              fun v _ _ _ _ => by by_cases hv : v = iVar <;> simp [updateEnv, hv])).2
        have hEqFlip : V0ExtProof Γ2 [.eq (.var iVar) (.var z)] :=
          v0Use0 (.basicArith (Γ := [.eq (.var z) (.var iVar)]) (Δ := [.eq (.var iVar) (.var z)])
            (fun _ h => by
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> rfl)
            (fun ρ L h => by
              have he := h (.eq (.var z) (.var iVar)) List.mem_cons_self
              simp only [satArithAtom, NumTerm.evalLen] at he
              exact ⟨_, List.mem_cons_self, by
                simp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (of_decide_eq_true he).symm⟩))
        have hBaseZ : V0ExtProof Γ2 [(baseRow W').substNum iVar (.var z)] :=
          v0CutPair hEqFlip (v0Cut1 (baseRow W') hBaseW' (v0Use0 hSubId))
            (v0SubstEq iVar (.var iVar) (.var z) (baseRow W'))
        exact v0Cut1 _ hBaseZ (v0Use0 hTrW'.2)
    exact soV0ExtSingle (.struct (fun ψ hψ => by
      simp only [Γ0, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, true_or, or_true])
      (fun _ h => h)
      (v0Cut1 _ hMainV0 (v0Use0 (hInvSubstEquiv W' (.add (.var iVar) .one)).2)))
  -- Step 3: Apply `indSigmaB1` at `iVar` with bound `aTerm`, then α-rename `i'` back to `iVar`.
  have hInd : V1Proof L Γ (.bExStr W lenW (inv.substNum iVar aTerm) :: Δ) :=
    .indSigmaB1 rfl iVar aTerm lenW W Z inv sc.hi_L sc.hi_Γ sc.hi_Δ sc.hi_a
      (by dsimp only [lenW, NumTerm.maxVar]; exact Nat.max_lt.mpr ⟨sc.hi_a, sc.hi_b⟩)
      hZ.1 hZ.2.1 (by simp [lenW, NumTerm.hasStrVar, hZ.2.1, hZ.2.2.1]) hZ.2.2.2.1 hZ.2.2.2.2.1
      (Or.inr (hInvHasStr W Z (Ne.symm hZ.2.2.2.2.2.1) hZ.2.1 hZ.2.2.1 hZ.2.2.2.2.2.2.2))
      sc.hW_ab.1 hBase hStep
  refine .cutSigmaB1 W W' lenW (inv.substNum iVar aTerm)
    hW'.1 (by simp [lenW, NumTerm.hasStrVar, hW'.2.1, hW'.2.2.1]) hW'.2.2.2.1
    (fun δ hδ => by
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · have hRowW' : (φ.substStr Y (rowStrDef W (.var iVar) bTerm jVar)).hasStrVar W' = false :=
          sigmaB0Form_hasStrVar_substStr W' Y (rowStrDef W (.var iVar) bTerm jVar) φ
            (Or.inr hW'.2.2.2.2.2.2.2) hW'.2.2.1
            (by simp [rowStrDef, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hW'.2.2.1, Ne.symm hW'.2.2.2.2.2.1])
        simp [bbSOForm, SigmaB1Form.hasStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
          hW'.2.1, hW'.2.2.1, Ne.symm hW'.2.2.2.2.2.1, hRowW']
      · exact hW'.2.2.2.2.1 δ hδ')
    (Or.inr (sigmaB0Form_hasStrVar_substNum W' iVar aTerm inv
      (hInvHasStr W W' (Ne.symm hW'.2.2.2.2.2.1) hW'.2.1 hW'.2.2.1 hW'.2.2.2.2.2.2.2) hW'.2.1))
    (.exchR (Δ₁ := []) _ _ (.weakR (bbSOForm W iVar Y jVar aTerm bTerm φ) hInd)) ?_
  refine .exStrRename W W' lenW (.bAll iVar aTerm (baseRow W)) List.mem_cons_self ?_
  rw [hRenSubInv W' aTerm sc.hW_ab.1]
  have hGoalRen : sigmaB0RenameStr W W' (.bAll iVar aTerm (baseRow W)) =
      .bAll iVar aTerm (baseRow W') := by
    simp only [sigmaB0RenameStr, sigmaB0RenameStr_numTerm_unused W W' aTerm sc.hW_ab.1]; congr 1
    exact sigmaB0RenameStr_substStr_row W W' Y jVar (.var iVar) bTerm φ sc.hW_Yφ.2 rfl sc.hW_ab.2
  rw [hGoalRen]
  have hAlpha : V0ExtProof [.bAll i' aTerm ((baseRow W').substNum iVar (.var i'))]
      [.bAll iVar aTerm (baseRow W')] := by
    let zA := max aTerm.maxVar (max (baseRow W').maxVar (max ((baseRow W').substNum iVar (.var i')).maxVar i')) + 2
    have hTr := v0Ext_substNum_trans_fresh iVar i' zA (baseRow W')
      (by rw [hBaseMax W']; dsimp only [i']; omega) hi'i (by dsimp only [zA]; omega)
    exact .bAllR (Γ := [.bAll i' aTerm ((baseRow W').substNum iVar (.var i'))]) (Δ := [])
      iVar zA aTerm (baseRow W')
      ⟨by dsimp only [zA]; omega, by dsimp only [zA]; omega,
       (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp only [SigmaB0Form.maxVar, zA]; omega),
       (fun _ h => by cases h)⟩
      (.bAllL i' aTerm (.var zA) ((baseRow W').substNum iVar (.var i')) (v0Use0 hTr.1))
  exact soV0ExtSingle (v0Use0 (v0Cut1 _ (hInvSubstEquiv W' aTerm).1 (v0Use0 hAlpha)))

/-- Paired-row string projection extracting the left (`0 .. bTerm-1`) and right (`bTerm .. bTerm+cTerm-1`)
components of row `i` from a flat `BB(Σ^B_1)` witness array `W` of length `aTerm * (bTerm + cTerm)`. -/
def bb1RowLeftDef (W : Nat) (iTerm bTerm cTerm : NumTerm) (jVar : Nat) : SigmaB0StrDef where
  lenTerm := bTerm
  bitVar := jVar
  bitForm := .mem (.add (.mul iTerm (.add bTerm cTerm)) (.var jVar)) W

/-- Right component (`[bTerm .. bTerm + cTerm)`) of row `i` in a flat `BB(Σ^B_1)` witness array `W`. -/
def bb1RowRightDef (W : Nat) (iTerm bTerm cTerm : NumTerm) (jVar : Nat) : SigmaB0StrDef where
  lenTerm := cTerm
  bitVar := jVar
  bitForm := .mem (.add (.mul iTerm (.add bTerm cTerm)) (.add bTerm (.var jVar))) W

/-- Second-order `BB(Σ^B_1)` collection target formula for a `Σ^B_1` matrix `∃U (|U|=cTerm), φ(i, Y, U)`:
packs both `(Y_i, U_i)` into a single witness string `W` of length `aTerm * (bTerm + cTerm)`. -/
def bb1SOForm (W iVar P jVar : Nat) (aTerm bTerm cTerm : NumTerm) (φPair : SigmaB0Form) : SigmaB1Form :=
  bbSOForm W iVar P jVar aTerm (.add bTerm cTerm) φPair

/-- **Second-Order `V¹ ⊢ BB(Σ^B_1)` Corollary (`v1_proves_bbSigmaB1`):**
For any `Σ^B_1` predicate `∃U (|U|=cTerm), φ(i, Y, U)` encoded on paired witnesses `P` of length
`bTerm + cTerm`, `V¹` syntactically proves the `BB(Σ^B_1)` collection rule by direct reduction to
`v1_proves_bbSigmaB0` over the sum-length row width `bTerm + cTerm`. -/
def v1_proves_bbSigmaB1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    {W iVar P jVar : Nat} {aTerm bTerm cTerm : NumTerm} {φPair : SigmaB0Form}
    (sc : SOBB0SideCond L Γ Δ W iVar P jVar aTerm (.add bTerm cTerm) φPair)
    (hPrem : V1Proof L (.lt (.var iVar) aTerm :: Γ) (.bExStr P (.add bTerm cTerm) φPair :: Δ)) :
    V1Proof L Γ (bb1SOForm W iVar P jVar aTerm bTerm cTerm φPair :: Δ) :=
  v1_proves_bbSigmaB0 sc hPrem

/-- Level tag for second-order Bounded Replacement extensions `V⁰ + BB(Σ^B_i)`. -/
inductive V0BBLevel : Type where
  | bbB0
  | bbB1
  deriving DecidableEq, Repr

/-- **Second-Order Bounded Replacement Sequent Calculus `V⁰ + BB(Σ^B_i)` (`i ∈ {0, 1}`):**
Extends `V0CalcProof` (`V⁰`) with the second-order Bounded Replacement inference rule `bbRule`
(and at level `bbB1`, paired-witness `bb1Rule`), structural rules, and `Σ^B_0`/`Σ^B_1`-cuts. -/
inductive V0BBProof (lvl : V0BBLevel) :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0Calc {L Γ Δ} : V0CalcProof L Γ Δ → V0BBProof lvl L Γ Δ
  | bbRule {L Γ Δ} {W iVar Y jVar : Nat} {aTerm bTerm : NumTerm} {φ : SigmaB0Form}
      (sc : SOBB0SideCond L Γ Δ W iVar Y jVar aTerm bTerm φ) :
      V0BBProof lvl L (.lt (.var iVar) aTerm :: Γ) (.bExStr Y bTerm φ :: Δ) →
      V0BBProof lvl L Γ (bbSOForm W iVar Y jVar aTerm bTerm φ :: Δ)
  | bb1Rule {L Γ Δ} {W iVar P jVar : Nat} {aTerm bTerm cTerm : NumTerm} {φPair : SigmaB0Form}
      (hlvl : lvl = .bbB1)
      (sc : SOBB0SideCond L Γ Δ W iVar P jVar aTerm (.add bTerm cTerm) φPair) :
      V0BBProof lvl L (.lt (.var iVar) aTerm :: Γ) (.bExStr P (.add bTerm cTerm) φPair :: Δ) →
      V0BBProof lvl L Γ (bb1SOForm W iVar P jVar aTerm bTerm cTerm φPair :: Δ)
  | weakLen {L Γ Δ} (p : Nat × NumTerm) : V0BBProof lvl L Γ Δ → V0BBProof lvl (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) : V0BBProof lvl L Γ Δ → V0BBProof lvl L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) : V0BBProof lvl L Γ Δ → V0BBProof lvl L Γ (δ :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      V0BBProof lvl L Γ (.s0 φ :: Δ) → V0BBProof lvl L (φ :: Γ) Δ → V0BBProof lvl L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false) (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      V0BBProof lvl L Γ (.bExStr Y t φ :: Δ) →
      V0BBProof lvl ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ → V0BBProof lvl L Γ Δ

/-- Shorthand for `V⁰ + BB(Σ^B_0)`. -/
abbrev V0BB0Proof := V0BBProof .bbB0

/-- Shorthand for `V⁰ + BB(Σ^B_1)`. -/
abbrev V0BB1Proof := V0BBProof .bbB1

/-- Syntactic inclusion `V⁰ ⊆ V⁰ + BB(Σ^B_0)`. -/
def v0Calc_to_v0BB0 {L Γ Δ} (p : V0CalcProof L Γ Δ) : V0BB0Proof L Γ Δ := .ofV0Calc p

/-- Syntactic inclusion `V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1)`. -/
def v0BB0_to_v0BB1 : ∀ {L Γ Δ}, V0BB0Proof L Γ Δ → V0BB1Proof L Γ Δ
  | _, _, _, .ofV0Calc p => .ofV0Calc p
  | _, _, _, .bbRule sc p => .bbRule sc (v0BB0_to_v0BB1 p)
  | _, _, _, .bb1Rule hlvl _ _ => False.elim (by cases hlvl)
  | _, _, _, .weakLen x p => .weakLen x (v0BB0_to_v0BB1 p)
  | _, _, _, .weakL φ p => .weakL φ (v0BB0_to_v0BB1 p)
  | _, _, _, .weakR δ p => .weakR δ (v0BB0_to_v0BB1 p)
  | _, _, _, .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0BB0_to_v0BB1 p1) (v0BB0_to_v0BB1 p2)
  | _, _, _, .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (v0BB0_to_v0BB1 p1) (v0BB0_to_v0BB1 p2)
private def v0Calc_to_v1 : ∀ {L Γ Δ}, V0CalcProof L Γ Δ → V1Proof L Γ Δ
  | _, _, _, .ofV0 p => .ofV0 p
  | _, _, _, .ofV0Ext p => .ofV0Ext p
  | _, _, _, .lenAx X t hL => .lenAx X t hL
  | _, _, _, .weakLen x p => .weakLen x (v0Calc_to_v1 p)
  | _, _, _, .weakL φ p => .weakL φ (v0Calc_to_v1 p)
  | _, _, _, .weakR δ p => .weakR δ (v0Calc_to_v1 p)
  | _, _, _, .contrL φ p => .contrL φ (v0Calc_to_v1 p)
  | _, _, _, .contrR δ p => .contrR δ (v0Calc_to_v1 p)
  | _, _, _, .exchL φ ψ p => .exchL φ ψ (v0Calc_to_v1 p)
  | _, _, _, .exchR δ₁ δ₂ p => .exchR δ₁ δ₂ (v0Calc_to_v1 p)
  | _, _, _, .comp Y t φ x hx hYt hYφ => .comp Y t φ x hx hYt hYφ
  | _, _, _, .exStrR Y t φ F hlen hMem => .exStrR Y t φ F hlen (v0Calc_to_v1 hMem)
  | _, _, _, .exStrRename Y Z t φ hL p => .exStrRename Y Z t φ hL (v0Calc_to_v1 p)
  | _, _, _, .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0Calc_to_v1 p1) (v0Calc_to_v1 p2)
  | _, _, _, .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (v0Calc_to_v1 p1) (v0Calc_to_v1 p2)
  | _, _, _, .numOnesAx hT _ _ _ _ _ _ _ => False.elim (by cases hT)
  | _, _, _, .bfvAx hT _ _ _ => False.elim (by cases hT)
  | _, _, _, .indSigmaB1 hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False.elim (by cases hT)

/-- **Syntactic Proof Translation `V⁰ + BB(Σ^B_i) ⊆ V¹` (`i ∈ {0, 1}`):**
Every derivation in `V0BBProof lvl` compiles directly into a syntactic `V1Proof` derivation by
expanding `bbRule`/`bb1Rule` via `v1_proves_bbSigmaB0`/`v1_proves_bbSigmaB1`. -/
def v0BBProof_to_v1 {lvl : V0BBLevel} : ∀ {L Γ Δ}, V0BBProof lvl L Γ Δ → V1Proof L Γ Δ
  | _, _, _, .ofV0Calc p => v0Calc_to_v1 p
  | _, _, _, .bbRule sc p => v1_proves_bbSigmaB0 sc (v0BBProof_to_v1 p)
  | _, _, _, .bb1Rule _ sc p => v1_proves_bbSigmaB1 sc (v0BBProof_to_v1 p)
  | _, _, _, .weakLen x p => .weakLen x (v0BBProof_to_v1 p)
  | _, _, _, .weakL φ p => .weakL φ (v0BBProof_to_v1 p)
  | _, _, _, .weakR δ p => .weakR δ (v0BBProof_to_v1 p)
  | _, _, _, .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0BBProof_to_v1 p1) (v0BBProof_to_v1 p2)
  | _, _, _, .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (v0BBProof_to_v1 p1) (v0BBProof_to_v1 p2)

/-- Standard two-sorted soundness of `V0BBProof lvl`. -/
theorem v0BBProof_sound {lvl : V0BBLevel} {L Γ Δ} (π : V0BBProof lvl L Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ :=
  secondOrderProof_sound (v0BBProof_to_v1 π) ρ σ

/-! ## Section 4: Exact Prenex Normal Form Equivalence via Bounded Replacement -/
private theorem weakenRelForm_relBBPremise {ctx : Nat} (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    weakenRelForm (relBBPremise a b φ) =
      .allSharp (weakenRelTerm a) (.exB (weakenRelTerm2 b) (φ.rename (liftRen (liftRen Fin.succ)))) := by
  simp only [weakenRelForm, relBBPremise, RelBussForm.rename, weakenRelTerm2, weakenRelTerm,
    relTerm_rename_rename]; rfl

/-- **Converse of Bounded Replacement (`relPV1BB_proves_bb_converse`):**
Even without invoking `bbAx`, `RelPV1BBProof lvl` syntactically derives the reverse implication
`[relBBConclusion a b φ] ⊢ [relBBPremise a b φ]` for every formula `φ` (extracting entry `[w]_i`
from any witness array `w`). -/
def relPV1BB_proves_bb_converse {lvl : RelBBLevel} {ctx : Nat}
    (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelPV1BBProof lvl ctx [relBBConclusion a b φ] [relBBPremise a b φ] := by
  refine .exBL [] [relBBPremise a b φ] (relBBBound a b) (.allSharp (weakenRelTerm a) (relBBEntryBody a b φ)) ?_
  simp only [List.map_cons, List.map_nil]; rw [weakenRelForm_relBBPremise]
  refine .allSharpR _ [] (weakenRelTerm a) _ ?_
  let Γ2 : List (RelBussForm (ctx + 2)) :=
    .le (.var 0) (relBitLenTerm (weakenRelTerm2 a)) ::
    .le (.var 1) (weakenRelTerm2 (relBBBound a b)) ::
    weakenRelForm (.allSharp (weakenRelTerm a) (relBBEntryBody a b φ)) :: []
  have hAllW : weakenRelForm (.allSharp (weakenRelTerm a) (relBBEntryBody a b φ)) =
      .allSharp (weakenRelTerm2 a)
        (.conj (.le (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 2) (.var 0)) (weakenRelTerm3 b))
          (φ.subst (relSubstTwoShift (r := 3)
            (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 2) (.var 0)) (.var 0)))) := by
    simp only [weakenRelForm, relBBEntryBody, RelBussForm.rename, weakenRelTerm2, weakenRelTerm3,
      weakenRelTerm, relBBEntry_rename, relForm_rename_subst, relTerm_rename_rename]
    congr 1; congr 1; congr 1; funext ⟨kv, hkv⟩
    cases kv with
    | zero => simp only [relSubstTwoShift, relBBEntry_rename, relTerm_rename_rename]; rfl
    | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  let target : RelBussForm (ctx + 2) := .exB (weakenRelTerm2 b) (φ.rename (liftRen (liftRen Fin.succ)))
  have hPerm : List.Perm Γ2
      (weakenRelForm (.allSharp (weakenRelTerm a) (relBBEntryBody a b φ)) ::
        .le (.var 0) (relBitLenTerm (weakenRelTerm2 a)) ::
        .le (.var 1) (weakenRelTerm2 (relBBBound a b)) :: []) :=
    (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  refine .exchangeL [target] hPerm.symm ?_
  rw [hAllW]
  refine .allSharpL _ [target] (weakenRelTerm2 a) (.var 0) _
    (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_
  let e2 : RelPV1Term (ctx + 2) := relBBEntry (weakenRelTerm2 b) (weakenRelTerm2 a) (.var 1) (.var 0)
  have hSub : (RelBussForm.conj
      (.le (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 2) (.var 0)) (weakenRelTerm3 b))
      (φ.subst (relSubstTwoShift (r := 3)
        (relBBEntry (weakenRelTerm3 b) (weakenRelTerm3 a) (.var 2) (.var 0)) (.var 0)))).subst
      (relSubstOne (.var 0)) =
      .conj (.le e2 (weakenRelTerm2 b)) (φ.subst (relSubstTwoShift (r := 2) e2 (.var 0))) := by
    simp only [RelBussForm.subst, relBBEntry_subst, relForm_subst_subst, e2,
      weakenRelTerm3, relTerm_subst_weakenOne]
    congr 1; congr 1; funext ⟨kv, hkv⟩
    cases kv with
    | zero => simp only [relSubstTwoShift, relBBEntry_subst, relTerm_subst_weakenOne]; rfl
    | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  rw [hSub]
  refine .conjL _ [target] _ _ ?_
  refine .exBR _ [] (weakenRelTerm2 b) e2 _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_
  have hSubTarget : (φ.rename (liftRen (liftRen Fin.succ))).subst (relSubstOne e2) =
      φ.subst (relSubstTwoShift (r := 2) e2 (.var 0)) := by
    rw [relForm_subst_rename]; congr 1; funext ⟨kv, hkv⟩
    cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
  rw [hSubTarget]; exact .ax _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

/-- **Syntactic Prenex Equivalence (`relPV1BB_prenex_equiv`):**
In `PV₁(α) + BB(Σ^b_i(α))` (`i ∈ {0, 1}`), the sharply-bounded universal quantifier commutes with
the bounded existential quantifier (`∀i ≤ |a|, ∃x ≤ b, φ(i, x)` is syntactically inter-derivable
with the prenex `Σ^b_1(α)` formula `∃w ≤ smash (s1 a) b, ∀i ≤ |a|, [w]_i ≤ b ∧ φ(i, [w]_i)`). -/
def relPV1BB_prenex_equiv {lvl : RelBBLevel} {ctx : Nat}
    (a b : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) (hok : lvl.Allows φ) :
    RelPV1BBProof lvl ctx [relBBPremise a b φ] [relBBConclusion a b φ] ×
    RelPV1BBProof lvl ctx [relBBConclusion a b φ] [relBBPremise a b φ] :=
  (.bbAx a b φ hok, relPV1BB_proves_bb_converse a b φ)

/-- Strict `Σ^b_1(α)` prenex normal form AST: formulas generated from `Σ^b_0(α)` by `∧`, `∨`,
bounded existential quantification, and sharply-bounded universal quantification over bounded
existentials (the exact syntactic scope of `BB(Σ^b_1(α))`, Cook–Thapen 2006, §2). -/
inductive PrenexSharpSigma1b : Nat → Type where
  | base {ctx : Nat} (φ : RelBussForm ctx) (hφ : IsRelSigma0b φ = true) : PrenexSharpSigma1b ctx
  | conj {ctx : Nat} (φ ψ : PrenexSharpSigma1b ctx) : PrenexSharpSigma1b ctx
  | disj {ctx : Nat} (φ ψ : PrenexSharpSigma1b ctx) : PrenexSharpSigma1b ctx
  | exB {ctx : Nat} (b : RelPV1Term ctx) (φ : PrenexSharpSigma1b (ctx + 1)) : PrenexSharpSigma1b ctx
  | allSharpBB {ctx : Nat} (a b : RelPV1Term ctx) (φ : PrenexSharpSigma1b (ctx + 2)) :
      PrenexSharpSigma1b ctx

/-- Verbatim `RelBussForm` interpretation of `PrenexSharpSigma1b` (with `∀i ≤ |a| ∃x ≤ b`). -/
def PrenexSharpSigma1b.toRelBussForm : ∀ {ctx : Nat}, PrenexSharpSigma1b ctx → RelBussForm ctx
  | _, .base φ _ => φ
  | _, .conj φ ψ => .conj φ.toRelBussForm ψ.toRelBussForm
  | _, .disj φ ψ => .disj φ.toRelBussForm ψ.toRelBussForm
  | _, .exB b φ => .exB b φ.toRelBussForm
  | _, .allSharpBB a b φ => relBBPremise a b φ.toRelBussForm

/-- Prenex `Σ^b_1(α)` normal form obtained by rewriting every `allSharpBB` node via `BB(Σ^b_1(α))`. -/
def PrenexSharpSigma1b.toPrenexSigma1b : ∀ {ctx : Nat}, PrenexSharpSigma1b ctx → RelBussForm ctx
  | _, .base φ _ => φ
  | _, .conj φ ψ => .conj φ.toPrenexSigma1b ψ.toPrenexSigma1b
  | _, .disj φ ψ => .disj φ.toPrenexSigma1b ψ.toPrenexSigma1b
  | _, .exB b φ => .exB b φ.toPrenexSigma1b
  | _, .allSharpBB a b φ => relBBConclusion a b φ.toPrenexSigma1b

/-- Every compiled `PrenexSharpSigma1b.toPrenexSigma1b` formula is strictly `Σ^b_1(α)`
(`IsRelSigma1b = true`). -/
theorem PrenexSharpSigma1b.isRelSigma1b_toPrenex :
    ∀ {ctx : Nat} (F : PrenexSharpSigma1b ctx), IsRelSigma1b F.toPrenexSigma1b = true
  | _, .base φ hφ => isRelSigma1b_of_isRelSigma0b hφ
  | _, .conj φ ψ => by
      simp only [toPrenexSigma1b, IsRelSigma1b, φ.isRelSigma1b_toPrenex, ψ.isRelSigma1b_toPrenex]; rfl
  | _, .disj φ ψ => by
      simp only [toPrenexSigma1b, IsRelSigma1b, φ.isRelSigma1b_toPrenex, ψ.isRelSigma1b_toPrenex]; rfl
  | _, .exB _ φ => by simp only [toPrenexSigma1b, IsRelSigma1b, φ.isRelSigma1b_toPrenex]
  | _, .allSharpBB a b φ => isRelSigma1b_relBBConclusion a b _ φ.isRelSigma1b_toPrenex
private def relPV1BB_liftAllSharpExB {lvl : RelBBLevel} {ctx : Nat}
    (a b : RelPV1Term ctx) (φ ψ : RelBussForm (ctx + 2))
    (h : RelPV1BBProof lvl (ctx + 2) [φ] [ψ]) :
    RelPV1BBProof lvl ctx [relBBPremise a b φ] [relBBPremise a b ψ] := by
  refine .allSharpR [relBBPremise a b φ] [] a _ ?_
  simp only [List.map_cons, List.map_nil]; rw [weakenRelForm_relBBPremise]
  refine .exchangeL _ (List.Perm.swap _ _ _) ?_
  refine .allSharpL _ _ (weakenRelTerm a) (.var 0) _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_
  have hSub : (RelBussForm.exB (weakenRelTerm2 b) (φ.rename (liftRen (liftRen Fin.succ)))).subst
      (relSubstOne (.var 0)) = .exB (weakenRelTerm b) φ := by
    simp only [RelBussForm.subst, weakenRelTerm2, relTerm_subst_weakenOne, relForm_subst_rename]; congr 1
    have hid : (liftRelSubst (relSubstOne (.var 0 : RelPV1Term (ctx + 1))) ∘
        liftRen (liftRen (Fin.succ : Fin ctx → Fin (ctx + 1)))) = RelPV1Term.var := by
      funext ⟨kv, hkv⟩
      cases kv with | zero => rfl | succ kv' => cases kv' with | zero => rfl | succ j => rfl
    rw [hid]; exact relForm_subst_id φ
  rw [hSub]
  refine .exBL _ _ (weakenRelTerm b) φ ?_
  have hExW : weakenRelForm (.exB (weakenRelTerm b) ψ) =
      .exB (weakenRelTerm2 b) (ψ.rename (liftRen Fin.succ)) := rfl
  simp only [List.map_cons, List.map_nil]; rw [hExW]
  refine .exBR _ [] (weakenRelTerm2 b) (.var 0) _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_
  have hSubPsi : (ψ.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = ψ := by
    rw [relForm_subst_rename]
    have hid : (relSubstOne (.var 0 : RelPV1Term (ctx + 2)) ∘
        liftRen (Fin.succ : Fin (ctx + 1) → Fin (ctx + 2))) = RelPV1Term.var := by
      funext ⟨kv, hkv⟩; cases kv with | zero => rfl | succ j => rfl
    rw [hid]; exact relForm_subst_id ψ
  rw [hSubPsi]; exact .weakenL _ _ _ (.exchangeL _ (List.Perm.swap _ _ _) (.weakenL _ _ _ h))

/-- **Prenex Normal Form Equivalence Theorem (`sharpClosedSigma1b_prenex_normal_form`):**
Every `PrenexSharpSigma1b` formula `F` (allowing arbitrary `∀i ≤ |a| ∃x ≤ b` alternations closed
under `∧, ∨, ∃x ≤ b`) is syntactically inter-derivable in `PV₁(α) + BB(Σ^b_1(α))` with its strict
`Σ^b_1(α)` prenex normal form `F.toPrenexSigma1b`. -/
def sharpClosedSigma1b_prenex_normal_form :
    ∀ {ctx : Nat} (F : PrenexSharpSigma1b ctx),
      PV1AlphaBB1Proof ctx [F.toRelBussForm] [F.toPrenexSigma1b] ×
      PV1AlphaBB1Proof ctx [F.toPrenexSigma1b] [F.toRelBussForm]
  | _, .base φ _ =>
      let a := RelPV1BBProof.ax [φ] [φ] φ List.mem_cons_self List.mem_cons_self; (a, a)
  | _, .conj φ ψ =>
      let (f1, b1) := sharpClosedSigma1b_prenex_normal_form φ
      let (f2, b2) := sharpClosedSigma1b_prenex_normal_form ψ
      (.conjL [] _ _ _ (.conjR _ [] _ _ (.exchangeL _ (List.Perm.swap _ _ _) (.weakenL _ _ _ f1)) (.weakenL _ _ _ f2)),
       .conjL [] _ _ _ (.conjR _ [] _ _ (.exchangeL _ (List.Perm.swap _ _ _) (.weakenL _ _ _ b1)) (.weakenL _ _ _ b2)))
  | _, .disj φ ψ =>
      let (f1, b1) := sharpClosedSigma1b_prenex_normal_form φ
      let (f2, b2) := sharpClosedSigma1b_prenex_normal_form ψ
      (.disjL [] _ _ _ (.disjR _ [] _ _ (.exchangeR _ (List.Perm.swap _ _ _) (.weakenR _ _ _ f1)))
          (.disjR _ [] _ _ (.weakenR _ _ _ f2)),
       .disjL [] _ _ _ (.disjR _ [] _ _ (.exchangeR _ (List.Perm.swap _ _ _) (.weakenR _ _ _ b1)))
          (.disjR _ [] _ _ (.weakenR _ _ _ b2)))
  | ctx, .exB b φ =>
      let (f1, b1) := sharpClosedSigma1b_prenex_normal_form φ
      let mkEx : ∀ (p q : RelBussForm (ctx + 1)), PV1AlphaBB1Proof (ctx + 1) [p] [q] →
          PV1AlphaBB1Proof ctx [.exB b p] [.exB b q] := fun p q h => by
        refine .exBL [] [.exB b q] b p ?_
        simp only [List.map_cons, List.map_nil]
        change PV1AlphaBB1Proof (ctx + 1) _ [.exB (weakenRelTerm b) (q.rename (liftRen Fin.succ))]
        refine .exBR _ [] (weakenRelTerm b) (.var 0) _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_
        have hSub : (q.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = q := by
          rw [relForm_subst_rename]
          have hid : (relSubstOne (.var 0 : RelPV1Term (ctx + 1)) ∘
              liftRen (Fin.succ : Fin ctx → Fin (ctx + 1))) = RelPV1Term.var := by
            funext ⟨kv, hkv⟩; cases kv with | zero => rfl | succ j => rfl
          rw [hid]; exact relForm_subst_id q
        rw [hSub]; exact .weakenL _ _ _ h
      (mkEx _ _ f1, mkEx _ _ b1)
  | _, .allSharpBB a b φ =>
      let (f1, b1) := sharpClosedSigma1b_prenex_normal_form φ
      let hPremFwd := relPV1BB_liftAllSharpExB a b _ _ f1
      let hPremBwd := relPV1BB_liftAllSharpExB a b _ _ b1
      let hBB := relPV1BB_prenex_equiv (lvl := .bb1) a b φ.toPrenexSigma1b φ.isRelSigma1b_toPrenex
      (.cut [relBBPremise a b φ.toRelBussForm] [relBBConclusion a b φ.toPrenexSigma1b]
          (relBBPremise a b φ.toPrenexSigma1b) (by simp only [relBBPremise, IsRelSigma1b, φ.isRelSigma1b_toPrenex])
          (.exchangeR _ (List.Perm.swap _ _ _) (.weakenR _ _ _ hPremFwd))
          (.exchangeL _ (List.Perm.swap _ _ _) (.weakenL _ _ _ hBB.1)),
       .cut [relBBConclusion a b φ.toPrenexSigma1b] [relBBPremise a b φ.toRelBussForm]
          (relBBPremise a b φ.toPrenexSigma1b) (by simp only [relBBPremise, IsRelSigma1b, φ.isRelSigma1b_toPrenex])
          (.exchangeR _ (List.Perm.swap _ _ _) (.weakenR _ _ _ hBB.2))
          (.exchangeL _ (List.Perm.swap _ _ _) (.weakenL _ _ _ hPremBwd)))

/-- **Second-Order Prenex Normal Form Equivalence (`so_prenex_normal_form_iff_bb`):**
For any `Σ^B_0` formula `φ(i, Y)` with standard freshness, the bounded-replacement collection
formula `∃W (|W| = a * b), ∀i < a, φ(i, W^{[i]})` is semantically equivalent to the non-prenex
`∀i < a, ∃Y (|Y| = b), φ(i, Y)` (and syntactically derivable from it in `V⁰ + BB(Σ^B_0)`). -/
theorem so_prenex_normal_form_iff_bb (W iVar Y jVar : Nat) (aTerm bTerm : NumTerm)
    (φ : SigmaB0Form)
    (hWa : aTerm.hasStrVar W = false) (hWb : bTerm.hasStrVar W = false)
    (hWφ : W = Y ∨ φ.hasStrVar W = false)
    (hij : iVar < jVar) (hbj : bTerm.maxVar < jVar) (hib : bTerm.maxVar < iVar)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1 ρ σ (bbSOForm W iVar Y jVar aTerm bTerm φ) ↔
      ∀ i < aTerm.eval ρ σ, ∃ y : Word, y.length = bTerm.eval ρ σ ∧
        satSigmaB0 (updateEnv ρ iVar i) (updateEnv σ Y y) φ = true := by
  rw [satSigmaB1_bbSOForm W iVar Y jVar aTerm bTerm φ hWa hWb hWφ hij hbj hib ρ σ]; constructor
  · rintro ⟨w, _, hw⟩ i hi
    exact ⟨evalRowWord w i (bTerm.eval ρ σ), evalRowWord_length w i _, hw i hi⟩
  · intro hall
    let a := aTerm.eval ρ σ
    let b := bTerm.eval ρ σ
    have hChoice : ∀ i : Fin a, ∃ y : Word, y.length = b ∧
        satSigmaB0 (updateEnv ρ iVar i.val) (updateEnv σ Y y) φ = true :=
      fun i => hall i.val i.isLt
    choose rowOf hRowLen hRowSat using hChoice
    let w : Word := (List.range (a * b)).map fun pos =>
      if h : pos / b < a then OracleCircuit.lookup (rowOf ⟨pos / b, h⟩) (pos % b) else false
    refine ⟨w, by simp [w, a, b], fun i hi => ?_⟩
    have hRowEq : evalRowWord w i b = rowOf ⟨i, hi⟩ := by
      apply List.ext_getElem
      · rw [evalRowWord_length, hRowLen ⟨i, hi⟩]
      · intro j hj1 hj2
        rw [evalRowWord_length] at hj1
        have hpos : i * b + j < a * b := by
          have h1 : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j) hj1
        have hdiv : (i * b + j) / b = i := by
          rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hj1, Nat.add_zero]
        have hmod : (i * b + j) % b = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1]
        simp only [evalRowWord, List.getElem_map, List.getElem_range, OracleCircuit.lookup, w,
          List.getElem?_map, List.getElem?_range hpos, Option.map_some, Option.getD_some,
          hdiv, hmod, List.getElem?_eq_getElem hj2, show i < a from hi, dite_true]
    change satSigmaB0 (updateEnv ρ iVar i) (updateEnv σ Y (evalRowWord w i b)) φ = true
    rw [hRowEq]; exact hRowSat ⟨i, hi⟩

end PNP.CookThapenReplacement
