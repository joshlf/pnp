/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1FregeReflection

/-!
# Cook–Nguyen Chapter X §3: Internal `VNC¹` Reflection Proof (`VNC¹ ⊢ RFN(NC¹-Frege)` & `VNC¹ ⊢ RFN(Frege)`)

This module proves the two-sorted bounded-arithmetic reflection principles for logarithmic-depth
(`NC¹`-Frege) and unrestricted propositional Frege proofs inside `VNC¹ = V⁰ + BFV`:

1. **Syntactic `nc1ValidCode` Extractors & `nc1BFVSpec` Semantics (`Section 1`):**
   - Extracts bounded bounds, unique node tags, atom left-child propagation, rule checks, and
     final-step CNF invariants from `nc1ValidCode` via `sameShapeRaw_clean`.
   - Evaluates `bfvTapMJ` (`r = 0, 1` vs `r ≥ 2`) and `bfvNodeMJ` (`bfvGateForm`) for `nc1BFVSpec`
     across all six heap tags (`Top`, `Bot`, `Var`, `Neg`, `And`, `Or`), lifted to arbitrary terms
     via `v0LetVar`.
2. **Atom Propagation, Implication Shorthand, & `nc1IsoCheck` Soundness (`Section 2`):**
   - Proves `nc1Val` invariance for `Top`/`Bot`/`Var` by `Σ^B_0`-induction over `q ≤ 2 * vA`,
     and proves `nc1IsoCheck slot t t₁ r₁ t₂ r₂ → (nc1Val t₁ r₁ ↔ nc1Val t₂ r₂)` by `Σ^B_0`-induction
     over `q ≤ 4 * vA`.
3. **Rule-by-Rule Step Soundness & Balanced CNF Contradiction (`Section 3`):**
   - Verifies all 13 `FregeAxiom` schemas and Modus Ponens (`0 ≤ t < vM`), propagates truth from
     `pktSatCNF` up each clause `balOr` tree and the outer `balAnd` spine, and contradicts
     `nc1At t 1 nsNeg`, establishing `vnc1_proves_nc1_frege_reflection` and
     `vnc1_proves_frege_reflection`.
-/

namespace PNP.VNC1FregeReflection

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.VTC0PKTReflection hiding v0W v0Cut0 v0Cut1 v0AndL
  v0mem_nil v0mem_cons v0InHead v0InTail
open PNP.VNC1ToFregeTranslation
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)

/-! ## Section 1: Tactical Combinators, `nc1ValidCode` Extractors, & `nc1BFVSpec` Semantics -/

private theorem v0mem_nil' {l : List SigmaB0Form} : ∀ φ ∈ ([] : List SigmaB0Form), φ ∈ l :=
  fun _ h => nomatch h

private theorem v0mem_cons' {a : SigmaB0Form} {l₁ l₂ : List SigmaB0Form} (ha : a ∈ l₂)
    (hl : ∀ x ∈ l₁, x ∈ l₂) : ∀ x ∈ (a :: l₁), x ∈ l₂ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

private theorem v0InHead' {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail' {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l := .tail b h

local macro "v0step1" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead'
  | assumption
  | refine v0InTail' ?_))
local macro "v0lhs1" : tactic => `(tactic| (first | exact v0mem_nil' | refine v0mem_cons' ?_ ?_))
local macro "v0lhs8" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step8" : tactic => `(tactic| (
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1))
/-- Boolean value predicate `nc1Val t m`: bit `(m * nvM + t)` of `sBFV = 40`. -/
def nc1Val (t m : NumTerm) : SigmaB0Form :=
  mem2D sBFV (.var nvM) m t

local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp,
    v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D, nc1Val, nc1At]
  try v0lhs8; try v0lhs8; try v0lhs8
  all_goals (try intro _ _)
  try v0step8; try v0step8; try v0step8; try v0step8; try v0step8; try v0step8))

local macro "v0m" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- Arithmetic shape congruence for `nc1Val`. -/
theorem sameShape_nc1Val {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {t₁ t₂ m₁ m₂ : NumTerm}
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1Val t₁ m₁) (nc1Val t₂ m₂) :=
  mem2D_shape sBFV hM hm ht

/-- Arithmetic shape congruence for `nc1At`. -/
theorem sameShape_nc1At {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (X : Nat)
    {t₁ t₂ m₁ m₂ : NumTerm}
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1At t₁ m₁ X) (nc1At t₂ m₂ X) :=
  mem2D_shape X hM hm ht

/-- Arithmetic shape congruence for `nc1IsImp`. -/
theorem sameShape_nc1IsImp {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {t₁ t₂ m₁ m₂ : NumTerm}
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvA) = evalSub s₂ ρ L (.var nvA))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1IsImp t₁ m₁) (nc1IsImp t₂ m₂) := by
  dsimp only [nc1IsImp, andListForm]
  refine ⟨fun ρ L hC => by
      have hm' := hm ρ L hC; have hA' := hA ρ L hC
      change evalSub s₁ ρ L m₁ * (numConst 4).evalLen _ L <
          evalSub s₁ ρ L (.var nvA) + evalSub s₁ ρ L (.var nvA) ↔
        evalSub s₂ ρ L m₂ * (numConst 4).evalLen _ L <
          evalSub s₂ ρ L (.var nvA) + evalSub s₂ ρ L (.var nvA)
      rw [hm', hA', numConst_evalLen, numConst_evalLen],
    sameShape_nc1At nsOr hM ht hm,
    sameShape_nc1At nsNeg hM ht fun ρ L hC => by
      change evalSub s₁ ρ L m₁ + evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂ + evalSub s₂ ρ L m₂
      rw [hm ρ L hC]⟩

private theorem numTerm_substNum_unused {x : Nat} (s : NumTerm) :
    ∀ t : NumTerm, numTermHasVar x t = false → t.substNum x s = t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var y, h => by
      dsimp only [numTermHasVar] at h
      have hne : y ≠ x := fun heq => by rw [heq] at h; simp at h
      simp [NumTerm.substNum, hne]
  | .add a b, h | .mul a b, h => by
      rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
      simp only [NumTerm.substNum, numTerm_substNum_unused s a ha,
        numTerm_substNum_unused s b hb]

/-- Arithmetic shape congruence for `nc1AtomVal`. -/
theorem sameShape_nc1AtomVal {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {t₁ t₂ m₁ m₂ : NumTerm}
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false)
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1AtomVal t₁ m₁) (nc1AtomVal t₂ m₂) := by
  dsimp only [nc1AtomVal]
  refine ⟨sameShape_nc1At nsTop hM ht hm, ⟨sameShape_nc1At nsVar hM ht hm, ?_⟩⟩
  refine ⟨hN, fun sv => ?_⟩
  have hno19 : ∀ (q₁ q₂ : NumTerm), numTermHasVar 19 q₁ = false → numTermHasVar 19 q₂ = false →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂) →
      ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv s₁ 19 sv) ρ L q₁ = evalSub (updateEnv s₂ 19 sv) ρ L q₂ := by
    intro q₁ q₂ h1 h2 hq ρ L hC
    have hq' := hq ρ L hC
    clear hq
    have hc : ∀ (s : Nat → NumTerm) (q : NumTerm), numTermHasVar 19 q = false →
        evalSub (updateEnv s 19 sv) ρ L q = evalSub s ρ L q := by
      intro s q hq0
      induction q with
      | zero | one | len _ => rfl
      | var y =>
          dsimp only [numTermHasVar] at hq0
          have hy : y ≠ 19 := fun h => by rw [h] at hq0; simp at hq0
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hy]
      | add a b iha ihb =>
          rcases Bool.or_eq_false_iff.mp hq0 with ⟨ha, hb⟩
          change evalSub (updateEnv s 19 sv) ρ L a + evalSub (updateEnv s 19 sv) ρ L b =
            evalSub s ρ L a + evalSub s ρ L b
          rw [iha ha, ihb hb]
      | mul a b iha ihb =>
          rcases Bool.or_eq_false_iff.mp hq0 with ⟨ha, hb⟩
          change evalSub (updateEnv s 19 sv) ρ L a * evalSub (updateEnv s 19 sv) ρ L b =
            evalSub s ρ L a * evalSub s ρ L b
          rw [iha ha, ihb hb]
    rw [hc s₁ q₁ h1, hc s₂ q₂ h2]; exact hq'
  refine ⟨⟨rfl, fun ρ L hC => ?_⟩,
    ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]⟩⟩
  have hm' := hno19 m₁ m₂ hm19₁ hm19₂ hm ρ L hC
  have hM' := hno19 (.var nvM) (.var nvM) rfl rfl hM ρ L hC
  have ht' := hno19 t₁ t₂ ht19₁ ht19₂ ht ρ L hC
  have hN' := hno19 (.var nvN) (.var nvN) rfl rfl hN ρ L hC
  dsimp only [evalSub, NumTerm.evalLen] at hm' hM' ht' hN' ⊢
  rw [hm', hM', ht', hN', updateEnv_same, updateEnv_same]

/-- Arithmetic-atom equality transfers `nc1Val t₁ m₁` to `nc1Val t₂ m₂` in `V⁰`. -/
def v0_nc1Val_eqCong (t₁ m₁ t₂ m₂ : NumTerm) :
    V0ExtProof [.eq t₁ t₂, .eq m₁ m₂, nc1Val t₁ m₁] [nc1Val t₂ m₂] :=
  v0W (v0ShapeEqCond [.eq t₁ t₂, .eq m₁ m₂]
    (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hφ <;>
      [rfl; (rcases List.mem_singleton.mp hφ with rfl; rfl)])
    (nc1Val t₁ m₁) (nc1Val t₂ m₂)
    (sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self))
      (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1
    (by v0r) (by v0r)

/-- Biconditional equivalence `(nc1Val t₁ m₁).iff (nc1Val t₂ m₂)` under `[.eq t₁ t₂, .eq m₁ m₂]`. -/
def v0_nc1Val_iff_eqCong (t₁ m₁ t₂ m₂ : NumTerm) :
    V0ExtProof [.eq t₁ t₂, .eq m₁ m₂] [(nc1Val t₁ m₁).iff (nc1Val t₂ m₂)] :=
  v0IffIntro _ _
    (v0W (v0_nc1Val_eqCong t₁ m₁ t₂ m₂) (by v0r) (by v0r))
    (v0Cut1 (.eq t₂ t₁)
      (v0Arith1 (.eq t₁ t₂) (.eq t₂ t₁) rfl rfl fun ρ L h => by
        dsimp only [satArithAtomP] at h ⊢; exact h.symm)
      (v0Cut1 (.eq m₂ m₁)
        (v0Arith1 (.eq m₁ m₂) (.eq m₂ m₁) rfl rfl fun ρ L h => by
          dsimp only [satArithAtomP] at h ⊢; exact h.symm)
        (v0W (v0_nc1Val_eqCong t₂ m₂ t₁ m₁) (by v0r) (by v0r))))

/-- Arithmetic-atom equality transfers `nc1At t₁ m₁ X` to `nc1At t₂ m₂ X` in `V⁰`. -/
def v0_nc1At_eqCong (X : Nat) (t₁ m₁ t₂ m₂ : NumTerm) :
    V0ExtProof [.eq t₁ t₂, .eq m₁ m₂, nc1At t₁ m₁ X] [nc1At t₂ m₂ X] :=
  v0W (v0ShapeEqCond [.eq t₁ t₂, .eq m₁ m₂]
    (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hφ <;>
      [rfl; (rcases List.mem_singleton.mp hφ with rfl; rfl)])
    (nc1At t₁ m₁ X) (nc1At t₂ m₂ X)
    (sameShape_nc1At X (fun _ _ _ => rfl)
      (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self))
      (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1
    (by v0r) (by v0r)

/-- Biconditional equivalence `nc1AtomVal t₁ m₁ ↔ nc1AtomVal t₂ m₂` under `[.eq t₁ t₂, .eq m₁ m₂]`. -/
def v0_nc1AtomVal_iff_eqCong (t₁ m₁ t₂ m₂ : NumTerm)
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false) :
    V0ExtProof [.eq t₁ t₂, .eq m₁ m₂] [(nc1AtomVal t₁ m₁).iff (nc1AtomVal t₂ m₂)] :=
  let p := v0ShapeEqCond [.eq t₁ t₂, .eq m₁ m₂]
    (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hφ <;>
      [rfl; (rcases List.mem_singleton.mp hφ with rfl; rfl)])
    (nc1AtomVal t₁ m₁) (nc1AtomVal t₂ m₂)
    (sameShape_nc1AtomVal ht19₁ ht19₂ hm19₁ hm19₂ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self))
      (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  v0IffIntro _ _ (v0W p.1 (by v0r) (by v0r)) (v0W p.2 (by v0r) (by v0r))

/-- Biconditional equivalence of two `SigmaB0Form`s with `SameArithShapeEnv [] .var .var`. -/
def v0IffOfShape (φ₁ φ₂ : SigmaB0Form)
    (h : SameArithShapeEnv [] NumTerm.var NumTerm.var φ₁ φ₂) :
    V0ExtProof [] [φ₁.iff φ₂] :=
  let p := v0ShapeEqCond [] (fun _ hm => (List.not_mem_nil hm).elim) φ₁ φ₂ h
  v0IffR φ₁ φ₂ (v0W p.1 (by v0r) (by v0r)) (v0W p.2 (by v0r) (by v0r))

/-- Syntactic biconditional equivalence `⊥ ↔ ⊥`. -/
def v0IffFalseRefl (Γ : List SigmaB0Form) :
    V0ExtProof Γ [SigmaB0Form.iff (.const false) (.const false)] :=
  v0IffR (.const false) (.const false)
    (v0W (.ofV0 .constFalseL) (fun _ h => match h with | .head _ => .head _) (fun _ h => nomatch h))
    (v0W (.ofV0 .constFalseL) (fun _ h => match h with | .head _ => .head _) (fun _ h => nomatch h))

/-- Upper bound `bfvBMax nc1BFVSpec ≤ 30`. -/
theorem nc1BFVSpec_bfvBMax_le : bfvBMax nc1BFVSpec ≤ 30 := by
  decide

/-- Numeric variable bound `pktSatCNF.maxVar ≤ 30`. -/
theorem pktSatCNF_maxVar_le : pktSatCNF.maxVar ≤ 30 := by
  decide

/-- Extract `64 ≤ nvA` from `nc1ValidCode`. -/
def v0_nc1_64_le_A : V0ExtProof [nc1ValidCode] [.le (numConst 64) (.var nvA)] :=
  v0AndListAt _ 0

/-- Extract `0 < nvM` from `nc1ValidCode`. -/
def v0_nc1_0_lt_M : V0ExtProof [nc1ValidCode] [.lt .zero (.var nvM)] :=
  v0AndListAt _ 1

/-- Clean node-invariant conjunction extracted from `nc1ValidCode` at `(t, m)`. -/
def nc1NodePropBody (t m : NumTerm) : SigmaB0Form :=
  andListForm
    [ orListForm (nc1NodeTags.map fun X => nc1At t m X)
    , andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
        .neg (.and (nc1At t m q.1) (nc1At t m q.2)))
    , .imp (.le (.var nvA) m) (nc1IsAtom t m)
    , .imp (.lt m (.var nvA)) (andListForm
        [ .imp (nc1At t m nsTop) (nc1At t (.add m m) nsTop)
        , .imp (nc1At t m nsBot) (nc1At t (.add m m) nsBot)
        , .imp (nc1At t m nsVar) (andListForm
            [ nc1At t (.add m m) nsVar
            , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
            , .bAll 19 (.var nvN)
                (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
                  (mem3D nsVarLit (.var nvM) (.var nvN) (.add m m) t (.var 19))) ]) ])
    , .bAll 19 (.var nvN) (.bAll 18 (.var nvN)
        (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
                (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 18)))
          (.eq (.var 19) (.var 18)))) ]

private theorem bindersAvoid_mono' {p q : Nat → Bool} (hpq : ∀ y, p y = true → q y = true) :
    ∀ φ : SigmaB0Form, bindersAvoid q φ = true → bindersAvoid p φ = true
  | .eq _ _, h | .le _ _, h | .lt _ _, h | .mem _ _, h | .const _, h => h
  | .neg φ, h => bindersAvoid_mono' hpq φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [bindersAvoid, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_mono' hpq φ h.1, bindersAvoid_mono' hpq ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨?_, bindersAvoid_mono' hpq φ h.2⟩
      by_cases hp : p y = true
      · exact absurd (hpq y hp) (by rw [h.1]; decide)
      · cases hpv : p y <;> simp_all

/-- Substitution evaluation ignores updates to variables not occurring in the term. -/
theorem evalSub_update_unused (s : Nat → NumTerm) (x : Nat) (u : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, numTermHasVar x t = false → evalSub (updateEnv s x u) ρ L t = evalSub s ρ L t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var y, h => by
      dsimp only [numTermHasVar] at h
      have hne : y ≠ x := fun heq => by rw [heq] at h; simp at h
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hne]
  | .add a b, h => by
      rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
      change evalSub (updateEnv s x u) ρ L a + evalSub (updateEnv s x u) ρ L b =
        evalSub s ρ L a + evalSub s ρ L b
      rw [evalSub_update_unused s x u ρ L a ha, evalSub_update_unused s x u ρ L b hb]
  | .mul a b, h => by
      rcases Bool.or_eq_false_iff.mp h with ⟨ha, hb⟩
      change evalSub (updateEnv s x u) ρ L a * evalSub (updateEnv s x u) ρ L b =
        evalSub s ρ L a * evalSub s ρ L b
      rw [evalSub_update_unused s x u ρ L a ha, evalSub_update_unused s x u ρ L b hb]

/-- Arithmetic shape congruence for `nc1NodePropBody`. -/
theorem sameShape_nc1NodePropBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ m₁ m₂ : NumTerm}
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (ht18₁ : numTermHasVar 18 t₁ = false) (ht18₂ : numTermHasVar 18 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false)
    (hm18₁ : numTermHasVar 18 m₁ = false) (hm18₂ : numTermHasVar 18 m₂ = false)
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvA) = evalSub s₂ ρ L (.var nvA))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1NodePropBody t₁ m₁) (nc1NodePropBody t₂ m₂) := by
  have hm2 : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.add m₁ m₁) = evalSub s₂ ρ L (.add m₂ m₂) := fun ρ L hC => by
    change evalSub s₁ ρ L m₁ + evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂ + evalSub s₂ ρ L m₂
    rw [hm ρ L hC]
  have hcTag : ∀ X : Nat, SameArithShapeEnv C s₁ s₂ (nc1At t₁ m₁ X) (nc1At t₂ m₂ X) := fun X =>
    sameShape_nc1At X hM ht hm
  have hcTag2 : ∀ X : Nat,
      SameArithShapeEnv C s₁ s₂ (nc1At t₁ (.add m₁ m₁) X) (nc1At t₂ (.add m₂ m₂) X) := fun X =>
    sameShape_nc1At X hM ht hm2
  have hdisj : ∀ l : List (Nat × Nat),
      SameArithShapeEnv C s₁ s₂
        (andListForm (l.map fun q => .neg (.and (nc1At t₁ m₁ q.1) (nc1At t₁ m₁ q.2))))
        (andListForm (l.map fun q => .neg (.and (nc1At t₂ m₂ q.1) (nc1At t₂ m₂ q.2)))) := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih =>
        cases l with
        | nil => exact ⟨hcTag q.1, hcTag q.2⟩
        | cons _ _ => exact ⟨⟨hcTag q.1, hcTag q.2⟩, ih⟩
  have hUpd : ∀ (y : Nat) (hyN : y ≠ nvN) (hyM : y ≠ nvM)
      (q₁ q₂ : NumTerm) (sv : NumTerm), numTermHasVar y q₁ = false → numTermHasVar y q₂ = false →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂) →
      ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv s₁ y sv) ρ L q₁ = evalSub (updateEnv s₂ y sv) ρ L q₂ := by
    intro y _ _ q₁ q₂ sv h1 h2 hq ρ L hC
    rw [evalSub_update_unused s₁ y sv ρ L q₁ h1, evalSub_update_unused s₂ y sv ρ L q₂ h2]
    exact hq ρ L hC
  have hvarMem : ∀ (a₁ a₂ : NumTerm) (ha1 : numTermHasVar 19 a₁ = false)
      (ha2 : numTermHasVar 19 a₂ = false)
      (ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂) sv,
      SameArithShapeEnv C (updateEnv s₁ 19 sv) (updateEnv s₂ 19 sv)
        (mem3D nsVarLit (.var nvM) (.var nvN) a₁ t₁ (.var 19))
        (mem3D nsVarLit (.var nvM) (.var nvN) a₂ t₂ (.var 19)) := by
    intro a₁ a₂ ha1 ha2 ha sv
    refine ⟨rfl, fun ρ L hC => ?_⟩
    have h1 := hUpd 19 (by decide) (by decide) a₁ a₂ sv ha1 ha2 ha ρ L hC
    have h2 := hUpd 19 (by decide) (by decide) (.var nvM) (.var nvM) sv rfl rfl hM ρ L hC
    have h3 := hUpd 19 (by decide) (by decide) t₁ t₂ sv ht19₁ ht19₂ ht ρ L hC
    have h4 := hUpd 19 (by decide) (by decide) (.var nvN) (.var nvN) sv rfl rfl hN ρ L hC
    dsimp only [evalSub, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, updateEnv_same, updateEnv_same]
  have huniq : SameArithShapeEnv C s₁ s₂
      (.bAll 19 (.var nvN) (.bAll 18 (.var nvN)
        (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
                (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 18)))
          (.eq (.var 19) (.var 18)))))
      (.bAll 19 (.var nvN) (.bAll 18 (.var nvN)
        (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19))
                (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 18)))
          (.eq (.var 19) (.var 18))))) := by
    refine ⟨hN, fun sv => ⟨fun ρ L hC => hUpd 19 (by decide) (by decide)
        (.var nvN) (.var nvN) sv rfl rfl hN ρ L hC, fun sw => ?_⟩⟩
    have hu19_m : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 19 sv) 18 sw) ρ L m₁ =
          evalSub (updateEnv (updateEnv s₂ 19 sv) 18 sw) ρ L m₂ := fun ρ L hC => by
      rw [evalSub_update_unused _ 18 sw ρ L m₁ hm18₁, evalSub_update_unused _ 18 sw ρ L m₂ hm18₂]
      exact hUpd 19 (by decide) (by decide) m₁ m₂ sv hm19₁ hm19₂ hm ρ L hC
    have hu19_t : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 19 sv) 18 sw) ρ L t₁ =
          evalSub (updateEnv (updateEnv s₂ 19 sv) 18 sw) ρ L t₂ := fun ρ L hC => by
      rw [evalSub_update_unused _ 18 sw ρ L t₁ ht18₁, evalSub_update_unused _ 18 sw ρ L t₂ ht18₂]
      exact hUpd 19 (by decide) (by decide) t₁ t₂ sv ht19₁ ht19₂ ht ρ L hC
    have hu19_M : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 19 sv) 18 sw) ρ L (.var nvM) =
          evalSub (updateEnv (updateEnv s₂ 19 sv) 18 sw) ρ L (.var nvM) := fun ρ L hC => by
      rw [evalSub_update_unused _ 18 sw ρ L (.var nvM) rfl,
        evalSub_update_unused _ 18 sw ρ L (.var nvM) rfl]
      exact hUpd 19 (by decide) (by decide) (.var nvM) (.var nvM) sv rfl rfl hM ρ L hC
    have hu19_N : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 19 sv) 18 sw) ρ L (.var nvN) =
          evalSub (updateEnv (updateEnv s₂ 19 sv) 18 sw) ρ L (.var nvN) := fun ρ L hC => by
      rw [evalSub_update_unused _ 18 sw ρ L (.var nvN) rfl,
        evalSub_update_unused _ 18 sw ρ L (.var nvN) rfl]
      exact hUpd 19 (by decide) (by decide) (.var nvN) (.var nvN) sv rfl rfl hN ρ L hC
    have hv19 : SameArithShapeEnv C (updateEnv (updateEnv s₁ 19 sv) 18 sw)
        (updateEnv (updateEnv s₂ 19 sv) 18 sw)
        (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
        (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)) := by
      refine ⟨rfl, fun ρ L hC => ?_⟩
      have h1 := hu19_m ρ L hC; have h2 := hu19_M ρ L hC
      have h3 := hu19_t ρ L hC; have h4 := hu19_N ρ L hC
      dsimp only [evalSub, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      simp [updateEnv]
    have hv18 : SameArithShapeEnv C (updateEnv (updateEnv s₁ 19 sv) 18 sw)
        (updateEnv (updateEnv s₂ 19 sv) 18 sw)
        (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 18))
        (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 18)) := by
      refine ⟨rfl, fun ρ L hC => ?_⟩
      have h1 := hu19_m ρ L hC; have h2 := hu19_M ρ L hC
      have h3 := hu19_t ρ L hC; have h4 := hu19_N ρ L hC
      dsimp only [evalSub, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      simp [updateEnv]
    refine ⟨⟨hv19, hv18⟩, fun ρ L _ => by
      dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv]⟩
  have hm2_19_1 : numTermHasVar 19 (.add m₁ m₁) = false := by simp [numTermHasVar, hm19₁]
  have hm2_19_2 : numTermHasVar 19 (.add m₂ m₂) = false := by simp [numTermHasVar, hm19₂]
  refine ⟨⟨hcTag nsTop, hcTag nsBot, hcTag nsVar, hcTag nsNeg, hcTag nsAnd, hcTag nsOr⟩,
    hdisj _,
    ⟨fun ρ L hC => by rw [hA ρ L hC, hm ρ L hC], ⟨hcTag nsTop, hcTag nsBot, hcTag nsVar⟩⟩,
    ⟨fun ρ L hC => by rw [hm ρ L hC, hA ρ L hC],
      ⟨⟨hcTag nsTop, hcTag2 nsTop⟩, ⟨hcTag nsBot, hcTag2 nsBot⟩,
        ⟨hcTag nsVar, ⟨hcTag2 nsVar, ⟨hN, fun sv => hvarMem m₁ m₂ hm19₁ hm19₂ hm sv⟩,
          ⟨hN, fun sv => ⟨⟨hvarMem m₁ m₂ hm19₁ hm19₂ hm sv,
              hvarMem (.add m₁ m₁) (.add m₂ m₂) hm2_19_1 hm2_19_2 hm2 sv⟩,
            ⟨hvarMem (.add m₁ m₁) (.add m₂ m₂) hm2_19_1 hm2_19_2 hm2 sv,
              hvarMem m₁ m₂ hm19₁ hm19₂ hm sv⟩⟩⟩⟩⟩⟩⟩,
    huniq⟩

/-- Instantiates `nc1NodePropBody t m` from `nc1ValidCode` for any `cleanTerm`s `t, m`. -/
def v0_nc1_node_prop (t m : NumTerm) (ht : cleanTerm t) (hm : cleanTerm m) :
    V0ExtProof [nc1ValidCode, .lt t (.var nvM), .lt .zero m, .lt m nc1TwoA]
      [nc1NodePropBody t m] := by
  have ht11 : numTermHasVar 11 t = false := ht 11 (by decide) (by decide)
  have ht18 : numTermHasVar 18 t = false := ht 18 (by decide) (by decide)
  have ht19 : numTermHasVar 19 t = false := ht 19 (by decide) (by decide)
  have hm18 : numTermHasVar 18 m = false := hm 18 (by decide) (by decide)
  have hm19 : numTermHasVar 19 m = false := hm 19 (by decide) (by decide)
  let body10 := SigmaB0Form.bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (nc1NodePropBody (.var 10) (.var 11)))
  let body10_t := SigmaB0Form.bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (nc1NodePropBody t (.var 11)))
  have hsh10 : SameArithShapeEnv [] (updateEnv NumTerm.var 10 t) NumTerm.var body10 body10_t := by
    refine ⟨fun _ _ _ => rfl, fun sm => ⟨fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv], ?_⟩⟩
    exact sameShape_nc1NodePropBody rfl ht19 rfl ht18 rfl rfl rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by decide : (10 : Nat) ≠ 11), updateEnv_same]
        exact (evalSub_update_unused NumTerm.var 11 sm ρ L t ht11).symm)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
  have hstep1 : V0ExtProof [nc1ValidCode, .lt t (.var nvM)] [body10_t] := by
    have hex : V0ExtProof [nc1ValidCode] [.bAll 10 (.var nvM) body10] := v0AndListAt _ 2
    refine v0Cut1 (.bAll 10 (.var nvM) body10) (v0W hex (by v0r) (by v0r)) ?_
    exact v0BAllUse 10 (.var nvM) t body10 body10_t hsh10
      (v0W (.ax (.lt t (.var nvM))) (by v0r) (by v0r)) (v0W (.ax body10_t) (by v0r) (by v0r))
  let body11 := SigmaB0Form.imp (.lt .zero (.var 11)) (nc1NodePropBody t (.var 11))
  let body11_m := SigmaB0Form.imp (.lt .zero m) (nc1NodePropBody t m)
  have hsh11 : SameArithShapeEnv [] (updateEnv NumTerm.var 11 m) NumTerm.var body11 body11_m := by
    refine ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv], ?_⟩
    exact sameShape_nc1NodePropBody ht19 ht19 ht18 ht18 rfl hm19 rfl hm18
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused NumTerm.var 11 m ρ L t ht11)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
  refine v0Cut1 body10_t (v0W hstep1 (by v0r) (by v0r)) ?_
  refine v0BAllUse 11 nc1TwoA m body11 body11_m hsh11 (v0W (.ax (.lt m nc1TwoA)) (by v0r) (by v0r)) ?_
  exact v0_imp_elim_mem (.lt .zero m) (nc1NodePropBody t m) (by v0r) (by v0r)

private theorem nc1_bfvDTap_val (r : Fin 7) : bfvDTap nc1BFVSpec r = 7 := by
  fin_cases r <;> decide

/-- Evaluates `bfvTapMJ nc1BFVSpec sBFV m t 0` to `nc1Val (.var t) (2 * m)` for fresh `m, t > 30`. -/
def v0_nc1_tap0 (m t : Nat) (hm : 30 < m) (ht : 30 < t) :
    V0ExtProof [.lt (.var t) (.var nvM)]
      [(bfvTapMJ nc1BFVSpec sBFV m t 0).iff (nc1Val (.var t) (.add (.var m) (.var m)))] := by
  have hd' : bfvDTap nc1BFVSpec 0 = 7 := nc1_bfvDTap_val 0
  have h2w : bfvTwoW nc1BFVSpec = .add (.var nvM) (.var nvM) := rfl
  have hdVar : nc1BFVSpec.dVar = 6 := rfl
  have hsel0 : bfvSubMJ nc1BFVSpec m t (nc1BFVSpec.sel 0) = .eq (.var 6) (.var t) := rfl
  have hsel0_sub : bfvSubMJ nc1BFVSpec m t ((nc1BFVSpec.sel 0).substNum 6 (.var 7)) =
      .eq (.var 7) (.var t) := rfl
  let cIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var 6)
  let tapClean := SigmaB0Form.bEx 6 (.add (.var nvM) (.var nvM))
    (.and (.eq (.var 6) (.var t))
      (.and (.bAll 7 (.var 6) (.neg (.eq (.var 7) (.var t)))) (.mem cIdx sBFV)))
  have hb_shape : SameArithShapeEnv [] NumTerm.var NumTerm.var
      (bfvTapMJ nc1BFVSpec sBFV m t 0) tapClean := by
    dsimp only [bfvTapMJ, bfvCellIdx, bfvTwoA, tapClean]
    rw [hdVar, h2w, hd']
    refine ⟨fun _ _ _ => rfl, fun sd => ⟨?_, ⟨?_, ⟨rfl, fun _ _ _ => rfl⟩⟩⟩⟩
    · rw [hsel0]; exact fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show t ≠ 6 by omega]
    · refine ⟨fun _ _ _ => rfl, fun _ => ?_⟩
      rw [hsel0_sub]
      refine fun ρ L _ => ?_
      dsimp only [evalSub, NumTerm.evalLen]
      simp [updateEnv, show t ≠ 6 by omega, show t ≠ 7 by omega]
  have heq_tap : V0ExtProof [] [(bfvTapMJ nc1BFVSpec sBFV m t 0).iff tapClean] :=
    v0IffOfShape _ _ hb_shape
  have hfwd : V0ExtProof [tapClean] [nc1Val (.var t) (.add (.var m) (.var m))] := by
    refine v0BExElim 6 (.add (.var nvM) (.var nvM)) _
      (fun z => .and (.eq (.var z) (.var t))
        (.and (.bAll 7 (.var z) (.neg (.eq (.var 7) (.var t))))
          (.mem (.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var z)) sBFV)))
      (fun z _ => by
        exact ⟨fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            simp [updateEnv, show t ≠ 6 by omega],
          ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
            fun _ ρ L _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              simp [updateEnv, show t ≠ 6 by omega, show t ≠ 7 by omega]⟩,
           ⟨rfl, fun ρ L _ => by
              dsimp only [cIdx, evalSub, NumTerm.evalLen]
              simp [updateEnv, show m ≠ 6 by omega, show (nvM : Nat) ≠ 6 by decide]⟩⟩⟩)
      fun z _ => by
        refine v0AndLMem (.eq (.var z) (.var t)) _ (by v0m) ?_
        refine v0AndLMem (.bAll 7 (.var z) _) _ (by v0m) ?_
        let lhsIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var z)
        let rhsIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var t)
        have har : V0ExtProof [.eq (.var z) (.var t)] [.eq lhsIdx rhsIdx] :=
          v0Arith1 (.eq (.var z) (.var t)) (.eq lhsIdx rhsIdx) rfl rfl fun ρ L h => by
            dsimp only [satArithAtomP, lhsIdx, rhsIdx, NumTerm.evalLen] at h ⊢; rw [h]
        refine v0Cut1 (.eq lhsIdx rhsIdx) (v0W har (by v0r) (by v0r)) ?_
        exact v0W (.basicMemCong lhsIdx rhsIdx sBFV) (by v0r) (by v0r)
  have hrev : V0ExtProof [.lt (.var t) (.var nvM), nc1Val (.var t) (.add (.var m) (.var m))]
      [tapClean] := by
    let tapBody := SigmaB0Form.and (.eq (.var 6) (.var t))
      (.and (.bAll 7 (.var 6) (.neg (.eq (.var 7) (.var t)))) (.mem cIdx sBFV))
    have ht_lt_2M : V0ExtProof [.lt (.var t) (.var nvM)] [.lt (.var t) (.add (.var nvM) (.var nvM))] :=
      v0Arith1 (.lt (.var t) (.var nvM)) (.lt (.var t) (.add (.var nvM) (.var nvM))) rfl rfl
        fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega
    have hall : V0ExtProof [] [.bAll 7 (.var t) (.neg (.eq (.var 7) (.var t)))] :=
      v0BAllIntro 7 (.var t) (.neg (.eq (.var 7) (.var t)))
        (fun w => .neg (.eq (.var w) (.var t)))
        (fun w _ => fun _ _ _ => by
          dsimp only [evalSub, NumTerm.evalLen]
          simp [updateEnv, show t ≠ 7 by omega])
        fun w _ => .negR (.eq (.var w) (.var t))
          (v0ArithBot2 (.lt (.var w) (.var t)) (.eq (.var w) (.var t)) rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
    have hbody : V0ExtProof [.lt (.var t) (.var nvM), nc1Val (.var t) (.add (.var m) (.var m))]
        [tapBody.substNumRaw 6 (.var t)] := by
      have hsub : tapBody.substNumRaw 6 (.var t) =
          .and (.eq (.var t) (.var t))
            (.and (.bAll 7 (.var t) (.neg (.eq (.var 7) (.var t))))
              (nc1Val (.var t) (.add (.var m) (.var m)))) := by
        dsimp only [tapBody, cIdx, nc1Val, mem2D, SigmaB0Form.substNumRaw, NumTerm.substNum]
        simp [show m ≠ 6 by omega, show t ≠ 6 by omega, show (nvM : Nat) ≠ 6 by decide]
      rw [hsub]
      refine .andR _ _
        (v0W (v0ArithTrue (.eq (.var t) (.var t)) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
        (.andR _ _ (v0W hall (by v0r) (by v0r)) (v0W (.ax _) (by v0r) (by v0r)))
    have hsh6 : bindersAvoid (fun y => decide (y = 6) || numTermHasVar y (.var t)) tapBody = true := by
      dsimp only [tapBody, bindersAvoid, numTermHasVar]
      simp [show t ≠ 7 by omega]
    exact v0BExWitRaw 6 (.add (.var nvM) (.var nvM)) (.var t) tapBody hsh6
      (v0W ht_lt_2M (by v0r) (by v0r)) hbody
  refine v0Cut1 ((bfvTapMJ nc1BFVSpec sBFV m t 0).iff tapClean) (v0W heq_tap (by v0r) (by v0r)) ?_
  refine v0Cut1 (tapClean.iff (nc1Val (.var t) (.add (.var m) (.var m))))
    (v0IffR tapClean (nc1Val (.var t) (.add (.var m) (.var m)))
      (v0W hfwd (by v0r) (by v0r)) (v0W hrev (by v0r) (by v0r))) ?_
  exact v0W (v0IffTrans _ tapClean _) (by v0r) (by v0r)

/-- Evaluates `bfvTapMJ nc1BFVSpec sBFV m t 1` to `nc1Val (.var t) (2 * m + 1)` for fresh `m, t > 30`. -/
def v0_nc1_tap1 (m t : Nat) (hm : 30 < m) (ht : 30 < t) :
    V0ExtProof [.lt (.var t) (.var nvM)]
      [(bfvTapMJ nc1BFVSpec sBFV m t 1).iff (nc1Val (.var t) (.add (.add (.var m) (.var m)) .one))] := by
  have hd' : bfvDTap nc1BFVSpec 1 = 7 := nc1_bfvDTap_val 1
  have h2w : bfvTwoW nc1BFVSpec = .add (.var nvM) (.var nvM) := rfl
  have hdVar : nc1BFVSpec.dVar = 6 := rfl
  have hsel1 : bfvSubMJ nc1BFVSpec m t (nc1BFVSpec.sel 1) =
      .eq (.var 6) (.add (.var nvM) (.var t)) := rfl
  have hsel1_sub : bfvSubMJ nc1BFVSpec m t ((nc1BFVSpec.sel 1).substNum 6 (.var 7)) =
      .eq (.var 7) (.add (.var nvM) (.var t)) := rfl
  let cIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var 6)
  let rhs1 := NumTerm.add (.var nvM) (.var t)
  let tapClean := SigmaB0Form.bEx 6 (.add (.var nvM) (.var nvM))
    (.and (.eq (.var 6) rhs1)
      (.and (.bAll 7 (.var 6) (.neg (.eq (.var 7) rhs1))) (.mem cIdx sBFV)))
  have hb_shape : SameArithShapeEnv [] NumTerm.var NumTerm.var
      (bfvTapMJ nc1BFVSpec sBFV m t 1) tapClean := by
    dsimp only [bfvTapMJ, bfvCellIdx, bfvTwoA, tapClean]
    rw [hdVar, h2w, hd']
    refine ⟨fun _ _ _ => rfl, fun sd => ⟨?_, ⟨?_, ⟨rfl, fun _ _ _ => rfl⟩⟩⟩⟩
    · rw [hsel1]; exact fun _ _ _ => by
        dsimp only [rhs1, evalSub, NumTerm.evalLen]
        simp [updateEnv, show (nvM : Nat) ≠ 6 by decide, show t ≠ 6 by omega]
    · refine ⟨fun _ _ _ => rfl, fun _ => ?_⟩
      rw [hsel1_sub]
      refine fun ρ L _ => ?_
      dsimp only [rhs1, evalSub, NumTerm.evalLen]
      simp [updateEnv, show (nvM : Nat) ≠ 6 by decide, show t ≠ 6 by omega,
        show (nvM : Nat) ≠ 7 by decide, show t ≠ 7 by omega]
  have heq_tap : V0ExtProof [] [(bfvTapMJ nc1BFVSpec sBFV m t 1).iff tapClean] :=
    v0IffOfShape _ _ hb_shape
  have hfwd : V0ExtProof [tapClean]
      [nc1Val (.var t) (.add (.add (.var m) (.var m)) .one)] := by
    refine v0BExElim 6 (.add (.var nvM) (.var nvM)) _
      (fun z => .and (.eq (.var z) rhs1)
        (.and (.bAll 7 (.var z) (.neg (.eq (.var 7) rhs1)))
          (.mem (.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var z)) sBFV)))
      (fun z _ => by
        exact ⟨fun ρ L _ => by
            dsimp only [rhs1, evalSub, NumTerm.evalLen]
            simp [updateEnv, show (nvM : Nat) ≠ 6 by decide, show t ≠ 6 by omega],
          ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
            fun _ ρ L _ => by
              dsimp only [rhs1, evalSub, NumTerm.evalLen]
              simp [updateEnv, show (nvM : Nat) ≠ 6 by decide, show t ≠ 6 by omega,
                show (nvM : Nat) ≠ 7 by decide, show t ≠ 7 by omega]⟩,
           ⟨rfl, fun ρ L _ => by
              dsimp only [cIdx, evalSub, NumTerm.evalLen]
              simp [updateEnv, show m ≠ 6 by omega, show (nvM : Nat) ≠ 6 by decide]⟩⟩⟩)
      fun z _ => by
        refine v0AndLMem (.eq (.var z) rhs1) _ (by v0m) ?_
        refine v0AndLMem (.bAll 7 (.var z) _) _ (by v0m) ?_
        let lhsIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var z)
        let rhsIdx := NumTerm.add (.mul (.add (.add (.var m) (.var m)) .one) (.var nvM)) (.var t)
        have har : V0ExtProof [.eq (.var z) rhs1] [.eq lhsIdx rhsIdx] :=
          v0Arith1 (.eq (.var z) rhs1) (.eq lhsIdx rhsIdx) rfl rfl fun ρ L h => by
            dsimp only [satArithAtomP, lhsIdx, rhsIdx, rhs1, NumTerm.evalLen] at h ⊢
            rw [h]; ring
        refine v0Cut1 (.eq lhsIdx rhsIdx) (v0W har (by v0r) (by v0r)) ?_
        exact v0W (.basicMemCong lhsIdx rhsIdx sBFV) (by v0r) (by v0r)
  have hrev : V0ExtProof
      [.lt (.var t) (.var nvM), nc1Val (.var t) (.add (.add (.var m) (.var m)) .one)]
      [tapClean] := by
    let tapBody := SigmaB0Form.and (.eq (.var 6) rhs1)
      (.and (.bAll 7 (.var 6) (.neg (.eq (.var 7) rhs1))) (.mem cIdx sBFV))
    have ht_lt_2M : V0ExtProof [.lt (.var t) (.var nvM)]
        [.lt rhs1 (.add (.var nvM) (.var nvM))] :=
      v0Arith1 (.lt (.var t) (.var nvM)) (.lt rhs1 (.add (.var nvM) (.var nvM))) rfl rfl
        fun ρ L h => by dsimp only [satArithAtomP, rhs1, NumTerm.evalLen] at h ⊢; omega
    have hall : V0ExtProof [] [.bAll 7 rhs1 (.neg (.eq (.var 7) rhs1))] :=
      v0BAllIntro 7 rhs1 (.neg (.eq (.var 7) rhs1))
        (fun w => .neg (.eq (.var w) rhs1))
        (fun w _ => fun _ _ _ => by
          dsimp only [evalSub, NumTerm.evalLen, rhs1]
          simp [updateEnv, show t ≠ 7 by omega, show (nvM : Nat) ≠ 7 by decide])
        fun w _ => .negR (.eq (.var w) rhs1)
          (v0ArithBot2 (.lt (.var w) rhs1) (.eq (.var w) rhs1) rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
    have hbody : V0ExtProof
        [.lt (.var t) (.var nvM), nc1Val (.var t) (.add (.add (.var m) (.var m)) .one)]
        [tapBody.substNumRaw 6 rhs1] := by
      have hsub : tapBody.substNumRaw 6 rhs1 =
          .and (.eq rhs1 rhs1)
            (.and (.bAll 7 rhs1 (.neg (.eq (.var 7) rhs1)))
              (.mem (.add (.mul (.add (.var m) (.var m)) (.var nvM)) rhs1) sBFV)) := by
        dsimp only [tapBody, cIdx, rhs1, SigmaB0Form.substNumRaw, NumTerm.substNum]
        simp [show m ≠ 6 by omega, show t ≠ 6 by omega, show (nvM : Nat) ≠ 6 by decide]
      rw [hsub]
      refine .andR _ _
        (v0W (v0ArithTrue (.eq rhs1 rhs1) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
        (.andR _ _ (v0W hall (by v0r) (by v0r)) ?_)
      let lhsIdx := NumTerm.add (.mul (.add (.add (.var m) (.var m)) .one) (.var nvM)) (.var t)
      let rhsIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) rhs1
      refine v0Cut1 (.eq lhsIdx rhsIdx)
        (v0W (v0ArithTrue (.eq lhsIdx rhsIdx) rfl fun ρ L =>
          decide_eq_true (by dsimp only [lhsIdx, rhsIdx, rhs1, NumTerm.evalLen]; ring)) (by v0r) (by v0r)) ?_
      exact v0W (.basicMemCong lhsIdx rhsIdx sBFV) (by v0r) (by v0r)
    have hsh6 : bindersAvoid (fun y => decide (y = 6) || numTermHasVar y rhs1) tapBody = true := by
      dsimp only [tapBody, rhs1, bindersAvoid, numTermHasVar]
      simp [show t ≠ 7 by omega, show (nvM : Nat) ≠ 7 by decide]
    exact v0BExWitRaw 6 (.add (.var nvM) (.var nvM)) rhs1 tapBody hsh6
      (v0W ht_lt_2M (by v0r) (by v0r)) hbody
  refine v0Cut1 ((bfvTapMJ nc1BFVSpec sBFV m t 1).iff tapClean) (v0W heq_tap (by v0r) (by v0r)) ?_
  refine v0Cut1 (tapClean.iff (nc1Val (.var t) (.add (.add (.var m) (.var m)) .one)))
    (v0IffR tapClean (nc1Val (.var t) (.add (.add (.var m) (.var m)) .one))
      (v0W hfwd (by v0r) (by v0r)) (v0W hrev (by v0r) (by v0r))) ?_
  exact v0W (v0IffTrans _ tapClean _) (by v0r) (by v0r)

/-- Evaluates unused `bfvTapMJ nc1BFVSpec sBFV m t r` (`r ≥ 2`) to `.const false`. -/
def v0_nc1_tap_false (m t : Nat) (hm : 30 < m) (r : Fin 7) (hr : 2 ≤ r.val) :
    V0ExtProof [] [(bfvTapMJ nc1BFVSpec sBFV m t r).iff (.const false)] := by
  have hsel : nc1BFVSpec.sel r = .const false := by
    rcases r with ⟨rv, hrv⟩
    dsimp only at hr
    have hcas : rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
    rcases hcas with rfl | rfl | rfl | rfl | rfl <;> rfl
  let d' := bfvDTap nc1BFVSpec r
  let cIdx := NumTerm.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var 6)
  have hfwd : V0ExtProof [bfvTapMJ nc1BFVSpec sBFV m t r] [.const false] := by
    refine v0BExElim 6 (.add (.var nvM) (.var nvM))
      (.and (bfvSubMJ nc1BFVSpec m t (nc1BFVSpec.sel r))
        (.and (.bAll d' (.var 6) (.neg (bfvSubMJ nc1BFVSpec m t ((nc1BFVSpec.sel r).substNum 6 (.var d')))))
          (.mem cIdx sBFV)))
      (fun z => .and (.const false)
        (.and (.bAll d' (.var z) (.neg (.const false)))
          (.mem (.add (.mul (.add (.var m) (.var m)) (.var nvM)) (.var z)) sBFV)))
      (fun z hz => ⟨by rw [hsel]; rfl, ⟨⟨fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv],
          fun _ => by rw [hsel]; rfl⟩,
        ⟨rfl, fun _ _ _ => by
          have hm6 : m ≠ 6 := by omega
          dsimp only [cIdx, evalSub, NumTerm.evalLen]
          simp [updateEnv, hm6, show (nvM : Nat) ≠ 6 by decide]⟩⟩⟩)
      fun _ _ => v0W (v0AndL (.const false) _ (v0W .constFalseL (by v0r) (by v0r))) (by v0r) (by v0r)
  exact v0IffR (bfvTapMJ nc1BFVSpec sBFV m t r) (.const false)
    hfwd (v0W .constFalseL (by v0r) (by v0r))

/-! ## Section 2: Gate Evaluation, Atom Propagation, Implications, & `nc1IsoCheck` Soundness -/

/-- Proves `[andListForm l] ⊢ [φ]` for any member `φ ∈ l`. -/
def v0_andListForm_mem : {l : List SigmaB0Form} → {φ : SigmaB0Form} →
    φ ∈ l → V0ExtProof [andListForm l] [φ]
  | [], _, h => nomatch h
  | [x], φ, h => by
      have hx : φ = x := List.mem_singleton.mp h
      rw [hx]; exact .ax x
  | a :: b :: t, φ, h =>
      if hφa : φ = a then by
        rw [hφa]; exact v0AndL a (andListForm (b :: t)) (v0W (.ax a) (by v0r) (by v0r))
      else
        let h' : φ ∈ b :: t := (List.mem_cons.mp h).resolve_left hφa
        v0AndL a (andListForm (b :: t)) (v0W (v0_andListForm_mem h') (by v0r) (by v0r))

private theorem nc1DistinctPairs_mem_of_ne {X Y : Nat}
    (hX : X ∈ nc1NodeTags) (hY : Y ∈ nc1NodeTags) (hne : X ≠ Y) :
    (X, Y) ∈ nc1DistinctPairs nc1NodeTags ∨ (Y, X) ∈ nc1DistinctPairs nc1NodeTags := by
  simp only [nc1NodeTags, List.mem_cons, List.not_mem_nil, or_false] at hX hY
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact Or.inl (by decide)
    | exact Or.inr (by decide)

/-- Mutual exclusion of distinct node tags extracted from `nc1NodePropBody t m`. -/
def v0_nc1_tag_neg (t m : NumTerm) {X Y : Nat}
    (hX : X ∈ nc1NodeTags) (hY : Y ∈ nc1NodeTags) (hne : X ≠ Y) :
    V0ExtProof [nc1NodePropBody t m, nc1At t m X] [.neg (nc1At t m Y)] := by
  have hmem := v0_andListForm_mem (l := [orListForm (nc1NodeTags.map fun Z => nc1At t m Z),
    andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
      .neg (.and (nc1At t m q.1) (nc1At t m q.2))),
    .imp (.le (.var nvA) m) (nc1IsAtom t m),
    .imp (.lt m (.var nvA)) (andListForm
      [ .imp (nc1At t m nsTop) (nc1At t (.add m m) nsTop)
      , .imp (nc1At t m nsBot) (nc1At t (.add m m) nsBot)
      , .imp (nc1At t m nsVar) (andListForm
          [ nc1At t (.add m m) nsVar
          , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
          , .bAll 19 (.var nvN)
              (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
                (mem3D nsVarLit (.var nvM) (.var nvN) (.add m m) t (.var 19))) ]) ]),
    .bAll 19 (.var nvN) (.bAll 18 (.var nvN)
      (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
              (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 18)))
        (.eq (.var 19) (.var 18))))])
    (List.mem_cons_of_mem _ List.mem_cons_self)
  change V0ExtProof [nc1NodePropBody t m]
    [andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
      .neg (.and (nc1At t m q.1) (nc1At t m q.2)))] at hmem
  if hXY : (X, Y) ∈ nc1DistinctPairs nc1NodeTags then
    have hp := v0_andListForm_mem
      (List.mem_map_of_mem (f := fun q => .neg (.and (nc1At t m q.1) (nc1At t m q.2))) hXY)
    have htt := buildV0ExtTT (v0EnvOf [nc1At t m X, nc1At t m Y]) 2
      [.neg (.and (.atom 0) (.atom 1)), .atom 0] [.neg (.atom 1)] (by decide)
    exact v0Cut1 _ (v0W hmem (by v0r) (by v0r))
      (v0Cut1 _ (v0W hp (by v0r) (by v0r)) (v0W htt (by v0r) (by v0r)))
  else
    have hYX : (Y, X) ∈ nc1DistinctPairs nc1NodeTags :=
      (nc1DistinctPairs_mem_of_ne hX hY hne).resolve_left hXY
    have hp := v0_andListForm_mem
      (List.mem_map_of_mem (f := fun q => .neg (.and (nc1At t m q.1) (nc1At t m q.2))) hYX)
    have htt := buildV0ExtTT (v0EnvOf [nc1At t m X, nc1At t m Y]) 2
      [.neg (.and (.atom 1) (.atom 0)), .atom 0] [.neg (.atom 1)] (by decide)
    exact v0Cut1 _ (v0W hmem (by v0r) (by v0r))
      (v0Cut1 _ (v0W hp (by v0r) (by v0r)) (v0W htt (by v0r) (by v0r)))

/-- Lifts `v0_nc1_node_prop` to arbitrary terms free of variables `18, 19`. -/
def v0_nc1_node_prop_any (t m : NumTerm)
    (ht18 : numTermHasVar 18 t = false) (ht19 : numTermHasVar 19 t = false)
    (hm18 : numTermHasVar 18 m = false) (hm19 : numTermHasVar 19 m = false) :
    V0ExtProof [nc1ValidCode, .lt t (.var nvM), .lt .zero m, .lt m nc1TwoA]
      [nc1NodePropBody t m] := by
  refine v0LetVar t 30 fun vt hvt => v0LetVar m 30 fun vm hvm => ?_
  have hvtClean : cleanTerm (.var vt) := cleanTerm_var (Or.inr (by omega))
  have hvmClean : cleanTerm (.var vm) := cleanTerm_var (Or.inr (by omega))
  have hvt18 : numTermHasVar 18 (.var vt) = false := hvtClean 18 (by decide) (by decide)
  have hvt19 : numTermHasVar 19 (.var vt) = false := hvtClean 19 (by decide) (by decide)
  have hvm18 : numTermHasVar 18 (.var vm) = false := hvmClean 18 (by decide) (by decide)
  have hvm19 : numTermHasVar 19 (.var vm) = false := hvmClean 19 (by decide) (by decide)
  have hlt1 : V0ExtProof [.eq (.var vt) t, .lt t (.var nvM)] [.lt (.var vt) (.var nvM)] :=
    v0Arith2 (.eq (.var vt) t) (.lt t (.var nvM)) (.lt (.var vt) (.var nvM)) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hlt2 : V0ExtProof [.eq (.var vm) m, .lt .zero m] [.lt .zero (.var vm)] :=
    v0Arith2 (.eq (.var vm) m) (.lt .zero m) (.lt .zero (.var vm)) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hlt3 : V0ExtProof [.eq (.var vm) m, .lt m nc1TwoA] [.lt (.var vm) nc1TwoA] :=
    v0Arith2 (.eq (.var vm) m) (.lt m nc1TwoA) (.lt (.var vm) nc1TwoA) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hbody := v0_nc1_node_prop (.var vt) (.var vm) hvtClean hvmClean
  have hsh := sameShape_nc1NodePropBody
    (C := [.eq (.var vm) m, .eq (.var vt) t]) (s₁ := NumTerm.var) (s₂ := NumTerm.var)
    hvt19 ht19 hvt18 ht18 hvm19 hm19 hvm18 hm18
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun ρ L hC => by
      have h := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact h)
    (fun ρ L hC => by
      have h := of_decide_eq_true (hC _ List.mem_cons_self)
      exact h)
  have hcong := (v0ShapeEqCond [.eq (.var vm) m, .eq (.var vt) t]
    (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hφ <;>
      [rfl; (rcases List.mem_singleton.mp hφ with rfl; rfl)])
    (nc1NodePropBody (.var vt) (.var vm)) (nc1NodePropBody t m) hsh).1
  refine v0Cut1 (.lt (.var vt) (.var nvM)) (v0W hlt1 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (.var vm)) (v0W hlt2 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vm) nc1TwoA) (v0W hlt3 (by v0r) (by v0r)) ?_
  exact v0Cut1 (nc1NodePropBody (.var vt) (.var vm)) (v0W hbody (by v0r) (by v0r))
    (v0W hcong (by v0r) (by v0r))

private def schemaSubst2 (b0 b1 b2 : Bool) : PropSchema → PropSchema
  | .const b => .const b
  | .atom 0 => .const b0
  | .atom 1 => .const b1
  | .atom 2 => .const b2
  | .atom 3 => .atom 0
  | .atom 4 => .atom 1
  | .atom (_ + 5) => .const false
  | .neg a => .neg (schemaSubst2 b0 b1 b2 a)
  | .and a b => .and (schemaSubst2 b0 b1 b2 a) (schemaSubst2 b0 b1 b2 b)
  | .or a b => .or (schemaSubst2 b0 b1 b2 a) (schemaSubst2 b0 b1 b2 b)
  | .imp a b => .imp (schemaSubst2 b0 b1 b2 a) (schemaSubst2 b0 b1 b2 b)
  | .iff a b => .iff (schemaSubst2 b0 b1 b2 a) (schemaSubst2 b0 b1 b2 b)
  | .xorS a b => .xorS (schemaSubst2 b0 b1 b2 a) (schemaSubst2 b0 b1 b2 b)
  | .majS a b c => .majS (schemaSubst2 b0 b1 b2 a) (schemaSubst2 b0 b1 b2 b) (schemaSubst2 b0 b1 b2 c)

private theorem schemaSubst2_toSigmaB0 (b0 b1 b2 : Bool) (T0 T1 : SigmaB0Form) :
    ∀ p : PropSchema,
      (schemaSubst2 b0 b1 b2 p).toSigmaB0 (v0EnvOf [T0, T1]) =
        p.toSigmaB0 (v0EnvOf [.const b0, .const b1, .const b2, T0, T1,
          .const false, .const false, .const false, .const false, .const false])
  | .const _ | .atom 0 | .atom 1 | .atom 2 | .atom 3 | .atom 4 => rfl
  | .atom (k + 5) => by rcases k with _ | _ | _ | _ | _ | k <;> rfl
  | .neg a => congrArg SigmaB0Form.neg (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a)
  | .and a b => congrArg₂ SigmaB0Form.and
      (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a) (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 b)
  | .or a b => congrArg₂ SigmaB0Form.or
      (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a) (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 b)
  | .imp a b => congrArg₂ SigmaB0Form.imp
      (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a) (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 b)
  | .iff a b => congrArg₂ SigmaB0Form.iff
      (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a) (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 b)
  | .xorS a b => congrArg₂ SigmaB0Form.xorForm
      (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a) (schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 b)
  | .majS a b c => by
      dsimp only [schemaSubst2, PropSchema.toSigmaB0]
      rw [schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 a,
        schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 b, schemaSubst2_toSigmaB0 b0 b1 b2 T0 T1 c]

private def v0_pos_iff_true (φ : SigmaB0Form) : V0ExtProof [φ] [φ.iff (.const true)] :=
  v0W (buildV0ExtTT (v0EnvOf [φ]) 1 [.atom 0] [.iff (.atom 0) (.const true)] (by decide)) (by v0r) (by v0r)

private def v0_neg_iff_false (φ : SigmaB0Form) : V0ExtProof [.neg φ] [φ.iff (.const false)] :=
  v0W (buildV0ExtTT (v0EnvOf [φ]) 1 [.neg (.atom 0)] [.iff (.atom 0) (.const false)] (by decide))
    (by v0r) (by v0r)

/-- Any member `φ ∈ l` makes `(orListForm l) ↔ ⊤` provable in `V0ExtProof`. -/
def v0_orList_true_of_mem : {l : List SigmaB0Form} → {φ : SigmaB0Form} →
    φ ∈ l → V0ExtProof [φ] [(orListForm l).iff (.const true)]
  | [], _, h => nomatch h
  | [x], φ, h => by
      have hx : φ = x := List.mem_singleton.mp h
      rw [hx]; exact v0_pos_iff_true x
  | a :: b :: t, φ, h =>
      if hφa : φ = a then by
        rw [hφa]
        change V0ExtProof [a] [SigmaB0Form.iff (.or a (orListForm (b :: t))) (.const true)]
        exact v0W (buildV0ExtTT (v0EnvOf [a, orListForm (b :: t)]) 2
          [.atom 0] [.iff (.or (.atom 0) (.atom 1)) (.const true)] (by decide)) (by v0r) (by v0r)
      else
        let h' : φ ∈ b :: t := (List.mem_cons.mp h).resolve_left hφa
        by
          change V0ExtProof [φ] [SigmaB0Form.iff (.or a (orListForm (b :: t))) (.const true)]
          exact v0Cut1 ((orListForm (b :: t)).iff (.const true))
            (v0_orList_true_of_mem h')
            (v0W (buildV0ExtTT (v0EnvOf [a, orListForm (b :: t)]) 2
              [.iff (.atom 1) (.const true)] [.iff (.or (.atom 0) (.atom 1)) (.const true)] (by decide))
              (by v0r) (by v0r))

/-- Negations of every member of `l` yield `(orListForm l) ↔ ⊥` in `V0ExtProof`. -/
def v0_orList_false_of_all {Γ : List SigmaB0Form} : {l : List SigmaB0Form} →
    (∀ φ ∈ l, V0ExtProof Γ [.neg φ]) → V0ExtProof Γ [(orListForm l).iff (.const false)]
  | [], _ => by
      change V0ExtProof Γ [SigmaB0Form.iff (.const false) (.const false)]
      exact v0IffFalseRefl Γ
  | [x], h => by
      change V0ExtProof Γ [SigmaB0Form.iff x (.const false)]
      exact v0Cut1 (.neg x) (h x List.mem_cons_self) (v0W (v0_neg_iff_false x) (by v0r) (by v0r))
  | a :: b :: t, h => by
      have ha := v0Cut1 (.neg a) (h a List.mem_cons_self) (v0W (v0_neg_iff_false a) (by v0r) (by v0r))
      have hb := v0_orList_false_of_all (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
      change V0ExtProof Γ [SigmaB0Form.iff (.or a (orListForm (b :: t))) (.const false)]
      exact v0Cut1 (a.iff (.const false)) ha
        (v0Cut1 ((orListForm (b :: t)).iff (.const false)) (v0W hb (by v0r) (by v0r))
          (v0W (buildV0ExtTT (v0EnvOf [a, orListForm (b :: t)]) 2
            [.iff (.atom 0) (.const false), .iff (.atom 1) (.const false)]
            [.iff (.or (.atom 0) (.atom 1)) (.const false)] (by decide)) (by v0r) (by v0r)))

private def v0_nc1_bfvNode_eval (m t : Nat) (hm : 30 < m) (ht : 30 < t)
    (Γ : List SigmaB0Form) (b0 b1 b2 : Bool) (outS : PropSchema)
    (htt : ttValid 2 [] [.iff (schemaSubst2 b0 b1 b2 bfvGateSchema) outS] = true)
    (hg0 : V0ExtProof Γ [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g0).iff (.const b0)])
    (hg1 : V0ExtProof Γ [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g1).iff (.const b1)])
    (hg2 : V0ExtProof Γ [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g2).iff (.const b2)]) :
    V0ExtProof (.lt (.var t) (.var nvM) :: Γ)
      [(bfvNodeMJ nc1BFVSpec sBFV m t).iff
        (outS.toSigmaB0 (v0EnvOf
          [ nc1Val (.var t) (.add (.var m) (.var m))
          , nc1Val (.var t) (.add (.add (.var m) (.var m)) .one) ]))] := by
  let v0 := nc1Val (.var t) (.add (.var m) (.var m))
  let v1 := nc1Val (.var t) (.add (.add (.var m) (.var m)) .one)
  let envL := v0EnvOf [bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g0,
    bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g1, bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g2,
    bfvTapMJ nc1BFVSpec sBFV m t 0, bfvTapMJ nc1BFVSpec sBFV m t 1,
    bfvTapMJ nc1BFVSpec sBFV m t 2, bfvTapMJ nc1BFVSpec sBFV m t 3,
    bfvTapMJ nc1BFVSpec sBFV m t 4, bfvTapMJ nc1BFVSpec sBFV m t 5,
    bfvTapMJ nc1BFVSpec sBFV m t 6]
  let envM := v0EnvOf [.const b0, .const b1, .const b2, v0, v1,
    .const false, .const false, .const false, .const false, .const false]
  have hcong := v0PropIffCong envL envM (.lt (.var t) (.var nvM) :: Γ) (fun k =>
    match k with
    | 0 => v0W hg0 (by v0r) (by v0r)
    | 1 => v0W hg1 (by v0r) (by v0r)
    | 2 => v0W hg2 (by v0r) (by v0r)
    | 3 => v0W (v0_nc1_tap0 m t hm ht) (by v0r) (by v0r)
    | 4 => v0W (v0_nc1_tap1 m t hm ht) (by v0r) (by v0r)
    | 5 => v0W (v0_nc1_tap_false m t hm 2 (by decide)) (by v0r) (by v0r)
    | 6 => v0W (v0_nc1_tap_false m t hm 3 (by decide)) (by v0r) (by v0r)
    | 7 => v0W (v0_nc1_tap_false m t hm 4 (by decide)) (by v0r) (by v0r)
    | 8 => v0W (v0_nc1_tap_false m t hm 5 (by decide)) (by v0r) (by v0r)
    | 9 => v0W (v0_nc1_tap_false m t hm 6 (by decide)) (by v0r) (by v0r)
    | _ + 10 => v0IffFalseRefl (.lt (.var t) (.var nvM) :: Γ)) bfvGateSchema
  have heval := buildV0ExtTT (v0EnvOf [v0, v1]) 2 []
    [.iff (schemaSubst2 b0 b1 b2 bfvGateSchema) outS] htt
  dsimp only [List.map, PropSchema.toSigmaB0] at heval
  rw [schemaSubst2_toSigmaB0] at heval
  exact v0Cut1 ((bfvNodeMJ nc1BFVSpec sBFV m t).iff (bfvGateSchema.toSigmaB0 envM)) hcong
    (v0Cut1 ((bfvGateSchema.toSigmaB0 envM).iff (outS.toSigmaB0 (v0EnvOf [v0, v1])))
      (v0W heval (by v0r) (by v0r))
      (v0W (v0IffTrans (bfvNodeMJ nc1BFVSpec sBFV m t) (bfvGateSchema.toSigmaB0 envM)
        (outS.toSigmaB0 (v0EnvOf [v0, v1]))) (by v0r) (by v0r)))

private def v0_nc1_subMJ_iff {m t : Nat} (hm : 30 < m) (φ ψ : SigmaB0Form)
    (hsh : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var 4 (.var m)) 5 (.var t)) NumTerm.var φ ψ) :
    V0ExtProof [] [(bfvSubMJ nc1BFVSpec m t φ).iff ψ] :=
  v0IffOfShape _ _ (sameArithShapeEnv_trans
    (sameArithShapeEnv_symm' _ _ _ _ (sameArithShapeEnv_substNum2_env
      (x₁ := 4) (x₂ := 5) (v₁ := m) (v₂ := t) (by decide) (by omega) φ NumTerm.var rfl rfl)) hsh)

private def v0_nc1_subMJ_g0_iff (m t : Nat) (hm : 30 < m) :
    V0ExtProof [] [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g0).iff (nc1At (.var t) (.var m) nsOr)] :=
  v0_nc1_subMJ_iff hm _ _ (sameShape_nc1At nsOr
    (fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen]
      simp [updateEnv, show (nvM : Nat) ≠ 4 by decide, show (nvM : Nat) ≠ 5 by decide])
    (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
    (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (4 : Nat) ≠ 5 by decide]))

private def v0_nc1_subMJ_g1_iff (m t : Nat) (hm : 30 < m) :
    V0ExtProof [] [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g1).iff
      (orListForm
        [ nc1At (.var t) (.var m) nsNeg, nc1At (.var t) (.var m) nsTop
        , nc1At (.var t) (.var m) nsVar, nc1At (.var t) (.var m) nsBot ])] :=
  let hA (X : Nat) : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var 4 (.var m)) 5 (.var t)) NumTerm.var
      (nc1At (.var 5) (.var 4) X) (nc1At (.var t) (.var m) X) :=
    sameShape_nc1At X
      (fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        simp [updateEnv, show (nvM : Nat) ≠ 4 by decide, show (nvM : Nat) ≠ 5 by decide])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (4 : Nat) ≠ 5 by decide])
  v0_nc1_subMJ_iff hm _ _ ⟨hA nsNeg, hA nsTop, hA nsVar, hA nsBot⟩

private def v0_nc1_subMJ_g2_iff (m t : Nat) (hm : 30 < m) :
    V0ExtProof [] [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.g2).iff
      (orListForm
        [ nc1At (.var t) (.var m) nsTop, nc1At (.var t) (.var m) nsVar
        , nc1At (.var t) (.var m) nsBot ])] :=
  let hA (X : Nat) : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var 4 (.var m)) 5 (.var t)) NumTerm.var
      (nc1At (.var 5) (.var 4) X) (nc1At (.var t) (.var m) X) :=
    sameShape_nc1At X
      (fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        simp [updateEnv, show (nvM : Nat) ≠ 4 by decide, show (nvM : Nat) ≠ 5 by decide])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (4 : Nat) ≠ 5 by decide])
  v0_nc1_subMJ_iff hm _ _ ⟨hA nsTop, hA nsVar, hA nsBot⟩

private theorem nc1_bfvClauseMJ_eq (m t : Nat) :
    bfvClauseMJ nc1BFVSpec sBFV m t =
      .and
        (.imp (.le (.var nvA) (.var m))
          ((nc1Val (.var t) (.var m)).iff (bfvSubMJ nc1BFVSpec m t nc1BFVSpec.leaf)))
        (.imp (.and (.lt .zero (.var m)) (.lt (.var m) (.var nvA)))
          ((nc1Val (.var t) (.var m)).iff (bfvNodeMJ nc1BFVSpec sBFV m t))) :=
  rfl

private def v0_nc1_subMJ_leaf_iff (m t : Nat) (hm : 30 < m) (ht : 30 < t) :
    V0ExtProof [] [(bfvSubMJ nc1BFVSpec m t nc1BFVSpec.leaf).iff (nc1AtomVal (.var t) (.var m))] :=
  v0_nc1_subMJ_iff hm _ _ (sameShape_nc1AtomVal
    rfl (by simp [numTermHasVar]; omega) rfl (by simp [numTermHasVar]; omega)
    (fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen]
      simp [updateEnv, show (nvM : Nat) ≠ 4 by decide, show (nvM : Nat) ≠ 5 by decide])
    (fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen]
      simp [updateEnv, show (nvN : Nat) ≠ 4 by decide, show (nvN : Nat) ≠ 5 by decide])
    (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
    (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (4 : Nat) ≠ 5 by decide]))

/-- Leaf value equivalence `nc1Val t m ↔ nc1AtomVal t m` when `nvA ≤ m < 2 * nvA`. -/
def v0_nc1_val_leaf (t m : NumTerm)
    (ht19 : numTermHasVar 19 t = false) (hm19 : numTermHasVar 19 m = false) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, .lt t (.var nvM), .le (.var nvA) m, .lt m nc1TwoA]
      [(nc1Val t m).iff (nc1AtomVal t m)] := by
  refine v0LetVar t 30 fun vt hvt => v0LetVar m 30 fun vm hvm => ?_
  have hvt30 : 30 < vt := by omega
  have hvm30 : 30 < vm := by omega
  have hmb : bfvBMax nc1BFVSpec < vm := lt_of_le_of_lt nc1BFVSpec_bfvBMax_le hvm30
  have htb : bfvBMax nc1BFVSpec < vt := lt_of_le_of_lt nc1BFVSpec_bfvBMax_le hvt30
  have hltM : V0ExtProof [.eq (.var vt) t, .lt t (.var nvM)] [.lt (.var vt) (.var nvM)] :=
    v0Arith2 (.eq (.var vt) t) (.lt t (.var nvM)) (.lt (.var vt) (.var nvM)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hltA : V0ExtProof [.eq (.var vm) m, .lt m nc1TwoA] [.lt (.var vm) nc1TwoA] :=
    v0Arith2 (.eq (.var vm) m) (.lt m nc1TwoA) (.lt (.var vm) nc1TwoA) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hleA : V0ExtProof [.eq (.var vm) m, .le (.var nvA) m] [.le (.var nvA) (.var vm)] :=
    v0Arith2 (.eq (.var vm) m) (.le (.var nvA) m) (.le (.var nvA) (.var vm)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hbfv := bfvUseForm nc1BFVSpec sBFV vm vt hmb htb
  rw [nc1_bfvClauseMJ_eq vm vt] at hbfv
  have h2a : bfvTwoA nc1BFVSpec = nc1TwoA := rfl
  have hw : nc1BFVSpec.wTerm = .var nvM := rfl
  rw [h2a, hw] at hbfv
  have hsub0 : V0ExtProof [bfvForm nc1BFVSpec sBFV, .lt (.var vm) nc1TwoA, .lt (.var vt) (.var nvM),
      .le (.var nvA) (.var vm)]
      [(nc1Val (.var vt) (.var vm)).iff (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.leaf)] :=
    v0Cut1 _ (v0W hbfv (by v0r) (by v0r))
      (v0AndL _ _ (v0_imp_elim_mem (.le (.var nvA) (.var vm))
        ((nc1Val (.var vt) (.var vm)).iff (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.leaf))
        (by v0r) (by v0r)))
  have hsub : V0ExtProof [bfvForm nc1BFVSpec sBFV, .lt (.var vm) nc1TwoA, .lt (.var vt) (.var nvM),
      .le (.var nvA) (.var vm)] [(nc1Val (.var vt) (.var vm)).iff (nc1AtomVal (.var vt) (.var vm))] :=
    v0Cut1 _ hsub0 (v0Cut1 _ (v0W (v0_nc1_subMJ_leaf_iff vm vt hvm30 hvt30) (by v0r) (by v0r))
      (v0W (v0IffTrans (nc1Val (.var vt) (.var vm))
        (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.leaf) (nc1AtomVal (.var vt) (.var vm))) (by v0r) (by v0r)))
  have hc1 := v0_nc1Val_iff_eqCong (.var vt) (.var vm) t m
  have hc2 := v0_nc1AtomVal_iff_eqCong (.var vt) (.var vm) t m
    (by simp [numTermHasVar]; omega) ht19 (by simp [numTermHasVar]; omega) hm19
  have htrans := buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var vm), nc1AtomVal (.var vt) (.var vm),
    nc1Val t m, nc1AtomVal t m]) 4
    [.iff (.atom 0) (.atom 1), .iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
    [.iff (.atom 2) (.atom 3)] (by decide)
  refine v0Cut1 (.lt (.var vt) (.var nvM)) (v0W hltM (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vm) nc1TwoA) (v0W hltA (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.var nvA) (.var vm)) (v0W hleA (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (.var vm)).iff (nc1AtomVal (.var vt) (.var vm)))
    (v0W hsub (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (.var vm)).iff (nc1Val t m)) (v0W hc1 (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1AtomVal (.var vt) (.var vm)).iff (nc1AtomVal t m)) (v0W hc2 (by v0r) (by v0r)) ?_
  exact v0W htrans (by v0r) (by v0r)

private def v0_nc1_val_gate (t m : NumTerm) (X : Nat) (hX : X ∈ nc1NodeTags)
    (b0 b1 b2 : Bool) (outS : PropSchema)
    (hb0 : b0 = decide (X = nsOr))
    (hb1 : b1 = decide (X ∈ [nsNeg, nsTop, nsVar, nsBot]))
    (hb2 : b2 = decide (X ∈ [nsTop, nsVar, nsBot]))
    (htt : ttValid 2 [] [.iff (schemaSubst2 b0 b1 b2 bfvGateSchema) outS] = true) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m,
        .lt m (.var nvA), nc1At t m X]
      [(nc1Val t m).iff (outS.toSigmaB0
        (v0EnvOf [nc1Val t (.add m m), nc1Val t (.add (.add m m) .one)]))] := by
  refine v0LetVar t 30 fun vt hvt => v0LetVar m 30 fun vm hvm => ?_
  have hvt30 : 30 < vt := by omega
  have hvm30 : 30 < vm := by omega
  have hmb : bfvBMax nc1BFVSpec < vm := lt_of_le_of_lt nc1BFVSpec_bfvBMax_le hvm30
  have htb : bfvBMax nc1BFVSpec < vt := lt_of_le_of_lt nc1BFVSpec_bfvBMax_le hvt30
  have hltM : V0ExtProof [.eq (.var vt) t, .lt t (.var nvM)] [.lt (.var vt) (.var nvM)] :=
    v0Arith2 (.eq (.var vt) t) (.lt t (.var nvM)) (.lt (.var vt) (.var nvM)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hlt0 : V0ExtProof [.eq (.var vm) m, .lt .zero m] [.lt .zero (.var vm)] :=
    v0Arith2 (.eq (.var vm) m) (.lt .zero m) (.lt .zero (.var vm)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hltA : V0ExtProof [.eq (.var vm) m, .lt m (.var nvA)] [.lt (.var vm) (.var nvA)] :=
    v0Arith2 (.eq (.var vm) m) (.lt m (.var nvA)) (.lt (.var vm) (.var nvA)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hlt2A : V0ExtProof [.lt (.var vm) (.var nvA)] [.lt (.var vm) nc1TwoA] :=
    v0Arith1 (.lt (.var vm) (.var nvA)) (.lt (.var vm) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢; omega
  have hAt := v0_nc1At_eqCong X t m (.var vt) (.var vm)
  have hAtEq : V0ExtProof [.eq (.var vt) t, .eq (.var vm) m, nc1At t m X]
      [nc1At (.var vt) (.var vm) X] := by
    refine v0Cut1 (.eq t (.var vt))
      (v0Arith1 (.eq (.var vt) t) (.eq t (.var vt)) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
    refine v0Cut1 (.eq m (.var vm))
      (v0Arith1 (.eq (.var vm) m) (.eq m (.var vm)) rfl rfl fun _ _ h => by
        dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
    exact v0W hAt (by v0r) (by v0r)
  let Γ0 := [nc1NodePropBody (.var vt) (.var vm), nc1At (.var vt) (.var vm) X]
  have hneg : ∀ Y ∈ nc1NodeTags, Y ≠ X →
      V0ExtProof Γ0 [.neg (nc1At (.var vt) (.var vm) Y)] := fun Y hY hne =>
    v0W (v0_nc1_tag_neg (.var vt) (.var vm) hX hY hne.symm) (by v0r) (by v0r)
  have hg0' : V0ExtProof Γ0 [(nc1At (.var vt) (.var vm) nsOr).iff (.const b0)] := by
    if hOr : X = nsOr then
      have hb0' : b0 = true := by rw [hb0, hOr]; decide
      rw [hb0']
      have h0 : V0ExtProof Γ0 [(nc1At (.var vt) (.var vm) X).iff (.const true)] :=
        v0W (v0_pos_iff_true (nc1At (.var vt) (.var vm) X)) (by v0r) (by v0r)
      rw [hOr] at h0; exact h0
    else
      have hb0' : b0 = false := by rw [hb0]; exact decide_eq_false hOr
      rw [hb0']
      have h0 := hneg nsOr (by decide) (Ne.symm hOr)
      exact v0Cut1 (.neg (nc1At (.var vt) (.var vm) nsOr)) h0
        (v0W (v0_neg_iff_false (nc1At (.var vt) (.var vm) nsOr)) (by v0r) (by v0r))
  have hg0 : V0ExtProof Γ0 [(bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g0).iff (.const b0)] :=
    v0Cut1 ((bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g0).iff (nc1At (.var vt) (.var vm) nsOr))
      (v0W (v0_nc1_subMJ_g0_iff vm vt hvm30) (by v0r) (by v0r))
      (v0Cut1 ((nc1At (.var vt) (.var vm) nsOr).iff (.const b0)) (v0W hg0' (by v0r) (by v0r))
        (v0W (v0IffTrans (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g0)
          (nc1At (.var vt) (.var vm) nsOr) (.const b0)) (by v0r) (by v0r)))
  let g1Tgt := orListForm
    [ nc1At (.var vt) (.var vm) nsNeg, nc1At (.var vt) (.var vm) nsTop
    , nc1At (.var vt) (.var vm) nsVar, nc1At (.var vt) (.var vm) nsBot ]
  have hg1' : V0ExtProof Γ0 [g1Tgt.iff (.const b1)] := by
    if h1 : X ∈ [nsNeg, nsTop, nsVar, nsBot] then
      have hb1' : b1 = true := by rw [hb1]; exact decide_eq_true h1
      rw [hb1']
      have hm : nc1At (.var vt) (.var vm) X ∈
          [ nc1At (.var vt) (.var vm) nsNeg, nc1At (.var vt) (.var vm) nsTop
          , nc1At (.var vt) (.var vm) nsVar, nc1At (.var vt) (.var vm) nsBot ] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
        rcases h1 with rfl | rfl | rfl | rfl <;> simp
      exact v0W (v0_orList_true_of_mem hm) (by v0r) (by v0r)
    else
      have hb1' : b1 = false := by rw [hb1]; exact decide_eq_false h1
      rw [hb1']
      have hn1 := hneg nsNeg (by decide) (fun he => h1 (by rw [he]; simp))
      have hn2 := hneg nsTop (by decide) (fun he => h1 (by rw [he]; simp))
      have hn3 := hneg nsVar (by decide) (fun he => h1 (by rw [he]; simp))
      have hn4 := hneg nsBot (by decide) (fun he => h1 (by rw [he]; simp))
      exact v0_orList_false_of_all (l :=
        [ nc1At (.var vt) (.var vm) nsNeg, nc1At (.var vt) (.var vm) nsTop
        , nc1At (.var vt) (.var vm) nsVar, nc1At (.var vt) (.var vm) nsBot ])
        fun ψ hψ =>
          if e1 : ψ = nc1At (.var vt) (.var vm) nsNeg then by rw [e1]; exact hn1
          else if e2 : ψ = nc1At (.var vt) (.var vm) nsTop then by rw [e2]; exact hn2
          else if e3 : ψ = nc1At (.var vt) (.var vm) nsVar then by rw [e3]; exact hn3
          else
            have e4 : ψ = nc1At (.var vt) (.var vm) nsBot := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl | rfl
              · exact absurd rfl e1
              · exact absurd rfl e2
              · exact absurd rfl e3
              · rfl
            by rw [e4]; exact hn4
  have hg1 : V0ExtProof Γ0 [(bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g1).iff (.const b1)] :=
    v0Cut1 ((bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g1).iff g1Tgt)
      (v0W (v0_nc1_subMJ_g1_iff vm vt hvm30) (by v0r) (by v0r))
      (v0Cut1 (g1Tgt.iff (.const b1)) (v0W hg1' (by v0r) (by v0r))
        (v0W (v0IffTrans (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g1) g1Tgt (.const b1)) (by v0r) (by v0r)))
  let g2Tgt := orListForm
    [ nc1At (.var vt) (.var vm) nsTop, nc1At (.var vt) (.var vm) nsVar
    , nc1At (.var vt) (.var vm) nsBot ]
  have hg2' : V0ExtProof Γ0 [g2Tgt.iff (.const b2)] := by
    if h2 : X ∈ [nsTop, nsVar, nsBot] then
      have hb2' : b2 = true := by rw [hb2]; exact decide_eq_true h2
      rw [hb2']
      have hm : nc1At (.var vt) (.var vm) X ∈
          [ nc1At (.var vt) (.var vm) nsTop, nc1At (.var vt) (.var vm) nsVar
          , nc1At (.var vt) (.var vm) nsBot ] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢
        rcases h2 with rfl | rfl | rfl <;> simp
      exact v0W (v0_orList_true_of_mem hm) (by v0r) (by v0r)
    else
      have hb2' : b2 = false := by rw [hb2]; exact decide_eq_false h2
      rw [hb2']
      have hn1 := hneg nsTop (by decide) (fun he => h2 (by rw [he]; simp))
      have hn2 := hneg nsVar (by decide) (fun he => h2 (by rw [he]; simp))
      have hn3 := hneg nsBot (by decide) (fun he => h2 (by rw [he]; simp))
      exact v0_orList_false_of_all (l :=
        [ nc1At (.var vt) (.var vm) nsTop, nc1At (.var vt) (.var vm) nsVar
        , nc1At (.var vt) (.var vm) nsBot ])
        fun ψ hψ =>
          if e1 : ψ = nc1At (.var vt) (.var vm) nsTop then by rw [e1]; exact hn1
          else if e2 : ψ = nc1At (.var vt) (.var vm) nsVar then by rw [e2]; exact hn2
          else
            have e3 : ψ = nc1At (.var vt) (.var vm) nsBot := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl
              · exact absurd rfl e1
              · exact absurd rfl e2
              · rfl
            by rw [e3]; exact hn3
  have hg2 : V0ExtProof Γ0 [(bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g2).iff (.const b2)] :=
    v0Cut1 ((bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g2).iff g2Tgt)
      (v0W (v0_nc1_subMJ_g2_iff vm vt hvm30) (by v0r) (by v0r))
      (v0Cut1 (g2Tgt.iff (.const b2)) (v0W hg2' (by v0r) (by v0r))
        (v0W (v0IffTrans (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.g2) g2Tgt (.const b2)) (by v0r) (by v0r)))
  have hgate := v0_nc1_bfvNode_eval vm vt hvm30 hvt30 Γ0 b0 b1 b2 outS htt hg0 hg1 hg2
  have hbfv := bfvUseForm nc1BFVSpec sBFV vm vt hmb htb
  rw [nc1_bfvClauseMJ_eq vm vt] at hbfv
  have h2a : bfvTwoA nc1BFVSpec = nc1TwoA := rfl
  have hw : nc1BFVSpec.wTerm = .var nvM := rfl
  rw [h2a, hw] at hbfv
  have hvalNode : V0ExtProof [bfvForm nc1BFVSpec sBFV, .lt (.var vm) nc1TwoA, .lt (.var vt) (.var nvM),
      .lt .zero (.var vm), .lt (.var vm) (.var nvA)]
      [(nc1Val (.var vt) (.var vm)).iff (bfvNodeMJ nc1BFVSpec sBFV vm vt)] := by
    refine v0Cut1 _ (v0W hbfv (by v0r) (by v0r)) (v0AndL _ _ ?_)
    have hand : V0ExtProof
        [ .imp (.le (.var nvA) (.var vm)) ((nc1Val (.var vt) (.var vm)).iff (bfvSubMJ nc1BFVSpec vm vt nc1BFVSpec.leaf))
        , .imp (.and (.lt .zero (.var vm)) (.lt (.var vm) (.var nvA)))
            ((nc1Val (.var vt) (.var vm)).iff (bfvNodeMJ nc1BFVSpec sBFV vm vt))
        , bfvForm nc1BFVSpec sBFV, .lt (.var vm) nc1TwoA, .lt (.var vt) (.var nvM)
        , .lt .zero (.var vm), .lt (.var vm) (.var nvA) ]
        [.and (.lt .zero (.var vm)) (.lt (.var vm) (.var nvA))] :=
      .andR _ _
        (v0W (.ax (.lt .zero (.var vm))) (by v0r) (by v0r))
        (v0W (.ax (.lt (.var vm) (.var nvA))) (by v0r) (by v0r))
    exact v0Cut1 (.and (.lt .zero (.var vm)) (.lt (.var vm) (.var nvA))) hand
      (v0_imp_elim_mem (.and (.lt .zero (.var vm)) (.lt (.var vm) (.var nvA)))
        ((nc1Val (.var vt) (.var vm)).iff (bfvNodeMJ nc1BFVSpec sBFV vm vt))
        (by v0m) (by v0m))
  have heq2m : V0ExtProof [.eq (.var vm) m] [.eq (.add (.var vm) (.var vm)) (.add m m)] :=
    v0Arith1 (.eq (.var vm) m) (.eq (.add (.var vm) (.var vm)) (.add m m)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; rw [h]
  have heq2m1 : V0ExtProof [.eq (.var vm) m]
      [.eq (.add (.add (.var vm) (.var vm)) .one) (.add (.add m m) .one)] :=
    v0Arith1 (.eq (.var vm) m) (.eq (.add (.add (.var vm) (.var vm)) .one) (.add (.add m m) .one))
      rfl rfl fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; rw [h]
  let env1 := v0EnvOf [nc1Val (.var vt) (.add (.var vm) (.var vm)),
    nc1Val (.var vt) (.add (.add (.var vm) (.var vm)) .one)]
  let env2 := v0EnvOf [nc1Val t (.add m m), nc1Val t (.add (.add m m) .one)]
  have houtCong : V0ExtProof [.eq (.var vt) t, .eq (.var vm) m]
      [(outS.toSigmaB0 env1).iff (outS.toSigmaB0 env2)] :=
    v0PropIffCong env1 env2 [.eq (.var vt) t, .eq (.var vm) m] (fun k =>
      match k with
      | 0 => v0Cut1 (.eq (.add (.var vm) (.var vm)) (.add m m)) (v0W heq2m (by v0r) (by v0r))
          (v0W (v0_nc1Val_iff_eqCong (.var vt) (.add (.var vm) (.var vm)) t (.add m m)) (by v0r) (by v0r))
      | 1 => v0Cut1 (.eq (.add (.add (.var vm) (.var vm)) .one) (.add (.add m m) .one))
          (v0W heq2m1 (by v0r) (by v0r))
          (v0W (v0_nc1Val_iff_eqCong (.var vt) (.add (.add (.var vm) (.var vm)) .one)
            t (.add (.add m m) .one)) (by v0r) (by v0r))
      | _ + 2 => v0IffFalseRefl [.eq (.var vt) t, .eq (.var vm) m]) outS
  have hvalCong := v0_nc1Val_iff_eqCong (.var vt) (.var vm) t m
  have hnode := v0_nc1_node_prop_any (.var vt) (.var vm)
    (by simp [numTermHasVar]; omega) (by simp [numTermHasVar]; omega)
    (by simp [numTermHasVar]; omega) (by simp [numTermHasVar]; omega)
  refine v0Cut1 (.lt (.var vt) (.var nvM)) (v0W hltM (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (.var vm)) (v0W hlt0 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vm) (.var nvA)) (v0W hltA (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vm) nc1TwoA) (v0W hlt2A (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1NodePropBody (.var vt) (.var vm)) (v0W hnode (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1At (.var vt) (.var vm) X) (v0W hAtEq (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (.var vm)).iff (bfvNodeMJ nc1BFVSpec sBFV vm vt))
    (v0W hvalNode (by v0r) (by v0r)) ?_
  refine v0Cut1 ((bfvNodeMJ nc1BFVSpec sBFV vm vt).iff (outS.toSigmaB0 env1))
    (v0W hgate (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (.var vm)).iff (outS.toSigmaB0 env1))
    (v0W (v0IffTrans _ (bfvNodeMJ nc1BFVSpec sBFV vm vt) _) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (.var vm)).iff (nc1Val t m)) (v0W hvalCong (by v0r) (by v0r)) ?_
  refine v0Cut1 ((outS.toSigmaB0 env1).iff (outS.toSigmaB0 env2)) (v0W houtCong (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var vm), outS.toSigmaB0 env1,
    nc1Val t m, outS.toSigmaB0 env2]) 4
    [.iff (.atom 0) (.atom 1), .iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
    [.iff (.atom 2) (.atom 3)] (by decide)) (by v0r) (by v0r)

/-- Conjunction gate evaluation: `nc1Val t m ↔ nc1Val t (2m) ∧ nc1Val t (2m+1)`. -/
def v0_nc1_val_and (t m : NumTerm) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m,
        .lt m (.var nvA), nc1At t m nsAnd]
      [(nc1Val t m).iff (.and (nc1Val t (.add m m)) (nc1Val t (.add (.add m m) .one)))] :=
  v0_nc1_val_gate t m nsAnd (by decide) false false false (.and (.atom 0) (.atom 1))
    rfl rfl rfl (by decide)

/-- Disjunction gate evaluation: `nc1Val t m ↔ nc1Val t (2m) ∨ nc1Val t (2m+1)`. -/
def v0_nc1_val_or (t m : NumTerm) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m,
        .lt m (.var nvA), nc1At t m nsOr]
      [(nc1Val t m).iff (.or (nc1Val t (.add m m)) (nc1Val t (.add (.add m m) .one)))] :=
  v0_nc1_val_gate t m nsOr (by decide) true false false (.or (.atom 0) (.atom 1))
    rfl rfl rfl (by decide)

/-- Negation gate evaluation: `nc1Val t m ↔ ¬ nc1Val t (2m)`. -/
def v0_nc1_val_neg (t m : NumTerm) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m,
        .lt m (.var nvA), nc1At t m nsNeg]
      [(nc1Val t m).iff (.neg (nc1Val t (.add m m)))] :=
  v0_nc1_val_gate t m nsNeg (by decide) false true false (.neg (.atom 0))
    rfl rfl rfl (by decide)

/-- Copy-down gate evaluation for internal atomic tags (`Top`, `Bot`, `Var`): `nc1Val t m ↔ nc1Val t (2m)`. -/
def v0_nc1_val_copy (t m : NumTerm) (X : Nat) (hX : X ∈ [nsTop, nsBot, nsVar]) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m,
        .lt m (.var nvA), nc1At t m X]
      [(nc1Val t m).iff (nc1Val t (.add m m))] := by
  have hX' : X ∈ nc1NodeTags := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;> decide
  have hb0 : false = decide (X = nsOr) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;> rfl
  have hb1 : true = decide (X ∈ [nsNeg, nsTop, nsVar, nsBot]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;> rfl
  have hb2 : true = decide (X ∈ [nsTop, nsVar, nsBot]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;> rfl
  exact v0_nc1_val_gate t m X hX' false true true (.atom 0) hb0 hb1 hb2 (by decide)

/-- Witness formula expressing that node `(t, m)` evaluates true via an input literal bit in
`sAlpha`. -/
def nc1VarEx (t m : NumTerm) : SigmaB0Form :=
  .bEx 19 (.var nvN) (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19)) (.mem (.var 19) sAlpha))

/-- Atomic-gate invariant conjunction for node `(t, m)`: `nsTop`, `nsBot`, and `nsVar` truth
evaluation. -/
def nc1AtomInvBody (t m : NumTerm) : SigmaB0Form :=
  andListForm
    [ .imp (nc1At t m nsTop) (nc1Val t m)
    , .imp (nc1At t m nsBot) (.neg (nc1Val t m))
    , .imp (nc1At t m nsVar) (.iff (nc1Val t m) (nc1VarEx t m)) ]

private theorem sameShape_varLit3D_env {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ m₁ m₂ v₁ v₂ : NumTerm}
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂
      (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ v₁)
      (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ v₂) := by
  refine ⟨rfl, fun ρ L hC => ?_⟩
  have h1 := hm ρ L hC; have h2 := hM ρ L hC; have h3 := ht ρ L hC
  have h4 := hN ρ L hC; have h5 := hv ρ L hC
  change evalSub s₁ ρ L (.add (.mul (.add (.mul m₁ (.var nvM)) t₁) (.var nvN)) v₁) =
    evalSub s₂ ρ L (.add (.mul (.add (.mul m₂ (.var nvM)) t₂) (.var nvN)) v₂)
  dsimp only [evalSub, NumTerm.evalLen] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5]

private theorem sameShape_varLit3D_subst (t m s : NumTerm)
    (ht19 : numTermHasVar 19 t = false) (hm19 : numTermHasVar 19 m = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 19 s) NumTerm.var
      (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
      (mem3D nsVarLit (.var nvM) (.var nvN) m t s) :=
  sameShape_varLit3D_env
    (fun ρ L _ => evalSub_update_unused .var 19 s ρ L (.var nvN) rfl)
    (fun ρ L _ => evalSub_update_unused .var 19 s ρ L (.var nvM) rfl)
    (fun ρ L _ => evalSub_update_unused .var 19 s ρ L t ht19)
    (fun ρ L _ => evalSub_update_unused .var 19 s ρ L m hm19)
    (fun ρ L _ => by dsimp only [evalSub]; simp [updateEnv])

private theorem sameShape_nc1VarEx {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ m₁ m₂ : NumTerm}
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false)
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1VarEx t₁ m₁) (nc1VarEx t₂ m₂) :=
  ⟨hN, fun sv =>
    ⟨sameShape_varLit3D_env
      (fun ρ L hC => by
        have h := hN ρ L hC
        change evalSub (updateEnv s₁ 19 sv) ρ L (.var nvN) =
          evalSub (updateEnv s₂ 19 sv) ρ L (.var nvN)
        rw [evalSub_update_unused _ 19 sv ρ L (.var nvN) rfl,
          evalSub_update_unused _ 19 sv ρ L (.var nvN) rfl]
        exact h)
      (fun ρ L hC => by
        have h := hM ρ L hC
        change evalSub (updateEnv s₁ 19 sv) ρ L (.var nvM) =
          evalSub (updateEnv s₂ 19 sv) ρ L (.var nvM)
        rw [evalSub_update_unused _ 19 sv ρ L (.var nvM) rfl,
          evalSub_update_unused _ 19 sv ρ L (.var nvM) rfl]
        exact h)
      (fun ρ L hC => by
        have h := ht ρ L hC
        change evalSub (updateEnv s₁ 19 sv) ρ L t₁ = evalSub (updateEnv s₂ 19 sv) ρ L t₂
        rw [evalSub_update_unused _ 19 sv ρ L t₁ ht19₁,
          evalSub_update_unused _ 19 sv ρ L t₂ ht19₂]
        exact h)
      (fun ρ L hC => by
        have h := hm ρ L hC
        change evalSub (updateEnv s₁ 19 sv) ρ L m₁ = evalSub (updateEnv s₂ 19 sv) ρ L m₂
        rw [evalSub_update_unused _ 19 sv ρ L m₁ hm19₁,
          evalSub_update_unused _ 19 sv ρ L m₂ hm19₂]
        exact h)
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
     ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩⟩

private theorem sameShape_nc1AtomInvBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ m₁ m₂ : NumTerm}
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false)
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (nc1AtomInvBody t₁ m₁) (nc1AtomInvBody t₂ m₂) :=
  ⟨⟨sameShape_nc1At nsTop hM ht hm, sameShape_nc1Val hM ht hm⟩,
    ⟨sameShape_nc1At nsBot hM ht hm, sameShape_nc1Val hM ht hm⟩,
    ⟨sameShape_nc1At nsVar hM ht hm,
      ⟨⟨sameShape_nc1Val hM ht hm, sameShape_nc1VarEx ht19₁ ht19₂ hm19₁ hm19₂ hN hM ht hm⟩,
       ⟨sameShape_nc1VarEx ht19₁ ht19₂ hm19₁ hm19₂ hN hM ht hm, sameShape_nc1Val hM ht hm⟩⟩⟩⟩

private def v0_nc1_varEx_imp (t₁ m₁ t₂ m₂ : NumTerm)
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false) :
    V0ExtProof
      [ .bAll 19 (.var nvN) (.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)))
      , nc1VarEx t₁ m₁ ]
      [nc1VarEx t₂ m₂] := by
  dsimp only [nc1VarEx]
  refine v0BExElimMem 19 (.var nvN)
    (.and (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19)) (.mem (.var 19) sAlpha))
    (by v0m)
    (fun w => .and (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w)) (.mem (.var w) sAlpha))
    (fun w _ =>
      ⟨sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁,
       ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩)
    fun w _ => by
      refine v0AndLMem (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w)) (.mem (.var w) sAlpha)
        (by v0m) ?_
      refine v0BAllUseMem 19 (.var nvN) (.var w)
        (.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)))
        (.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))) (by v0m)
        ⟨sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁,
         sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂⟩
        (v0W (.ax (.lt (.var w) (.var nvN))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))
        (v0_imp_elim_mem (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w)) (by v0m) (by v0m)) ?_
      exact v0BExWit 19 (.var nvN) (.var w)
        (.and (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)) (.mem (.var 19) sAlpha))
        (.and (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w)) (.mem (.var w) sAlpha))
        ⟨sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂,
         ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩
        (v0W (.ax (.lt (.var w) (.var nvN))) (by v0r) (by v0r))
        (.andR (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w)) (.mem (.var w) sAlpha)
          (v0W (.ax (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))) (by v0r) (by v0r))
          (v0W (.ax (.mem (.var w) sAlpha)) (by v0r) (by v0r)))

private def v0_nc1_varEx_iff_of_all (t₁ m₁ t₂ m₂ : NumTerm)
    (ht19₁ : numTermHasVar 19 t₁ = false) (ht19₂ : numTermHasVar 19 t₂ = false)
    (hm19₁ : numTermHasVar 19 m₁ = false) (hm19₂ : numTermHasVar 19 m₂ = false) :
    V0ExtProof
      [ .bAll 19 (.var nvN) (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19))) ]
      [(nc1VarEx t₁ m₁).iff (nc1VarEx t₂ m₂)] := by
  let pAll := SigmaB0Form.bAll 19 (.var nvN) (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
    (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)))
  have h12 : V0ExtProof [pAll]
      [.bAll 19 (.var nvN) (.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
        (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)))] := by
    refine v0BAllIntro 19 (.var nvN) _
      (fun w => .imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
        (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w)))
      (fun w _ =>
        ⟨sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁,
         sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂⟩)
      fun w _ => by
        let i12 := SigmaB0Form.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))
        let i21 := SigmaB0Form.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
        refine v0BAllUseMem 19 (.var nvN) (.var w)
          (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
            (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)))
          (i12.and i21) (by v0m)
          ⟨⟨sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁,
            sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂⟩,
           ⟨sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂,
            sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁⟩⟩
          (v0W (.ax (.lt (.var w) (.var nvN))) (by v0r) (by v0r))
          (v0W (.andL₁ i12 i21 (.ax i12)) (by v0r) (by v0r))
  have h21 : V0ExtProof [pAll]
      [.bAll 19 (.var nvN) (.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19))
        (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19)))] := by
    refine v0BAllIntro 19 (.var nvN) _
      (fun w => .imp (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))
        (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w)))
      (fun w _ =>
        ⟨sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂,
         sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁⟩)
      fun w _ => by
        let i12 := SigmaB0Form.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))
        let i21 := SigmaB0Form.imp (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var w))
          (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var w))
        refine v0BAllUseMem 19 (.var nvN) (.var w)
          (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m₁ t₁ (.var 19))
            (mem3D nsVarLit (.var nvM) (.var nvN) m₂ t₂ (.var 19)))
          (i12.and i21) (by v0m)
          ⟨⟨sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁,
            sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂⟩,
           ⟨sameShape_varLit3D_subst t₂ m₂ (.var w) ht19₂ hm19₂,
            sameShape_varLit3D_subst t₁ m₁ (.var w) ht19₁ hm19₁⟩⟩
          (v0W (.ax (.lt (.var w) (.var nvN))) (by v0r) (by v0r))
          (v0W (.andL₂ i12 i21 (.ax i21)) (by v0r) (by v0r))
  exact v0IffR _ _
    (v0Cut1 _ (v0W h12 (by v0r) (by v0r))
      (v0W (v0_nc1_varEx_imp t₁ m₁ t₂ m₂ ht19₁ ht19₂ hm19₁ hm19₂) (by v0r) (by v0r)))
    (v0Cut1 _ (v0W h21 (by v0r) (by v0r))
      (v0W (v0_nc1_varEx_imp t₂ m₂ t₁ m₁ ht19₂ ht19₁ hm19₂ hm19₁) (by v0r) (by v0r)))

private def v0_nc1_atom_leaf_case (t m : NumTerm)
    (ht18 : numTermHasVar 18 t = false) (ht19 : numTermHasVar 19 t = false)
    (hm18 : numTermHasVar 18 m = false) (hm19 : numTermHasVar 19 m = false) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM),
        .le (.var nvA) m, .lt m nc1TwoA]
      [nc1AtomInvBody t m] := by
  have hlt0 : V0ExtProof [nc1ValidCode, .le (.var nvA) m] [.lt .zero m] :=
    v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r))
      (v0Arith2 (.le (numConst 64) (.var nvA)) (.le (.var nvA) m) (.lt .zero m) rfl rfl rfl
        fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
          rw [numConst_evalLen] at h1
          omega)
  have hnode := v0_nc1_node_prop_any t m ht18 ht19 hm18 hm19
  have hleaf : V0ExtProof [bfvForm nc1BFVSpec sBFV, .lt t (.var nvM), .le (.var nvA) m, .lt m nc1TwoA]
      [(nc1Val t m).iff (.or (nc1At t m nsTop) (.and (nc1At t m nsVar) (nc1VarEx t m)))] :=
    v0_nc1_val_leaf t m ht19 hm19
  have hnegBT : V0ExtProof [nc1NodePropBody t m] [.imp (nc1At t m nsBot) (.neg (nc1At t m nsTop))] :=
    v0ImpR _ _ (v0W (v0_nc1_tag_neg t m (X := nsBot) (Y := nsTop) (by decide) (by decide) (by decide))
      (by v0r) (by v0r))
  have hnegBV : V0ExtProof [nc1NodePropBody t m] [.imp (nc1At t m nsBot) (.neg (nc1At t m nsVar))] :=
    v0ImpR _ _ (v0W (v0_nc1_tag_neg t m (X := nsBot) (Y := nsVar) (by decide) (by decide) (by decide))
      (by v0r) (by v0r))
  have hnegVT : V0ExtProof [nc1NodePropBody t m] [.imp (nc1At t m nsVar) (.neg (nc1At t m nsTop))] :=
    v0ImpR _ _ (v0W (v0_nc1_tag_neg t m (X := nsVar) (Y := nsTop) (by decide) (by decide) (by decide))
      (by v0r) (by v0r))
  have htt := buildV0ExtTT (v0EnvOf [nc1Val t m, nc1At t m nsTop, nc1At t m nsBot,
    nc1At t m nsVar, nc1VarEx t m]) 5
    [ .iff (.atom 0) (.or (.atom 1) (.and (.atom 3) (.atom 4)))
    , .imp (.atom 2) (.neg (.atom 1)), .imp (.atom 2) (.neg (.atom 3)), .imp (.atom 3) (.neg (.atom 1)) ]
    [ .and (.imp (.atom 1) (.atom 0))
        (.and (.imp (.atom 2) (.neg (.atom 0))) (.imp (.atom 3) (.iff (.atom 0) (.atom 4)))) ]
    (by decide)
  dsimp only [nc1AtomInvBody, andListForm]
  refine v0Cut1 (.lt .zero m) (v0W hlt0 (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1NodePropBody t m) (v0W hnode (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t m).iff (.or (nc1At t m nsTop) (.and (nc1At t m nsVar) (nc1VarEx t m))))
    (v0W hleaf (by v0r) (by v0r)) ?_
  refine v0Cut1 (.imp (nc1At t m nsBot) (.neg (nc1At t m nsTop))) (v0W hnegBT (by v0r) (by v0r)) ?_
  refine v0Cut1 (.imp (nc1At t m nsBot) (.neg (nc1At t m nsVar))) (v0W hnegBV (by v0r) (by v0r)) ?_
  refine v0Cut1 (.imp (nc1At t m nsVar) (.neg (nc1At t m nsTop))) (v0W hnegVT (by v0r) (by v0r)) ?_
  exact v0W htt (by v0r) (by v0r)

/-- Extract the `idx`-th conjunct from an `andListForm` already in the antecedent list. -/
def v0AndListAtMem {Γ Δ : List SigmaB0Form} (fs : List SigmaB0Form) (idx : Nat)
    (hmem : andListForm fs ∈ Γ) (h : V0ExtProof (fs.getD idx (.const true) :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  v0Cut1 (fs.getD idx (.const true))
    (v0W (v0AndListAt fs idx)
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact hmem)
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self))
    h

/-- Disjunction elimination from a list disjunction appearing in the antecedent list. -/
def v0OrListElimMem (fs : List SigmaB0Form) {Γ Δ : List SigmaB0Form}
    (hmem : orListForm fs ∈ Γ)
    (h : (idx : Nat) → idx < fs.length → V0ExtProof (fs.getD idx (.const false) :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  v0Cut1 (orListForm fs)
    (v0W (.ax (orListForm fs))
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact hmem)
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self))
    (v0OrListElim fs h)

/-- Arithmetic dichotomy case split on `a ≤ b` versus `b < a`. -/
def v0ArithSplit {Γ Δ : List SigmaB0Form} (a b : NumTerm)
    (h1 : V0ExtProof (.le a b :: Γ) Δ) (h2 : V0ExtProof (.lt b a :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  have hsplit : V0ExtProof [] [.le a b, .lt b a] :=
    .basicArith
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ
        · rfl
        · rcases List.mem_singleton.mp hψ with rfl; rfl)
      (fun ρ L _ => by
        dsimp only [satArithAtom]
        by_cases h : a.evalLen ρ L ≤ b.evalLen ρ L
        · exact ⟨.le a b, List.mem_cons_self, decide_eq_true h⟩
        · exact ⟨.lt b a, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true (by omega)⟩)
  .cut (.lt b a)
    (.cut (.le a b)
      (v0W hsplit (fun _ h => nomatch h) fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact List.mem_cons_self
        · rcases List.mem_singleton.mp hδ with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)
      (v0W h1 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)))
    h2

/-- Parameterized bounded arithmetic induction avoiding a range of bound/auxiliary variables. -/
def v0IndCleanRange {Γ : List SigmaB0Form} (x lo hi : Nat)
    (mkPhi : NumTerm → SigmaB0Form) (t : NumTerm)
    (ht : ∀ y, lo ≤ y → y < hi → numTermHasVar y t = false)
    (hshape : ∀ s : NumTerm, (∀ y, lo ≤ y → y < hi → numTermHasVar y s = false) →
      SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var (mkPhi (.var x)) (mkPhi s))
    (hbase : V0ExtProof Γ [mkPhi .zero])
    (hstep : ∀ z : Nat, max hi (max (mkPhi (.var x)).maxVar (listMaxVar Γ)) < z →
      V0ExtProof (mkPhi (.var z) :: Γ) [mkPhi (.add (.var z) .one)]) :
    V0ExtProof Γ [mkPhi t] := by
  let z := max hi (max (mkPhi (.var x)).maxVar (listMaxVar Γ)) + 1
  have hzhi : hi < z := by dsimp only [z]; omega
  have hzphi : (mkPhi (.var x)).maxVar < z := by dsimp only [z]; omega
  have hzGam : listMaxVar Γ < z := by dsimp only [z]; omega
  have hsh : ∀ (s : NumTerm), (∀ y, lo ≤ y → y < hi → numTermHasVar y s = false) →
      V0ExtProof [(mkPhi (.var x)).substNum x s] [mkPhi s] ×
      V0ExtProof [mkPhi s] [(mkPhi (.var x)).substNum x s] := fun s hs =>
    v0SubstShape x s (mkPhi (.var x)) (mkPhi s) (hshape s hs)
  have h0 : ∀ y, lo ≤ y → y < hi → numTermHasVar y .zero = false := fun _ _ _ => rfl
  have hzV : ∀ y, lo ≤ y → y < hi → numTermHasVar y (.var z) = false := fun y _ hy2 =>
    decide_eq_false (by omega)
  have hzS : ∀ y, lo ≤ y → y < hi → numTermHasVar y (.add (.var z) .one) = false := fun y _ hy2 => by
    dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl
  have hb' : V0ExtProof Γ [(mkPhi (.var x)).substNum x .zero] :=
    v0Cut1 (mkPhi .zero) hbase (v0W (hsh .zero h0).2 (by v0mem) (by v0mem))
  have hs' : V0ExtProof ((mkPhi (.var x)).substNum x (.var z) :: Γ)
      [(mkPhi (.var x)).substNum x (.add (.var z) .one)] :=
    v0Cut1 (mkPhi (.var z)) (v0W (hsh (.var z) hzV).1 (by v0mem) (by v0mem))
      (v0Cut1 (mkPhi (.add (.var z) .one)) (v0W (hstep z (Nat.lt_succ_self _)) (by v0mem) (by v0mem))
        (v0W (hsh (.add (.var z) .one) hzS).2 (by v0mem) (by v0mem)))
  have hind := V0ExtProof.ind x z t (mkPhi (.var x))
    ⟨hzphi, fun γ hγ => Nat.lt_of_le_of_lt (SecondOrderBoundedArith.mem_maxVar_le_listMaxVar hγ) hzGam,
     fun _ h => (List.not_mem_nil h).elim⟩ hb' hs'
  exact v0Cut1 ((mkPhi (.var x)).substNum x t) hind (v0W (hsh t ht).1 (by v0mem) (by v0mem))

private def v0_nc1_atom_step_branch (vt w : Nat) (hvt : 30 < vt) (hw : 24 < w) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode
      , .lt (.var vt) (.var nvM), .lt .zero (.var w), .lt (.var w) (.var nvA)
      , nc1AtomInvBody (.var vt) (.add (.var w) (.var w)) ]
      [ nc1AtomInvBody (.var vt) (.var w) ] := by
  let twoW := NumTerm.add (.var w) (.var w)
  have hvt18 : numTermHasVar 18 (.var vt) = false := decide_eq_false (by omega)
  have hvt19 : numTermHasVar 19 (.var vt) = false := decide_eq_false (by omega)
  have hw18 : numTermHasVar 18 (.var w) = false := decide_eq_false (by omega)
  have hw19 : numTermHasVar 19 (.var w) = false := decide_eq_false (by omega)
  have h2w18 : numTermHasVar 18 twoW = false := by
    dsimp only [twoW, numTermHasVar]; simp [decide_eq_false (by omega : w ≠ 18)]
  have h2w19 : numTermHasVar 19 twoW = false := by
    dsimp only [twoW, numTermHasVar]; simp [decide_eq_false (by omega : w ≠ 19)]
  have hw_lt_2A : V0ExtProof [.lt (.var w) (.var nvA)] [.lt (.var w) nc1TwoA] :=
    v0Arith1 (.lt (.var w) (.var nvA)) (.lt (.var w) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢; omega
  have hnode : V0ExtProof
      [nc1ValidCode, .lt (.var vt) (.var nvM), .lt .zero (.var w), .lt (.var w) (.var nvA)]
      [nc1NodePropBody (.var vt) (.var w)] :=
    v0Cut1 (.lt (.var w) nc1TwoA) (v0W hw_lt_2A (by v0r) (by v0r))
      (v0W (v0_nc1_node_prop_any (.var vt) (.var w) hvt18 hvt19 hw18 hw19) (by v0r) (by v0r))
  have hcopy : ∀ X ∈ [nsTop, nsBot, nsVar],
      V0ExtProof
        [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
        , .lt .zero (.var w), .lt (.var w) (.var nvA), nc1At (.var vt) (.var w) X ]
        [ (nc1Val (.var vt) (.var w)).iff (nc1Val (.var vt) twoW) ] :=
    fun X hX => v0W (v0_nc1_val_copy (.var vt) (.var w) X hX) (by v0r) (by v0r)
  -- Conjunct 3 of nc1NodePropBody: `w < nvA → andListForm [top, bot, var]`
  let stepList : List SigmaB0Form :=
    [ .imp (nc1At (.var vt) (.var w) nsTop) (nc1At (.var vt) twoW nsTop)
    , .imp (nc1At (.var vt) (.var w) nsBot) (nc1At (.var vt) twoW nsBot)
    , .imp (nc1At (.var vt) (.var w) nsVar) (andListForm
        [ nc1At (.var vt) twoW nsVar
        , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
        , .bAll 19 (.var nvN)
            (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
              (mem3D nsVarLit (.var nvM) (.var nvN) twoW (.var vt) (.var 19))) ]) ]
  let stepConj := andListForm stepList
  let atomList : List SigmaB0Form :=
    [ .imp (nc1At (.var vt) twoW nsTop) (nc1Val (.var vt) twoW)
    , .imp (nc1At (.var vt) twoW nsBot) (.neg (nc1Val (.var vt) twoW))
    , .imp (nc1At (.var vt) twoW nsVar) ((nc1Val (.var vt) twoW).iff (nc1VarEx (.var vt) twoW)) ]
  have hstepC : V0ExtProof [nc1NodePropBody (.var vt) (.var w), .lt (.var w) (.var nvA)] [stepConj] := by
    dsimp only [nc1NodePropBody]
    refine v0AndListAtMem
      [ orListForm (nc1NodeTags.map fun X => nc1At (.var vt) (.var w) X)
      , andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
          .neg (.and (nc1At (.var vt) (.var w) q.1) (nc1At (.var vt) (.var w) q.2)))
      , .imp (.le (.var nvA) (.var w)) (nc1IsAtom (.var vt) (.var w))
      , .imp (.lt (.var w) (.var nvA)) (andListForm
          [ .imp (nc1At (.var vt) (.var w) nsTop) (nc1At (.var vt) (.add (.var w) (.var w)) nsTop)
          , .imp (nc1At (.var vt) (.var w) nsBot) (nc1At (.var vt) (.add (.var w) (.var w)) nsBot)
          , .imp (nc1At (.var vt) (.var w) nsVar) (andListForm
              [ nc1At (.var vt) (.add (.var w) (.var w)) nsVar
              , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
              , .bAll 19 (.var nvN)
                  (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
                    (mem3D nsVarLit (.var nvM) (.var nvN) (.add (.var w) (.var w)) (.var vt) (.var 19))) ]) ])
      , .bAll 19 (.var nvN) (.bAll 18 (.var nvN)
          (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
                  (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 18)))
            (.eq (.var 19) (.var 18)))) ] 3 List.mem_cons_self ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0_imp_elim_mem (.lt (.var w) (.var nvA)) stepConj
      (by dsimp only [stepConj, stepList, twoW]; exact List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have htop : V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, stepConj, nc1AtomInvBody (.var vt) twoW
      , .lt (.var vt) (.var nvM), .lt .zero (.var w), .lt (.var w) (.var nvA) ]
      [.imp (nc1At (.var vt) (.var w) nsTop) (nc1Val (.var vt) (.var w))] := by
    refine v0ImpR (nc1At (.var vt) (.var w) nsTop) (nc1Val (.var vt) (.var w)) ?_
    refine v0AndListAtMem stepList 0 (by dsimp only [stepConj, stepList]; v0m) ?_
    dsimp only [stepList, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 (nc1At (.var vt) twoW nsTop)
      (v0_imp_elim_mem (nc1At (.var vt) (.var w) nsTop) (nc1At (.var vt) twoW nsTop) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((nc1Val (.var vt) (.var w)).iff (nc1Val (.var vt) twoW))
      (v0W (hcopy nsTop (by decide)) (by v0r) (by v0r)) ?_
    refine v0AndListAtMem atomList 0 (by dsimp only [nc1AtomInvBody, atomList]; v0m) ?_
    dsimp only [atomList, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 (nc1Val (.var vt) twoW)
      (v0_imp_elim_mem (nc1At (.var vt) twoW nsTop) (nc1Val (.var vt) twoW) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var w), nc1Val (.var vt) twoW]) 2
      [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] (by decide)) (by v0r) (by v0r)
  have hbot : V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, stepConj, nc1AtomInvBody (.var vt) twoW
      , .lt (.var vt) (.var nvM), .lt .zero (.var w), .lt (.var w) (.var nvA) ]
      [.imp (nc1At (.var vt) (.var w) nsBot) (.neg (nc1Val (.var vt) (.var w)))] := by
    refine v0ImpR (nc1At (.var vt) (.var w) nsBot) (.neg (nc1Val (.var vt) (.var w))) ?_
    refine v0AndListAtMem stepList 1 (by dsimp only [stepConj, stepList]; v0m) ?_
    dsimp only [stepList, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 (nc1At (.var vt) twoW nsBot)
      (v0_imp_elim_mem (nc1At (.var vt) (.var w) nsBot) (nc1At (.var vt) twoW nsBot) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((nc1Val (.var vt) (.var w)).iff (nc1Val (.var vt) twoW))
      (v0W (hcopy nsBot (by decide)) (by v0r) (by v0r)) ?_
    refine v0AndListAtMem atomList 1 (by dsimp only [nc1AtomInvBody, atomList]; v0m) ?_
    dsimp only [atomList, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 (.neg (nc1Val (.var vt) twoW))
      (v0_imp_elim_mem (nc1At (.var vt) twoW nsBot) (.neg (nc1Val (.var vt) twoW)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var w), nc1Val (.var vt) twoW]) 2
      [.iff (.atom 0) (.atom 1), .neg (.atom 1)] [.neg (.atom 0)] (by decide)) (by v0r) (by v0r)
  have hvar : V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, stepConj, nc1AtomInvBody (.var vt) twoW
      , .lt (.var vt) (.var nvM), .lt .zero (.var w), .lt (.var w) (.var nvA) ]
      [.imp (nc1At (.var vt) (.var w) nsVar) ((nc1Val (.var vt) (.var w)).iff (nc1VarEx (.var vt) (.var w)))] := by
    refine v0ImpR (nc1At (.var vt) (.var w) nsVar) ((nc1Val (.var vt) (.var w)).iff (nc1VarEx (.var vt) (.var w))) ?_
    refine v0AndListAtMem stepList 2 (by dsimp only [stepConj, stepList]; v0m) ?_
    dsimp only [stepList, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    let varRightList : List SigmaB0Form :=
      [ nc1At (.var vt) twoW nsVar
      , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
      , .bAll 19 (.var nvN)
          (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var w) (.var vt) (.var 19))
            (mem3D nsVarLit (.var nvM) (.var nvN) twoW (.var vt) (.var 19))) ]
    let varRight := andListForm varRightList
    refine v0Cut1 varRight
      (v0_imp_elim_mem (nc1At (.var vt) (.var w) nsVar) varRight (by v0m) (by v0m)) ?_
    refine v0AndListAtMem varRightList 0 (by dsimp only [varRight]; v0m) ?_
    dsimp only [varRightList, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem varRightList 2 (by dsimp only [varRight]; v0m) ?_
    dsimp only [varRightList, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 ((nc1Val (.var vt) (.var w)).iff (nc1Val (.var vt) twoW))
      (v0W (hcopy nsVar (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1VarEx (.var vt) (.var w)).iff (nc1VarEx (.var vt) twoW))
      (v0W (v0_nc1_varEx_iff_of_all (.var vt) (.var w) (.var vt) twoW hvt19 hvt19 hw19 h2w19)
        (by v0r) (by v0r)) ?_
    refine v0AndListAtMem atomList 2 (by dsimp only [nc1AtomInvBody, atomList]; v0m) ?_
    dsimp only [atomList, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 ((nc1Val (.var vt) twoW).iff (nc1VarEx (.var vt) twoW))
      (v0_imp_elim_mem (nc1At (.var vt) twoW nsVar)
        ((nc1Val (.var vt) twoW).iff (nc1VarEx (.var vt) twoW)) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var w), nc1Val (.var vt) twoW,
      nc1VarEx (.var vt) (.var w), nc1VarEx (.var vt) twoW]) 4
      [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3), .iff (.atom 1) (.atom 3)]
      [.iff (.atom 0) (.atom 2)] (by decide)) (by v0r) (by v0r)
  refine v0Cut1 (nc1NodePropBody (.var vt) (.var w)) (v0W hnode (by v0r) (by v0r)) ?_
  refine v0Cut1 stepConj (v0W hstepC (by v0r) (by v0r)) ?_
  change V0ExtProof _
    [SigmaB0Form.and (.imp (nc1At (.var vt) (.var w) nsTop) (nc1Val (.var vt) (.var w)))
      (.and (.imp (nc1At (.var vt) (.var w) nsBot) (.neg (nc1Val (.var vt) (.var w))))
        (.imp (nc1At (.var vt) (.var w) nsVar) ((nc1Val (.var vt) (.var w)).iff (nc1VarEx (.var vt) (.var w)))))]
  exact .andR _ _
    (v0W htop (by dsimp only [twoW]; v0r) (by v0r))
    (.andR _ _ (v0W hbot (by dsimp only [twoW]; v0r) (by v0r))
      (v0W hvar (by dsimp only [twoW]; v0r) (by v0r)))

private def v0_nc1_atom_prop_var (vt vm : Nat) (hvt : 30 < vt) (hvm : 30 < vm) :
    V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM), .lt .zero (.var vm), .lt (.var vm) nc1TwoA]
      [nc1AtomInvBody (.var vt) (.var vm)] := by
  let mkPhi : NumTerm → SigmaB0Form := fun q =>
    .bAll 20 nc1TwoA (.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) q)))
      (nc1AtomInvBody (.var vt) (.var 20)))
  have hvt19 : numTermHasVar 19 (.var vt) = false := decide_eq_false (by omega)
  have hsh : ∀ s : NumTerm, (∀ y, 10 ≤ y → y < 24 → numTermHasVar y s = false) →
      SameArithShapeEnv [] (updateEnv NumTerm.var 25 s) NumTerm.var (mkPhi (.var 25)) (mkPhi s) := by
    intro s hs
    refine ⟨fun _ _ _ => rfl, fun su => ?_⟩
    have h20 : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var 25 s) 20 su) ρ L (.var 20) =
        evalSub (updateEnv NumTerm.var 20 su) ρ L (.var 20) := fun ρ L => by
      dsimp only [evalSub]; simp [updateEnv]
    refine ⟨⟨fun ρ L _ => by
        change 0 < evalSub (updateEnv (updateEnv NumTerm.var 25 s) 20 su) ρ L (.var 20) ↔
          0 < evalSub (updateEnv NumTerm.var 20 su) ρ L (.var 20)
        rw [h20 ρ L],
      fun ρ L _ => by
        change evalSub (updateEnv (updateEnv NumTerm.var 25 s) 20 su) ρ L nc1TwoA ≤
            evalSub (updateEnv (updateEnv NumTerm.var 25 s) 20 su) ρ L (.var 20) +
              evalSub (updateEnv (updateEnv NumTerm.var 25 s) 20 su) ρ L (.var 25) ↔
          evalSub (updateEnv NumTerm.var 20 su) ρ L nc1TwoA ≤
            evalSub (updateEnv NumTerm.var 20 su) ρ L (.var 20) +
              evalSub (updateEnv NumTerm.var 20 su) ρ L s
        have hcA1 := evalSub_update_unused (updateEnv NumTerm.var 25 s) 20 su ρ L nc1TwoA rfl
        have hcA2 := evalSub_update_unused NumTerm.var 25 s ρ L nc1TwoA rfl
        have hcA3 := evalSub_update_unused NumTerm.var 20 su ρ L nc1TwoA rfl
        have h25 : evalSub (updateEnv (updateEnv NumTerm.var 25 s) 20 su) ρ L (.var 25) =
            evalSub (updateEnv NumTerm.var 20 su) ρ L s := by
          rw [evalSub_update_unused _ 20 su ρ L (.var 25) rfl]
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
          exact (evalSub_update_unused NumTerm.var 20 su ρ L s (hs 20 (by omega) (by omega))).symm
        rw [hcA1, hcA2, hcA3, h20 ρ L, h25]⟩, ?_⟩
    exact sameShape_nc1AtomInvBody hvt19 hvt19 rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 20 su ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 25 s ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 20 su ρ L (.var vt) (decide_eq_false (by omega))])
      (fun ρ L _ => h20 ρ L)
  have hbase : V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)]
      [mkPhi .zero] := by
    refine v0BAllIntro 20 nc1TwoA
      (.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) .zero)))
        (nc1AtomInvBody (.var vt) (.var 20)))
      (fun w => .imp (.and (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) .zero)))
        (nc1AtomInvBody (.var vt) (.var w)))
      (fun w hw =>
        have hw19 : 19 < w := by
          have h1 : ((SigmaB0Form.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) .zero)))
              (nc1AtomInvBody (.var vt) (.var 20)))).maxVar < w :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hw
          dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
          omega
        ⟨⟨fun ρ L _ => by
          change 0 < evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L (.var 20) ↔ 0 < ρ w
          dsimp only [evalSub]; simp [updateEnv],
        fun ρ L _ => by
          change evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L nc1TwoA ≤
              evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L (.var 20) + 0 ↔
            evalSub NumTerm.var ρ L nc1TwoA ≤ ρ w + 0
          rw [evalSub_update_unused _ 20 (.var w) ρ L nc1TwoA rfl]
          dsimp only [evalSub]; simp [updateEnv]⟩,
        sameShape_nc1AtomInvBody hvt19 hvt19 rfl (decide_eq_false (by omega))
          (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 20 (.var w) ρ L (.var vt) (decide_eq_false (by omega))])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩)
      fun w hw => by
        refine v0ImpR (.and (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) .zero))) _ ?_
        refine v0AndLMem (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) .zero)) (by v0m) ?_
        exact v0W (v0ArithBot2 (Γ := [.lt (.var w) nc1TwoA, .le nc1TwoA (.add (.var w) .zero)])
          (.lt (.var w) nc1TwoA) (.le nc1TwoA (.add (.var w) .zero)) rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega) (by v0r) (by v0r)
  have hstep : ∀ z : Nat, max 24 (max (mkPhi (.var 25)).maxVar
      (listMaxVar [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)])) < z →
      V0ExtProof (mkPhi (.var z) :: [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)])
        [mkPhi (.add (.var z) .one)] := fun z hz => by
    have h24z : 24 < z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz
    refine v0BAllIntro 20 nc1TwoA
      (.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) (.add (.var z) .one))))
        (nc1AtomInvBody (.var vt) (.var 20)))
      (fun w => .imp (.and (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) (.add (.var z) .one))))
        (nc1AtomInvBody (.var vt) (.var w)))
      (fun w hw =>
        have hzw : z < w := by
          have h1 : ((SigmaB0Form.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) (.add (.var z) .one))))
              (nc1AtomInvBody (.var vt) (.var 20)))).maxVar < w :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hw
          dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
          omega
        ⟨⟨fun ρ L _ => by
          change 0 < evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L (.var 20) ↔ 0 < ρ w
          dsimp only [evalSub]; simp [updateEnv],
        fun ρ L _ => by
          change evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L nc1TwoA ≤
              evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L (.var 20) +
                evalSub (updateEnv NumTerm.var 20 (.var w)) ρ L (.add (.var z) .one) ↔
            evalSub NumTerm.var ρ L nc1TwoA ≤
              evalSub NumTerm.var ρ L (.var w) + evalSub NumTerm.var ρ L (.add (.var z) .one)
          rw [evalSub_update_unused _ 20 (.var w) ρ L nc1TwoA rfl,
            evalSub_update_unused _ 20 (.var w) ρ L (.add (.var z) .one)
              (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl)]
          dsimp only [evalSub]; simp [updateEnv]⟩,
        sameShape_nc1AtomInvBody hvt19 hvt19 rfl (decide_eq_false (by omega))
          (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 20 (.var w) ρ L (.var vt) (decide_eq_false (by omega))])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩)
      fun w hw => by
        have hw20 : 24 < w := by
          have h1 : ((SigmaB0Form.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) (.add (.var z) .one))))
              (nc1AtomInvBody (.var vt) (.var 20)))).maxVar < w :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hw
          dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
          omega
        refine v0ImpR (.and (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) (.add (.var z) .one)))) _ ?_
        refine v0AndLMem (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) (.add (.var z) .one))) (by v0m) ?_
        refine v0ArithSplit (.var nvA) (.var w) ?_ ?_
        · exact v0W (v0_nc1_atom_leaf_case (.var vt) (.var w)
            (decide_eq_false (by omega)) hvt19 (decide_eq_false (by omega)) (decide_eq_false (by omega)))
            (by v0r) (by v0r)
        · let twoW := NumTerm.add (.var w) (.var w)
          have h2w19 : numTermHasVar 19 twoW = false := by
            dsimp only [twoW, numTermHasVar]; simp [decide_eq_false (by omega : w ≠ 19)]
          have h2w_lt : V0ExtProof [.lt (.var w) (.var nvA)] [.lt twoW nc1TwoA] :=
            v0Arith1 (.lt (.var w) (.var nvA)) (.lt twoW nc1TwoA) rfl rfl
              fun ρ L h => by dsimp only [satArithAtomP, twoW, nc1TwoA, NumTerm.evalLen] at h ⊢; omega
          have h2w_cond : V0ExtProof
              [.lt .zero (.var w), .le nc1TwoA (.add (.var w) (.add (.var z) .one))]
              [.and (.lt .zero twoW) (.le nc1TwoA (.add twoW (.var z)))] :=
            .andR (.lt .zero twoW) (.le nc1TwoA (.add twoW (.var z)))
              (v0W (v0Arith1 (Γ := [.lt .zero (.var w)]) (Δ := [.lt .zero twoW])
                (.lt .zero (.var w)) (.lt .zero twoW) rfl rfl
                fun ρ L h => by dsimp only [satArithAtomP, twoW, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r))
              (v0W (v0Arith2 (Γ := [.lt .zero (.var w), .le nc1TwoA (.add (.var w) (.add (.var z) .one))])
                (Δ := [.le nc1TwoA (.add twoW (.var z))])
                (.lt .zero (.var w)) (.le nc1TwoA (.add (.var w) (.add (.var z) .one)))
                (.le nc1TwoA (.add twoW (.var z))) rfl rfl rfl
                fun ρ L h1 h2 => by dsimp only [satArithAtomP, twoW, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
                (by v0r) (by v0r))
          refine v0BAllUseMem 20 nc1TwoA twoW
            (.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) (.var z))))
              (nc1AtomInvBody (.var vt) (.var 20)))
            (.imp (.and (.lt .zero twoW) (.le nc1TwoA (.add twoW (.var z))))
              (nc1AtomInvBody (.var vt) twoW)) (by v0m)
            ⟨⟨fun ρ L _ => by
                change 0 < evalSub (updateEnv NumTerm.var 20 twoW) ρ L (.var 20) ↔
                  0 < evalSub NumTerm.var ρ L twoW
                dsimp only [evalSub]; simp [updateEnv],
              fun ρ L _ => by
                change evalSub (updateEnv NumTerm.var 20 twoW) ρ L nc1TwoA ≤
                    evalSub (updateEnv NumTerm.var 20 twoW) ρ L (.var 20) +
                      evalSub (updateEnv NumTerm.var 20 twoW) ρ L (.var z) ↔
                  evalSub NumTerm.var ρ L nc1TwoA ≤
                    evalSub NumTerm.var ρ L twoW + evalSub NumTerm.var ρ L (.var z)
                rw [evalSub_update_unused _ 20 twoW ρ L nc1TwoA rfl,
                  evalSub_update_unused _ 20 twoW ρ L (.var z) (decide_eq_false (by omega))]
                dsimp only [evalSub]; simp [updateEnv]⟩,
              sameShape_nc1AtomInvBody hvt19 hvt19 rfl h2w19
                (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 20 twoW ρ L (.var vt) (decide_eq_false (by omega))])
                (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩
            (v0W h2w_lt (by v0r) (by v0r)) ?_
          refine v0Cut1 (.and (.lt .zero twoW) (.le nc1TwoA (.add twoW (.var z))))
            (v0W h2w_cond (by v0r) (by v0r)) ?_
          refine v0Cut1 (nc1AtomInvBody (.var vt) twoW)
            (v0_imp_elim_mem (.and (.lt .zero twoW) (.le nc1TwoA (.add twoW (.var z))))
              (nc1AtomInvBody (.var vt) twoW) (by v0m) (by v0m)) ?_
          exact v0W (v0_nc1_atom_step_branch vt w hvt hw20) (by v0r) (by v0r)
  have hind := v0IndCleanRange 25 10 24 mkPhi nc1TwoA
    (fun y hy1 _ => by
      dsimp only [nc1TwoA, numTermHasVar, nvA]
      rw [decide_eq_false (by omega)]; rfl)
    hsh hbase hstep
  have hvm19 : numTermHasVar 19 (.var vm) = false := decide_eq_false (by omega)
  refine v0Cut1 (mkPhi nc1TwoA) (v0W hind (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 20 nc1TwoA (.var vm)
    (.imp (.and (.lt .zero (.var 20)) (.le nc1TwoA (.add (.var 20) nc1TwoA)))
      (nc1AtomInvBody (.var vt) (.var 20)))
    (.imp (.and (.lt .zero (.var vm)) (.le nc1TwoA (.add (.var vm) nc1TwoA)))
      (nc1AtomInvBody (.var vt) (.var vm))) (by v0m)
    ⟨⟨fun ρ L _ => by
        change 0 < evalSub (updateEnv NumTerm.var 20 (.var vm)) ρ L (.var 20) ↔ 0 < ρ vm
        dsimp only [evalSub]; simp [updateEnv],
      fun ρ L _ => by
        change evalSub (updateEnv NumTerm.var 20 (.var vm)) ρ L nc1TwoA ≤
            evalSub (updateEnv NumTerm.var 20 (.var vm)) ρ L (.var 20) +
              evalSub (updateEnv NumTerm.var 20 (.var vm)) ρ L nc1TwoA ↔
          evalSub NumTerm.var ρ L nc1TwoA ≤ ρ vm + evalSub NumTerm.var ρ L nc1TwoA
        rw [evalSub_update_unused _ 20 (.var vm) ρ L nc1TwoA rfl]
        dsimp only [evalSub]; simp [updateEnv]⟩,
      sameShape_nc1AtomInvBody hvt19 hvt19 rfl hvm19
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 20 (.var vm) ρ L (.var vt) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩
    (v0W (.ax (.lt (.var vm) nc1TwoA)) (by v0r) (by v0r)) ?_
  have hcond : V0ExtProof [.lt .zero (.var vm)]
      [.and (.lt .zero (.var vm)) (.le nc1TwoA (.add (.var vm) nc1TwoA))] :=
    .andR _ _ (.ax (.lt .zero (.var vm)))
      (v0W (v0ArithTrue (.le nc1TwoA (.add (.var vm) nc1TwoA)) rfl fun ρ L => by
        change decide (ρ nvA + ρ nvA ≤ ρ vm + (ρ nvA + ρ nvA)) = true
        exact decide_eq_true (by omega)) (by v0r) (by v0r))
  exact v0Cut1 (.and (.lt .zero (.var vm)) (.le nc1TwoA (.add (.var vm) nc1TwoA)))
    (v0W hcond (by v0r) (by v0r))
    (v0W (v0_imp_elim_mem (.and (.lt .zero (.var vm)) (.le nc1TwoA (.add (.var vm) nc1TwoA)))
      (nc1AtomInvBody (.var vt) (.var vm)) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (by v0r) (by v0r))

/-- Atom-propagation invariant: every valid leaf node (`⊤`, `⊥`, or variable) evaluates properly. -/
def v0_nc1_atom_prop (t m : NumTerm)
    (ht19 : numTermHasVar 19 t = false) (hm19 : numTermHasVar 19 m = false) :
    V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m, .lt m nc1TwoA]
      [nc1AtomInvBody t m] := by
  refine v0LetVar t 30 fun vt hvt => v0LetVar m 30 fun vm hvm => ?_
  have hvt19 : numTermHasVar 19 (.var vt) = false := decide_eq_false (by omega)
  have hvm19 : numTermHasVar 19 (.var vm) = false := decide_eq_false (by omega)
  have hlt1 : V0ExtProof [.eq (.var vt) t, .lt t (.var nvM)] [.lt (.var vt) (.var nvM)] :=
    v0Arith2 (.eq (.var vt) t) (.lt t (.var nvM)) (.lt (.var vt) (.var nvM)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hlt2 : V0ExtProof [.eq (.var vm) m, .lt .zero m] [.lt .zero (.var vm)] :=
    v0Arith2 (.eq (.var vm) m) (.lt .zero m) (.lt .zero (.var vm)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hlt3 : V0ExtProof [.eq (.var vm) m, .lt m nc1TwoA] [.lt (.var vm) nc1TwoA] :=
    v0Arith2 (.eq (.var vm) m) (.lt m nc1TwoA) (.lt (.var vm) nc1TwoA) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have hsh := sameShape_nc1AtomInvBody
    (C := [.eq (.var vm) m, .eq (.var vt) t]) (s₁ := NumTerm.var) (s₂ := NumTerm.var)
    hvt19 ht19 hvm19 hm19
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun ρ L hC => of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))
  have hcong := (v0ShapeEqCond [.eq (.var vm) m, .eq (.var vt) t]
    (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | hφ <;>
      [rfl; (rcases List.mem_singleton.mp hφ with rfl; rfl)])
    (nc1AtomInvBody (.var vt) (.var vm)) (nc1AtomInvBody t m) hsh).1
  refine v0Cut1 (.lt (.var vt) (.var nvM)) (v0W hlt1 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (.var vm)) (v0W hlt2 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vm) nc1TwoA) (v0W hlt3 (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1AtomInvBody (.var vt) (.var vm))
    (v0W (v0_nc1_atom_prop_var vt vm (by omega) (by omega)) (by v0r) (by v0r)) ?_
  exact v0W hcong (by v0r) (by v0r)

/-- Positive literal soundness: `nc1At t m nsVar` and `VarLit(m, t, v)` yield `nc1Val t m ↔ v ∈ sAlpha`. -/
def v0_nc1_atom_var_pos (t m v : NumTerm)
    (ht18 : numTermHasVar 18 t = false) (ht19 : numTermHasVar 19 t = false)
    (hm18 : numTermHasVar 18 m = false) (hm19 : numTermHasVar 19 m = false) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode
      , .lt t (.var nvM), .lt .zero m, .lt m nc1TwoA, .lt v (.var nvN)
      , nc1At t m nsVar, mem3D nsVarLit (.var nvM) (.var nvN) m t v ]
      [(nc1Val t m).iff (.mem v sAlpha)] := by
  have hatom := v0_nc1_atom_prop t m ht19 hm19
  have hnode := v0_nc1_node_prop_any t m ht18 ht19 hm18 hm19
  have huniq : V0ExtProof
      [ nc1ValidCode, .lt t (.var nvM), .lt .zero m, .lt m nc1TwoA, .lt v (.var nvN)
      , mem3D nsVarLit (.var nvM) (.var nvN) m t v, nc1VarEx t m ]
      [.mem v sAlpha] := by
    refine v0Cut1 (nc1NodePropBody t m) (v0W hnode (by v0r) (by v0r)) ?_
    dsimp only [nc1NodePropBody]
    refine v0AndListAtMem
      [ orListForm (nc1NodeTags.map fun X => nc1At t m X)
      , andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
          .neg (.and (nc1At t m q.1) (nc1At t m q.2)))
      , .imp (.le (.var nvA) m) (nc1IsAtom t m)
      , .imp (.lt m (.var nvA)) (andListForm
          [ .imp (nc1At t m nsTop) (nc1At t (.add m m) nsTop)
          , .imp (nc1At t m nsBot) (nc1At t (.add m m) nsBot)
          , .imp (nc1At t m nsVar) (andListForm
              [ nc1At t (.add m m) nsVar
              , .bEx 19 (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
              , .bAll 19 (.var nvN)
                  (.iff (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
                    (mem3D nsVarLit (.var nvM) (.var nvN) (.add m m) t (.var 19))) ]) ])
      , .bAll 19 (.var nvN) (.bAll 18 (.var nvN)
          (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
                  (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 18)))
            (.eq (.var 19) (.var 18)))) ] 4 List.mem_cons_self ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    dsimp only [nc1VarEx]
    refine v0BExElimMem 19 (.var nvN)
      (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19)) (.mem (.var 19) sAlpha))
      (by v0m)
      (fun w => .and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w)) (.mem (.var w) sAlpha))
      (fun w _ =>
        ⟨sameShape_varLit3D_subst t m (.var w) ht19 hm19,
         ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩)
      fun w hw => by
        have hw18 : w ≠ 18 := by
          have h1 : ((mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19)).and
              (.mem (.var 19) sAlpha)).maxVar < w :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hw
          dsimp only [mem3D, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
          omega
        refine v0AndLMem (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w)) (.mem (.var w) sAlpha)
          (by v0m) ?_
        refine v0BAllUseMem 19 (.var nvN) (.var w)
          (.bAll 18 (.var nvN)
            (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19))
                    (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 18)))
              (.eq (.var 19) (.var 18))))
          (.bAll 18 (.var nvN)
            (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
                    (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 18)))
              (.eq (.var w) (.var 18)))) (by v0m)
          ⟨fun ρ L _ => evalSub_update_unused .var 19 (.var w) ρ L (.var nvN) rfl, fun s18 =>
            ⟨⟨sameShape_varLit3D_env
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L (.var nvN) rfl,
                    evalSub_update_unused _ 19 (.var w) ρ L (.var nvN) rfl,
                    evalSub_update_unused _ 18 s18 ρ L (.var nvN) rfl])
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L (.var nvM) rfl,
                    evalSub_update_unused _ 19 (.var w) ρ L (.var nvM) rfl,
                    evalSub_update_unused _ 18 s18 ρ L (.var nvM) rfl])
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L t ht18,
                    evalSub_update_unused _ 19 (.var w) ρ L t ht19,
                    evalSub_update_unused _ 18 s18 ρ L t ht18])
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L m hm18,
                    evalSub_update_unused _ 19 (.var w) ρ L m hm19,
                    evalSub_update_unused _ 18 s18 ρ L m hm18])
                (fun _ _ _ => by
                  dsimp only [evalSub]; simp [updateEnv, hw18]),
              sameShape_varLit3D_env
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L (.var nvN) rfl,
                    evalSub_update_unused _ 19 (.var w) ρ L (.var nvN) rfl,
                    evalSub_update_unused _ 18 s18 ρ L (.var nvN) rfl])
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L (.var nvM) rfl,
                    evalSub_update_unused _ 19 (.var w) ρ L (.var nvM) rfl,
                    evalSub_update_unused _ 18 s18 ρ L (.var nvM) rfl])
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L t ht18,
                    evalSub_update_unused _ 19 (.var w) ρ L t ht19,
                    evalSub_update_unused _ 18 s18 ρ L t ht18])
                (fun ρ L _ => by
                  rw [evalSub_update_unused _ 18 s18 ρ L m hm18,
                    evalSub_update_unused _ 19 (.var w) ρ L m hm19,
                    evalSub_update_unused _ 18 s18 ρ L m hm18])
                (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
             fun _ _ _ => by
               dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, hw18]⟩⟩
          (v0W (.ax (.lt (.var w) (.var nvN))) (by v0r) (by v0r)) ?_
        refine v0BAllUseMem 18 (.var nvN) v
          (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
                  (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 18)))
            (.eq (.var w) (.var 18)))
          (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
                  (mem3D nsVarLit (.var nvM) (.var nvN) m t v))
            (.eq (.var w) v)) (by v0m)
          ⟨⟨sameShape_varLit3D_env
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L (.var nvN) rfl)
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L (.var nvM) rfl)
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L t ht18)
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L m hm18)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, hw18]),
            sameShape_varLit3D_env
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L (.var nvN) rfl)
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L (.var nvM) rfl)
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L t ht18)
              (fun ρ L _ => evalSub_update_unused .var 18 v ρ L m hm18)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
           fun _ _ _ => by
             dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, hw18]⟩
          (v0W (.ax (.lt v (.var nvN))) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
            (mem3D nsVarLit (.var nvM) (.var nvN) m t v))
          (.andR (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
            (mem3D nsVarLit (.var nvM) (.var nvN) m t v)
            (v0W (.ax (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))) (by v0r) (by v0r))
            (v0W (.ax (mem3D nsVarLit (.var nvM) (.var nvN) m t v)) (by v0r) (by v0r))) ?_
        refine v0Cut1 (.eq (.var w) v)
          (v0W (v0_imp_elim_mem
            (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
              (mem3D nsVarLit (.var nvM) (.var nvN) m t v))
            (.eq (.var w) v)
            (Γ := [ .and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
                      (mem3D nsVarLit (.var nvM) (.var nvN) m t v)
                  , .imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var w))
                      (mem3D nsVarLit (.var nvM) (.var nvN) m t v)) (.eq (.var w) v) ])
            (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
        exact v0Cut1 (.mem v sAlpha)
          (v0W (.basicMemCong (.var w) v sAlpha) (by v0r) (by v0r))
          (v0W (.ax (.mem v sAlpha)) (by v0r) (by v0r))
  have hrev : V0ExtProof
      [.lt v (.var nvN), mem3D nsVarLit (.var nvM) (.var nvN) m t v, .mem v sAlpha]
      [nc1VarEx t m] := by
    dsimp only [nc1VarEx]
    exact v0BExWit 19 (.var nvN) v
      (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19)) (.mem (.var 19) sAlpha))
      (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t v) (.mem v sAlpha))
      ⟨sameShape_varLit3D_subst t m v ht19 hm19,
       ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩
      (v0W (.ax (.lt v (.var nvN))) (by v0r) (by v0r))
      (.andR (mem3D nsVarLit (.var nvM) (.var nvN) m t v) (.mem v sAlpha)
        (v0W (.ax (mem3D nsVarLit (.var nvM) (.var nvN) m t v)) (by v0r) (by v0r))
        (v0W (.ax (.mem v sAlpha)) (by v0r) (by v0r)))
  refine v0Cut1 (nc1AtomInvBody t m) (v0W hatom (by v0r) (by v0r)) ?_
  dsimp only [nc1AtomInvBody]
  refine v0AndListAtMem
    [ .imp (nc1At t m nsTop) (nc1Val t m)
    , .imp (nc1At t m nsBot) (.neg (nc1Val t m))
    , .imp (nc1At t m nsVar) (.iff (nc1Val t m) (nc1VarEx t m)) ] 2 List.mem_cons_self ?_
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  refine v0Cut1 ((nc1Val t m).iff (nc1VarEx t m))
    (v0W (v0_imp_elim_mem (nc1At t m nsVar) ((nc1Val t m).iff (nc1VarEx t m))
      (Γ := [nc1At t m nsVar, (nc1At t m nsVar).imp ((nc1Val t m).iff (nc1VarEx t m))])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1VarEx t m).iff (.mem v sAlpha))
    (v0IffR (nc1VarEx t m) (.mem v sAlpha) (v0W huniq (by v0r) (by v0r)) (v0W hrev (by v0r) (by v0r))) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t m, nc1VarEx t m, .mem v sAlpha]) 3
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] (by decide))
    (by v0r) (by v0r)

/-- Negative literal soundness: `nc1At t m nsNeg`, `nc1At t (2*m) nsVar`, and `VarLit(2*m, t, v)`
yield `nc1Val t m ↔ ¬ (v ∈ sAlpha)`. -/
def v0_nc1_atom_var_neg (t m v : NumTerm)
    (ht18 : numTermHasVar 18 t = false) (ht19 : numTermHasVar 19 t = false)
    (hm18 : numTermHasVar 18 m = false) (hm19 : numTermHasVar 19 m = false) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode
      , .lt t (.var nvM), .lt .zero m, .lt m (.var nvA), .lt v (.var nvN)
      , nc1At t m nsNeg, nc1At t (.add m m) nsVar, mem3D nsVarLit (.var nvM) (.var nvN) (.add m m) t v ]
      [(nc1Val t m).iff (.neg (.mem v sAlpha))] := by
  let twoM := NumTerm.add m m
  have h2m18 : numTermHasVar 18 twoM = false := by
    dsimp only [twoM, numTermHasVar]; simp [hm18]
  have h2m19 : numTermHasVar 19 twoM = false := by
    dsimp only [twoM, numTermHasVar]; simp [hm19]
  have h0_2m : V0ExtProof [.lt .zero m] [.lt .zero twoM] :=
    v0Arith1 (.lt .zero m) (.lt .zero twoM) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoM, NumTerm.evalLen] at h ⊢; omega
  have h2m_2A : V0ExtProof [.lt m (.var nvA)] [.lt twoM nc1TwoA] :=
    v0Arith1 (.lt m (.var nvA)) (.lt twoM nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoM, nc1TwoA, NumTerm.evalLen] at h ⊢; omega
  refine v0Cut1 (.lt .zero twoM) (v0W h0_2m (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt twoM nc1TwoA) (v0W h2m_2A (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t m).iff (.neg (nc1Val t twoM)))
    (v0W (v0_nc1_val_neg t m) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoM).iff (.mem v sAlpha))
    (v0W (v0_nc1_atom_var_pos t twoM v ht18 ht19 h2m18 h2m19) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t m, nc1Val t twoM, .mem v sAlpha]) 3
    [.iff (.atom 0) (.neg (.atom 1)), .iff (.atom 1) (.atom 2)]
    [.iff (.atom 0) (.neg (.atom 2))] (by decide)) (by v0r) (by v0r)

/-- Evaluates implication shorthand `nc1IsImp t m` to `nc1Val t m ↔ (nc1Val t (4*m) → nc1Val t (2*m + 1))`. -/
def v0_nc1_isImp_iff (t m : NumTerm) :
    V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), .lt .zero m, nc1IsImp t m]
      [(nc1Val t m).iff (.imp (nc1Val t (.add (.add m m) (.add m m))) (nc1Val t (.add (.add m m) .one)))] := by
  let twoM := NumTerm.add m m
  let fourM := NumTerm.add twoM twoM
  let impFs := [.lt (.mul m (numConst 4)) nc1TwoA, nc1At t m nsOr, nc1At t (.add m m) nsNeg]
  dsimp only [nc1IsImp]
  refine v0AndListAtMem impFs 0 (by v0m) ?_
  refine v0AndListAtMem impFs 1 (by v0m) ?_
  refine v0AndListAtMem impFs 2 (by v0m) ?_
  dsimp only [impFs, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hm_A : V0ExtProof [.lt (.mul m (numConst 4)) nc1TwoA] [.lt m (.var nvA)] :=
    v0Arith1 (.lt (.mul m (numConst 4)) nc1TwoA) (.lt m (.var nvA)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h; omega
  have h2m_A : V0ExtProof [.lt (.mul m (numConst 4)) nc1TwoA] [.lt twoM (.var nvA)] :=
    v0Arith1 (.lt (.mul m (numConst 4)) nc1TwoA) (.lt twoM (.var nvA)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, nc1TwoA, twoM, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h; omega
  have h0_2m : V0ExtProof [.lt .zero m] [.lt .zero twoM] :=
    v0Arith1 (.lt .zero m) (.lt .zero twoM) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoM, NumTerm.evalLen] at h ⊢; omega
  refine v0Cut1 (.lt m (.var nvA)) (v0W hm_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt twoM (.var nvA)) (v0W h2m_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero twoM) (v0W h0_2m (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t m).iff (.or (nc1Val t twoM) (nc1Val t (.add twoM .one))))
    (v0W (v0_nc1_val_or t m) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoM).iff (.neg (nc1Val t fourM)))
    (v0W (v0_nc1_val_neg t twoM) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t m, nc1Val t twoM, nc1Val t (.add twoM .one), nc1Val t fourM]) 4
    [.iff (.atom 0) (.or (.atom 1) (.atom 2)), .iff (.atom 1) (.neg (.atom 3))]
    [.iff (.atom 0) (.imp (.atom 3) (.atom 2))] (by decide)) (by v0r) (by v0r)

/-- Shape congruence for `nc1IsoCheck` on left/right isomorphism witnesses. -/
theorem sameShape_nc1IsoCheck_left {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (slot : Nat) {t t' t₁ t₁' r₁ r₁' t₂ t₂' r₂ r₂' : NumTerm}
    (ht14 : numTermHasVar 14 t = false) (ht14' : numTermHasVar 14 t' = false)
    (ht15 : numTermHasVar 15 t = false) (ht15' : numTermHasVar 15 t' = false)
    (_ht19 : numTermHasVar 19 t = false) (_ht19' : numTermHasVar 19 t' = false)
    (ht1_14 : numTermHasVar 14 t₁ = false) (ht1_14' : numTermHasVar 14 t₁' = false)
    (ht1_15 : numTermHasVar 15 t₁ = false) (ht1_15' : numTermHasVar 15 t₁' = false)
    (ht1_19 : numTermHasVar 19 t₁ = false) (ht1_19' : numTermHasVar 19 t₁' = false)
    (ht2_14 : numTermHasVar 14 t₂ = false) (ht2_14' : numTermHasVar 14 t₂' = false)
    (ht2_15 : numTermHasVar 15 t₂ = false) (ht2_15' : numTermHasVar 15 t₂' = false)
    (ht2_19 : numTermHasVar 19 t₂ = false) (ht2_19' : numTermHasVar 19 t₂' = false)
    (hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvA) = evalSub s₂ ρ L (.var nvA))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t = evalSub s₂ ρ L t')
    (ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₁')
    (hr1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₁')
    (ht2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₂ = evalSub s₂ ρ L t₂')
    (hr2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L r₂ = evalSub s₂ ρ L r₂') :
    SameArithShapeEnv C s₁ s₂ (nc1IsoCheck slot t t₁ r₁ t₂ r₂) (nc1IsoCheck slot t' t₁' r₁' t₂' r₂') := by
  dsimp only [nc1IsoCheck, andListForm]
  have h2A : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nc1TwoA = evalSub s₂ ρ L nc1TwoA := fun ρ L hC => by
    have h := hA ρ L hC
    change evalSub s₁ ρ L (.var nvA) + evalSub s₁ ρ L (.var nvA) =
      evalSub s₂ ρ L (.var nvA) + evalSub s₂ ρ L (.var nvA)
    rw [h]
  refine ⟨mem3D_shape' (nsIso slot) h2A h2A ht hr1 hr2, ⟨h2A, fun su => ⟨fun ρ L hC => ?_, fun sv => ?_⟩⟩⟩
  · have h := h2A ρ L hC
    change evalSub (updateEnv s₁ 14 su) ρ L nc1TwoA = evalSub (updateEnv s₂ 14 su) ρ L nc1TwoA
    rw [evalSub_update_unused _ 14 su ρ L nc1TwoA rfl,
      evalSub_update_unused _ 14 su ρ L nc1TwoA rfl]
    exact h
  · let sa1 := updateEnv (updateEnv s₁ 14 su) 15 sv
    let sa2 := updateEnv (updateEnv s₂ 14 su) 15 sv
    have l2 : ∀ q₁ q₂, numTermHasVar 14 q₁ = false → numTermHasVar 14 q₂ = false →
        numTermHasVar 15 q₁ = false → numTermHasVar 15 q₂ = false →
        (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂) →
        ∀ ρ L, satArithList C ρ L → evalSub sa1 ρ L q₁ = evalSub sa2 ρ L q₂ := fun q₁ q₂ a1 a2 b1 b2 hq ρ L hC => by
      dsimp only [sa1, sa2]
      rw [evalSub_update_unused _ 15 sv ρ L q₁ b1, evalSub_update_unused _ 14 su ρ L q₁ a1,
        evalSub_update_unused _ 15 sv ρ L q₂ b2, evalSub_update_unused _ 14 su ρ L q₂ a2]
      exact hq ρ L hC
    have hA' := l2 (.var nvA) (.var nvA) rfl rfl rfl rfl hA
    have h2A' := l2 nc1TwoA nc1TwoA rfl rfl rfl rfl h2A
    have hM' := l2 (.var nvM) (.var nvM) rfl rfl rfl rfl hM
    have hN' := l2 (.var nvN) (.var nvN) rfl rfl rfl rfl hN
    have ht' := l2 t t' ht14 ht14' ht15 ht15' ht
    have ht1' := l2 t₁ t₁' ht1_14 ht1_14' ht1_15 ht1_15' ht1
    have ht2' := l2 t₂ t₂' ht2_14 ht2_14' ht2_15 ht2_15' ht2
    have hu : ∀ ρ L, satArithList C ρ L → evalSub sa1 ρ L (.var 14) = evalSub sa2 ρ L (.var 14) := fun _ _ _ => by
      dsimp only [sa1, sa2, evalSub]; simp [updateEnv]
    have hv : ∀ ρ L, satArithList C ρ L → evalSub sa1 ρ L (.var 15) = evalSub sa2 ρ L (.var 15) := fun _ _ _ => by
      dsimp only [sa1, sa2, evalSub]; simp [updateEnv]
    have h2u : ∀ ρ L, satArithList C ρ L →
        evalSub sa1 ρ L (.add (.var 14) (.var 14)) = evalSub sa2 ρ L (.add (.var 14) (.var 14)) := fun ρ L hC => by
      have h := hu ρ L hC
      change evalSub sa1 ρ L (.var 14) + evalSub sa1 ρ L (.var 14) =
        evalSub sa2 ρ L (.var 14) + evalSub sa2 ρ L (.var 14)
      rw [h]
    have h2v : ∀ ρ L, satArithList C ρ L →
        evalSub sa1 ρ L (.add (.var 15) (.var 15)) = evalSub sa2 ρ L (.add (.var 15) (.var 15)) := fun ρ L hC => by
      have h := hv ρ L hC
      change evalSub sa1 ρ L (.var 15) + evalSub sa1 ρ L (.var 15) =
        evalSub sa2 ρ L (.var 15) + evalSub sa2 ρ L (.var 15)
      rw [h]
    have h2u1 : ∀ ρ L, satArithList C ρ L →
        evalSub sa1 ρ L (.add (.add (.var 14) (.var 14)) .one) =
          evalSub sa2 ρ L (.add (.add (.var 14) (.var 14)) .one) := fun ρ L hC => by
      have h := h2u ρ L hC
      change evalSub sa1 ρ L (.add (.var 14) (.var 14)) + 1 =
        evalSub sa2 ρ L (.add (.var 14) (.var 14)) + 1
      rw [h]
    have h2v1 : ∀ ρ L, satArithList C ρ L →
        evalSub sa1 ρ L (.add (.add (.var 15) (.var 15)) .one) =
          evalSub sa2 ρ L (.add (.add (.var 15) (.var 15)) .one) := fun ρ L hC => by
      have h := h2v ρ L hC
      change evalSub sa1 ρ L (.add (.var 15) (.var 15)) + 1 =
        evalSub sa2 ρ L (.add (.var 15) (.var 15)) + 1
      rw [h]
    have hiso : ∀ a b, (∀ ρ L, satArithList C ρ L → evalSub sa1 ρ L a = evalSub sa2 ρ L a) →
        (∀ ρ L, satArithList C ρ L → evalSub sa1 ρ L b = evalSub sa2 ρ L b) →
        SameArithShapeEnv C sa1 sa2 (mem3D (nsIso slot) nc1TwoA nc1TwoA t a b)
          (mem3D (nsIso slot) nc1TwoA nc1TwoA t' a b) := fun a b ha hb =>
      mem3D_shape' (nsIso slot) h2A' h2A' ht' ha hb
    refine ⟨hiso (.var 14) (.var 15) hu hv, ⟨fun ρ L hC => by
        have h := hu ρ L hC
        change 0 < evalSub sa1 ρ L (.var 14) ↔ 0 < evalSub sa2 ρ L (.var 14)
        rw [h],
      fun ρ L hC => by
        have h := hv ρ L hC
        change 0 < evalSub sa1 ρ L (.var 15) ↔ 0 < evalSub sa2 ρ L (.var 15)
        rw [h],
      ⟨⟨sameShape_nc1At nsTop hM' ht1' hu, sameShape_nc1At nsTop hM' ht2' hv⟩,
       ⟨sameShape_nc1At nsBot hM' ht1' hu, sameShape_nc1At nsBot hM' ht2' hv⟩,
       ⟨sameShape_nc1At nsVar hM' ht1' hu, sameShape_nc1At nsVar hM' ht2' hv,
        ⟨hN', fun sx =>
          let lit1 := sameShape_varLit3D_env
            (fun ρ L hC => by
              have h := hN' ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L (.var nvN) =
                evalSub (updateEnv sa2 19 sx) ρ L (.var nvN)
              rw [evalSub_update_unused _ 19 sx ρ L (.var nvN) rfl,
                evalSub_update_unused _ 19 sx ρ L (.var nvN) rfl]
              exact h)
            (fun ρ L hC => by
              have h := hM' ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L (.var nvM) =
                evalSub (updateEnv sa2 19 sx) ρ L (.var nvM)
              rw [evalSub_update_unused _ 19 sx ρ L (.var nvM) rfl,
                evalSub_update_unused _ 19 sx ρ L (.var nvM) rfl]
              exact h)
            (fun ρ L hC => by
              have h := ht1' ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L t₁ =
                evalSub (updateEnv sa2 19 sx) ρ L t₁'
              rw [evalSub_update_unused _ 19 sx ρ L t₁ ht1_19,
                evalSub_update_unused _ 19 sx ρ L t₁' ht1_19']
              exact h)
            (fun ρ L hC => by
              have h := hu ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L (.var 14) =
                evalSub (updateEnv sa2 19 sx) ρ L (.var 14)
              rw [evalSub_update_unused _ 19 sx ρ L (.var 14) rfl,
                evalSub_update_unused _ 19 sx ρ L (.var 14) rfl]
              exact h)
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
          let lit2 := sameShape_varLit3D_env
            (fun ρ L hC => by
              have h := hN' ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L (.var nvN) =
                evalSub (updateEnv sa2 19 sx) ρ L (.var nvN)
              rw [evalSub_update_unused _ 19 sx ρ L (.var nvN) rfl,
                evalSub_update_unused _ 19 sx ρ L (.var nvN) rfl]
              exact h)
            (fun ρ L hC => by
              have h := hM' ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L (.var nvM) =
                evalSub (updateEnv sa2 19 sx) ρ L (.var nvM)
              rw [evalSub_update_unused _ 19 sx ρ L (.var nvM) rfl,
                evalSub_update_unused _ 19 sx ρ L (.var nvM) rfl]
              exact h)
            (fun ρ L hC => by
              have h := ht2' ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L t₂ =
                evalSub (updateEnv sa2 19 sx) ρ L t₂'
              rw [evalSub_update_unused _ 19 sx ρ L t₂ ht2_19,
                evalSub_update_unused _ 19 sx ρ L t₂' ht2_19']
              exact h)
            (fun ρ L hC => by
              have h := hv ρ L hC
              change evalSub (updateEnv sa1 19 sx) ρ L (.var 15) =
                evalSub (updateEnv sa2 19 sx) ρ L (.var 15)
              rw [evalSub_update_unused _ 19 sx ρ L (.var 15) rfl,
                evalSub_update_unused _ 19 sx ρ L (.var 15) rfl]
              exact h)
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
          ⟨⟨lit1, lit2⟩, ⟨lit2, lit1⟩⟩⟩⟩,
       ⟨sameShape_nc1At nsNeg hM' ht1' hu, sameShape_nc1At nsNeg hM' ht2' hv,
        fun ρ L hC => by
          have h := hu ρ L hC; have ha := hA' ρ L hC
          change evalSub sa1 ρ L (.var 14) < evalSub sa1 ρ L (.var nvA) ↔
            evalSub sa2 ρ L (.var 14) < evalSub sa2 ρ L (.var nvA)
          rw [h, ha],
        fun ρ L hC => by
          have h := hv ρ L hC; have ha := hA' ρ L hC
          change evalSub sa1 ρ L (.var 15) < evalSub sa1 ρ L (.var nvA) ↔
            evalSub sa2 ρ L (.var 15) < evalSub sa2 ρ L (.var nvA)
          rw [h, ha],
        hiso (.add (.var 14) (.var 14)) (.add (.var 15) (.var 15)) h2u h2v⟩,
       ⟨sameShape_nc1At nsAnd hM' ht1' hu, sameShape_nc1At nsAnd hM' ht2' hv,
        fun ρ L hC => by
          have h := hu ρ L hC; have ha := hA' ρ L hC
          change evalSub sa1 ρ L (.var 14) < evalSub sa1 ρ L (.var nvA) ↔
            evalSub sa2 ρ L (.var 14) < evalSub sa2 ρ L (.var nvA)
          rw [h, ha],
        fun ρ L hC => by
          have h := hv ρ L hC; have ha := hA' ρ L hC
          change evalSub sa1 ρ L (.var 15) < evalSub sa1 ρ L (.var nvA) ↔
            evalSub sa2 ρ L (.var 15) < evalSub sa2 ρ L (.var nvA)
          rw [h, ha],
        hiso (.add (.var 14) (.var 14)) (.add (.var 15) (.var 15)) h2u h2v,
        hiso (.add (.add (.var 14) (.var 14)) .one) (.add (.add (.var 15) (.var 15)) .one) h2u1 h2v1⟩,
       ⟨sameShape_nc1At nsOr hM' ht1' hu, sameShape_nc1At nsOr hM' ht2' hv,
        fun ρ L hC => by
          have h := hu ρ L hC; have ha := hA' ρ L hC
          change evalSub sa1 ρ L (.var 14) < evalSub sa1 ρ L (.var nvA) ↔
            evalSub sa2 ρ L (.var 14) < evalSub sa2 ρ L (.var nvA)
          rw [h, ha],
        fun ρ L hC => by
          have h := hv ρ L hC; have ha := hA' ρ L hC
          change evalSub sa1 ρ L (.var 15) < evalSub sa1 ρ L (.var nvA) ↔
            evalSub sa2 ρ L (.var 15) < evalSub sa2 ρ L (.var nvA)
          rw [h, ha],
        hiso (.add (.var 14) (.var 14)) (.add (.var 15) (.var 15)) h2u h2v,
        hiso (.add (.add (.var 14) (.var 14)) .one) (.add (.add (.var 15) (.var 15)) .one) h2u1 h2v1⟩⟩⟩⟩

private def nc1IsoPairBody (slot : Nat) (t t₁ u t₂ v : NumTerm) : SigmaB0Form :=
  let isoAt (a b : NumTerm) := mem3D (nsIso slot) nc1TwoA nc1TwoA t a b
  let twoU := NumTerm.add u u; let twoV := NumTerm.add v v
  .imp (isoAt u v)
    (andListForm
      [ .lt .zero u, .lt .zero v
      , orListForm
          [ .and (nc1At t₁ u nsTop) (nc1At t₂ v nsTop)
          , .and (nc1At t₁ u nsBot) (nc1At t₂ v nsBot)
          , andListForm
              [ nc1At t₁ u nsVar, nc1At t₂ v nsVar
              , .bAll 19 (.var nvN)
                  (.iff (mem3D nsVarLit (.var nvM) (.var nvN) u t₁ (.var 19))
                    (mem3D nsVarLit (.var nvM) (.var nvN) v t₂ (.var 19))) ]
          , andListForm
              [ nc1At t₁ u nsNeg, nc1At t₂ v nsNeg
              , .lt u (.var nvA), .lt v (.var nvA), isoAt twoU twoV ]
          , andListForm
              [ nc1At t₁ u nsAnd, nc1At t₂ v nsAnd
              , .lt u (.var nvA), .lt v (.var nvA)
              , isoAt twoU twoV, isoAt (.add twoU .one) (.add twoV .one) ]
          , andListForm
              [ nc1At t₁ u nsOr, nc1At t₂ v nsOr
              , .lt u (.var nvA), .lt v (.var nvA)
              , isoAt twoU twoV, isoAt (.add twoU .one) (.add twoV .one) ] ] ])

private theorem sameShape_nc1IsoPairBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (slot : Nat) {t t' t₁ t₁' u u' t₂ t₂' v v' : NumTerm}
    (ht1_19 : numTermHasVar 19 t₁ = false) (ht1_19' : numTermHasVar 19 t₁' = false)
    (ht2_19 : numTermHasVar 19 t₂ = false) (ht2_19' : numTermHasVar 19 t₂' = false)
    (hu19 : numTermHasVar 19 u = false) (hu19' : numTermHasVar 19 u' = false)
    (hv19 : numTermHasVar 19 v = false) (hv19' : numTermHasVar 19 v' = false)
    (hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvA) = evalSub s₂ ρ L (.var nvA))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t = evalSub s₂ ρ L t')
    (ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₁')
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u = evalSub s₂ ρ L u')
    (ht2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₂ = evalSub s₂ ρ L t₂')
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v = evalSub s₂ ρ L v') :
    SameArithShapeEnv C s₁ s₂ (nc1IsoPairBody slot t t₁ u t₂ v)
      (nc1IsoPairBody slot t' t₁' u' t₂' v') := by
  have h2A : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nc1TwoA = evalSub s₂ ρ L nc1TwoA := fun ρ L hC => by
    have h := hA ρ L hC
    change evalSub s₁ ρ L (.var nvA) + evalSub s₁ ρ L (.var nvA) =
      evalSub s₂ ρ L (.var nvA) + evalSub s₂ ρ L (.var nvA); rw [h]
  have h2u : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.add u u) = evalSub s₂ ρ L (.add u' u') := fun ρ L hC => by
    have h := hu ρ L hC
    change evalSub s₁ ρ L u + evalSub s₁ ρ L u = evalSub s₂ ρ L u' + evalSub s₂ ρ L u'; rw [h]
  have h2v : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.add v v) = evalSub s₂ ρ L (.add v' v') := fun ρ L hC => by
    have h := hv ρ L hC
    change evalSub s₁ ρ L v + evalSub s₁ ρ L v = evalSub s₂ ρ L v' + evalSub s₂ ρ L v'; rw [h]
  have h2u1 : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.add (.add u u) .one) = evalSub s₂ ρ L (.add (.add u' u') .one) := fun ρ L hC => by
    have h := h2u ρ L hC
    change evalSub s₁ ρ L (.add u u) + 1 = evalSub s₂ ρ L (.add u' u') + 1; rw [h]
  have h2v1 : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.add (.add v v) .one) = evalSub s₂ ρ L (.add (.add v' v') .one) := fun ρ L hC => by
    have h := h2v ρ L hC
    change evalSub s₁ ρ L (.add v v) + 1 = evalSub s₂ ρ L (.add v' v') + 1; rw [h]
  have hiso : ∀ a a' b b',
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a = evalSub s₂ ρ L a') →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b = evalSub s₂ ρ L b') →
      SameArithShapeEnv C s₁ s₂ (mem3D (nsIso slot) nc1TwoA nc1TwoA t a b)
        (mem3D (nsIso slot) nc1TwoA nc1TwoA t' a' b') := fun _ _ _ _ ha hb =>
    mem3D_shape' (nsIso slot) h2A h2A ht ha hb
  dsimp only [nc1IsoPairBody, andListForm]
  refine ⟨hiso u u' v v' hu hv, ⟨fun ρ L hC => by
      have h := hu ρ L hC
      change 0 < evalSub s₁ ρ L u ↔ 0 < evalSub s₂ ρ L u'
      rw [h],
    fun ρ L hC => by
      have h := hv ρ L hC
      change 0 < evalSub s₁ ρ L v ↔ 0 < evalSub s₂ ρ L v'
      rw [h],
    ⟨⟨sameShape_nc1At nsTop hM ht1 hu, sameShape_nc1At nsTop hM ht2 hv⟩,
     ⟨sameShape_nc1At nsBot hM ht1 hu, sameShape_nc1At nsBot hM ht2 hv⟩,
     ⟨sameShape_nc1At nsVar hM ht1 hu, sameShape_nc1At nsVar hM ht2 hv,
      ⟨hN, fun sx =>
        let lit1 := sameShape_varLit3D_env
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ rfl,
            evalSub_update_unused _ 19 sx ρ L _ rfl]; exact hN ρ L hC)
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ rfl,
            evalSub_update_unused _ 19 sx ρ L _ rfl]; exact hM ρ L hC)
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ ht1_19,
            evalSub_update_unused _ 19 sx ρ L _ ht1_19']; exact ht1 ρ L hC)
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ hu19,
            evalSub_update_unused _ 19 sx ρ L _ hu19']; exact hu ρ L hC)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
        let lit2 := sameShape_varLit3D_env
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ rfl,
            evalSub_update_unused _ 19 sx ρ L _ rfl]; exact hN ρ L hC)
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ rfl,
            evalSub_update_unused _ 19 sx ρ L _ rfl]; exact hM ρ L hC)
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ ht2_19,
            evalSub_update_unused _ 19 sx ρ L _ ht2_19']; exact ht2 ρ L hC)
          (fun ρ L hC => by rw [evalSub_update_unused _ 19 sx ρ L _ hv19,
            evalSub_update_unused _ 19 sx ρ L _ hv19']; exact hv ρ L hC)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
        ⟨⟨lit1, lit2⟩, ⟨lit2, lit1⟩⟩⟩⟩,
     ⟨sameShape_nc1At nsNeg hM ht1 hu, sameShape_nc1At nsNeg hM ht2 hv,
      fun ρ L hC => by
        have h := hu ρ L hC; have ha := hA ρ L hC
        change evalSub s₁ ρ L u < evalSub s₁ ρ L (.var nvA) ↔
          evalSub s₂ ρ L u' < evalSub s₂ ρ L (.var nvA)
        rw [h, ha],
      fun ρ L hC => by
        have h := hv ρ L hC; have ha := hA ρ L hC
        change evalSub s₁ ρ L v < evalSub s₁ ρ L (.var nvA) ↔
          evalSub s₂ ρ L v' < evalSub s₂ ρ L (.var nvA)
        rw [h, ha],
      hiso (.add u u) (.add u' u') (.add v v) (.add v' v') h2u h2v⟩,
     ⟨sameShape_nc1At nsAnd hM ht1 hu, sameShape_nc1At nsAnd hM ht2 hv,
      fun ρ L hC => by
        have h := hu ρ L hC; have ha := hA ρ L hC
        change evalSub s₁ ρ L u < evalSub s₁ ρ L (.var nvA) ↔
          evalSub s₂ ρ L u' < evalSub s₂ ρ L (.var nvA)
        rw [h, ha],
      fun ρ L hC => by
        have h := hv ρ L hC; have ha := hA ρ L hC
        change evalSub s₁ ρ L v < evalSub s₁ ρ L (.var nvA) ↔
          evalSub s₂ ρ L v' < evalSub s₂ ρ L (.var nvA)
        rw [h, ha],
      hiso (.add u u) (.add u' u') (.add v v) (.add v' v') h2u h2v,
      hiso (.add (.add u u) .one) (.add (.add u' u') .one) (.add (.add v v) .one)
        (.add (.add v' v') .one) h2u1 h2v1⟩,
     ⟨sameShape_nc1At nsOr hM ht1 hu, sameShape_nc1At nsOr hM ht2 hv,
      fun ρ L hC => by
        have h := hu ρ L hC; have ha := hA ρ L hC
        change evalSub s₁ ρ L u < evalSub s₁ ρ L (.var nvA) ↔
          evalSub s₂ ρ L u' < evalSub s₂ ρ L (.var nvA)
        rw [h, ha],
      fun ρ L hC => by
        have h := hv ρ L hC; have ha := hA ρ L hC
        change evalSub s₁ ρ L v < evalSub s₁ ρ L (.var nvA) ↔
          evalSub s₂ ρ L v' < evalSub s₂ ρ L (.var nvA)
        rw [h, ha],
      hiso (.add u u) (.add u' u') (.add v v) (.add v' v') h2u h2v,
      hiso (.add (.add u u) .one) (.add (.add u' u') .one) (.add (.add v v) .one)
        (.add (.add v' v') .one) h2u1 h2v1⟩⟩⟩⟩

private def nc1IsoIHBody (slot : Nat) (t t₁ u t₂ v q : NumTerm) : SigmaB0Form :=
  .imp (andListForm [.lt .zero u, .lt .zero v, .le nc1TwoA (.add u q),
      mem3D (nsIso slot) nc1TwoA nc1TwoA t u v])
    ((nc1Val t₁ u).iff (nc1Val t₂ v))

private theorem sameShape_nc1IsoIHBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (slot : Nat) {t t' t₁ t₁' u u' t₂ t₂' v v' q q' : NumTerm}
    (hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvA) = evalSub s₂ ρ L (.var nvA))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t = evalSub s₂ ρ L t')
    (ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₁')
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u = evalSub s₂ ρ L u')
    (ht2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₂ = evalSub s₂ ρ L t₂')
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v = evalSub s₂ ρ L v')
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q = evalSub s₂ ρ L q') :
    SameArithShapeEnv C s₁ s₂ (nc1IsoIHBody slot t t₁ u t₂ v q)
      (nc1IsoIHBody slot t' t₁' u' t₂' v' q') := by
  have h2A : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nc1TwoA = evalSub s₂ ρ L nc1TwoA := fun ρ L hC => by
    have h := hA ρ L hC
    change evalSub s₁ ρ L (.var nvA) + evalSub s₁ ρ L (.var nvA) =
      evalSub s₂ ρ L (.var nvA) + evalSub s₂ ρ L (.var nvA); rw [h]
  refine ⟨⟨fun ρ L hC => by
        have h := hu ρ L hC; change 0 < evalSub s₁ ρ L u ↔ 0 < evalSub s₂ ρ L u'; rw [h],
      fun ρ L hC => by
        have h := hv ρ L hC; change 0 < evalSub s₁ ρ L v ↔ 0 < evalSub s₂ ρ L v'; rw [h],
      fun ρ L hC => by
        have h1 := h2A ρ L hC; have h2 := hu ρ L hC; have h3 := hq ρ L hC
        change evalSub s₁ ρ L nc1TwoA ≤ evalSub s₁ ρ L u + evalSub s₁ ρ L q ↔
          evalSub s₂ ρ L nc1TwoA ≤ evalSub s₂ ρ L u' + evalSub s₂ ρ L q'
        rw [h1, h2, h3],
      mem3D_shape' (nsIso slot) h2A h2A ht hu hv⟩,
    ⟨⟨sameShape_nc1Val hM ht1 hu, sameShape_nc1Val hM ht2 hv⟩,
     ⟨sameShape_nc1Val hM ht2 hv, sameShape_nc1Val hM ht1 hu⟩⟩⟩

private def v0_nc1_iso_step_body (slot vt vt₁ vt₂ wu wv : Nat)
    (hvt : 30 < vt) (hvt1 : 30 < vt₁) (hvt2 : 30 < vt₂) (hwu : 24 < wu) (hwv : 24 < wv)
    (q : NumTerm) (hq20 : numTermHasVar 20 q = false) (hq21 : numTermHasVar 21 q = false) :
    let isoAll := SigmaB0Form.bAll 14 nc1TwoA (.bAll 15 nc1TwoA
      (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var 14) (.var vt₂) (.var 15)))
    let ih := SigmaB0Form.bAll 20 nc1TwoA (.bAll 21 nc1TwoA
      (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) q))
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode
      , .lt (.var vt₁) (.var nvM), .lt (.var vt₂) (.var nvM)
      , .lt (.var wu) nc1TwoA, .lt (.var wv) nc1TwoA
      , isoAll, ih
      , .lt .zero (.var wu), .lt .zero (.var wv)
      , .le nc1TwoA (.add (.var wu) (.add q .one))
      , mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var wu) (.var wv) ]
      [(nc1Val (.var vt₁) (.var wu)).iff (nc1Val (.var vt₂) (.var wv))] := by
  intro isoAll ih
  have hvt1_19 : numTermHasVar 19 (.var vt₁) = false := decide_eq_false (by omega)
  have hvt2_19 : numTermHasVar 19 (.var vt₂) = false := decide_eq_false (by omega)
  have hwu19 : numTermHasVar 19 (.var wu) = false := decide_eq_false (by omega)
  have hwv19 : numTermHasVar 19 (.var wv) = false := decide_eq_false (by omega)
  have hsh14 : SameArithShapeEnv [] (updateEnv NumTerm.var 14 (.var wu)) NumTerm.var
      (.bAll 15 nc1TwoA (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var 14) (.var vt₂) (.var 15)))
      (.bAll 15 nc1TwoA (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 15))) :=
    ⟨fun _ _ _ => rfl, fun sv =>
      sameShape_nc1IsoPairBody slot hvt1_19 hvt1_19 hvt2_19 hvt2_19 rfl hwu19 rfl rfl
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 15 sv ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 14 (.var wu) ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 15 sv ρ L (.var vt) (decide_eq_false (by omega))])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 15 sv ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 14 (.var wu) ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 15 sv ρ L (.var vt₁) (decide_eq_false (by omega))])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 15 sv ρ L (.var 14) rfl,
            evalSub_update_unused _ 15 sv ρ L (.var wu) (decide_eq_false (by omega))]
          dsimp only [evalSub]; simp [updateEnv])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 15 sv ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 14 (.var wu) ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 15 sv ρ L (.var vt₂) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩
  have hsh15 : SameArithShapeEnv [] (updateEnv NumTerm.var 15 (.var wv)) NumTerm.var
      (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 15))
      (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var wv)) :=
    sameShape_nc1IsoPairBody slot hvt1_19 hvt1_19 hvt2_19 hvt2_19 hwu19 hwu19 rfl hwv19
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused .var 15 (.var wv) ρ L (.var vt) (decide_eq_false (by omega)))
      (fun ρ L _ => evalSub_update_unused .var 15 (.var wv) ρ L (.var vt₁) (decide_eq_false (by omega)))
      (fun ρ L _ => evalSub_update_unused .var 15 (.var wv) ρ L (.var wu) (decide_eq_false (by omega)))
      (fun ρ L _ => evalSub_update_unused .var 15 (.var wv) ρ L (.var vt₂) (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
  -- Helper: instantiate IH at `(a, b)` where `2A ≤ a + q` and `a, b < 2A`
  let twoU := NumTerm.add (.var wu) (.var wu)
  let twoV := NumTerm.add (.var wv) (.var wv)
  let ihInst (a b : NumTerm) (ha21 : numTermHasVar 21 a = false) :
      V0ExtProof
        [ ih, .lt .zero a, .lt .zero b, .lt a nc1TwoA, .lt b nc1TwoA
        , .le nc1TwoA (.add a q), mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b ]
        [(nc1Val (.var vt₁) a).iff (nc1Val (.var vt₂) b)] := by
    refine v0BAllUseMem 20 nc1TwoA a
      (.bAll 21 nc1TwoA (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) q))
      (.bAll 21 nc1TwoA (nc1IsoIHBody slot (.var vt) (.var vt₁) a (.var vt₂) (.var 21) q))
      (by v0m)
      ⟨fun _ _ _ => rfl, fun sv =>
        sameShape_nc1IsoIHBody slot
          (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 sv ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 a ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 sv ρ L (.var vt) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 sv ρ L (.var vt₁) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 a ρ L (.var vt₁) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 sv ρ L (.var vt₁) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 sv ρ L (.var 20) rfl,
              evalSub_update_unused _ 21 sv ρ L a ha21]
            dsimp only [evalSub]; simp [updateEnv])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 sv ρ L (.var vt₂) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 a ρ L (.var vt₂) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 sv ρ L (.var vt₂) (decide_eq_false (by omega))])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 sv ρ L q hq21,
              evalSub_update_unused _ 20 a ρ L q hq20,
              evalSub_update_unused _ 21 sv ρ L q hq21])⟩
      (v0W (.ax (.lt a nc1TwoA)) (by v0r) (by v0r)) ?_
    refine v0BAllUseMem 21 nc1TwoA b
      (nc1IsoIHBody slot (.var vt) (.var vt₁) a (.var vt₂) (.var 21) q)
      (nc1IsoIHBody slot (.var vt) (.var vt₁) a (.var vt₂) b q) (by v0m)
      (sameShape_nc1IsoIHBody slot
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => evalSub_update_unused .var 21 b ρ L (.var vt) (decide_eq_false (by omega)))
        (fun ρ L _ => evalSub_update_unused .var 21 b ρ L (.var vt₁) (decide_eq_false (by omega)))
        (fun ρ L _ => evalSub_update_unused .var 21 b ρ L a ha21)
        (fun ρ L _ => evalSub_update_unused .var 21 b ρ L (.var vt₂) (decide_eq_false (by omega)))
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
        (fun ρ L _ => evalSub_update_unused .var 21 b ρ L q hq21))
      (v0W (.ax (.lt b nc1TwoA)) (by v0r) (by v0r)) ?_
    let ihCond := andListForm [.lt .zero a, .lt .zero b, .le nc1TwoA (.add a q),
      mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b]
    dsimp only [nc1IsoIHBody]
    refine v0Cut1 ihCond
      (.andR (.lt .zero a) (andListForm [.lt .zero b, .le nc1TwoA (.add a q),
          mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b])
        (v0W (.ax (.lt .zero a)) (by v0r) (by v0r))
        (.andR (.lt .zero b) (andListForm [.le nc1TwoA (.add a q),
            mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b])
          (v0W (.ax (.lt .zero b)) (by v0r) (by v0r))
          (.andR (.le nc1TwoA (.add a q)) (mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b)
            (v0W (.ax (.le nc1TwoA (.add a q))) (by v0r) (by v0r))
            (v0W (.ax (mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b)) (by v0r) (by v0r))))) ?_
    exact v0W (v0_imp_elim_mem ihCond ((nc1Val (.var vt₁) a).iff (nc1Val (.var vt₂) b))
      (Γ := [ihCond, ihCond.imp ((nc1Val (.var vt₁) a).iff (nc1Val (.var vt₂) b))])
      (by v0m) (by v0m)) (by v0r) (by v0r)
  refine v0BAllUseMem 14 nc1TwoA (.var wu)
    (.bAll 15 nc1TwoA (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var 14) (.var vt₂) (.var 15)))
    (.bAll 15 nc1TwoA (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 15)))
    (by v0m) hsh14 (v0W (.ax (.lt (.var wu) nc1TwoA)) (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 15 nc1TwoA (.var wv)
    (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 15))
    (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var wv))
    (by v0m) hsh15 (v0W (.ax (.lt (.var wv) nc1TwoA)) (by v0r) (by v0r)) ?_
  let isoAt (a b : NumTerm) := mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) a b
  let isoCases : List SigmaB0Form :=
    [ .and (nc1At (.var vt₁) (.var wu) nsTop) (nc1At (.var vt₂) (.var wv) nsTop)
    , .and (nc1At (.var vt₁) (.var wu) nsBot) (nc1At (.var vt₂) (.var wv) nsBot)
    , andListForm
        [ nc1At (.var vt₁) (.var wu) nsVar, nc1At (.var vt₂) (.var wv) nsVar
        , .bAll 19 (.var nvN)
            (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var wu) (.var vt₁) (.var 19))
              (mem3D nsVarLit (.var nvM) (.var nvN) (.var wv) (.var vt₂) (.var 19))) ]
    , andListForm
        [ nc1At (.var vt₁) (.var wu) nsNeg, nc1At (.var vt₂) (.var wv) nsNeg
        , .lt (.var wu) (.var nvA), .lt (.var wv) (.var nvA), isoAt twoU twoV ]
    , andListForm
        [ nc1At (.var vt₁) (.var wu) nsAnd, nc1At (.var vt₂) (.var wv) nsAnd
        , .lt (.var wu) (.var nvA), .lt (.var wv) (.var nvA)
        , isoAt twoU twoV, isoAt (.add twoU .one) (.add twoV .one) ]
    , andListForm
        [ nc1At (.var vt₁) (.var wu) nsOr, nc1At (.var vt₂) (.var wv) nsOr
        , .lt (.var wu) (.var nvA), .lt (.var wv) (.var nvA)
        , isoAt twoU twoV, isoAt (.add twoU .one) (.add twoV .one) ] ]
  let pairBodyFs : List SigmaB0Form := [.lt .zero (.var wu), .lt .zero (.var wv), orListForm isoCases]
  dsimp only [nc1IsoPairBody]
  refine v0Cut1 (andListForm pairBodyFs)
    (v0W (v0_imp_elim_mem (isoAt (.var wu) (.var wv)) (andListForm pairBodyFs)
      (Γ := [isoAt (.var wu) (.var wv), (isoAt (.var wu) (.var wv)).imp (andListForm pairBodyFs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListAtMem pairBodyFs 2 List.mem_cons_self ?_
  dsimp only [pairBodyFs, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  refine v0OrListElimMem isoCases List.mem_cons_self fun idx hidx => ?_
  have h2u21 : numTermHasVar 21 twoU = false := by
    dsimp only [twoU, numTermHasVar]; simp [decide_eq_false (by omega : wu ≠ 21)]
  have h2u1_21 : numTermHasVar 21 (.add twoU .one) = false := by
    dsimp only [twoU, numTermHasVar]; simp [decide_eq_false (by omega : wu ≠ 21)]
  have ha1 : V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt₁) (.var nvM), .lt .zero (.var wu), .lt (.var wu) nc1TwoA]
      [nc1AtomInvBody (.var vt₁) (.var wu)] :=
    v0_nc1_atom_prop (.var vt₁) (.var wu) hvt1_19 hwu19
  have ha2 : V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt₂) (.var nvM), .lt .zero (.var wv), .lt (.var wv) nc1TwoA]
      [nc1AtomInvBody (.var vt₂) (.var wv)] :=
    v0_nc1_atom_prop (.var vt₂) (.var wv) hvt2_19 hwv19
  rcases idx with _ | _ | _ | _ | _ | _ | idx
  · -- Case 0: Top / Top
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndLMem (nc1At (.var vt₁) (.var wu) nsTop) (nc1At (.var vt₂) (.var wv) nsTop) (by v0m) ?_
    refine v0Cut1 (nc1AtomInvBody (.var vt₂) (.var wv)) (v0W ha2 (by v0r) (by v0r)) ?_
    refine v0Cut1 (nc1AtomInvBody (.var vt₁) (.var wu)) (v0W ha1 (by v0r) (by v0r)) ?_
    dsimp only [nc1AtomInvBody]
    refine v0AndListAtMem
      [ .imp (nc1At (.var vt₁) (.var wu) nsTop) (nc1Val (.var vt₁) (.var wu))
      , .imp (nc1At (.var vt₁) (.var wu) nsBot) (.neg (nc1Val (.var vt₁) (.var wu)))
      , .imp (nc1At (.var vt₁) (.var wu) nsVar)
          ((nc1Val (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₁) (.var wu))) ]
      0 List.mem_cons_self ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h1 := v0_imp_elim_mem (nc1At (.var vt₁) (.var wu) nsTop) (nc1Val (.var vt₁) (.var wu))
      (Γ := [nc1At (.var vt₁) (.var wu) nsTop, .imp (nc1At (.var vt₁) (.var wu) nsTop) (nc1Val (.var vt₁) (.var wu))])
      (by v0m) (by v0m)
    refine v0Cut1 (nc1Val (.var vt₁) (.var wu)) (v0W h1 (by v0r) (by v0r)) ?_
    refine v0AndListAtMem
      [ .imp (nc1At (.var vt₂) (.var wv) nsTop) (nc1Val (.var vt₂) (.var wv))
      , .imp (nc1At (.var vt₂) (.var wv) nsBot) (.neg (nc1Val (.var vt₂) (.var wv)))
      , .imp (nc1At (.var vt₂) (.var wv) nsVar)
          ((nc1Val (.var vt₂) (.var wv)).iff (nc1VarEx (.var vt₂) (.var wv))) ]
      0 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h2 := v0_imp_elim_mem (nc1At (.var vt₂) (.var wv) nsTop) (nc1Val (.var vt₂) (.var wv))
      (Γ := [nc1At (.var vt₂) (.var wv) nsTop, .imp (nc1At (.var vt₂) (.var wv) nsTop) (nc1Val (.var vt₂) (.var wv))])
      (by v0m) (by v0m)
    refine v0Cut1 (nc1Val (.var vt₂) (.var wv)) (v0W h2 (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt₁) (.var wu), nc1Val (.var vt₂) (.var wv)]) 2
      [.atom 0, .atom 1] [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)
  · -- Case 1: Bot / Bot
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndLMem (nc1At (.var vt₁) (.var wu) nsBot) (nc1At (.var vt₂) (.var wv) nsBot) (by v0m) ?_
    refine v0Cut1 (nc1AtomInvBody (.var vt₂) (.var wv)) (v0W ha2 (by v0r) (by v0r)) ?_
    refine v0Cut1 (nc1AtomInvBody (.var vt₁) (.var wu)) (v0W ha1 (by v0r) (by v0r)) ?_
    dsimp only [nc1AtomInvBody]
    refine v0AndListAtMem
      [ .imp (nc1At (.var vt₁) (.var wu) nsTop) (nc1Val (.var vt₁) (.var wu))
      , .imp (nc1At (.var vt₁) (.var wu) nsBot) (.neg (nc1Val (.var vt₁) (.var wu)))
      , .imp (nc1At (.var vt₁) (.var wu) nsVar)
          ((nc1Val (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₁) (.var wu))) ]
      1 List.mem_cons_self ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h1 := v0_imp_elim_mem (nc1At (.var vt₁) (.var wu) nsBot) (.neg (nc1Val (.var vt₁) (.var wu)))
      (Γ := [ nc1At (.var vt₁) (.var wu) nsBot
            , .imp (nc1At (.var vt₁) (.var wu) nsBot) (.neg (nc1Val (.var vt₁) (.var wu))) ])
      (by v0m) (by v0m)
    refine v0Cut1 (.neg (nc1Val (.var vt₁) (.var wu))) (v0W h1 (by v0r) (by v0r)) ?_
    refine v0AndListAtMem
      [ .imp (nc1At (.var vt₂) (.var wv) nsTop) (nc1Val (.var vt₂) (.var wv))
      , .imp (nc1At (.var vt₂) (.var wv) nsBot) (.neg (nc1Val (.var vt₂) (.var wv)))
      , .imp (nc1At (.var vt₂) (.var wv) nsVar)
          ((nc1Val (.var vt₂) (.var wv)).iff (nc1VarEx (.var vt₂) (.var wv))) ]
      1 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h2 := v0_imp_elim_mem (nc1At (.var vt₂) (.var wv) nsBot) (.neg (nc1Val (.var vt₂) (.var wv)))
      (Γ := [ nc1At (.var vt₂) (.var wv) nsBot
            , .imp (nc1At (.var vt₂) (.var wv) nsBot) (.neg (nc1Val (.var vt₂) (.var wv))) ])
      (by v0m) (by v0m)
    refine v0Cut1 (.neg (nc1Val (.var vt₂) (.var wv))) (v0W h2 (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt₁) (.var wu), nc1Val (.var vt₂) (.var wv)]) 2
      [.neg (.atom 0), .neg (.atom 1)] [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)
  · -- Case 2: varMatch
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 0 (by v0m) ?_
    refine v0AndListAtMem _ 1 (by v0m) ?_
    refine v0AndListAtMem _ 2 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 (nc1AtomInvBody (.var vt₂) (.var wv)) (v0W ha2 (by v0r) (by v0r)) ?_
    refine v0Cut1 (nc1AtomInvBody (.var vt₁) (.var wu)) (v0W ha1 (by v0r) (by v0r)) ?_
    dsimp only [nc1AtomInvBody]
    refine v0AndListAtMem
      [ .imp (nc1At (.var vt₁) (.var wu) nsTop) (nc1Val (.var vt₁) (.var wu))
      , .imp (nc1At (.var vt₁) (.var wu) nsBot) (.neg (nc1Val (.var vt₁) (.var wu)))
      , .imp (nc1At (.var vt₁) (.var wu) nsVar)
          ((nc1Val (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₁) (.var wu))) ]
      2 List.mem_cons_self ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h1 := v0_imp_elim_mem (nc1At (.var vt₁) (.var wu) nsVar)
      ((nc1Val (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₁) (.var wu)))
      (Γ := [ nc1At (.var vt₁) (.var wu) nsVar
            , .imp (nc1At (.var vt₁) (.var wu) nsVar)
                ((nc1Val (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₁) (.var wu))) ])
      (by v0m) (by v0m)
    refine v0Cut1 ((nc1Val (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₁) (.var wu)))
      (v0W h1 (by v0r) (by v0r)) ?_
    refine v0AndListAtMem
      [ .imp (nc1At (.var vt₂) (.var wv) nsTop) (nc1Val (.var vt₂) (.var wv))
      , .imp (nc1At (.var vt₂) (.var wv) nsBot) (.neg (nc1Val (.var vt₂) (.var wv)))
      , .imp (nc1At (.var vt₂) (.var wv) nsVar)
          ((nc1Val (.var vt₂) (.var wv)).iff (nc1VarEx (.var vt₂) (.var wv))) ]
      2 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h2 := v0_imp_elim_mem (nc1At (.var vt₂) (.var wv) nsVar)
      ((nc1Val (.var vt₂) (.var wv)).iff (nc1VarEx (.var vt₂) (.var wv)))
      (Γ := [ nc1At (.var vt₂) (.var wv) nsVar
            , .imp (nc1At (.var vt₂) (.var wv) nsVar)
                ((nc1Val (.var vt₂) (.var wv)).iff (nc1VarEx (.var vt₂) (.var wv))) ])
      (by v0m) (by v0m)
    refine v0Cut1 ((nc1Val (.var vt₂) (.var wv)).iff (nc1VarEx (.var vt₂) (.var wv)))
      (v0W h2 (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1VarEx (.var vt₁) (.var wu)).iff (nc1VarEx (.var vt₂) (.var wv)))
      (v0W (v0_nc1_varEx_iff_of_all (.var vt₁) (.var wu) (.var vt₂) (.var wv)
        hvt1_19 hvt2_19 hwu19 hwv19) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt₁) (.var wu), nc1Val (.var vt₂) (.var wv),
      nc1VarEx (.var vt₁) (.var wu), nc1VarEx (.var vt₂) (.var wv)]) 4
      [.iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 3)]
      [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)
  · -- Case 3: oneSub (Neg)
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 0 (by v0m) ?_; refine v0AndListAtMem _ 1 (by v0m) ?_
    refine v0AndListAtMem _ 2 (by v0m) ?_; refine v0AndListAtMem _ 3 (by v0m) ?_
    refine v0AndListAtMem _ 4 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0Cut1 (.lt .zero twoU) (v0W (v0Arith1 (Γ := [.lt .zero (.var wu)]) (Δ := [.lt .zero twoU])
      (.lt .zero (.var wu)) (.lt .zero twoU) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero twoV) (v0W (v0Arith1 (Γ := [.lt .zero (.var wv)]) (Δ := [.lt .zero twoV])
      (.lt .zero (.var wv)) (.lt .zero twoV) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt twoU nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)]) (Δ := [.lt twoU nc1TwoA])
      (.lt (.var wu) (.var nvA)) (.lt twoU nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt twoV nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wv) (.var nvA)]) (Δ := [.lt twoV nc1TwoA])
      (.lt (.var wv) (.var nvA)) (.lt twoV nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.le nc1TwoA (.add twoU q))
      (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add q .one))])
        (Δ := [.le nc1TwoA (.add twoU q)])
        (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add q .one)))
        (.le nc1TwoA (.add twoU q)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) twoU).iff (nc1Val (.var vt₂) twoV))
      (v0W (ihInst twoU twoV h2u21) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) (.var wu)).iff (.neg (nc1Val (.var vt₁) twoU)))
      (v0W (v0_nc1_val_neg (.var vt₁) (.var wu)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₂) (.var wv)).iff (.neg (nc1Val (.var vt₂) twoV)))
      (v0W (v0_nc1_val_neg (.var vt₂) (.var wv)) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt₁) (.var wu), nc1Val (.var vt₂) (.var wv),
      nc1Val (.var vt₁) twoU, nc1Val (.var vt₂) twoV]) 4
      [.iff (.atom 2) (.atom 3), .iff (.atom 0) (.neg (.atom 2)), .iff (.atom 1) (.neg (.atom 3))]
      [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)
  · -- Case 4: twoSub nsAnd
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 0 (by v0m) ?_; refine v0AndListAtMem _ 1 (by v0m) ?_
    refine v0AndListAtMem _ 2 (by v0m) ?_; refine v0AndListAtMem _ 3 (by v0m) ?_
    refine v0AndListAtMem _ 4 (by v0m) ?_; refine v0AndListAtMem _ 5 (by v0m) ?_
    refine v0Cut1 (.lt .zero twoU) (v0W (v0Arith1 (Γ := [.lt .zero (.var wu)]) (Δ := [.lt .zero twoU])
      (.lt .zero (.var wu)) (.lt .zero twoU) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero twoV) (v0W (v0Arith1 (Γ := [.lt .zero (.var wv)]) (Δ := [.lt .zero twoV])
      (.lt .zero (.var wv)) (.lt .zero twoV) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero (.add twoU .one)) (v0W (v0ArithTrue (.lt .zero (.add twoU .one)) rfl
      fun ρ L => by change decide (0 < (ρ wu + ρ wu) + 1) = true; exact decide_eq_true (by omega))
      (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero (.add twoV .one)) (v0W (v0ArithTrue (.lt .zero (.add twoV .one)) rfl
      fun ρ L => by change decide (0 < (ρ wv + ρ wv) + 1) = true; exact decide_eq_true (by omega))
      (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt twoU nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)]) (Δ := [.lt twoU nc1TwoA])
      (.lt (.var wu) (.var nvA)) (.lt twoU nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt twoV nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wv) (.var nvA)]) (Δ := [.lt twoV nc1TwoA])
      (.lt (.var wv) (.var nvA)) (.lt twoV nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt (.add twoU .one) nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)])
      (Δ := [.lt (.add twoU .one) nc1TwoA]) (.lt (.var wu) (.var nvA)) (.lt (.add twoU .one) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt (.add twoV .one) nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wv) (.var nvA)])
      (Δ := [.lt (.add twoV .one) nc1TwoA]) (.lt (.var wv) (.var nvA)) (.lt (.add twoV .one) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.le nc1TwoA (.add twoU q))
      (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add q .one))])
        (Δ := [.le nc1TwoA (.add twoU q)])
        (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add q .one)))
        (.le nc1TwoA (.add twoU q)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0r) (by v0r)) ?_
    refine v0Cut1 (.le nc1TwoA (.add (.add twoU .one) q))
      (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add q .one))])
        (Δ := [.le nc1TwoA (.add (.add twoU .one) q)])
        (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add q .one)))
        (.le nc1TwoA (.add (.add twoU .one) q)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) twoU).iff (nc1Val (.var vt₂) twoV))
      (v0W (ihInst twoU twoV h2u21) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) (.add twoU .one)).iff (nc1Val (.var vt₂) (.add twoV .one)))
      (v0W (ihInst (.add twoU .one) (.add twoV .one) h2u1_21) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) (.var wu)).iff
        (.and (nc1Val (.var vt₁) twoU) (nc1Val (.var vt₁) (.add twoU .one))))
      (v0W (v0_nc1_val_and (.var vt₁) (.var wu)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₂) (.var wv)).iff
        (.and (nc1Val (.var vt₂) twoV) (nc1Val (.var vt₂) (.add twoV .one))))
      (v0W (v0_nc1_val_and (.var vt₂) (.var wv)) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt₁) (.var wu), nc1Val (.var vt₂) (.var wv),
      nc1Val (.var vt₁) twoU, nc1Val (.var vt₂) twoV,
      nc1Val (.var vt₁) (.add twoU .one), nc1Val (.var vt₂) (.add twoV .one)]) 6
      [.iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5),
       .iff (.atom 0) (.and (.atom 2) (.atom 4)), .iff (.atom 1) (.and (.atom 3) (.atom 5))]
      [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)
  · -- Case 5: twoSub nsOr
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 0 (by v0m) ?_; refine v0AndListAtMem _ 1 (by v0m) ?_
    refine v0AndListAtMem _ 2 (by v0m) ?_; refine v0AndListAtMem _ 3 (by v0m) ?_
    refine v0AndListAtMem _ 4 (by v0m) ?_; refine v0AndListAtMem _ 5 (by v0m) ?_
    refine v0Cut1 (.lt .zero twoU) (v0W (v0Arith1 (Γ := [.lt .zero (.var wu)]) (Δ := [.lt .zero twoU])
      (.lt .zero (.var wu)) (.lt .zero twoU) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero twoV) (v0W (v0Arith1 (Γ := [.lt .zero (.var wv)]) (Δ := [.lt .zero twoV])
      (.lt .zero (.var wv)) (.lt .zero twoV) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero (.add twoU .one)) (v0W (v0ArithTrue (.lt .zero (.add twoU .one)) rfl
      fun ρ L => by change decide (0 < (ρ wu + ρ wu) + 1) = true; exact decide_eq_true (by omega))
      (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt .zero (.add twoV .one)) (v0W (v0ArithTrue (.lt .zero (.add twoV .one)) rfl
      fun ρ L => by change decide (0 < (ρ wv + ρ wv) + 1) = true; exact decide_eq_true (by omega))
      (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt twoU nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)]) (Δ := [.lt twoU nc1TwoA])
      (.lt (.var wu) (.var nvA)) (.lt twoU nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt twoV nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wv) (.var nvA)]) (Δ := [.lt twoV nc1TwoA])
      (.lt (.var wv) (.var nvA)) (.lt twoV nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt (.add twoU .one) nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)])
      (Δ := [.lt (.add twoU .one) nc1TwoA]) (.lt (.var wu) (.var nvA)) (.lt (.add twoU .one) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt (.add twoV .one) nc1TwoA) (v0W (v0Arith1 (Γ := [.lt (.var wv) (.var nvA)])
      (Δ := [.lt (.add twoV .one) nc1TwoA]) (.lt (.var wv) (.var nvA)) (.lt (.add twoV .one) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, twoV, nc1TwoA, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.le nc1TwoA (.add twoU q))
      (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add q .one))])
        (Δ := [.le nc1TwoA (.add twoU q)])
        (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add q .one)))
        (.le nc1TwoA (.add twoU q)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0r) (by v0r)) ?_
    refine v0Cut1 (.le nc1TwoA (.add (.add twoU .one) q))
      (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add q .one))])
        (Δ := [.le nc1TwoA (.add (.add twoU .one) q)])
        (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add q .one)))
        (.le nc1TwoA (.add (.add twoU .one) q)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) twoU).iff (nc1Val (.var vt₂) twoV))
      (v0W (ihInst twoU twoV h2u21) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) (.add twoU .one)).iff (nc1Val (.var vt₂) (.add twoV .one)))
      (v0W (ihInst (.add twoU .one) (.add twoV .one) h2u1_21) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₁) (.var wu)).iff
        (.or (nc1Val (.var vt₁) twoU) (nc1Val (.var vt₁) (.add twoU .one))))
      (v0W (v0_nc1_val_or (.var vt₁) (.var wu)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((nc1Val (.var vt₂) (.var wv)).iff
        (.or (nc1Val (.var vt₂) twoV) (nc1Val (.var vt₂) (.add twoV .one))))
      (v0W (v0_nc1_val_or (.var vt₂) (.var wv)) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt₁) (.var wu), nc1Val (.var vt₂) (.var wv),
      nc1Val (.var vt₁) twoU, nc1Val (.var vt₂) twoV,
      nc1Val (.var vt₁) (.add twoU .one), nc1Val (.var vt₂) (.add twoV .one)]) 6
      [.iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5),
       .iff (.atom 0) (.or (.atom 2) (.atom 4)), .iff (.atom 1) (.or (.atom 3) (.atom 5))]
      [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)
  · dsimp only [isoCases, List.length] at hidx
    exact absurd hidx (by omega)

private def v0_nc1_iso_iff_vars (slot vt vt₁ vr₁ vt₂ vr₂ : Nat)
    (hvt : 30 < vt) (hvt1 : 30 < vt₁) (hvr1 : 30 < vr₁) (hvt2 : 30 < vt₂) (_hvr2 : 30 < vr₂) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode
      , .lt (.var vt₁) (.var nvM), .lt (.var vt₂) (.var nvM)
      , .lt .zero (.var vr₁), .lt (.var vr₁) nc1TwoA
      , .lt .zero (.var vr₂), .lt (.var vr₂) nc1TwoA
      , nc1IsoCheck slot (.var vt) (.var vt₁) (.var vr₁) (.var vt₂) (.var vr₂) ]
      [(nc1Val (.var vt₁) (.var vr₁)).iff (nc1Val (.var vt₂) (.var vr₂))] := by
  let isoAll := SigmaB0Form.bAll 14 nc1TwoA (.bAll 15 nc1TwoA
    (nc1IsoPairBody slot (.var vt) (.var vt₁) (.var 14) (.var vt₂) (.var 15)))
  let mkPhi : NumTerm → SigmaB0Form := fun q =>
    .bAll 20 nc1TwoA (.bAll 21 nc1TwoA
      (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) q))
  have hsh : ∀ s : NumTerm, (∀ y, 10 ≤ y → y < 24 → numTermHasVar y s = false) →
      SameArithShapeEnv [] (updateEnv NumTerm.var 25 s) NumTerm.var (mkPhi (.var 25)) (mkPhi s) := fun s hs =>
    ⟨fun _ _ _ => rfl, fun s20 => ⟨fun _ _ _ => rfl, fun s21 =>
      sameShape_nc1IsoIHBody slot
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 s20 ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 25 s ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 s20 ρ L (.var vt) (decide_eq_false (by omega))])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 s20 ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 25 s ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 s20 ρ L (.var vt₁) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 s20 ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 25 s ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 s20 ρ L (.var vt₂) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var 25) rfl,
            evalSub_update_unused _ 20 s20 ρ L (.var 25) rfl,
            evalSub_update_unused _ 21 s21 ρ L s (hs 21 (by omega) (by omega)),
            evalSub_update_unused _ 20 s20 ρ L s (hs 20 (by omega) (by omega))]
          dsimp only [evalSub]; simp [updateEnv])⟩⟩
  have hbase : V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt₁) (.var nvM), .lt (.var vt₂) (.var nvM), isoAll]
      [mkPhi .zero] := by
    refine v0BAllIntro 20 nc1TwoA
      (.bAll 21 nc1TwoA (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) .zero))
      (fun wu => .bAll 21 nc1TwoA (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 21) .zero))
      (fun wu hwu =>
        have hwu21 : 21 < wu := by
          have h1 : (SigmaB0Form.bAll 21 nc1TwoA
              (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) .zero)).maxVar < wu :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
          dsimp only [SigmaB0Form.maxVar] at h1
          omega
        ⟨fun _ _ _ => rfl, fun s21 =>
        sameShape_nc1IsoIHBody slot (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 (.var wu) ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 (.var wu) ρ L (.var vt₁) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var 20) rfl,
              evalSub_update_unused _ 21 s21 ρ L (.var wu) (decide_eq_false (by omega))]
            dsimp only [evalSub]; simp [updateEnv])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 (.var wu) ρ L (.var vt₂) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega))])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
          (fun _ _ _ => rfl)⟩)
      fun wu hwu => by
        have hwu21 : 21 < wu := by
          have h1 : (SigmaB0Form.bAll 21 nc1TwoA
              (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) .zero)).maxVar < wu :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
          dsimp only [SigmaB0Form.maxVar] at h1
          omega
        refine v0BAllIntro 21 nc1TwoA
          (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 21) .zero)
          (fun wv => nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var wv) .zero)
          (fun wv _ => sameShape_nc1IsoIHBody slot (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var vt) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var vt₁) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var wu) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var vt₂) (decide_eq_false (by omega)))
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
            (fun _ _ _ => rfl))
          fun wv hwv => by
            dsimp only [nc1IsoIHBody]
            refine v0ImpR _ _ ?_
            refine v0AndListAtMem
              [.lt .zero (.var wu), .lt .zero (.var wv), .le nc1TwoA (.add (.var wu) .zero),
                mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var wu) (.var wv)] 2 List.mem_cons_self ?_
            dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            exact v0W (v0ArithBot2 (Γ := [.lt (.var wu) nc1TwoA, .le nc1TwoA (.add (.var wu) .zero)])
              (.lt (.var wu) nc1TwoA) (.le nc1TwoA (.add (.var wu) .zero)) rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0r) (by v0r)
  have hstep : ∀ z : Nat, max 24 (max (mkPhi (.var 25)).maxVar
      (listMaxVar [bfvForm nc1BFVSpec sBFV, nc1ValidCode,
        .lt (.var vt₁) (.var nvM), .lt (.var vt₂) (.var nvM), isoAll])) < z →
      V0ExtProof (mkPhi (.var z) ::
        [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt₁) (.var nvM), .lt (.var vt₂) (.var nvM), isoAll])
        [mkPhi (.add (.var z) .one)] := fun z hz => by
    have h24z : 24 < z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz
    refine v0BAllIntro 20 nc1TwoA
      (.bAll 21 nc1TwoA
        (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) (.add (.var z) .one)))
      (fun wu => .bAll 21 nc1TwoA
        (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 21) (.add (.var z) .one)))
      (fun wu hwu =>
        have hzwu : z < wu := by
          have h1 : (SigmaB0Form.bAll 21 nc1TwoA
              (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21)
                (.add (.var z) .one))).maxVar < wu :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
          dsimp only [nc1IsoIHBody, SigmaB0Form.imp, SigmaB0Form.iff, andListForm, mem3D, nc1Val,
            nc1TwoA, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
          omega
        ⟨fun _ _ _ => rfl, fun s21 =>
        sameShape_nc1IsoIHBody slot (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 (.var wu) ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 (.var wu) ρ L (.var vt₁) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var 20) rfl,
              evalSub_update_unused _ 21 s21 ρ L (.var wu) (decide_eq_false (by omega))]
            dsimp only [evalSub]; simp [updateEnv])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega)),
              evalSub_update_unused _ 20 (.var wu) ρ L (.var vt₂) (decide_eq_false (by omega)),
              evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega))])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 21 s21 ρ L (.add (.var z) .one)
                (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl),
              evalSub_update_unused _ 20 (.var wu) ρ L (.add (.var z) .one)
                (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl),
              evalSub_update_unused _ 21 s21 ρ L (.add (.var z) .one)
                (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl)])⟩)
      fun wu hwu => by
        have hzwu : z < wu := by
          have h1 : (SigmaB0Form.bAll 21 nc1TwoA
              (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21)
                (.add (.var z) .one))).maxVar < wu :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
          dsimp only [nc1IsoIHBody, SigmaB0Form.imp, SigmaB0Form.iff, andListForm, mem3D, nc1Val,
            nc1TwoA, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
          omega
        exact v0BAllIntro 21 nc1TwoA
          (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 21) (.add (.var z) .one))
          (fun wv => nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var wv) (.add (.var z) .one))
          (fun wv hwv => sameShape_nc1IsoIHBody slot (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var vt) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var vt₁) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var wu) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.var vt₂) (decide_eq_false (by omega)))
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
            (fun ρ L _ => evalSub_update_unused .var 21 (.var wv) ρ L (.add (.var z) .one)
              (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl)))
          fun wv hwv => by
            have hwuwv : wu < wv := by
              have h1 : (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var wu) (.var vt₂) (.var 21)
                  (.add (.var z) .one)).maxVar < wv :=
                Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwv
              dsimp only [nc1IsoIHBody, SigmaB0Form.imp, SigmaB0Form.iff, andListForm, mem3D, nc1Val,
                nc1TwoA, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
              omega
            dsimp only [nc1IsoIHBody]
            refine v0ImpR _ _ ?_
            refine v0AndListAtMem
              [.lt .zero (.var wu), .lt .zero (.var wv),
                .le nc1TwoA (.add (.var wu) (.add (.var z) .one)),
                mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var wu) (.var wv)] 0 List.mem_cons_self ?_
            refine v0AndListAtMem
              [.lt .zero (.var wu), .lt .zero (.var wv),
                .le nc1TwoA (.add (.var wu) (.add (.var z) .one)),
                mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var wu) (.var wv)] 1
              (List.mem_cons_of_mem _ List.mem_cons_self) ?_
            refine v0AndListAtMem
              [.lt .zero (.var wu), .lt .zero (.var wv),
                .le nc1TwoA (.add (.var wu) (.add (.var z) .one)),
                mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var wu) (.var wv)] 2
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
            refine v0AndListAtMem
              [.lt .zero (.var wu), .lt .zero (.var wv),
                .le nc1TwoA (.add (.var wu) (.add (.var z) .one)),
                mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var wu) (.var wv)] 3
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
            dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            exact v0W (v0_nc1_iso_step_body slot vt vt₁ vt₂ wu wv hvt hvt1 hvt2
              (by omega) (by omega) (.var z) (decide_eq_false (by omega)) (decide_eq_false (by omega)))
              (by v0r) (by v0r)
  have hind := v0IndCleanRange 25 10 24 mkPhi nc1TwoA
    (fun y hy1 _ => by
      dsimp only [nc1TwoA, numTermHasVar, nvA]
      rw [decide_eq_false (by omega)]; rfl)
    hsh hbase hstep
  change V0ExtProof _ [mkPhi nc1TwoA] at hind
  -- Split `nc1IsoCheck` into `isoAt vr₁ vr₂` and `isoAll`, then instantiate `mkPhi nc1TwoA` at `(vr₁, vr₂)`
  dsimp only [nc1IsoCheck]
  refine v0AndLMem (mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var vr₁) (.var vr₂)) isoAll (by v0m) ?_
  refine v0Cut1 (mkPhi nc1TwoA) (v0W hind (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 20 nc1TwoA (.var vr₁)
    (.bAll 21 nc1TwoA (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var 20) (.var vt₂) (.var 21) nc1TwoA))
    (.bAll 21 nc1TwoA (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var vr₁) (.var vt₂) (.var 21) nc1TwoA))
    (by v0m)
    ⟨fun _ _ _ => rfl, fun s21 =>
      sameShape_nc1IsoIHBody slot (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 (.var vr₁) ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 21 s21 ρ L (.var vt) (decide_eq_false (by omega))])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 (.var vr₁) ρ L (.var vt₁) (decide_eq_false (by omega)),
            evalSub_update_unused _ 21 s21 ρ L (.var vt₁) (decide_eq_false (by omega))])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var 20) rfl,
            evalSub_update_unused _ 21 s21 ρ L (.var vr₁) (decide_eq_false (by omega))]
          dsimp only [evalSub]; simp [updateEnv])
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 20 (.var vr₁) ρ L (.var vt₂) (decide_eq_false (by omega)),
            evalSub_update_unused _ 21 s21 ρ L (.var vt₂) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
        (fun _ _ _ => rfl)⟩
    (v0W (.ax (.lt (.var vr₁) nc1TwoA)) (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 21 nc1TwoA (.var vr₂)
    (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var vr₁) (.var vt₂) (.var 21) nc1TwoA)
    (nc1IsoIHBody slot (.var vt) (.var vt₁) (.var vr₁) (.var vt₂) (.var vr₂) nc1TwoA)
    (by v0m)
    (sameShape_nc1IsoIHBody slot (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused .var 21 (.var vr₂) ρ L (.var vt) (decide_eq_false (by omega)))
      (fun ρ L _ => evalSub_update_unused .var 21 (.var vr₂) ρ L (.var vt₁) (decide_eq_false (by omega)))
      (fun ρ L _ => evalSub_update_unused .var 21 (.var vr₂) ρ L (.var vr₁) (decide_eq_false (by omega)))
      (fun ρ L _ => evalSub_update_unused .var 21 (.var vr₂) ρ L (.var vt₂) (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
      (fun _ _ _ => rfl))
    (v0W (.ax (.lt (.var vr₂) nc1TwoA)) (by v0r) (by v0r)) ?_
  let cond := andListForm [.lt .zero (.var vr₁), .lt .zero (.var vr₂),
    .le nc1TwoA (.add (.var vr₁) nc1TwoA), mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var vr₁) (.var vr₂)]
  have hcond : V0ExtProof
      [.lt .zero (.var vr₁), .lt .zero (.var vr₂),
        mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var vr₁) (.var vr₂)]
      [cond] := by
    dsimp only [cond, andListForm]
    exact .andR _ _ (v0W (.ax (.lt .zero (.var vr₁))) (by v0r) (by v0r))
      (.andR _ _ (v0W (.ax (.lt .zero (.var vr₂))) (by v0r) (by v0r))
        (.andR _ _ (v0W (v0ArithTrue (.le nc1TwoA (.add (.var vr₁) nc1TwoA)) rfl fun ρ L => by
          change decide (ρ nvA + ρ nvA ≤ ρ vr₁ + (ρ nvA + ρ nvA)) = true
          exact decide_eq_true (by omega)) (by v0r) (by v0r))
          (v0W (.ax (mem3D (nsIso slot) nc1TwoA nc1TwoA (.var vt) (.var vr₁) (.var vr₂))) (by v0r) (by v0r))))
  refine v0Cut1 cond (v0W hcond (by v0r) (by v0r)) ?_
  dsimp only [nc1IsoIHBody]
  exact v0W (v0_imp_elim_mem cond ((nc1Val (.var vt₁) (.var vr₁)).iff (nc1Val (.var vt₂) (.var vr₂)))
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) (by v0r) (by v0r)

/-- Soundness of subtree isomorphism: `nc1IsoCheck slot t t₁ r₁ t₂ r₂` yields `nc1Val t₁ r₁ ↔ nc1Val t₂ r₂`. -/
def v0_nc1_iso_iff (slot : Nat) (t t₁ r₁ t₂ r₂ : NumTerm)
    (ht14 : numTermHasVar 14 t = false) (ht15 : numTermHasVar 15 t = false) (ht19 : numTermHasVar 19 t = false)
    (ht1_14 : numTermHasVar 14 t₁ = false) (ht1_15 : numTermHasVar 15 t₁ = false) (ht1_19 : numTermHasVar 19 t₁ = false)
    (ht2_14 : numTermHasVar 14 t₂ = false) (ht2_15 : numTermHasVar 15 t₂ = false)
    (ht2_19 : numTermHasVar 19 t₂ = false) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode
      , .lt t₁ (.var nvM), .lt t₂ (.var nvM)
      , .lt .zero r₁, .lt r₁ nc1TwoA, .lt .zero r₂, .lt r₂ nc1TwoA
      , nc1IsoCheck slot t t₁ r₁ t₂ r₂ ]
      [(nc1Val t₁ r₁).iff (nc1Val t₂ r₂)] := by
  refine v0LetVar t 30 fun vt hvt => v0LetVar t₁ 30 fun vt₁ hvt1 =>
    v0LetVar r₁ 30 fun vr₁ hvr1 => v0LetVar t₂ 30 fun vt₂ hvt2 => v0LetVar r₂ 30 fun vr₂ hvr2 => ?_
  have htr : ∀ {a b : NumTerm} {va : Nat}, V0ExtProof [.eq (.var va) a, .lt a b] [.lt (.var va) b] :=
    fun {a b va} => v0Arith2 (.eq (.var va) a) (.lt a b) (.lt (.var va) b) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  have htr0 : ∀ {a : NumTerm} {va : Nat}, V0ExtProof [.eq (.var va) a, .lt .zero a] [.lt .zero (.var va)] :=
    fun {a va} => v0Arith2 (.eq (.var va) a) (.lt .zero a) (.lt .zero (.var va)) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2
  let eqC : List SigmaB0Form :=
    [.eq (.var vr₂) r₂, .eq (.var vt₂) t₂, .eq (.var vr₁) r₁, .eq (.var vt₁) t₁, .eq (.var vt) t]
  have hC : ∀ φ ∈ eqC, φ.isArithAtom = true := fun φ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ; · rfl
    rcases List.mem_cons.mp hφ with rfl | hφ; · rfl
    rcases List.mem_cons.mp hφ with rfl | hφ; · rfl
    rcases List.mem_cons.mp hφ with rfl | hφ; · rfl
    rcases List.mem_singleton.mp hφ with rfl; rfl
  have hvt30 : 30 < vt := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvt
  have hvt1_30 : 30 < vt₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvt1
  have hvr1_30 : 30 < vr₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvr1
  have hvt2_30 : 30 < vt₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvt2
  have hvr2_30 : 30 < vr₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hvr2
  have hv_lt : ∀ {v x : Nat}, 30 < v → x < 30 → numTermHasVar x (.var v) = false :=
    fun {v x} hv hx => by dsimp only [numTermHasVar]; exact decide_eq_false (by omega)
  have hshIso := sameShape_nc1IsoCheck_left (C := eqC) (s₁ := NumTerm.var) (s₂ := NumTerm.var) slot
    (hv_lt hvt30 (by decide)) ht14 (hv_lt hvt30 (by decide)) ht15 (hv_lt hvt30 (by decide)) ht19
    (hv_lt hvt1_30 (by decide)) ht1_14 (hv_lt hvt1_30 (by decide)) ht1_15 (hv_lt hvt1_30 (by decide)) ht1_19
    (hv_lt hvt2_30 (by decide)) ht2_14 (hv_lt hvt2_30 (by decide)) ht2_15 (hv_lt hvt2_30 (by decide)) ht2_19
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
    (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))
    (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self))
  have hisoCong := (v0ShapeEqCond eqC hC
    (nc1IsoCheck slot (.var vt) (.var vt₁) (.var vr₁) (.var vt₂) (.var vr₂))
    (nc1IsoCheck slot t t₁ r₁ t₂ r₂) hshIso).2
  refine v0Cut1 (.lt (.var vt₁) (.var nvM)) (v0W (htr (a := t₁) (b := .var nvM) (va := vt₁)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vt₂) (.var nvM)) (v0W (htr (a := t₂) (b := .var nvM) (va := vt₂)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (.var vr₁)) (v0W (htr0 (a := r₁) (va := vr₁)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vr₁) nc1TwoA) (v0W (htr (a := r₁) (b := nc1TwoA) (va := vr₁)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (.var vr₂)) (v0W (htr0 (a := r₂) (va := vr₂)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vr₂) nc1TwoA) (v0W (htr (a := r₂) (b := nc1TwoA) (va := vr₂)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1IsoCheck slot (.var vt) (.var vt₁) (.var vr₁) (.var vt₂) (.var vr₂))
    (v0W hisoCong (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt₁) (.var vr₁)).iff (nc1Val (.var vt₂) (.var vr₂)))
    (v0W (v0_nc1_iso_iff_vars slot vt vt₁ vr₁ vt₂ vr₂
      hvt30 hvt1_30 hvr1_30 hvt2_30 hvr2_30) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt₁) (.var vr₁)).iff (nc1Val t₁ r₁))
    (v0W (v0_nc1Val_iff_eqCong (.var vt₁) (.var vr₁) t₁ r₁) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt₂) (.var vr₂)).iff (nc1Val t₂ r₂))
    (v0W (v0_nc1Val_iff_eqCong (.var vt₂) (.var vr₂) t₂ r₂) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t₁ r₁, nc1Val t₂ r₂,
    nc1Val (.var vt₁) (.var vr₁), nc1Val (.var vt₂) (.var vr₂)]) 4
    [.iff (.atom 2) (.atom 3), .iff (.atom 2) (.atom 0), .iff (.atom 3) (.atom 1)]
    [.iff (.atom 0) (.atom 1)] (by decide)) (by v0r) (by v0r)

end PNP.VNC1FregeReflection
