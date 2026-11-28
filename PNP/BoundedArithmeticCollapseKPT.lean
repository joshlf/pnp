/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithmeticCollapseWitnessing
import PNP.CoNPQuestionsAndKPT

/-!
# Krajíček–Pudlák–Takeuti (`1991`) Witnessing for `S¹₂(Π₁ᵇ)` (`PNP.BoundedArithmeticCollapseKPT`)

This module formalizes the Krajíček–Pudlák–Takeuti (1991) finite-round Student–Teacher witnessing
theorem for the bounded universal / prenex `Σ₂ᵇ` extension `S¹₂(Π₁ᵇ)` of Buss's theory `S¹₂`:

1. **`S12KPTProof` Sequent Calculus & Embedding into `S²₂`:**
   - Defines `IsKPTForm` (`Σ₁ᵇ`, bounded universal `∀z ≤ u, φ` with `φ ∈ Σ₀ᵇ`, and prenex `Σ₂ᵇ`
     formulas `∃y ≤ t, ∀z ≤ u, φ` with `φ ∈ Σ₀ᵇ`) and the sequent calculus `S12KPTProof`,
     extending `S12Proof` (`BASIC`, `PV₁`, `Σ₁ᵇ`-cut, and `Σ₁ᵇ`-PIND) with `ArithBasicAx`,
     `Σ₁ᵇ`-cuts over `IsKPTForm` succedents, bounded universal right introduction (`allBR`), and
     prenex `Σ₂ᵇ` existential right introduction (`exBR`).
   - Proves `s12kpt_to_s22 : S12KPTProof Γ Δ → S22Proof Γ Δ`.
2. **Adaptive `PV₁` Student Trees (`KPTTree`) & `s12_kpt_witnessing`:**
   - Defines finite-depth adaptive `PV₁` Student strategy trees `KPTTree` and winning semantics
     `KPTWin` against arbitrary `coNP` counterexample Teachers, and proves **`s12_kpt_witnessing`**:
     every `S12KPTProof Γ Δ` constructively extracts a winning `KPTTree` of static depth `O(1)`.
3. **Operational `BinaryMachine` Student Compilation, Herbrand Disjunction, & `kptStudent` Bridge:**
   - Compiles any `KPTTree` into a single `PV₁` Student transition `kptTreeStepPV1` and a physical
     clocked `BinaryMachine` polynomial-time transducer (`BMPolyTimeFn`), proving
     **`s12_kpt_student_witnessing`** (halting in `< K = O(1)` rounds against any adaptive Teacher
     and producing a genuine `Σ₂ᵇ` witness against any honest `coNP` counterexample oracle) and
     **`kpt_herbrand_disjunction`**.
   - Bridges non-adaptive `K`-tuples of `PV₁` candidate functions directly to
     `CoNPQuestionsAndKPT.kptStudent` (`kpt_static_candidates_to_kptStudent`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithmeticCollapseKPT

open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BussS12Witnessing
open PNP.PV1BoundedArithmetic
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.CoNPQuestionsAndKPT

/-! ## Section 3: `S¹₂` Bounded Universal Fragment, KPT Student–Teacher Witnessing, & Criterion 2 -/

/-- Formulas admissible in the succedent of `S12KPTProof`: any `Σ₁ᵇ` formula, any bounded
universal `∀z ≤ u, φ` with `φ ∈ Σ₀ᵇ`, or any prenex `Σ₂ᵇ` formula `∃y ≤ t, ∀z ≤ u, φ`
with `φ ∈ Σ₀ᵇ`. -/
def IsKPTForm : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .allB _ φ => IsSigma0b φ
  | _, .exB _ (.allB _ φ) => IsSigma0b φ
  | _, ψ => IsSigma1b ψ

/-- Every formula in `Δ` belongs to `IsKPTForm`. -/
def AllKPTForm {ctx : Nat} (Δ : List (BussForm ctx)) : Prop :=
  ∀ φ ∈ Δ, IsKPTForm φ = true

/-- Every `Σ₁ᵇ` formula belongs to `IsKPTForm`. -/
theorem isKPTForm_of_isSigma1b {ctx : Nat} {φ : BussForm ctx} (h : IsSigma1b φ = true) :
    IsKPTForm φ = true := by
  cases φ with
  | allB _ _ => simp [IsSigma1b] at h
  | exB _ ψ =>
      cases ψ with
      | allB _ _ => simp [IsSigma1b] at h
      | _ => exact h
  | _ => exact h

/-- Every `IsKPTForm` formula belongs to Buss's `Σ₂ᵇ` class (`IsSigma2b`). -/
theorem isSigma2b_of_isKPTForm {ctx : Nat} {φ : BussForm ctx} (h : IsKPTForm φ = true) :
    IsSigma2b φ = true := by
  cases φ with
  | allB _ ψ => exact isPi1b_of_isSigma0b h
  | exB _ ψ =>
      cases ψ with
      | allB _ χ => exact isPi1b_of_isSigma0b h
      | _ => exact isSigma2b_of_isSigma1b h
  | _ => exact isSigma2b_of_isSigma1b h

/-- `IsKPTForm` is invariant under variable renaming. -/
@[simp] theorem isKPTForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : BussForm c₁) :
    IsKPTForm (φ.rename r) = IsKPTForm φ := by
  cases φ with
  | allB _ ψ => simp only [BussForm.rename, IsKPTForm, isSigma0b_rename]
  | exB _ ψ =>
      cases ψ with
      | allB _ χ => simp only [BussForm.rename, IsKPTForm, isSigma0b_rename]
      | _ => simp only [BussForm.rename, IsKPTForm, IsSigma1b, isSigma0b_rename, isSigma1b_rename]
  | _ => simp only [BussForm.rename, IsKPTForm, IsSigma1b, isSigma0b_rename, isSigma1b_rename]

/-- `IsKPTForm` is invariant under term substitution. -/
@[simp] theorem isKPTForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (φ : BussForm c₁) :
    IsKPTForm (φ.subst σ) = IsKPTForm φ := by
  cases φ with
  | allB _ ψ => simp only [BussForm.subst, IsKPTForm, isSigma0b_subst]
  | exB _ ψ =>
      cases ψ with
      | allB _ χ => simp only [BussForm.subst, IsKPTForm, isSigma0b_subst]
      | _ => simp only [BussForm.subst, IsKPTForm, IsSigma1b, isSigma0b_subst, isSigma1b_subst]
  | _ => simp only [BussForm.subst, IsKPTForm, IsSigma1b, isSigma0b_subst, isSigma1b_subst]

private theorem allKPTForm_nil {ctx : Nat} : AllKPTForm ([] : List (BussForm ctx)) :=
  fun _ h => nomatch h

private theorem allKPTForm_cons {ctx : Nat} {a : BussForm ctx} {Δ : List (BussForm ctx)}
    (ha : IsKPTForm a = true) (hΔ : AllKPTForm Δ) : AllKPTForm (a :: Δ) := by
  intro δ hδ
  rcases List.mem_cons.mp hδ with rfl | h
  · exact ha
  · exact hΔ δ h

private theorem allKPTForm_of_allSigma1b {ctx : Nat} {Δ : List (BussForm ctx)}
    (h : AllSigma1b Δ) : AllKPTForm Δ :=
  fun φ hφ => isKPTForm_of_isSigma1b (h φ hφ)

private theorem allSigma2b_of_allKPTForm {ctx : Nat} {Δ : List (BussForm ctx)}
    (h : AllKPTForm Δ) : AllSigma2b Δ :=
  fun φ hφ => isSigma2b_of_isKPTForm (h φ hφ)

private theorem allKPTForm_map_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    {Δ : List (BussForm c₁)} (h : AllKPTForm Δ) : AllKPTForm (Δ.map (·.rename r)) := by
  intro δ hδ
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hδ
  rw [isKPTForm_rename]; exact h φ hφ

/-- Outer-quantifier sequent calculus `S12KPTProof` extending classical Buss `S¹₂` (`S12Proof`,
including `BASIC`, `PV₁` equations, `Σ₁ᵇ-cut`, and `Σ₁ᵇ-PIND`) with `ArithBasicAx`, `Σ₁ᵇ`-cuts
over `∀Σ₂ᵇ`/`∀Π₁ᵇ` succedents, bounded universal right introduction (`allBR`), and `Σ₂ᵇ`
existential right introduction (`exBR`). Because induction remains confined inside `ofS12`
(`Σ₁ᵇ-PIND` with `Σ₁ᵇ` side formulas), every `S12KPTProof` extracts an `O(1)`-round adaptive
`PV₁` Student–Teacher protocol (`s12_kpt_witnessing`). -/
inductive S12KPTProof : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ofS12 {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      AllSigma1b Γ → AllSigma1b Δ → S12Proof Γ Δ → S12KPTProof Γ Δ
  | arithAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      ArithBasicAx ctx φ → φ ∈ Δ → S12KPTProof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigma1b Γ₁ → AllKPTForm Δ₁ →
      S12KPTProof Γ₁ Δ₁ → S12KPTProof Γ₂ Δ₂
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigma1b A = true →
      S12KPTProof Γ (A :: Δ) → S12KPTProof (A :: Γ) Δ → S12KPTProof Γ Δ
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1b φ = true → IsSigma1b ψ = true →
      S12KPTProof (φ :: Γ) Δ → S12KPTProof (ψ :: Γ) Δ → S12KPTProof (.disj φ ψ :: Γ) Δ
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12KPTProof (φ :: ψ :: Γ) Δ → S12KPTProof (.conj φ ψ :: Γ) Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12KPTProof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12KPTProof (.exB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigma0b φ = true → AllKPTForm Δ →
      S12KPTProof (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12KPTProof Γ (.allB t φ :: Δ)
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {u : PV1Term false (ctx + 1)} {φ : BussForm (ctx + 2)} (v : PV1Term false ctx) :
      IsSigma0b φ = true → AllKPTForm Δ →
      S12KPTProof Γ (.le v t :: Δ) →
      S12KPTProof Γ ((BussForm.allB u φ).subst (substOne v) :: Δ) →
      S12KPTProof Γ (.exB t (.allB u φ) :: Δ)

/-- Every `S12KPTProof` embeds directly into `S22Proof` (`S¹₂(Π₁ᵇ) ⊆ S²₂`). -/
theorem s12kpt_to_s22 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S12KPTProof Γ Δ) :
    S22Proof Γ Δ := by
  induction π with
  | ofS12 _ _ h => exact s12_to_s22 h
  | arithAx h mem => exact S22Proof.arithAx h mem
  | weaken hG hD _ hK _ ih => exact S22Proof.weaken hG hD (allSigma2b_of_allKPTForm hK) ih
  | cut A hA _ _ ih1 ih2 => exact S22Proof.cut A (isSigma2b_of_isSigma1b hA) ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 =>
      exact S22Proof.disjL (isSigma2b_of_isSigma1b h1) (isSigma2b_of_isSigma1b h2) ih1 ih2
  | conjL _ ih => exact S22Proof.conjL ih
  | exBL _ ih => exact S22Proof.exBL ih
  | allBR h0 hK _ ih =>
      exact S22Proof.allBR (isPi1b_of_isSigma0b h0) (allSigma2b_of_allKPTForm hK) ih
  | exBR v _ hK _ _ ih1 ih2 =>
      exact S22Proof.exBR v (allSigma2b_of_allKPTForm hK) ih1 ih2

/-- Finite-depth adaptive `PV₁` Student strategy tree extracted from an `S12KPTProof`:
- `leaf f`: produces a `Σ₁ᵇ` witness for `Δ` in `0` oracle rounds.
- `branch c t₁ t₂`: branches on a `PV₁` test (`0` oracle rounds).
- `mapW u sub`: transforms the `Γ`-witness via a `PV₁` function (`0` oracle rounds).
- `shiftCtx xFn wFn sub`: unpacks a `PV₁`-computed witness into a new variable (`0` rounds).
- `query slot cand next`: proposes `PV₁` candidate `cand` for `Δ[slot]` and hands any `coNP`
  counterexample `z` as `.var 0` to `next` (`1` Teacher round). -/
inductive KPTTree : Nat → Type
  | leaf (ctx : Nat) (f : PV1Func false (ctx + 1)) : KPTTree ctx
  | branch (ctx : Nat) (test : PV1Func false (ctx + 1)) (tTrue tFalse : KPTTree ctx) : KPTTree ctx
  | mapW (ctx : Nat) (upd : PV1Func false (ctx + 1)) (sub : KPTTree ctx) : KPTTree ctx
  | shiftCtx (ctx : Nat) (xFn : PV1Func false (ctx + 1)) (wFn : PV1Func false (ctx + 1))
      (sub : KPTTree (ctx + 1)) : KPTTree ctx
  | query (ctx : Nat) (slot : Nat) (cand : PV1Func false (ctx + 1))
      (next : KPTTree (ctx + 1)) : KPTTree ctx

/-- Maximum number of interactive `coNP` Teacher query rounds along any root-to-leaf path of a
`KPTTree` (a static constant independent of the input value `x`). -/
def KPTTree.depth : ∀ {ctx : Nat}, KPTTree ctx → Nat
  | _, .leaf _ _ => 0
  | _, .branch _ _ t₁ t₂ => Nat.max t₁.depth t₂.depth
  | _, .mapW _ _ sub => sub.depth
  | _, .shiftCtx _ _ _ sub => sub.depth
  | _, .query _ _ _ next => next.depth + 1

private def renameWFunc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (f : PV1Func false (c₁ + 1)) : PV1Func false (c₂ + 1) :=
  .comp f (Fin.cases (.proj 0) (fun i => .proj (r i).succ))

private theorem evalPV1Pure_renameWFunc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (f : PV1Func false (c₁ + 1)) (ρ : Fin c₂ → Nat) (w : Nat) :
    evalPV1Pure (renameWFunc r f) (consEnv w ρ) =
      evalPV1Pure f (consEnv w (fun i => ρ (r i))) := by
  simp only [renameWFunc, evalPV1Pure_comp]; congr 1
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private def composeWithW {ctx : Nat} (f g : PV1Func false (ctx + 1)) : PV1Func false (ctx + 1) :=
  .comp f (Fin.cases g (fun i => .proj i.succ))

private theorem evalPV1Pure_composeWithW {ctx : Nat} (f g : PV1Func false (ctx + 1))
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalPV1Pure (composeWithW f g) (consEnv w ρ) =
      evalPV1Pure f (consEnv (evalPV1Pure g (consEnv w ρ)) ρ) := by
  simp only [composeWithW, evalPV1Pure_comp]; congr 1
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- Renames all environment variables inside a `KPTTree`, preserving its query depth. -/
def KPTTree.renameCtx : ∀ {c₁ c₂ : Nat}, (Fin c₁ → Fin c₂) → KPTTree c₁ → KPTTree c₂
  | _, c₂, r, .leaf _ f => .leaf c₂ (renameWFunc r f)
  | _, c₂, r, .branch _ c t₁ t₂ =>
      .branch c₂ (renameWFunc r c) (t₁.renameCtx r) (t₂.renameCtx r)
  | _, c₂, r, .mapW _ u sub => .mapW c₂ (renameWFunc r u) (sub.renameCtx r)
  | _, c₂, r, .shiftCtx _ xFn wFn sub =>
      .shiftCtx c₂ (renameWFunc r xFn) (renameWFunc r wFn) (sub.renameCtx (liftRen r))
  | _, c₂, r, .query _ s cand next =>
      .query c₂ s (renameWFunc r cand) (next.renameCtx (liftRen r))

/-- `KPTTree.renameCtx` preserves query depth identically. -/
@[simp] theorem KPTTree.depth_renameCtx {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (t : KPTTree c₁) :
    (t.renameCtx r).depth = t.depth := by
  induction t generalizing c₂ with
  | leaf _ _ => rfl
  | branch _ _ _ _ ih1 ih2 => simp only [renameCtx, depth, ih1, ih2]
  | mapW _ _ _ ih => exact ih r
  | shiftCtx _ _ _ _ ih => exact ih (liftRen r)
  | query _ _ _ _ ih => simp only [renameCtx, depth, ih]

/-- Winning semantics `KPTWin t ρ w Δ` of an adaptive Student tree `t` against any `coNP`
counterexample Teacher on succedent `Δ` at environment `ρ` and `Γ`-witness `w`. -/
def KPTWin : ∀ {ctx : Nat}, KPTTree ctx → (Fin ctx → Nat) → Nat → List (BussForm ctx) → Prop
  | _, .leaf _ f, ρ, w, Δ => witnessAny ρ (evalPV1Pure f (consEnv w ρ)) Δ = true
  | _, .branch _ c t₁ t₂, ρ, w, Δ =>
      if evalPV1Pure c (consEnv w ρ) ≠ 0 then KPTWin t₁ ρ w Δ else KPTWin t₂ ρ w Δ
  | _, .mapW _ u sub, ρ, w, Δ => KPTWin sub ρ (evalPV1Pure u (consEnv w ρ)) Δ
  | _, .shiftCtx _ xFn wFn sub, ρ, w, Δ =>
      KPTWin sub (consEnv (evalPV1Pure xFn (consEnv w ρ)) ρ)
        (evalPV1Pure wFn (consEnv w ρ)) (Δ.map (·.rename Fin.succ))
  | _, .query _ slot cand next, ρ, w, Δ =>
      match Δ[slot]? with
      | some (.allB bd body) =>
          ∀ z : Nat, z ≤ evalTermPure ρ bd →
            Sat (consEnv z ρ) body ∨
              KPTWin next (consEnv z ρ) w (Δ.map (·.rename Fin.succ))
      | some (.exB t (.allB u body)) =>
          let y := evalPV1Pure cand (consEnv w ρ)
          y ≤ evalTermPure ρ t ∧
            ∀ z : Nat, z ≤ evalTermPure (consEnv y ρ) u →
              Sat (consEnv z (consEnv y ρ)) body ∨
                KPTWin next (consEnv z ρ) w (Δ.map (·.rename Fin.succ))
      | _ => False

private theorem consEnv_liftRen_eq {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (ρ : Fin c₂ → Nat) (a : Nat) :
    (fun i : Fin (c₁ + 1) => consEnv a ρ (liftRen r i)) =
      consEnv a (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ _ => rfl

/-- Composing two variable renamings on a `PV1Term` equals renaming by their composition. -/
theorem pv1Term_rename_comp {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (t : PV1Term b c₁) :
    (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i)) := by
  induction t with
  | var i => rfl
  | app f args ih =>
      simp only [PV1Term.rename, PV1Term.app.injEq, heq_eq_eq, true_and]
      funext i; exact ih i

private theorem liftRen_comp {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    (fun i => liftRen r₂ (liftRen r₁ i)) = liftRen (fun i => r₂ (r₁ i)) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Composing two variable renamings on a `BussForm` equals renaming by their composition. -/
theorem bussForm_rename_comp {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (φ : BussForm c₁) :
    (φ.rename r₁).rename r₂ = φ.rename (fun i => r₂ (r₁ i)) := by
  induction φ generalizing c₂ c₃ with
  | bot => rfl
  | top => rfl
  | eq a b => simp only [BussForm.rename, pv1Term_rename_comp]
  | le a b => simp only [BussForm.rename, pv1Term_rename_comp]
  | neg a iha => simp only [BussForm.rename, iha]
  | conj a b iha ihb => simp only [BussForm.rename, iha, ihb]
  | disj a b iha ihb => simp only [BussForm.rename, iha, ihb]
  | impl a b iha ihb => simp only [BussForm.rename, iha, ihb]
  | exSharp bd body ih =>
      simp only [BussForm.rename, pv1Term_rename_comp, ih, liftRen_comp]
  | allSharp bd body ih =>
      simp only [BussForm.rename, pv1Term_rename_comp, ih, liftRen_comp]
  | exB bd body ih =>
      simp only [BussForm.rename, pv1Term_rename_comp, ih, liftRen_comp]
  | allB bd body ih =>
      simp only [BussForm.rename, pv1Term_rename_comp, ih, liftRen_comp]

private theorem list_map_rename_comp {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (Δ : List (BussForm c₁)) :
    (Δ.map (·.rename r₁)).map (·.rename r₂) = Δ.map (·.rename (fun i => r₂ (r₁ i))) := by
  rw [List.map_map]
  exact List.map_congr_left fun φ _ => bussForm_rename_comp r₁ r₂ φ

private theorem kptWin_renameCtx {c₁ : Nat} (t : KPTTree c₁) :
    ∀ {c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) (w : Nat) (Δ : List (BussForm c₁)),
      KPTWin t (fun i => ρ (r i)) w Δ →
      KPTWin (t.renameCtx r) ρ w (Δ.map (·.rename r)) := by
  induction t with
  | leaf _ f =>
      intro c₂ r ρ w Δ hw
      simp only [KPTTree.renameCtx, KPTWin, evalPV1Pure_renameWFunc, witnessAny_map_rename]
      exact hw
  | branch _ c t₁ t₂ ih1 ih2 =>
      intro c₂ r ρ w Δ hw
      simp only [KPTTree.renameCtx, KPTWin, evalPV1Pure_renameWFunc] at hw ⊢
      split_ifs at hw ⊢
      · exact ih1 r ρ w Δ hw
      · exact ih2 r ρ w Δ hw
  | mapW _ u sub ih =>
      intro c₂ r ρ w Δ hw
      simp only [KPTTree.renameCtx, KPTWin, evalPV1Pure_renameWFunc] at hw ⊢
      exact ih r ρ _ Δ hw
  | shiftCtx c₁' xFn wFn sub ih =>
      intro c₂ r ρ w Δ hw
      simp only [KPTTree.renameCtx, KPTWin, evalPV1Pure_renameWFunc] at hw ⊢
      rw [list_map_rename_comp]
      have hsub := ih (liftRen r) (consEnv (evalPV1Pure xFn (consEnv w fun i => ρ (r i))) ρ)
        (evalPV1Pure wFn (consEnv w fun i => ρ (r i))) (Δ.map (·.rename Fin.succ))
      rw [list_map_rename_comp] at hsub
      have hfn : (fun i : Fin c₁' => Fin.succ (r i)) = (fun i => liftRen r (Fin.succ i)) :=
        funext fun _ => rfl
      rw [hfn]; apply hsub
      simpa only [consEnv_liftRen_eq] using hw
  | query c₁' slot cand next ih =>
      intro c₂ r ρ w Δ hw
      simp only [KPTTree.renameCtx, KPTWin, evalPV1Pure_renameWFunc, List.getElem?_map] at hw ⊢
      cases hget : Δ[slot]? with
      | none => simp [hget] at hw
      | some δ =>
          rw [hget] at hw
          cases δ with
          | allB bd body =>
              simp only [Option.map_some, BussForm.rename]
              intro z hz
              simp only [evalTermPure, evalTerm_rename] at hz
              rcases hw z hz with hsat | hnext
              · exact Or.inl ((sat_rename (liftRen r) (consEnv z ρ) body).mpr
                  (by simpa only [consEnv_liftRen_eq] using hsat))
              · right
                rw [list_map_rename_comp]
                have hsub := ih (liftRen r) (consEnv z ρ) w (Δ.map (·.rename Fin.succ))
                  (by simpa only [consEnv_liftRen_eq] using hnext)
                rw [list_map_rename_comp] at hsub
                have hfn : (fun i : Fin c₁' => Fin.succ (r i)) =
                    (fun i => liftRen r (Fin.succ i)) := funext fun _ => rfl
                rw [hfn]; exact hsub
          | exB bd1 inner =>
              cases inner with
              | allB bd2 body =>
                  simp only [Option.map_some, BussForm.rename]
                  refine ⟨by simpa only [evalTermPure, evalTerm_rename] using hw.1, fun z hz => ?_⟩
                  have hz' : z ≤ evalTermPure (consEnv (evalPV1Pure cand (consEnv w fun i => ρ (r i)))
                      (fun i => ρ (r i))) bd2 := by
                    simpa only [evalTermPure, evalTerm_rename, consEnv_liftRen_eq] using hz
                  rcases hw.2 z hz' with hsat | hnext
                  · left
                    refine (sat_rename (liftRen (liftRen r))
                      (consEnv z (consEnv (evalPV1Pure cand (consEnv w fun i => ρ (r i))) ρ)) body).mpr ?_
                    simpa only [consEnv_liftRen_eq] using hsat
                  · right
                    rw [list_map_rename_comp]
                    have hsub := ih (liftRen r) (consEnv z ρ) w (Δ.map (·.rename Fin.succ))
                      (by simpa only [consEnv_liftRen_eq] using hnext)
                    rw [list_map_rename_comp] at hsub
                    have hfn : (fun i : Fin c₁' => Fin.succ (r i)) =
                        (fun i => liftRen r (Fin.succ i)) := funext fun _ => rfl
                    rw [hfn]; exact hsub
              | _ => simp at hw
          | _ => simp at hw

private theorem exists_extractMemPV1 {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx}
    (hmem : φ ∈ Γ) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessBool ρ (evalPV1Pure f (consEnv w ρ)) φ = true := by
  induction Γ with
  | nil => cases hmem
  | cons ψ rest ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · refine ⟨fstFn (.proj 0), fun ρ w hw => ?_⟩
        simp only [witnessAll, Bool.and_eq_true] at hw
        simpa only [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero] using hw.1
      · obtain ⟨f, hf⟩ := ih hrest
        refine ⟨composeWithW f (sndFn (.proj 0)), fun ρ w hw => ?_⟩
        simp only [witnessAll, Bool.and_eq_true] at hw
        rw [evalPV1Pure_composeWithW, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
        exact hf ρ (sndNat w) hw.2

private theorem exists_extractListPV1 {ctx : Nat} (Γ₁ Γ₂ : List (BussForm ctx))
    (hSub : ∀ γ ∈ Γ₁, γ ∈ Γ₂) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ₂ = true → witnessAll ρ (evalPV1Pure f (consEnv w ρ)) Γ₁ = true := by
  induction Γ₁ with
  | nil => exact ⟨.zero (ctx + 1), fun _ _ _ => rfl⟩
  | cons a rest ih =>
      obtain ⟨fa, hfa⟩ := exists_extractMemPV1 (hSub a List.mem_cons_self)
      obtain ⟨fr, hfr⟩ := ih (fun γ h => hSub γ (List.mem_cons_of_mem _ h))
      refine ⟨pairFn fa fr, fun ρ w hw => ?_⟩
      simp only [evalPV1Pure_pairFn, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hfa ρ w hw, hfr ρ w hw⟩

private theorem exists_injectMemPV1 {ctx : Nat} {Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (hmem : φ ∈ Δ) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (v : Nat),
      witnessBool ρ v φ = true → witnessAny ρ (evalPV1Pure f (consEnv v ρ)) Δ = true := by
  induction Δ with
  | nil => cases hmem
  | cons ψ rest ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · refine ⟨pairFn (.proj 0) (.zero (ctx + 1)), fun ρ v hv => ?_⟩
        simp only [evalPV1Pure_pairFn, evalPV1Pure_proj, consEnv_zero, witnessAny,
          fstNat_pairNat, hv, Bool.true_or]
      · obtain ⟨f, hf⟩ := ih hrest
        refine ⟨pairFn (.zero (ctx + 1)) f, fun ρ v hv => ?_⟩
        simp only [evalPV1Pure_pairFn, witnessAny, sndNat_pairNat, hf ρ v hv, Bool.or_true]

private theorem witnessBool_false_of_not_sigma1b_kpt {ctx : Nat} {φ : BussForm ctx}
    (hk : IsKPTForm φ = true) (hns : IsSigma1b φ = false) (ρ : Fin ctx → Nat) (v : Nat) :
    witnessBool ρ v φ = false := by
  cases φ with
  | allB _ _ => rfl
  | exB _ ψ =>
      cases ψ with
      | allB _ _ => simp only [witnessBool, Bool.and_false]
      | _ => simp [IsKPTForm] at hk; rw [hns] at hk; cases hk
  | _ => simp [IsKPTForm] at hk; rw [hns] at hk; cases hk

private theorem exists_weakenAnyPV1 {ctx : Nat} (Δ₁ Δ₂ : List (BussForm ctx))
    (hk : AllKPTForm Δ₁) (hSub : ∀ δ ∈ Δ₁, δ ∈ Δ₂) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (v : Nat),
      witnessAny ρ v Δ₁ = true → witnessAny ρ (evalPV1Pure f (consEnv v ρ)) Δ₂ = true := by
  induction Δ₁ with
  | nil => exact ⟨.zero (ctx + 1), fun _ _ h => by simp [witnessAny] at h⟩
  | cons a rest ih =>
      obtain ⟨fr, hfr⟩ := ih (fun δ h => hk δ (List.mem_cons_of_mem _ h))
        (fun δ h => hSub δ (List.mem_cons_of_mem _ h))
      cases hs : IsSigma1b a with
      | false =>
          refine ⟨composeWithW fr (sndFn (.proj 0)), fun ρ v hv => ?_⟩
          simp only [witnessAny, Bool.or_eq_true] at hv
          rw [witnessBool_false_of_not_sigma1b_kpt (hk a List.mem_cons_self) hs] at hv
          rw [evalPV1Pure_composeWithW, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          exact hfr ρ (sndNat v) (hv.resolve_left (by decide))
      | true =>
          obtain ⟨fa, hfa⟩ := exists_injectMemPV1 (hSub a List.mem_cons_self)
          let chk : PV1Func false (ctx + 1) := composeWithW (witnessCheckFunc a) (fstFn (.proj 0))
          refine ⟨iteFn chk (composeWithW fa (fstFn (.proj 0)))
            (composeWithW fr (sndFn (.proj 0))), fun ρ v hv => ?_⟩
          simp only [witnessAny, Bool.or_eq_true] at hv
          rw [evalPV1Pure_iteFn]
          have hchk : evalPV1Pure chk (consEnv v ρ) = if witnessBool ρ (fstNat v) a then 1 else 0 := by
            dsimp only [chk]; rw [evalPV1Pure_composeWithW, evalPV1Pure_fstFn, evalPV1Pure_proj,
              consEnv_zero]
            exact evalPV1Pure_witnessCheckFunc a hs ρ (fstNat v)
          rw [hchk]
          cases hb : witnessBool ρ (fstNat v) a with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_composeWithW, evalPV1Pure_fstFn,
                evalPV1Pure_proj, consEnv_zero]
              exact hfa ρ (fstNat v) hb
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false, evalPV1Pure_composeWithW,
                evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
              exact hfr ρ (sndNat v) (hv.resolve_left (by simp [hb]))

private theorem exists_idxMap_of_subset {α : Type*} : ∀ (l₁ l₂ : List α),
    (∀ x ∈ l₁, x ∈ l₂) → ∃ idxMap : Nat → Nat, ∀ s x, l₁[s]? = some x → l₂[idxMap s]? = some x
  | [], _, _ => ⟨fun _ => 0, fun _ _ h => by simp at h⟩
  | a :: rest, l₂, hSub => by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hSub a List.mem_cons_self)
      obtain ⟨fRest, hfRest⟩ := exists_idxMap_of_subset rest l₂
        (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
      refine ⟨fun s => match s with | 0 => j | s' + 1 => fRest s', fun s x hs => ?_⟩
      cases s with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
          subst hs; rw [List.getElem?_eq_getElem hj, hget]
      | succ s' =>
          simp only [List.getElem?_cons_succ] at hs
          exact hfRest s' x hs

private theorem kptTree_weakenDelta {ctx : Nat} (t : KPTTree ctx) :
    ∀ (Δ₁ Δ₂ : List (BussForm ctx)),
      AllKPTForm Δ₁ → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      ∃ t' : KPTTree ctx, t'.depth ≤ t.depth ∧
        ∀ (ρ : Fin ctx → Nat) (w : Nat), KPTWin t ρ w Δ₁ → KPTWin t' ρ w Δ₂ := by
  induction t with
  | leaf ctx f =>
      intro Δ₁ Δ₂ hk hSub
      obtain ⟨fw, hfw⟩ := exists_weakenAnyPV1 Δ₁ Δ₂ hk hSub
      refine ⟨.leaf ctx (composeWithW fw f), Nat.le_refl 0, fun ρ w hw => ?_⟩
      simp only [KPTWin, evalPV1Pure_composeWithW] at hw ⊢
      exact hfw ρ _ hw
  | branch ctx c t₁ t₂ ih1 ih2 =>
      intro Δ₁ Δ₂ hk hSub
      obtain ⟨t₁', hd1, hw1⟩ := ih1 Δ₁ Δ₂ hk hSub
      obtain ⟨t₂', hd2, hw2⟩ := ih2 Δ₁ Δ₂ hk hSub
      refine ⟨.branch ctx c t₁' t₂', Nat.max_le.mpr ⟨le_trans hd1 (Nat.le_max_left _ _),
        le_trans hd2 (Nat.le_max_right _ _)⟩, fun ρ w hw => ?_⟩
      simp only [KPTWin] at hw ⊢
      split_ifs at hw ⊢
      · exact hw1 ρ w hw
      · exact hw2 ρ w hw
  | mapW ctx u sub ih =>
      intro Δ₁ Δ₂ hk hSub
      obtain ⟨sub', hd, hw⟩ := ih Δ₁ Δ₂ hk hSub
      exact ⟨.mapW ctx u sub', hd, fun ρ w h => hw ρ _ h⟩
  | shiftCtx ctx xFn wFn sub ih =>
      intro Δ₁ Δ₂ hk hSub
      obtain ⟨sub', hd, hw⟩ := ih (Δ₁.map (·.rename Fin.succ)) (Δ₂.map (·.rename Fin.succ))
        (allKPTForm_map_rename Fin.succ hk)
        (fun δ hδ => by
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hδ
          exact List.mem_map.mpr ⟨φ, hSub φ hφ, rfl⟩)
      exact ⟨.shiftCtx ctx xFn wFn sub', hd, fun ρ w h => hw _ _ h⟩
  | query ctx slot cand next ih =>
      intro Δ₁ Δ₂ hk hSub
      obtain ⟨idxMap, hIdx⟩ := exists_idxMap_of_subset Δ₁ Δ₂ hSub
      obtain ⟨next', hd, hw⟩ := ih (Δ₁.map (·.rename Fin.succ)) (Δ₂.map (·.rename Fin.succ))
        (allKPTForm_map_rename Fin.succ hk)
        (fun δ hδ => by
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hδ
          exact List.mem_map.mpr ⟨φ, hSub φ hφ, rfl⟩)
      refine ⟨.query ctx (idxMap slot) cand next', Nat.succ_le_succ hd, fun ρ w h => ?_⟩
      simp only [KPTWin] at h ⊢
      cases hget : Δ₁[slot]? with
      | none => simp [hget] at h
      | some δ =>
          rw [hget] at h
          rw [hIdx slot δ hget]
          cases δ with
          | allB bd body =>
              intro z hz
              rcases h z hz with hsat | hnext
              · exact Or.inl hsat
              · exact Or.inr (hw (consEnv z ρ) w hnext)
          | exB bd1 inner =>
              cases inner with
              | allB bd2 body =>
                  refine ⟨h.1, fun z hz => ?_⟩
                  rcases h.2 z hz with hsat | hnext
                  · exact Or.inl hsat
                  · exact Or.inr (hw (consEnv z ρ) w hnext)
              | _ => simp at h
          | _ => simp at h

private theorem kptTree_stripHead {ctx : Nat} (t : KPTTree ctx) :
    ∀ (φ : BussForm ctx) (Δ : List (BussForm ctx)),
      IsSigma0b φ = true →
      ∃ t' : KPTTree ctx, t'.depth ≤ t.depth ∧
        ∀ (ρ : Fin ctx → Nat) (w : Nat),
          ¬ Sat ρ φ → KPTWin t ρ w (φ :: Δ) → KPTWin t' ρ w Δ := by
  induction t with
  | leaf ctx f =>
      intro φ Δ h0
      refine ⟨.leaf ctx (sndFn f), Nat.le_refl 0, fun ρ w hns hw => ?_⟩
      simp only [KPTWin, witnessAny, Bool.or_eq_true, evalPV1Pure_sndFn] at hw ⊢
      refine hw.resolve_left fun hwb => hns ?_
      exact witnessBool_implies_sat ρ (fstNat (evalPV1Pure f (consEnv w ρ)))
        (isSigma1b_of_isSigma0b h0) hwb
  | branch ctx c t₁ t₂ ih1 ih2 =>
      intro φ Δ h0
      obtain ⟨t₁', hd1, hw1⟩ := ih1 φ Δ h0
      obtain ⟨t₂', hd2, hw2⟩ := ih2 φ Δ h0
      refine ⟨.branch ctx c t₁' t₂', Nat.max_le.mpr ⟨le_trans hd1 (Nat.le_max_left _ _),
        le_trans hd2 (Nat.le_max_right _ _)⟩, fun ρ w hns hw => ?_⟩
      simp only [KPTWin] at hw ⊢
      split_ifs at hw ⊢
      · exact hw1 ρ w hns hw
      · exact hw2 ρ w hns hw
  | mapW ctx u sub ih =>
      intro φ Δ h0
      obtain ⟨sub', hd, hw⟩ := ih φ Δ h0
      exact ⟨.mapW ctx u sub', hd, fun ρ w hns h => hw ρ _ hns h⟩
  | shiftCtx ctx xFn wFn sub ih =>
      intro φ Δ h0
      obtain ⟨sub', hd, hw⟩ := ih (φ.rename Fin.succ) (Δ.map (·.rename Fin.succ))
        (by rw [isSigma0b_rename]; exact h0)
      refine ⟨.shiftCtx ctx xFn wFn sub', hd, fun ρ w hns h => ?_⟩
      apply hw _ _ (fun hsat => hns ((sat_rename Fin.succ _ φ).mp hsat))
      simpa only [KPTWin, List.map_cons] using h
  | query ctx slot cand next ih =>
      intro φ Δ h0
      obtain ⟨next', hd, hw⟩ := ih (φ.rename Fin.succ) (Δ.map (·.rename Fin.succ))
        (by rw [isSigma0b_rename]; exact h0)
      cases slot with
      | zero =>
          refine ⟨.leaf ctx (.zero (ctx + 1)), Nat.zero_le _, fun ρ w _ h => ?_⟩
          simp only [KPTWin, List.getElem?_cons_zero] at h
          cases φ <;> simp [IsSigma0b] at h0 h
      | succ s =>
          refine ⟨.query ctx s cand next', Nat.succ_le_succ hd, fun ρ w hns h => ?_⟩
          simp only [KPTWin, List.getElem?_cons_succ] at h ⊢
          cases hget : Δ[s]? with
          | none => simp [hget] at h
          | some δ =>
              rw [hget] at h
              cases δ with
              | allB bd body =>
                  intro z hz
                  rcases h z hz with hsat | hnext
                  · exact Or.inl hsat
                  · exact Or.inr (hw (consEnv z ρ) w
                      (fun hs => hns ((sat_rename Fin.succ (consEnv z ρ) φ).mp hs))
                      (by simpa only [List.map_cons] using hnext))
              | exB bd1 inner =>
                  cases inner with
                  | allB bd2 body =>
                      refine ⟨h.1, fun z hz => ?_⟩
                      rcases h.2 z hz with hsat | hnext
                      · exact Or.inl hsat
                      · exact Or.inr (hw (consEnv z ρ) w
                          (fun hs => hns ((sat_rename Fin.succ (consEnv z ρ) φ).mp hs))
                          (by simpa only [List.map_cons] using hnext))
                  | _ => simp at h
              | _ => simp at h

/-- Renaming a `PV1Term` by the identity map leaves it unchanged. -/
theorem pv1Term_rename_id {b : Bool} {ctx : Nat} (t : PV1Term b ctx) :
    t.rename id = t := by
  induction t with
  | var i => rfl
  | app f args ih =>
      simp only [PV1Term.rename, PV1Term.app.injEq, heq_eq_eq, true_and]
      funext i; exact ih i

private theorem liftRen_id {ctx : Nat} : liftRen (id : Fin ctx → Fin ctx) = id := by
  funext i; cases i using Fin.cases <;> rfl

/-- Renaming a `BussForm` by the identity map leaves it unchanged. -/
theorem bussForm_rename_id {ctx : Nat} (φ : BussForm ctx) :
    φ.rename id = φ := by
  induction φ with
  | bot => rfl
  | top => rfl
  | eq a b => simp only [BussForm.rename, pv1Term_rename_id]
  | le a b => simp only [BussForm.rename, pv1Term_rename_id]
  | neg a iha => simp only [BussForm.rename, iha]
  | conj a b iha ihb => simp only [BussForm.rename, iha, ihb]
  | disj a b iha ihb => simp only [BussForm.rename, iha, ihb]
  | impl a b iha ihb => simp only [BussForm.rename, iha, ihb]
  | exSharp bd body ih => simp only [BussForm.rename, pv1Term_rename_id, liftRen_id, ih]
  | allSharp bd body ih => simp only [BussForm.rename, pv1Term_rename_id, liftRen_id, ih]
  | exB bd body ih => simp only [BussForm.rename, pv1Term_rename_id, liftRen_id, ih]
  | allB bd body ih => simp only [BussForm.rename, pv1Term_rename_id, liftRen_id, ih]

private theorem kptTree_cutAux {ctx : Nat} (t₁ : KPTTree ctx) :
    ∀ (A : BussForm ctx) (Γ Δ : List (BussForm ctx)) (t₂ : KPTTree ctx)
      (proj1 proj2 : PV1Func false (ctx + 1)),
      IsSigma1b A = true →
      (∀ (ρ : Fin ctx → Nat) (wA w2 : Nat),
        witnessBool ρ wA A = true → witnessAll ρ w2 Γ = true →
        KPTWin t₂ ρ (pairNat wA w2) Δ) →
      ∃ t : KPTTree ctx, t.depth ≤ t₁.depth + t₂.depth ∧
        ∀ (ρ : Fin ctx → Nat) (wAcc : Nat),
          witnessAll ρ (evalPV1Pure proj2 (consEnv wAcc ρ)) Γ = true →
          KPTWin t₁ ρ (evalPV1Pure proj1 (consEnv wAcc ρ)) (A :: Δ) →
          KPTWin t ρ wAcc Δ := by
  induction t₁ with
  | leaf ctx f =>
      intro A Γ Δ t₂ proj1 proj2 hA ht2
      let vFn : PV1Func false (ctx + 1) := composeWithW f proj1
      let chkA : PV1Func false (ctx + 1) := composeWithW (witnessCheckFunc A) (fstFn vFn)
      refine ⟨.branch ctx chkA (.mapW ctx (pairFn (fstFn vFn) proj2) t₂) (.leaf ctx (sndFn vFn)),
        by simp [KPTTree.depth], fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, witnessAny, Bool.or_eq_true] at hw1 ⊢
      have hchk : evalPV1Pure chkA (consEnv wAcc ρ) =
          if witnessBool ρ (fstNat (evalPV1Pure vFn (consEnv wAcc ρ))) A then 1 else 0 := by
        dsimp only [chkA]; rw [evalPV1Pure_composeWithW, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc A hA ρ _
      rw [hchk]
      cases hb : witnessBool ρ (fstNat (evalPV1Pure vFn (consEnv wAcc ρ))) A with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_fstFn]
          exact ht2 ρ _ _ hb hΓ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false, evalPV1Pure_sndFn]
          have hv : evalPV1Pure vFn (consEnv wAcc ρ) =
              evalPV1Pure f (consEnv (evalPV1Pure proj1 (consEnv wAcc ρ)) ρ) :=
            evalPV1Pure_composeWithW f proj1 ρ wAcc
          rw [hv] at hb ⊢
          exact hw1.resolve_left (by simp [hb])
  | branch ctx c a b iha ihb =>
      intro A Γ Δ t₂ proj1 proj2 hA ht2
      obtain ⟨ta, hda, hwa⟩ := iha A Γ Δ t₂ proj1 proj2 hA ht2
      obtain ⟨tb, hdb, hwb⟩ := ihb A Γ Δ t₂ proj1 proj2 hA ht2
      refine ⟨.branch ctx (composeWithW c proj1) ta tb, by
        simp only [KPTTree.depth, Nat.max_def]; split_ifs <;> omega, fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, evalPV1Pure_composeWithW] at hw1 ⊢
      split_ifs at hw1 ⊢
      · exact hwa ρ wAcc hΓ hw1
      · exact hwb ρ wAcc hΓ hw1
  | mapW ctx u sub ih =>
      intro A Γ Δ t₂ proj1 proj2 hA ht2
      obtain ⟨t', hd, hw⟩ := ih A Γ Δ t₂ (fstFn (.proj 0)) (sndFn (.proj 0)) hA ht2
      refine ⟨.mapW ctx (pairFn (composeWithW u proj1) proj2) t', hd, fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, evalPV1Pure_pairFn]
      apply hw ρ (pairNat (evalPV1Pure (composeWithW u proj1) (consEnv wAcc ρ))
        (evalPV1Pure proj2 (consEnv wAcc ρ)))
      · simpa only [evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, sndNat_pairNat] using hΓ
      · simpa only [KPTWin, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, fstNat_pairNat,
          evalPV1Pure_composeWithW] using hw1
  | shiftCtx ctx xFn wFn sub ih =>
      intro A Γ Δ t₂ proj1 proj2 hA ht2
      have ht2' : ∀ (ρ' : Fin (ctx + 1) → Nat) (wA w2 : Nat),
          witnessBool ρ' wA (A.rename Fin.succ) = true →
          witnessAll ρ' w2 (Γ.map (·.rename Fin.succ)) = true →
          KPTWin (t₂.renameCtx Fin.succ) ρ' (pairNat wA w2) (Δ.map (·.rename Fin.succ)) := by
        intro ρ' wA w2 hwb hw2
        rw [witnessBool_rename] at hwb
        rw [witnessAll_map_rename] at hw2
        exact kptWin_renameCtx t₂ Fin.succ ρ' (pairNat wA w2) Δ (ht2 _ wA w2 hwb hw2)
      obtain ⟨t', hd, hw⟩ := ih (A.rename Fin.succ) (Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) (t₂.renameCtx Fin.succ) (fstFn (.proj 0)) (sndFn (.proj 0))
        (by rw [isSigma1b_rename]; exact hA) ht2'
      refine ⟨.shiftCtx ctx (composeWithW xFn proj1) (pairFn (composeWithW wFn proj1) proj2) t',
        by simpa only [KPTTree.depth, KPTTree.depth_renameCtx] using hd, fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, evalPV1Pure_composeWithW, evalPV1Pure_pairFn] at hw1 ⊢
      apply hw (consEnv (evalPV1Pure xFn (consEnv (evalPV1Pure proj1 (consEnv wAcc ρ)) ρ)) ρ)
        (pairNat (evalPV1Pure wFn (consEnv (evalPV1Pure proj1 (consEnv wAcc ρ)) ρ))
          (evalPV1Pure proj2 (consEnv wAcc ρ)))
      · simpa only [evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, sndNat_pairNat,
          witnessAll_map_rename,
          show (fun i : Fin ctx => consEnv _ ρ i.succ) = ρ from funext fun _ => rfl] using hΓ
      · simpa only [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, fstNat_pairNat,
          List.map_cons] using hw1
  | query ctx slot cand next ih =>
      intro A Γ Δ t₂ proj1 proj2 hA ht2
      have ht2' : ∀ (ρ' : Fin (ctx + 1) → Nat) (wA w2 : Nat),
          witnessBool ρ' wA (A.rename Fin.succ) = true →
          witnessAll ρ' w2 (Γ.map (·.rename Fin.succ)) = true →
          KPTWin (t₂.renameCtx Fin.succ) ρ' (pairNat wA w2) (Δ.map (·.rename Fin.succ)) := by
        intro ρ' wA w2 hwb hw2
        rw [witnessBool_rename] at hwb
        rw [witnessAll_map_rename] at hw2
        exact kptWin_renameCtx t₂ Fin.succ ρ' (pairNat wA w2) Δ (ht2 _ wA w2 hwb hw2)
      obtain ⟨t', hd, hw⟩ := ih (A.rename Fin.succ) (Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) (t₂.renameCtx Fin.succ)
        (renameWFunc Fin.succ proj1) (renameWFunc Fin.succ proj2)
        (by rw [isSigma1b_rename]; exact hA) ht2'
      cases slot with
      | zero =>
          refine ⟨.leaf ctx (.zero (ctx + 1)), Nat.zero_le _, fun ρ wAcc _ hw1 => ?_⟩
          simp only [KPTWin, List.getElem?_cons_zero] at hw1
          cases A with
          | allB _ _ => simp [IsSigma1b] at hA
          | exB _ ψ =>
              cases ψ with
              | allB _ _ => simp [IsSigma1b] at hA
              | _ => exact False.elim hw1
          | _ => exact False.elim hw1
      | succ s =>
          refine ⟨.query ctx s (composeWithW cand proj1) t',
            by simp only [KPTTree.depth, KPTTree.depth_renameCtx] at hd ⊢; omega,
            fun ρ wAcc hΓ hw1 => ?_⟩
          simp only [KPTWin, List.getElem?_cons_succ, evalPV1Pure_composeWithW] at hw1 ⊢
          cases hget : Δ[s]? with
          | none => simp [hget] at hw1
          | some δ =>
              rw [hget] at hw1
              cases δ with
              | allB bd body =>
                  intro z hz
                  rcases hw1 z hz with hsat | hnext
                  · exact Or.inl hsat
                  · right
                    apply hw (consEnv z ρ) wAcc
                    · simpa only [evalPV1Pure_renameWFunc, witnessAll_map_rename,
                        show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from funext fun _ => rfl]
                        using hΓ
                    · simpa only [evalPV1Pure_renameWFunc, List.map_cons,
                        show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from funext fun _ => rfl]
                        using hnext
              | exB bd1 inner =>
                  cases inner with
                  | allB bd2 body =>
                      refine ⟨hw1.1, fun z hz => ?_⟩
                      rcases hw1.2 z hz with hsat | hnext
                      · exact Or.inl hsat
                      · right
                        apply hw (consEnv z ρ) wAcc
                        · simpa only [evalPV1Pure_renameWFunc, witnessAll_map_rename,
                            show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from
                              funext fun _ => rfl]
                            using hΓ
                        · simpa only [evalPV1Pure_renameWFunc, List.map_cons,
                            show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from
                              funext fun _ => rfl]
                            using hnext
                  | _ => simp at hw1
              | _ => simp at hw1

private theorem kptTree_attachCandZero {ctx : Nat} (t₂ : KPTTree ctx) :
    ∀ {c0 : Nat} (r : Fin c0 → Fin ctx)
      (t : PV1Term false c0) (u : PV1Term false (c0 + 1)) (φ : BussForm (c0 + 2))
      (v : PV1Term false c0) (Δ : List (BussForm c0)),
      ∃ t' : KPTTree ctx, t'.depth ≤ t₂.depth ∧
        ∀ (ρ : Fin ctx → Nat) (w : Nat),
          evalTermPure (fun i => ρ (r i)) v ≤ evalTermPure (fun i => ρ (r i)) t →
          KPTWin t₂ ρ w (((BussForm.allB u φ).subst (substOne v)).rename r :: Δ.map (·.rename r)) →
          KPTWin t' ρ w ((BussForm.exB t (.allB u φ)).rename r :: Δ.map (·.rename r)) := by
  induction t₂ with
  | leaf ctx f =>
      intro c0 r t u φ v Δ
      refine ⟨.leaf ctx f, Nat.le_refl 0, fun ρ w _ hw => ?_⟩
      simp only [KPTWin, witnessAny, BussForm.subst, BussForm.rename, witnessBool, Bool.and_false,
        Bool.false_or] at hw ⊢
      exact hw
  | branch ctx c a b iha ihb =>
      intro c0 r t u φ v Δ
      obtain ⟨ta, hda, hwa⟩ := iha r t u φ v Δ
      obtain ⟨tb, hdb, hwb⟩ := ihb r t u φ v Δ
      refine ⟨.branch ctx c ta tb, Nat.max_le.mpr ⟨le_trans hda (Nat.le_max_left _ _),
        le_trans hdb (Nat.le_max_right _ _)⟩, fun ρ w hle hw => ?_⟩
      simp only [KPTWin] at hw ⊢
      split_ifs at hw ⊢
      · exact hwa ρ w hle hw
      · exact hwb ρ w hle hw
  | mapW ctx upd sub ih =>
      intro c0 r t u φ v Δ
      obtain ⟨sub', hd, hw⟩ := ih r t u φ v Δ
      exact ⟨.mapW ctx upd sub', hd, fun ρ w hle h => hw ρ _ hle h⟩
  | shiftCtx ctx xFn wFn sub ih =>
      intro c0 r t u φ v Δ
      obtain ⟨sub', hd, hw⟩ := ih (fun i => Fin.succ (r i)) t u φ v Δ
      refine ⟨.shiftCtx ctx xFn wFn sub', hd, fun ρ w hle h => ?_⟩
      simp only [KPTWin, List.map_cons, list_map_rename_comp, bussForm_rename_comp] at h ⊢
      exact hw _ _ hle h
  | query ctx slot cand next ih =>
      intro c0 r t u φ v Δ
      obtain ⟨next', hd, hw⟩ := ih (fun i => Fin.succ (r i)) t u φ v Δ
      cases slot with
      | zero =>
          let candV : PV1Func false (ctx + 1) := .comp v.toFunc (fun i => .proj (r i).succ)
          refine ⟨.query ctx 0 candV next', Nat.succ_le_succ hd, fun ρ w hle h => ?_⟩
          have hcand : evalPV1Pure candV (consEnv w ρ) = evalTermPure (fun i => ρ (r i)) v := by
            simp only [candV, evalPV1Pure_comp, evalPV1Pure_proj, consEnv, Fin.cases_succ,
              evalPV1Pure_termToFunc]
          simp only [KPTWin, List.getElem?_cons_zero, BussForm.rename, BussForm.subst, hcand] at h ⊢
          refine ⟨by simpa only [evalTermPure, evalTerm_rename] using hle, fun z hz => ?_⟩
          have hzu : z ≤ evalTermPure ρ ((u.subst (substOne v)).rename r) := by
            simp only [evalTermPure, evalTerm_rename, evalTerm_subst] at hz ⊢
            convert hz using 2
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          rcases h z hzu with hsat | hnext
          · left
            rw [sat_rename, sat_subst] at hsat
            rw [sat_rename]
            have henv : (fun i : Fin (c0 + 2) =>
                consEnv z (consEnv (evalTermPure (fun j => ρ (r j)) v) ρ)
                  (liftRen (liftRen r) i)) =
                (fun i : Fin (c0 + 2) =>
                  evalTermPure (fun j => consEnv z ρ (liftRen r j))
                    (liftSubst (substOne v) i)) := by
              funext i; cases i using Fin.cases with
              | zero => rfl
              | succ j =>
                  cases j using Fin.cases with
                  | zero =>
                      simp only [liftSubst, liftRen, Fin.cases_succ, Fin.cases_zero, substOne,
                        evalTermPure, evalTerm_rename]
                      rfl
                  | succ k => rfl
            rw [henv]; exact hsat
          · right
            have hnext' : KPTWin next (consEnv z ρ) w
                (((BussForm.allB u φ).subst (substOne v)).rename (fun i => Fin.succ (r i)) ::
                  Δ.map (·.rename (fun i => Fin.succ (r i)))) := by
              simpa only [List.map_cons, list_map_rename_comp, BussForm.rename, BussForm.subst,
                bussForm_rename_comp, pv1Term_rename_comp, liftRen_comp] using hnext
            have hres := hw (consEnv z ρ) w hle hnext'
            simpa only [List.map_cons, list_map_rename_comp, BussForm.rename, BussForm.subst,
              bussForm_rename_comp, pv1Term_rename_comp, liftRen_comp] using hres
      | succ s =>
          refine ⟨.query ctx (s + 1) cand next',
            by simp only [KPTTree.depth]; exact Nat.succ_le_succ hd, fun ρ w hle h => ?_⟩
          simp only [KPTWin, List.getElem?_cons_succ] at h ⊢
          let Δr := Δ.map (·.rename r)
          change (match Δr[s]? with
            | some (.allB bd body) => _
            | some (.exB bd1 (.allB bd2 body)) => _
            | _ => False) at h ⊢
          cases hget : Δr[s]? with
          | none => simp [hget] at h
          | some δ =>
              rw [hget] at h
              cases δ with
              | allB bd body =>
                  intro z hz
                  rcases h z hz with hsat | hnext
                  · exact Or.inl hsat
                  · right
                    simp only [List.map_cons, list_map_rename_comp, bussForm_rename_comp] at hnext ⊢
                    exact hw (consEnv z ρ) w hle hnext
              | exB bd1 inner =>
                  cases inner with
                  | allB bd2 body =>
                      refine ⟨h.1, fun z hz => ?_⟩
                      rcases h.2 z hz with hsat | hnext
                      · exact Or.inl hsat
                      · right
                        simp only [List.map_cons, list_map_rename_comp,
                          bussForm_rename_comp] at hnext ⊢
                        exact hw (consEnv z ρ) w hle hnext
                  | _ => simp at h
              | _ => simp at h

private theorem kptTree_seqIfLe {ctx : Nat} (t₁ : KPTTree ctx) :
    ∀ (v t : PV1Term false ctx) (head : BussForm ctx) (Γ Δ : List (BussForm ctx))
      (t₂ : KPTTree ctx) (proj1 proj2 : PV1Func false (ctx + 1)),
      (∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAll ρ w Γ = true → evalTermPure ρ v ≤ evalTermPure ρ t →
        KPTWin t₂ ρ w (head :: Δ)) →
      ∃ tOut : KPTTree ctx, tOut.depth ≤ t₁.depth + t₂.depth ∧
        ∀ (ρ : Fin ctx → Nat) (wAcc : Nat),
          witnessAll ρ (evalPV1Pure proj2 (consEnv wAcc ρ)) Γ = true →
          KPTWin t₁ ρ (evalPV1Pure proj1 (consEnv wAcc ρ)) (.le v t :: Δ) →
          KPTWin tOut ρ wAcc (head :: Δ) := by
  induction t₁ with
  | leaf ctx f =>
      intro v t head Γ Δ t₂ proj1 proj2 ht2
      let vFn : PV1Func false (ctx + 1) := composeWithW f proj1
      let leCond : PV1Func false (ctx + 1) :=
        .comp .leB (vec2 (.comp v.toFunc (fun i => .proj i.succ))
          (.comp t.toFunc (fun i => .proj i.succ)))
      refine ⟨.branch ctx leCond (.mapW ctx proj2 t₂) (.leaf ctx (pairFn (.zero (ctx + 1)) (sndFn vFn))),
        by simp [KPTTree.depth], fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, witnessAny, witnessBool, decide_eq_true_eq, Bool.or_eq_true] at hw1 ⊢
      have hleC : evalPV1Pure leCond (consEnv wAcc ρ) =
          if evalTermPure ρ v ≤ evalTermPure ρ t then 1 else 0 := by
        simp only [leCond, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one,
          evalPV1Pure_proj, consEnv, Fin.cases_succ, evalPV1Pure_termToFunc]
      rw [hleC]
      by_cases hle : evalTermPure ρ v ≤ evalTermPure ρ t
      · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
        exact ht2 ρ _ hΓ hle
      · simp only [hle, ↓reduceIte, not_true_eq_false, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
          sndNat_pairNat, vFn, evalPV1Pure_composeWithW]
        exact Or.inr (hw1.resolve_left hle)
  | branch ctx c a b iha ihb =>
      intro v t head Γ Δ t₂ proj1 proj2 ht2
      obtain ⟨ta, hda, hwa⟩ := iha v t head Γ Δ t₂ proj1 proj2 ht2
      obtain ⟨tb, hdb, hwb⟩ := ihb v t head Γ Δ t₂ proj1 proj2 ht2
      refine ⟨.branch ctx (composeWithW c proj1) ta tb,
        by simp only [KPTTree.depth, Nat.max_def]; split_ifs <;> omega,
        fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, evalPV1Pure_composeWithW] at hw1 ⊢
      split_ifs at hw1 ⊢
      · exact hwa ρ wAcc hΓ hw1
      · exact hwb ρ wAcc hΓ hw1
  | mapW ctx u sub ih =>
      intro v t head Γ Δ t₂ proj1 proj2 ht2
      obtain ⟨t', hd, hw⟩ := ih v t head Γ Δ t₂ (fstFn (.proj 0)) (sndFn (.proj 0)) ht2
      refine ⟨.mapW ctx (pairFn (composeWithW u proj1) proj2) t', hd, fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, evalPV1Pure_pairFn]
      apply hw ρ (pairNat (evalPV1Pure (composeWithW u proj1) (consEnv wAcc ρ))
        (evalPV1Pure proj2 (consEnv wAcc ρ)))
      · simpa only [evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, sndNat_pairNat] using hΓ
      · simpa only [KPTWin, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, fstNat_pairNat,
          evalPV1Pure_composeWithW] using hw1
  | shiftCtx ctx xFn wFn sub ih =>
      intro v t head Γ Δ t₂ proj1 proj2 ht2
      have ht2' : ∀ (ρ' : Fin (ctx + 1) → Nat) (w : Nat),
          witnessAll ρ' w (Γ.map (·.rename Fin.succ)) = true →
          evalTermPure ρ' (v.rename Fin.succ) ≤ evalTermPure ρ' (t.rename Fin.succ) →
          KPTWin (t₂.renameCtx Fin.succ) ρ' w (head.rename Fin.succ :: Δ.map (·.rename Fin.succ)) := by
        intro ρ' w hwG hle
        rw [witnessAll_map_rename] at hwG
        simp only [evalTermPure, evalTerm_rename] at hle
        simpa only [List.map_cons] using kptWin_renameCtx t₂ Fin.succ ρ' w (head :: Δ) (ht2 _ w hwG hle)
      obtain ⟨t', hd, hw⟩ := ih (v.rename Fin.succ) (t.rename Fin.succ) (head.rename Fin.succ)
        (Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) (t₂.renameCtx Fin.succ)
        (fstFn (.proj 0)) (sndFn (.proj 0)) ht2'
      refine ⟨.shiftCtx ctx (composeWithW xFn proj1) (pairFn (composeWithW wFn proj1) proj2) t',
        by simpa only [KPTTree.depth, KPTTree.depth_renameCtx] using hd, fun ρ wAcc hΓ hw1 => ?_⟩
      simp only [KPTWin, evalPV1Pure_composeWithW, evalPV1Pure_pairFn, List.map_cons] at hw1 ⊢
      apply hw (consEnv (evalPV1Pure xFn (consEnv (evalPV1Pure proj1 (consEnv wAcc ρ)) ρ)) ρ)
        (pairNat (evalPV1Pure wFn (consEnv (evalPV1Pure proj1 (consEnv wAcc ρ)) ρ))
          (evalPV1Pure proj2 (consEnv wAcc ρ)))
      · simpa only [evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, sndNat_pairNat,
          witnessAll_map_rename,
          show (fun i : Fin ctx => consEnv _ ρ i.succ) = ρ from funext fun _ => rfl] using hΓ
      · simpa only [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, fstNat_pairNat,
          BussForm.rename] using hw1
  | query ctx slot cand next ih =>
      intro v t head Γ Δ t₂ proj1 proj2 ht2
      have ht2' : ∀ (ρ' : Fin (ctx + 1) → Nat) (w : Nat),
          witnessAll ρ' w (Γ.map (·.rename Fin.succ)) = true →
          evalTermPure ρ' (v.rename Fin.succ) ≤ evalTermPure ρ' (t.rename Fin.succ) →
          KPTWin (t₂.renameCtx Fin.succ) ρ' w (head.rename Fin.succ :: Δ.map (·.rename Fin.succ)) := by
        intro ρ' w hwG hle
        rw [witnessAll_map_rename] at hwG
        simp only [evalTermPure, evalTerm_rename] at hle
        simpa only [List.map_cons] using kptWin_renameCtx t₂ Fin.succ ρ' w (head :: Δ) (ht2 _ w hwG hle)
      obtain ⟨t', hd, hw⟩ := ih (v.rename Fin.succ) (t.rename Fin.succ) (head.rename Fin.succ)
        (Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) (t₂.renameCtx Fin.succ)
        (renameWFunc Fin.succ proj1) (renameWFunc Fin.succ proj2) ht2'
      cases slot with
      | zero =>
          refine ⟨.leaf ctx (.zero (ctx + 1)), Nat.zero_le _, fun ρ wAcc _ hw1 => ?_⟩
          simp only [KPTWin, List.getElem?_cons_zero] at hw1
      | succ s =>
          refine ⟨.query ctx (s + 1) (composeWithW cand proj1) t',
            by simp only [KPTTree.depth, KPTTree.depth_renameCtx] at hd ⊢; omega,
            fun ρ wAcc hΓ hw1 => ?_⟩
          simp only [KPTWin, List.getElem?_cons_succ, evalPV1Pure_composeWithW] at hw1 ⊢
          cases hget : Δ[s]? with
          | none => simp [hget] at hw1
          | some δ =>
              rw [hget] at hw1
              cases δ with
              | allB bd body =>
                  intro z hz
                  rcases hw1 z hz with hsat | hnext
                  · exact Or.inl hsat
                  · right
                    simp only [List.map_cons] at hnext ⊢
                    apply hw (consEnv z ρ) wAcc
                    · simpa only [evalPV1Pure_renameWFunc, witnessAll_map_rename,
                        show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from funext fun _ => rfl]
                        using hΓ
                    · simpa only [evalPV1Pure_renameWFunc, BussForm.rename,
                        show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from funext fun _ => rfl]
                        using hnext
              | exB bd1 inner =>
                  cases inner with
                  | allB bd2 body =>
                      refine ⟨hw1.1, fun z hz => ?_⟩
                      rcases hw1.2 z hz with hsat | hnext
                      · exact Or.inl hsat
                      · right
                        simp only [List.map_cons] at hnext ⊢
                        apply hw (consEnv z ρ) wAcc
                        · simpa only [evalPV1Pure_renameWFunc, witnessAll_map_rename,
                            show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from
                              funext fun _ => rfl]
                            using hΓ
                        · simpa only [evalPV1Pure_renameWFunc, BussForm.rename,
                            show (fun i : Fin ctx => consEnv z ρ i.succ) = ρ from
                              funext fun _ => rfl]
                            using hnext
                  | _ => simp at hw1
              | _ => simp at hw1

/-- **Krajíček–Pudlák–Takeuti (`1991`) Witnessing for `S¹₂(Π₁ᵇ)` (`s12_kpt_witnessing`):**
Every `S12KPTProof Γ Δ` constructively extracts a finite-depth adaptive `PV₁` Student tree
`t : KPTTree ctx` winning `Γ ⊢ Δ` in at most `t.depth = O(1)` `coNP` Teacher query rounds. -/
theorem s12_kpt_witnessing {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S12KPTProof Γ Δ) :
    ∃ t : KPTTree ctx, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → KPTWin t ρ w Δ := by
  induction π with
  | ofS12 _ _ h =>
      obtain ⟨f, hf⟩ := s12_sigma1b_witnessing_pv1 h
      exact ⟨.leaf _ f, fun ρ w hw => hf ρ w hw⟩
  | @arithAx _ _ _ φ h mem =>
      obtain ⟨fI, hfI⟩ := exists_injectMemPV1 mem
      refine ⟨.leaf _ (.comp fI (Fin.cases (.comp (sigma0bWitnessFunc φ) (fun i => .proj i.succ))
        (fun i => .proj i.succ))), fun ρ w _ => ?_⟩
      simp only [KPTWin]
      have hEval : evalPV1Pure (.comp fI (Fin.cases
          (.comp (sigma0bWitnessFunc φ) (fun i => .proj i.succ)) (fun i => .proj i.succ)))
          (consEnv w ρ) =
          evalPV1Pure fI (consEnv (evalPV1Pure (sigma0bWitnessFunc φ) ρ) ρ) := by
        simp only [evalPV1Pure_comp]; congr 1
        funext i; cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalPV1Pure_comp, evalPV1Pure_proj]; rfl
        | succ j => rfl
      rw [hEval]
      exact hfI ρ _ (witnessBool_sigma0bWitnessFunc φ (arithBasicAx_isSigma0b h) ρ
        (arithBasicAx_sound ρ h))
  | weaken hG hD _ hK _ ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨fG, hfG⟩ := exists_extractListPV1 _ _ hG
      obtain ⟨t', _, ht'⟩ := kptTree_weakenDelta t _ _ hK hD
      exact ⟨.mapW _ fG t', fun ρ w hw => ht' ρ _ (ht ρ _ (hfG ρ w hw))⟩
  | cut A hA _ _ ih1 ih2 =>
      obtain ⟨t₁, ht1⟩ := ih1
      obtain ⟨t₂, ht2⟩ := ih2
      obtain ⟨t, _, ht⟩ := kptTree_cutAux t₁ A _ _ t₂ (.proj 0) (.proj 0) hA
        (fun ρ wA w2 hwb hw2 => ht2 ρ (pairNat wA w2) (by
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨hwb, hw2⟩))
      refine ⟨t, fun ρ w hw => ht ρ w ?_ (ht1 ρ w hw)⟩
      simpa only [evalPV1Pure_proj, consEnv_zero] using hw
  | @disjL ctx' _ _ φ₁ _ h1 _ _ _ ih1 ih2 =>
      obtain ⟨t₁, ht1⟩ := ih1
      obtain ⟨t₂, ht2⟩ := ih2
      let chk1 : PV1Func false (ctx' + 1) :=
        composeWithW (witnessCheckFunc φ₁) (fstFn (fstFn (.proj 0)))
      let m1 : PV1Func false (ctx' + 1) := pairFn (fstFn (fstFn (.proj 0))) (sndFn (.proj 0))
      let m2 : PV1Func false (ctx' + 1) := pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0))
      refine ⟨.branch ctx' chk1 (.mapW ctx' m1 t₁) (.mapW ctx' m2 t₂), fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, Bool.or_eq_true] at hw
      simp only [KPTWin]
      have hchk : evalPV1Pure chk1 (consEnv w ρ) =
          if witnessBool ρ (fstNat (fstNat w)) φ₁ then 1 else 0 := by
        dsimp only [chk1]; rw [evalPV1Pure_composeWithW, evalPV1Pure_fstFn, evalPV1Pure_fstFn,
          evalPV1Pure_proj, consEnv_zero]
        exact evalPV1Pure_witnessCheckFunc φ₁ h1 ρ (fstNat (fstNat w))
      rw [hchk]
      cases hb : witnessBool ρ (fstNat (fstNat w)) φ₁ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, m1, evalPV1Pure_pairFn, evalPV1Pure_fstFn,
            evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          exact ht1 ρ _ (by simp [witnessAll, hb, hw.2])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false, m2, evalPV1Pure_pairFn,
            evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          exact ht2 ρ _ (by simp [witnessAll, hw.1.resolve_left (by simp [hb]), hw.2])
  | conjL _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨.mapW _ (pairFn (fstFn (fstFn (.proj 0)))
        (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))) t, fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true] at hw
      simp only [KPTWin]
      apply ht ρ _
      simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
        consEnv_zero, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
  | exBL _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨.shiftCtx _ (fstFn (fstFn (.proj 0)))
        (pairFn (.zero _) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))) t,
        fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [KPTWin, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
        evalPV1Pure_proj, consEnv_zero]
      apply ht (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
      have htl : (fun i => consEnv (fstNat (fstNat w)) ρ i.succ) = ρ := funext fun _ => rfl
      simp only [witnessAll, witnessBool, fstNat_pairNat, sndNat_pairNat, decide_eq_true_eq,
        Bool.and_eq_true, evalTermPure, evalTerm_rename, witnessAll_map_rename, htl]
      exact ⟨by simpa only [evalTermPure, evalTerm, consEnv, Fin.cases_zero, Fin.cases_succ] using
          hw.1.1, hw.1.2, hw.2⟩
  | @allBR _ _ Δ t φ h0 hK _ ih =>
      obtain ⟨sub, hsub⟩ := ih
      obtain ⟨sub', _, hsub'⟩ := kptTree_stripHead sub φ (Δ.map (·.rename Fin.succ)) h0
      obtain ⟨sub'', _, hsub''⟩ := kptTree_weakenDelta sub' (Δ.map (·.rename Fin.succ))
        ((BussForm.allB t φ :: Δ).map (·.rename Fin.succ)) (allKPTForm_map_rename Fin.succ hK)
        (fun δ hδ => List.mem_cons_of_mem _ hδ)
      refine ⟨.query _ 0 (.zero _) (.mapW _ (pairFn (.zero _) (.proj 0)) sub''), fun ρ w hw => ?_⟩
      simp only [KPTWin, List.getElem?_cons_zero]
      intro z hz
      by_cases hsat : Sat (consEnv z ρ) φ
      · exact Or.inl hsat
      · right
        have htl : (fun i => consEnv z ρ i.succ) = ρ := funext fun _ => rfl
        have hwPair : evalPV1Pure (pairFn (.zero _) (.proj 0)) (consEnv w (consEnv z ρ)) =
            pairNat 0 w := by
          simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj, consEnv_zero]
        rw [hwPair]
        apply hsub'' (consEnv z ρ) (pairNat 0 w)
        apply hsub' (consEnv z ρ) (pairNat 0 w) hsat
        apply hsub (consEnv z ρ) (pairNat 0 w)
        simp only [witnessAll, witnessBool, fstNat_pairNat, sndNat_pairNat, decide_eq_true_eq,
          Bool.and_eq_true, evalTermPure, evalTerm_rename, witnessAll_map_rename, htl]
        exact ⟨by simpa only [evalTermPure, evalTerm, consEnv, Fin.cases_zero, Fin.cases_succ] using
          hz, hw⟩
  | @exBR _ Γ Δ t u φ v _ _ _ _ ih1 ih2 =>
      obtain ⟨t₁, ht1⟩ := ih1
      obtain ⟨t₂, ht2⟩ := ih2
      obtain ⟨t₂', _, ht2'⟩ := kptTree_attachCandZero t₂ id t u φ v Δ
      obtain ⟨tOut, _, htOut⟩ := kptTree_seqIfLe t₁ v t (.exB t (.allB u φ)) Γ Δ t₂'
        (.proj 0) (.proj 0) (fun ρ w hw hle => by
          have hwin := ht2' ρ w hle (by
            simpa only [bussForm_rename_id, List.map_id'] using ht2 ρ w hw)
          simpa only [bussForm_rename_id, List.map_id'] using hwin)
      refine ⟨tOut, fun ρ w hw => htOut ρ w ?_ (ht1 ρ w hw)⟩
      simpa only [evalPV1Pure_proj, consEnv_zero] using hw

/-- Encodes a counterexample history `[z₀, z₁, ..., z_{r-1}]` into a single natural number via
`0` for `[]` and `pairNat z (encodeHist zs) + 1` for `z :: zs`. -/
def encodeHist : List Nat → Nat
  | [] => 0
  | z :: zs => pairNat z (encodeHist zs) + 1

private def shiftHistFunc {ctx : Nat} (f : PV1Func false (ctx + 1)) : PV1Func false (ctx + 2) :=
  .comp f (fun i => .proj i.succ)

private theorem evalPV1Pure_shiftHistFunc {ctx : Nat} (f : PV1Func false (ctx + 1))
    (h w : Nat) (ρ : Fin ctx → Nat) :
    evalPV1Pure (shiftHistFunc f) (consEnv h (consEnv w ρ)) = evalPV1Pure f (consEnv w ρ) := by
  simp only [shiftHistFunc, evalPV1Pure_comp]; congr 1

/-- Compiles an entire adaptive `KPTTree` into a single pure Cobham `PV₁` Student transition
function `kptTreeStepPV1 t : PV1Func false (ctx + 2)` taking `(hist, w, ρ)` and returning the
next proposed candidate `y` determined by the counterexample history `hist = encodeHist zs`. -/
def kptTreeStepPV1 : ∀ {ctx : Nat}, KPTTree ctx → PV1Func false (ctx + 2)
  | ctx, .leaf _ _ => .zero (ctx + 2)
  | _, .branch _ c t₁ t₂ =>
      iteFn (shiftHistFunc c) (kptTreeStepPV1 t₁) (kptTreeStepPV1 t₂)
  | _, .mapW _ u sub =>
      .comp (kptTreeStepPV1 sub)
        (Fin.cases (.proj 0) (Fin.cases (shiftHistFunc u) (fun i => .proj i.succ.succ)))
  | _, .shiftCtx _ xFn wFn sub =>
      .comp (kptTreeStepPV1 sub)
        (Fin.cases (.proj 0)
          (Fin.cases (shiftHistFunc wFn)
            (Fin.cases (shiftHistFunc xFn) (fun i => .proj i.succ.succ))))
  | _, .query _ _ cand next =>
      let p := .comp predFunc (fun _ => .proj 0)
      iteFn (.proj 0)
        (.comp (kptTreeStepPV1 next)
          (Fin.cases (sndFn p)
            (Fin.cases (.proj 1) (Fin.cases (fstFn p) (fun i => .proj i.succ.succ)))))
        (shiftHistFunc cand)

/-- Interactive `PV₁` Student–Teacher runner `runKPTStudentRec`: executes at most `rem` rounds
using the `PV₁` Student transition `stepFn : PV1Func false 2` against an adaptive counterexample
Teacher `T : List (Nat × Nat) → Nat → Nat`, halting immediately once a proposed candidate `y`
survives the Teacher's challenge `z = T tr y` for `∀z ≤ bd2(y, x), φ(z, y, x)`. -/
def runKPTStudentRec (stepFn : PV1Func false 2) (bd2 : PV1Term false 2) (φ : BussForm 3)
    (T : List (Nat × Nat) → Nat → Nat) (x : Nat) :
    Nat → List (Nat × Nat) → Nat × List (Nat × Nat)
  | 0, tr => (evalPV1Pure stepFn (vec2 (encodeHist (tr.map Prod.snd)) x), tr)
  | rem + 1, tr =>
      let y := evalPV1Pure stepFn (vec2 (encodeHist (tr.map Prod.snd)) x)
      let z := T tr y
      if z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 ∧
          evalPV1Pure (sigma0bFunc φ) (consEnv z (consEnv y (fun _ => x))) = 0 then
        runKPTStudentRec stepFn bd2 φ T x rem (tr ++ [(y, z)])
      else
        (y, tr)

/-- Predicate stating that an adaptive Teacher `T` is a sound (honest) `coNP` counterexample
oracle for `∃y ≤ bd1(x), ∀z ≤ bd2(y, x), φ(z, y, x)`: whenever a bounded candidate `y ≤ bd1(x)`
fails the universal condition, `T tr y` returns a genuine bounded counterexample `z`. -/
def IsHonestCoNPTeacher (bd1 : PV1Term false 1) (bd2 : PV1Term false 2) (φ : BussForm 3)
    (x : Nat) (T : List (Nat × Nat) → Nat → Nat) : Prop :=
  ∀ (tr : List (Nat × Nat)) (y : Nat),
    y ≤ evalTermPure (fun _ => x) bd1 →
    (∃ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 ∧
      ¬ Sat (consEnv z (consEnv y (fun _ => x))) φ) →
    T tr y ≤ evalTermPure (consEnv y (fun _ => x)) bd2 ∧
      ¬ Sat (consEnv (T tr y) (consEnv y (fun _ => x))) φ

private theorem evalPV1Pure_kptTreeStep_query_zero {ctx : Nat} (slot : Nat)
    (cand : PV1Func false (ctx + 1)) (next : KPTTree (ctx + 1))
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalPV1Pure (kptTreeStepPV1 (.query ctx slot cand next)) (consEnv 0 (consEnv w ρ)) =
      evalPV1Pure cand (consEnv w ρ) := by
  simp only [kptTreeStepPV1, evalPV1Pure_iteFn, evalPV1Pure_proj, consEnv_zero, ↓reduceIte,
    evalPV1Pure_shiftHistFunc]

private theorem evalPV1Pure_kptTreeStep_query_cons {ctx : Nat} (slot : Nat)
    (cand : PV1Func false (ctx + 1)) (next : KPTTree (ctx + 1))
    (z : Nat) (zs : List Nat) (w : Nat) (ρ : Fin ctx → Nat) :
    evalPV1Pure (kptTreeStepPV1 (.query ctx slot cand next))
        (consEnv (encodeHist (z :: zs)) (consEnv w ρ)) =
      evalPV1Pure (kptTreeStepPV1 next) (consEnv (encodeHist zs) (consEnv w (consEnv z ρ))) := by
  simp only [kptTreeStepPV1, encodeHist, evalPV1Pure_iteFn, evalPV1Pure_proj, consEnv_zero,
    Nat.succ_ne_zero, ↓reduceIte, evalPV1Pure_comp]
  congr 1
  funext i; cases i using Fin.cases with
  | zero =>
      simp only [Fin.cases_zero, evalPV1Pure_sndFn, evalPV1Pure_comp, evalPV1Pure_predFunc,
        evalPV1Pure_proj, consEnv_zero, Nat.add_sub_cancel, sndNat_pairNat]
  | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
          cases k using Fin.cases with
          | zero =>
              simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_fstFn, evalPV1Pure_comp,
                evalPV1Pure_predFunc, evalPV1Pure_proj, consEnv_zero, Nat.add_sub_cancel,
                fstNat_pairNat]
              rfl
          | succ m => rfl

private theorem runKPTStudentRec_tree_spec {bd1 : PV1Term false 1} {bd2 : PV1Term false 2}
    {φ : BussForm 3} (h0 : IsSigma0b φ = true)
    (stepFn : PV1Func false 2) (T : List (Nat × Nat) → Nat → Nat) (x0 : Nat) :
    ∀ {ctx : Nat} (t : KPTTree ctx) (r : Fin 1 → Fin ctx) (ρ : Fin ctx → Nat) (w : Nat)
      (rem : Nat) (tr0 : List (Nat × Nat)),
      ρ (r 0) = x0 →
      t.depth ≤ rem →
      (∀ suf : List Nat,
        evalPV1Pure stepFn (vec2 (encodeHist (tr0.map Prod.snd ++ suf)) x0) =
          evalPV1Pure (kptTreeStepPV1 t) (consEnv (encodeHist suf) (consEnv w ρ))) →
      KPTWin t ρ w ([BussForm.exB bd1 (.allB bd2 φ)].map (·.rename r)) →
      let res := runKPTStudentRec stepFn bd2 φ T x0 rem tr0
      res.2.length < tr0.length + t.depth ∧
      res.1 = evalPV1Pure stepFn (vec2 (encodeHist (res.2.map Prod.snd)) x0) ∧
      res.1 ≤ evalTermPure (fun _ => x0) bd1 ∧
      (T res.2 res.1 ≤ evalTermPure (consEnv res.1 (fun _ => x0)) bd2 →
        Sat (consEnv (T res.2 res.1) (consEnv res.1 (fun _ => x0))) φ) := by
  intro ctx t
  induction t with
  | leaf ctx f =>
      intro r ρ w rem tr0 _ _ _ hwin
      simp only [KPTWin, List.map_singleton, witnessAny, BussForm.rename, witnessBool,
        Bool.and_false, Bool.false_or] at hwin
      cases hwin
  | branch ctx c t₁ t₂ ih1 ih2 =>
      intro r ρ w rem tr0 hrx hrem hagree hwin
      simp only [KPTWin] at hwin
      simp only [KPTTree.depth] at hrem
      by_cases hcz : evalPV1Pure c (consEnv w ρ) = 0
      · simp only [hcz, ne_eq, not_true_eq_false, ↓reduceIte] at hwin
        have hagree2 : ∀ suf : List Nat,
            evalPV1Pure stepFn (vec2 (encodeHist (tr0.map Prod.snd ++ suf)) x0) =
              evalPV1Pure (kptTreeStepPV1 t₂) (consEnv (encodeHist suf) (consEnv w ρ)) := fun suf => by
          rw [hagree suf]; simp only [kptTreeStepPV1, evalPV1Pure_iteFn, evalPV1Pure_shiftHistFunc]
          simp only [hcz, ↓reduceIte]
        have hres := ih2 r ρ w rem tr0 hrx (le_trans (Nat.le_max_right _ _) hrem) hagree2 hwin
        refine ⟨Nat.lt_of_lt_of_le hres.1 (Nat.add_le_add_left (Nat.le_max_right _ _) _), hres.2⟩
      · simp only [hcz, ne_eq, not_false_eq_true, ↓reduceIte] at hwin
        have hagree1 : ∀ suf : List Nat,
            evalPV1Pure stepFn (vec2 (encodeHist (tr0.map Prod.snd ++ suf)) x0) =
              evalPV1Pure (kptTreeStepPV1 t₁) (consEnv (encodeHist suf) (consEnv w ρ)) := fun suf => by
          rw [hagree suf]; simp only [kptTreeStepPV1, evalPV1Pure_iteFn, evalPV1Pure_shiftHistFunc]
          simp only [hcz, ↓reduceIte]
        have hres := ih1 r ρ w rem tr0 hrx (le_trans (Nat.le_max_left _ _) hrem) hagree1 hwin
        refine ⟨Nat.lt_of_lt_of_le hres.1 (Nat.add_le_add_left (Nat.le_max_left _ _) _), hres.2⟩
  | mapW ctx u sub ih =>
      intro r ρ w rem tr0 hrx hrem hagree hwin
      have hagree' : ∀ suf : List Nat,
          evalPV1Pure stepFn (vec2 (encodeHist (tr0.map Prod.snd ++ suf)) x0) =
            evalPV1Pure (kptTreeStepPV1 sub)
              (consEnv (encodeHist suf) (consEnv (evalPV1Pure u (consEnv w ρ)) ρ)) := fun suf => by
        rw [hagree suf]
        simp only [kptTreeStepPV1, evalPV1Pure_comp]; congr 1
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_shiftHistFunc]; rfl
            | succ k => rfl
      exact ih r ρ (evalPV1Pure u (consEnv w ρ)) rem tr0 hrx hrem hagree' hwin
  | shiftCtx ctx xFn wFn sub ih =>
      intro r ρ w rem tr0 hrx hrem hagree hwin
      have hagree' : ∀ suf : List Nat,
          evalPV1Pure stepFn (vec2 (encodeHist (tr0.map Prod.snd ++ suf)) x0) =
            evalPV1Pure (kptTreeStepPV1 sub)
              (consEnv (encodeHist suf)
                (consEnv (evalPV1Pure wFn (consEnv w ρ))
                  (consEnv (evalPV1Pure xFn (consEnv w ρ)) ρ))) := fun suf => by
        rw [hagree suf]
        simp only [kptTreeStepPV1, evalPV1Pure_comp]; congr 1
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_shiftHistFunc]; rfl
            | succ k =>
                cases k using Fin.cases with
                | zero =>
                    simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_shiftHistFunc]; rfl
                | succ m => rfl
      have hwin' : KPTWin sub (consEnv (evalPV1Pure xFn (consEnv w ρ)) ρ)
          (evalPV1Pure wFn (consEnv w ρ))
          ([BussForm.exB bd1 (.allB bd2 φ)].map (·.rename (fun i => Fin.succ (r i)))) := by
        simpa only [KPTWin, list_map_rename_comp] using hwin
      exact ih (fun i => Fin.succ (r i)) (consEnv (evalPV1Pure xFn (consEnv w ρ)) ρ)
        (evalPV1Pure wFn (consEnv w ρ)) rem tr0 (by simpa using hrx) hrem hagree' hwin'
  | query ctx slot cand next ih =>
      intro r ρ w rem tr0 hrx hrem hagree hwin
      cases slot with
      | succ s =>
          simp only [KPTWin, List.map_singleton, List.getElem?_cons_succ, List.getElem?_nil] at hwin
      | zero =>
          cases rem with
          | zero => simp only [KPTTree.depth] at hrem; omega
          | succ rem' =>
              have hrem' : next.depth ≤ rem' := by simp only [KPTTree.depth] at hrem; omega
              have hyEq : evalPV1Pure stepFn (vec2 (encodeHist (tr0.map Prod.snd)) x0) =
                  evalPV1Pure cand (consEnv w ρ) := by
                have ha0 := hagree []
                rw [List.append_nil] at ha0
                rw [ha0, encodeHist, evalPV1Pure_kptTreeStep_query_zero]
              have hrho0 : (fun i : Fin 1 => ρ (r i)) = (fun _ => x0) := by
                funext i; rw [Subsingleton.elim i 0, hrx]
              simp only [KPTWin, List.map_singleton, List.getElem?_cons_zero,
                BussForm.rename] at hwin
              have hbd1 : evalTermPure ρ (bd1.rename r) = evalTermPure (fun _ => x0) bd1 := by
                simp only [evalTermPure, evalTerm_rename, hrho0]
              set y := evalPV1Pure cand (consEnv w ρ)
              have hyLe : y ≤ evalTermPure (fun _ => x0) bd1 := hbd1 ▸ hwin.1
              have hbd2 : evalTermPure (consEnv y ρ) (bd2.rename (liftRen r)) =
                  evalTermPure (consEnv y (fun _ => x0)) bd2 := by
                simp only [evalTermPure, evalTerm_rename, consEnv_liftRen_eq, hrho0]
              dsimp only [runKPTStudentRec]
              rw [hyEq]
              set z := T tr0 y
              split_ifs with hbad
              · have hnsat : ¬ Sat (consEnv z (consEnv y (fun _ => x0))) φ := by
                  intro hsat
                  have hev := evalPV1Pure_sigma0bFunc φ h0 (consEnv z (consEnv y (fun _ => x0)))
                  rw [(evalSigma0b_iff_sat _ h0).mpr hsat] at hev
                  have h0z : evalPV1Pure (sigma0bFunc φ) (consEnv z (consEnv y (fun _ => x0))) = 0 :=
                    hbad.2
                  rw [h0z] at hev; cases hev
                have hwin2 := hwin.2 z (hbd2.symm ▸ hbad.1)
                have hnextWin : KPTWin next (consEnv z ρ) w
                    ([BussForm.exB bd1 (.allB bd2 φ)].map (·.rename (fun i => Fin.succ (r i)))) := by
                  rcases hwin2 with hsat | hnx
                  · exfalso; apply hnsat
                    rw [sat_rename] at hsat
                    simpa only [consEnv_liftRen_eq, hrho0] using hsat
                  · simpa only [List.map_singleton, BussForm.rename, bussForm_rename_comp,
                      pv1Term_rename_comp, liftRen_comp] using hnx
                have hagreeNext : ∀ suf : List Nat,
                    evalPV1Pure stepFn (vec2 (encodeHist ((tr0 ++ [(y, z)]).map Prod.snd ++ suf)) x0) =
                      evalPV1Pure (kptTreeStepPV1 next)
                        (consEnv (encodeHist suf) (consEnv w (consEnv z ρ))) := fun suf => by
                  have hmap : (tr0 ++ [(y, z)]).map Prod.snd ++ suf =
                      tr0.map Prod.snd ++ (z :: suf) := by
                    simp [List.map_append, List.append_assoc]
                  rw [hmap, hagree (z :: suf), evalPV1Pure_kptTreeStep_query_cons]
                have hres := ih (fun i => Fin.succ (r i)) (consEnv z ρ) w rem' (tr0 ++ [(y, z)])
                  (by simpa using hrx) hrem' hagreeNext hnextWin
                have hlen := hres.1
                simp only [List.length_append, List.length_singleton] at hlen
                refine ⟨by simp only [KPTTree.depth]; omega, hres.2⟩
              · refine ⟨by simp only [KPTTree.depth]; omega, hyEq.symm, hyLe, fun hzle => ?_⟩
                have hne : evalPV1Pure (sigma0bFunc φ) (consEnv z (consEnv y (fun _ => x0))) ≠ 0 :=
                  fun hz0 => hbad ⟨hzle, hz0⟩
                have hev := evalPV1Pure_sigma0bFunc φ h0 (consEnv z (consEnv y (fun _ => x0)))
                rw [hev] at hne
                cases hb : evalSigma0b (consEnv z (consEnv y (fun _ => x0))) φ with
                | true => exact (evalSigma0b_iff_sat _ h0).mp hb
                | false => simp [hb] at hne

/-- **Operational `KPT` Student–Teacher Extraction in `PV₁` and Clocked `BinaryMachine` `FP`
(`s12_kpt_student_witnessing`):**
Every `S12KPTProof [] [.exB bd1 (.allB bd2 φ)]` (`φ ∈ Σ₀ᵇ`) yields a fixed constant round bound
`K ≥ 1`, a single `PV₁` Student transition function `stepFn : PV1Func false 2`, and a physical
clocked `BinaryMachine` polynomial-time transducer `g : List Bool → List Bool` (`BMPolyTimeFn g`)
computing `stepFn` on paired `(hist, x)` inputs, such that:
1. Against every adaptive Teacher `T`, `runKPTStudentRec stepFn bd2 φ T x K []` halts in `< K`
   rounds with a bounded candidate `y ≤ bd1(x)` surviving `T`'s final challenge.
2. Against every honest `coNP` counterexample oracle `T`, the returned `y` is a genuine `Σ₂ᵇ`
   witness (`∀ z ≤ bd2(y, x), Sat (consEnv z (consEnv y (fun _ => x))) φ`). -/
theorem s12_kpt_student_witnessing {bd1 : PV1Term false 1} {bd2 : PV1Term false 2}
    {φ : BussForm 3} (h0 : IsSigma0b φ = true)
    (hprf : S12KPTProof [] [.exB bd1 (.allB bd2 φ)]) :
    ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
      1 ≤ K ∧
      BMPolyTimeFn g ∧
      (∀ hist x : Nat, bitsToNat (g (natToBits (pairNat hist x))) =
        evalPV1Pure stepFn (vec2 hist x)) ∧
      (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
        let res := runKPTStudentRec stepFn bd2 φ T x K []
        res.2.length < K ∧
        res.1 = evalPV1Pure stepFn (vec2 (encodeHist (res.2.map Prod.snd)) x) ∧
        res.1 ≤ evalTermPure (fun _ => x) bd1 ∧
        (T res.2 res.1 ≤ evalTermPure (consEnv res.1 (fun _ => x)) bd2 →
          Sat (consEnv (T res.2 res.1) (consEnv res.1 (fun _ => x))) φ)) ∧
      (∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
        IsHonestCoNPTeacher bd1 bd2 φ x T →
        let y := (runKPTStudentRec stepFn bd2 φ T x K []).1
        y ≤ evalTermPure (fun _ => x) bd1 ∧
        ∀ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
          Sat (consEnv z (consEnv y (fun _ => x))) φ) := by
  obtain ⟨t, ht⟩ := s12_kpt_witnessing hprf
  let stepFn : PV1Func false 2 :=
    .comp (kptTreeStepPV1 t) (Fin.cases (.proj 0) (Fin.cases (.zero 2) (fun _ => .proj 1)))
  let stepPacked : PV1Func false 1 :=
    .comp stepFn (vec2 (fstFn (.proj 0)) (sndFn (.proj 0)))
  let g : List Bool → List Bool := fun w => natToBits (evalPV1Pure stepPacked (fun _ => bitsToNat w))
  have hbm : BMPolyTimeFn g := pv1_unary_to_bmPolyTimeFn stepPacked
  have hgEq : ∀ hist x : Nat,
      bitsToNat (g (natToBits (pairNat hist x))) = evalPV1Pure stepFn (vec2 hist x) := by
    intro hist x
    simp only [g, bitsToNat_natToBits, stepPacked, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases with
    | zero =>
        simp only [vec2_zero, evalPV1Pure_fstFn, evalPV1Pure_proj, fstNat_pairNat]
    | succ j =>
        rw [Subsingleton.elim j 0]
        change evalPV1Pure (vec2 (fstFn (.proj 0)) (sndFn (.proj 0)) 1) _ = vec2 hist x 1
        simp only [vec2_one, evalPV1Pure_sndFn, evalPV1Pure_proj, sndNat_pairNat]
  have hrun : ∀ (x : Nat) (T : List (Nat × Nat) → Nat → Nat),
      let res := runKPTStudentRec stepFn bd2 φ T x t.depth []
      res.2.length < t.depth ∧
      res.1 = evalPV1Pure stepFn (vec2 (encodeHist (res.2.map Prod.snd)) x) ∧
      res.1 ≤ evalTermPure (fun _ => x) bd1 ∧
      (T res.2 res.1 ≤ evalTermPure (consEnv res.1 (fun _ => x)) bd2 →
        Sat (consEnv (T res.2 res.1) (consEnv res.1 (fun _ => x))) φ) := by
    intro x T
    have hwin0 : KPTWin t (fun _ => x) 0 ([BussForm.exB bd1 (.allB bd2 φ)].map (·.rename id)) := by
      simpa only [List.map_singleton, bussForm_rename_id] using ht (fun _ => x) 0 rfl
    have hagree : ∀ suf : List Nat,
        evalPV1Pure stepFn (vec2 (encodeHist (([] : List (Nat × Nat)).map Prod.snd ++ suf)) x) =
          evalPV1Pure (kptTreeStepPV1 t) (consEnv (encodeHist suf) (consEnv 0 (fun _ => x))) := by
      intro suf
      simp only [List.map_nil, List.nil_append, stepFn, evalPV1Pure_comp]
      congr 1; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => rw [Subsingleton.elim k 0]; rfl
    have hspec := runKPTStudentRec_tree_spec h0 stepFn T x t id (fun _ => x) 0 t.depth []
      rfl (Nat.le_refl _) hagree hwin0
    simpa only [List.length_nil, Nat.zero_add] using hspec
  have hKpos : 1 ≤ t.depth := by
    have h0' := (hrun 0 (fun _ _ => 0)).1
    omega
  refine ⟨t.depth, stepFn, g, hKpos, hbm, hgEq, hrun, fun x T hHon => ?_⟩
  have hr := hrun x T
  refine ⟨hr.2.2.1, fun z hz => ?_⟩
  cases hb : evalSigma0b (consEnv z (consEnv (runKPTStudentRec stepFn bd2 φ T x t.depth []).1
      (fun _ => x))) φ with
  | true => exact (evalSigma0b_iff_sat _ h0).mp hb
  | false =>
      have hnsat : ¬ Sat (consEnv z (consEnv (runKPTStudentRec stepFn bd2 φ T x t.depth []).1
          (fun _ => x))) φ := fun hsat => by
        rw [(evalSigma0b_iff_sat _ h0).mpr hsat] at hb; cases hb
      have hbad := hHon (runKPTStudentRec stepFn bd2 φ T x t.depth []).2
        (runKPTStudentRec stepFn bd2 φ T x t.depth []).1 hr.2.2.1 ⟨z, hz, hnsat⟩
      exact False.elim (hbad.2 (hr.2.2.2 hbad.1))

/-- **`KPT` (`1991`) Finite-Round Herbrand Disjunction (`kpt_herbrand_disjunction`):**
From any `S12KPTProof [] [.exB bd1 (.allB bd2 φ)]` (`φ ∈ Σ₀ᵇ`), there exist a fixed constant
`K ≥ 1` and a `PV₁` transition `stepFn : PV1Func false 2` such that for every input `x` and
every counterexample oracle `g : Nat → Nat`, iterating `stepFn` for at most `K` rounds hits some
round `r < K` whose candidate `y_r` satisfies `y_r ≤ bd1(x)` and `g y_r ≤ bd2(y_r, x) → φ(g y_r, y_r, x)`. -/
theorem kpt_herbrand_disjunction {bd1 : PV1Term false 1} {bd2 : PV1Term false 2}
    {φ : BussForm 3} (h0 : IsSigma0b φ = true)
    (hprf : S12KPTProof [] [.exB bd1 (.allB bd2 φ)]) :
    ∃ (K : Nat) (stepFn : PV1Func false 2), 1 ≤ K ∧
      ∀ (x : Nat) (g : Nat → Nat),
        ∃ tr : List (Nat × Nat),
          tr.length < K ∧
          let y := evalPV1Pure stepFn (vec2 (encodeHist (tr.map Prod.snd)) x)
          y ≤ evalTermPure (fun _ => x) bd1 ∧
          (g y ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
            Sat (consEnv (g y) (consEnv y (fun _ => x))) φ) := by
  obtain ⟨K, stepFn, _, hK, _, _, hrun, _⟩ := s12_kpt_student_witnessing h0 hprf
  refine ⟨K, stepFn, hK, fun x g => ?_⟩
  have hr := hrun x (fun _ => g)
  refine ⟨(runKPTStudentRec stepFn bd2 φ (fun _ => g) x K []).2, hr.1, ?_⟩
  dsimp only
  rw [← hr.2.1]
  exact ⟨hr.2.2.1, hr.2.2.2⟩

/-- **Bridge to `CoNPQuestionsAndKPT.kptStudent` (`kpt_static_candidates_to_kptStudent`):**
Whenever a fixed `K`-tuple of `PV₁` candidate functions `cands : Fin K → PV1Func false 1`
covers `∃y ≤ bd1(x), ∀z ≤ bd2(y, x), φ(z, y, x)` (`φ ∈ Σ₀ᵇ`), the greedy `K`-round Student
`CoNPQuestionsAndKPT.kptStudent` succeeds in `< K` rounds against every adaptive Teacher
`T : KPTTeacher K Nat`, and yields the `≤ K`-element cover `kpt_finite_cover_of_bounded_choice`. -/
theorem kpt_static_candidates_to_kptStudent {K : Nat} {bd1 : PV1Term false 1}
    {bd2 : PV1Term false 2} {φ : BussForm 3} (h0 : IsSigma0b φ = true)
    (cands : Fin K → PV1Func false 1) (x : Nat)
    (hcov : ∃ i : Fin K,
      let y := evalPV1Pure (cands i) (fun _ => x)
      y ≤ evalTermPure (fun _ => x) bd1 ∧
      ∀ z : Nat, z ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
        Sat (consEnv z (consEnv y (fun _ => x))) φ) :
    let R : Nat → Fin K → Nat → Bool := fun x' i z =>
      let y := evalPV1Pure (cands i) (fun _ => x')
      decide (y ≤ evalTermPure (fun _ => x') bd1) &&
        (!decide (z ≤ evalTermPure (consEnv y (fun _ => x')) bd2) ||
          evalSigma0b (consEnv z (consEnv y (fun _ => x'))) φ)
    (∀ T : KPTTeacher K Nat,
      ∃ (i : Fin K) (tr : KPTTranscript K Nat),
        kptStudent R x T = some (i, tr) ∧
        tr.length < K ∧
        let y := evalPV1Pure (cands i) (fun _ => x)
        y ≤ evalTermPure (fun _ => x) bd1 ∧
        (T tr i ≤ evalTermPure (consEnv y (fun _ => x)) bd2 →
          Sat (consEnv (T tr i) (consEnv y (fun _ => x))) φ)) ∧
    (∀ g : Fin K → Nat, ∃ i ∈ List.finRange K, R x i (g i) = true) := by
  intro R
  have hex : ∃ i : Fin K, ∀ z : Nat, R x i z = true := by
    obtain ⟨i, hle, hall⟩ := hcov
    refine ⟨i, fun z => ?_⟩
    simp only [R, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hle, ?_⟩
    by_cases hz : z ≤ evalTermPure (consEnv (evalPV1Pure (cands i) (fun _ => x)) (fun _ => x)) bd2
    · exact Or.inr ((evalSigma0b_iff_sat _ h0).mpr (hall z hz))
    · exact Or.inl hz
  refine ⟨fun T => ?_, (kpt_finite_cover_of_bounded_choice R x hex).2⟩
  obtain ⟨i, tr, hst, _, hlen, hok⟩ := kpt_bounded_student_teacher_extraction R x hex T
  refine ⟨i, tr, hst, hlen, ?_⟩
  simp only [R, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hok
  refine ⟨hok.1, fun hz => ?_⟩
  exact (evalSigma0b_iff_sat _ h0).mp (hok.2.resolve_left (not_not.mpr hz))


end PNP.BoundedArithmeticCollapseKPT
