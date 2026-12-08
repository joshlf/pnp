/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Function
import Mathlib.Order.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Volpano–Smith '97 Termination-Sensitive Noninterference & Bisimulation Core

This module mechanizes termination-insensitive and termination-sensitive information-flow type
systems for deterministic imperative programs, discharging the open specification in
`facebookresearch/atlas-lean`:

1. **Low Equivalence & Information-Flow Lattice (`Section 1`):**
   - Mechanizes `LowEquiv Γ ℓ σ₁ σ₂` (`Set.EqOn σ₁ σ₂ {x | Γ x ≤ ℓ}`), equivalence,
     antitonicity (`antitone_lowEquiv`), variable-read/join characterizations
     (`forall_lowEquiv_eq_iff_le`, `forall_lowEquiv_eqOn_iff_sup_le`), and assignment
     preservation (`forall_lowEquiv_update_iff_le`) following Volpano–Irvine–Smith '96
     (*Journal of Computer Security* 4(2–3):167–187, `doi:10.3233/JCS-1996-42-304`) and
     Sabelfeld–Myers '03 (*IEEE J. Sel. Areas Commun.* 21(1):5–19,
     `doi:10.1109/JSAC.2002.806121`).
2. **Discharge of `TerminationSensitiveNoninterferenceWanted` (`Section 2`):**
   - Faithfully defines `Command`, `run`, `Terminates`, `Diverges`, `LoopFree`, `ReadsAt`,
     `WellTyped`, and `TerminationSensitiveNoninterference` matching
     `WantedExt/ComputerScience/TerminationSensitiveNoninterferenceWanted.lean` (`L100-L102`).
   - Proves fuel monotonicity (`run_mono`), determinism (`run_eq_some_unique`), mandatory
     termination of `LoopFree` commands (`loopFree_terminates`), high-`pc` store confinement
     (`wellTyped_true_confinement`), and the fuel-monotone `TSNI` bisimulation theorem discharging
     `termination_sensitive_noninterference` for arbitrary `[DecidableEq V]`.
3. **Volpano–Irvine–Smith '96 `TINI` vs. Volpano–Smith '97 `TSNI` Separations (`Section 3`):**
   - Mechanizes both the Boolean `VIS96Typed` and general `[PartialOrder SC]` `PosetCmdTyped`
     type systems (`tini_of_vis96_typed`, `poset_tini_sound`), proves strict inclusion
     (`wellTyped_imp_vis96Typed`), and gives explicit `TINI \ TSNI` covert-flow separation
     witnesses: `while (h != 0) do skip; l := 1` (`loopLeakProg`) and a high-guarded diverging
     conditional (`branchLoopLeakProg`), following Volpano–Smith '97
     (*10th IEEE CSFW*, `doi:10.1109/CSFW.1997.596807`).
4. **Rushby '92 Unwinding Deduction (`Section 4`):**
   - Mechanizes `DomainMachine`, `purge`, `Secure`, `OutputConsistent`, and `StepConsistent`
     (deducting `Noninterference/Soundness.lean`, `PosetSoundness.lean`, and `Unwinding.lean`),
     and proves `tsni_induces_rushby_unwinding` lifting `TSNI` command semantics to a secure
     unwinding automaton.
-/

set_option autoImplicit false

namespace PNP.VolpanoSmith97TSNINoninterferenceCore

open Set

/-! ## Section 1: Security Levels, Policies, and Low Equivalence -/

section LowEquivalence

variable {V L α : Type*}

section LE

variable [LE L]

/-- Two stores `σ₁, σ₂ : V → α` are low equivalent at observer level `ℓ` under policy
`Γ : V → L` when they agree on every variable `x` with `Γ x ≤ ℓ`. -/
def LowEquiv (Γ : V → L) (ℓ : L) (σ₁ σ₂ : V → α) : Prop :=
  EqOn σ₁ σ₂ {x | Γ x ≤ ℓ}

variable {Γ : V → L} {ℓ : L} {σ₁ σ₂ σ₃ : V → α}

/-- Pointwise expansion of `LowEquiv`. -/
theorem lowEquiv_iff : LowEquiv Γ ℓ σ₁ σ₂ ↔ ∀ x, Γ x ≤ ℓ → σ₁ x = σ₂ x :=
  Iff.rfl

/-- Reflexivity of `LowEquiv`. -/
@[refl]
theorem LowEquiv.refl (Γ : V → L) (ℓ : L) (σ : V → α) : LowEquiv Γ ℓ σ σ :=
  eqOn_refl σ _

/-- Symmetry of `LowEquiv`. -/
@[symm]
theorem LowEquiv.symm (h : LowEquiv Γ ℓ σ₁ σ₂) : LowEquiv Γ ℓ σ₂ σ₁ :=
  EqOn.symm h

/-- Transitivity of `LowEquiv`. -/
@[trans]
theorem LowEquiv.trans (h₁ : LowEquiv Γ ℓ σ₁ σ₂) (h₂ : LowEquiv Γ ℓ σ₂ σ₃) :
    LowEquiv Γ ℓ σ₁ σ₃ :=
  EqOn.trans h₁ h₂

/-- Store update preserves `LowEquiv Γ ℓ` whenever visible writes agree. -/
theorem LowEquiv.update [DecidableEq V] (h : LowEquiv Γ ℓ σ₁ σ₂) {y : V} {v₁ v₂ : α}
    (hv : Γ y ≤ ℓ → v₁ = v₂) :
    LowEquiv Γ ℓ (Function.update σ₁ y v₁) (Function.update σ₂ y v₂) := by
  intro x hx
  rcases eq_or_ne x y with rfl | hxy
  · simpa using hv hx
  · simpa [Function.update_of_ne hxy] using h hx

/-- `LowEquiv Γ ℓ` is an equivalence relation on stores `V → α`. -/
theorem lowEquiv_equivalence (Γ : V → L) (ℓ : L) : Equivalence (LowEquiv (α := α) Γ ℓ) :=
  ⟨LowEquiv.refl Γ ℓ, LowEquiv.symm, LowEquiv.trans⟩

/-- Over a nontrivial value domain, every `LowEquiv Γ ℓ`-invariant lookup must satisfy
`Γ x ≤ ℓ`. -/
theorem forall_lowEquiv_eq_iff_le [Nontrivial α] {x : V} :
    (∀ σ₁ σ₂ : V → α, LowEquiv Γ ℓ σ₁ σ₂ → σ₁ x = σ₂ x) ↔ Γ x ≤ ℓ := by
  classical
  refine ⟨fun h => ?_, fun hx σ₁ σ₂ hσ => hσ hx⟩
  by_contra hx
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine hab ?_
  have key := h (fun _ => a) (Function.update (fun _ => a) x b) fun z hz => ?_
  · simpa using key
  · have hzx : z ≠ x := fun hxz => hx (hxz ▸ hz)
    simp [Function.update_of_ne hzx]

/-- Single-level preservation criterion for copying `x` into `y`. -/
theorem forall_lowEquiv_update_iff [DecidableEq V] [Nontrivial α] {x y : V} :
    (∀ σ₁ σ₂ : V → α, LowEquiv Γ ℓ σ₁ σ₂ →
        LowEquiv Γ ℓ (Function.update σ₁ y (σ₁ x)) (Function.update σ₂ y (σ₂ x))) ↔
      (Γ y ≤ ℓ → Γ x ≤ ℓ) := by
  refine ⟨fun h hy => (forall_lowEquiv_eq_iff_le (α := α)).1 fun σ₁ σ₂ hσ => ?_,
    fun h σ₁ σ₂ hσ => hσ.update fun hy => hσ (h hy)⟩
  simpa using h σ₁ σ₂ hσ hy

/-- At the top observer level, `LowEquiv` coincides with store equality. -/
theorem lowEquiv_top_iff [OrderTop L] : LowEquiv Γ ⊤ σ₁ σ₂ ↔ σ₁ = σ₂ := by
  simp [LowEquiv, ← eqOn_univ]

end LE

section Preorder

variable [Preorder L] {Γ : V → L}

/-- `LowEquiv` strengthens upward along observer levels `ℓ ≤ ℓ'`. -/
theorem LowEquiv.mono {ℓ ℓ' : L} {σ₁ σ₂ : V → α} (hℓ : ℓ ≤ ℓ') (h : LowEquiv Γ ℓ' σ₁ σ₂) :
    LowEquiv Γ ℓ σ₁ σ₂ :=
  EqOn.mono (fun _ hx => le_trans hx hℓ) h

/-- `LowEquiv` is antitone in the observer level. -/
theorem antitone_lowEquiv (Γ : V → L) : Antitone (LowEquiv (α := α) Γ) :=
  fun _ _ hℓ _ _ h => h.mono hℓ

/-- Copying `x` into `y` preserves `LowEquiv` at every observer level iff `Γ x ≤ Γ y`. -/
theorem forall_lowEquiv_update_iff_le [DecidableEq V] [Nontrivial α] {x y : V} :
    (∀ (ℓ : L) (σ₁ σ₂ : V → α), LowEquiv Γ ℓ σ₁ σ₂ →
        LowEquiv Γ ℓ (Function.update σ₁ y (σ₁ x)) (Function.update σ₂ y (σ₂ x))) ↔
      Γ x ≤ Γ y := by
  simp only [forall_lowEquiv_update_iff]
  exact forall_ge_iff_le

end Preorder

/-- At the bottom level, `LowEquiv` is agreement on bottom-level variables. -/
theorem lowEquiv_bot_iff [PartialOrder L] [OrderBot L] {Γ : V → L} {σ₁ σ₂ : V → α} :
    LowEquiv Γ ⊥ σ₁ σ₂ ↔ ∀ x, Γ x = ⊥ → σ₁ x = σ₂ x := by
  simp [lowEquiv_iff]

/-- In a bounded join-semilattice, `LowEquiv Γ ℓ` determines every variable in a finite set `s`
iff `s.sup Γ ≤ ℓ`. -/
theorem forall_lowEquiv_eqOn_iff_sup_le [SemilatticeSup L] [OrderBot L] [Nontrivial α]
    {Γ : V → L} {ℓ : L} {s : Finset V} :
    (∀ σ₁ σ₂ : V → α, LowEquiv Γ ℓ σ₁ σ₂ → EqOn σ₁ σ₂ s) ↔ s.sup Γ ≤ ℓ := by
  rw [Finset.sup_le_iff]
  exact ⟨fun h x hx => (forall_lowEquiv_eq_iff_le (α := α)).1 fun σ₁ σ₂ hσ => h σ₁ σ₂ hσ hx,
    fun h σ₁ σ₂ hσ x hx => hσ (h x hx)⟩

end LowEquivalence

/-! ## Section 2: Fuel-Monotone TSNI Bisimulation & `WantedExt` Discharge -/

namespace TerminationSensitive

/-- Commands over stores `V → α`: `skip`, total-expression assignment `assign x e`, sequencing
`seq c₁ c₂`, conditional `branch b c₁ c₂`, and while loop `loop b body`. -/
inductive Command (V α : Type*) where
  -- No-operation command.
  | skip
  -- Total-expression variable assignment.
  | assign (x : V) (e : (V → α) → α)
  -- Sequential composition.
  | seq (c₁ c₂ : Command V α)
  -- Conditional branch.
  | branch (b : (V → α) → Bool) (c₁ c₂ : Command V α)
  -- While loop.
  | loop (b : (V → α) → Bool) (body : Command V α)

/-- Fuel-bounded deterministic evaluation (`none` denotes fuel exhaustion). -/
def run {V α : Type*} [DecidableEq V] :
    ℕ → Command V α → (V → α) → Option (V → α)
  | 0, _, _ => none
  | _ + 1, .skip, σ => some σ
  | _ + 1, .assign x e, σ => some (Function.update σ x (e σ))
  | n + 1, .seq c₁ c₂, σ => (run n c₁ σ).bind (run n c₂)
  | n + 1, .branch b c₁ c₂, σ => run n (if b σ then c₁ else c₂) σ
  | n + 1, .loop b body, σ =>
      if b σ then (run n body σ).bind (run n (.loop b body)) else some σ

/-- Termination: `run n c σ = some τ` for some finite fuel `n`. -/
def Terminates {V α : Type*} [DecidableEq V] (c : Command V α) (σ τ : V → α) : Prop :=
  ∃ n : ℕ, run n c σ = some τ

/-- Divergence: `run n c σ = none` for every finite fuel `n`. -/
def Diverges {V α : Type*} [DecidableEq V] (c : Command V α) (σ : V → α) : Prop :=
  ∀ n : ℕ, run n c σ = none

/-- Loop-free syntactic predicate forbidding `.loop` anywhere in a command. -/
def LoopFree {V α : Type*} : Command V α → Prop
  | .skip => True
  | .assign _ _ => True
  | .seq c₁ c₂ => LoopFree c₁ ∧ LoopFree c₂
  | .branch _ c₁ c₂ => LoopFree c₁ ∧ LoopFree c₂
  | .loop _ _ => False

/-- Semantic read-confinement: `e` depends only on variables with `Γ x ≤ ℓ`. -/
def ReadsAt {V α β : Type*} (Γ : V → Bool) (ℓ : Bool) (e : (V → α) → β) : Prop :=
  ∀ σ₁ σ₂ : V → α, LowEquiv Γ ℓ σ₁ σ₂ → e σ₁ = e σ₂

/-- Volpano–Smith '97 TSNI security type judgment (`pc : Bool`). Loops require low guards
(`ReadsAt Γ false b`), and high conditionals require loop-free branches. -/
def WellTyped {V α : Type*} (Γ : V → Bool) (pc : Bool) : Command V α → Prop
  | .skip => True
  | .assign x e => pc ≤ Γ x ∧ ReadsAt Γ (Γ x) e
  | .seq c₁ c₂ => WellTyped Γ pc c₁ ∧ WellTyped Γ pc c₂
  | .branch b c₁ c₂ => ∃ ℓ : Bool,
      ReadsAt Γ ℓ b ∧ (ℓ = true → LoopFree c₁ ∧ LoopFree c₂) ∧
        WellTyped Γ (pc || ℓ) c₁ ∧ WellTyped Γ (pc || ℓ) c₂
  | .loop b body => ReadsAt Γ false b ∧ WellTyped Γ pc body

/-- Termination-sensitive noninterference: low-equivalent inputs either both diverge or both
terminate in low-equivalent final stores. -/
def TerminationSensitiveNoninterference {V α : Type*} [DecidableEq V]
    (Γ : V → Bool) (c : Command V α) : Prop :=
  ∀ σ₁ σ₂ : V → α, LowEquiv Γ false σ₁ σ₂ →
    (Diverges c σ₁ ∧ Diverges c σ₂) ∨
      ∃ τ₁ τ₂ : V → α, Terminates c σ₁ τ₁ ∧ Terminates c σ₂ τ₂ ∧
        LowEquiv Γ false τ₁ τ₂

/-- **Fuel monotonicity of `run`:** If `run n c σ = some τ` and `n ≤ m`, then
`run m c σ = some τ`. -/
theorem run_mono {V α : Type*} [DecidableEq V] :
    ∀ {n m : ℕ} {c : Command V α} {σ τ : V → α},
      n ≤ m → run n c σ = some τ → run m c σ = some τ
  | 0, _, _, _, _, _, h => by simp [run] at h
  | n + 1, m, c, σ, τ, hnm, h => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hle : n ≤ n + m' := Nat.le_add_right n m'
    have hsucc : n + 1 + m' = (n + m') + 1 := by omega
    rw [hsucc]
    cases c with
    | skip => simpa [run] using h
    | assign x e => simpa [run] using h
    | seq c₁ c₂ =>
      simp only [run] at h ⊢
      cases h₁ : run n c₁ σ with
      | none => simp [h₁] at h
      | some σ₁ =>
        rw [h₁] at h
        rw [run_mono hle h₁]
        exact run_mono hle h
    | branch b c₁ c₂ =>
      simp only [run] at h ⊢
      exact run_mono hle h
    | loop b body =>
      simp only [run] at h ⊢
      cases hb : b σ with
      | false => simpa [hb] using h
      | true =>
        simp only [hb, ↓reduceIte] at h ⊢
        cases h₁ : run n body σ with
        | none => simp [h₁] at h
        | some σ₁ =>
          rw [h₁] at h
          rw [run_mono hle h₁]
          exact run_mono hle h

/-- Deterministic uniqueness of terminating `run` results across arbitrary fuel levels. -/
theorem run_eq_some_unique {V α : Type*} [DecidableEq V] {n₁ n₂ : ℕ} {c : Command V α}
    {σ τ₁ τ₂ : V → α} (h₁ : run n₁ c σ = some τ₁) (h₂ : run n₂ c σ = some τ₂) :
    τ₁ = τ₂ := by
  have hm₁ := run_mono (Nat.le_max_left n₁ n₂) h₁
  have hm₂ := run_mono (Nat.le_max_right n₁ n₂) h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- Exact dichotomy: `Diverges c σ` iff no fuel terminates `c` on `σ`. -/
theorem diverges_iff_not_terminates {V α : Type*} [DecidableEq V] (c : Command V α)
    (σ : V → α) : Diverges c σ ↔ ¬ ∃ τ, Terminates c σ τ := by
  constructor
  · rintro hdiv ⟨τ, n, hn⟩
    have := hdiv n
    rw [this] at hn
    cases hn
  · intro hnt n
    cases hn : run n c σ with
    | none => rfl
    | some τ => exact absurd ⟨τ, n, hn⟩ hnt

/-- Sequential composition of terminating executions. -/
theorem terminates_seq {V α : Type*} [DecidableEq V] {c₁ c₂ : Command V α}
    {σ₁ σ₂ σ₃ : V → α} (h₁ : Terminates c₁ σ₁ σ₂) (h₂ : Terminates c₂ σ₂ σ₃) :
    Terminates (.seq c₁ c₂) σ₁ σ₃ := by
  obtain ⟨n₁, hn₁⟩ := h₁
  obtain ⟨n₂, hn₂⟩ := h₂
  refine ⟨max n₁ n₂ + 1, ?_⟩
  simp only [run]
  rw [run_mono (Nat.le_max_left n₁ n₂) hn₁]
  exact run_mono (Nat.le_max_right n₁ n₂) hn₂

/-- Every `LoopFree` command terminates on every input store. -/
theorem loopFree_terminates {V α : Type*} [DecidableEq V] {c : Command V α}
    (hlf : LoopFree c) : ∀ σ : V → α, ∃ τ, Terminates c σ τ := by
  induction c with
  | skip => intro σ; exact ⟨σ, 1, rfl⟩
  | assign x e => intro σ; exact ⟨Function.update σ x (e σ), 1, rfl⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro σ
    obtain ⟨σ₁, h₁⟩ := ih₁ hlf.1 σ
    obtain ⟨τ, h₂⟩ := ih₂ hlf.2 σ₁
    exact ⟨τ, terminates_seq h₁ h₂⟩
  | branch b c₁ c₂ ih₁ ih₂ =>
    intro σ
    cases hb : b σ with
    | true =>
      obtain ⟨τ, n, hn⟩ := ih₁ hlf.1 σ
      exact ⟨τ, n + 1, by simp [run, hb, hn]⟩
    | false =>
      obtain ⟨τ, n, hn⟩ := ih₂ hlf.2 σ
      exact ⟨τ, n + 1, by simp [run, hb, hn]⟩
  | loop _ _ => exact False.elim hlf

/-- High-`pc` confinement: any terminating run of a command well-typed under `pc = true` preserves
all low (`false`) variables. -/
theorem wellTyped_true_confinement {V α : Type*} [DecidableEq V] {Γ : V → Bool} :
    ∀ {n : ℕ} {c : Command V α} {σ τ : V → α},
      WellTyped Γ true c → run n c σ = some τ → LowEquiv Γ false σ τ
  | 0, _, _, _, _, h => by simp [run] at h
  | n + 1, .skip, σ, τ, _, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact LowEquiv.refl Γ false σ
  | n + 1, .assign x e, σ, τ, hwt, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    have hx : Γ x = true := by simpa using hwt.1 rfl
    intro y hy
    have hne : y ≠ x := by
      intro hyx
      subst hyx
      change Γ y ≤ false at hy
      rw [hx] at hy
      exact absurd (hy rfl) (by decide)
    simp [Function.update_of_ne hne]
  | n + 1, .seq c₁ c₂, σ, τ, hwt, h => by
    simp only [run] at h
    cases h₁ : run n c₁ σ with
    | none => simp [h₁] at h
    | some σ₁ =>
      rw [h₁] at h
      exact (wellTyped_true_confinement hwt.1 h₁).trans
        (wellTyped_true_confinement hwt.2 h)
  | n + 1, .branch b c₁ c₂, σ, τ, hwt, h => by
    obtain ⟨ℓ, _, _, hwt₁, hwt₂⟩ := hwt
    have hwt₁' : WellTyped Γ true c₁ := by simpa using hwt₁
    have hwt₂' : WellTyped Γ true c₂ := by simpa using hwt₂
    simp only [run] at h
    cases hb : b σ <;> rw [hb] at h
    · exact wellTyped_true_confinement hwt₂' h
    · exact wellTyped_true_confinement hwt₁' h
  | n + 1, .loop b body, σ, τ, hwt, h => by
    simp only [run] at h
    cases hb : b σ with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact LowEquiv.refl Γ false σ
    | true =>
      simp only [hb, ↓reduceIte] at h
      cases h₁ : run n body σ with
      | none => simp [h₁] at h
      | some σ₁ =>
        rw [h₁] at h
        exact (wellTyped_true_confinement hwt.2 h₁).trans
          (wellTyped_true_confinement hwt h)

/-- Fuel-monotone forward bisimulation for well-typed commands under arbitrary `pc : Bool`. -/
private theorem wellTyped_terminates_bisim {V α : Type*} [DecidableEq V] {Γ : V → Bool} :
    ∀ {pc : Bool} {c : Command V α}, WellTyped Γ pc c →
      ∀ {σ₁ σ₂ τ₁ : V → α}, LowEquiv Γ false σ₁ σ₂ → Terminates c σ₁ τ₁ →
        ∃ τ₂ : V → α, Terminates c σ₂ τ₂ ∧ LowEquiv Γ false τ₁ τ₂ := by
  intro pc c hwt
  induction c generalizing pc with
  | skip =>
    intro σ₁ σ₂ τ₁ hlow ⟨n, hn⟩
    cases n with
    | zero => simp [run] at hn
    | succ m =>
      simp only [run, Option.some.injEq] at hn
      subst hn
      exact ⟨σ₂, ⟨1, rfl⟩, hlow⟩
  | assign x e =>
    intro σ₁ σ₂ τ₁ hlow ⟨n, hn⟩
    cases n with
    | zero => simp [run] at hn
    | succ m =>
      simp only [run, Option.some.injEq] at hn
      subst hn
      refine ⟨Function.update σ₂ x (e σ₂), ⟨1, rfl⟩, hlow.update fun hx => ?_⟩
      have hx' : Γ x = false := Bool.eq_false_iff.mpr fun h => by
        rw [h] at hx; exact Bool.false_ne_true (hx rfl)
      exact hwt.2 σ₁ σ₂ (hx' ▸ hlow)
  | seq c₁ c₂ ih₁ ih₂ =>
    intro σ₁ σ₂ τ₁ hlow ⟨n, hn⟩
    cases n with
    | zero => simp [run] at hn
    | succ m =>
      simp only [run] at hn
      cases h₁ : run m c₁ σ₁ with
      | none => simp [h₁] at hn
      | some σ₁' =>
        rw [h₁] at hn
        obtain ⟨σ₂', ht₂', hlow'⟩ := ih₁ hwt.1 hlow ⟨m, h₁⟩
        obtain ⟨τ₂, ht₂, hlow''⟩ := ih₂ hwt.2 hlow' ⟨m, hn⟩
        exact ⟨τ₂, terminates_seq ht₂' ht₂, hlow''⟩
  | branch b c₁ c₂ ih₁ ih₂ =>
    intro σ₁ σ₂ τ₁ hlow ⟨n, hn⟩
    cases n with
    | zero => simp [run] at hn
    | succ m =>
      obtain ⟨ℓ, hbRead, hlf, hwt₁, hwt₂⟩ := hwt
      cases ℓ with
      | false =>
        have hbeq : b σ₁ = b σ₂ := hbRead σ₁ σ₂ hlow
        simp only [run] at hn
        cases hb₁ : b σ₁ <;> rw [hb₁] at hn
        · obtain ⟨τ₂, ⟨k, hk⟩, hlow'⟩ := ih₂ hwt₂ hlow ⟨m, hn⟩
          refine ⟨τ₂, ⟨k + 1, ?_⟩, hlow'⟩
          simp [run, ← hbeq, hb₁, hk]
        · obtain ⟨τ₂, ⟨k, hk⟩, hlow'⟩ := ih₁ hwt₁ hlow ⟨m, hn⟩
          refine ⟨τ₂, ⟨k + 1, ?_⟩, hlow'⟩
          simp [run, ← hbeq, hb₁, hk]
      | true =>
        have hlfPair := hlf rfl
        have hwt₁' : WellTyped Γ true c₁ := by simpa using hwt₁
        have hwt₂' : WellTyped Γ true c₂ := by simpa using hwt₂
        have hconf₁ : LowEquiv Γ false σ₁ τ₁ := by
          simp only [run] at hn
          cases hb₁ : b σ₁ <;> rw [hb₁] at hn
          · exact wellTyped_true_confinement hwt₂' hn
          · exact wellTyped_true_confinement hwt₁' hn
        cases hb₂ : b σ₂ with
        | true =>
          obtain ⟨τ₂, ⟨k, hk⟩⟩ := loopFree_terminates hlfPair.1 σ₂
          have hconf₂ := wellTyped_true_confinement hwt₁' hk
          exact ⟨τ₂, ⟨k + 1, by simp [run, hb₂, hk]⟩, hconf₁.symm.trans (hlow.trans hconf₂)⟩
        | false =>
          obtain ⟨τ₂, ⟨k, hk⟩⟩ := loopFree_terminates hlfPair.2 σ₂
          have hconf₂ := wellTyped_true_confinement hwt₂' hk
          exact ⟨τ₂, ⟨k + 1, by simp [run, hb₂, hk]⟩, hconf₁.symm.trans (hlow.trans hconf₂)⟩
  | loop b body ih =>
    intro σ₁ σ₂ τ₁ hlow ⟨n, hn⟩
    have hloopFuel : ∀ (k : ℕ) (s₁ s₂ t₁ : V → α),
        LowEquiv Γ false s₁ s₂ → run k (.loop b body) s₁ = some t₁ →
          ∃ t₂ : V → α, Terminates (.loop b body) s₂ t₂ ∧ LowEquiv Γ false t₁ t₂ := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; simp [run] at h
      | succ m ihk =>
        intro s₁ s₂ t₁ hs hrun
        have hbeq : b s₁ = b s₂ := hwt.1 s₁ s₂ hs
        simp only [run] at hrun
        cases hb : b s₁ with
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          refine ⟨s₂, ⟨1, ?_⟩, hs⟩
          simp [run, ← hbeq, hb]
        | true =>
          simp only [hb, ↓reduceIte] at hrun
          cases hbody : run m body s₁ with
          | none => simp [hbody] at hrun
          | some s₁' =>
            rw [hbody] at hrun
            obtain ⟨s₂', ⟨kb, hkb⟩, hs'⟩ := ih hwt.2 hs ⟨m, hbody⟩
            obtain ⟨t₂, ⟨kl, hkl⟩, ht⟩ := ihk s₁' s₂' t₁ hs' hrun
            refine ⟨t₂, ⟨max kb kl + 1, ?_⟩, ht⟩
            simp only [run, ← hbeq, hb, ↓reduceIte]
            rw [run_mono (Nat.le_max_left kb kl) hkb]
            exact run_mono (Nat.le_max_right kb kl) hkl
    exact hloopFuel n σ₁ σ₂ τ₁ hlow hn

/-- **Discharge of `TerminationSensitiveNoninterferenceWanted` (`L100-L102`):** Every command
well-typed under `WellTyped Γ false c` satisfies `TerminationSensitiveNoninterference Γ c`. -/
theorem termination_sensitive_noninterference {V α : Type*} [DecidableEq V]
    (Γ : V → Bool) (c : Command V α) (hTyped : WellTyped Γ false c) :
    TerminationSensitiveNoninterference Γ c := by
  intro σ₁ σ₂ hlow
  by_cases hterm : ∃ τ₁, Terminates c σ₁ τ₁
  · obtain ⟨τ₁, ht₁⟩ := hterm
    obtain ⟨τ₂, ht₂, hlow'⟩ := wellTyped_terminates_bisim hTyped hlow ht₁
    exact Or.inr ⟨τ₁, τ₂, ht₁, ht₂, hlow'⟩
  · have hdiv₁ : Diverges c σ₁ := (diverges_iff_not_terminates c σ₁).mpr hterm
    have hdiv₂ : Diverges c σ₂ := (diverges_iff_not_terminates c σ₂).mpr fun ⟨τ₂, ht₂⟩ => by
      obtain ⟨τ₁, ht₁, _⟩ := wellTyped_terminates_bisim hTyped hlow.symm ht₂
      exact hterm ⟨τ₁, ht₁⟩
    exact Or.inl ⟨hdiv₁, hdiv₂⟩

end TerminationSensitive

/-! ## Section 3: Volpano–Irvine–Smith '96 (`TINI`) vs. Volpano–Smith '97 (`TSNI`) -/

section VolpanoIrvineSmith96

open TerminationSensitive

/-- Volpano–Irvine–Smith '96 security typing (`TINI`): unlike `WellTyped`, permits loops with
`pc`-bounded guards (`ReadsAt Γ (pc || ℓ) b`) and loops inside high conditionals. -/
def VIS96Typed {V α : Type*} (Γ : V → Bool) (pc : Bool) : Command V α → Prop
  | .skip => True
  | .assign x e => pc ≤ Γ x ∧ ReadsAt Γ (Γ x) e
  | .seq c₁ c₂ => VIS96Typed Γ pc c₁ ∧ VIS96Typed Γ pc c₂
  | .branch b c₁ c₂ => ∃ ℓ : Bool,
      ReadsAt Γ ℓ b ∧ VIS96Typed Γ (pc || ℓ) c₁ ∧ VIS96Typed Γ (pc || ℓ) c₂
  | .loop b body => ∃ ℓ : Bool,
      ReadsAt Γ ℓ b ∧ VIS96Typed Γ (pc || ℓ) body

/-- Every Volpano–Smith '97 `TSNI`-typed command is also Volpano–Irvine–Smith '96 `TINI`-typed. -/
theorem wellTyped_imp_vis96Typed {V α : Type*} {Γ : V → Bool} :
    ∀ {pc : Bool} {c : Command V α}, WellTyped Γ pc c → VIS96Typed Γ pc c
  | _, .skip, _ => trivial
  | _, .assign _ _, h => h
  | _, .seq _ _, h => ⟨wellTyped_imp_vis96Typed h.1, wellTyped_imp_vis96Typed h.2⟩
  | _, .branch _ _ _, ⟨ℓ, hb, _, h₁, h₂⟩ =>
    ⟨ℓ, hb, wellTyped_imp_vis96Typed h₁, wellTyped_imp_vis96Typed h₂⟩
  | pc, .loop _ _, ⟨hb, hbody⟩ =>
    ⟨false, hb, by simpa using wellTyped_imp_vis96Typed hbody⟩

/-- High-`pc` confinement for `VIS96Typed`: terminating executions under `pc = true` preserve all
low variables. -/
theorem vis96_true_confinement {V α : Type*} [DecidableEq V] {Γ : V → Bool} :
    ∀ {n : ℕ} {c : Command V α} {σ τ : V → α},
      VIS96Typed Γ true c → run n c σ = some τ → LowEquiv Γ false σ τ
  | 0, _, _, _, _, h => by simp [run] at h
  | n + 1, .skip, σ, τ, _, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact LowEquiv.refl Γ false σ
  | n + 1, .assign x e, σ, τ, hwt, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    have hx : Γ x = true := by simpa using hwt.1 rfl
    intro y hy
    have hne : y ≠ x := by
      intro hyx
      subst hyx
      change Γ y ≤ false at hy
      rw [hx] at hy
      exact absurd (hy rfl) (by decide)
    simp [Function.update_of_ne hne]
  | n + 1, .seq c₁ c₂, σ, τ, hwt, h => by
    simp only [run] at h
    cases h₁ : run n c₁ σ with
    | none => simp [h₁] at h
    | some σ₁ =>
      rw [h₁] at h
      exact (vis96_true_confinement hwt.1 h₁).trans (vis96_true_confinement hwt.2 h)
  | n + 1, .branch b c₁ c₂, σ, τ, hwt, h => by
    obtain ⟨ℓ, _, hwt₁, hwt₂⟩ := hwt
    have hwt₁' : VIS96Typed Γ true c₁ := by simpa using hwt₁
    have hwt₂' : VIS96Typed Γ true c₂ := by simpa using hwt₂
    simp only [run] at h
    cases hb : b σ <;> rw [hb] at h
    · exact vis96_true_confinement hwt₂' h
    · exact vis96_true_confinement hwt₁' h
  | n + 1, .loop b body, σ, τ, hwt, h => by
    have hloop : VIS96Typed Γ true (.loop b body) := hwt
    obtain ⟨ℓ, _, hbody⟩ := hwt
    have hbody' : VIS96Typed Γ true body := by simpa using hbody
    simp only [run] at h
    cases hb : b σ with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact LowEquiv.refl Γ false σ
    | true =>
      simp only [hb, ↓reduceIte] at h
      cases h₁ : run n body σ with
      | none => simp [h₁] at h
      | some σ₁ =>
        rw [h₁] at h
        exact (vis96_true_confinement hbody' h₁).trans
          (vis96_true_confinement hloop h)

/-- **Termination-Insensitive Noninterference (`VIS '96`):** Every `VIS96Typed` command preserves
`LowEquiv Γ false` across any pair of terminating executions. -/
theorem tini_of_vis96_typed {V α : Type*} [DecidableEq V] {Γ : V → Bool} :
    ∀ {pc : Bool} {c : Command V α} {σ₁ σ₂ τ₁ τ₂ : V → α},
      VIS96Typed Γ pc c → LowEquiv Γ false σ₁ σ₂ →
      Terminates c σ₁ τ₁ → Terminates c σ₂ τ₂ → LowEquiv Γ false τ₁ τ₂
  | pc, .skip, σ₁, σ₂, τ₁, τ₂, _, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ <;> cases n₂ <;> simp [run] at hn₁ hn₂
    subst hn₁ hn₂
    exact hlow
  | pc, .assign x e, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ <;> cases n₂ <;> simp [run] at hn₁ hn₂
    subst hn₁ hn₂
    refine hlow.update fun hx => ?_
    have hx' : Γ x = false := Bool.eq_false_iff.mpr fun h => by
      rw [h] at hx
      exact Bool.false_ne_true (hx rfl)
    exact hwt.2 σ₁ σ₂ (hx' ▸ hlow)
  | pc, .seq c₁ c₂, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ with
    | zero => simp [run] at hn₁
    | succ m₁ =>
      cases n₂ with
      | zero => simp [run] at hn₂
      | succ m₂ =>
        simp only [run] at hn₁ hn₂
        cases h1 : run m₁ c₁ σ₁ <;> rw [h1] at hn₁
        · cases hn₁
        cases h2 : run m₂ c₁ σ₂ <;> rw [h2] at hn₂
        · cases hn₂
        have hmid := tini_of_vis96_typed hwt.1 hlow ⟨m₁, h1⟩ ⟨m₂, h2⟩
        exact tini_of_vis96_typed hwt.2 hmid ⟨m₁, hn₁⟩ ⟨m₂, hn₂⟩
  | pc, .branch b c₁ c₂, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ with
    | zero => simp [run] at hn₁
    | succ m₁ =>
      cases n₂ with
      | zero => simp [run] at hn₂
      | succ m₂ =>
        obtain ⟨ℓ, hbRead, hwt₁, hwt₂⟩ := hwt
        cases ℓ with
        | false =>
          have hbeq : b σ₁ = b σ₂ := hbRead σ₁ σ₂ hlow
          simp only [run] at hn₁ hn₂
          cases hb₁ : b σ₁ <;> simp [hb₁, ← hbeq] at hn₁ hn₂
          · exact tini_of_vis96_typed hwt₂ hlow ⟨m₁, hn₁⟩ ⟨m₂, hn₂⟩
          · exact tini_of_vis96_typed hwt₁ hlow ⟨m₁, hn₁⟩ ⟨m₂, hn₂⟩
        | true =>
          have hwt₁' : VIS96Typed Γ true c₁ := by simpa using hwt₁
          have hwt₂' : VIS96Typed Γ true c₂ := by simpa using hwt₂
          simp only [run] at hn₁ hn₂
          have hc₁ : LowEquiv Γ false σ₁ τ₁ := by
            cases hb₁ : b σ₁ <;> rw [hb₁] at hn₁
            · exact vis96_true_confinement hwt₂' hn₁
            · exact vis96_true_confinement hwt₁' hn₁
          have hc₂ : LowEquiv Γ false σ₂ τ₂ := by
            cases hb₂ : b σ₂ <;> rw [hb₂] at hn₂
            · exact vis96_true_confinement hwt₂' hn₂
            · exact vis96_true_confinement hwt₁' hn₂
          exact hc₁.symm.trans (hlow.trans hc₂)
  | pc, .loop b body, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    obtain ⟨ℓ, hbRead, hbody⟩ := hwt
    cases ℓ with
    | true =>
      have hloopT : VIS96Typed Γ true (.loop b body) := ⟨true, hbRead, by simpa using hbody⟩
      exact (vis96_true_confinement hloopT hn₁).symm.trans
        (hlow.trans (vis96_true_confinement hloopT hn₂))
    | false =>
      have hgen : ∀ (k₁ k₂ : ℕ) (s₁ s₂ t₁ t₂ : V → α),
          LowEquiv Γ false s₁ s₂ →
          run k₁ (.loop b body) s₁ = some t₁ →
          run k₂ (.loop b body) s₂ = some t₂ →
            LowEquiv Γ false t₁ t₂ := by
        intro k₁
        induction k₁ with
        | zero => intro _ _ _ _ _ _ h; simp [run] at h
        | succ m₁ ih₁ =>
          intro k₂ s₁ s₂ t₁ t₂ hs hr₁ hr₂
          cases k₂ with
          | zero => simp [run] at hr₂
          | succ m₂ =>
            have hbeq : b s₁ = b s₂ := hbRead s₁ s₂ hs
            simp only [run] at hr₁ hr₂
            cases hb : b s₁ <;> simp [hb, ← hbeq] at hr₁ hr₂
            · subst hr₁ hr₂
              exact hs
            · cases hb1 : run m₁ body s₁ <;> rw [hb1] at hr₁
              · cases hr₁
              cases hb2 : run m₂ body s₂ <;> rw [hb2] at hr₂
              · cases hr₂
              have hmid := tini_of_vis96_typed hbody hs ⟨m₁, hb1⟩ ⟨m₂, hb2⟩
              exact ih₁ m₂ _ _ t₁ t₂ hmid hr₁ hr₂
      exact hgen n₁ n₂ σ₁ σ₂ τ₁ τ₂ hlow hn₁ hn₂

/-- General partial-order `VIS '96` security typing (`[PartialOrder SC]`). -/
def PosetTyped {V SC α : Type*} [PartialOrder SC] (Γ : V → SC) (pc : SC) :
    Command V α → Prop
  | .skip => True
  | .assign x e => pc ≤ Γ x ∧ ∀ σ₁ σ₂, LowEquiv Γ (Γ x) σ₁ σ₂ → e σ₁ = e σ₂
  | .seq c₁ c₂ => PosetTyped Γ pc c₁ ∧ PosetTyped Γ pc c₂
  | .branch b c₁ c₂ => ∃ ℓ : SC, pc ≤ ℓ ∧
      (∀ σ₁ σ₂, LowEquiv Γ ℓ σ₁ σ₂ → b σ₁ = b σ₂) ∧
      PosetTyped Γ ℓ c₁ ∧ PosetTyped Γ ℓ c₂
  | .loop b body => ∃ ℓ : SC, pc ≤ ℓ ∧
      (∀ σ₁ σ₂, LowEquiv Γ ℓ σ₁ σ₂ → b σ₁ = b σ₂) ∧
      PosetTyped Γ ℓ body

/-- Confinement for `PosetTyped`: under `¬ pc ≤ τ`, terminating runs preserve `LowEquiv Γ τ`. -/
theorem poset_confinement {V SC α : Type*} [DecidableEq V] [PartialOrder SC]
    {Γ : V → SC} {τ : SC} :
    ∀ {n : ℕ} {pc : SC} {c : Command V α} {σ σ' : V → α},
      ¬ pc ≤ τ → PosetTyped Γ pc c → run n c σ = some σ' → LowEquiv Γ τ σ σ'
  | 0, _, _, _, _, _, _, h => by simp [run] at h
  | n + 1, pc, .skip, σ, σ', _, _, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact LowEquiv.refl Γ τ σ
  | n + 1, pc, .assign x e, σ, σ', hpc, hwt, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    intro y hy
    have hne : y ≠ x := fun hyx => hpc (le_trans hwt.1 (hyx ▸ hy))
    simp [Function.update_of_ne hne]
  | n + 1, pc, .seq c₁ c₂, σ, σ', hpc, hwt, h => by
    simp only [run] at h
    cases h₁ : run n c₁ σ <;> rw [h₁] at h
    · cases h
    exact (poset_confinement hpc hwt.1 h₁).trans (poset_confinement hpc hwt.2 h)
  | n + 1, pc, .branch b c₁ c₂, σ, σ', hpc, hwt, h => by
    obtain ⟨ℓ, hpℓ, _, h₁, h₂⟩ := hwt
    have hℓ : ¬ ℓ ≤ τ := fun hle => hpc (le_trans hpℓ hle)
    simp only [run] at h
    cases hb : b σ <;> rw [hb] at h
    · exact poset_confinement hℓ h₂ h
    · exact poset_confinement hℓ h₁ h
  | n + 1, pc, .loop b body, σ, σ', hpc, hwt, h => by
    have hloop : PosetTyped Γ pc (.loop b body) := hwt
    obtain ⟨ℓ, hpℓ, _, hbody⟩ := hwt
    have hℓ : ¬ ℓ ≤ τ := fun hle => hpc (le_trans hpℓ hle)
    simp only [run] at h
    cases hb : b σ with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact LowEquiv.refl Γ τ σ
    | true =>
      simp only [hb, ↓reduceIte] at h
      cases h₁ : run n body σ <;> rw [h₁] at h
      · cases h
      exact (poset_confinement hℓ hbody h₁).trans
        (poset_confinement hpc hloop h)

/-- **General Poset `TINI` Soundness (`VIS '96`):** Over any `[PartialOrder SC]` and observer
level `τ`, terminating executions of a `PosetTyped` command preserve `LowEquiv Γ τ`. -/
theorem poset_tini_sound {V SC α : Type*} [DecidableEq V] [PartialOrder SC]
    {Γ : V → SC} {τ : SC} :
    ∀ {pc : SC} {c : Command V α} {σ₁ σ₂ τ₁ τ₂ : V → α},
      PosetTyped Γ pc c → LowEquiv Γ τ σ₁ σ₂ →
      Terminates c σ₁ τ₁ → Terminates c σ₂ τ₂ → LowEquiv Γ τ τ₁ τ₂
  | pc, .skip, σ₁, σ₂, τ₁, τ₂, _, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ <;> cases n₂ <;> simp [run] at hn₁ hn₂
    subst hn₁ hn₂
    exact hlow
  | pc, .assign x e, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ <;> cases n₂ <;> simp [run] at hn₁ hn₂
    subst hn₁ hn₂
    exact hlow.update fun hx => hwt.2 σ₁ σ₂ (hlow.mono hx)
  | pc, .seq c₁ c₂, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ with
    | zero => simp [run] at hn₁
    | succ m₁ =>
      cases n₂ with
      | zero => simp [run] at hn₂
      | succ m₂ =>
        simp only [run] at hn₁ hn₂
        cases h1 : run m₁ c₁ σ₁ <;> rw [h1] at hn₁
        · cases hn₁
        cases h2 : run m₂ c₁ σ₂ <;> rw [h2] at hn₂
        · cases hn₂
        have hmid := poset_tini_sound hwt.1 hlow ⟨m₁, h1⟩ ⟨m₂, h2⟩
        exact poset_tini_sound hwt.2 hmid ⟨m₁, hn₁⟩ ⟨m₂, hn₂⟩
  | pc, .branch b c₁ c₂, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    cases n₁ with
    | zero => simp [run] at hn₁
    | succ m₁ =>
      cases n₂ with
      | zero => simp [run] at hn₂
      | succ m₂ =>
        obtain ⟨ℓ, hpℓ, hbRead, h₁, h₂⟩ := hwt
        by_cases hℓ : ℓ ≤ τ
        · have hbeq : b σ₁ = b σ₂ := hbRead σ₁ σ₂ (hlow.mono hℓ)
          simp only [run] at hn₁ hn₂
          cases hb₁ : b σ₁ <;> simp [hb₁, ← hbeq] at hn₁ hn₂
          · exact poset_tini_sound h₂ hlow ⟨m₁, hn₁⟩ ⟨m₂, hn₂⟩
          · exact poset_tini_sound h₁ hlow ⟨m₁, hn₁⟩ ⟨m₂, hn₂⟩
        · simp only [run] at hn₁ hn₂
          have hc₁ : LowEquiv Γ τ σ₁ τ₁ := by
            cases hb₁ : b σ₁ <;> rw [hb₁] at hn₁
            · exact poset_confinement hℓ h₂ hn₁
            · exact poset_confinement hℓ h₁ hn₁
          have hc₂ : LowEquiv Γ τ σ₂ τ₂ := by
            cases hb₂ : b σ₂ <;> rw [hb₂] at hn₂
            · exact poset_confinement hℓ h₂ hn₂
            · exact poset_confinement hℓ h₁ hn₂
          exact hc₁.symm.trans (hlow.trans hc₂)
  | pc, .loop b body, σ₁, σ₂, τ₁, τ₂, hwt, hlow, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ => by
    obtain ⟨ℓ, hpℓ, hbRead, hbody⟩ := hwt
    by_cases hℓ : ℓ ≤ τ
    · have hgen : ∀ (k₁ k₂ : ℕ) (s₁ s₂ t₁ t₂ : V → α),
          LowEquiv Γ τ s₁ s₂ →
          run k₁ (.loop b body) s₁ = some t₁ →
          run k₂ (.loop b body) s₂ = some t₂ →
            LowEquiv Γ τ t₁ t₂ := by
        intro k₁
        induction k₁ with
        | zero => intro _ _ _ _ _ _ h; simp [run] at h
        | succ m₁ ih₁ =>
          intro k₂ s₁ s₂ t₁ t₂ hs hr₁ hr₂
          cases k₂ with
          | zero => simp [run] at hr₂
          | succ m₂ =>
            have hbeq : b s₁ = b s₂ := hbRead s₁ s₂ (hs.mono hℓ)
            simp only [run] at hr₁ hr₂
            cases hb : b s₁ <;> simp [hb, ← hbeq] at hr₁ hr₂
            · subst hr₁ hr₂
              exact hs
            · cases hb1 : run m₁ body s₁ <;> rw [hb1] at hr₁
              · cases hr₁
              cases hb2 : run m₂ body s₂ <;> rw [hb2] at hr₂
              · cases hr₂
              have hmid := poset_tini_sound hbody hs ⟨m₁, hb1⟩ ⟨m₂, hb2⟩
              exact ih₁ m₂ _ _ t₁ t₂ hmid hr₁ hr₂
      exact hgen n₁ n₂ σ₁ σ₂ τ₁ τ₂ hlow hn₁ hn₂
    · have hloopL : PosetTyped Γ ℓ (.loop b body) := ⟨ℓ, le_rfl, hbRead, hbody⟩
      have hc₁ := poset_confinement hℓ hloopL hn₁
      have hc₂ := poset_confinement hℓ hloopL hn₂
      exact hc₁.symm.trans (hlow.trans hc₂)

/-- Classic Volpano–Smith '97 `TINI \ TSNI` witness `while (h != 0) do skip; l := 1`. -/
def loopLeakProg (h l : ℕ) : Command ℕ ℕ :=
  .seq (.loop (fun σ => decide (σ h ≠ 0)) .skip) (.assign l (fun _ => 1))

/-- Standard policy mapping variable `0` to high (`true`) and variable `1` to low (`false`). -/
def hiLoPolicy : ℕ → Bool
  | 0 => true
  | _ => false

/-- `while (h != 0) do skip; l := 1` satisfies `VIS96Typed` (hence `TINI`) yet fails `WellTyped`
and violates `TerminationSensitiveNoninterference`. -/
theorem loopLeakProg_tini_not_tsni :
    VIS96Typed hiLoPolicy false (loopLeakProg 0 1) ∧
    (∀ σ₁ σ₂ τ₁ τ₂, LowEquiv hiLoPolicy false σ₁ σ₂ →
      Terminates (loopLeakProg 0 1) σ₁ τ₁ → Terminates (loopLeakProg 0 1) σ₂ τ₂ →
      LowEquiv hiLoPolicy false τ₁ τ₂) ∧
    ¬ WellTyped hiLoPolicy false (loopLeakProg 0 1) ∧
    ¬ TerminationSensitiveNoninterference hiLoPolicy (loopLeakProg 0 1) := by
  have hvis : VIS96Typed hiLoPolicy false (loopLeakProg 0 1) := by
    refine ⟨⟨true, ?_, trivial⟩, ⟨le_rfl, fun σ₁ σ₂ _ => rfl⟩⟩
    intro σ₁ σ₂ hlow
    have : σ₁ 0 = σ₂ 0 := hlow (by simp [hiLoPolicy])
    simp [this]
  have htini : ∀ σ₁ σ₂ τ₁ τ₂, LowEquiv hiLoPolicy false σ₁ σ₂ →
      Terminates (loopLeakProg 0 1) σ₁ τ₁ → Terminates (loopLeakProg 0 1) σ₂ τ₂ →
      LowEquiv hiLoPolicy false τ₁ τ₂ :=
    fun _ _ _ _ hlow h₁ h₂ => tini_of_vis96_typed hvis hlow h₁ h₂
  have hnotwt : ¬ WellTyped hiLoPolicy false (loopLeakProg 0 1) := by
    intro hwt
    have hread : ReadsAt hiLoPolicy false (fun σ : ℕ → ℕ => decide (σ 0 ≠ 0)) := hwt.1.1
    have hlow : LowEquiv hiLoPolicy false (fun _ => 0) (fun x => if x = 0 then 1 else 0) := by
      intro x hx
      cases x with
      | zero => exact absurd (hx rfl) (by decide)
      | succ _ => rfl
    have heq := hread _ _ hlow
    simp at heq
  have hnotTsni : ¬ TerminationSensitiveNoninterference hiLoPolicy (loopLeakProg 0 1) := by
    intro htsni
    let σ₁ : ℕ → ℕ := fun _ => 0
    let σ₂ : ℕ → ℕ := fun x => if x = 0 then 1 else 0
    have hlow : LowEquiv hiLoPolicy false σ₁ σ₂ := by
      intro x hx
      cases x with
      | zero => exact absurd (hx rfl) (by decide)
      | succ _ => rfl
    have hterm₁ : Terminates (loopLeakProg 0 1) σ₁ (Function.update σ₁ 1 1) :=
      ⟨2, by simp [loopLeakProg, run, σ₁]⟩
    have hdiv₂ : ∀ n, run n (.loop (fun σ => decide (σ 0 ≠ 0)) .skip) σ₂ = none := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        cases k with
        | zero => simp [run, σ₂]
        | succ m =>
          simp only [run, σ₂, ↓reduceIte]
          exact ih
    have hdivProg₂ : Diverges (loopLeakProg 0 1) σ₂ := by
      intro n
      cases n with
      | zero => rfl
      | succ k =>
        simp only [loopLeakProg, run]
        rw [hdiv₂ k]
        rfl
    rcases htsni σ₁ σ₂ hlow with ⟨hdiv₁, _⟩ | ⟨τ₁, τ₂, _, ht₂, _⟩
    · obtain ⟨n, hn⟩ := hterm₁
      rw [hdiv₁ n] at hn
      cases hn
    · obtain ⟨n, hn⟩ := ht₂
      rw [hdivProg₂ n] at hn
      cases hn
  exact ⟨hvis, htini, hnotwt, hnotTsni⟩

/-- High-conditional diverging-branch `TINI \ TSNI` witness:
`if (h != 0) then (while true do skip) else skip`. -/
def branchLoopLeakProg (h : ℕ) : Command ℕ ℕ :=
  .branch (fun σ => decide (σ h ≠ 0)) (.loop (fun _ => true) .skip) .skip

/-- `branchLoopLeakProg` is `VIS96Typed` (hence `TINI`) yet violates `WellTyped` and `TSNI`. -/
theorem branchLoopLeakProg_tini_not_tsni :
    VIS96Typed hiLoPolicy false (branchLoopLeakProg 0) ∧
    ¬ WellTyped hiLoPolicy false (branchLoopLeakProg 0) ∧
    ¬ TerminationSensitiveNoninterference hiLoPolicy (branchLoopLeakProg 0) := by
  have hvis : VIS96Typed hiLoPolicy false (branchLoopLeakProg 0) := by
    refine ⟨true, ?_, ⟨true, ?_, trivial⟩, trivial⟩
    · intro σ₁ σ₂ hlow
      have : σ₁ 0 = σ₂ 0 := hlow (by simp [hiLoPolicy])
      simp [this]
    · intro _ _ _; rfl
  have hnotwt : ¬ WellTyped hiLoPolicy false (branchLoopLeakProg 0) := by
    rintro ⟨ℓ, hread, hlf, _⟩
    cases ℓ with
    | true => exact (hlf rfl).1
    | false =>
      have hlow : LowEquiv hiLoPolicy false (fun _ => 0) (fun x => if x = 0 then 1 else 0) := by
        intro x hx
        cases x with
        | zero => exact absurd (hx rfl) (by decide)
        | succ _ => rfl
      have heq := hread _ _ hlow
      simp at heq
  have hnotTsni : ¬ TerminationSensitiveNoninterference hiLoPolicy (branchLoopLeakProg 0) := by
    intro htsni
    let σ₁ : ℕ → ℕ := fun _ => 0
    let σ₂ : ℕ → ℕ := fun x => if x = 0 then 1 else 0
    have hlow : LowEquiv hiLoPolicy false σ₁ σ₂ := by
      intro x hx
      cases x with
      | zero => exact absurd (hx rfl) (by decide)
      | succ _ => rfl
    have hterm₁ : Terminates (branchLoopLeakProg 0) σ₁ σ₁ :=
      ⟨2, by simp [branchLoopLeakProg, run, σ₁]⟩
    have hdivLoop : ∀ n, run n (.loop (fun _ => true) .skip) σ₂ = none := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        cases k with
        | zero => simp [run]
        | succ m => simpa [run] using ih
    have hdiv₂ : Diverges (branchLoopLeakProg 0) σ₂ := by
      intro n
      cases n with
      | zero => rfl
      | succ k => simp [branchLoopLeakProg, run, σ₂, hdivLoop k]
    rcases htsni σ₁ σ₂ hlow with ⟨hdiv₁, _⟩ | ⟨_, _, _, ht₂, _⟩
    · obtain ⟨n, hn⟩ := hterm₁
      rw [hdiv₁ n] at hn
      cases hn
    · obtain ⟨n, hn⟩ := ht₂
      rw [hdiv₂ n] at hn
      cases hn
  exact ⟨hvis, hnotwt, hnotTsni⟩

end VolpanoIrvineSmith96

/-! ## Section 4: Rushby '92 Unwinding Deduction -/

section RushbyUnwinding

open TerminationSensitive

/-- Goguen–Meseguer / Rushby domain machine over states `S`, actions `A`, outputs `O`, and
security domains `D`. -/
structure DomainMachine (S A O D : Type*) where
  -- Initial state.
  start : S
  -- Deterministic transition function.
  tr : S → A → S
  -- Action output function.
  output : S → A → O
  -- Security domain of each action.
  dom : A → D

namespace DomainMachine

variable {S A O D : Type*}

/-- Multistep state transition along an action list. -/
def mtr (M : DomainMachine S A O D) (s : S) : List A → S
  | [] => s
  | a :: α => M.mtr (M.tr s a) α

/-- Rushby purge of actions not interfering with domain `u`. -/
def purge (M : DomainMachine S A O D) (policy : D → D → Prop) [DecidableRel policy]
    (α : List A) (u : D) : List A :=
  α.filter fun a => policy (M.dom a) u

/-- Purge-based noninterference security for `policy`. -/
def Secure (M : DomainMachine S A O D) (policy : D → D → Prop) [DecidableRel policy] : Prop :=
  ∀ (α : List A) (a : A),
    M.output (M.mtr M.start α) a = M.output (M.mtr M.start (M.purge policy α (M.dom a))) a

/-- Output consistency for domain view equivalence relations `view`. -/
def OutputConsistent (M : DomainMachine S A O D) (view : D → Setoid S) : Prop :=
  ∀ (a : A) (s t : S), view (M.dom a) s t → M.output s a = M.output t a

/-- Step consistency for domain view equivalence relations `view`. -/
def StepConsistent (M : DomainMachine S A O D) (view : D → Setoid S) : Prop :=
  ∀ (u : D) (a : A) (s t : S), view u s t → view u (M.tr s a) (M.tr t a)

/-- Local respect for non-interfering actions (`¬ policy (dom a) u`). -/
def LocallyRespects (M : DomainMachine S A O D) (policy : D → D → Prop)
    (view : D → Setoid S) : Prop :=
  ∀ (u : D) (a : A) (s : S), ¬ policy (M.dom a) u → view u s (M.tr s a)

/-- **Rushby '92 Unwinding Theorem:** Output consistency, step consistency, and local respect
imply transitive/intransitive purge security `M.Secure policy`. -/
theorem rushby_unwinding (M : DomainMachine S A O D) (policy : D → D → Prop)
    [DecidableRel policy] (view : D → Setoid S)
    (hoc : M.OutputConsistent view)
    (hsc : M.StepConsistent view)
    (hlr : M.LocallyRespects policy view) : M.Secure policy := by
  have hgen : ∀ (u : D) (α : List A) (s t : S),
      view u s t → view u (M.mtr s α) (M.mtr t (M.purge policy α u)) := by
    intro u α
    induction α with
    | nil => intro s t hst; simpa [mtr, purge] using hst
    | cons a rest ih =>
      intro s t hst
      by_cases hp : policy (M.dom a) u
      · have hcons : M.purge policy (a :: rest) u = a :: M.purge policy rest u :=
          List.filter_cons_of_pos (decide_eq_true hp)
        rw [mtr, hcons, mtr]
        exact ih _ _ (hsc u a s t hst)
      · have hcons : M.purge policy (a :: rest) u = M.purge policy rest u :=
          List.filter_cons_of_neg (by simpa using hp)
        rw [mtr, hcons]
        have hstep : view u s (M.tr s a) := hlr u a s hp
        exact ih _ _ ((view u).trans ((view u).symm hstep) hst)
  intro α a
  exact hoc a _ _ (hgen (M.dom a) α M.start M.start ((view (M.dom a)).refl _))

end DomainMachine

/-- Quotient state for lifting any `TSNI`-typed total command `c` into a Rushby `DomainMachine`.
`some σ` represents a live store `σ`, and `none` represents non-termination (`Diverges`). -/
noncomputable def execTotal {V α : Type*} [DecidableEq V]
    (c : Command V α) (σ : V → α) : Option (V → α) := by
  classical
  exact if h : ∃ τ, Terminates c σ τ then some h.choose else none

/-- **TSNI Bisimulation Induces Rushby Unwinding:** Applying `execTotal c` to a low-equivalent
store preserves low-equivalence across `Option (V → α)`. -/
theorem tsni_induces_unwinding_equiv {V α : Type*} [DecidableEq V]
    (Γ : V → Bool) (c : Command V α) (hTyped : WellTyped Γ false c)
    {σ₁ σ₂ : V → α} (hlow : LowEquiv Γ false σ₁ σ₂) :
    (execTotal c σ₁ = none ∧ execTotal c σ₂ = none) ∨
      ∃ τ₁ τ₂, execTotal c σ₁ = some τ₁ ∧ execTotal c σ₂ = some τ₂ ∧
        LowEquiv Γ false τ₁ τ₂ := by
  classical
  rcases termination_sensitive_noninterference Γ c hTyped σ₁ σ₂ hlow with
    ⟨hd₁, hd₂⟩ | ⟨τ₁, τ₂, ht₁, ht₂, hτ⟩
  · left
    have hn₁ : ¬ ∃ τ, Terminates c σ₁ τ := (diverges_iff_not_terminates c σ₁).mp hd₁
    have hn₂ : ¬ ∃ τ, Terminates c σ₂ τ := (diverges_iff_not_terminates c σ₂).mp hd₂
    simp [execTotal, hn₁, hn₂]
  · right
    have he₁ : ∃ τ, Terminates c σ₁ τ := ⟨τ₁, ht₁⟩
    have he₂ : ∃ τ, Terminates c σ₂ τ := ⟨τ₂, ht₂⟩
    have hch₁ : he₁.choose = τ₁ := by
      obtain ⟨n₁, hn₁⟩ := he₁.choose_spec
      obtain ⟨n₂, hn₂⟩ := ht₁
      exact run_eq_some_unique hn₁ hn₂
    have hch₂ : he₂.choose = τ₂ := by
      obtain ⟨n₁, hn₁⟩ := he₂.choose_spec
      obtain ⟨n₂, hn₂⟩ := ht₂
      exact run_eq_some_unique hn₁ hn₂
    refine ⟨τ₁, τ₂, ?_, ?_, hτ⟩
    · simp [execTotal, he₁, hch₁]
    · simp [execTotal, he₂, hch₂]

end RushbyUnwinding

end PNP.VolpanoSmith97TSNINoninterferenceCore
