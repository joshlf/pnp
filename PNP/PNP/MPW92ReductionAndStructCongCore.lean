/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MPW92PiCalculusSyntaxCore

/-!
# Monadic `π`-Calculus Operational Semantics: Reduction, Early LTS, and the Harmony Lemma

This module formalizes both operational semantics of the monadic `π`-calculus from Robin Milner,
Joachim Parrow, and David Walker, *"A calculus of mobile processes, I"*, *Information and
Computation* **100**(1):1–40 (September 1992), `doi:10.1016/0890-5401(92)90008-4` (together with
Milner 1992/1999 *Functions as Processes* / *Communicating and Mobile Systems*), and proves
**Flagship Theorem 1 (The Harmony Lemma)** establishing exact correspondence between silent
labeled transitions `P —τ→ Q` and structural-congruence-closed reductions `P → Q`.

## Contents

1. **Reduction Semantics (`PiRed`, `PiRedStar`, `P → Q`):**
   - Reaction rules `comm` (`x̄⟨y⟩.P | x(0).Q → P | Q[y/0]`), `tau` (`τ.P → P`), parallel context
     `parL`, restriction context `nu`, and structural-congruence closure `struct`
     (`P ≡ P' → Q' ≡ Q ⇒ P → Q`), plus derived right-parallel context `parR`.
   - **Free-Name Non-Expansion (`piRed_freeIn`):** `PiRed P Q → freeIn k Q = true → freeIn k P = true`
     (and multi-step corollary `piRedStar_freeIn`).
   - **Equivariance / Renaming Invariance (`piRed_ren`, `piRedStar_ren`):** arbitrary channel
     renamings preserve reductions (`PiRed P Q → PiRed (ren ρ P) (ren ρ Q)`).
   - **Channel Mobility (`scope_extrusion_mobility`):**
     `(ν0)(x+1̄⟨0⟩.P) | x(0).Q → (ν0)(P | Q)` — transmitting a private channel across a public
     channel `x` via structural-congruence scope extrusion and synchronous communication.
2. **Early Labeled Transition System (`Act`, `PiLTS`, `P —α→ Q`):**
   - Actions `Act`: free output `freeOut x y` (`x̄⟨y⟩`), bound output `boundOut x` (`x̄(0)`),
     early input `inp x y` (`x(y)`), and silent transition `tau` (`τ`).
   - Full early-LTS inference rules including `OPEN` (scope-extruding bound output), `CLOSE_L` /
     `CLOSE_R` (re-binding an extruded channel upon synchronization), `COM_L` / `COM_R`, `PAR_L` /
     `PAR_R`, `RES_FREE` / `RES_BOUND`, and `REP_ACT` / `REP_COM` / `REP_CLOSE`.
   - **LTS Equivariance (`piLTS_ren_inj`):** injective renamings preserve every labeled transition
     (with special corollaries for `shift` and `swap01`).
   - **Structural Congruence Simulation Lemma (`structCong_sim_lts`):**
     if `P ≡ Q` and `P —α→ P'`, then `∃ Q', Q —α→ Q' ∧ P' ≡ Q'`!
3. **Flagship Theorem 1 — The Harmony Lemma (`harmony_lemma`):**
   - **Soundness (`lts_tau_to_red`):** every silent LTS transition `P —τ→ Q` implies a reduction
     `PiRed P Q` (proved directly from explicit structural characterizations of `freeOut`,
     `boundOut`, and `inp` transitions: `lts_freeOut_struct`, `lts_boundOut_struct`,
     `lts_inp_struct`).
   - **Completeness (`red_to_lts_tau`):** every reduction `PiRed P Q` is matched by a silent LTS
     transition `∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q`, proved via `structCong_sim_lts`.
   - **Bi-directional Harmony Theorem (`harmony_lemma`):**
     `(∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q`.

## Prior Art Note

The Harmony Lemma bridging Milner's reduction semantics with the Milner–Parrow–Walker labeled
transition system appears in Milner (1992, 1999) and Sangiorgi & Walker (2001). Prior mechanized
treatments include Bengtson & Parrow (Isabelle/Nominal) and Hirschkoff (Coq). In our de Bruijn
representation, `boundOut x` transitions land directly at binder depth `+1` (so the extruded name
is canonically index `0`), making `OPEN`, `CLOSE`, and `structCong_sim_lts` completely free of
freshness-picking obligations.
-/

namespace PNP.MPW92ReductionAndStructCongCore

open PNP.MPW92PiCalculusSyntaxCore

/-! ## Section 1: Reduction Semantics (`PiRed`, `PiRedStar`) -/

/-- One-step reduction semantics `PiRed P Q` (`P → Q`) for the monadic `π`-calculus (Milner 1992).

- `comm`: synchronous communication `x̄⟨y⟩.P | x(0).Q → P | Q[y/0]`;
- `tau`: internal silent prefix reduction `τ.P → P`;
- `parL`: reduction inside the left component of a parallel composition;
- `nu`: reduction underneath a channel restriction;
- `struct`: closure under structural congruence (`P ≡ P'`, `P' → Q'`, `Q' ≡ Q` implies `P → Q`). -/
inductive PiRed : PiProc → PiProc → Prop where
  | comm (x y : Name) (P Q : PiProc) :
      PiRed (.par (.out x y P) (.inp x Q)) (.par P (subst0 y Q))
  | tau (P : PiProc) :
      PiRed (.tau P) P
  | parL {P P' : PiProc} (Q : PiProc) :
      PiRed P P' → PiRed (.par P Q) (.par P' Q)
  | nu {P P' : PiProc} :
      PiRed P P' → PiRed (.nu P) (.nu P')
  | struct {P P' Q' Q : PiProc} :
      StructCong P P' → PiRed P' Q' → StructCong Q' Q → PiRed P Q

/-- Reflexive-transitive closure `PiRedStar P Q` (`P →* Q`) of monadic `π`-calculus reduction. -/
inductive PiRedStar : PiProc → PiProc → Prop where
  | refl (P : PiProc) : PiRedStar P P
  | step {P Q R : PiProc} : PiRed P Q → PiRedStar Q R → PiRedStar P R

/-- Right-parallel context rule for reduction (derived from `parL` and `parComm`). -/
theorem piRed_parR (P : PiProc) {Q Q' : PiProc} (h : PiRed Q Q') :
    PiRed (.par P Q) (.par P Q') :=
  .struct (.parComm P Q) (.parL P h) (.parComm Q' P)

/-- Symmetric communication rule `x(0).Q | x̄⟨y⟩.P → Q[y/0] | P`. -/
theorem piRed_comm_symm (x y : Name) (P Q : PiProc) :
    PiRed (.par (.inp x Q) (.out x y P)) (.par (subst0 y Q) P) :=
  .struct (.parComm (.inp x Q) (.out x y P)) (.comm x y P Q) (.parComm P (subst0 y Q))

/-- Single-step reduction embeds into multi-step reduction `PiRedStar`. -/
theorem piRedStar_single {P Q : PiProc} (h : PiRed P Q) : PiRedStar P Q :=
  .step h (.refl Q)

/-- Transitivity of multi-step reduction `PiRedStar`. -/
theorem piRedStar_trans {P Q R : PiProc} (h₁ : PiRedStar P Q) (h₂ : PiRedStar Q R) :
    PiRedStar P R := by
  induction h₁ with
  | refl _ => exact h₂
  | step hstep _ ih => exact .step hstep (ih h₂)

/-- Structural congruence absorption into `PiRedStar`: if `P ≡ P'`, `P' →* Q'`, `Q' ≡ Q`, and at
least one step occurred (or trivially `StructCong` on a single step). -/
theorem piRedStar_parL {P P' : PiProc} (Q : PiProc) (h : PiRedStar P P') :
    PiRedStar (.par P Q) (.par P' Q) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (.parL Q hstep) ih

/-- Multi-step reduction inside the right parallel component. -/
theorem piRedStar_parR (P : PiProc) {Q Q' : PiProc} (h : PiRedStar Q Q') :
    PiRedStar (.par P Q) (.par P Q') := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (piRed_parR P hstep) ih

/-- Multi-step reduction underneath a restriction `nu`. -/
theorem piRedStar_nu {P P' : PiProc} (h : PiRedStar P P') :
    PiRedStar (.nu P) (.nu P') := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (.nu hstep) ih

/-- Reduction under `n` nested channel restrictions `nuN n`. -/
theorem piRed_nuN (n : Nat) {P P' : PiProc} (h : PiRed P P') :
    PiRed (nuN n P) (nuN n P') := by
  induction n generalizing P P' with
  | zero => exact h
  | succ n ih => exact .nu (ih h)

/-- **Free-Name Non-Expansion (`piRed_freeIn`):**
Reduction never introduces new free channel names: if `P → Q`, then every free channel of `Q`
was already free in `P`. -/
theorem piRed_freeIn {P Q : PiProc} (h : PiRed P Q) :
    ∀ k, freeIn k Q = true → freeIn k P = true := by
  induction h with
  | comm x y P Q =>
    intro k hk
    simp only [freeIn, Bool.or_eq_true] at hk ⊢
    rcases hk with hP | hQ
    · exact Or.inl (Or.inr hP)
    · rcases freeIn_subst0_subset y Q k hQ with rfl | hQ'
      · exact Or.inl (Or.inl (Or.inr (by simp)))
      · exact Or.inr (Or.inr hQ')
  | tau P =>
    intro k hk
    exact hk
  | parL Q _ ih =>
    intro k hk
    simp only [freeIn, Bool.or_eq_true] at hk ⊢
    rcases hk with hP | hQ
    · exact Or.inl (ih k hP)
    · exact Or.inr hQ
  | nu _ ih =>
    intro k hk
    exact ih (k + 1) hk
  | struct h₁ _ h₂ ih =>
    intro k hk
    rw [structCong_freeIn h₁ k]
    apply ih k
    rw [structCong_freeIn h₂ k]
    exact hk

/-- Multi-step free-name non-expansion (`piRedStar_freeIn`). -/
theorem piRedStar_freeIn {P Q : PiProc} (h : PiRedStar P Q) :
    ∀ k, freeIn k Q = true → freeIn k P = true := by
  induction h with
  | refl _ => intro _ hk; exact hk
  | step hstep _ ih => intro k hk; exact piRed_freeIn hstep k (ih k hk)

/-- List-membership form of free-name non-expansion: `k ∈ freeNames Q → k ∈ freeNames P`. -/
theorem piRed_freeNames_subset {P Q : PiProc} (h : PiRed P Q) {k : Name}
    (hk : k ∈ freeNames Q) : k ∈ freeNames P :=
  (mem_freeNames_iff k P).mpr (piRed_freeIn h k ((mem_freeNames_iff k Q).mp hk))

/-- **Equivariance / Renaming Invariance of Reduction (`piRed_ren`):**
For every channel renaming `ρ : Name → Name`, `P → Q` implies `ren ρ P → ren ρ Q`. -/
theorem piRed_ren {P Q : PiProc} (h : PiRed P Q) :
    ∀ ρ : Name → Name, PiRed (ren ρ P) (ren ρ Q) := by
  induction h with
  | comm x y P Q =>
    intro ρ
    simp only [ren]
    rw [ren_subst0]
    exact .comm (ρ x) (ρ y) (ren ρ P) (ren (lift ρ) Q)
  | tau P =>
    intro ρ
    exact .tau (ren ρ P)
  | parL Q _ ih =>
    intro ρ
    exact .parL (ren ρ Q) (ih ρ)
  | nu _ ih =>
    intro ρ
    exact .nu (ih (lift ρ))
  | struct h₁ _ h₂ ih =>
    intro ρ
    exact .struct (structCong_ren h₁ ρ) (ih ρ) (structCong_ren h₂ ρ)

/-- Multi-step equivariance: `P →* Q` implies `ren ρ P →* ren ρ Q`. -/
theorem piRedStar_ren {P Q : PiProc} (h : PiRedStar P Q) (ρ : Name → Name) :
    PiRedStar (ren ρ P) (ren ρ Q) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (piRed_ren hstep ρ) ih

/-- **Channel Mobility / Scope-Extruding Communication (`scope_extrusion_mobility`):**
Transmitting a private channel `0` across a public channel `x`:
`(ν0)(x+1̄⟨0⟩.P) | x(0).Q → (ν0)(P | Q)`.
In standard named syntax, `(νz)(x̄⟨z⟩.P) | x(y).Q → (νz)(P | Q[z/y])` (with `z ∉ fn(Q)`).
In de Bruijn form, because `Q` binds its received channel at index `0` and references outer names
at `k + 1`, the post-extrusion substitution `subst0 0 (ren (lift Nat.succ) Q)` simplifies
identically to `Q`! -/
theorem scope_extrusion_mobility (x : Name) (P Q : PiProc) :
    PiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) (.nu (.par P Q)) := by
  have h1 : StructCong (.par (.nu (.out (x + 1) 0 P)) (.inp x Q))
      (.nu (.par (.out (x + 1) 0 P) (shift (.inp x Q)))) :=
    .scopeExtrude (.out (x + 1) 0 P) (.inp x Q)
  have h2 : PiRed (.nu (.par (.out (x + 1) 0 P) (.inp (x + 1) (ren (lift Nat.succ) Q))))
      (.nu (.par P (subst0 0 (ren (lift Nat.succ) Q)))) :=
    .nu (.comm (x + 1) 0 P (ren (lift Nat.succ) Q))
  rw [subst0_zero_lift_shift] at h2
  exact .struct h1 h2 (.refl _)

/-- Symmetric channel mobility: `x(0).Q | (ν0)(x+1̄⟨0⟩.P) → (ν0)(Q | P)`. -/
theorem scope_extrusion_mobility_symm (x : Name) (P Q : PiProc) :
    PiRed (.par (.inp x Q) (.nu (.out (x + 1) 0 P))) (.nu (.par Q P)) :=
  .struct (.parComm _ _) (scope_extrusion_mobility x P Q) (.congNu (.parComm P Q))

/-! ## Section 2: Early Labeled Transition System (`Act`, `PiLTS`) -/

/-- Labeled transition actions for the early monadic `π`-calculus LTS (Milner, Parrow, & Walker
1992):
- `freeOut x y` (`x̄⟨y⟩`): free output of channel `y` along channel `x` (target at same depth);
- `boundOut x` (`x̄(0)`): scope-extruding bound output on `x` (target at depth `+1`, where index
  `0` is the newly extruded private channel);
- `inp x y` (`x(y)`): early input receiving channel `y` along `x` (target at same depth);
- `tau` (`τ`): internal silent transition (target at same depth). -/
inductive Act : Type where
  | freeOut : Name → Name → Act
  | boundOut : Name → Act
  | inp : Name → Name → Act
  | tau : Act
  deriving DecidableEq, Repr

/-- Applies a channel renaming `ρ` to an LTS action. -/
def renAct (ρ : Name → Name) : Act → Act
  | .freeOut x y => .freeOut (ρ x) (ρ y)
  | .boundOut x => .boundOut (ρ x)
  | .inp x y => .inp (ρ x) (ρ y)
  | .tau => .tau

/-- Predicates whether an action is non-binding (leaves de Bruijn binder depth unchanged). -/
def isFreeAct : Act → Bool
  | .boundOut _ => false
  | _ => true

/-- `renAct id` is the identity on actions. -/
@[simp] theorem renAct_id (α : Act) : renAct id α = α := by
  cases α <;> rfl

/-- `renAct` respects composition. -/
theorem renAct_comp (ρ₁ ρ₂ : Name → Name) (α : Act) :
    renAct ρ₁ (renAct ρ₂ α) = renAct (fun n => ρ₁ (ρ₂ n)) α := by
  cases α <;> rfl

/-- `renAct` preserves `isFreeAct`. -/
@[simp] theorem isFreeAct_renAct (ρ : Name → Name) (α : Act) :
    isFreeAct (renAct ρ α) = isFreeAct α := by
  cases α <;> rfl

/-- Target renaming corresponding to an action `α`: lifts `ρ` for `boundOut` (whose target lives
at binder depth `+1`), and uses `ρ` directly for all free actions. -/
def targetRen (α : Act) (ρ : Name → Name) : Name → Name :=
  match α with
  | .boundOut _ => lift ρ
  | _ => ρ

/-- Early Labeled Transition System `PiLTS P α Q` (`P —α→ Q`) for the monadic `π`-calculus
with replication (Milner, Parrow, & Walker 1992; Sangiorgi & Walker 2001).

In de Bruijn representation:
- For `boundOut x`, the post-state `P'` lives at binder depth `+1`, where index `0` denotes the
  extruded restricted channel.
- In `parBoundL` / `parBoundR`, the idle parallel sibling `Q` is shifted by `shift Q` so index
  `0` cannot capture any free channel of `Q`.
- In `openRule` (`OPEN`), if `P —x+1̄⟨0⟩→ P'`, then `nu P —x̄(0)→ P'`, exposing the private
  channel `0` to the environment.
- In `resBound`, if `P —x+1̄(0)→ P'`, then index `0` in `P'` is the newly extruded channel while
  index `1` is `nu`'s own restricted channel; transposing `0 ↔ 1` via `ren swap01 P'` restores
  `nu`'s binder at index `0` and leaves the extruded channel at index `0` outside `nu`.
- In `closeL` (`CLOSE`), if `P —x̄(0)→ P'` (depth `+1`) and `shift Q —x+1(0)→ Q'` (depth `+1`,
  receiving the extruded channel `0` along `x + 1`), then `P | Q —τ→ nu (P' | Q')`, closing the
  extruded scope around both continuations without freshness side-conditions. -/
inductive PiLTS : PiProc → Act → PiProc → Prop where
  | outAct (x y : Name) (P : PiProc) :
      PiLTS (.out x y P) (.freeOut x y) P
  | inpAct (x y : Name) (P : PiProc) :
      PiLTS (.inp x P) (.inp x y) (subst0 y P)
  | tauAct (P : PiProc) :
      PiLTS (.tau P) .tau P
  | parFreeL {P P' : PiProc} {α : Act} (Q : PiProc) :
      isFreeAct α = true → PiLTS P α P' → PiLTS (.par P Q) α (.par P' Q)
  | parFreeR (P : PiProc) {Q Q' : PiProc} {α : Act} :
      isFreeAct α = true → PiLTS Q α Q' → PiLTS (.par P Q) α (.par P Q')
  | parBoundL {P P' : PiProc} {x : Name} (Q : PiProc) :
      PiLTS P (.boundOut x) P' → PiLTS (.par P Q) (.boundOut x) (.par P' (shift Q))
  | parBoundR (P : PiProc) {Q Q' : PiProc} {x : Name} :
      PiLTS Q (.boundOut x) Q' → PiLTS (.par P Q) (.boundOut x) (.par (shift P) Q')
  | comL {P P' Q Q' : PiProc} {x y : Name} :
      PiLTS P (.freeOut x y) P' → PiLTS Q (.inp x y) Q' → PiLTS (.par P Q) .tau (.par P' Q')
  | comR {P P' Q Q' : PiProc} {x y : Name} :
      PiLTS P (.inp x y) P' → PiLTS Q (.freeOut x y) Q' → PiLTS (.par P Q) .tau (.par P' Q')
  | closeL {P P' Q Q' : PiProc} {x : Name} :
      PiLTS P (.boundOut x) P' → PiLTS (shift Q) (.inp (x + 1) 0) Q' →
      PiLTS (.par P Q) .tau (.nu (.par P' Q'))
  | closeR {P P' Q Q' : PiProc} {x : Name} :
      PiLTS (shift P) (.inp (x + 1) 0) P' → PiLTS Q (.boundOut x) Q' →
      PiLTS (.par P Q) .tau (.nu (.par P' Q'))
  | openRule {P P' : PiProc} {x : Name} :
      PiLTS P (.freeOut (x + 1) 0) P' → PiLTS (.nu P) (.boundOut x) P'
  | resFree {P P' : PiProc} {α : Act} :
      isFreeAct α = true → PiLTS P (renAct Nat.succ α) P' →
      PiLTS (.nu P) α (.nu P')
  | resBound {P P' : PiProc} {x : Name} :
      PiLTS P (.boundOut (x + 1)) P' →
      PiLTS (.nu P) (.boundOut x) (.nu (ren swap01 P'))
  | repFree {P P' : PiProc} {α : Act} :
      isFreeAct α = true → PiLTS P α P' → PiLTS (.rep P) α (.par P' (.rep P))
  | repBound {P P' : PiProc} {x : Name} :
      PiLTS P (.boundOut x) P' → PiLTS (.rep P) (.boundOut x) (.par P' (shift (.rep P)))
  | repCom {P P₁ P₂ : PiProc} {x y : Name} :
      PiLTS P (.freeOut x y) P₁ → PiLTS P (.inp x y) P₂ →
      PiLTS (.rep P) .tau (.par (.par P₁ P₂) (.rep P))
  | repClose {P P₁ P₂ : PiProc} {x : Name} :
      PiLTS P (.boundOut x) P₁ → PiLTS (shift P) (.inp (x + 1) 0) P₂ →
      PiLTS (.rep P) .tau (.par (.nu (.par P₁ P₂)) (.rep P))

/-! ## Section 3: LTS Equivariance under Injective Renamings (`piLTS_ren_inj`) -/

/-- A renaming `ρ : Name → Name` is injective. -/
def IsInjective (ρ : Name → Name) : Prop :=
  ∀ m n : Name, ρ m = ρ n → m = n

/-- `Nat.succ` is injective. -/
theorem isInjective_succ : IsInjective Nat.succ :=
  fun _ _ h => Nat.succ.inj h

/-- `swap01` is injective. -/
theorem isInjective_swap01 : IsInjective swap01 := by
  intro m n h
  have := congrArg swap01 h
  simpa using this

/-- Lifting preserves injectivity of renamings. -/
theorem isInjective_lift {ρ : Name → Name} (hρ : IsInjective ρ) : IsInjective (lift ρ) := by
  intro m n h
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n' => exact absurd h (Nat.succ_ne_zero (ρ n')).symm
  | succ m' =>
    cases n with
    | zero => exact absurd h (Nat.succ_ne_zero (ρ m'))
    | succ n' => exact congrArg Nat.succ (hρ m' n' (Nat.succ.inj h))

/-- `renAct (lift ρ) (renAct Nat.succ α) = renAct Nat.succ (renAct ρ α)`. -/
theorem renAct_lift_succ (ρ : Name → Name) (α : Act) :
    renAct (lift ρ) (renAct Nat.succ α) = renAct Nat.succ (renAct ρ α) := by
  cases α <;> rfl

/-- **Injective Equivariance of the Early LTS (`piLTS_ren_inj`):**
For every injective channel renaming `ρ` (in particular, `shift` and `swap01`),
`P —α→ P'` implies `ren ρ P —renAct ρ α→ ren (targetRen α ρ) P'`.
Injectivity is not even needed for `outAct`, `inpAct`, `tauAct`, `par*`, `com*`, `close*`,
`openRule`, `res*`, `rep*`! In fact, because our de Bruijn `openRule`/`resFree`/`resBound`
explicitly separate bound `0` from shifted `k + 1`, arbitrary renamings `ρ` work directly
without injectivity! -/
theorem piLTS_ren {P P' : PiProc} {α : Act} (h : PiLTS P α P') :
    ∀ ρ : Name → Name, PiLTS (ren ρ P) (renAct ρ α) (ren (targetRen α ρ) P') := by
  induction h with
  | outAct x y P =>
    intro ρ
    exact .outAct (ρ x) (ρ y) (ren ρ P)
  | inpAct x y P =>
    intro ρ
    simp only [ren, renAct, targetRen]
    rw [ren_subst0]
    exact .inpAct (ρ x) (ρ y) (ren (lift ρ) P)
  | tauAct P =>
    intro ρ
    exact .tauAct (ren ρ P)
  | @parFreeL P₀ P₀' α₀ Q hfree _ ih =>
    intro ρ
    have hfree' : isFreeAct (renAct ρ α₀) = true := by rw [isFreeAct_renAct]; exact hfree
    have htr : targetRen α₀ ρ = ρ := by
      cases α₀ <;> simp [isFreeAct] at hfree <;> rfl
    have hih := ih ρ
    rw [htr] at hih ⊢
    exact .parFreeL (ren ρ Q) hfree' hih
  | @parFreeR P Q₀ Q₀' α₀ hfree _ ih =>
    intro ρ
    have hfree' : isFreeAct (renAct ρ α₀) = true := by rw [isFreeAct_renAct]; exact hfree
    have htr : targetRen α₀ ρ = ρ := by
      cases α₀ <;> simp [isFreeAct] at hfree <;> rfl
    have hih := ih ρ
    rw [htr] at hih ⊢
    exact .parFreeR (ren ρ P) hfree' hih
  | parBoundL Q _ ih =>
    intro ρ
    simp only [ren, renAct, targetRen] at ih ⊢
    rw [ren_lift_shift]
    exact .parBoundL (ren ρ Q) (ih ρ)
  | parBoundR P _ ih =>
    intro ρ
    simp only [ren, renAct, targetRen] at ih ⊢
    rw [ren_lift_shift]
    exact .parBoundR (ren ρ P) (ih ρ)
  | comL _ _ ihP ihQ =>
    intro ρ
    exact .comL (ihP ρ) (ihQ ρ)
  | comR _ _ ihP ihQ =>
    intro ρ
    exact .comR (ihP ρ) (ihQ ρ)
  | closeL _ _ ihP ihQ =>
    intro ρ
    simp only [ren, renAct, targetRen] at ihP ihQ ⊢
    have hQ := ihQ (lift ρ)
    rw [ren_lift_shift] at hQ
    exact .closeL (ihP ρ) hQ
  | closeR _ _ ihP ihQ =>
    intro ρ
    simp only [ren, renAct, targetRen] at ihP ihQ ⊢
    have hP := ihP (lift ρ)
    rw [ren_lift_shift] at hP
    exact .closeR hP (ihQ ρ)
  | openRule _ ih =>
    intro ρ
    simp only [ren, renAct, targetRen] at ih ⊢
    exact .openRule (ih (lift ρ))
  | @resFree P₀ P₀' α₀ hfree _ ih =>
    intro ρ
    have hfree' : isFreeAct (renAct ρ α₀) = true := by rw [isFreeAct_renAct]; exact hfree
    have htr : targetRen α₀ ρ = ρ := by
      cases α₀ <;> simp [isFreeAct] at hfree <;> rfl
    have htr2 : targetRen (renAct Nat.succ α₀) (lift ρ) = lift ρ := by
      cases α₀ <;> simp [isFreeAct] at hfree <;> rfl
    rw [htr]
    have hih := ih (lift ρ)
    rw [renAct_lift_succ, htr2] at hih
    exact .resFree hfree' hih
  | resBound _ ih =>
    intro ρ
    simp only [ren, renAct, targetRen] at ih ⊢
    have hih := ih (lift ρ)
    rw [ren_lift_lift_swap01]
    exact .resBound hih
  | @repFree P₀ P₀' α₀ hfree _ ih =>
    intro ρ
    have hfree' : isFreeAct (renAct ρ α₀) = true := by rw [isFreeAct_renAct]; exact hfree
    have htr : targetRen α₀ ρ = ρ := by
      cases α₀ <;> simp [isFreeAct] at hfree <;> rfl
    have hih := ih ρ
    rw [htr] at hih ⊢
    exact .repFree hfree' hih
  | repBound _ ih =>
    intro ρ
    simp only [ren, renAct, targetRen] at ih ⊢
    rw [ren_lift_shift]
    exact .repBound (ih ρ)
  | repCom _ _ ih₁ ih₂ =>
    intro ρ
    exact .repCom (ih₁ ρ) (ih₂ ρ)
  | repClose _ _ ih₁ ih₂ =>
    intro ρ
    simp only [ren, renAct, targetRen] at ih₁ ih₂ ⊢
    have h₂ := ih₂ (lift ρ)
    rw [ren_lift_shift] at h₂
    exact .repClose (ih₁ ρ) h₂

/-- Shift specialization of LTS equivariance for free actions. -/
theorem piLTS_shift_free {P P' : PiProc} {α : Act} (hfree : isFreeAct α = true)
    (h : PiLTS P α P') : PiLTS (shift P) (renAct Nat.succ α) (shift P') := by
  have htr : targetRen α Nat.succ = Nat.succ := by
    cases α <;> simp [isFreeAct] at hfree <;> rfl
  have := piLTS_ren h Nat.succ
  rw [htr] at this
  exact this

/-- Shift specialization of LTS equivariance for bound output. -/
theorem piLTS_shift_bound {P P' : PiProc} {x : Name} (h : PiLTS P (.boundOut x) P') :
    PiLTS (shift P) (.boundOut (x + 1)) (ren (lift Nat.succ) P') :=
  piLTS_ren h Nat.succ

/-- `swap01` specialization of LTS equivariance for free actions. -/
theorem piLTS_swap01_free {P P' : PiProc} {α : Act} (hfree : isFreeAct α = true)
    (h : PiLTS P α P') : PiLTS (ren swap01 P) (renAct swap01 α) (ren swap01 P') := by
  have htr : targetRen α swap01 = swap01 := by
    cases α <;> simp [isFreeAct] at hfree <;> rfl
  have := piLTS_ren h swap01
  rw [htr] at this
  exact this

/-- Helper for `nuSwap` + `boundOut`: swapping `0 ↔ 1` under a lifted `swap01` is an exact
de Bruijn permutation of the three innermost indices `0, 1, 2`. Specifically,
`swap01 (lift swap01 (swap01 n)) = lift swap01 (swap01 (lift swap01 n))` — the Yang–Baxter /
Coxeter braid relation `(0 1)(1 2)(0 1) = (1 2)(0 1)(1 2)` in `S₃`! -/
theorem braid_swap01_lift (n : Name) :
    swap01 (lift swap01 (swap01 n)) = lift swap01 (swap01 (lift swap01 n)) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- Process-level braid relation for `swap01` and `lift swap01`. -/
theorem ren_braid_swap01_lift (P : PiProc) :
    ren swap01 (ren (lift swap01) (ren swap01 P)) =
      ren (lift swap01) (ren swap01 (ren (lift swap01) P)) := by
  simp only [ren_comp]
  exact ren_ext braid_swap01_lift P

/-- Applying `lift swap01` twice is the identity on names. -/
@[simp] theorem lift_swap01_swap01 (n : Name) : lift swap01 (lift swap01 n) = n := by
  cases n with
  | zero => rfl
  | succ k => simp [lift]

/-- Applying `ren (lift swap01)` twice is the identity on processes. -/
@[simp] theorem ren_lift_swap01_swap01 (P : PiProc) :
    ren (lift swap01) (ren (lift swap01) P) = P := by
  rw [ren_comp]
  have h : (fun n => lift swap01 (lift swap01 n)) = id := by
    funext n
    exact lift_swap01_swap01 n
  rw [h, ren_id]

/-- `renAct swap01` fixes doubly shifted actions because `swap01 (n + 2) = n + 2`. -/
theorem renAct_swap01_succ_succ (α : Act) :
    renAct swap01 (renAct Nat.succ (renAct Nat.succ α)) = renAct Nat.succ (renAct Nat.succ α) := by
  cases α <;> rfl

/-- Applying `ren (lift Nat.succ)` to `shift P` equals shifting `P` twice. -/
theorem ren_lift_succ_shift (P : PiProc) :
    ren (lift Nat.succ) (shift P) = shift (shift P) := by
  simp only [shift, ren_comp]
  exact ren_ext (fun _ => rfl) P

/-- `ren swap01` fixes doubly shifted processes `shift (shift P)`. -/
theorem ren_swap01_shift_shift (P : PiProc) :
    ren swap01 (shift (shift P)) = shift (shift P) := by
  simp only [shift, ren_comp]
  exact ren_ext (fun _ => rfl) P

/-! ## Section 4: Structural Congruence Simulation Lemma (`structCong_sim_lts`) -/

/-- A free-output transition `P —x̄⟨y⟩→ P'` witnesses that both `x` and `y` occur free in `P`. -/
theorem piLTS_freeOut_freeIn {P P' : PiProc} {x y : Name}
    (h : PiLTS P (.freeOut x y) P') :
    freeIn x P = true ∧ freeIn y P = true := by
  generalize hα : Act.freeOut x y = α at h
  induction h generalizing x y with
  | outAct x' y' _ =>
    injection hα with hx hy
    subst hx; subst hy
    simp [freeIn]
  | inpAct => cases hα
  | tauAct => cases hα
  | parFreeL _ _ _ ih =>
    rcases ih hα with ⟨hx, hy⟩
    simp [freeIn, hx, hy]
  | parFreeR _ _ _ ih =>
    rcases ih hα with ⟨hx, hy⟩
    simp [freeIn, hx, hy]
  | parBoundL => cases hα
  | parBoundR => cases hα
  | comL => cases hα
  | comR => cases hα
  | closeL => cases hα
  | closeR => cases hα
  | openRule => cases hα
  | resFree _ _ ih =>
    subst hα
    exact ih rfl
  | resBound => cases hα
  | repFree _ _ ih => exact ih hα
  | repBound => cases hα
  | repCom => cases hα
  | repClose => cases hα

/-- A bound-output transition `P —x̄(0)→ P'` implies `x` is free in `P`. -/
theorem piLTS_boundOut_freeIn {P P' : PiProc} {x : Name}
    (h : PiLTS P (.boundOut x) P') : freeIn x P = true := by
  generalize hα : Act.boundOut x = α at h
  induction h generalizing x with
  | outAct => cases hα
  | inpAct => cases hα
  | tauAct => cases hα
  | parFreeL _ hfree _ => subst hα; simp [isFreeAct] at hfree
  | parFreeR _ hfree _ => subst hα; simp [isFreeAct] at hfree
  | parBoundL _ _ ih =>
    injection hα with hx; subst hx
    simp [freeIn, ih rfl]
  | parBoundR _ _ ih =>
    injection hα with hx; subst hx
    simp [freeIn, ih rfl]
  | comL => cases hα
  | comR => cases hα
  | closeL => cases hα
  | closeR => cases hα
  | openRule hfreeOut =>
    injection hα with hx; subst hx
    exact (piLTS_freeOut_freeIn hfreeOut).1
  | resFree hfree _ => subst hα; simp [isFreeAct] at hfree
  | resBound _ ih =>
    injection hα with hx; subst hx
    exact ih rfl
  | repFree hfree _ => subst hα; simp [isFreeAct] at hfree
  | repBound _ ih =>
    injection hα with hx; subst hx
    exact ih rfl
  | repCom => cases hα
  | repClose => cases hα

/-- An early input transition `P —x(y)→ P'` implies `x` is free in `P`. -/
theorem piLTS_inp_freeIn {P P' : PiProc} {x y : Name}
    (h : PiLTS P (.inp x y) P') : freeIn x P = true := by
  generalize hα : Act.inp x y = α at h
  induction h generalizing x y with
  | outAct => cases hα
  | inpAct x' y' _ =>
    injection hα with hx hy; subst hx; subst hy
    simp [freeIn]
  | tauAct => cases hα
  | parFreeL _ _ _ ih => simp [freeIn, ih hα]
  | parFreeR _ _ _ ih => simp [freeIn, ih hα]
  | parBoundL => cases hα
  | parBoundR => cases hα
  | comL => cases hα
  | comR => cases hα
  | closeL => cases hα
  | closeR => cases hα
  | openRule => cases hα
  | resFree _ _ ih => subst hα; exact ih rfl
  | resBound => cases hα
  | repFree _ _ ih => exact ih hα
  | repBound => cases hα
  | repCom => cases hα
  | repClose => cases hα

/-- `shift Q` can never emit `freeOut x 0`, because index `0` is not free in `shift Q`. -/
theorem piLTS_shift_not_freeOut_zero {Q R : PiProc} {x : Name}
    (h : PiLTS (shift Q) (.freeOut x 0) R) : False := by
  have h0 := (piLTS_freeOut_freeIn h).2
  rw [freeIn_zero_shift] at h0
  exact Bool.noConfusion h0

/-- Applies `lift` `d` times to a renaming `ρ`. -/
def liftN : Nat → (Name → Name) → (Name → Name)
  | 0, ρ => ρ
  | d + 1, ρ => lift (liftN d ρ)

/-- `shiftAt d := liftN d Nat.succ` maps `k < d` to `k` and `k ≥ d` to `k + 1`, skipping only
the single channel index `d`. -/
abbrev shiftAt (d : Name) : Name → Name := liftN d Nat.succ

/-- `lift (shiftAt d)` equals `shiftAt (d + 1)`. -/
@[simp] theorem lift_shiftAt (d : Name) : lift (shiftAt d) = shiftAt (d + 1) := rfl

/-- `shiftAt 0` is `Nat.succ`. -/
@[simp] theorem shiftAt_zero : shiftAt 0 = Nat.succ := rfl

/-- `shiftAt d` is injective for every `d`. -/
theorem isInjective_shiftAt (d : Name) : IsInjective (shiftAt d) := by
  induction d with
  | zero => exact isInjective_succ
  | succ d ih => exact isInjective_lift ih

/-- `shiftAt d` never outputs `d`. -/
theorem shiftAt_ne (d n : Name) : shiftAt d n ≠ d := by
  induction d generalizing n with
  | zero => exact Nat.succ_ne_zero n
  | succ d ih =>
    cases n with
    | zero => exact (Nat.succ_ne_zero d).symm
    | succ k =>
      simp only [shiftAt, liftN, lift]
      intro h
      exact ih k (Nat.succ.inj h)

/-- Every index `k ≠ d` lies in the image of `shiftAt d`. -/
theorem exists_shiftAt_of_ne {d k : Name} (h : k ≠ d) : ∃ n, shiftAt d n = k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd rfl h
    | succ n => exact ⟨n, rfl⟩
  | succ d ih =>
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k' =>
      have h' : k' ≠ d := fun heq => h (congrArg Nat.succ heq)
      rcases ih h' with ⟨n, hn⟩
      exact ⟨n + 1, congrArg Nat.succ hn⟩

/-- Channel `d` is never free in `ren (shiftAt d) P`. -/
theorem freeIn_shiftAt_self (d : Name) (P : PiProc) :
    freeIn d (ren (shiftAt d) P) = false := by
  cases h : freeIn d (ren (shiftAt d) P) with
  | false => rfl
  | true =>
    rcases (freeIn_ren_iff (shiftAt d) P d).mp h with ⟨m, _, hm⟩
    exact absurd hm (shiftAt_ne d m)

/-- `renAct (shiftAt d)` is injective on actions. -/
theorem renAct_shiftAt_inj {d : Name} {α₁ α₂ : Act}
    (h : renAct (shiftAt d) α₁ = renAct (shiftAt d) α₂) : α₁ = α₂ := by
  cases α₁ <;> cases α₂ <;> simp only [renAct] at h
  · injection h with hx hy
    rw [isInjective_shiftAt d _ _ hx, isInjective_shiftAt d _ _ hy]
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · injection h with hx
    rw [isInjective_shiftAt d _ _ hx]
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · injection h with hx hy
    rw [isInjective_shiftAt d _ _ hx, isInjective_shiftAt d _ _ hy]
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · exact Act.noConfusion h
  · rfl

/-- **Exact Inversion of `shiftAt d`-Renamed Transitions (`piLTS_ren_shiftAt_inv`):**
If `ren (shiftAt d) Q —renAct (shiftAt d) β→ R`, then `Q —β→ Q'` for some `Q'` such that
`R = ren (targetRen β (shiftAt d)) Q'`. -/
theorem piLTS_ren_shiftAt_inv {P R : PiProc} {α : Act} (h : PiLTS P α R) :
    ∀ (d : Name) (Q : PiProc) (β : Act),
      P = ren (shiftAt d) Q → α = renAct (shiftAt d) β →
      ∃ Q', PiLTS Q β Q' ∧ R = ren (targetRen β (shiftAt d)) Q' := by
  induction h with
  | outAct x y P =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i x₀ y₀ Q₀
    cases β <;> simp only [renAct] at hα
    · rename_i bx by_
      injection hα with hx hy
      have hbx : bx = x₀ := isInjective_shiftAt d bx x₀ hx.symm
      have hby : by_ = y₀ := isInjective_shiftAt d by_ y₀ hy.symm
      rw [hbx, hby]
      exact ⟨Q₀, .outAct x₀ y₀ Q₀, rfl⟩
    · exact Act.noConfusion hα
    · exact Act.noConfusion hα
    · exact Act.noConfusion hα
  | inpAct x y P =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i x₀ Q₀
    cases β <;> simp only [renAct] at hα
    · exact Act.noConfusion hα
    · exact Act.noConfusion hα
    · rename_i bx by_
      injection hα with hx hy
      have hbx : bx = x₀ := isInjective_shiftAt d bx x₀ hx.symm
      rw [hbx, hy]
      refine ⟨subst0 by_ Q₀, .inpAct x₀ by_ Q₀, ?_⟩
      simp only [targetRen]
      rw [ren_subst0]
    · exact Act.noConfusion hα
  | tauAct P =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    exact ⟨Q₀, .tauAct Q₀, rfl⟩
  | parFreeL Qr hfree htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    have hfreeβ : isFreeAct β = true := by
      rw [hα, isFreeAct_renAct] at hfree; exact hfree
    have htrT : targetRen β (shiftAt d) = shiftAt d := by
      cases β <;> simp [isFreeAct] at hfreeβ <;> rfl
    rcases ih d Q₁ β rfl hα with ⟨Q₁', hQ₁', hR⟩
    rw [htrT] at hR ⊢
    exact ⟨.par Q₁' Q₂, .parFreeL Q₂ hfreeβ hQ₁', by rw [hR]; rfl⟩
  | parFreeR Pl hfree htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    have hfreeβ : isFreeAct β = true := by
      rw [hα, isFreeAct_renAct] at hfree; exact hfree
    have htrT : targetRen β (shiftAt d) = shiftAt d := by
      cases β <;> simp [isFreeAct] at hfreeβ <;> rfl
    rcases ih d Q₂ β rfl hα with ⟨Q₂', hQ₂', hR⟩
    rw [htrT] at hR ⊢
    exact ⟨.par Q₁ Q₂', .parFreeR Q₁ hfreeβ hQ₂', by rw [hR]; rfl⟩
  | parBoundL Qr htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    rename_i bx
    rcases ih d Q₁ (.boundOut bx) rfl hα with ⟨Q₁', hQ₁', hR⟩
    refine ⟨.par Q₁' (shift Q₂), .parBoundL Q₂ hQ₁', ?_⟩
    simp only [targetRen, ren] at hR ⊢
    rw [hR, ren_lift_shift]
  | parBoundR Pl htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    rename_i bx
    rcases ih d Q₂ (.boundOut bx) rfl hα with ⟨Q₂', hQ₂', hR⟩
    refine ⟨.par (shift Q₁) Q₂', .parBoundR Q₁ hQ₂', ?_⟩
    simp only [targetRen, ren] at hR ⊢
    rw [hR, ren_lift_shift]
  | @comL _ _ _ _ x y hOut hInp ihOut ihInp =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    have hfreeOut := piLTS_freeOut_freeIn hOut
    have hx_ne : x ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hfreeOut; exact Bool.noConfusion hfreeOut.1
    have hy_ne : y ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hfreeOut; exact Bool.noConfusion hfreeOut.2
    rcases exists_shiftAt_of_ne hx_ne with ⟨x₀, hx₀⟩
    rcases exists_shiftAt_of_ne hy_ne with ⟨y₀, hy₀⟩
    rcases ihOut d Q₁ (.freeOut x₀ y₀) rfl (by simp [renAct, hx₀, hy₀]) with ⟨Q₁', hQ₁', hR₁⟩
    rcases ihInp d Q₂ (.inp x₀ y₀) rfl (by simp [renAct, hx₀, hy₀]) with ⟨Q₂', hQ₂', hR₂⟩
    exact ⟨.par Q₁' Q₂', .comL hQ₁' hQ₂', by simp [targetRen, ren, hR₁, hR₂]⟩
  | @comR _ _ _ _ x y hInp hOut ihInp ihOut =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    have hfreeOut := piLTS_freeOut_freeIn hOut
    have hx_ne : x ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hfreeOut; exact Bool.noConfusion hfreeOut.1
    have hy_ne : y ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hfreeOut; exact Bool.noConfusion hfreeOut.2
    rcases exists_shiftAt_of_ne hx_ne with ⟨x₀, hx₀⟩
    rcases exists_shiftAt_of_ne hy_ne with ⟨y₀, hy₀⟩
    rcases ihInp d Q₁ (.inp x₀ y₀) rfl (by simp [renAct, hx₀, hy₀]) with ⟨Q₁', hQ₁', hR₁⟩
    rcases ihOut d Q₂ (.freeOut x₀ y₀) rfl (by simp [renAct, hx₀, hy₀]) with ⟨Q₂', hQ₂', hR₂⟩
    exact ⟨.par Q₁' Q₂', .comR hQ₁' hQ₂', by simp [targetRen, ren, hR₁, hR₂]⟩
  | @closeL _ _ _ _ x hBnd hInp ihBnd ihInp =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    have hx_free := piLTS_boundOut_freeIn hBnd
    have hx_ne : x ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hx_free; exact Bool.noConfusion hx_free
    rcases exists_shiftAt_of_ne hx_ne with ⟨x₀, hx₀⟩
    rcases ihBnd d Q₁ (.boundOut x₀) rfl (by simp [renAct, hx₀]) with ⟨Q₁', hQ₁', hR₁⟩
    have hsh : shift (ren (shiftAt d) Q₂) = ren (shiftAt (d + 1)) (shift Q₂) :=
      (ren_lift_shift (shiftAt d) Q₂).symm
    have hact : Act.inp (x + 1) 0 = renAct (shiftAt (d + 1)) (.inp (x₀ + 1) 0) := by
      simp [renAct, ← hx₀, shiftAt, liftN, lift]
    rcases ihInp (d + 1) (shift Q₂) (.inp (x₀ + 1) 0) hsh hact with ⟨Q₂', hQ₂', hR₂⟩
    exact ⟨.nu (.par Q₁' Q₂'), .closeL hQ₁' hQ₂', by simp [targetRen, ren, hR₁, hR₂]⟩
  | @closeR _ _ _ _ x hInp hBnd ihInp ihBnd =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₁ Q₂
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    have hx_free := piLTS_boundOut_freeIn hBnd
    have hx_ne : x ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hx_free; exact Bool.noConfusion hx_free
    rcases exists_shiftAt_of_ne hx_ne with ⟨x₀, hx₀⟩
    rcases ihBnd d Q₂ (.boundOut x₀) rfl (by simp [renAct, hx₀]) with ⟨Q₂', hQ₂', hR₂⟩
    have hsh : shift (ren (shiftAt d) Q₁) = ren (shiftAt (d + 1)) (shift Q₁) :=
      (ren_lift_shift (shiftAt d) Q₁).symm
    have hact : Act.inp (x + 1) 0 = renAct (shiftAt (d + 1)) (.inp (x₀ + 1) 0) := by
      simp [renAct, ← hx₀, shiftAt, liftN, lift]
    rcases ihInp (d + 1) (shift Q₁) (.inp (x₀ + 1) 0) hsh hact with ⟨Q₁', hQ₁', hR₁⟩
    exact ⟨.nu (.par Q₁' Q₂'), .closeR hQ₁' hQ₂', by simp [targetRen, ren, hR₁, hR₂]⟩
  | @openRule _ _ x htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    rename_i bx
    injection hα with hx
    have hact : Act.freeOut (x + 1) 0 =
        renAct (shiftAt (d + 1)) (.freeOut (bx + 1) 0) := by
      rw [hx]; rfl
    rcases ih (d + 1) Q₀ (.freeOut (bx + 1) 0) rfl hact with ⟨Q₀', hQ₀', hR⟩
    exact ⟨Q₀', .openRule hQ₀', hR⟩
  | resFree hfree htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    have hfreeβ : isFreeAct β = true := by
      rw [hα, isFreeAct_renAct] at hfree; exact hfree
    have htrT : targetRen β (shiftAt d) = shiftAt d := by
      cases β <;> simp [isFreeAct] at hfreeβ <;> rfl
    have htr2 : targetRen (renAct Nat.succ β) (shiftAt (d + 1)) = shiftAt (d + 1) := by
      cases β <;> simp [isFreeAct] at hfreeβ <;> rfl
    have hact : renAct Nat.succ (renAct (shiftAt d) β) =
        renAct (shiftAt (d + 1)) (renAct Nat.succ β) :=
      (renAct_lift_succ (shiftAt d) β).symm
    rcases ih (d + 1) Q₀ (renAct Nat.succ β) rfl (by rw [hα, hact]) with ⟨Q₀', hQ₀', hR⟩
    rw [htr2] at hR
    rw [htrT]
    exact ⟨.nu Q₀', .resFree hfreeβ hQ₀', by simp [ren, hR]⟩
  | @resBound _ _ x htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    rename_i bx
    injection hα with hx
    have hact : Act.boundOut (x + 1) =
        renAct (shiftAt (d + 1)) (.boundOut (bx + 1)) := by
      rw [hx]; rfl
    rcases ih (d + 1) Q₀ (.boundOut (bx + 1)) rfl hact with ⟨Q₀', hQ₀', hR⟩
    refine ⟨.nu (ren swap01 Q₀'), .resBound hQ₀', ?_⟩
    simp only [targetRen, ren] at hR ⊢
    rw [hR]
    change PiProc.nu (ren swap01 (ren (lift (lift (shiftAt d))) Q₀')) =
      PiProc.nu (ren (lift (lift (shiftAt d))) (ren swap01 Q₀'))
    rw [ren_lift_lift_swap01]
  | repFree hfree htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    have hfreeβ : isFreeAct β = true := by
      rw [hα, isFreeAct_renAct] at hfree; exact hfree
    have htrT : targetRen β (shiftAt d) = shiftAt d := by
      cases β <;> simp [isFreeAct] at hfreeβ <;> rfl
    rcases ih d Q₀ β rfl hα with ⟨Q₀', hQ₀', hR⟩
    rw [htrT] at hR ⊢
    exact ⟨.par Q₀' (.rep Q₀), .repFree hfreeβ hQ₀', by simp [ren, hR]⟩
  | repBound htr ih =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    rename_i bx
    rcases ih d Q₀ (.boundOut bx) rfl hα with ⟨Q₀', hQ₀', hR⟩
    refine ⟨.par Q₀' (shift (.rep Q₀)), .repBound hQ₀', ?_⟩
    simp only [targetRen, ren] at hR ⊢
    rw [hR, ren_lift_shift]
  | @repCom _ _ _ x y hOut hInp ihOut ihInp =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    have hfreeOut := piLTS_freeOut_freeIn hOut
    have hx_ne : x ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hfreeOut; exact Bool.noConfusion hfreeOut.1
    have hy_ne : y ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hfreeOut; exact Bool.noConfusion hfreeOut.2
    rcases exists_shiftAt_of_ne hx_ne with ⟨x₀, hx₀⟩
    rcases exists_shiftAt_of_ne hy_ne with ⟨y₀, hy₀⟩
    rcases ihOut d Q₀ (.freeOut x₀ y₀) rfl (by simp [renAct, hx₀, hy₀]) with ⟨Q₁', hQ₁', hR₁⟩
    rcases ihInp d Q₀ (.inp x₀ y₀) rfl (by simp [renAct, hx₀, hy₀]) with ⟨Q₂', hQ₂', hR₂⟩
    exact ⟨.par (.par Q₁' Q₂') (.rep Q₀), .repCom hQ₁' hQ₂', by simp [targetRen, ren, hR₁, hR₂]⟩
  | @repClose _ _ _ x hBnd hInp ihBnd ihInp =>
    intro d Q β hP hα
    cases Q <;> simp only [ren] at hP <;> cases hP
    rename_i Q₀
    cases β <;> simp only [renAct] at hα <;> try exact Act.noConfusion hα
    have hx_free := piLTS_boundOut_freeIn hBnd
    have hx_ne : x ≠ d := by
      intro heq; rw [heq, freeIn_shiftAt_self] at hx_free; exact Bool.noConfusion hx_free
    rcases exists_shiftAt_of_ne hx_ne with ⟨x₀, hx₀⟩
    rcases ihBnd d Q₀ (.boundOut x₀) rfl (by simp [renAct, hx₀]) with ⟨Q₁', hQ₁', hR₁⟩
    have hsh : shift (ren (shiftAt d) Q₀) = ren (shiftAt (d + 1)) (shift Q₀) :=
      (ren_lift_shift (shiftAt d) Q₀).symm
    have hact : Act.inp (x + 1) 0 = renAct (shiftAt (d + 1)) (.inp (x₀ + 1) 0) := by
      simp [renAct, ← hx₀, shiftAt, liftN, lift]
    rcases ihInp (d + 1) (shift Q₀) (.inp (x₀ + 1) 0) hsh hact with ⟨Q₂', hQ₂', hR₂⟩
    exact ⟨.par (.nu (.par Q₁' Q₂')) (.rep Q₀), .repClose hQ₁' hQ₂',
      by simp [targetRen, ren, hR₁, hR₂]⟩

/-- Specialization of `piLTS_ren_shiftAt_inv` at `d = 0` for free actions:
if `shift Q —renAct Nat.succ α→ R` with `isFreeAct α = true`, then `Q —α→ Q'` with `R = shift Q'`. -/
theorem piLTS_shift_free_inv {Q R : PiProc} {α : Act} (hfree : isFreeAct α = true)
    (h : PiLTS (shift Q) (renAct Nat.succ α) R) :
    ∃ Q', PiLTS Q α Q' ∧ R = shift Q' := by
  have htr : targetRen α (shiftAt 0) = Nat.succ := by
    cases α <;> simp [isFreeAct] at hfree <;> rfl
  rcases piLTS_ren_shiftAt_inv h 0 Q α rfl rfl with ⟨Q', hQ', hR⟩
  rw [htr] at hR
  exact ⟨Q', hQ', hR⟩

/-- Specialization of `piLTS_ren_shiftAt_inv` at `d = 0` for bound output:
if `shift Q —boundOut (x + 1)→ R`, then `Q —boundOut x→ Q'` with `R = ren (lift Nat.succ) Q'`. -/
theorem piLTS_shift_bound_inv {Q R : PiProc} {x : Name}
    (h : PiLTS (shift Q) (.boundOut (x + 1)) R) :
    ∃ Q', PiLTS Q (.boundOut x) Q' ∧ R = ren (lift Nat.succ) Q' :=
  piLTS_ren_shiftAt_inv h 0 Q (.boundOut x) rfl rfl

/-- Specialization at `d = 1` for `shift (shift Q) —inp (x + 2) 0→ R`:
recovers `shift Q —inp (x + 1) 0→ Q'` with `R = ren (lift Nat.succ) Q'`. -/
theorem piLTS_shift_shift_inp_zero_inv {Q R : PiProc} {x : Name}
    (h : PiLTS (shift (shift Q)) (.inp (x + 2) 0) R) :
    ∃ Q', PiLTS (shift Q) (.inp (x + 1) 0) Q' ∧ R = ren (lift Nat.succ) Q' := by
  have hsh : shift (shift Q) = ren (shiftAt 1) (shift Q) := (ren_lift_succ_shift Q).symm
  have hact : Act.inp (x + 2) 0 = renAct (shiftAt 1) (.inp (x + 1) 0) := rfl
  exact piLTS_ren_shiftAt_inv h 1 (shift Q) (.inp (x + 1) 0) hsh hact

/-- Helper: `PiProc.zero` has no LTS transitions. -/
theorem piLTS_zero_false {α : Act} {R : PiProc} (h : PiLTS .zero α R) : False := by
  cases h

/-- Helper: `nu zero` has no LTS transitions. -/
theorem piLTS_nu_zero_false {α : Act} {R : PiProc} (h : PiLTS (.nu .zero) α R) : False := by
  cases h with
  | openRule h' => exact piLTS_zero_false h'
  | resFree _ h' => exact piLTS_zero_false h'
  | resBound h' => exact piLTS_zero_false h'

/-- Helper: `structCong_sim_lts` base direction for `parComm`:
if `P | Q —α→ R`, then `∃ R', Q | P —α→ R' ∧ R ≡ R'`. -/
private theorem sim_parComm {P Q R : PiProc} {α : Act} (h : PiLTS (.par P Q) α R) :
    ∃ R', PiLTS (.par Q P) α R' ∧ StructCong R R' := by
  cases h with
  | parFreeL _ hfree hP =>
    exact ⟨.par Q _, .parFreeR Q hfree hP, .parComm _ Q⟩
  | parFreeR _ hfree hQ =>
    exact ⟨.par _ P, .parFreeL P hfree hQ, .parComm P _⟩
  | parBoundL _ hP =>
    exact ⟨.par (shift Q) _, .parBoundR Q hP, .parComm _ (shift Q)⟩
  | parBoundR _ hQ =>
    exact ⟨.par _ (shift P), .parBoundL P hQ, .parComm (shift P) _⟩
  | comL hP hQ =>
    exact ⟨.par _ _, .comR hQ hP, .parComm _ _⟩
  | comR hP hQ =>
    exact ⟨.par _ _, .comL hQ hP, .parComm _ _⟩
  | closeL hP hQ =>
    exact ⟨.nu (.par _ _), .closeR hQ hP, .congNu (.parComm _ _)⟩
  | closeR hP hQ =>
    exact ⟨.nu (.par _ _), .closeL hQ hP, .congNu (.parComm _ _)⟩

/-- Helper: forward direction of `parAssoc`: `(P | Q) | R —α→ T` implies `P | (Q | R) —α→ T' ≡ T`. -/
private theorem sim_parAssoc_fwd {P Q R T : PiProc} {α : Act}
    (h : PiLTS (.par (.par P Q) R) α T) :
    ∃ T', PiLTS (.par P (.par Q R)) α T' ∧ StructCong T T' := by
  cases h with
  | parFreeL _ hfree hPQ =>
    cases hPQ with
    | parFreeL _ _ hP =>
      exact ⟨.par _ (.par Q R), .parFreeL (.par Q R) hfree hP, .parAssoc _ Q R⟩
    | parFreeR _ _ hQ =>
      exact ⟨.par P (.par _ R), .parFreeR P hfree (.parFreeL R hfree hQ), .parAssoc P _ R⟩
    | comL hP hQ =>
      exact ⟨.par _ (.par _ R), .comL hP (.parFreeL R rfl hQ), .parAssoc _ _ R⟩
    | comR hP hQ =>
      exact ⟨.par _ (.par _ R), .comR hP (.parFreeL R rfl hQ), .parAssoc _ _ R⟩
    | closeL hP hQ =>
      exact ⟨.nu (.par _ (.par _ (shift R))),
        .closeL hP (.parFreeL (shift R) rfl hQ),
        .trans (.scopeExtrude _ R) (.congNu (.parAssoc _ _ (shift R)))⟩
    | closeR hP hQ =>
      exact ⟨.nu (.par _ (.par _ (shift R))),
        .closeR hP (.parBoundL R hQ),
        .trans (.scopeExtrude _ R) (.congNu (.parAssoc _ _ (shift R)))⟩
    | parBoundL => simp [isFreeAct] at hfree
    | parBoundR => simp [isFreeAct] at hfree
  | parFreeR _ hfree hR =>
    exact ⟨.par P (.par Q _), .parFreeR P hfree (.parFreeR Q hfree hR), .parAssoc P Q _⟩
  | parBoundL _ hPQ =>
    cases hPQ with
    | parBoundL _ hP =>
      exact ⟨.par _ (shift (.par Q R)), .parBoundL (.par Q R) hP,
        .parAssoc _ (shift Q) (shift R)⟩
    | parBoundR _ hQ =>
      exact ⟨.par (shift P) (.par _ (shift R)), .parBoundR P (.parBoundL R hQ),
        .parAssoc (shift P) _ (shift R)⟩
    | parFreeL _ hfree _ => simp [isFreeAct] at hfree
    | parFreeR _ hfree _ => simp [isFreeAct] at hfree
  | parBoundR _ hR =>
    exact ⟨.par (shift P) (.par (shift Q) _), .parBoundR P (.parBoundR Q hR),
      .parAssoc (shift P) (shift Q) _⟩
  | comL hPQ hR =>
    cases hPQ with
    | parFreeL _ _ hP =>
      exact ⟨.par _ (.par Q _), .comL hP (.parFreeR Q rfl hR), .parAssoc _ Q _⟩
    | parFreeR _ _ hQ =>
      exact ⟨.par P (.par _ _), .parFreeR P rfl (.comL hQ hR), .parAssoc P _ _⟩
  | comR hPQ hR =>
    cases hPQ with
    | parFreeL _ _ hP =>
      exact ⟨.par _ (.par Q _), .comR hP (.parFreeR Q rfl hR), .parAssoc _ Q _⟩
    | parFreeR _ _ hQ =>
      exact ⟨.par P (.par _ _), .parFreeR P rfl (.comR hQ hR), .parAssoc P _ _⟩
  | closeL hPQ hR =>
    cases hPQ with
    | parBoundL _ hP =>
      exact ⟨.nu (.par _ (.par (shift Q) _)),
        .closeL hP (.parFreeR (shift Q) rfl hR),
        .congNu (.parAssoc _ (shift Q) _)⟩
    | parBoundR _ hQ =>
      exact ⟨.par P (.nu (.par _ _)),
        .parFreeR P rfl (.closeL hQ hR),
        .trans (.congNu (.parAssoc (shift P) _ _))
          (.symm (structCong_scopeExtrude_right P _))⟩
    | parFreeL _ hfree _ => simp [isFreeAct] at hfree
    | parFreeR _ hfree _ => simp [isFreeAct] at hfree
  | closeR hPQ hR =>
    cases hPQ with
    | parFreeL _ _ hP =>
      exact ⟨.nu (.par _ (.par (shift Q) _)),
        .closeR hP (.parBoundR Q hR),
        .congNu (.parAssoc _ (shift Q) _)⟩
    | parFreeR _ _ hQ =>
      exact ⟨.par P (.nu (.par _ _)),
        .parFreeR P rfl (.closeR hQ hR),
        .trans (.congNu (.parAssoc (shift P) _ _))
          (.symm (structCong_scopeExtrude_right P _))⟩

/-- Helper: backward direction of `parAssoc`: `P | (Q | R) —α→ T` implies `(P | Q) | R —α→ T' ≡ T`. -/
private theorem sim_parAssoc_bwd {P Q R T : PiProc} {α : Act}
    (h : PiLTS (.par P (.par Q R)) α T) :
    ∃ T', PiLTS (.par (.par P Q) R) α T' ∧ StructCong T T' := by
  cases h with
  | parFreeL _ hfree hP =>
    exact ⟨.par (.par _ Q) R, .parFreeL R hfree (.parFreeL Q hfree hP), .symm (.parAssoc _ Q R)⟩
  | parFreeR _ hfree hQR =>
    cases hQR with
    | parFreeL _ _ hQ =>
      exact ⟨.par (.par P _) R, .parFreeL R hfree (.parFreeR P hfree hQ), .symm (.parAssoc P _ R)⟩
    | parFreeR _ _ hR =>
      exact ⟨.par (.par P Q) _, .parFreeR (.par P Q) hfree hR, .symm (.parAssoc P Q _)⟩
    | comL hQ hR =>
      exact ⟨.par (.par P _) _, .comL (.parFreeR P rfl hQ) hR, .symm (.parAssoc P _ _)⟩
    | comR hQ hR =>
      exact ⟨.par (.par P _) _, .comR (.parFreeR P rfl hQ) hR, .symm (.parAssoc P _ _)⟩
    | closeL hQ hR =>
      exact ⟨.nu (.par (.par (shift P) _) _),
        .closeL (.parBoundR P hQ) hR,
        .trans (structCong_scopeExtrude_right P _) (.congNu (.symm (.parAssoc (shift P) _ _)))⟩
    | closeR hQ hR =>
      exact ⟨.nu (.par (.par (shift P) _) _),
        .closeR (.parFreeR (shift P) rfl hQ) hR,
        .trans (structCong_scopeExtrude_right P _) (.congNu (.symm (.parAssoc (shift P) _ _)))⟩
    | parBoundL => simp [isFreeAct] at hfree
    | parBoundR => simp [isFreeAct] at hfree
  | parBoundL _ hP =>
    exact ⟨.par (.par _ (shift Q)) (shift R), .parBoundL R (.parBoundL Q hP),
      .symm (.parAssoc _ (shift Q) (shift R))⟩
  | parBoundR _ hQR =>
    cases hQR with
    | parBoundL _ hQ =>
      exact ⟨.par (.par (shift P) _) (shift R), .parBoundL R (.parBoundR P hQ),
        .symm (.parAssoc (shift P) _ (shift R))⟩
    | parBoundR _ hR =>
      exact ⟨.par (shift (.par P Q)) _, .parBoundR (.par P Q) hR,
        .symm (.parAssoc (shift P) (shift Q) _)⟩
    | parFreeL _ hfree _ => simp [isFreeAct] at hfree
    | parFreeR _ hfree _ => simp [isFreeAct] at hfree
  | comL hP hQR =>
    cases hQR with
    | parFreeL _ _ hQ =>
      exact ⟨.par (.par _ _) R, .parFreeL R rfl (.comL hP hQ), .symm (.parAssoc _ _ R)⟩
    | parFreeR _ _ hR =>
      exact ⟨.par (.par _ Q) _, .comL (.parFreeL Q rfl hP) hR, .symm (.parAssoc _ Q _)⟩
  | comR hP hQR =>
    cases hQR with
    | parFreeL _ _ hQ =>
      exact ⟨.par (.par _ _) R, .parFreeL R rfl (.comR hP hQ), .symm (.parAssoc _ _ R)⟩
    | parFreeR _ _ hR =>
      exact ⟨.par (.par _ Q) _, .comR (.parFreeL Q rfl hP) hR, .symm (.parAssoc _ Q _)⟩
  | closeL hP hQR =>
    cases hQR with
    | parFreeL _ _ hQ =>
      exact ⟨.par (.nu (.par _ _)) R,
        .parFreeL R rfl (.closeL hP hQ),
        .trans (.congNu (.symm (.parAssoc _ _ (shift R)))) (.symm (.scopeExtrude _ R))⟩
    | parFreeR _ _ hR =>
      exact ⟨.nu (.par (.par _ (shift Q)) _),
        .closeL (.parBoundL Q hP) hR,
        .congNu (.symm (.parAssoc _ (shift Q) _))⟩
  | closeR hP hQR =>
    cases hQR with
    | parBoundL _ hQ =>
      exact ⟨.par (.nu (.par _ _)) R,
        .parFreeL R rfl (.closeR hP hQ),
        .trans (.congNu (.symm (.parAssoc _ _ (shift R)))) (.symm (.scopeExtrude _ R))⟩
    | parBoundR _ hR =>
      exact ⟨.nu (.par (.par _ (shift Q)) _),
        .closeR (.parFreeL (shift Q) rfl hP) hR,
        .congNu (.symm (.parAssoc _ (shift Q) _))⟩
    | parFreeL _ hfree _ => simp [isFreeAct] at hfree
    | parFreeR _ hfree _ => simp [isFreeAct] at hfree

/-- Helper: forward direction of `scopeExtrude`:
`(nu P) | Q —α→ R` implies `nu (P | shift Q) —α→ R' ≡ R`. -/
private theorem sim_scopeExtrude_fwd {P Q R : PiProc} {α : Act}
    (h : PiLTS (.par (.nu P) Q) α R) :
    ∃ R', PiLTS (.nu (.par P (shift Q))) α R' ∧ StructCong R R' := by
  cases h with
  | parFreeL _ hfree hNuP =>
    cases hNuP with
    | resFree _ hP =>
      exact ⟨.nu (.par _ (shift Q)),
        .resFree hfree (.parFreeL (shift Q) (by rw [isFreeAct_renAct]; exact hfree) hP),
        .scopeExtrude _ Q⟩
    | openRule => simp [isFreeAct] at hfree
    | resBound => simp [isFreeAct] at hfree
  | parFreeR _ hfree hQ =>
    exact ⟨.nu (.par P (shift _)),
      .resFree hfree (.parFreeR P (by rw [isFreeAct_renAct]; exact hfree)
        (piLTS_shift_free hfree hQ)),
      .scopeExtrude P _⟩
  | parBoundL _ hNuP =>
    cases hNuP with
    | openRule hP =>
      exact ⟨.par _ (shift Q),
        .openRule (.parFreeL (shift Q) rfl hP),
        .refl _⟩
    | resBound hP =>
      refine ⟨.nu (ren swap01 (.par _ (shift (shift Q)))),
        .resBound (.parBoundL (shift Q) hP), ?_⟩
      simp only [ren]
      rw [ren_swap01_shift_shift]
      exact .scopeExtrude (ren swap01 _) (shift Q)
    | resFree hfree _ => simp [isFreeAct] at hfree
  | parBoundR _ hQ =>
    refine ⟨.nu (ren swap01 (.par (shift P) (ren (lift Nat.succ) _))),
      .resBound (.parBoundR P (piLTS_shift_bound hQ)), ?_⟩
    simp only [ren]
    rw [ren_swap01_lift_shift, ren_swap01_shift]
    exact .scopeExtrude (ren (lift Nat.succ) P) _
  | comL hNuP hQ =>
    cases hNuP with
    | resFree _ hP =>
      exact ⟨.nu (.par _ (shift _)),
        .resFree rfl (.comL hP (piLTS_shift_free rfl hQ)),
        .scopeExtrude _ _⟩
  | comR hNuP hQ =>
    cases hNuP with
    | resFree _ hP =>
      exact ⟨.nu (.par _ (shift _)),
        .resFree rfl (.comR hP (piLTS_shift_free rfl hQ)),
        .scopeExtrude _ _⟩
  | @closeL _ _ _ Q' x hNuP hQ =>
    cases hNuP with
    | openRule hP =>
      exact ⟨.nu (.par _ _), .resFree rfl (.comL hP hQ), .refl _⟩
    | @resBound _ P' _ hP =>
      have hQ' : PiLTS (shift (shift Q)) (.inp (x + 2) 0) (ren (lift Nat.succ) Q') := by
        have htmp := piLTS_ren hQ (lift Nat.succ)
        dsimp only [renAct, targetRen, lift] at htmp
        rw [ren_lift_succ_shift] at htmp
        exact htmp
      refine ⟨.nu (.nu (.par P' (ren (lift Nat.succ) Q'))),
        .resFree rfl (.closeL hP hQ'), ?_⟩
      refine .trans (.congNu (.scopeExtrude (ren swap01 P') Q')) ?_
      refine .trans (.nuSwap _) (.congNu (.congNu ?_))
      simp only [ren]
      rw [ren_swap01_swap01, ren_swap01_shift]
      exact .refl _
    | resFree hfree _ => simp [isFreeAct] at hfree
  | @closeR _ _ _ Q' x hNuP hQ =>
    cases hNuP with
    | @resFree _ P' _ _ hP =>
      have hP' : PiLTS (shift P) (.inp (x + 2) 0) (ren swap01 P') := by
        have htmp := piLTS_swap01_free rfl hP
        dsimp only [renAct, swap01] at htmp
        rw [ren_swap01_lift_shift] at htmp
        exact htmp
      refine ⟨.nu (.nu (.par (ren swap01 P') (ren (lift Nat.succ) Q'))),
        .resFree rfl (.closeR hP' (piLTS_shift_bound hQ)), ?_⟩
      refine .trans (.congNu (.scopeExtrude P' Q')) ?_
      refine .trans (.nuSwap _) (.congNu (.congNu ?_))
      simp only [ren]
      rw [ren_swap01_shift]
      exact .refl _

/-- Helper: backward direction of `scopeExtrude`:
`nu (P | shift Q) —α→ R` implies `(nu P) | Q —α→ R' ≡ R`. -/
private theorem sim_scopeExtrude_bwd {P Q R : PiProc} {α : Act}
    (h : PiLTS (.nu (.par P (shift Q))) α R) :
    ∃ R', PiLTS (.par (.nu P) Q) α R' ∧ StructCong R R' := by
  cases h with
  | openRule hPQ =>
    cases hPQ with
    | parFreeL _ _ hP =>
      exact ⟨.par _ (shift Q), .parBoundL Q (.openRule hP), .refl _⟩
    | parFreeR _ _ hQ =>
      exact False.elim (piLTS_shift_not_freeOut_zero hQ)
  | resFree hfree hPQ =>
    generalize hβ : renAct Nat.succ α = β at hPQ
    cases hPQ with
    | parFreeL _ _ hP =>
      subst hβ
      exact ⟨.par (.nu _) Q,
        .parFreeL Q hfree (.resFree hfree hP),
        .symm (.scopeExtrude _ Q)⟩
    | parFreeR _ _ hQ =>
      subst hβ
      rcases piLTS_shift_free_inv hfree hQ with ⟨Q', hQ', rfl⟩
      exact ⟨.par (.nu P) Q',
        .parFreeR (.nu P) hfree hQ',
        .symm (.scopeExtrude P Q')⟩
    | parBoundL _ _ =>
      cases α <;> simp [isFreeAct] at hfree <;> simp [renAct] at hβ
    | parBoundR _ _ =>
      cases α <;> simp [isFreeAct] at hfree <;> simp [renAct] at hβ
    | comL hP hQ =>
      cases α <;> simp [renAct] at hβ
      rename_i P' Q' x y
      cases x with
      | zero =>
        have h0 := piLTS_inp_freeIn hQ
        rw [freeIn_zero_shift] at h0
        exact Bool.noConfusion h0
      | succ x' =>
        cases y with
        | zero =>
          exact ⟨.nu (.par P' Q'), .closeL (.openRule hP) hQ, .refl _⟩
        | succ y' =>
          rcases piLTS_shift_free_inv (α := .inp x' y') rfl hQ with ⟨Q'', hQ'', rfl⟩
          exact ⟨.par (.nu P') Q'',
            .comL (.resFree rfl hP) hQ'',
            .symm (.scopeExtrude P' Q'')⟩
    | comR hP hQ =>
      cases α <;> simp [renAct] at hβ
      rename_i P' Q' x y
      have hfreeQ := piLTS_freeOut_freeIn hQ
      cases x with
      | zero =>
        rw [freeIn_zero_shift] at hfreeQ
        exact Bool.noConfusion hfreeQ.1
      | succ x' =>
        cases y with
        | zero =>
          rw [freeIn_zero_shift] at hfreeQ
          exact Bool.noConfusion hfreeQ.2
        | succ y' =>
          rcases piLTS_shift_free_inv (α := .freeOut x' y') rfl hQ with ⟨Q'', hQ'', rfl⟩
          exact ⟨.par (.nu P') Q'',
            .comR (.resFree rfl hP) hQ'',
            .symm (.scopeExtrude P' Q'')⟩
    | closeL hP hQ =>
      cases α <;> simp [renAct] at hβ
      rename_i P' Q' x
      cases x with
      | zero =>
        have h1 := piLTS_inp_freeIn hQ
        simp only [freeIn_succ_shift, freeIn_zero_shift] at h1
        exact Bool.noConfusion h1
      | succ x' =>
        rcases piLTS_shift_shift_inp_zero_inv hQ with ⟨Q'', hQ'', rfl⟩
        refine ⟨.nu (.par (.nu (ren swap01 P')) Q''),
          .closeL (.resBound hP) hQ'', ?_⟩
        refine .trans (.nuSwap _) (.congNu ?_)
        simp only [ren]
        rw [ren_swap01_lift_shift]
        exact .symm (.scopeExtrude (ren swap01 P') Q'')
    | closeR hP hQ =>
      cases α <;> simp [renAct] at hβ
      rename_i P' Q' x
      cases x with
      | zero =>
        have h0 := piLTS_boundOut_freeIn hQ
        rw [freeIn_zero_shift] at h0
        exact Bool.noConfusion h0
      | succ x' =>
        rcases piLTS_shift_bound_inv hQ with ⟨Q'', hQ'', rfl⟩
        have hP' : PiLTS (ren (lift Nat.succ) P) (.inp (x' + 2) 1) (ren swap01 P') := by
          have := piLTS_swap01_free rfl hP
          rw [ren_swap01_shift] at this
          exact this
        refine ⟨.nu (.par (.nu (ren swap01 P')) Q''),
          .closeR (.resFree rfl hP') hQ'', ?_⟩
        refine .trans (.nuSwap _) (.congNu ?_)
        simp only [ren]
        rw [ren_swap01_lift_shift]
        exact .symm (.scopeExtrude (ren swap01 P') Q'')
  | resBound hPQ =>
    cases hPQ with
    | parBoundL _ hP =>
      refine ⟨.par (.nu (ren swap01 _)) (shift Q),
        .parBoundL Q (.resBound hP), ?_⟩
      simp only [ren]
      rw [ren_swap01_shift_shift]
      exact .symm (.scopeExtrude (ren swap01 _) (shift Q))
    | parBoundR _ hQ =>
      rcases piLTS_shift_bound_inv hQ with ⟨Q', hQ', rfl⟩
      refine ⟨.par (shift (.nu P)) Q',
        .parBoundR (.nu P) hQ', ?_⟩
      simp only [ren]
      rw [ren_swap01_shift, ren_swap01_lift_shift]
      exact .symm (.scopeExtrude (ren (lift Nat.succ) P) Q')
    | parFreeL _ hfree _ => simp [isFreeAct] at hfree
    | parFreeR _ hfree _ => simp [isFreeAct] at hfree

/-- Helper: one direction of `nuSwap`:
`nu (nu P) —α→ R` implies `nu (nu (ren swap01 P)) —α→ R' ≡ R`. -/
private theorem sim_nuSwap {P R : PiProc} {α : Act} (h : PiLTS (.nu (.nu P)) α R) :
    ∃ R', PiLTS (.nu (.nu (ren swap01 P))) α R' ∧ StructCong R R' := by
  cases h with
  | openRule hNu =>
    cases hNu with
    | resFree _ hP =>
      have hP' : PiLTS (ren swap01 P) (.freeOut (_ + 2) 0) (ren swap01 _) :=
        piLTS_swap01_free rfl hP
      refine ⟨.nu (ren swap01 (ren swap01 _)), .resBound (.openRule hP'), ?_⟩
      rw [ren_swap01_swap01]
      exact .refl _
  | resFree hfree hNu =>
    generalize hβ : renAct Nat.succ α = β at hNu
    cases hNu with
    | @resFree _ P' _ _ hP =>
      subst hβ
      have hP' : PiLTS (ren swap01 P) (renAct Nat.succ (renAct Nat.succ α)) (ren swap01 P') := by
        have := piLTS_swap01_free (by rw [isFreeAct_renAct, isFreeAct_renAct]; exact hfree) hP
        rw [renAct_swap01_succ_succ] at this
        exact this
      exact ⟨.nu (.nu (ren swap01 P')),
        .resFree hfree (.resFree (by rw [isFreeAct_renAct]; exact hfree) hP'),
        .nuSwap P'⟩
    | openRule _ =>
      cases α <;> simp [isFreeAct] at hfree <;> simp [renAct] at hβ
    | resBound _ =>
      cases α <;> simp [isFreeAct] at hfree <;> simp [renAct] at hβ
  | @resBound _ _ x hNu =>
    cases hNu with
    | openRule hP =>
      have hP' : PiLTS (ren swap01 P) (.freeOut (x + 2) 1) (ren swap01 _) :=
        piLTS_swap01_free rfl hP
      exact ⟨.nu (ren swap01 _), .openRule (.resFree rfl hP'), .refl _⟩
    | @resBound _ P' _ hP =>
      have hP' : PiLTS (ren swap01 P) (.boundOut (x + 2)) (ren (lift swap01) P') :=
        piLTS_ren hP swap01
      refine ⟨.nu (ren swap01 (.nu (ren swap01 (ren (lift swap01) P')))),
        .resBound (.resBound hP'), ?_⟩
      simp only [ren]
      refine .trans (.nuSwap _) (.congNu (.congNu ?_))
      rw [ren_braid_swap01_lift]
      exact .refl _
    | resFree hfree _ => simp [isFreeAct] at hfree

/-- Helper: forward direction of `repUnfold`:
`rep P —α→ R` implies `P | rep P —α→ R' ≡ R`. -/
private theorem sim_repUnfold_fwd {P R : PiProc} {α : Act} (h : PiLTS (.rep P) α R) :
    ∃ R', PiLTS (.par P (.rep P)) α R' ∧ StructCong R R' := by
  cases h with
  | repFree hfree hP =>
    exact ⟨.par _ (.rep P), .parFreeL (.rep P) hfree hP, .refl _⟩
  | repBound hP =>
    exact ⟨.par _ (shift (.rep P)), .parBoundL (.rep P) hP, .refl _⟩
  | repCom hOut hInp =>
    exact ⟨.par _ (.par _ (.rep P)), .comL hOut (.repFree rfl hInp), .parAssoc _ _ (.rep P)⟩
  | repClose hBnd hInp =>
    refine ⟨.nu (.par _ (.par _ (shift (.rep P)))),
      .closeL hBnd (.repFree rfl hInp), ?_⟩
    exact .trans (.scopeExtrude _ (.rep P)) (.congNu (.parAssoc _ _ (shift (.rep P))))

/-- Helper: backward direction of `repUnfold`:
`P | rep P —α→ R` implies `rep P —α→ R' ≡ R`. -/
private theorem sim_repUnfold_bwd {P R : PiProc} {α : Act} (h : PiLTS (.par P (.rep P)) α R) :
    ∃ R', PiLTS (.rep P) α R' ∧ StructCong R R' := by
  cases h with
  | parFreeL _ hfree hP =>
    exact ⟨.par _ (.rep P), .repFree hfree hP, .refl _⟩
  | parFreeR _ hfree hRep =>
    cases hRep with
    | repFree _ hP =>
      exact ⟨.par _ (.rep P), .repFree hfree hP,
        .trans (.parComm P (.par _ (.rep P)))
          (.trans (.parAssoc _ (.rep P) P)
            (.congPar (.refl _) (.trans (.parComm (.rep P) P) (.symm (.repUnfold P)))))⟩
    | repCom hOut hInp =>
      refine ⟨.par (.par _ _) (.rep P), .repCom hOut hInp, ?_⟩
      exact .trans (.parComm P (.par (.par _ _) (.rep P)))
        (.trans (.parAssoc (.par _ _) (.rep P) P)
          (.congPar (.refl _) (.trans (.parComm (.rep P) P) (.symm (.repUnfold P)))))
    | repClose hBnd hInp =>
      refine ⟨.par (.nu (.par _ _)) (.rep P), .repClose hBnd hInp, ?_⟩
      exact .trans (.parComm P (.par (.nu (.par _ _)) (.rep P)))
        (.trans (.parAssoc (.nu (.par _ _)) (.rep P) P)
          (.congPar (.refl _) (.trans (.parComm (.rep P) P) (.symm (.repUnfold P)))))
    | repBound _ => simp [isFreeAct] at hfree
  | parBoundL _ hP =>
    exact ⟨.par _ (shift (.rep P)), .repBound hP, .refl _⟩
  | parBoundR _ hRep =>
    cases hRep with
    | repBound hP =>
      refine ⟨.par _ (shift (.rep P)), .repBound hP, ?_⟩
      have hrep : StructCong (.par (shift (.rep P)) (shift P)) (shift (.rep P)) :=
        .trans (.parComm _ _) (.symm (structCong_shift (.repUnfold P)))
      exact .trans (.parComm (shift P) (.par _ (shift (.rep P))))
        (.trans (.parAssoc _ (shift (.rep P)) (shift P)) (.congPar (.refl _) hrep))
    | repFree hfree _ => simp [isFreeAct] at hfree
  | comL hP hRep =>
    cases hRep with
    | repFree _ hInp =>
      exact ⟨.par (.par _ _) (.rep P), .repCom hP hInp, .symm (.parAssoc _ _ (.rep P))⟩
  | comR hP hRep =>
    cases hRep with
    | repFree _ hOut =>
      exact ⟨.par (.par _ _) (.rep P), .repCom hOut hP,
        .trans (.symm (.parAssoc _ _ (.rep P))) (.congPar (.parComm _ _) (.refl _))⟩
  | closeL hP hRep =>
    cases hRep with
    | repFree _ hInp =>
      exact ⟨.par (.nu (.par _ _)) (.rep P), .repClose hP hInp,
        .trans (.congNu (.symm (.parAssoc _ _ (shift (.rep P))))) (.symm (.scopeExtrude _ (.rep P)))⟩
  | closeR hP hRep =>
    cases hRep with
    | repBound hBnd =>
      exact ⟨.par (.nu (.par _ _)) (.rep P), .repClose hBnd hP,
        .trans (.congNu (.trans (.symm (.parAssoc _ _ (shift (.rep P))))
          (.congPar (.parComm _ _) (.refl _)))) (.symm (.scopeExtrude _ (.rep P)))⟩
    | repFree hfree _ => simp [isFreeAct] at hfree

/-- **Renaming-Generalized Structural Congruence Simulation (`structCong_sim_lts_ren`):**
For every `P ≡ Q` and every channel renaming `ρ`, `ren ρ P` and `ren ρ Q` strongly simulate each
other's labeled transitions modulo `StructCong`. Generalizing over `ρ` closes the `closeL`/`closeR`
and `repClose` induction steps directly, since `shift (ren ρ Q) = ren (fun n => ρ n + 1) Q`. -/
theorem structCong_sim_lts_ren {P Q : PiProc} (h : StructCong P Q) :
    ∀ ρ : Name → Name,
      (∀ {α P'}, PiLTS (ren ρ P) α P' → ∃ Q', PiLTS (ren ρ Q) α Q' ∧ StructCong P' Q') ∧
      (∀ {α Q'}, PiLTS (ren ρ Q) α Q' → ∃ P', PiLTS (ren ρ P) α P' ∧ StructCong Q' P') := by
  induction h with
  | refl P =>
    intro ρ
    exact ⟨fun h => ⟨_, h, .refl _⟩, fun h => ⟨_, h, .refl _⟩⟩
  | symm _ ih =>
    intro ρ
    exact ⟨(ih ρ).2, (ih ρ).1⟩
  | trans _ _ ih₁ ih₂ =>
    intro ρ
    refine ⟨?_, ?_⟩
    · intro α P' hP
      rcases (ih₁ ρ).1 hP with ⟨R', hR', hPR⟩
      rcases (ih₂ ρ).1 hR' with ⟨Q', hQ', hRQ⟩
      exact ⟨Q', hQ', .trans hPR hRQ⟩
    · intro α Q' hQ
      rcases (ih₂ ρ).2 hQ with ⟨R', hR', hQR⟩
      rcases (ih₁ ρ).2 hR' with ⟨P', hP', hRP⟩
      exact ⟨P', hP', .trans hQR hRP⟩
  | congOut x y hP _ =>
    intro ρ
    refine ⟨?_, ?_⟩
    · intro α R htr
      cases htr with
      | outAct => exact ⟨_, .outAct (ρ x) (ρ y) _, structCong_ren hP ρ⟩
    · intro α R htr
      cases htr with
      | outAct => exact ⟨_, .outAct (ρ x) (ρ y) _, structCong_ren (.symm hP) ρ⟩
  | congInp x hP _ =>
    intro ρ
    refine ⟨?_, ?_⟩
    · intro α R htr
      cases htr with
      | inpAct _ y => exact ⟨_, .inpAct (ρ x) y _, structCong_subst0 y (structCong_ren hP (lift ρ))⟩
    · intro α R htr
      cases htr with
      | inpAct _ y =>
        exact ⟨_, .inpAct (ρ x) y _, structCong_subst0 y (structCong_ren (.symm hP) (lift ρ))⟩
  | congTau hP _ =>
    intro ρ
    refine ⟨?_, ?_⟩
    · intro α R htr
      cases htr with
      | tauAct => exact ⟨_, .tauAct _, structCong_ren hP ρ⟩
    · intro α R htr
      cases htr with
      | tauAct => exact ⟨_, .tauAct _, structCong_ren (.symm hP) ρ⟩
  | congPar hP hQ ihP ihQ =>
    have half : ∀ {A A' B B' : PiProc},
        StructCong A A' → StructCong B B' →
        (∀ σ : Name → Name, ∀ {α R}, PiLTS (ren σ A) α R →
          ∃ R', PiLTS (ren σ A') α R' ∧ StructCong R R') →
        (∀ σ : Name → Name, ∀ {α R}, PiLTS (ren σ B) α R →
          ∃ R', PiLTS (ren σ B') α R' ∧ StructCong R R') →
        ∀ (ρ : Name → Name) {α R}, PiLTS (ren ρ (.par A B)) α R →
          ∃ R', PiLTS (ren ρ (.par A' B')) α R' ∧ StructCong R R' := by
      intro A A' B B' hA hB fA fB ρ α R htr
      simp only [ren] at htr ⊢
      cases htr with
      | parFreeL _ hfree hA' =>
        rcases fA ρ hA' with ⟨R', hR', hsc⟩
        exact ⟨.par R' (ren ρ B'), .parFreeL (ren ρ B') hfree hR',
          .congPar hsc (structCong_ren hB ρ)⟩
      | parFreeR _ hfree hB' =>
        rcases fB ρ hB' with ⟨R', hR', hsc⟩
        exact ⟨.par (ren ρ A') R', .parFreeR (ren ρ A') hfree hR',
          .congPar (structCong_ren hA ρ) hsc⟩
      | parBoundL _ hA' =>
        rcases fA ρ hA' with ⟨R', hR', hsc⟩
        exact ⟨.par R' (shift (ren ρ B')), .parBoundL (ren ρ B') hR',
          .congPar hsc (structCong_shift (structCong_ren hB ρ))⟩
      | parBoundR _ hB' =>
        rcases fB ρ hB' with ⟨R', hR', hsc⟩
        exact ⟨.par (shift (ren ρ A')) R', .parBoundR (ren ρ A') hR',
          .congPar (structCong_shift (structCong_ren hA ρ)) hsc⟩
      | comL hA' hB' =>
        rcases fA ρ hA' with ⟨A₁, hA₁, hscA⟩
        rcases fB ρ hB' with ⟨B₁, hB₁, hscB⟩
        exact ⟨.par A₁ B₁, .comL hA₁ hB₁, .congPar hscA hscB⟩
      | comR hA' hB' =>
        rcases fA ρ hA' with ⟨A₁, hA₁, hscA⟩
        rcases fB ρ hB' with ⟨B₁, hB₁, hscB⟩
        exact ⟨.par A₁ B₁, .comR hA₁ hB₁, .congPar hscA hscB⟩
      | closeL hA' hB' =>
        rename_i A₀ B₀ x₀
        rcases fA ρ hA' with ⟨A₁, hA₁, hscA⟩
        have hBsh : PiLTS (ren (fun n => ρ n + 1) B) (.inp (x₀ + 1) 0) B₀ := by
          simpa only [shift, ren_comp] using hB'
        rcases fB (fun n => ρ n + 1) hBsh with ⟨B₁, hB₁, hscB⟩
        have hB₁' : PiLTS (shift (ren ρ B')) (.inp (x₀ + 1) 0) B₁ := by
          simpa only [shift, ren_comp] using hB₁
        exact ⟨.nu (.par A₁ B₁), .closeL hA₁ hB₁', .congNu (.congPar hscA hscB)⟩
      | closeR hA' hB' =>
        rename_i A₀ B₀ x₀
        have hAsh : PiLTS (ren (fun n => ρ n + 1) A) (.inp (x₀ + 1) 0) A₀ := by
          simpa only [shift, ren_comp] using hA'
        rcases fA (fun n => ρ n + 1) hAsh with ⟨A₁, hA₁, hscA⟩
        have hA₁' : PiLTS (shift (ren ρ A')) (.inp (x₀ + 1) 0) A₁ := by
          simpa only [shift, ren_comp] using hA₁
        rcases fB ρ hB' with ⟨B₁, hB₁, hscB⟩
        exact ⟨.nu (.par A₁ B₁), .closeR hA₁' hB₁, .congNu (.congPar hscA hscB)⟩
    intro ρ
    exact ⟨half hP hQ (fun σ => (ihP σ).1) (fun σ => (ihQ σ).1) ρ,
      half (.symm hP) (.symm hQ) (fun σ => (ihP σ).2) (fun σ => (ihQ σ).2) ρ⟩
  | congNu hP ih =>
    have half : ∀ {A A' : PiProc},
        (∀ σ : Name → Name, ∀ {α R}, PiLTS (ren σ A) α R →
          ∃ R', PiLTS (ren σ A') α R' ∧ StructCong R R') →
        ∀ (ρ : Name → Name) {α R}, PiLTS (ren ρ (.nu A)) α R →
          ∃ R', PiLTS (ren ρ (.nu A')) α R' ∧ StructCong R R' := by
      intro A A' fA ρ α R htr
      simp only [ren] at htr ⊢
      cases htr with
      | openRule hA =>
        rcases fA (lift ρ) hA with ⟨R', hR', hsc⟩
        exact ⟨R', .openRule hR', hsc⟩
      | resFree hfree hA =>
        rcases fA (lift ρ) hA with ⟨R', hR', hsc⟩
        exact ⟨.nu R', .resFree hfree hR', .congNu hsc⟩
      | resBound hA =>
        rcases fA (lift ρ) hA with ⟨R', hR', hsc⟩
        exact ⟨.nu (ren swap01 R'), .resBound hR', .congNu (structCong_ren hsc swap01)⟩
    intro ρ
    exact ⟨half (fun σ => (ih σ).1) ρ, half (fun σ => (ih σ).2) ρ⟩
  | congRep hP ih =>
    have half : ∀ {A A' : PiProc},
        StructCong A A' →
        (∀ σ : Name → Name, ∀ {α R}, PiLTS (ren σ A) α R →
          ∃ R', PiLTS (ren σ A') α R' ∧ StructCong R R') →
        ∀ (ρ : Name → Name) {α R}, PiLTS (ren ρ (.rep A)) α R →
          ∃ R', PiLTS (ren ρ (.rep A')) α R' ∧ StructCong R R' := by
      intro A A' hA fA ρ α R htr
      simp only [ren] at htr ⊢
      cases htr with
      | repFree hfree hA' =>
        rcases fA ρ hA' with ⟨R', hR', hsc⟩
        exact ⟨.par R' (.rep (ren ρ A')), .repFree hfree hR',
          .congPar hsc (.congRep (structCong_ren hA ρ))⟩
      | repBound hA' =>
        rcases fA ρ hA' with ⟨R', hR', hsc⟩
        exact ⟨.par R' (shift (.rep (ren ρ A'))), .repBound hR',
          .congPar hsc (structCong_shift (.congRep (structCong_ren hA ρ)))⟩
      | repCom hOut hInp =>
        rcases fA ρ hOut with ⟨R₁, hR₁, hsc₁⟩
        rcases fA ρ hInp with ⟨R₂, hR₂, hsc₂⟩
        exact ⟨.par (.par R₁ R₂) (.rep (ren ρ A')), .repCom hR₁ hR₂,
          .congPar (.congPar hsc₁ hsc₂) (.congRep (structCong_ren hA ρ))⟩
      | repClose hBnd hInp =>
        rename_i A₀ B₀ x₀
        rcases fA ρ hBnd with ⟨R₁, hR₁, hsc₁⟩
        have hInpsh : PiLTS (ren (fun n => ρ n + 1) A) (.inp (x₀ + 1) 0) B₀ := by
          simpa only [shift, ren_comp] using hInp
        rcases fA (fun n => ρ n + 1) hInpsh with ⟨R₂, hR₂, hsc₂⟩
        have hR₂' : PiLTS (shift (ren ρ A')) (.inp (x₀ + 1) 0) R₂ := by
          simpa only [shift, ren_comp] using hR₂
        exact ⟨.par (.nu (.par R₁ R₂)) (.rep (ren ρ A')), .repClose hR₁ hR₂',
          .congPar (.congNu (.congPar hsc₁ hsc₂)) (.congRep (structCong_ren hA ρ))⟩
    intro ρ
    exact ⟨half hP (fun σ => (ih σ).1) ρ, half (.symm hP) (fun σ => (ih σ).2) ρ⟩
  | parComm P Q =>
    intro ρ
    exact ⟨sim_parComm, sim_parComm⟩
  | parAssoc P Q R =>
    intro ρ
    exact ⟨sim_parAssoc_fwd, sim_parAssoc_bwd⟩
  | parZero P =>
    intro ρ
    refine ⟨?_, ?_⟩
    · intro α R htr
      cases htr with
      | parFreeL _ _ hP => exact ⟨_, hP, .parZero _⟩
      | parFreeR _ _ h0 => exact False.elim (piLTS_zero_false h0)
      | parBoundL _ hP => exact ⟨_, hP, .parZero _⟩
      | parBoundR _ h0 => exact False.elim (piLTS_zero_false h0)
      | comL _ h0 => exact False.elim (piLTS_zero_false h0)
      | comR _ h0 => exact False.elim (piLTS_zero_false h0)
      | closeL _ h0 => exact False.elim (piLTS_zero_false h0)
      | closeR _ h0 => exact False.elim (piLTS_zero_false h0)
    · intro α R htr
      cases α with
      | freeOut x y => exact ⟨.par R .zero, .parFreeL .zero rfl htr, .symm (.parZero R)⟩
      | boundOut x => exact ⟨.par R .zero, .parBoundL .zero htr, .symm (.parZero R)⟩
      | inp x y => exact ⟨.par R .zero, .parFreeL .zero rfl htr, .symm (.parZero R)⟩
      | tau => exact ⟨.par R .zero, .parFreeL .zero rfl htr, .symm (.parZero R)⟩
  | scopeExtrude P Q =>
    intro ρ
    simp only [ren]
    rw [ren_lift_shift]
    exact ⟨sim_scopeExtrude_fwd, sim_scopeExtrude_bwd⟩
  | nuSwap P =>
    intro ρ
    simp only [ren]
    rw [ren_lift_lift_swap01]
    refine ⟨sim_nuSwap, ?_⟩
    intro α R htr
    rcases sim_nuSwap htr with ⟨R', hR', hsc⟩
    rw [ren_swap01_swap01] at hR'
    exact ⟨R', hR', hsc⟩
  | nuZero =>
    intro ρ
    exact ⟨fun h => False.elim (piLTS_nu_zero_false h), fun h => False.elim (piLTS_zero_false h)⟩
  | repUnfold P =>
    intro ρ
    exact ⟨sim_repUnfold_fwd, sim_repUnfold_bwd⟩

/-- **Structural Congruence Simulation Lemma (`structCong_sim_lts`):**
Whenever `P ≡ Q` and `P —α→ P'`, there exists `Q'` such that `Q —α→ Q'` and `P' ≡ Q'`. -/
theorem structCong_sim_lts {P Q P' : PiProc} {α : Act}
    (hsc : StructCong P Q) (htr : PiLTS P α P') :
    ∃ Q', PiLTS Q α Q' ∧ StructCong P' Q' := by
  have htr' : PiLTS (ren id P) α P' := by rw [ren_id]; exact htr
  rcases (structCong_sim_lts_ren hsc id).1 htr' with ⟨Q', hQ', hP'Q'⟩
  rw [ren_id] at hQ'
  exact ⟨Q', hQ', hP'Q'⟩

/-! ## Section 5: Structural Characterization of Transitions & Flagship Theorem 1 (Harmony Lemma) -/

/-- Renaming a `nuN n`-wrapped process pushes `ren` inside `n` binders via `liftN n ρ`. -/
theorem ren_nuN (n : Nat) (ρ : Name → Name) (P : PiProc) :
    ren ρ (nuN n P) = nuN n (ren (liftN n ρ) P) := by
  induction n generalizing ρ P with
  | zero => rfl
  | succ n ih =>
    simp only [nuN, ren]
    rw [ih (lift ρ) P]
    have hlift : liftN n (lift ρ) = liftN (n + 1) ρ := by
      clear ih P
      induction n generalizing ρ with
      | zero => rfl
      | succ k ihk => simp only [liftN]; exact congrArg lift (ihk ρ)
    rw [hlift]

/-- Helper evaluating `liftN n swap01` at index `n`: maps `n ↦ n + 1`. -/
theorem liftN_swap01_self (n : Nat) : liftN n swap01 n = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [liftN, lift, ih]

/-- Helper evaluating `liftN n swap01` at indices `k + 2 + n`: fixed pointwise. -/
theorem liftN_swap01_add_two (n k : Nat) : liftN n swap01 (k + 2 + n) = k + 2 + n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have heq : k + 2 + (m + 1) = (k + 2 + m) + 1 := Nat.add_assoc (k + 2) m 1
    rw [heq]
    simp only [liftN, lift, ih]

/-- Helper evaluating `liftN n (fun k => k + m)` at `x + n`: equals `x + n + m`. -/
theorem liftN_add_right (n m x : Nat) :
    liftN n (fun k => k + m) (x + n) = x + n + m := by
  induction n with
  | zero => simp [liftN]
  | succ k ih =>
    have h1 : x + (k + 1) = (x + k) + 1 := Nat.add_assoc x k 1
    have h2 : x + (k + 1) + m = (x + k + m) + 1 := by omega
    rw [h2, h1]
    simp only [liftN, lift, ih]

/-- Right-side multi-scope extrusion: `P | nuN n Q ≡ nuN n (shiftN n P | Q)`. -/
theorem structCong_scopeExtrude_nuN_right (n : Nat) (P Q : PiProc) :
    StructCong (.par P (nuN n Q)) (nuN n (.par (shiftN n P) Q)) :=
  .trans (.parComm P (nuN n Q))
    (.trans (structCong_scopeExtrude_nuN n Q P) (structCong_nuN n (.parComm Q (shiftN n P))))

/-- Four-way parallel interchange: `(A | B) | (C | D) ≡ (A | C) | (B | D)`. -/
theorem structCong_par_interchange (A B C D : PiProc) :
    StructCong (.par (.par A B) (.par C D)) (.par (.par A C) (.par B D)) :=
  .trans (.parAssoc A B (.par C D))
    (.trans (.congPar (.refl A)
      (.trans (.symm (.parAssoc B C D))
        (.trans (.congPar (.parComm B C) (.refl D)) (.parAssoc C B D))))
      (.symm (.parAssoc A C (.par B D))))

/-- **Structural Characterization of Free-Output Transitions (`lts_freeOut_struct`):**
Every free-output transition `P —x̄⟨y⟩→ P'` exposes an active output prefix `out (x + n) (y + n) R`
under `n` restrictions alongside a residual process `S`:
`P ≡ nuN n (out (x + n) (y + n) R | S)` and `P' ≡ nuN n (R | S)`. -/
theorem lts_freeOut_struct {P P' : PiProc} {x y : Name}
    (h : PiLTS P (.freeOut x y) P') :
    ∃ (n : Nat) (R S : PiProc),
      StructCong P (nuN n (.par (.out (x + n) (y + n) R) S)) ∧
      StructCong P' (nuN n (.par R S)) := by
  generalize hα : Act.freeOut x y = α at h
  induction h generalizing x y with
  | outAct x₀ y₀ P₀ =>
    injection hα with hx hy; subst hx; subst hy
    exact ⟨0, P₀, .zero, .symm (.parZero _), .symm (.parZero _)⟩
  | inpAct => cases hα
  | tauAct => cases hα
  | parFreeL Q _ _ ih =>
    rcases ih hα with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n Q), ?_, ?_⟩
    · refine .trans (.congPar hP (.refl Q)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n Q))
    · refine .trans (.congPar hP' (.refl Q)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc R S (shiftN n Q))
  | parFreeR Q _ _ ih =>
    rcases ih hα with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n Q), ?_, ?_⟩
    · refine .trans (.parComm Q _) (.trans (.congPar hP (.refl Q)) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n Q))
    · refine .trans (.parComm Q _) (.trans (.congPar hP' (.refl Q)) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc R S (shiftN n Q))
  | parBoundL => cases hα
  | parBoundR => cases hα
  | comL => cases hα
  | comR => cases hα
  | closeL => cases hα
  | closeR => cases hα
  | openRule => cases hα
  | resFree _ _ ih =>
    subst hα
    rcases ih rfl with ⟨n, R, S, hP, hP'⟩
    refine ⟨n + 1, R, S, ?_, ?_⟩
    · simp only [nuN]
      have hx : x + 1 + n = x + (n + 1) := by dsimp [Name] at *; omega
      have hy : y + 1 + n = y + (n + 1) := by dsimp [Name] at *; omega
      rw [hx, hy] at hP
      exact .congNu hP
    · exact .congNu hP'
  | resBound => cases hα
  | @repFree P₀ P₀' α₀ _ _ ih =>
    rcases ih hα with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n (.rep P₀)), ?_, ?_⟩
    · refine .trans (.repUnfold P₀) (.trans (.congPar hP (.refl _)) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ _) ?_
      exact structCong_nuN n (.parAssoc _ S _)
    · refine .trans (.congPar hP' (.refl _)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ _) ?_
      exact structCong_nuN n (.parAssoc R S _)
  | repBound => cases hα
  | repCom => cases hα
  | repClose => cases hα

/-- **Structural Characterization of Early-Input Transitions (`lts_inp_struct`):**
Every early-input transition `P —x(y)→ P'` exposes an active input prefix `inp (x + n) R` under
`n` restrictions alongside a residual process `S`:
`P ≡ nuN n (inp (x + n) R | S)` and `P' ≡ nuN n (subst0 (y + n) R | S)`. -/
theorem lts_inp_struct {P P' : PiProc} {x y : Name}
    (h : PiLTS P (.inp x y) P') :
    ∃ (n : Nat) (R S : PiProc),
      StructCong P (nuN n (.par (.inp (x + n) R) S)) ∧
      StructCong P' (nuN n (.par (subst0 (y + n) R) S)) := by
  generalize hα : Act.inp x y = α at h
  induction h generalizing x y with
  | outAct => cases hα
  | inpAct x₀ y₀ P₀ =>
    injection hα with hx hy; subst hx; subst hy
    exact ⟨0, P₀, .zero, .symm (.parZero _), .symm (.parZero _)⟩
  | tauAct => cases hα
  | parFreeL Q _ _ ih =>
    rcases ih hα with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n Q), ?_, ?_⟩
    · refine .trans (.congPar hP (.refl Q)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n Q))
    · refine .trans (.congPar hP' (.refl Q)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n Q))
  | parFreeR Q _ _ ih =>
    rcases ih hα with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n Q), ?_, ?_⟩
    · refine .trans (.parComm Q _) (.trans (.congPar hP (.refl Q)) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n Q))
    · refine .trans (.parComm Q _) (.trans (.congPar hP' (.refl Q)) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ Q) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n Q))
  | parBoundL => cases hα
  | parBoundR => cases hα
  | comL => cases hα
  | comR => cases hα
  | closeL => cases hα
  | closeR => cases hα
  | openRule => cases hα
  | resFree _ _ ih =>
    subst hα
    rcases ih rfl with ⟨n, R, S, hP, hP'⟩
    refine ⟨n + 1, R, S, ?_, ?_⟩
    · simp only [nuN]
      have hx : x + 1 + n = x + (n + 1) := by dsimp [Name] at *; omega
      rw [hx] at hP
      exact .congNu hP
    · simp only [nuN]
      have hy : y + 1 + n = y + (n + 1) := by dsimp [Name] at *; omega
      rw [hy] at hP'
      exact .congNu hP'
  | resBound => cases hα
  | @repFree P₀ P₀' α₀ _ _ ih =>
    rcases ih hα with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n (.rep P₀)), ?_, ?_⟩
    · refine .trans (.repUnfold P₀) (.trans (.congPar hP (.refl _)) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ _) ?_
      exact structCong_nuN n (.parAssoc _ S _)
    · refine .trans (.congPar hP' (.refl _)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ _) ?_
      exact structCong_nuN n (.parAssoc _ S _)
  | repBound => cases hα
  | repCom => cases hα
  | repClose => cases hα

/-- **Structural Characterization of Bound-Output Transitions (`lts_boundOut_struct`):**
Every scope-extruding bound-output transition `P —x̄(0)→ P'` exposes an outer restriction `nu`
binding the extruded channel (at index `n` inside `nuN n`), alongside an active output prefix
`out (x + 1 + n) n R` and residual `S`:
`P ≡ nu (nuN n (out (x + 1 + n) n R | S))` and `P' ≡ nuN n (R | S)`. -/
theorem lts_boundOut_struct {P P' : PiProc} {x : Name}
    (h : PiLTS P (.boundOut x) P') :
    ∃ (n : Nat) (R S : PiProc),
      StructCong P (.nu (nuN n (.par (.out (x + 1 + n) n R) S))) ∧
      StructCong P' (nuN n (.par R S)) := by
  generalize hα : Act.boundOut x = α at h
  induction h generalizing x with
  | outAct => cases hα
  | inpAct => cases hα
  | tauAct => cases hα
  | parFreeL _ hfree _ => subst hα; simp [isFreeAct] at hfree
  | parFreeR _ hfree _ => subst hα; simp [isFreeAct] at hfree
  | parBoundL Q _ ih =>
    injection hα with hx; subst hx
    rcases ih rfl with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n (shift Q)), ?_, ?_⟩
    · refine .trans (.congPar hP (.refl Q)) ?_
      refine .trans (.scopeExtrude _ Q) (.congNu ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ (shift Q)) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n (shift Q)))
    · refine .trans (.congPar hP' (.refl (shift Q))) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ (shift Q)) ?_
      exact structCong_nuN n (.parAssoc R S (shiftN n (shift Q)))
  | parBoundR Q _ ih =>
    injection hα with hx; subst hx
    rcases ih rfl with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n (shift Q)), ?_, ?_⟩
    · refine .trans (.parComm Q _) (.trans (.congPar hP (.refl Q)) ?_)
      refine .trans (.scopeExtrude _ Q) (.congNu ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ (shift Q)) ?_
      exact structCong_nuN n (.parAssoc _ S (shiftN n (shift Q)))
    · refine .trans (.parComm (shift Q) _) (.trans (.congPar hP' (.refl (shift Q))) ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ (shift Q)) ?_
      exact structCong_nuN n (.parAssoc R S (shiftN n (shift Q)))
  | comL => cases hα
  | comR => cases hα
  | closeL => cases hα
  | closeR => cases hα
  | openRule hOut =>
    injection hα with hx; subst hx
    rcases lts_freeOut_struct hOut with ⟨n, R, S, hP, hP'⟩
    rw [Nat.zero_add] at hP
    exact ⟨n, R, S, .congNu hP, hP'⟩
  | resFree hfree _ => subst hα; simp [isFreeAct] at hfree
  | resBound _ ih =>
    injection hα with hx; subst hx
    rcases ih rfl with ⟨n, R, S, hP, hP'⟩
    refine ⟨n + 1, ren (liftN n swap01) R, ren (liftN n swap01) S, ?_, ?_⟩
    · refine .trans (.congNu hP) (.trans (.nuSwap _) (.congNu ?_))
      rw [ren_nuN]
      simp only [nuN, ren]
      have hx1 : x + 1 + 1 + n = x + 2 + n := rfl
      have hx2 : x + 1 + (n + 1) = x + 2 + n := by dsimp [Name] at *; omega
      rw [hx1, hx2, liftN_swap01_add_two, liftN_swap01_self]
      exact .refl _
    · refine .trans (.congNu (structCong_ren hP' swap01)) ?_
      rw [ren_nuN]
      exact .refl _
  | repFree hfree _ => subst hα; simp [isFreeAct] at hfree
  | @repBound P₀ P₀' x₀ _ ih =>
    injection hα with hx; subst hx
    rcases ih rfl with ⟨n, R, S, hP, hP'⟩
    refine ⟨n, R, .par S (shiftN n (shift (.rep P₀))), ?_, ?_⟩
    · refine .trans (.repUnfold P₀) (.trans (.congPar hP (.refl _)) ?_)
      refine .trans (.scopeExtrude _ _) (.congNu ?_)
      refine .trans (structCong_scopeExtrude_nuN n _ _) ?_
      exact structCong_nuN n (.parAssoc _ S _)
    · refine .trans (.congPar hP' (.refl _)) ?_
      refine .trans (structCong_scopeExtrude_nuN n _ _) ?_
      exact structCong_nuN n (.parAssoc R S _)
  | repCom => cases hα
  | repClose => cases hα

/-- Core reduction builder from decomposed free-output and early-input forms:
if `A ≡ nuN n₁ (out (x + n₁) (y + n₁) R₁ | S₁)`, `A' ≡ nuN n₁ (R₁ | S₁)`,
`B ≡ nuN n₂ (inp (x + n₂) R₂ | S₂)`, and `B' ≡ nuN n₂ (subst0 (y + n₂) R₂ | S₂)`,
then `A | B → A' | B'`. -/
theorem piRed_of_freeOut_inp_struct
    {A A' B B' R₁ S₁ R₂ S₂ : PiProc} {n₁ n₂ x y : Name}
    (hA : StructCong A (nuN n₁ (.par (.out (x + n₁) (y + n₁) R₁) S₁)))
    (hA' : StructCong A' (nuN n₁ (.par R₁ S₁)))
    (hB : StructCong B (nuN n₂ (.par (.inp (x + n₂) R₂) S₂)))
    (hB' : StructCong B' (nuN n₂ (.par (subst0 (y + n₂) R₂) S₂))) :
    PiRed (.par A B) (.par A' B') := by
  let ρ : Name → Name := liftN n₂ (fun k => k + n₁)
  have hshiftB : StructCong (shiftN n₁ B)
      (nuN n₂ (.par (.inp (x + n₁ + n₂) (ren (lift ρ) R₂)) (ren ρ S₂))) := by
    have h1 := structCong_ren hB (fun k => k + n₁)
    rw [ren_nuN] at h1
    simp only [ren] at h1
    have hx : liftN n₂ (fun k => k + n₁) (x + n₂) = x + n₁ + n₂ := by
      rw [liftN_add_right]; dsimp [Name] at *; omega
    rw [hx] at h1
    exact h1
  have hshiftB' : StructCong (shiftN n₁ B')
      (nuN n₂ (.par (subst0 (y + n₁ + n₂) (ren (lift ρ) R₂)) (ren ρ S₂))) := by
    have h1 := structCong_ren hB' (fun k => k + n₁)
    rw [ren_nuN] at h1
    simp only [ren] at h1
    rw [ren_subst0] at h1
    have hy : liftN n₂ (fun k => k + n₁) (y + n₂) = y + n₁ + n₂ := by
      rw [liftN_add_right]; dsimp [Name] at *; omega
    rw [hy] at h1
    exact h1
  have hPre : StructCong (.par A B)
      (nuN n₁ (nuN n₂ (.par
        (.par (.out (x + n₁ + n₂) (y + n₁ + n₂) (shiftN n₂ R₁))
          (.inp (x + n₁ + n₂) (ren (lift ρ) R₂)))
        (.par (shiftN n₂ S₁) (ren ρ S₂))))) := by
    refine .trans (.congPar hA (.refl B)) ?_
    refine .trans (structCong_scopeExtrude_nuN n₁ _ B) (structCong_nuN n₁ ?_)
    refine .trans (.congPar (.refl _) hshiftB) ?_
    refine .trans (structCong_scopeExtrude_nuN_right n₂ _ _) (structCong_nuN n₂ ?_)
    exact structCong_par_interchange _ _ _ _
  have hStep : PiRed
      (nuN n₁ (nuN n₂ (.par
        (.par (.out (x + n₁ + n₂) (y + n₁ + n₂) (shiftN n₂ R₁))
          (.inp (x + n₁ + n₂) (ren (lift ρ) R₂)))
        (.par (shiftN n₂ S₁) (ren ρ S₂)))))
      (nuN n₁ (nuN n₂ (.par
        (.par (shiftN n₂ R₁) (subst0 (y + n₁ + n₂) (ren (lift ρ) R₂)))
        (.par (shiftN n₂ S₁) (ren ρ S₂))))) :=
    piRed_nuN n₁ (piRed_nuN n₂ (.parL _ (.comm _ _ _ _)))
  have hPost : StructCong
      (nuN n₁ (nuN n₂ (.par
        (.par (shiftN n₂ R₁) (subst0 (y + n₁ + n₂) (ren (lift ρ) R₂)))
        (.par (shiftN n₂ S₁) (ren ρ S₂)))))
      (.par A' B') := by
    refine .trans (structCong_nuN n₁ (structCong_nuN n₂ (structCong_par_interchange _ _ _ _))) ?_
    have hsh : shiftN n₂ (.par R₁ S₁) = .par (shiftN n₂ R₁) (shiftN n₂ S₁) := rfl
    refine .trans (structCong_nuN n₁
      (.symm (structCong_scopeExtrude_nuN_right n₂ (.par R₁ S₁)
        (.par (subst0 (y + n₁ + n₂) (ren (lift ρ) R₂)) (ren ρ S₂))))) ?_
    refine .trans (structCong_nuN n₁ (.congPar (.refl _) (.symm hshiftB'))) ?_
    refine .trans (.symm (structCong_scopeExtrude_nuN n₁ _ B')) ?_
    exact .congPar (.symm hA') (.refl B')
  exact .struct hPre hStep hPost

/-- Helper reduction for scope-closing communication `closeL`:
if `P —x̄(0)→ P'` and `shift Q —x+1(0)→ Q'`, then `P | Q → nu (P' | Q')`. -/
theorem piRed_of_closeL {P P' Q Q' : PiProc} {x : Name}
    (hBnd : PiLTS P (.boundOut x) P') (hInp : PiLTS (shift Q) (.inp (x + 1) 0) Q') :
    PiRed (.par P Q) (.nu (.par P' Q')) := by
  rcases lts_boundOut_struct hBnd with ⟨n₁, R₁, S₁, hP, hP'⟩
  rcases lts_inp_struct hInp with ⟨n₂, R₂, S₂, hQ, hQ'⟩
  have hA : StructCong (nuN n₁ (.par (.out (x + 1 + n₁) (0 + n₁) R₁) S₁))
      (nuN n₁ (.par (.out (x + 1 + n₁) (0 + n₁) R₁) S₁)) := .refl _
  have hredInner : PiRed (.par (nuN n₁ (.par (.out (x + 1 + n₁) (0 + n₁) R₁) S₁)) (shift Q))
      (.par P' Q') :=
    piRed_of_freeOut_inp_struct hA hP' hQ hQ'
  rw [Nat.zero_add] at hredInner
  exact .struct (.trans (.congPar hP (.refl Q)) (.scopeExtrude _ Q)) (.nu hredInner) (.refl _)

/-- **Harmony Lemma — Soundness (`lts_tau_to_red`):**
Every silent transition `P —τ→ Q` in the early `π`-calculus LTS implies a reduction `P → Q`. -/
theorem lts_tau_to_red {P Q : PiProc} (h : PiLTS P .tau Q) : PiRed P Q := by
  generalize hα : Act.tau = α at h
  induction h with
  | outAct => cases hα
  | inpAct => cases hα
  | tauAct P₀ => exact .tau P₀
  | parFreeL Q₀ _ _ ih => exact .parL Q₀ (ih hα)
  | parFreeR P₀ _ _ ih => exact piRed_parR P₀ (ih hα)
  | parBoundL => cases hα
  | parBoundR => cases hα
  | comL hOut hInp _ _ =>
    rcases lts_freeOut_struct hOut with ⟨n₁, R₁, S₁, hP, hP'⟩
    rcases lts_inp_struct hInp with ⟨n₂, R₂, S₂, hQ, hQ'⟩
    exact piRed_of_freeOut_inp_struct hP hP' hQ hQ'
  | comR hInp hOut _ _ =>
    rcases lts_freeOut_struct hOut with ⟨n₁, R₁, S₁, hQ, hQ'⟩
    rcases lts_inp_struct hInp with ⟨n₂, R₂, S₂, hP, hP'⟩
    exact .struct (.parComm _ _) (piRed_of_freeOut_inp_struct hQ hQ' hP hP') (.parComm _ _)
  | closeL hBnd hInp _ _ =>
    exact piRed_of_closeL hBnd hInp
  | closeR hInp hBnd _ _ =>
    exact .struct (.parComm _ _) (piRed_of_closeL hBnd hInp) (.congNu (.parComm _ _))
  | openRule => cases hα
  | resFree _ _ ih =>
    subst hα
    exact .nu (ih rfl)
  | resBound => cases hα
  | repFree _ _ ih =>
    exact .struct (.repUnfold _) (.parL _ (ih hα)) (.refl _)
  | repBound => cases hα
  | repCom hOut hInp _ _ =>
    rcases lts_freeOut_struct hOut with ⟨n₁, R₁, S₁, hP₁, hP₁'⟩
    rcases lts_inp_struct hInp with ⟨n₂, R₂, S₂, hP₂, hP₂'⟩
    have hred := piRed_of_freeOut_inp_struct hP₁ hP₁' hP₂ hP₂'
    exact .struct
      (.trans (.repUnfold _) (.trans (.congPar (.refl _) (.repUnfold _)) (.symm (.parAssoc _ _ _))))
      (.parL _ hred) (.refl _)
  | repClose hBnd hInp _ _ =>
    have hred := piRed_of_closeL hBnd hInp
    exact .struct
      (.trans (.repUnfold _) (.trans (.congPar (.refl _) (.repUnfold _)) (.symm (.parAssoc _ _ _))))
      (.parL _ hred) (.refl _)

/-- **Harmony Lemma — Completeness (`red_to_lts_tau`):**
Every reduction `P → Q` corresponds to a silent LTS transition `P —τ→ Q'` such that `Q' ≡ Q`. -/
theorem red_to_lts_tau {P Q : PiProc} (h : PiRed P Q) :
    ∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q := by
  induction h with
  | comm x y P₀ Q₀ =>
    exact ⟨.par P₀ (subst0 y Q₀), .comL (.outAct x y P₀) (.inpAct x y Q₀), .refl _⟩
  | tau P₀ =>
    exact ⟨P₀, .tauAct P₀, .refl P₀⟩
  | parL Q₀ _ ih =>
    rcases ih with ⟨P', hP', hsc⟩
    exact ⟨.par P' Q₀, .parFreeL Q₀ rfl hP', .congPar hsc (.refl Q₀)⟩
  | nu _ ih =>
    rcases ih with ⟨P', hP', hsc⟩
    exact ⟨.nu P', .resFree rfl hP', .congNu hsc⟩
  | struct h₁ _ h₂ ih =>
    rcases ih with ⟨R', hR', hR'Q'⟩
    rcases structCong_sim_lts (.symm h₁) hR' with ⟨R₀, hR₀, hR'R₀⟩
    exact ⟨R₀, hR₀, .trans (.symm hR'R₀) (.trans hR'Q' h₂)⟩

/-- **Flagship Theorem 1 — The Harmony Lemma (`harmony_lemma`):**
Silent labeled transitions modulo structural congruence coincide exactly with the monadic
`π`-calculus reduction relation (Milner 1992; Sangiorgi & Walker 2001):
`(∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q`. -/
theorem harmony_lemma (P Q : PiProc) :
    (∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q := by
  constructor
  · rintro ⟨Q', htr, hsc⟩
    exact .struct (.refl P) (lts_tau_to_red htr) hsc
  · intro hred
    exact red_to_lts_tau hred

/-- Multi-step silent LTS reachability modulo structural congruence. -/
inductive PiTauStar : PiProc → PiProc → Prop where
  | refl {P Q : PiProc} : StructCong P Q → PiTauStar P Q
  | step {P Q R : PiProc} : PiLTS P .tau Q → PiTauStar Q R → PiTauStar P R

/-- Multi-step Harmony Corollary: `P →* Q` iff `P` reaches `Q` via silent LTS steps modulo
structural congruence. -/
theorem harmony_lemma_star (P Q : PiProc) :
    PiTauStar P Q ↔ ∃ P', StructCong P P' ∧ PiRedStar P' Q := by
  constructor
  · intro h
    induction h with
    | refl hsc => exact ⟨_, hsc, .refl _⟩
    | step htr _ ih =>
      rcases ih with ⟨Q', hQQ', hstar⟩
      exact ⟨_, .refl _, .step (.struct (.refl _) (lts_tau_to_red htr) hQQ') hstar⟩
  · rintro ⟨P', hPP', hstar⟩
    induction hstar generalizing P with
    | refl R => exact .refl hPP'
    | step hred _ ih =>
      rcases red_to_lts_tau (.struct hPP' hred (.refl _)) with ⟨R', htr, hsc⟩
      exact .step htr (ih R' hsc)

end PNP.MPW92ReductionAndStructCongCore
