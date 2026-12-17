/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Waldburger23SharedMemoryCore

/-!
# Round-Based Shared-Memory Footprints, Algorithm 1, and Space Bounds (Waldburger 2023)

Formalizes the round-based footprint calculus, window-composition lemmas, round-based presence
constraints, non-deterministic sliding-window decision procedure (`Algorithm 1` & `Algorithm 3`),
repaired polynomial-space bounds, and finite-state pigeonhole termination bound from:
- Nicolas Waldburger, *"Checking Presence Reachability Properties on Parameterized Shared-Memory
  Systems"*, *48th MFCS 2023*, LIPIcs Vol. 272, Art. 88 (`doi:10.4230/LIPIcs.MFCS.2023.88`);
  extended version `arXiv:2306.17476v2` (Sections 4.2, 5.1, 5.2, Appendix B).

This module has zero `Mathlib` imports and imports strictly from `PNP.Waldburger23SharedMemoryCore`.

## Main Contents

1. **Integer-Window Footprints & Projection (`Section 1`):**
   - Local configurations `restrictCfg P lo hi σ` over `Int` round windows `[lo, hi]`,
     window-affecting moves `moveAffectsWin`, local step validity `winStepEnabled`,
     move-list footprints `RBFootprint P lo hi`, projection functoriality `projectFootprint_project`,
     and exact execution projection `execFootprint`.
2. **Repaired `Lemma B.6`, `Lemma B.5`, & `Lemma 21` (`Section 2`):**
   - Repaired `rb_lemma_B6` requiring `lo + max P.v 1 ≤ hi` and inheriting the round-`lo` increment
     deserting bit from `τ_-`.
   - Executable refutation `lemmaB6_w0_v0_counterexample` showing `Lemma B.6` fails at `w = 0, v = 0`.
   - Repaired `rb_lemma_B5` and `rb_lemma_21` reconstructing a global execution from sliding footprints.
3. **Round-Based Presence Constraints, `Algorithm 1`, `Lemma B.8`, & `Proposition 22` (`Section 3`):**
   - Presence constraints (`RBTerm`, `RBAtom`, `RBProp`, `RBAPC`, `RBFormula`), concrete/abstract
     equivalence via `rb_proposition_16`, repaired `Alg1Trace` enforcing non-empty initial support
     `I ≠ ∅`, `v' = max P.v 1`, and no round-`K` increment at acceptance (with concrete counterexample
     `alg1_accept_inc_at_K_counterexample`), `rb_lemma_B8`, and `rb_proposition_22`.
4. **Repaired `Lemma B.12`, `Proposition 23`, & Pigeonhole Termination (`Section 4`):**
   - Exact `Nat` bit-length bounds for both move-list and configuration-sequence footprint encodings,
     algebraic refutation `lemmaB12_paper_bound_refutation` of the published space formula, and
     explicit bitvector pigeonhole loop-shortcutting yielding `rbPRP_iff_bounded_alg1Trace`.
-/

set_option autoImplicit false

namespace PNP.Waldburger23RoundBasedFootprintCore

open PNP.Waldburger23SharedMemoryCore
open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Integer-Window Footprints and Projection (`Section 5.1`) -/

section Footprints

/-- Round `k : Nat` belongs to the integer window `[lo, hi]`. -/
def inWin (lo hi : Int) (k : Nat) : Bool := decide (lo ≤ (k : Int) ∧ (k : Int) ≤ hi)

/-- Membership in a subwindow implies membership in any enclosing window. -/
theorem inWin_mono {lo hi lo' hi' : Int} (hlo : lo ≤ lo') (hhi : hi' ≤ hi) {k : Nat}
    (hk : inWin lo' hi' k = true) : inWin lo hi k = true := by
  simp only [inWin, decide_eq_true_eq] at hk ⊢; omega

/-- Restrict a round-based abstract configuration to rounds in `[lo, hi]`. -/
def restrictCfg (P : RBProtocol) (lo hi : Int)
    (σ : RBAbstractCfg P.numStates P.dim P.numData) :
    RBAbstractCfg P.numStates P.dim P.numData :=
  ⟨fun loc => if inWin lo hi loc.2 then σ.st loc else false,
   fun reg => if inWin lo hi reg.1 then σ.data reg else P.d0⟩

/-- Predicate stating that `c` is already a local configuration supported on `[lo, hi]`. -/
def IsLocalCfg (P : RBProtocol) (lo hi : Int)
    (c : RBAbstractCfg P.numStates P.dim P.numData) : Prop :=
  restrictCfg P lo hi c = c

/-- Restricting to a subwindow absorbs any outer window restriction. -/
theorem restrictCfg_sub {P : RBProtocol} {lo hi lo' hi' : Int} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (σ : RBAbstractCfg P.numStates P.dim P.numData) :
    restrictCfg P lo' hi' (restrictCfg P lo hi σ) = restrictCfg P lo' hi' σ := by
  apply AbstractCfg.ext <;> intro x <;> simp only [restrictCfg]
  · cases h : inWin lo' hi' x.2 with
    | false => rfl
    | true => simp [inWin_mono hlo hhi h]
  · cases h : inWin lo' hi' x.1 with
    | false => rfl
    | true => simp [inWin_mono hlo hhi h]

/-- `restrictCfg P lo hi σ` is a local configuration on `[lo, hi]`. -/
theorem restrictCfg_isLocal (P : RBProtocol) (lo hi : Int)
    (σ : RBAbstractCfg P.numStates P.dim P.numData) :
    IsLocalCfg P lo hi (restrictCfg P lo hi σ) :=
  restrictCfg_sub (Int.le_refl lo) (Int.le_refl hi) σ

/-- A move affects window `[lo, hi]` if its source round is in `[lo, hi]` or it is an increment
whose destination round is in `[lo, hi]`. -/
def moveAffectsWin {n d m : Nat} (lo hi : Int)
    (mv : RegMove (RBLoc n) (RBReg d) (Fin m)) : Bool :=
  inWin lo hi mv.src.2 || match mv.act with | .silent => inWin lo hi mv.dst.2 | _ => false

/-- Affecting a subwindow implies affecting any enclosing window. -/
theorem moveAffectsWin_mono {n d m : Nat} {lo hi lo' hi' : Int} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    {mv : RegMove (RBLoc n) (RBReg d) (Fin m)}
    (hm : moveAffectsWin lo' hi' mv = true) : moveAffectsWin lo hi mv = true := by
  unfold moveAffectsWin at hm ⊢
  rcases (Bool.or_eq_true _ _).mp hm with hs | hd
  · rw [inWin_mono hlo hhi hs]; rfl
  · cases hact : mv.act <;> rw [hact] at hd
    · cases hd
    · cases hd
    · rw [inWin_mono hlo hhi hd, Bool.or_true]

/-- Structural round constraints of every allowed round-based move. -/
theorem rbAllowed_bounds {P : RBProtocol}
    {mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)} (h : rbAllowed P mv) :
    (∀ r v, mv.act = .read r v → mv.dst.2 = mv.src.2 ∧ r.1 ≤ mv.src.2 ∧ mv.src.2 ≤ r.1 + P.v) ∧
    (∀ r v, mv.act = .write r v → mv.dst.2 = mv.src.2 ∧ r.1 = mv.src.2) ∧
    (mv.act = .silent → mv.dst.2 = mv.src.2 + 1) := by
  obtain ⟨δ, _, k, hmv, hoff⟩ := h
  cases hact : δ.act with
  | read off r val =>
    have hle := hoff off r val hact
    have hmv' : mv = ⟨(δ.src, k), .read (k - off.val, r) val, (δ.dst, k)⟩ := by
      simpa [rbMoveOf, hact] using hmv.symm
    subst hmv'; refine ⟨fun r' v' hr => ?_, (fun _ _ hw => by cases hw), (fun hs => by cases hs)⟩
    cases hr; have := off.isLt; exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  | write r val =>
    have hmv' : mv = ⟨(δ.src, k), .write (k, r) val, (δ.dst, k)⟩ := by
      simpa [rbMoveOf, hact] using hmv.symm
    subst hmv'; refine ⟨(fun _ _ hr => by cases hr), fun r' v' hw => ?_, (fun hs => by cases hs)⟩
    cases hw; exact ⟨rfl, rfl⟩
  | inc =>
    have hmv' : mv = ⟨(δ.src, k), .silent, (δ.dst, k + 1)⟩ := by
      simpa [rbMoveOf, hact] using hmv.symm
    subst hmv'; exact ⟨(fun _ _ hr => by cases hr), (fun _ _ hw => by cases hw), fun _ => rfl⟩

private theorem moveAffectsWin_src_le {P : RBProtocol} {lo hi : Int}
    {mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)}
    (hall : rbAllowed P mv) (haff : moveAffectsWin lo hi mv = true) : (mv.src.2 : Int) ≤ hi := by
  unfold moveAffectsWin at haff
  rcases (Bool.or_eq_true _ _).mp haff with hs | hd
  · simp only [inWin, decide_eq_true_eq] at hs; exact hs.2
  · cases hact : mv.act <;> rw [hact] at hd
    · cases hd
    · cases hd
    · simp only [inWin, decide_eq_true_eq] at hd
      have := (rbAllowed_bounds hall).2.2 hact; omega

/-- Local enabledness of move `mv` on window `[lo, hi]` from local configuration `c`. -/
def winStepEnabled (P : RBProtocol) (lo hi : Int)
    (c : RBAbstractCfg P.numStates P.dim P.numData)
    (mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)) : Prop :=
  rbAllowed P mv ∧
  (inWin lo hi mv.src.2 = true → c.st mv.src = true) ∧
  (∀ r val, mv.act = .read r val → inWin lo hi r.1 = true → c.data r = val)

/-- Apply one abstract step locally on window `[lo, hi]`. -/
def winApplyStep (P : RBProtocol) (lo hi : Int)
    (c : RBAbstractCfg P.numStates P.dim P.numData)
    (mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)) (desert : Bool) :
    RBAbstractCfg P.numStates P.dim P.numData :=
  restrictCfg P lo hi (sysApplyStep c mv desert)

/-- Window restriction commutes with `sysApplyStep`. -/
theorem restrictCfg_sysApplyStep (P : RBProtocol) (lo hi : Int)
    (σ : RBAbstractCfg P.numStates P.dim P.numData)
    (mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)) (desert : Bool) :
    restrictCfg P lo hi (sysApplyStep σ mv desert) =
      winApplyStep P lo hi (restrictCfg P lo hi σ) mv desert := by
  apply AbstractCfg.ext
  · intro loc; simp only [winApplyStep, restrictCfg, sysApplyStep]
    cases hin : inWin lo hi loc.2 with
    | false => rfl
    | true =>
      by_cases hd : loc = mv.dst
      · simp [hd]
      · by_cases hs : loc = mv.src
        · cases desert <;> simp [hs]
        · simp [hd, hs]
  · intro reg; simp only [winApplyStep, restrictCfg, sysApplyStep]
    cases hin : inWin lo hi reg.1 with
    | false => rfl
    | true =>
      cases hact : mv.act with
      | read _ _ => simp [hin]
      | silent => simp [hin]
      | write r val => by_cases hr : reg = r <;> simp [hr, fnUpdate, hin]

/-- When `mv.src.2` is outside `[lo, hi]`, the deserting bit has no effect on `[lo, hi]`. -/
theorem winApplyStep_desert_irrel (P : RBProtocol) (lo hi : Int)
    (c : RBAbstractCfg P.numStates P.dim P.numData)
    (mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)) (b₁ b₂ : Bool)
    (hout : inWin lo hi mv.src.2 = false) :
    winApplyStep P lo hi c mv b₁ = winApplyStep P lo hi c mv b₂ := by
  apply AbstractCfg.ext
  · intro loc; simp only [winApplyStep, restrictCfg, sysApplyStep]
    cases hin : inWin lo hi loc.2 with
    | false => rfl
    | true =>
      by_cases hd : loc = mv.dst
      · simp [hd]
      · have hne : loc ≠ mv.src := fun h => by rw [h, hout] at hin; cases hin
        simp [hd, hne]
  · intro reg; simp only [winApplyStep, restrictCfg, sysApplyStep]

/-- An allowed move not affecting `[lo, hi]` leaves the `[lo, hi]` restriction unchanged. -/
theorem restrictCfg_sysApplyStep_unaffected {P : RBProtocol} {lo hi : Int}
    (σ : RBAbstractCfg P.numStates P.dim P.numData)
    {mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)}
    (hall : rbAllowed P mv) (hna : moveAffectsWin lo hi mv = false) (desert : Bool) :
    restrictCfg P lo hi (sysApplyStep σ mv desert) = restrictCfg P lo hi σ := by
  have hsrcOut : inWin lo hi mv.src.2 = false := by
    cases hs : inWin lo hi mv.src.2 with
    | false => rfl
    | true => unfold moveAffectsWin at hna; rw [hs] at hna; cases hna
  have hb := rbAllowed_bounds hall
  have hdstOut : inWin lo hi mv.dst.2 = false := by
    cases hact : mv.act with
    | read r v => rw [(hb.1 r v hact).1]; exact hsrcOut
    | write r v => rw [(hb.2.1 r v hact).1]; exact hsrcOut
    | silent => unfold moveAffectsWin at hna; rw [hsrcOut, hact] at hna; simpa using hna
  apply AbstractCfg.ext
  · intro loc; simp only [restrictCfg, sysApplyStep]
    cases hin : inWin lo hi loc.2 with
    | false => rfl
    | true =>
      have hnd : loc ≠ mv.dst := fun h => by rw [h, hdstOut] at hin; cases hin
      have hns : loc ≠ mv.src := fun h => by rw [h, hsrcOut] at hin; cases hin
      simp [hnd, hns]
  · intro reg; simp only [restrictCfg, sysApplyStep]
    cases hin : inWin lo hi reg.1 with
    | false => rfl
    | true =>
      cases hact : mv.act with
      | read _ _ => rfl
      | silent => rfl
      | write r val =>
        have hnr : reg ≠ r := fun h => by rw [h, (hb.2.1 r val hact).2, hsrcOut] at hin; cases hin
        simp [fnUpdate, hnr]

/-- Validity of a footprint step sequence on `[lo, hi]`, enforcing that every move affects
`[lo, hi]` and any move with source outside `[lo, hi]` carries normalized deserting bit `false`. -/
def winExecValid (P : RBProtocol) (lo hi : Int) :
    RBAbstractCfg P.numStates P.dim P.numData →
    List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool) → Prop
  | _, [] => True
  | c, (mv, b) :: rest =>
      winStepEnabled P lo hi c mv ∧ moveAffectsWin lo hi mv = true ∧
      (inWin lo hi mv.src.2 = false → b = false) ∧
      winExecValid P lo hi (winApplyStep P lo hi c mv b) rest

/-- Run a sequence of footprint steps on `[lo, hi]`. -/
def winRunFrom (P : RBProtocol) (lo hi : Int) :
    RBAbstractCfg P.numStates P.dim P.numData →
    List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool) →
    RBAbstractCfg P.numStates P.dim P.numData
  | c, [] => c
  | c, (mv, b) :: rest => winRunFrom P lo hi (winApplyStep P lo hi c mv b) rest

/-- `winRunFrom` preserves `IsLocalCfg` whenever the starting configuration is local. -/
theorem winRunFrom_isLocal (P : RBProtocol) (lo hi : Int)
    {c : RBAbstractCfg P.numStates P.dim P.numData} (hloc : IsLocalCfg P lo hi c) (steps) :
    IsLocalCfg P lo hi (winRunFrom P lo hi c steps) := by
  induction steps generalizing c with
  | nil => exact hloc
  | cons _ _ ih => exact ih (restrictCfg_isLocal P lo hi _)

/-- `winRunFrom` distributes over list concatenation. -/
theorem winRunFrom_append (P : RBProtocol) (lo hi : Int)
    (c : RBAbstractCfg P.numStates P.dim P.numData) (s₁ s₂) :
    winRunFrom P lo hi c (s₁ ++ s₂) = winRunFrom P lo hi (winRunFrom P lo hi c s₁) s₂ := by
  induction s₁ generalizing c with
  | nil => rfl
  | cons e _ ih => exact ih (winApplyStep P lo hi c e.1 e.2)

/-- `winExecValid` splits across list concatenation. -/
theorem winExecValid_append (P : RBProtocol) (lo hi : Int)
    (c : RBAbstractCfg P.numStates P.dim P.numData) (s₁ s₂) :
    winExecValid P lo hi c (s₁ ++ s₂) ↔
      winExecValid P lo hi c s₁ ∧ winExecValid P lo hi (winRunFrom P lo hi c s₁) s₂ := by
  induction s₁ generalizing c with
  | nil => simp [winExecValid, winRunFrom]
  | cons e _ ih =>
    simp only [List.cons_append, winExecValid, winRunFrom]; rw [ih]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩,
      fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Project a step list onto `[lo, hi]`, keeping affecting moves and normalizing out-of-window
source deserting bits to `false`. -/
def projectSteps {n d m : Nat} (lo hi : Int)
    (steps : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool)) :
    List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool) :=
  (steps.filter (fun e => moveAffectsWin lo hi e.1)).map
    (fun e => (e.1, if inWin lo hi e.1.src.2 then e.2 else false))

/-- Step equation for `projectSteps` on a `cons` list. -/
theorem projectSteps_cons {n d m : Nat} (lo hi : Int)
    (mv : RegMove (RBLoc n) (RBReg d) (Fin m)) (b : Bool)
    (rest : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool)) :
    projectSteps lo hi ((mv, b) :: rest) =
      if moveAffectsWin lo hi mv then
        (mv, if inWin lo hi mv.src.2 then b else false) :: projectSteps lo hi rest
      else projectSteps lo hi rest := by
  unfold projectSteps; cases h : moveAffectsWin lo hi mv <;> simp [h]

/-- `projectSteps` distributes over list concatenation. -/
theorem projectSteps_append {n d m : Nat} (lo hi : Int) (s₁ s₂ : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool)) :
    projectSteps lo hi (s₁ ++ s₂) = projectSteps lo hi s₁ ++ projectSteps lo hi s₂ := by
  simp [projectSteps, List.filter_append, List.map_append]

/-- Projection functoriality on step lists for nested windows `[lo', hi'] ⊆ [lo, hi]`. -/
theorem projectSteps_sub {n d m : Nat} {lo hi lo' hi' : Int} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (steps : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool)) :
    projectSteps lo' hi' (projectSteps lo hi steps) = projectSteps lo' hi' steps := by
  induction steps with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩
    rw [projectSteps_cons lo hi, projectSteps_cons lo' hi']
    cases hm1 : moveAffectsWin lo hi mv with
    | false =>
      have hm2 : moveAffectsWin lo' hi' mv = false := by
        cases h : moveAffectsWin lo' hi' mv
        · rfl
        · have := moveAffectsWin_mono hlo hhi h; rw [hm1] at this; cases this
      simp [hm2, ih]
    | true =>
      simp only [↓reduceIte, projectSteps_cons lo' hi']
      cases hm2 : moveAffectsWin lo' hi' mv with
      | false => simp [ih]
      | true =>
        simp only [↓reduceIte, ih, List.cons.injEq, and_true]
        cases hs2 : inWin lo' hi' mv.src.2 with
        | false => simp
        | true => simp [inWin_mono hlo hhi hs2]

/-- Projecting a valid step list on `[lo, hi]` onto `[lo, hi]` is the identity. -/
theorem projectSteps_self {P : RBProtocol} {lo hi : Int}
    {c : RBAbstractCfg P.numStates P.dim P.numData} {steps}
    (hv : winExecValid P lo hi c steps) : projectSteps lo hi steps = steps := by
  induction steps generalizing c with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩; rcases hv with ⟨_, haff, hnorm, hvrest⟩
    rw [projectSteps_cons, haff, ih hvrest]; simp only [↓reduceIte]
    cases hs : inWin lo hi mv.src.2 with
    | false => simp [hnorm hs]
    | true => rfl

/-- A footprint on integer round window `[lo, hi]` (`Section 5.1`). -/
structure RBFootprint (P : RBProtocol) (lo hi : Int) where
  -- Initial local configuration on `[lo, hi]`.
  initCfg : RBAbstractCfg P.numStates P.dim P.numData
  -- Projected sequence of `(move, desert)` steps affecting `[lo, hi]`.
  steps : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)
  -- Initial configuration is supported on `[lo, hi]`.
  initLocal : IsLocalCfg P lo hi initCfg
  -- Step sequence is locally valid and normalized on `[lo, hi]`.
  valid : winExecValid P lo hi initCfg steps

/-- Final local configuration reached by a footprint `τ`. -/
def RBFootprint.finalCfg {P : RBProtocol} {lo hi : Int} (τ : RBFootprint P lo hi) :
    RBAbstractCfg P.numStates P.dim P.numData :=
  winRunFrom P lo hi τ.initCfg τ.steps

/-- Extensionality for `RBFootprint`: equality of `initCfg` and `steps` suffices. -/
theorem RBFootprint.ext {P : RBProtocol} {lo hi : Int} {τ₁ τ₂ : RBFootprint P lo hi}
    (hinit : τ₁.initCfg = τ₂.initCfg) (hsteps : τ₁.steps = τ₂.steps) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; cases hinit; cases hsteps; rfl

/-- Cast a footprint across provably equal integer window endpoints. -/
def castFootprint {P : RBProtocol} {lo₁ hi₁ lo₂ hi₂ : Int} (hlo : lo₁ = lo₂) (hhi : hi₁ = hi₂)
    (τ : RBFootprint P lo₁ hi₁) : RBFootprint P lo₂ hi₂ :=
  hlo ▸ hhi ▸ τ

/-- `castFootprint` preserves `initCfg`. -/
@[simp] theorem castFootprint_initCfg {P : RBProtocol} {lo₁ hi₁ lo₂ hi₂ : Int}
    (hlo : lo₁ = lo₂) (hhi : hi₁ = hi₂) (τ : RBFootprint P lo₁ hi₁) :
    (castFootprint hlo hhi τ).initCfg = τ.initCfg := by cases hlo; cases hhi; rfl

/-- `castFootprint` preserves `steps`. -/
@[simp] theorem castFootprint_steps {P : RBProtocol} {lo₁ hi₁ lo₂ hi₂ : Int}
    (hlo : lo₁ = lo₂) (hhi : hi₁ = hi₂) (τ : RBFootprint P lo₁ hi₁) :
    (castFootprint hlo hhi τ).steps = τ.steps := by cases hlo; cases hhi; rfl

/-- Projecting a valid step sequence on `[lo, hi]` to a subwindow `[lo', hi']` preserves validity
and commutes with `winRunFrom`. -/
theorem winExecValid_project_sub {P : RBProtocol} {lo hi lo' hi' : Int}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    {c : RBAbstractCfg P.numStates P.dim P.numData} {steps}
    (hv : winExecValid P lo hi c steps) :
    winExecValid P lo' hi' (restrictCfg P lo' hi' c) (projectSteps lo' hi' steps) ∧
    winRunFrom P lo' hi' (restrictCfg P lo' hi' c) (projectSteps lo' hi' steps) =
      restrictCfg P lo' hi' (winRunFrom P lo hi c steps) := by
  induction steps generalizing c with
  | nil => exact ⟨trivial, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨hall, hsrc, hread⟩, _, _, hvrest⟩
    have hstepR : restrictCfg P lo' hi' (winApplyStep P lo hi c mv b) =
        restrictCfg P lo' hi' (sysApplyStep c mv b) := restrictCfg_sub hlo hhi _
    obtain ⟨hv', hr'⟩ := ih hvrest
    rw [projectSteps_cons]
    cases haff : moveAffectsWin lo' hi' mv with
    | false =>
      have huna : restrictCfg P lo' hi' (winApplyStep P lo hi c mv b) = restrictCfg P lo' hi' c := by
        rw [hstepR]; exact restrictCfg_sysApplyStep_unaffected c hall haff b
      simp only [Bool.false_eq_true, ↓reduceIte, winRunFrom]
      exact ⟨huna ▸ hv', by rw [← huna]; exact hr'⟩
    | true =>
      let b' := if inWin lo' hi' mv.src.2 then b else false
      have hen' : winStepEnabled P lo' hi' (restrictCfg P lo' hi' c) mv :=
        ⟨hall, fun hs => by simp [restrictCfg, hs, hsrc (inWin_mono hlo hhi hs)],
         fun r val hact hr => by simp [restrictCfg, hr, hread r val hact (inWin_mono hlo hhi hr)]⟩
      have happly : winApplyStep P lo' hi' (restrictCfg P lo' hi' c) mv b' =
          restrictCfg P lo' hi' (winApplyStep P lo hi c mv b) := by
        rw [hstepR, restrictCfg_sysApplyStep]
        cases hs : inWin lo' hi' mv.src.2 with
        | true => simp [b', hs]
        | false =>
          have hb' : b' = false := by simp [b', hs]
          rw [hb']; exact winApplyStep_desert_irrel P lo' hi' _ mv false b hs
      simp only [↓reduceIte, winExecValid, winRunFrom]
      exact ⟨⟨hen', haff, fun hs => by simp [hs], happly ▸ hv'⟩, by rw [happly]; exact hr'⟩

/-- Project a footprint on `[lo, hi]` to any subwindow `[lo', hi'] ⊆ [lo, hi]`. -/
def projectFootprint {P : RBProtocol} {lo hi : Int} (lo' hi' : Int)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (τ : RBFootprint P lo hi) : RBFootprint P lo' hi' where
  initCfg := restrictCfg P lo' hi' τ.initCfg
  steps := projectSteps lo' hi' τ.steps
  initLocal := restrictCfg_isLocal P lo' hi' τ.initCfg
  valid := (winExecValid_project_sub hlo hhi τ.valid).1

/-- Final configuration of a projected footprint equals the window restriction of `τ.finalCfg`. -/
theorem projectFootprint_finalCfg {P : RBProtocol} {lo hi : Int} (lo' hi' : Int)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (τ : RBFootprint P lo hi) :
    (projectFootprint lo' hi' hlo hhi τ).finalCfg = restrictCfg P lo' hi' τ.finalCfg :=
  (winExecValid_project_sub hlo hhi τ.valid).2

/-- Functoriality of footprint projection (`project ∘ project = project`). -/
theorem projectFootprint_project {P : RBProtocol} {lo hi lo₁ hi₁ lo₂ hi₂ : Int}
    (hlo₁ : lo ≤ lo₁) (hhi₁ : hi₁ ≤ hi) (hlo₂ : lo₁ ≤ lo₂) (hhi₂ : hi₂ ≤ hi₁)
    (τ : RBFootprint P lo hi) :
    projectFootprint lo₂ hi₂ hlo₂ hhi₂ (projectFootprint lo₁ hi₁ hlo₁ hhi₁ τ) =
      projectFootprint lo₂ hi₂ (Int.le_trans hlo₁ hlo₂) (Int.le_trans hhi₂ hhi₁) τ :=
  RBFootprint.ext (restrictCfg_sub hlo₂ hhi₂ τ.initCfg) (projectSteps_sub hlo₂ hhi₂ τ.steps)

/-- Projecting a valid global execution onto `[lo, hi]` yields a locally valid footprint step
sequence whose final local configuration matches `restrictCfg` of `sysRunFrom`. -/
theorem execFootprint_valid {P : RBProtocol} (lo hi : Int)
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) :
    winExecValid P lo hi (restrictCfg P lo hi σ₀) (projectSteps lo hi ρ) ∧
    winRunFrom P lo hi (restrictCfg P lo hi σ₀) (projectSteps lo hi ρ) =
      restrictCfg P lo hi (sysRunFrom σ₀ ρ) := by
  induction ρ generalizing σ₀ with
  | nil => exact ⟨trivial, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    obtain ⟨hv', hr'⟩ := ih hvrest
    rw [projectSteps_cons]
    cases haff : moveAffectsWin lo hi mv with
    | false =>
      have huna := restrictCfg_sysApplyStep_unaffected σ₀ hall haff b
      simp only [Bool.false_eq_true, ↓reduceIte, sysRunFrom]
      exact ⟨huna ▸ hv', by rw [← huna]; exact hr'⟩
    | true =>
      let b' := if inWin lo hi mv.src.2 then b else false
      have hen' : winStepEnabled P lo hi (restrictCfg P lo hi σ₀) mv :=
        ⟨hall, fun hs => by simp [restrictCfg, hs, hsrc],
         fun r val hr hrin => by simp only [restrictCfg, hrin, ↓reduceIte]; simpa [hr] using hact⟩
      have happly : winApplyStep P lo hi (restrictCfg P lo hi σ₀) mv b' =
          restrictCfg P lo hi (sysApplyStep σ₀ mv b) := by
        rw [restrictCfg_sysApplyStep]
        cases hs : inWin lo hi mv.src.2 with
        | true => simp [b', hs]
        | false =>
          have hb' : b' = false := by simp [b', hs]
          rw [hb']; exact winApplyStep_desert_irrel P lo hi _ mv false b hs
      simp only [↓reduceIte, winExecValid, winRunFrom, sysRunFrom]
      exact ⟨⟨hen', haff, fun hs => by simp [hs], happly ▸ hv'⟩, by rw [happly]; exact hr'⟩

/-- Construct the `[lo, hi]` footprint of a valid global abstract execution. -/
def execFootprint (P : RBProtocol) (lo hi : Int)
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) : RBFootprint P lo hi where
  initCfg := restrictCfg P lo hi σ₀
  steps := projectSteps lo hi ρ
  initLocal := restrictCfg_isLocal P lo hi σ₀
  valid := (execFootprint_valid lo hi hv).1

/-- Final local configuration of `execFootprint` equals the restriction of `sysRunFrom`. -/
theorem execFootprint_finalCfg (P : RBProtocol) (lo hi : Int)
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) :
    (execFootprint P lo hi hv).finalCfg = restrictCfg P lo hi (sysRunFrom σ₀ ρ) :=
  (execFootprint_valid lo hi hv).2

/-- Projecting `execFootprint` onto a subwindow yields `execFootprint` on that subwindow. -/
theorem projectFootprint_execFootprint {P : RBProtocol} {lo hi lo' hi' : Int}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) :
    projectFootprint lo' hi' hlo hhi (execFootprint P lo hi hv) = execFootprint P lo' hi' hv :=
  RBFootprint.ext (restrictCfg_sub hlo hhi σ₀) (projectSteps_sub hlo hhi ρ)

/-- Any footprint with `lo ≤ 0` is directly a globally valid abstract execution whose `[lo, hi]`
footprint equals itself. -/
theorem footprint_to_globalExec {P : RBProtocol} {lo hi : Int} (hlo0 : lo ≤ 0)
    (τ : RBFootprint P lo hi) :
    sysExecValid (rbAllowed P) τ.initCfg τ.steps ∧
    (∀ e ∈ τ.steps, (e.1.src.2 : Int) ≤ hi) ∧
    (∀ hv : sysExecValid (rbAllowed P) τ.initCfg τ.steps, execFootprint P lo hi hv = τ) := by
  have haux : ∀ (c σ : RBAbstractCfg P.numStates P.dim P.numData) (steps),
      restrictCfg P lo hi σ = c → winExecValid P lo hi c steps →
      sysExecValid (rbAllowed P) σ steps ∧ (∀ e ∈ steps, (e.1.src.2 : Int) ≤ hi) := by
    intro c σ steps
    induction steps generalizing c σ with
    | nil => intro _ _; exact ⟨trivial, fun _ h => by cases h⟩
    | cons e rest ih =>
      rcases e with ⟨mv, b⟩; intro hrestr ⟨⟨hall, hsrc, hread⟩, haff, _, hvrest⟩
      have hsrcHi := moveAffectsWin_src_le hall haff
      have hsrcIn : inWin lo hi mv.src.2 = true := by simp only [inWin, decide_eq_true_eq]; omega
      have hσsrc : σ.st mv.src = true := by
        have h1 := hsrc hsrcIn; rw [← hrestr] at h1; simpa [restrictCfg, hsrcIn] using h1
      have hσact : sysStepEnabled (rbAllowed P) σ mv := by
        refine ⟨hall, hσsrc, ?_⟩
        cases hact : mv.act with
        | write _ _ => trivial
        | silent => trivial
        | read r val =>
          have hrle := ((rbAllowed_bounds hall).1 r val hact).2.1
          have hrin : inWin lo hi r.1 = true := by simp only [inWin, decide_eq_true_eq]; omega
          have h1 := hread r val hact hrin; rw [← hrestr] at h1; simpa [restrictCfg, hrin] using h1
      obtain ⟨hvr, hbr⟩ := ih (winApplyStep P lo hi c mv b) (sysApplyStep σ mv b)
        (by rw [restrictCfg_sysApplyStep, hrestr]) hvrest
      exact ⟨⟨hσact, hvr⟩,
        fun e' he' => by rcases List.mem_cons.1 he' with rfl | hmem; exact hsrcHi; exact hbr e' hmem⟩
  obtain ⟨hv, hle⟩ := haux τ.initCfg τ.initCfg τ.steps τ.initLocal τ.valid
  exact ⟨hv, hle, fun _ => RBFootprint.ext τ.initLocal (projectSteps_self τ.valid)⟩

end Footprints

/-! ## Section 2: Repaired `Lemma B.6`, Counterexample, `Lemma B.5`, and `Lemma 21` -/

section WindowComposition

/-- Merge initial local configurations on `[lo, hi]` and `[lo + 1, hi + 1]` agreeing on
`[lo + 1, hi]` into a local configuration on `[lo, hi + 1]`. -/
def mergeInitCfg (P : RBProtocol) (lo hi : Int)
    (cm cp : RBAbstractCfg P.numStates P.dim P.numData) :
    RBAbstractCfg P.numStates P.dim P.numData :=
  ⟨fun loc => if inWin lo hi loc.2 then cm.st loc else cp.st loc,
   fun reg => if inWin lo hi reg.1 then cm.data reg else cp.data reg⟩

private theorem mergeInitCfg_props {P : RBProtocol} {lo hi : Int}
    {cm cp : RBAbstractCfg P.numStates P.dim P.numData}
    (hlocm : IsLocalCfg P lo hi cm) (hlocp : IsLocalCfg P (lo + 1) (hi + 1) cp)
    (hagree : restrictCfg P (lo + 1) hi cm = restrictCfg P (lo + 1) hi cp) :
    IsLocalCfg P lo (hi + 1) (mergeInitCfg P lo hi cm cp) ∧
    restrictCfg P lo hi (mergeInitCfg P lo hi cm cp) = cm ∧
    restrictCfg P (lo + 1) (hi + 1) (mergeInitCfg P lo hi cm cp) = cp := by
  have hnot : ∀ {k : Nat}, inWin lo (hi + 1) k = false →
      inWin lo hi k = false ∧ inWin (lo + 1) (hi + 1) k = false := fun h => by
    simp only [inWin, decide_eq_false_iff_not] at h ⊢; constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · apply AbstractCfg.ext <;> intro x <;> simp only [restrictCfg, mergeInitCfg]
    · cases hbig : inWin lo (hi + 1) x.2 with
      | true => rfl
      | false =>
        obtain ⟨hm0, hp0⟩ := hnot hbig
        have hcp : cp.st x = false := by
          have := congrArg (fun c => c.st x) hlocp; simpa [restrictCfg, hp0] using this.symm
        simp [hm0, hcp]
    · cases hbig : inWin lo (hi + 1) x.1 with
      | true => rfl
      | false =>
        obtain ⟨hm0, hp0⟩ := hnot hbig
        have hcp : cp.data x = P.d0 := by
          have := congrArg (fun c => c.data x) hlocp; simpa [restrictCfg, hp0] using this.symm
        simp [hm0, hcp]
  · apply AbstractCfg.ext <;> intro x
    · have h1 := congrArg (fun c => c.st x) hlocm
      simp only [restrictCfg, mergeInitCfg] at h1 ⊢
      cases h : inWin lo hi x.2 <;> simp [h] at h1 ⊢ <;> exact h1
    · have h1 := congrArg (fun c => c.data x) hlocm
      simp only [restrictCfg, mergeInitCfg] at h1 ⊢
      cases h : inWin lo hi x.1 <;> simp [h] at h1 ⊢ <;> exact h1
  · apply AbstractCfg.ext <;> intro x
    · have h1 := congrArg (fun c => c.st x) hlocp
      have h2 := congrArg (fun c => c.st x) hagree
      simp only [restrictCfg, mergeInitCfg] at h1 h2 ⊢
      cases hp : inWin (lo + 1) (hi + 1) x.2 with
      | false => simpa [hp] using h1
      | true =>
        cases hm : inWin lo hi x.2 with
        | false => simp
        | true =>
          have hc : inWin (lo + 1) hi x.2 = true := by
            simp only [inWin, decide_eq_true_eq] at hp hm ⊢; omega
          simpa [hc] using h2
    · have h1 := congrArg (fun c => c.data x) hlocp
      have h2 := congrArg (fun c => c.data x) hagree
      simp only [restrictCfg, mergeInitCfg] at h1 h2 ⊢
      cases hp : inWin (lo + 1) (hi + 1) x.1 with
      | false => simpa [hp] using h1
      | true =>
        cases hm : inWin lo hi x.1 with
        | false => simp
        | true =>
          have hc : inWin (lo + 1) hi x.1 = true := by
            simp only [inWin, decide_eq_true_eq] at hp hm ⊢; omega
          simpa [hc] using h2

private theorem split_first_proj {n d m : Nat} (lo hi : Int)
    (steps : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool))
    {e : RegMove (RBLoc n) (RBReg d) (Fin m) × Bool} {cs}
    (h : projectSteps lo hi steps = e :: cs) :
    ∃ pre b rest, steps = pre ++ (e.1, b) :: rest ∧ projectSteps lo hi pre = [] ∧
      moveAffectsWin lo hi e.1 = true ∧
      (if inWin lo hi e.1.src.2 then b else false) = e.2 ∧ projectSteps lo hi rest = cs := by
  induction steps with
  | nil => simp [projectSteps] at h
  | cons x xs ih =>
    rcases x with ⟨mv, b⟩; rw [projectSteps_cons] at h
    cases haff : moveAffectsWin lo hi mv with
    | false =>
      simp only [haff, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, b', rest, heq, hpre, haff', hb', hrest⟩ := ih h
      exact ⟨(mv, b) :: pre, b', rest, by simp [heq],
        by rw [projectSteps_cons, haff]; simpa using hpre, haff', hb', hrest⟩
    | true =>
      simp only [haff, ↓reduceIte, List.cons.injEq] at h
      have hmv : mv = e.1 := congrArg Prod.fst h.1
      have hb : (if inWin lo hi mv.src.2 then b else false) = e.2 := congrArg Prod.snd h.1
      subst hmv; exact ⟨[], b, xs, rfl, rfl, haff, hb, h.2⟩

private theorem lift_right_steps {P : RBProtocol} {lo hi : Int}
    (hwidth : lo + (max P.v 1 : Int) ≤ hi)
    {cT cm cp : RBAbstractCfg P.numStates P.dim P.numData}
    (hrm : restrictCfg P lo hi cT = cm) (hrp : restrictCfg P (lo + 1) (hi + 1) cT = cp)
    {steps : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)}
    (hv : winExecValid P (lo + 1) (hi + 1) cp steps) (hcom : projectSteps (lo + 1) hi steps = []) :
    winExecValid P lo (hi + 1) cT steps ∧
    restrictCfg P lo hi (winRunFrom P lo (hi + 1) cT steps) = cm ∧
    restrictCfg P (lo + 1) (hi + 1) (winRunFrom P lo (hi + 1) cT steps) =
      winRunFrom P (lo + 1) (hi + 1) cp steps ∧
    projectSteps lo hi steps = [] := by
  induction steps generalizing cT cp with
  | nil => exact ⟨trivial, hrm, hrp, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨hall, hsrc, hread⟩, haff, _, hvrest⟩
    rw [projectSteps_cons] at hcom
    have hnaCom : moveAffectsWin (lo + 1) hi mv = false := by
      cases hc : moveAffectsWin (lo + 1) hi mv with
      | false => rfl
      | true => rw [hc] at hcom; simp at hcom
    have hcomRest : projectSteps (lo + 1) hi rest = [] := by simpa [hnaCom] using hcom
    have hb := rbAllowed_bounds hall
    have hsrcEq : (mv.src.2 : Int) = hi + 1 := by
      unfold moveAffectsWin at haff hnaCom
      have hns : inWin (lo + 1) hi mv.src.2 = false := by
        cases h : inWin (lo + 1) hi mv.src.2 with
        | false => rfl
        | true => rw [h] at hnaCom; cases hnaCom
      rcases (Bool.or_eq_true _ _).mp haff with hs | hd
      · simp only [inWin, decide_eq_true_eq, decide_eq_false_iff_not] at hs hns; omega
      · cases hact : mv.act <;> rw [hact] at hd hnaCom
        · cases hd
        · cases hd
        · have hnd : inWin (lo + 1) hi mv.dst.2 = false := by simpa [hns] using hnaCom
          have := hb.2.2 hact
          simp only [inWin, decide_eq_true_eq, decide_eq_false_iff_not] at hd hnd hns; omega
    have hsrcInP : inWin (lo + 1) (hi + 1) mv.src.2 = true := by
      simp only [inWin, decide_eq_true_eq]; omega
    have hsrcInT : inWin lo (hi + 1) mv.src.2 = true := inWin_mono (by omega) (Int.le_refl _) hsrcInP
    have hnaLeft : moveAffectsWin lo hi mv = false := by
      unfold moveAffectsWin
      have hs0 : inWin lo hi mv.src.2 = false := by simp only [inWin, decide_eq_false_iff_not]; omega
      rw [hs0, Bool.false_or]
      cases hact : mv.act with
      | read _ _ => rfl | write _ _ => rfl
      | silent => have := hb.2.2 hact; simp only [inWin, decide_eq_false_iff_not]; omega
    have henT : winStepEnabled P lo (hi + 1) cT mv := by
      refine ⟨hall, fun _ => ?_, fun r val hact hrin => ?_⟩
      · have hst := hsrc hsrcInP; rw [← hrp] at hst; simpa [restrictCfg, hsrcInP] using hst
      · have hrb := hb.1 r val hact
        have hrinP : inWin (lo + 1) (hi + 1) r.1 = true := by
          simp only [inWin, decide_eq_true_eq] at hrin ⊢; omega
        have hd := hread r val hact hrinP; rw [← hrp] at hd; simpa [restrictCfg, hrinP] using hd
    have hrm' : restrictCfg P lo hi (winApplyStep P lo (hi + 1) cT mv b) = cm := by
      unfold winApplyStep
      rw [restrictCfg_sub (Int.le_refl lo) (by omega),
          restrictCfg_sysApplyStep_unaffected cT hall hnaLeft b, hrm]
    have hrp' : restrictCfg P (lo + 1) (hi + 1) (winApplyStep P lo (hi + 1) cT mv b) =
        winApplyStep P (lo + 1) (hi + 1) cp mv b := by
      rw [winApplyStep, restrictCfg_sub (by omega) (Int.le_refl (hi + 1)),
        restrictCfg_sysApplyStep, hrp]
    obtain ⟨hvr, hrmf, hrpf, hpr⟩ := ih hrm' hrp' hvrest hcomRest
    refine ⟨⟨henT, moveAffectsWin_mono (by omega) (Int.le_refl _) haff,
      (fun hs => by rw [hsrcInT] at hs; cases hs), hvr⟩, hrmf, hrpf, ?_⟩
    rw [projectSteps_cons, hnaLeft]; simpa using hpr

/-- **Repaired Lemma B.6 (Window Composition).**
Requires `lo + max P.v 1 ≤ hi` and inherits the deserting bit of round-`lo` increments from `τ_-`. -/
theorem rb_lemma_B6 {P : RBProtocol} {lo hi : Int}
    (hwidth : lo + (max P.v 1 : Int) ≤ hi)
    (τm : RBFootprint P lo hi) (τp : RBFootprint P (lo + 1) (hi + 1))
    (hagree : projectFootprint (lo + 1) hi (by omega) (Int.le_refl hi) τm =
              projectFootprint (lo + 1) hi (Int.le_refl (lo + 1)) (by omega) τp) :
    ∃ T : RBFootprint P lo (hi + 1),
      projectFootprint lo hi (Int.le_refl lo) (by omega) T = τm ∧
      projectFootprint (lo + 1) (hi + 1) (by omega) (Int.le_refl (hi + 1)) T = τp := by
  obtain ⟨hlocT, hrm0, hrp0⟩ :=
    mergeInitCfg_props τm.initLocal τp.initLocal (congrArg RBFootprint.initCfg hagree)
  have hcore : ∀ (sm sp : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool))
      (cT cm cp : RBAbstractCfg P.numStates P.dim P.numData),
      restrictCfg P lo hi cT = cm → restrictCfg P (lo + 1) (hi + 1) cT = cp →
      winExecValid P lo hi cm sm → winExecValid P (lo + 1) (hi + 1) cp sp →
      projectSteps (lo + 1) hi sm = projectSteps (lo + 1) hi sp →
      ∃ sT, winExecValid P lo (hi + 1) cT sT ∧
        projectSteps lo hi sT = sm ∧ projectSteps (lo + 1) (hi + 1) sT = sp := by
    intro sm
    induction sm with
    | nil =>
      intro sp cT cm cp hrm hrp _ hvp heq
      obtain ⟨hvT, _, _, hpm⟩ := lift_right_steps hwidth hrm hrp hvp heq.symm
      exact ⟨sp, hvT, hpm, projectSteps_self hvp⟩
    | cons e restm ih =>
      rcases e with ⟨mv, bm⟩
      intro sp cT cm cp hrm hrp ⟨⟨hall, hsrcm, hreadm⟩, haffm, hnormm, hvrm⟩ hvp heq
      have hb := rbAllowed_bounds hall
      have hsrcLe := moveAffectsWin_src_le hall haffm
      rw [projectSteps_cons] at heq
      cases hcom : moveAffectsWin (lo + 1) hi mv with
      | false =>
        simp only [hcom, Bool.false_eq_true, ↓reduceIte] at heq
        have hnaRight : moveAffectsWin (lo + 1) (hi + 1) mv = false := by
          unfold moveAffectsWin at hcom ⊢
          have hs0 : inWin (lo + 1) hi mv.src.2 = false := by
            cases h : inWin (lo + 1) hi mv.src.2 with
            | false => rfl
            | true => rw [h] at hcom; cases hcom
          have hs0' : inWin (lo + 1) (hi + 1) mv.src.2 = false := by
            simp only [inWin, decide_eq_false_iff_not] at hs0 ⊢; omega
          rw [hs0', Bool.false_or]
          cases hact : mv.act with
          | read _ _ => rfl | write _ _ => rfl
          | silent =>
            rw [hact] at hcom
            have hd0 : inWin (lo + 1) hi mv.dst.2 = false := by simpa [hs0] using hcom
            have := hb.2.2 hact; simp only [inWin, decide_eq_false_iff_not] at hs0 hd0 ⊢; omega
        have henT : winStepEnabled P lo (hi + 1) cT mv := by
          refine ⟨hall, fun hsin => ?_, fun r val hact hrin => ?_⟩
          · have hm : inWin lo hi mv.src.2 = true := by
              simp only [inWin, decide_eq_true_eq] at hsin ⊢; omega
            have h1 := hsrcm hm; rw [← hrm] at h1; simpa [restrictCfg, hm] using h1
          · have hm : inWin lo hi r.1 = true := by
              have := (hb.1 r val hact).2.1; simp only [inWin, decide_eq_true_eq] at hrin ⊢; omega
            have h1 := hreadm r val hact hm; rw [← hrm] at h1; simpa [restrictCfg, hm] using h1
        have hnormT : inWin lo (hi + 1) mv.src.2 = false → bm = false := fun h =>
          hnormm (by
            cases h' : inWin lo hi mv.src.2 with
            | false => rfl
            | true =>
              have := inWin_mono (lo := lo) (hi := hi + 1) (Int.le_refl lo) (by omega) h'
              rw [h] at this; cases this)
        have hrm' : restrictCfg P lo hi (winApplyStep P lo (hi + 1) cT mv bm) =
            winApplyStep P lo hi cm mv bm := by
          rw [winApplyStep, restrictCfg_sub (Int.le_refl lo) (by omega),
            restrictCfg_sysApplyStep, hrm]
        have hrp' : restrictCfg P (lo + 1) (hi + 1) (winApplyStep P lo (hi + 1) cT mv bm) = cp := by
          unfold winApplyStep
          rw [restrictCfg_sub (by omega) (Int.le_refl (hi + 1)),
              restrictCfg_sysApplyStep_unaffected cT hall hnaRight bm, hrp]
        obtain ⟨sT, hvT, hpm, hpp⟩ := ih sp (winApplyStep P lo (hi + 1) cT mv bm)
          (winApplyStep P lo hi cm mv bm) cp hrm' hrp' hvrm hvp heq
        refine ⟨(mv, bm) :: sT,
          ⟨henT, moveAffectsWin_mono (Int.le_refl lo) (by omega) haffm, hnormT, hvT⟩, ?_, ?_⟩
        · rw [projectSteps_cons, haffm, hpm]; simp only [↓reduceIte]
          cases hs : inWin lo hi mv.src.2 with
          | false => simp [hnormm hs]
          | true => rfl
        · rw [projectSteps_cons, hnaRight]; simpa using hpp
      | true =>
        simp only [hcom, ↓reduceIte] at heq
        obtain ⟨prep, bp, restp, hspEq, hprepCom, _, hbpEq, hrestpEq⟩ :=
          split_first_proj (lo + 1) hi sp heq.symm
        rw [hspEq] at hvp
        obtain ⟨hvprep, ⟨_, _, _⟩, haffp, hnormp, hvrp⟩ :=
          (winExecValid_append P (lo + 1) (hi + 1) cp prep ((mv, bp) :: restp)).1 hvp
        obtain ⟨hvPreT, hrmPre, hrpPre, hpreLeft⟩ := lift_right_steps hwidth hrm hrp hvprep hprepCom
        let cT₁ := winRunFrom P lo (hi + 1) cT prep
        let cp₁ := winRunFrom P (lo + 1) (hi + 1) cp prep
        have henT : winStepEnabled P lo (hi + 1) cT₁ mv := by
          refine ⟨hall, fun hsin => ?_, fun r val hact hrin => ?_⟩
          · have hm : inWin lo hi mv.src.2 = true := by
              simp only [inWin, decide_eq_true_eq] at hsin ⊢; omega
            have h1 := hsrcm hm; rw [← hrmPre] at h1; simpa [restrictCfg, hm] using h1
          · have hm : inWin lo hi r.1 = true := by
              have := (hb.1 r val hact).2.1; simp only [inWin, decide_eq_true_eq] at hrin ⊢; omega
            have h1 := hreadm r val hact hm; rw [← hrmPre] at h1; simpa [restrictCfg, hm] using h1
        have hnormT : inWin lo (hi + 1) mv.src.2 = false → bm = false := fun h =>
          hnormm (by
            cases h' : inWin lo hi mv.src.2 with
            | false => rfl
            | true =>
              have := inWin_mono (lo := lo) (hi := hi + 1) (Int.le_refl lo) (by omega) h'
              rw [h] at this; cases this)
        have hbpMatch : (if inWin (lo + 1) (hi + 1) mv.src.2 then bm else false) = bp := by
          cases hsp : inWin (lo + 1) (hi + 1) mv.src.2 with
          | false => exact (hnormp hsp).symm
          | true =>
            have hsc : inWin (lo + 1) hi mv.src.2 = true := by
              simp only [inWin, decide_eq_true_eq] at hsp ⊢; omega
            simpa [hsc] using hbpEq.symm
        have hrm₂ : restrictCfg P lo hi (winApplyStep P lo (hi + 1) cT₁ mv bm) =
            winApplyStep P lo hi cm mv bm := by
          rw [winApplyStep, restrictCfg_sub (Int.le_refl lo) (by omega),
            restrictCfg_sysApplyStep, hrmPre]
        have hrp₂ : restrictCfg P (lo + 1) (hi + 1) (winApplyStep P lo (hi + 1) cT₁ mv bm) =
            winApplyStep P (lo + 1) (hi + 1) cp₁ mv bp := by
          rw [winApplyStep, restrictCfg_sub (by omega) (Int.le_refl (hi + 1)),
            restrictCfg_sysApplyStep, hrpPre]
          cases hsp : inWin (lo + 1) (hi + 1) mv.src.2 with
          | true => rw [show bm = bp by simpa [hsp] using hbpMatch]
          | false => exact winApplyStep_desert_irrel P (lo + 1) (hi + 1) cp₁ mv bm bp hsp
        obtain ⟨sTail, hvTail, hpmTail, hppTail⟩ := ih restp
          (winApplyStep P lo (hi + 1) cT₁ mv bm) (winApplyStep P lo hi cm mv bm)
          (winApplyStep P (lo + 1) (hi + 1) cp₁ mv bp) hrm₂ hrp₂ hvrm hvrp hrestpEq.symm
        refine ⟨prep ++ (mv, bm) :: sTail,
          (winExecValid_append P lo (hi + 1) cT prep ((mv, bm) :: sTail)).2
            ⟨hvPreT, henT, moveAffectsWin_mono (Int.le_refl lo) (by omega) haffm, hnormT, hvTail⟩,
          ?_, ?_⟩
        · rw [projectSteps_append, hpreLeft, List.nil_append, projectSteps_cons, haffm, hpmTail]
          simp only [↓reduceIte]
          cases hs : inWin lo hi mv.src.2 with
          | false => simp [hnormm hs]
          | true => rfl
        · rw [hspEq, projectSteps_append, projectSteps_self hvprep, projectSteps_cons, haffp]
          simp only [↓reduceIte, hbpMatch, hppTail]
  obtain ⟨sT, hvT, hpm, hpp⟩ := hcore τm.steps τp.steps
    (mergeInitCfg P lo hi τm.initCfg τp.initCfg) τm.initCfg τp.initCfg hrm0 hrp0
    τm.valid τp.valid (congrArg RBFootprint.steps hagree)
  exact ⟨⟨mergeInitCfg P lo hi τm.initCfg τp.initCfg, sT, hlocT, hvT⟩,
    RBFootprint.ext hrm0 hpm, RBFootprint.ext hrp0 hpp⟩

/-- 2-state `v = 0, dim = 1` protocol refuting `Lemma B.6` at `w = 0, v = 0`. -/
def lemmaB6CounterProto : RBProtocol where
  numStates := 2
  dim := 1
  numData := 2
  v := 0
  d0 := ⟨0, by omega⟩
  initState := fun q => decide (q.val = 0)
  trans := [⟨⟨0, by omega⟩, .write ⟨0, by omega⟩ ⟨1, by omega⟩, ⟨1, by omega⟩⟩,
            ⟨⟨0, by omega⟩, .inc, ⟨1, by omega⟩⟩]

/-- **Refutation of Published `Lemma B.6` at `w = 0, v = 0`.** -/
theorem lemmaB6_w0_v0_counterexample :
    let P := lemmaB6CounterProto
    ∃ (τm : RBFootprint P 0 0) (τp : RBFootprint P 1 1),
      projectFootprint 1 0 (by omega) (by omega) τm =
        projectFootprint 1 0 (by omega) (by omega) τp ∧
      ¬ ∃ T : RBFootprint P 0 1,
          projectFootprint 0 0 (by omega) (by omega) T = τm ∧
          projectFootprint 1 1 (by omega) (by omega) T = τp := by
  intro P
  let q0 : Fin P.numStates := ⟨0, by simp [P, lemmaB6CounterProto]⟩
  let q1 : Fin P.numStates := ⟨1, by simp [P, lemmaB6CounterProto]⟩
  let r0 : Fin P.dim := ⟨0, by simp [P, lemmaB6CounterProto]⟩
  let d1 : Fin P.numData := ⟨1, by simp [P, lemmaB6CounterProto]⟩
  let δ1 : RBTransition P.numStates P.dim P.numData P.v := ⟨q0, .write r0 d1, q1⟩
  let δ2 : RBTransition P.numStates P.dim P.numData P.v := ⟨q0, .inc, q1⟩
  let σ₀ : RBAbstractCfg P.numStates P.dim P.numData :=
    ⟨fun loc => decide (loc = (q0, 0)), fun _ => P.d0⟩
  have hv1 : sysExecValid (rbAllowed P) σ₀ [(rbMoveOf δ1 0, true)] :=
    ⟨⟨⟨δ1, List.mem_cons_self, 0, rfl, fun _ _ _ h => by cases h⟩, by simp [σ₀, rbMoveOf, δ1], trivial⟩,
     trivial⟩
  have hv2 : sysExecValid (rbAllowed P) σ₀ [(rbMoveOf δ2 0, false)] :=
    ⟨⟨⟨δ2, List.mem_cons_of_mem _ List.mem_cons_self, 0, rfl, fun _ _ _ h => by cases h⟩,
      by simp [σ₀, rbMoveOf, δ2], trivial⟩, trivial⟩
  refine ⟨execFootprint P 0 0 hv1, execFootprint P 1 1 hv2, ?_, ?_⟩
  · apply RBFootprint.ext
    · have h0 : ∀ n : Nat, inWin 1 0 n = false := fun n => by
        simp only [inWin, decide_eq_false_iff_not]; omega
      apply AbstractCfg.ext <;> intro x <;> simp [projectFootprint, restrictCfg, h0]
    · have hnil : ∀ s : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool),
          projectSteps 1 0 s = [] := by
        intro s; induction s with
        | nil => rfl
        | cons e _ ih =>
          have hna : moveAffectsWin 1 0 e.1 = false := by
            unfold moveAffectsWin inWin
            have h1 : decide ((1 : Int) ≤ (e.1.src.2 : Int) ∧ (e.1.src.2 : Int) ≤ 0) = false := by
              simp only [decide_eq_false_iff_not]; omega
            rw [h1, Bool.false_or]
            cases e.1.act with
            | read _ _ => rfl | write _ _ => rfl
            | silent => simp only [decide_eq_false_iff_not]; omega
          rw [projectSteps_cons, hna]; simpa using ih
      simp [projectFootprint, hnil]
  · rintro ⟨T, hTm, hTp⟩
    have hstP : projectSteps 1 1 T.steps = [(rbMoveOf δ2 0, false)] := by
      have h := congrArg RBFootprint.steps hTp
      simpa [projectFootprint, execFootprint, projectSteps, moveAffectsWin, inWin, rbMoveOf, δ2] using h
    have hmemP : (rbMoveOf δ2 0, false) ∈ projectSteps 1 1 T.steps := by rw [hstP]; exact List.mem_cons_self
    obtain ⟨e, heF, heMap⟩ := List.mem_map.1 hmemP
    obtain ⟨heMem, _⟩ := List.mem_filter.1 heF
    have he1 : e.1 = rbMoveOf δ2 0 := congrArg Prod.fst heMap
    have hmemM : (e.1, if inWin 0 0 e.1.src.2 then e.2 else false) ∈ projectSteps 0 0 T.steps :=
      List.mem_map.2 ⟨e, List.mem_filter.2 ⟨heMem, by rw [he1]; simp [moveAffectsWin, inWin, rbMoveOf, δ2]⟩, rfl⟩
    have hstM : projectSteps 0 0 T.steps = [(rbMoveOf δ1 0, true)] := by
      have h := congrArg RBFootprint.steps hTm
      simpa [projectFootprint, execFootprint, projectSteps, moveAffectsWin, inWin, rbMoveOf, δ1] using h
    rw [hstM, List.mem_singleton] at hmemM
    have hactEq : (rbMoveOf δ2 0).act = (rbMoveOf δ1 0).act :=
      congrArg RegMove.act (he1.symm.trans (congrArg Prod.fst hmemM))
    simp [rbMoveOf, δ1, δ2] at hactEq

private theorem rb_lemma_B5_aux {P : RBProtocol} (K : Nat) :
    ∀ (w a : Nat), (w : Int) + (a : Int) + 1 ≥ (max P.v 1 : Int) →
      ∀ (τ : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - w) ((k : Int) + a))
        (T : (k : Nat) → k < K → RBFootprint P ((k : Int) - w) ((k : Int) + a + 1)),
        (∀ k (hk : k < K),
          projectFootprint ((k : Int) - w) ((k : Int) + a) (Int.le_refl _) (by omega) (T k hk) =
            τ k (by omega)) →
        (∀ k (hk : k < K),
          projectFootprint (((k + 1 : Nat) : Int) - w) (((k + 1 : Nat) : Int) + a)
              (by omega) (by omega) (T k hk) =
            τ (k + 1) (by omega)) →
        ∃ (σ₀ : RBAbstractCfg P.numStates P.dim P.numData)
          (ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool))
          (hv : sysExecValid (rbAllowed P) σ₀ ρ),
          IsLocalCfg P (-(w : Int)) ((K : Int) + a) σ₀ ∧
          (∀ e ∈ ρ, (e.1.src.2 : Int) ≤ (K : Int) + a) ∧
          ∀ k (hk : k ≤ K), execFootprint P ((k : Int) - w) ((k : Int) + a) hv = τ k hk := by
  induction K with
  | zero =>
    intro w a _ τ _ _ _
    obtain ⟨hv, hle, hfp⟩ := footprint_to_globalExec (by omega) (τ 0 (Nat.le_refl 0))
    have hloc0 : IsLocalCfg P (-(w : Int)) ((0 : Nat) + (a : Int)) (τ 0 (Nat.le_refl 0)).initCfg := by
      have h := (τ 0 (Nat.le_refl 0)).initLocal
      have h1 : ((0 : Nat) : Int) - (w : Int) = -(w : Int) := by omega
      simpa [h1] using h
    refine ⟨(τ 0 (Nat.le_refl 0)).initCfg, (τ 0 (Nat.le_refl 0)).steps, hv, hloc0, hle, ?_⟩
    intro k hk; have hk0 : k = 0 := by omega
    subst hk0; exact hfp hv
  | succ K ih =>
    intro w a hwidth τ T hprojL hprojR
    have hUex : ∀ k (hk : k < K),
        ∃ U : RBFootprint P ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int) + 1),
          projectFootprint ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int))
              (Int.le_refl _) (by omega) U =
            castFootprint rfl (by omega) (T k (by omega)) ∧
          projectFootprint (((k + 1 : Nat) : Int) - w) (((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int))
              (by omega) (by omega) U =
            castFootprint rfl (by omega) (T (k + 1) (by omega)) := by
      intro k hk
      let τm := T k (by omega)
      let τp := castFootprint (by omega : ((k + 1 : Nat) : Int) - w = ((k : Int) - w) + 1)
          (by omega : ((k + 1 : Nat) : Int) + a + 1 = ((k : Int) + a + 1) + 1) (T (k + 1) (by omega))
      have hagree : projectFootprint (((k : Int) - w) + 1) ((k : Int) + a + 1)
            (by omega) (Int.le_refl _) τm =
          projectFootprint (((k : Int) - w) + 1) ((k : Int) + a + 1)
            (Int.le_refl _) (by omega) τp := by
        have h1 : ((k : Int) - w) + 1 = ((k + 1 : Nat) : Int) - w := by omega
        have h2 : (k : Int) + a + 1 = ((k + 1 : Nat) : Int) + a := by omega
        have hL := hprojR k (by omega); have hR := hprojL (k + 1) (by omega)
        apply RBFootprint.ext
        · change restrictCfg P (((k : Int) - w) + 1) ((k : Int) + a + 1) τm.initCfg =
            restrictCfg P (((k : Int) - w) + 1) ((k : Int) + a + 1) τp.initCfg
          let cL := τm.initCfg; let cR := τp.initCfg
          change restrictCfg P (((k : Int) - w) + 1) ((k : Int) + a + 1) cL =
            restrictCfg P (((k : Int) - w) + 1) ((k : Int) + a + 1) cR
          rw [h1, h2]
          exact (congrArg RBFootprint.initCfg hL).trans
            (by simpa [projectFootprint, cR, τp, castFootprint_initCfg] using (congrArg RBFootprint.initCfg hR).symm)
        · change projectSteps (((k : Int) - w) + 1) ((k : Int) + a + 1) τm.steps =
            projectSteps (((k : Int) - w) + 1) ((k : Int) + a + 1) τp.steps
          let sL := τm.steps; let sR := τp.steps
          change projectSteps (((k : Int) - w) + 1) ((k : Int) + a + 1) sL =
            projectSteps (((k : Int) - w) + 1) ((k : Int) + a + 1) sR
          rw [h1, h2]
          exact (congrArg RBFootprint.steps hL).trans
            (by simpa [projectFootprint, sR, τp, castFootprint_steps] using (congrArg RBFootprint.steps hR).symm)
      obtain ⟨U0, hUL, hUR⟩ := rb_lemma_B6 (by omega) τm τp hagree
      let U := castFootprint rfl (by omega : ((k : Int) + a + 1) + 1 = (k : Int) + ((a + 1 : Nat) : Int) + 1) U0
      refine ⟨U, ?_, ?_⟩
      · apply RBFootprint.ext
        · let cU := U0.initCfg; let cT0 := (T k (by omega)).initCfg
          have h1 : (k : Int) + ((a + 1 : Nat) : Int) = (k : Int) + a + 1 := by omega
          change restrictCfg P ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int)) U.initCfg = _
          simp only [U, castFootprint_initCfg]
          change restrictCfg P ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int)) cU = cT0
          rw [h1]; exact congrArg RBFootprint.initCfg hUL
        · let sU := U0.steps; let sT0 := (T k (by omega)).steps
          have h1 : (k : Int) + ((a + 1 : Nat) : Int) = (k : Int) + a + 1 := by omega
          change projectSteps ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int)) U.steps = _
          simp only [U, castFootprint_steps]
          change projectSteps ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int)) sU = sT0
          rw [h1]; exact congrArg RBFootprint.steps hUL
      · apply RBFootprint.ext
        · let cU := U0.initCfg; let cT1 := (T (k + 1) (by omega)).initCfg
          have h1 : ((k + 1 : Nat) : Int) - w = ((k : Int) - w) + 1 := by omega
          have h2 : ((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int) = ((k : Int) + a + 1) + 1 := by omega
          change restrictCfg P (((k + 1 : Nat) : Int) - w) (((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int))
            U.initCfg = _
          simp only [U, castFootprint_initCfg]
          change restrictCfg P (((k + 1 : Nat) : Int) - w) (((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int))
            cU = cT1
          rw [h1, h2]
          simpa [projectFootprint, τp, castFootprint_initCfg] using congrArg RBFootprint.initCfg hUR
        · let sU := U0.steps; let sT1 := (T (k + 1) (by omega)).steps
          have h1 : ((k + 1 : Nat) : Int) - w = ((k : Int) - w) + 1 := by omega
          have h2 : ((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int) = ((k : Int) + a + 1) + 1 := by omega
          change projectSteps (((k + 1 : Nat) : Int) - w) (((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int))
            U.steps = _
          simp only [U, castFootprint_steps]
          change projectSteps (((k + 1 : Nat) : Int) - w) (((k + 1 : Nat) : Int) + ((a + 1 : Nat) : Int))
            sU = sT1
          rw [h1, h2]
          simpa [projectFootprint, τp, castFootprint_steps] using congrArg RBFootprint.steps hUR
    let T' : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int)) :=
      fun k hk => castFootprint rfl (by omega) (T k (by omega))
    let U' : (k : Nat) → k < K → RBFootprint P ((k : Int) - w) ((k : Int) + ((a + 1 : Nat) : Int) + 1) :=
      fun k hk => Classical.choose (hUex k hk)
    obtain ⟨σ₀, ρ, hv, hloc, hle, hfp⟩ := ih w (a + 1) (by omega) T' U'
      (fun k hk => (Classical.choose_spec (hUex k hk)).1)
      (fun k hk => (Classical.choose_spec (hUex k hk)).2)
    have hboundEq : (K : Int) + ((a + 1 : Nat) : Int) = ((K + 1 : Nat) : Int) + (a : Int) := by omega
    refine ⟨σ₀, ρ, hv, hboundEq ▸ hloc, fun e he => hboundEq ▸ hle e he, ?_⟩
    intro k hk
    by_cases hlt : k < K + 1
    · have hTk : execFootprint P ((k : Int) - w) ((k : Int) + a + 1) hv = T k hlt := by
        have h := hfp k (by omega)
        have h1 : (k : Int) + a + 1 = (k : Int) + ((a + 1 : Nat) : Int) := by omega
        apply RBFootprint.ext <;> simp only [execFootprint, h1]
        · simpa [execFootprint, T', castFootprint_initCfg] using congrArg RBFootprint.initCfg h
        · simpa [execFootprint, T', castFootprint_steps] using congrArg RBFootprint.steps h
      rw [← projectFootprint_execFootprint (lo := (k : Int) - w) (hi := (k : Int) + a + 1)
          (Int.le_refl _) (by omega) hv, hTk, hprojL k hlt]
    · obtain rfl : k = K + 1 := by omega
      have hTK : execFootprint P ((K : Int) - w) ((K : Int) + a + 1) hv = T K (by omega) := by
        have h := hfp K (Nat.le_refl K)
        have h1 : (K : Int) + a + 1 = (K : Int) + ((a + 1 : Nat) : Int) := by omega
        apply RBFootprint.ext <;> simp only [execFootprint, h1]
        · simpa [execFootprint, T', castFootprint_initCfg] using congrArg RBFootprint.initCfg h
        · simpa [execFootprint, T', castFootprint_steps] using congrArg RBFootprint.steps h
      rw [← projectFootprint_execFootprint (lo := (K : Int) - w) (hi := (K : Int) + a + 1)
          (by omega) (by omega) hv, hTK, hprojR K (by omega)]

/-- **Repaired Lemma B.5 (Sliding Footprint Reconstruction).**
Fixes the published right-projection typo and enforces `w + 1 ≥ max P.v 1`. -/
theorem rb_lemma_B5 {P : RBProtocol} {K w : Nat} (hw : max P.v 1 ≤ w + 1)
    (τ : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - w) (k : Int))
    (T : (k : Nat) → k < K → RBFootprint P ((k : Int) - w) ((k : Int) + 1))
    (hprojL : ∀ k (hk : k < K),
      projectFootprint ((k : Int) - w) (k : Int) (Int.le_refl _) (by omega) (T k hk) = τ k (by omega))
    (hprojR : ∀ k (hk : k < K),
      projectFootprint (((k + 1 : Nat) : Int) - w) ((k + 1 : Nat) : Int)
        (by omega) (by omega) (T k hk) = τ (k + 1) (by omega)) :
    ∃ (σ₀ : RBAbstractCfg P.numStates P.dim P.numData)
      (ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool))
      (hv : sysExecValid (rbAllowed P) σ₀ ρ),
      IsLocalCfg P (-(w : Int)) (K : Int) σ₀ ∧
      (∀ e ∈ ρ, e.1.src.2 ≤ K) ∧
      ∀ k (hk : k ≤ K), execFootprint P ((k : Int) - w) (k : Int) hv = τ k hk := by
  let τ' : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - w) ((k : Int) + (0 : Nat)) :=
    fun k hk => castFootprint rfl (by omega) (τ k hk)
  let T' : (k : Nat) → k < K → RBFootprint P ((k : Int) - w) ((k : Int) + (0 : Nat) + 1) :=
    fun k hk => castFootprint rfl (by omega) (T k hk)
  obtain ⟨σ₀, ρ, hv, hloc, hle, hfp⟩ := rb_lemma_B5_aux K w 0 (by omega) τ' T'
    (fun k hk => by
      apply RBFootprint.ext <;> simp only [projectFootprint, castFootprint_initCfg, castFootprint_steps,
        τ', T', Int.ofNat_zero, Int.add_zero]
      · exact congrArg RBFootprint.initCfg (hprojL k hk)
      · exact congrArg RBFootprint.steps (hprojL k hk))
    (fun k hk => by
      apply RBFootprint.ext <;> simp only [projectFootprint, castFootprint_initCfg, castFootprint_steps,
        τ', T', Int.ofNat_zero, Int.add_zero]
      · exact congrArg RBFootprint.initCfg (hprojR k hk)
      · exact congrArg RBFootprint.steps (hprojR k hk))
  refine ⟨σ₀, ρ, hv, by simpa using hloc, fun e he => by have := hle e he; omega, fun k hk => ?_⟩
  apply RBFootprint.ext
  · simpa [execFootprint, τ', castFootprint_initCfg] using congrArg RBFootprint.initCfg (hfp k hk)
  · simpa [execFootprint, τ', castFootprint_steps] using congrArg RBFootprint.steps (hfp k hk)

/-- Effective visibility width `v' = max P.v 1` used by `Lemma 21` and `Algorithm 1`. -/
def effVis (P : RBProtocol) : Nat := max P.v 1

/-- **Repaired Lemma 21.**
Given sliding footprints `τ_k` on `[k - (v' - 1), k]` and `T_k` on `[k - (v' - 1), k + 1]`
(with `v' = max P.v 1`) agreeing on overlaps, there exists a global abstract execution `ρ`
projecting to `τ_k` on `[k - (v' - 1), k]` for every `k ≤ K`. -/
theorem rb_lemma_21 {P : RBProtocol} {K : Nat}
    (τ : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - (effVis P - 1 : Nat)) (k : Int))
    (T : (k : Nat) → k < K → RBFootprint P ((k : Int) - (effVis P - 1 : Nat)) ((k : Int) + 1))
    (hprojL : ∀ k (hk : k < K),
      projectFootprint ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (Int.le_refl _) (by omega)
        (T k hk) = τ k (by omega))
    (hprojR : ∀ k (hk : k < K),
      projectFootprint (((k + 1 : Nat) : Int) - (effVis P - 1 : Nat)) ((k + 1 : Nat) : Int)
        (by omega) (by omega) (T k hk) = τ (k + 1) (by omega)) :
    ∃ (σ₀ : RBAbstractCfg P.numStates P.dim P.numData)
      (ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool))
      (hv : sysExecValid (rbAllowed P) σ₀ ρ),
      IsLocalCfg P (-((effVis P - 1 : Nat) : Int)) (K : Int) σ₀ ∧
      (∀ e ∈ ρ, e.1.src.2 ≤ K) ∧
      ∀ k (hk : k ≤ K),
        execFootprint P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) hv = τ k hk :=
  rb_lemma_B5 (w := effVis P - 1) (by unfold effVis; omega) τ T hprojL hprojR

end WindowComposition

/-! ## Section 3: Round-Based Presence Constraints, `Algorithm 1`, `Lemma B.8`, and `Proposition 22` -/

section PresenceAndAlg1

/-- Round term in a round-based presence constraint: constant `m` or shifted variable `k + m`. -/
inductive RBTerm where
  -- Constant round `m ∈ ℕ`.
  | const (m : Nat)
  -- Shifted variable round `k + m`.
  | varPlus (m : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a round term at round assignment `k`. -/
def evalRBTerm (k : Nat) : RBTerm → Nat
  | .const m => m
  | .varPlus m => k + m

/-- Round-based atomic presence proposition (`Appendix B.1`). -/
inductive RBAtom (n d m : Nat) where
  -- Location `(q, t)` is populated.
  | populated (q : Fin n) (t : RBTerm)
  -- Register `rg_t[r]` contains `val`.
  | contains (r : Fin d) (t : RBTerm) (val : Fin m)
  deriving DecidableEq, Repr

/-- Boolean combination of round-based atomic propositions with at most one free variable `k`. -/
inductive RBProp (n d m : Nat) where
  -- Constant true.
  | tt
  -- Constant false.
  | ff
  -- Atomic proposition.
  | atom (a : RBAtom n d m)
  -- Boolean negation.
  | neg (φ : RBProp n d m)
  -- Boolean conjunction.
  | conj (φ₁ φ₂ : RBProp n d m)
  -- Boolean disjunction.
  | disj (φ₁ φ₂ : RBProp n d m)
  deriving DecidableEq, Repr

/-- Atomic presence constraint: closed proposition, `∃ k, φ`, or `∀ k, φ`. -/
inductive RBAPC (n d m : Nat) where
  -- Closed proposition (evaluated at `k = 0`).
  | closed (φ : RBProp n d m)
  -- Existential constraint `∃ k, φ(k)`.
  | existsK (φ : RBProp n d m)
  -- Universal constraint `∀ k, φ(k)`.
  | forallK (φ : RBProp n d m)
  deriving DecidableEq, Repr

/-- Round-based presence constraint formula (`Section 4.2`, `Appendix B.1`). -/
inductive RBFormula (n d m : Nat) where
  -- Constant true.
  | tt
  -- Constant false.
  | ff
  -- Atomic presence constraint.
  | apc (a : RBAPC n d m)
  -- Boolean negation.
  | neg (ψ : RBFormula n d m)
  -- Boolean conjunction.
  | conj (ψ₁ ψ₂ : RBFormula n d m)
  -- Boolean disjunction.
  | disj (ψ₁ ψ₂ : RBFormula n d m)
  deriving DecidableEq, Repr

/-- Evaluate a round-based atomic proposition on `σ` at round `k`. -/
def evalRBAtom {n d m : Nat} (σ : RBAbstractCfg n d m) (k : Nat) : RBAtom n d m → Bool
  | .populated q t => σ.st (q, evalRBTerm k t)
  | .contains r t v => decide (σ.data (evalRBTerm k t, r) = v)

/-- Evaluate a round-based proposition on `σ` at round `k`. -/
def evalRBProp {n d m : Nat} (σ : RBAbstractCfg n d m) (k : Nat) : RBProp n d m → Bool
  | .tt => true
  | .ff => false
  | .atom a => evalRBAtom σ k a
  | .neg φ => !(evalRBProp σ k φ)
  | .conj φ₁ φ₂ => evalRBProp σ k φ₁ && evalRBProp σ k φ₂
  | .disj φ₁ φ₂ => evalRBProp σ k φ₁ || evalRBProp σ k φ₂

/-- Satisfaction of an atomic presence constraint on `σ`. -/
def satRBAPC {n d m : Nat} (σ : RBAbstractCfg n d m) : RBAPC n d m → Prop
  | .closed φ => evalRBProp σ 0 φ = true
  | .existsK φ => ∃ k : Nat, evalRBProp σ k φ = true
  | .forallK φ => ∀ k : Nat, evalRBProp σ k φ = true

/-- Satisfaction of a round-based presence constraint on `σ`. -/
def satRBFormula {n d m : Nat} (σ : RBAbstractCfg n d m) : RBFormula n d m → Prop
  | .tt => True
  | .ff => False
  | .apc a => satRBAPC σ a
  | .neg ψ => ¬ satRBFormula σ ψ
  | .conj ψ₁ ψ₂ => satRBFormula σ ψ₁ ∧ satRBFormula σ ψ₂
  | .disj ψ₁ ψ₂ => satRBFormula σ ψ₁ ∨ satRBFormula σ ψ₂

/-- Concrete round-based presence reachability problem (`Section 4.2`). -/
def RBPRPConcrete (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData) : Prop :=
  ∃ γ₀ π γ, RBConcreteInit P γ₀ ∧ RBConcreteExec P γ₀ π γ ∧ satRBFormula (abstCfg γ) ψ

/-- Abstract round-based presence reachability problem (`Section 4.2`). -/
def RBPRP (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData) : Prop :=
  ∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧ satRBFormula σ ψ

/-- Concrete and abstract round-based PRP are equivalent (`Proposition 16`). -/
theorem rbPRP_concrete_iff_abstract (P : RBProtocol)
    (ψ : RBFormula P.numStates P.dim P.numData) :
    RBPRPConcrete P ψ ↔ RBPRP P ψ := by
  constructor
  · rintro ⟨γ₀, π, γ, hi, hr, hs⟩
    obtain ⟨σ₀, ρ, σ, hiA, hrA, hst, hda⟩ :=
      (rb_proposition_16 P (abstCfg γ).st (abstCfg γ).data).1 ⟨γ₀, π, γ, hi, hr, fun _ => rfl, rfl⟩
    exact ⟨σ₀, ρ, σ, hiA, hrA, (AbstractCfg.ext (congrFun hst) (congrFun hda)) ▸ hs⟩
  · rintro ⟨σ₀, ρ, σ, hiA, hrA, hs⟩
    obtain ⟨γ₀, π, γ, hiC, hrC, hst, hda⟩ :=
      (rb_proposition_16 P σ.st σ.data).2 ⟨σ₀, ρ, σ, hiA, hrA, rfl, rfl⟩
    have heq : abstCfg γ = σ := AbstractCfg.ext hst (congrFun hda)
    exact ⟨γ₀, π, γ, hiC, hrC, heq.symm ▸ hs⟩

/-- Ground atomic proposition about a concrete round `r : Nat`. -/
inductive RBGroundAtom (n d m : Nat) where
  -- Location `(q, r)` is populated.
  | populated (q : Fin n) (r : Nat)
  -- Register `(r, reg)` contains `val`.
  | contains (reg : Fin d) (r : Nat) (val : Fin m)
  deriving DecidableEq, Repr

/-- Round index referenced by a ground atom. -/
def RBGroundAtom.round {n d m : Nat} : RBGroundAtom n d m → Nat
  | .populated _ r => r
  | .contains _ r _ => r

/-- Instantiate an `RBAtom` at round `k`. -/
def instRBAtom {n d m : Nat} (k : Nat) : RBAtom n d m → RBGroundAtom n d m
  | .populated q t => .populated q (evalRBTerm k t)
  | .contains r t v => .contains r (evalRBTerm k t) v

/-- Evaluate a ground atom on `σ`. -/
def evalGroundAtom {n d m : Nat} (σ : RBAbstractCfg n d m) : RBGroundAtom n d m → Bool
  | .populated q r => σ.st (q, r)
  | .contains reg r v => decide (σ.data (r, reg) = v)

/-- Evaluate a ground literal `(a, pol)` on `σ`. -/
def evalGroundLit {n d m : Nat} (σ : RBAbstractCfg n d m) (a : RBGroundAtom n d m) (pol : Bool) :
    Bool :=
  if pol then evalGroundAtom σ a else !(evalGroundAtom σ a)

/-- Evaluate a ground atom on a blank untouched round (`⟨∅, d_0⟩`). -/
def evalGroundAtomBlank (P : RBProtocol) : RBGroundAtom P.numStates P.dim P.numData → Bool
  | .populated _ _ => false
  | .contains _ _ v => decide (P.d0 = v)

/-- Evaluate a ground literal on a blank untouched round (`⟨∅, d_0⟩`). -/
def evalGroundLitBlank (P : RBProtocol) (a : RBGroundAtom P.numStates P.dim P.numData)
    (pol : Bool) : Bool :=
  if pol then evalGroundAtomBlank P a else !(evalGroundAtomBlank P a)

/-- Round `r` is blank (untouched) in `σ`: no populated states and all registers hold `P.d0`. -/
def IsBlankRound (P : RBProtocol) (σ : RBAbstractCfg P.numStates P.dim P.numData) (r : Nat) :
    Prop :=
  (∀ q, σ.st (q, r) = false) ∧ (∀ reg, σ.data (r, reg) = P.d0)

/-- Predicate stating that `φ` contains only variable-relative terms (`.varPlus m`). -/
def RBProp.varOnly {n d m : Nat} : RBProp n d m → Bool
  | .tt => true
  | .ff => true
  | .atom (.populated _ (.const _)) => false
  | .atom (.contains _ (.const _) _) => false
  | .atom _ => true
  | .neg φ => φ.varOnly
  | .conj φ₁ φ₂ => φ₁.varOnly && φ₂.varOnly
  | .disj φ₁ φ₂ => φ₁.varOnly && φ₂.varOnly

/-- Predicate stating that a formula is well-formed (every `.closed φ` has no `.varPlus` terms). -/
def RBProp.isClosed {n d m : Nat} : RBProp n d m → Bool
  | .tt => true
  | .ff => true
  | .atom (.populated _ (.varPlus _)) => false
  | .atom (.contains _ (.varPlus _) _) => false
  | .atom _ => true
  | .neg φ => φ.isClosed
  | .conj φ₁ φ₂ => φ₁.isClosed && φ₂.isClosed
  | .disj φ₁ φ₂ => φ₁.isClosed && φ₂.isClosed

/-- Substitute every constant-round atom in `φ` using truth assignment `g` (`NDInit` Lines 4–6). -/
def stripConstProp {n d m : Nat} (g : RBGroundAtom n d m → Bool) : RBProp n d m → RBProp n d m
  | .tt => .tt
  | .ff => .ff
  | .atom (.populated q (.const r)) => if g (.populated q r) then .tt else .ff
  | .atom (.contains reg (.const r) v) => if g (.contains reg r v) then .tt else .ff
  | .atom a => .atom a
  | .neg φ => .neg (stripConstProp g φ)
  | .conj φ₁ φ₂ => .conj (stripConstProp g φ₁) (stripConstProp g φ₂)
  | .disj φ₁ φ₂ => .disj (stripConstProp g φ₁) (stripConstProp g φ₂)

/-- `stripConstProp` produces a variable-only proposition. -/
theorem stripConstProp_varOnly {n d m : Nat} (g : RBGroundAtom n d m → Bool) (φ : RBProp n d m) :
    (stripConstProp g φ).varOnly = true := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom a =>
    cases a with
    | populated q t =>
      cases t with
      | const r => cases hg : g (.populated q r) <;> simp [stripConstProp, RBProp.varOnly, hg]
      | varPlus _ => rfl
    | contains r t v =>
      cases t with
      | const m' => cases hg : g (.contains r m' v) <;> simp [stripConstProp, RBProp.varOnly, hg]
      | varPlus _ => rfl
  | neg _ ih => exact ih
  | conj _ _ ih1 ih2 => simp [stripConstProp, RBProp.varOnly, ih1, ih2]
  | disj _ _ ih1 ih2 => simp [stripConstProp, RBProp.varOnly, ih1, ih2]

private theorem stripConstProp_isClosed_const {n d m : Nat} (g : RBGroundAtom n d m → Bool)
    (c₁ c₂ : RBAbstractCfg n d m) {p : RBProp n d m} (hp : p.isClosed = true) :
    evalRBProp c₁ 0 (stripConstProp g p) = evalRBProp c₂ 0 (stripConstProp g p) := by
  induction p with
  | tt => rfl
  | ff => rfl
  | atom a =>
    cases a with
    | populated q t =>
      cases t with
      | const r => cases hg : g (.populated q r) <;> simp [stripConstProp, evalRBProp, hg]
      | varPlus _ => cases hp
    | contains reg t v =>
      cases t with
      | const r => cases hg : g (.contains reg r v) <;> simp [stripConstProp, evalRBProp, hg]
      | varPlus _ => cases hp
  | neg _ ih => simp [stripConstProp, evalRBProp, ih hp]
  | conj _ _ ih1 ih2 =>
    rcases (Bool.and_eq_true _ _).mp hp with ⟨h1, h2⟩
    simp [stripConstProp, evalRBProp, ih1 h1, ih2 h2]
  | disj _ _ ih1 ih2 =>
    rcases (Bool.and_eq_true _ _).mp hp with ⟨h1, h2⟩
    simp [stripConstProp, evalRBProp, ih1 h1, ih2 h2]

/-- Evaluate a variable-only proposition on blank rounds `⟨∅, d_0⟩` (`TestPresenceConstraint`). -/
def evalBlankProp (P : RBProtocol) : RBProp P.numStates P.dim P.numData → Bool
  | .tt => true
  | .ff => false
  | .atom (.populated _ _) => false
  | .atom (.contains _ _ v) => decide (P.d0 = v)
  | .neg φ => !(evalBlankProp P φ)
  | .conj φ₁ φ₂ => evalBlankProp P φ₁ && evalBlankProp P φ₂
  | .disj φ₁ φ₂ => evalBlankProp P φ₁ || evalBlankProp P φ₂

/-- List of constant-round ground atoms appearing inside a proposition. -/
def propConstAtoms {n d m : Nat} : RBProp n d m → List (RBGroundAtom n d m)
  | .tt => []
  | .ff => []
  | .atom (.populated q (.const r)) => [.populated q r]
  | .atom (.contains reg (.const r) v) => [.contains reg r v]
  | .atom _ => []
  | .neg φ => propConstAtoms φ
  | .conj φ₁ φ₂ => propConstAtoms φ₁ ++ propConstAtoms φ₂
  | .disj φ₁ φ₂ => propConstAtoms φ₁ ++ propConstAtoms φ₂

/-- List of all variable-relative atoms instantiated at round `k` inside a proposition. -/
def propInstAtoms {n d m : Nat} (k : Nat) : RBProp n d m → List (RBGroundAtom n d m)
  | .tt => []
  | .ff => []
  | .atom a => [instRBAtom k a]
  | .neg φ => propInstAtoms k φ
  | .conj φ₁ φ₂ => propInstAtoms k φ₁ ++ propInstAtoms k φ₂
  | .disj φ₁ φ₂ => propInstAtoms k φ₁ ++ propInstAtoms k φ₂

private theorem propInstAtoms_ge {n d m : Nat} (k : Nat) {φ : RBProp n d m}
    (hvo : φ.varOnly = true) {a : RBGroundAtom n d m} (ha : a ∈ propInstAtoms k φ) :
    k ≤ a.round := by
  induction φ with
  | tt => cases ha
  | ff => cases ha
  | atom at' =>
    simp only [propInstAtoms, List.mem_singleton] at ha; subst ha
    cases at' with
    | populated _ t =>
      cases t with
      | const _ => cases hvo
      | varPlus m => dsimp [instRBAtom, RBGroundAtom.round, evalRBTerm]; omega
    | contains _ t _ =>
      cases t with
      | const _ => cases hvo
      | varPlus m => dsimp [instRBAtom, RBGroundAtom.round, evalRBTerm]; omega
  | neg _ ih => exact ih hvo ha
  | conj _ _ ih1 ih2 =>
    rcases (Bool.and_eq_true _ _).mp hvo with ⟨h1, h2⟩
    rcases List.mem_append.1 ha with h | h
    · exact ih1 h1 h
    · exact ih2 h2 h
  | disj _ _ ih1 ih2 =>
    rcases (Bool.and_eq_true _ _).mp hvo with ⟨h1, h2⟩
    rcases List.mem_append.1 ha with h | h
    · exact ih1 h1 h
    · exact ih2 h2 h

/-- List of all APCs appearing inside `ψ`. -/
def formulaAPCs {n d m : Nat} : RBFormula n d m → List (RBAPC n d m)
  | .tt => []
  | .ff => []
  | .apc a => [a]
  | .neg ψ => formulaAPCs ψ
  | .conj ψ₁ ψ₂ => formulaAPCs ψ₁ ++ formulaAPCs ψ₂
  | .disj ψ₁ ψ₂ => formulaAPCs ψ₁ ++ formulaAPCs ψ₂

/-- Constant-round ground atoms appearing in an APC. -/
def apcConstAtoms {n d m : Nat} : RBAPC n d m → List (RBGroundAtom n d m)
  | .closed φ => propConstAtoms φ
  | .existsK φ => propConstAtoms φ
  | .forallK φ => propConstAtoms φ

/-- Constant-round ground atoms appearing anywhere in `ψ`. -/
def formulaConstAtoms {n d m : Nat} (ψ : RBFormula n d m) : List (RBGroundAtom n d m) :=
  (formulaAPCs ψ).flatMap apcConstAtoms

/-- Evaluate a formula under a Boolean assignment to its APCs. -/
def evalFormulaBy {n d m : Nat} (val : RBAPC n d m → Bool) : RBFormula n d m → Bool
  | .tt => true
  | .ff => false
  | .apc a => val a
  | .neg ψ => !(evalFormulaBy val ψ)
  | .conj ψ₁ ψ₂ => evalFormulaBy val ψ₁ && evalFormulaBy val ψ₂
  | .disj ψ₁ ψ₂ => evalFormulaBy val ψ₁ || evalFormulaBy val ψ₂

/-- Semantic correspondence between `evalFormulaBy` and `satRBFormula`. -/
theorem evalFormulaBy_iff_sat {n d m : Nat} {σ : RBAbstractCfg n d m}
    {val : RBAPC n d m → Bool} {ψ : RBFormula n d m}
    (hval : ∀ a ∈ formulaAPCs ψ, val a = true ↔ satRBAPC σ a) :
    evalFormulaBy val ψ = true ↔ satRBFormula σ ψ := by
  induction ψ with
  | tt => simp [evalFormulaBy, satRBFormula]
  | ff => simp [evalFormulaBy, satRBFormula]
  | apc a => exact hval a List.mem_cons_self
  | neg ψ ih =>
    have h := ih (fun a ha => hval a ha)
    simp only [evalFormulaBy, satRBFormula, Bool.not_eq_true']
    refine ⟨(fun hf ht => by rw [h.2 ht] at hf; cases hf), fun hnt => ?_⟩
    cases hb : evalFormulaBy val ψ with
    | false => rfl
    | true => exact False.elim (hnt (h.1 hb))
  | conj ψ₁ ψ₂ ih1 ih2 =>
    have h1 := ih1 (fun a ha => hval a (List.mem_append_left _ ha))
    have h2 := ih2 (fun a ha => hval a (List.mem_append_right _ ha))
    simp only [evalFormulaBy, satRBFormula, Bool.and_eq_true]
    exact ⟨fun ⟨a, b⟩ => ⟨h1.1 a, h2.1 b⟩, fun ⟨a, b⟩ => ⟨h1.2 a, h2.2 b⟩⟩
  | disj ψ₁ ψ₂ ih1 ih2 =>
    have h1 := ih1 (fun a ha => hval a (List.mem_append_left _ ha))
    have h2 := ih2 (fun a ha => hval a (List.mem_append_right _ ha))
    simp only [evalFormulaBy, satRBFormula, Bool.or_eq_true]
    exact ⟨fun h => h.elim (Or.inl ∘ h1.1) (Or.inr ∘ h2.1), fun h => h.elim (Or.inl ∘ h1.2) (Or.inr ∘ h2.2)⟩

/-- `stripConstProp` agrees with `evalRBProp` whenever `g` matches `σ` on all constant atoms. -/
theorem evalRBProp_stripConst {n d m : Nat} {σ : RBAbstractCfg n d m}
    {g : RBGroundAtom n d m → Bool} {φ : RBProp n d m} (k : Nat)
    (hg : ∀ a ∈ propConstAtoms φ, evalGroundAtom σ a = g a) :
    evalRBProp σ k (stripConstProp g φ) = evalRBProp σ k φ := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom a =>
    cases a with
    | populated q t =>
      cases t with
      | varPlus _ => rfl
      | const r =>
        have h := hg (.populated q r) List.mem_cons_self
        simp only [stripConstProp, evalRBProp, evalRBAtom, evalRBTerm, evalGroundAtom] at h ⊢
        rw [← h]; cases σ.st (q, r) <;> rfl
    | contains reg t v =>
      cases t with
      | varPlus _ => rfl
      | const r =>
        have h := hg (.contains reg r v) List.mem_cons_self
        simp only [stripConstProp, evalRBProp, evalRBAtom, evalRBTerm, evalGroundAtom] at h ⊢
        rw [← h]; by_cases hd : σ.data (r, reg) = v <;> simp [hd, evalRBProp]
  | neg _ ih => simp [stripConstProp, evalRBProp, ih hg]
  | conj _ _ ih1 ih2 =>
    simp [stripConstProp, evalRBProp, ih1 (fun a ha => hg a (List.mem_append_left _ ha)),
      ih2 (fun a ha => hg a (List.mem_append_right _ ha))]
  | disj _ _ ih1 ih2 =>
    simp [stripConstProp, evalRBProp, ih1 (fun a ha => hg a (List.mem_append_left _ ha)),
      ih2 (fun a ha => hg a (List.mem_append_right _ ha))]

/-- On any round `k ≥ K + 1` where all rounds `≥ K + 1` are blank, a variable-only proposition
evaluates identically to `evalBlankProp`. -/
theorem evalRBProp_eq_blank {P : RBProtocol} {σ : RBAbstractCfg P.numStates P.dim P.numData}
    {K k : Nat} (hblank : ∀ r, K + 1 ≤ r → IsBlankRound P σ r) (hk : K + 1 ≤ k)
    {φ : RBProp P.numStates P.dim P.numData} (hvo : φ.varOnly = true) :
    evalRBProp σ k φ = evalBlankProp P φ := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom a =>
    cases a with
    | populated q t =>
      cases t with
      | const _ => cases hvo
      | varPlus m => exact (hblank (k + m) (by omega)).1 q
    | contains reg t v =>
      cases t with
      | const _ => cases hvo
      | varPlus m => simp [evalRBProp, evalRBAtom, evalRBTerm, evalBlankProp, (hblank (k + m) (by omega)).2 reg]
  | neg _ ih => simp [evalRBProp, evalBlankProp, ih hvo]
  | conj _ _ ih1 ih2 =>
    rcases (Bool.and_eq_true _ _).mp hvo with ⟨h1, h2⟩
    simp [evalRBProp, evalBlankProp, ih1 h1, ih2 h2]
  | disj _ _ ih1 ih2 =>
    rcases (Bool.and_eq_true _ _).mp hvo with ⟨h1, h2⟩
    simp [evalRBProp, evalBlankProp, ih1 h1, ih2 h2]

/-- A literal set `S` forces proposition `φ[k]` to Boolean value `b` (`Algorithm 3` Lines 13, 17). -/
def propImpliedBy {n d m : Nat} (S : RBGroundAtom n d m → Bool → Bool) (k : Nat) :
    RBProp n d m → Bool → Prop
  | .tt, b => b = true
  | .ff, b => b = false
  | .atom a, b => S (instRBAtom k a) b = true
  | .neg φ, b => propImpliedBy S k φ (!b)
  | .conj φ₁ φ₂, true => propImpliedBy S k φ₁ true ∧ propImpliedBy S k φ₂ true
  | .conj φ₁ φ₂, false => propImpliedBy S k φ₁ false ∨ propImpliedBy S k φ₂ false
  | .disj φ₁ φ₂, true => propImpliedBy S k φ₁ true ∨ propImpliedBy S k φ₂ true
  | .disj φ₁ φ₂, false => propImpliedBy S k φ₁ false ∧ propImpliedBy S k φ₂ false

/-- Soundness of `propImpliedBy`: if every literal in `S` holds in `σ`, then `evalRBProp σ k φ = b`. -/
theorem propImpliedBy_sound {n d m : Nat} {σ : RBAbstractCfg n d m}
    {S : RBGroundAtom n d m → Bool → Bool} (hS : ∀ a p, S a p = true → evalGroundLit σ a p = true)
    (k : Nat) {φ : RBProp n d m} {b : Bool} (himp : propImpliedBy S k φ b) :
    evalRBProp σ k φ = b := by
  induction φ generalizing b with
  | tt => simpa [evalRBProp] using himp.symm
  | ff => simpa [evalRBProp] using himp.symm
  | atom a =>
    have h1 := hS (instRBAtom k a) b himp
    have hEq : evalGroundAtom σ (instRBAtom k a) = evalRBAtom σ k a := by
      cases a <;> rfl
    cases b <;> simp only [evalGroundLit, hEq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1 <;> exact h1
  | neg _ ih =>
    have h := ih himp; simp only [evalRBProp, h]; cases b <;> rfl
  | conj _ _ ih1 ih2 =>
    cases b with
    | true => simp [evalRBProp, ih1 himp.1, ih2 himp.2]
    | false =>
      rcases himp with h | h
      · simp [evalRBProp, ih1 h]
      · simp [evalRBProp, ih2 h]
  | disj _ _ ih1 ih2 =>
    cases b with
    | true =>
      rcases himp with h | h
      · simp [evalRBProp, ih1 h]
      · simp [evalRBProp, ih2 h]
    | false => simp [evalRBProp, ih1 himp.1, ih2 himp.2]

/-- Completeness of `propImpliedBy`: if `S` records `σ`'s value on all atoms of `φ[k]`, then
`propImpliedBy S k φ (evalRBProp σ k φ)` holds. -/
theorem propImpliedBy_complete {n d m : Nat} {σ : RBAbstractCfg n d m}
    {S : RBGroundAtom n d m → Bool → Bool} (k : Nat) {φ : RBProp n d m}
    (hS : ∀ a ∈ propInstAtoms k φ, S a (evalGroundAtom σ a) = true) :
    propImpliedBy S k φ (evalRBProp σ k φ) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom a =>
    have hEq : evalGroundAtom σ (instRBAtom k a) = evalRBAtom σ k a := by cases a <;> rfl
    simpa [propImpliedBy, evalRBProp, hEq] using hS (instRBAtom k a) List.mem_cons_self
  | neg _ ih =>
    have h := ih hS; simp only [propImpliedBy, evalRBProp, Bool.not_not]; exact h
  | conj φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun a ha => hS a (List.mem_append_left _ ha))
    have h2 := ih2 (fun a ha => hS a (List.mem_append_right _ ha))
    cases he1 : evalRBProp σ k φ₁ <;> cases he2 : evalRBProp σ k φ₂ <;>
      simp [propImpliedBy, evalRBProp, he1, he2] at h1 h2 ⊢
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
    · exact ⟨h1, h2⟩
  | disj φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun a ha => hS a (List.mem_append_left _ ha))
    have h2 := ih2 (fun a ha => hS a (List.mem_append_right _ ha))
    cases he1 : evalRBProp σ k φ₁ <;> cases he2 : evalRBProp σ k φ₂ <;>
      simp [propImpliedBy, evalRBProp, he1, he2] at h1 h2 ⊢
    · exact ⟨h1, h2⟩
    · exact Or.inr h2
    · exact Or.inl h1
    · exact Or.inl h1

/-- Monotonicity of `propImpliedBy` with respect to the literal set `S`. -/
theorem propImpliedBy_mono {n d m : Nat} {S₁ S₂ : RBGroundAtom n d m → Bool → Bool}
    (hle : ∀ a p, S₁ a p = true → S₂ a p = true) (k : Nat) {φ : RBProp n d m} {b : Bool}
    (h : propImpliedBy S₁ k φ b) : propImpliedBy S₂ k φ b := by
  induction φ generalizing b with
  | tt => exact h
  | ff => exact h
  | atom _ => exact hle _ _ h
  | neg _ ih => exact ih h
  | conj _ _ ih1 ih2 =>
    cases b with
    | true => exact ⟨ih1 h.1, ih2 h.2⟩
    | false => exact h.elim (Or.inl ∘ ih1) (Or.inr ∘ ih2)
  | disj _ _ ih1 ih2 =>
    cases b with
    | true => exact h.elim (Or.inl ∘ ih1) (Or.inr ∘ ih2)
    | false => exact ⟨ih1 h.1, ih2 h.2⟩

/-- Initial configuration built from round-0 state subset `I ⊆ Q_0` and `d_0` registers. -/
def mkRBInitCfg (P : RBProtocol) (I : Fin P.numStates → Bool) :
    RBAbstractCfg P.numStates P.dim P.numData :=
  ⟨fun loc => if loc.2 = 0 then I loc.1 else false, fun _ => P.d0⟩

/-- `Alg1Init` obligation extraction: given `apcVal` and `constVal`, build the universal list `U`
and existential list `E0` of variable-only propositions (`Algorithm 3` `NDInit`). -/
def alg1UniversalList {n d m : Nat} (apcVal : RBAPC n d m → Bool)
    (constVal : RBGroundAtom n d m → Bool) (ψ : RBFormula n d m) : List (RBProp n d m) :=
  (formulaAPCs ψ).filterMap fun
    | .closed _ => none
    | .forallK φ => if apcVal (.forallK φ) then some (stripConstProp constVal φ) else none
    | .existsK φ => if apcVal (.existsK φ) then none else some (.neg (stripConstProp constVal φ))

/-- Existential obligation list extracted by `NDInit`. -/
def alg1ExistentialList {n d m : Nat} (apcVal : RBAPC n d m → Bool)
    (constVal : RBGroundAtom n d m → Bool) (ψ : RBFormula n d m) : List (RBProp n d m) :=
  (formulaAPCs ψ).filterMap fun
    | .closed _ => none
    | .existsK φ => if apcVal (.existsK φ) then some (stripConstProp constVal φ) else none
    | .forallK φ => if apcVal (.forallK φ) then none else some (.neg (stripConstProp constVal φ))

private theorem alg1UniversalList_varOnly {n d m : Nat} (av : RBAPC n d m → Bool)
    (cv : RBGroundAtom n d m → Bool) (ψ : RBFormula n d m) :
    ∀ φ ∈ alg1UniversalList av cv ψ, φ.varOnly = true := by
  intro φ hmem
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.1 hmem
  cases a with
  | closed _ => simp at ha
  | forallK p =>
    cases h : av (.forallK p) <;> simp [h] at ha; subst ha; exact stripConstProp_varOnly cv p
  | existsK p =>
    cases h : av (.existsK p) <;> simp [h] at ha; subst ha; exact stripConstProp_varOnly cv p

private theorem alg1ExistentialList_varOnly {n d m : Nat} (av : RBAPC n d m → Bool)
    (cv : RBGroundAtom n d m → Bool) (ψ : RBFormula n d m) :
    ∀ φ ∈ alg1ExistentialList av cv ψ, φ.varOnly = true := by
  intro φ hmem
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.1 hmem
  cases a with
  | closed _ => simp at ha
  | existsK p =>
    cases h : av (.existsK p) <;> simp [h] at ha; subst ha; exact stripConstProp_varOnly cv p
  | forallK p =>
    cases h : av (.forallK p) <;> simp [h] at ha; subst ha; exact stripConstProp_varOnly cv p

/-- Ground literal set after clearing round `k`. -/
def clearRoundC {n d m : Nat} (C : RBGroundAtom n d m → Bool → Bool) (k : Nat) :
    RBGroundAtom n d m → Bool → Bool :=
  fun a p => if a.round = k then false else C a p

/-- Repaired accepting computation trace of `Algorithm 1` & `Algorithm 3` on `(P, ψ)`.
Explicitly enforces `I ≠ ∅`, effective visibility `v' = max P.v 1`, and no `Inc` step at round `K`
so all rounds `≥ K + 1` remain untouched at acceptance. -/
structure Alg1Trace (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData) where
  -- Accepting iteration index `K`.
  K : Nat
  -- Guessed initial round-0 state subset `I ⊆ Q_0`.
  I : Fin P.numStates → Bool
  -- Non-emptiness of `I` (`Init_a` requires at least one initial process).
  I_nonEmpty : ∃ q, I q = true
  -- Every state in `I` is an initial state of `P`.
  I_init : ∀ q, I q = true → P.initState q = true
  -- Guessed Boolean assignment to atomic presence constraints making `ψ` true.
  apcVal : RBAPC P.numStates P.dim P.numData → Bool
  -- Guessed truth values for constant-round ground atoms.
  constVal : RBGroundAtom P.numStates P.dim P.numData → Bool
  -- Formula `ψ` evaluates to `true` under `apcVal`.
  satPsi : evalFormulaBy apcVal ψ = true
  -- Closed APCs agree with `constVal`.
  closedOk : ∀ φ, RBAPC.closed φ ∈ formulaAPCs ψ →
    evalRBProp (mkRBInitCfg P I) 0 (stripConstProp constVal φ) = apcVal (.closed φ)
  -- Guessed footprints `T k` on `[k - effVis P, k]` for `k ≤ K`.
  T : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - effVis P) (k : Int)
  -- Initial local configuration of `T k` matches `mkRBInitCfg P I`.
  initConsistent : ∀ k (hk : k ≤ K),
    (T k hk).initCfg = restrictCfg P ((k : Int) - effVis P) (k : Int) (mkRBInitCfg P I)
  -- Adjacent footprint overlap consistency (`footprint[k+1-v', k](T_{k+1}) = τ_k`).
  overlap : ∀ k (hk : k < K),
    projectFootprint (((k + 1 : Nat) : Int) - effVis P) (k : Int) (Int.le_refl _) (by omega)
        (T (k + 1) (by omega)) =
      projectFootprint (((k + 1 : Nat) : Int) - effVis P) (k : Int) (by omega) (Int.le_refl _)
        (T k (by omega))
  -- Pending existential obligation mask `E k` before iteration `k`.
  E : Nat → Fin (alg1ExistentialList apcVal constVal ψ).length → Bool
  -- All existential obligations start pending at `k = 0`.
  E_init : ∀ i, E 0 i = true
  -- Existential mask only transitions from `true` to `false`.
  E_mono : ∀ k i, E (k + 1) i = true → E k i = true
  -- Pending ground literal set `C k` before iteration `k`.
  C : Nat → RBGroundAtom P.numStates P.dim P.numData → Bool → Bool
  -- Initial `C 0` records all constant-round atoms from `ψ` with their `constVal` polarity.
  C_init : ∀ a ∈ formulaConstAtoms ψ, C 0 a (constVal a) = true
  -- Mid-iteration literal set `Cmid k` after adding guessed literals for `U` and discharged `E`.
  Cmid : Nat → RBGroundAtom P.numStates P.dim P.numData → Bool → Bool
  -- `Cmid k` extends `C k`.
  Cmid_ext : ∀ k ≤ K, ∀ a p, C k a p = true → Cmid k a p = true
  -- Every universal obligation holds via literals in `Cmid k`.
  U_step : ∀ k ≤ K, ∀ φ ∈ alg1UniversalList apcVal constVal ψ, propImpliedBy (Cmid k) k φ true
  -- Every existential obligation discharged at `k` holds via literals in `Cmid k`.
  E_step : ∀ k ≤ K, ∀ i, E k i = true → E (k + 1) i = false →
    propImpliedBy (Cmid k) k ((alg1ExistentialList apcVal constVal ψ)[i]) true
  -- All literals in `Cmid k` about round `k` are satisfied by `(T k hk).finalCfg`.
  roundCheck : ∀ k (hk : k ≤ K), ∀ a p, Cmid k a p = true → a.round = k →
    evalGroundLit (T k hk).finalCfg a p = true
  -- `C (k + 1)` removes round-`k` literals from `Cmid k`.
  C_next : ∀ k ≤ K, C (k + 1) = clearRoundC (Cmid k) k
  -- Every literal in `C (k + 1)` has round `≥ k + 1`.
  C_future : ∀ k ≤ K, ∀ a p, C (k + 1) a p = true → k + 1 ≤ a.round
  -- At acceptance `K`, no existential obligations remain pending.
  E_done : ∀ i, E (K + 1) i = false
  -- All remaining literals in `C (K + 1)` hold on blank rounds.
  C_blank : ∀ a p, C (K + 1) a p = true → evalGroundLitBlank P a p = true
  -- All universal obligations hold on blank rounds.
  U_blank : ∀ φ ∈ alg1UniversalList apcVal constVal ψ, evalBlankProp P φ = true
  -- Repaired acceptance guard: `T K` performs no `Inc` step at round `K` (rounds `≥ K + 1` stay blank).
  noIncAtK : ∀ e ∈ (T K (Nat.le_refl K)).steps, e.1.src.2 = K → e.1.act ≠ .silent

/-- Extract the sliding window footprints `τ_k` on `[k - (v' - 1), k]` from an `Alg1Trace`. -/
def Alg1Trace.tau {P : RBProtocol} {ψ : RBFormula P.numStates P.dim P.numData}
    (tr : Alg1Trace P ψ) (k : Nat) (hk : k ≤ tr.K) :
    RBFootprint P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) :=
  projectFootprint ((k : Int) - (effVis P - 1 : Nat)) (k : Int)
    (by unfold effVis; omega) (Int.le_refl _) (tr.T k hk)

private theorem rbExec_blank_above {P : RBProtocol}
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ} (K : Nat)
    (hinit : ∀ r, K + 1 ≤ r → IsBlankRound P σ₀ r)
    (hv : sysExecValid (rbAllowed P) σ₀ ρ)
    (hdst : ∀ e ∈ ρ, e.1.dst.2 ≤ K ∧ e.1.src.2 ≤ K) :
    ∀ r, K + 1 ≤ r → IsBlankRound P (sysRunFrom σ₀ ρ) r := by
  induction ρ generalizing σ₀ with
  | nil => exact hinit
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨hall, _, _⟩, hvrest⟩
    rcases hdst (mv, b) List.mem_cons_self with ⟨hmd, hms⟩
    dsimp only at hmd hms
    refine ih (fun r hr => ?_) hvrest (fun e' he' => hdst e' (List.mem_cons_of_mem _ he'))
    constructor
    · intro q; simp only [sysApplyStep]
      have hnd : (q, r) ≠ mv.dst := fun h => by have := congrArg Prod.snd h; omega
      have hns : (q, r) ≠ mv.src := fun h => by have := congrArg Prod.snd h; omega
      simp [hnd, hns, (hinit r hr).1 q]
    · intro reg; simp only [sysApplyStep]
      cases hact : mv.act with
      | read _ _ => exact (hinit r hr).2 reg
      | silent => exact (hinit r hr).2 reg
      | write r' val =>
        have hr' := ((rbAllowed_bounds hall).2.1 r' val hact).2
        have hne : (r, reg) ≠ r' := fun h => by have := congrArg Prod.fst h; omega
        simp [fnUpdate, hne, (hinit r hr).2 reg]

/-- **Repaired Lemma B.8 and Forward Soundness of `Proposition 22`.**
Every accepting `Alg1Trace` reconstructs a valid abstract execution from `RBAbstractInit` leaving
all rounds `≥ K + 1` blank, satisfying every `C`, `E`, and `U` obligation (`∀ l`, fixing the
published `∃ l` typo) and hence satisfying `ψ`. -/
theorem rb_lemma_B8 {P : RBProtocol} {ψ : RBFormula P.numStates P.dim P.numData}
    (hwf : ∀ φ, RBAPC.closed φ ∈ formulaAPCs ψ → φ.isClosed = true)
    (tr : Alg1Trace P ψ) :
    ∃ (σ₀ : RBAbstractCfg P.numStates P.dim P.numData)
      (ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)),
      RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ (sysRunFrom σ₀ ρ) ∧
      (∀ r, tr.K + 1 ≤ r → IsBlankRound P (sysRunFrom σ₀ ρ) r) ∧
      (∀ k ≤ tr.K, ∀ a p, tr.Cmid k a p = true → evalGroundLit (sysRunFrom σ₀ ρ) a p = true) ∧
      (∀ φ ∈ alg1ExistentialList tr.apcVal tr.constVal ψ, ∃ k, evalRBProp (sysRunFrom σ₀ ρ) k φ = true) ∧
      (∀ φ ∈ alg1UniversalList tr.apcVal tr.constVal ψ, ∀ k, evalRBProp (sysRunFrom σ₀ ρ) k φ = true) ∧
      satRBFormula (sysRunFrom σ₀ ρ) ψ := by
  have hv' : 1 ≤ effVis P := by unfold effVis; omega
  let Tshift : (k : Nat) → k < tr.K → RBFootprint P ((k : Int) - (effVis P - 1 : Nat)) ((k : Int) + 1) :=
    fun k hk => castFootprint (by omega) (by omega) (tr.T (k + 1) (by omega))
  have hprojL : ∀ k (hk : k < tr.K),
      projectFootprint ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (Int.le_refl _) (by omega) (Tshift k hk) =
        tr.tau k (by omega) := by
    intro k hk
    have hov := tr.overlap k hk
    have h1 : (k : Int) - (effVis P - 1 : Nat) = ((k + 1 : Nat) : Int) - effVis P := by omega
    apply RBFootprint.ext
    · change restrictCfg P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (Tshift k hk).initCfg =
        restrictCfg P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (tr.T k (by omega)).initCfg
      simp only [Tshift, castFootprint_initCfg]; rw [h1]; exact congrArg RBFootprint.initCfg hov
    · change projectSteps ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (Tshift k hk).steps =
        projectSteps ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (tr.T k (by omega)).steps
      simp only [Tshift, castFootprint_steps]; rw [h1]; exact congrArg RBFootprint.steps hov
  have hprojR : ∀ k (hk : k < tr.K),
      projectFootprint (((k + 1 : Nat) : Int) - (effVis P - 1 : Nat)) ((k + 1 : Nat) : Int)
          (by omega) (by omega) (Tshift k hk) = tr.tau (k + 1) (by omega) := by
    intro k hk
    apply RBFootprint.ext <;> simp [projectFootprint, Alg1Trace.tau, Tshift]
  obtain ⟨σ₀, ρ, hv, hloc0, hsrcLe, hfp⟩ := rb_lemma_21 tr.tau Tshift hprojL hprojR
  have hσ₀Eq : σ₀ = mkRBInitCfg P tr.I := by
    apply AbstractCfg.ext
    · intro ⟨q, r⟩
      by_cases hr : r ≤ tr.K
      · have h1 := congrArg (fun τ => τ.initCfg.st (q, r)) (hfp r hr)
        have hin : inWin ((r : Int) - (effVis P - 1 : Nat)) (r : Int) r = true := by
          simp only [inWin, decide_eq_true_eq]; omega
        have hin2 : inWin ((r : Int) - effVis P) (r : Int) r = true := by
          simp only [inWin, decide_eq_true_eq]; omega
        simpa [execFootprint, Alg1Trace.tau, projectFootprint, tr.initConsistent r hr,
          restrictCfg, hin, hin2] using h1
      · have h1 := congrArg (fun c => c.st (q, r)) hloc0
        have hout : inWin (-((effVis P - 1 : Nat) : Int)) (tr.K : Int) r = false := by
          simp only [inWin, decide_eq_false_iff_not]; omega
        have hnz : r ≠ 0 := by omega
        simpa [restrictCfg, hout, mkRBInitCfg, hnz] using h1.symm
    · intro ⟨r, reg⟩
      by_cases hr : r ≤ tr.K
      · have h1 := congrArg (fun τ => τ.initCfg.data (r, reg)) (hfp r hr)
        have hin : inWin ((r : Int) - (effVis P - 1 : Nat)) (r : Int) r = true := by
          simp only [inWin, decide_eq_true_eq]; omega
        have hin2 : inWin ((r : Int) - effVis P) (r : Int) r = true := by
          simp only [inWin, decide_eq_true_eq]; omega
        simpa [execFootprint, Alg1Trace.tau, projectFootprint, tr.initConsistent r hr,
          restrictCfg, hin, hin2] using h1
      · have h1 := congrArg (fun c => c.data (r, reg)) hloc0
        have hout : inWin (-((effVis P - 1 : Nat) : Int)) (tr.K : Int) r = false := by
          simp only [inWin, decide_eq_false_iff_not]; omega
        simpa [restrictCfg, hout, mkRBInitCfg] using h1.symm
  have hinitA : RBAbstractInit P σ₀ := by
    rw [hσ₀Eq]
    obtain ⟨q0, hq0⟩ := tr.I_nonEmpty
    refine ⟨⟨(q0, 0), by simp [mkRBInitCfg, hq0]⟩, fun q k h => ?_, fun _ _ => rfl⟩
    by_cases hk : k = 0
    · exact ⟨hk, tr.I_init q (by simpa [mkRBInitCfg, hk] using h)⟩
    · simp [mkRBInitCfg, hk] at h
  let σ := sysRunFrom σ₀ ρ
  have hdstLe : ∀ e ∈ ρ, e.1.dst.2 ≤ tr.K ∧ e.1.src.2 ≤ tr.K := by
    intro e he
    have hs := hsrcLe e he
    refine ⟨?_, hs⟩
    have hall : rbAllowed P e.1 := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hsp := list_split_at ρ ⟨i, hi⟩
      rw [hsp] at hv; exact (sysExecValid_append.1 hv).2.1.1
    have hb := rbAllowed_bounds hall
    cases hact : e.1.act with
    | read r v => rw [(hb.1 r v hact).1]; exact hs
    | write r v => rw [(hb.2.1 r v hact).1]; exact hs
    | silent =>
      rw [hb.2.2 hact]
      by_cases hEq : e.1.src.2 = tr.K
      · exfalso
        have hmemτ : (e.1, if inWin ((tr.K : Int) - (effVis P - 1 : Nat)) (tr.K : Int) e.1.src.2
            then e.2 else false) ∈ (tr.tau tr.K (Nat.le_refl _)).steps := by
          rw [← hfp tr.K (Nat.le_refl _)]
          refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
          unfold moveAffectsWin; rw [show inWin ((tr.K : Int) - (effVis P - 1 : Nat)) (tr.K : Int) e.1.src.2 = true by
            simp only [inWin, decide_eq_true_eq]; omega]; rfl
        obtain ⟨e', he'F, he'M⟩ := List.mem_map.1 hmemτ
        obtain ⟨he'T, _⟩ := List.mem_filter.1 he'F
        exact tr.noIncAtK e' he'T ((congrArg (fun x => x.1.src.2) he'M).trans hEq)
          ((congrArg (fun x => x.1.act) he'M).trans hact)
      · omega
  have hblank : ∀ r, tr.K + 1 ≤ r → IsBlankRound P σ r :=
    rbExec_blank_above tr.K (fun r hr => ⟨fun q => by rw [hσ₀Eq]; simp [mkRBInitCfg]; omega,
      fun reg => by rw [hσ₀Eq]; rfl⟩) hv hdstLe
  have hfinalAgree : ∀ k (hk : k ≤ tr.K), ∀ a, a.round = k →
      evalGroundAtom (tr.T k hk).finalCfg a = evalGroundAtom σ a := by
    intro k hk a har
    have hτf : (tr.tau k hk).finalCfg = restrictCfg P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) σ := by
      rw [← hfp k hk, execFootprint_finalCfg]
    have hτf2 : (tr.tau k hk).finalCfg =
        restrictCfg P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (tr.T k hk).finalCfg :=
      projectFootprint_finalCfg _ _ _ _ (tr.T k hk)
    have hin : inWin ((k : Int) - (effVis P - 1 : Nat)) (k : Int) k = true := by
      simp only [inWin, decide_eq_true_eq]; omega
    cases a with
    | populated q r =>
      dsimp [RBGroundAtom.round] at har; subst har
      have h1 := congrArg (fun c => c.st (q, r)) (hτf2.symm.trans hτf)
      simpa [evalGroundAtom, restrictCfg, hin] using h1
    | contains reg r v =>
      dsimp [RBGroundAtom.round] at har; subst har
      have h1 := congrArg (fun c => c.data (r, reg)) (hτf2.symm.trans hτf)
      simp only [restrictCfg, hin, ↓reduceIte] at h1
      simp [evalGroundAtom, h1]
  have hlitFromC : ∀ k, k ≤ tr.K + 1 → ∀ a p, tr.C k a p = true → evalGroundLit σ a p = true := by
    intro k
    suffices ∀ d, d ≤ tr.K + 1 → ∀ a p, tr.C (tr.K + 1 - d) a p = true → evalGroundLit σ a p = true by
      intro hk a p hc
      have h := this (tr.K + 1 - k) (by omega) a p
      rw [Nat.sub_sub_self hk] at h; exact h hc
    intro d
    induction d with
    | zero =>
      intro _ a p hc
      have hr : tr.K + 1 ≤ a.round := tr.C_future tr.K (Nat.le_refl _) a p (by simpa using hc)
      have hbl := tr.C_blank a p (by simpa using hc)
      have hEq : evalGroundAtom σ a = evalGroundAtomBlank P a := by
        cases a with
        | populated q r => exact (hblank r hr).1 q
        | contains reg r v => simp [evalGroundAtom, evalGroundAtomBlank, (hblank r hr).2 reg]
      simpa [evalGroundLit, evalGroundLitBlank, hEq] using hbl
    | succ d ih =>
      intro hd a p hc
      let k := tr.K - d
      have hkEq : tr.K + 1 - (d + 1) = k := by omega
      have hk1 : tr.K + 1 - d = k + 1 := by omega
      rw [hkEq] at hc
      have hmid := tr.Cmid_ext k (by omega) a p hc
      by_cases har : a.round = k
      · have hchk := tr.roundCheck k (by omega) a p hmid har
        have hag := hfinalAgree k (by omega) a har
        simpa [evalGroundLit, hag] using hchk
      · have hc1 : tr.C (k + 1) a p = true := by
          rw [tr.C_next k (by omega)]; simp [clearRoundC, har, hmid]
        exact ih (by omega) a p (hk1.symm ▸ hc1)
  have hmidOk : ∀ k ≤ tr.K, ∀ a p, tr.Cmid k a p = true → evalGroundLit σ a p = true := by
    intro k hk a p hm
    by_cases har : a.round = k
    · have hchk := tr.roundCheck k hk a p hm har
      simpa [evalGroundLit, hfinalAgree k hk a har] using hchk
    · exact hlitFromC (k + 1) (by omega) a p (by rw [tr.C_next k hk]; simp [clearRoundC, har, hm])
  have hEok : ∀ φ ∈ alg1ExistentialList tr.apcVal tr.constVal ψ, ∃ k, evalRBProp σ k φ = true := by
    intro φ hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hdis : ∃ k ≤ tr.K, tr.E k ⟨i, hi⟩ = true ∧ tr.E (k + 1) ⟨i, hi⟩ = false := by
      suffices ∀ n, tr.E 0 ⟨i, hi⟩ = true → tr.E (n + 1) ⟨i, hi⟩ = false →
          ∃ k ≤ n, tr.E k ⟨i, hi⟩ = true ∧ tr.E (k + 1) ⟨i, hi⟩ = false from
        this tr.K (tr.E_init _) (tr.E_done _)
      intro n; induction n with
      | zero => intro h0 h1; exact ⟨0, Nat.le_refl 0, h0, h1⟩
      | succ n ihn =>
        intro h0 h1
        cases hn : tr.E (n + 1) ⟨i, hi⟩ with
        | false => obtain ⟨k, hk, h1', h2'⟩ := ihn h0 hn; exact ⟨k, by omega, h1', h2'⟩
        | true => exact ⟨n + 1, Nat.le_refl _, hn, h1⟩
    obtain ⟨k, hk, h1, h2⟩ := hdis
    exact ⟨k, propImpliedBy_sound (hmidOk k hk) k (tr.E_step k hk ⟨i, hi⟩ h1 h2)⟩
  have hUok : ∀ φ ∈ alg1UniversalList tr.apcVal tr.constVal ψ, ∀ k, evalRBProp σ k φ = true := by
    intro φ hmem k
    by_cases hk : k ≤ tr.K
    · exact propImpliedBy_sound (hmidOk k hk) k (tr.U_step k hk φ hmem)
    · rw [evalRBProp_eq_blank hblank (by omega) (alg1UniversalList_varOnly tr.apcVal tr.constVal ψ φ hmem)]
      exact tr.U_blank φ hmem
  have hconstOk : ∀ a ∈ formulaConstAtoms ψ, evalGroundAtom σ a = tr.constVal a := by
    intro a ha
    have h := hlitFromC 0 (Nat.zero_le _) a (tr.constVal a) (tr.C_init a ha)
    cases hc : tr.constVal a <;> simp [evalGroundLit, hc] at h <;> exact h
  have hsat : satRBFormula σ ψ := by
    refine (evalFormulaBy_iff_sat (σ := σ) (val := tr.apcVal) ?_).1 tr.satPsi
    intro a ha
    have hca : ∀ x ∈ apcConstAtoms a, evalGroundAtom σ x = tr.constVal x :=
      fun x hx => hconstOk x (List.mem_flatMap.2 ⟨a, ha, hx⟩)
    cases a with
    | closed φ =>
      have hsc := tr.closedOk φ ha
      have hstrip := evalRBProp_stripConst (σ := σ) (g := tr.constVal) 0 hca
      have heq : evalRBProp σ 0 φ = tr.apcVal (.closed φ) := by
        rw [← hstrip, stripConstProp_isClosed_const tr.constVal σ (mkRBInitCfg P tr.I) (hwf φ ha), hsc]
      simp [satRBAPC, heq]
    | existsK φ =>
      cases hv' : tr.apcVal (.existsK φ) with
      | true =>
        have hm : stripConstProp tr.constVal φ ∈ alg1ExistentialList tr.apcVal tr.constVal ψ :=
          List.mem_filterMap.2 ⟨.existsK φ, ha, by simp [hv']⟩
        obtain ⟨k, hk⟩ := hEok _ hm
        exact ⟨fun _ => ⟨k, (evalRBProp_stripConst k hca).symm.trans hk⟩, fun _ => rfl⟩
      | false =>
        have hm : RBProp.neg (stripConstProp tr.constVal φ) ∈ alg1UniversalList tr.apcVal tr.constVal ψ :=
          List.mem_filterMap.2 ⟨.existsK φ, ha, by simp [hv']⟩
        refine ⟨(fun h => by cases h), fun ⟨k, hk⟩ => ?_⟩
        have hu := hUok _ hm k
        simp only [evalRBProp, evalRBProp_stripConst k hca, hk] at hu; cases hu
    | forallK φ =>
      cases hv' : tr.apcVal (.forallK φ) with
      | true =>
        have hm : stripConstProp tr.constVal φ ∈ alg1UniversalList tr.apcVal tr.constVal ψ :=
          List.mem_filterMap.2 ⟨.forallK φ, ha, by simp [hv']⟩
        exact ⟨fun _ k => (evalRBProp_stripConst k hca).symm.trans (hUok _ hm k), fun _ => rfl⟩
      | false =>
        have hm : RBProp.neg (stripConstProp tr.constVal φ) ∈ alg1ExistentialList tr.apcVal tr.constVal ψ :=
          List.mem_filterMap.2 ⟨.forallK φ, ha, by simp [hv']⟩
        obtain ⟨k, hk⟩ := hEok _ hm
        refine ⟨(fun h => by cases h), fun hall => ?_⟩
        simp only [evalRBProp, evalRBProp_stripConst k hca, hall k] at hk; cases hk
  exact ⟨σ₀, ρ, hinitA, ⟨hv, rfl⟩, hblank, hmidOk, hEok, hUok, hsat⟩

/-- Maximum destination/source round touched by any step in `ρ`. -/
def execMaxRound {n d m : Nat} : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool) → Nat
  | [] => 0
  | (mv, _) :: rest => max (max mv.src.2 mv.dst.2) (execMaxRound rest)

private theorem execMaxRound_le {n d m : Nat}
    {ρ : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool)} :
    ∀ e ∈ ρ, e.1.src.2 ≤ execMaxRound ρ ∧ e.1.dst.2 ≤ execMaxRound ρ := by
  induction ρ with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro e he; rcases List.mem_cons.1 he with rfl | hmem
    · simp only [execMaxRound]; constructor <;> omega
    · have := ih e hmem; simp only [execMaxRound]; constructor <;> omega

private theorem length_filter_eq_finRange {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = ((List.finRange l.length).filter (fun i => p l[i])).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons, List.finRange_succ, List.filter_map,
      Function.comp_def]
    cases hpx : p x <;> simp [hpx, ih]

/-- Step-count bound on `projectSteps lo hi ρ` from a per-round normal-form step bound `B`. -/
theorem projectSteps_length_le {P : RBProtocol} {lo hi : Int}
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) {B : Nat} (hcnt : ∀ r, rbRoundStepCount ρ r ≤ B)
    (hlo : lo ≤ hi) :
    (projectSteps lo hi ρ).length ≤ ((hi - lo).toNat + 2) * B := by
  have hlenEq : (projectSteps lo hi ρ).length =
      ((List.finRange ρ.length).filter (fun i => moveAffectsWin lo hi (ρ[i]).1)).length := by
    unfold projectSteps; rw [List.length_map, length_filter_eq_finRange]
  rw [hlenEq]
  by_cases hhi0 : hi < 0
  · have hnil : (List.finRange ρ.length).filter (fun i => moveAffectsWin lo hi (ρ[i]).1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro i hiM
      have haff := (List.mem_filter.1 hiM).2
      have hall : rbAllowed P (ρ[i]).1 := by
        have hsp := list_split_at ρ i; rw [hsp] at hv; exact (sysExecValid_append.1 hv).2.1.1
      have := moveAffectsWin_src_le hall haff; omega
    rw [hnil]; exact Nat.zero_le _
  · let base : Nat := if lo ≤ 1 then 0 else (lo - 1).toNat
    let rs : List Nat := (List.range ((hi - lo).toNat + 2)).map (fun j => base + j)
    have htoDiff : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
    have hsub : ∀ i ∈ List.finRange ρ.length, moveAffectsWin lo hi (ρ[i]).1 = true →
        decide ((ρ[i]).1.src.2 ∈ rs) = true := by
      intro i _ haff
      have hall : rbAllowed P (ρ[i]).1 := by
        have hsp := list_split_at ρ i; rw [hsp] at hv; exact (sysExecValid_append.1 hv).2.1.1
      have hsrcHi := moveAffectsWin_src_le hall haff
      have hsrcLo : lo - 1 ≤ ((ρ[i]).1.src.2 : Int) := by
        unfold moveAffectsWin at haff
        rcases (Bool.or_eq_true _ _).mp haff with hs | hd
        · simp only [inWin, decide_eq_true_eq] at hs; omega
        · cases hact : (ρ[i]).1.act <;> rw [hact] at hd
          · cases hd
          · cases hd
          · simp only [inWin, decide_eq_true_eq] at hd
            have := (rbAllowed_bounds hall).2.2 hact; omega
      rw [decide_eq_true_eq]
      refine List.mem_map.2 ⟨(ρ[i]).1.src.2 - base, List.mem_range.2 ?_, ?_⟩
      · by_cases hlo1 : lo ≤ 1
        · simp only [base, hlo1, ↓reduceIte]; omega
        · have htoBase : ((lo - 1).toNat : Int) = lo - 1 := Int.toNat_of_nonneg (by omega)
          simp only [base, hlo1, ↓reduceIte]; omega
      · by_cases hlo1 : lo ≤ 1
        · simp only [base, hlo1, ↓reduceIte]; omega
        · have htoBase : ((lo - 1).toNat : Int) = lo - 1 := Int.toNat_of_nonneg (by omega)
          simp only [base, hlo1, ↓reduceIte]; omega
    have hmono := length_filter_mono (l := List.finRange ρ.length) hsub
    have hsum : ∀ l : List Nat,
        ((List.finRange ρ.length).filter (fun i => decide ((ρ[i]).1.src.2 ∈ l))).length ≤ l.length * B := by
      intro l; induction l with
      | nil => simp
      | cons r rest ih =>
        have hor := length_filter_or_le (l := List.finRange ρ.length)
          (p := fun i => decide ((ρ[i]).1.src.2 = r)) (q := fun i => decide ((ρ[i]).1.src.2 ∈ rest))
        have heq : (List.finRange ρ.length).filter (fun i => decide ((ρ[i]).1.src.2 ∈ r :: rest)) =
            (List.finRange ρ.length).filter (fun i =>
              decide ((ρ[i]).1.src.2 = r) || decide ((ρ[i]).1.src.2 ∈ rest)) := by
          congr 1; funext i; simp [List.mem_cons]
        rw [heq]
        have hrB : ((List.finRange ρ.length).filter (fun i => decide ((ρ[i]).1.src.2 = r))).length ≤ B :=
          hcnt r
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have hlenRs : rs.length = (hi - lo).toNat + 2 := by simp [rs]
    have h2 := hsum rs; rw [hlenRs] at h2; omega

/-- **Repaired Proposition 22 (Correctness of `Algorithm 1`, with Normal-Form Footprints).**
`(P, ψ)` is a positive instance of round-based PRP if and only if there exists an accepting
`Alg1Trace` on `(P, ψ)` (with normal-form window step count at most
`(effVis P + 2) * (|Q| * (2 * v + 5) + dim)`). -/
theorem rb_proposition_22 {P : RBProtocol} {ψ : RBFormula P.numStates P.dim P.numData}
    (hwf : ∀ φ, RBAPC.closed φ ∈ formulaAPCs ψ → φ.isClosed = true) :
    RBPRP P ψ ↔
      ∃ tr : Alg1Trace P ψ,
        ∀ k (hk : k ≤ tr.K),
          (tr.T k hk).steps.length ≤ (effVis P + 2) * (P.numStates * (2 * P.v + 5) + P.dim) := by
  constructor
  · rintro ⟨σ₀, ρ₀, σ, hinit, hrun, hsat⟩
    obtain ⟨ρ, hrunNF, hcnt⟩ := rb_normalForm_exists hrun
    rcases hrunNF with ⟨hv, hrf⟩
    subst hrf
    let σ := sysRunFrom σ₀ ρ
    let av : RBAPC P.numStates P.dim P.numData → Bool := fun a =>
      @decide (satRBAPC σ a) (Classical.propDecidable _)
    have hav_iff : ∀ a, av a = true ↔ satRBAPC σ a := fun a => by
      dsimp [av]; exact @decide_eq_true_iff _ (Classical.propDecidable _)
    let cv : RBGroundAtom P.numStates P.dim P.numData → Bool := evalGroundAtom σ
    let U := alg1UniversalList av cv ψ
    let E0 := alg1ExistentialList av cv ψ
    have hUsat : ∀ φ ∈ U, ∀ k, evalRBProp σ k φ = true := by
      intro φ hφ k
      obtain ⟨a, _, hfm⟩ := List.mem_filterMap.1 hφ
      cases a with
      | closed _ => simp at hfm
      | forallK p =>
        cases hav : av (.forallK p) with
        | false => simp [hav] at hfm
        | true =>
          simp only [hav, ↓reduceIte, Option.some.injEq] at hfm
          rw [← hfm, evalRBProp_stripConst k (fun _ _ => rfl)]
          exact (hav_iff (.forallK p)).1 hav k
      | existsK p =>
        cases hav : av (.existsK p) with
        | true => simp [hav] at hfm
        | false =>
          simp only [hav, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfm
          rw [← hfm]; simp only [evalRBProp, Bool.not_eq_true']
          rw [evalRBProp_stripConst k (fun _ _ => rfl)]
          cases hp : evalRBProp σ k p with
          | false => rfl
          | true =>
            have ht := (hav_iff (.existsK p)).2 ⟨k, hp⟩
            rw [hav] at ht; cases ht
    have hEwit : ∀ i : Fin E0.length, ∃ w : Nat, evalRBProp σ w (E0[i]) = true := by
      intro i
      obtain ⟨a, _, hfm⟩ := List.mem_filterMap.1 (List.getElem_mem i.isLt)
      cases a with
      | closed _ => simp at hfm
      | existsK φ =>
        cases hav : av (.existsK φ) with
        | false => simp [hav] at hfm
        | true =>
          simp only [hav, ↓reduceIte, Option.some.injEq] at hfm
          obtain ⟨w, hw⟩ := (hav_iff (.existsK φ)).1 hav
          refine ⟨w, ?_⟩
          change evalRBProp σ w E0[i.val] = true
          rw [← hfm, evalRBProp_stripConst w (fun _ _ => rfl)]; exact hw
      | forallK φ =>
        cases hav : av (.forallK φ) with
        | true => simp [hav] at hfm
        | false =>
          simp only [hav, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfm
          have hex : ∃ w, evalRBProp σ w φ = false := by
            apply Classical.byContradiction; intro hno
            have hall : ∀ w, evalRBProp σ w φ = true := fun w => by
              cases hw : evalRBProp σ w φ with
              | true => rfl
              | false => exact False.elim (hno ⟨w, hw⟩)
            have ht := (hav_iff (.forallK φ)).2 hall; rw [hav] at ht; cases ht
          obtain ⟨w, hw⟩ := hex
          refine ⟨w, ?_⟩
          change evalRBProp σ w E0[i.val] = true
          rw [← hfm]; simp only [evalRBProp]; rw [evalRBProp_stripConst w (fun _ _ => rfl), hw]; rfl
    let wit : Fin E0.length → Nat := fun i => Classical.choose (hEwit i)
    let maxWit : Nat := (List.finRange E0.length).foldl (fun acc i => max acc (wit i)) 0
    have hwitLe : ∀ i : Fin E0.length, wit i ≤ maxWit := by
      suffices ∀ (l : List (Fin E0.length)) (init : Nat),
          init ≤ l.foldl (fun acc j => max acc (wit j)) init ∧
          ∀ j ∈ l, wit j ≤ l.foldl (fun acc j => max acc (wit j)) init from
        fun i => (this (List.finRange E0.length) 0).2 i (List.mem_finRange i)
      intro l; induction l with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro init; obtain ⟨h1, h2⟩ := ih (max init (wit x))
        simp only [List.foldl_cons]
        exact ⟨by omega, fun j hj => by rcases List.mem_cons.1 hj with rfl | hmem; omega; exact h2 j hmem⟩
    let K := max (execMaxRound ρ) maxWit
    let I : Fin P.numStates → Bool := fun q => σ₀.st (q, 0)
    have hσ₀Eq : σ₀ = mkRBInitCfg P I := by
      apply AbstractCfg.ext
      · intro ⟨q, r⟩
        by_cases hr : r = 0
        · subst hr; rfl
        · cases hq : σ₀.st (q, r) with
          | false => simp [mkRBInitCfg, hr]
          | true => exact False.elim (hr (hinit.2.1 q r hq).1)
      · intro ⟨r, reg⟩; exact hinit.2.2 r reg
    have hblank : ∀ r, K + 1 ≤ r → IsBlankRound P σ r :=
      rbExec_blank_above K (fun r hr => ⟨fun q => by rw [hσ₀Eq]; simp [mkRBInitCfg]; omega,
        fun reg => by rw [hσ₀Eq]; rfl⟩) hv (fun e he => by
          have := execMaxRound_le e he; exact ⟨by omega, by omega⟩)
    let C : Nat → RBGroundAtom P.numStates P.dim P.numData → Bool → Bool := fun k a p =>
      decide (k ≤ a.round ∧ evalGroundAtom σ a = p)
    let tr : Alg1Trace P ψ :=
      { K := K, I := I
        I_nonEmpty := by
          obtain ⟨⟨q, r⟩, hqr⟩ := hinit.1
          have hr0 := (hinit.2.1 q r hqr).1; subst hr0; exact ⟨q, hqr⟩
        I_init := fun q hq => (hinit.2.1 q 0 hq).2
        apcVal := av, constVal := cv
        satPsi := (evalFormulaBy_iff_sat (σ := σ) (val := av) (fun a _ => hav_iff a)).2 hsat
        closedOk := fun φ hφ => by
          rw [stripConstProp_isClosed_const cv (mkRBInitCfg P I) σ (hwf φ hφ),
              evalRBProp_stripConst 0 (fun _ _ => rfl)]
          cases h : evalRBProp σ 0 φ with
          | true => exact ((hav_iff (.closed φ)).2 h).symm
          | false =>
            cases ha : av (.closed φ) with
            | false => rfl
            | true =>
              have hsat' := (hav_iff (.closed φ)).1 ha
              dsimp only [satRBAPC] at hsat'; rw [h] at hsat'; cases hsat'
        T := fun k _ => execFootprint P ((k : Int) - effVis P) (k : Int) hv
        initConsistent := fun k _ => by simp [execFootprint, hσ₀Eq]
        overlap := fun k _ => by rw [projectFootprint_execFootprint, projectFootprint_execFootprint]
        E := fun k i => decide (k ≤ wit i)
        E_init := fun _ => by simp
        E_mono := fun _ _ h => by simp only [decide_eq_true_eq] at h ⊢; omega
        C := C, C_init := fun _ _ => by simp [C, cv], Cmid := C, Cmid_ext := fun _ _ _ _ h => h
        U_step := fun k _ φ hφ => by
          have hcomp := propImpliedBy_complete (σ := σ) (S := C k) k (φ := φ) (fun a ha => by
            simp [C, propInstAtoms_ge k (alg1UniversalList_varOnly av cv ψ φ hφ) ha])
          simpa [hUsat φ hφ k] using hcomp
        E_step := fun k _ i h1 h2 => by
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
          have hwk : wit i = k := by omega
          have hsatφ : evalRBProp σ k (E0[i]) = true := hwk ▸ Classical.choose_spec (hEwit i)
          have hcomp := propImpliedBy_complete (σ := σ) (S := C k) k (φ := E0[i]) (fun a ha => by
            simp [C, propInstAtoms_ge k (alg1ExistentialList_varOnly av cv ψ (E0[i]) (List.getElem_mem i.isLt)) ha])
          rw [hsatφ] at hcomp; exact hcomp
        roundCheck := fun k _ a p hc har => by
          simp only [C, decide_eq_true_eq] at hc
          have hfinal := execFootprint_finalCfg P ((k : Int) - effVis P) (k : Int) hv
          have hin : inWin ((k : Int) - effVis P) (k : Int) k = true := by
            simp only [inWin, decide_eq_true_eq]; omega
          have heqA : evalGroundAtom (execFootprint P ((k : Int) - effVis P) (k : Int) hv).finalCfg a =
              evalGroundAtom σ a := by
            rw [hfinal]
            cases a with
            | populated q r =>
              dsimp [RBGroundAtom.round] at har; subst har
              simp only [evalGroundAtom, restrictCfg, hin, ↓reduceIte]; rfl
            | contains reg r v =>
              dsimp [RBGroundAtom.round] at har; subst har
              simp only [evalGroundAtom, restrictCfg, hin, ↓reduceIte]; rfl
          rw [evalGroundLit, heqA, hc.2]; cases p <;> rfl
        C_next := fun k _ => by
          funext a p; simp only [C, clearRoundC]
          by_cases har : a.round = k
          · simp only [har, ↓reduceIte, decide_eq_false_iff_not]; omega
          · simp only [har, ↓reduceIte]
            by_cases hle : k ≤ a.round
            · have hle1 : k + 1 ≤ a.round := by omega
              simp [hle, hle1]
            · have hle1 : ¬ (k + 1 ≤ a.round) := by omega
              simp [hle, hle1]
        C_future := fun k _ a p hc => by simp only [C, decide_eq_true_eq] at hc; exact hc.1
        E_done := fun i => by simp only [decide_eq_false_iff_not]; have := hwitLe i; omega
        C_blank := fun a p hc => by
          simp only [C, decide_eq_true_eq] at hc
          have heq : evalGroundAtom σ a = evalGroundAtomBlank P a := by
            cases a with
            | populated q r => exact (hblank r hc.1).1 q
            | contains reg r v => simp [evalGroundAtom, evalGroundAtomBlank, (hblank r hc.1).2 reg]
          rw [evalGroundLitBlank, ← heq, hc.2]; cases p <;> rfl
        U_blank := fun φ hφ => by
          rw [← evalRBProp_eq_blank hblank (Nat.le_refl (K + 1)) (alg1UniversalList_varOnly av cv ψ φ hφ)]
          exact hUsat φ hφ (K + 1)
        noIncAtK := fun e he hs hact => by
          dsimp only [execFootprint, projectSteps] at he
          obtain ⟨e₀, he₀F, he₀M⟩ := List.mem_map.1 he
          obtain ⟨he₀Mem, _⟩ := List.mem_filter.1 he₀F
          have hmv : e₀.1 = e.1 := by simpa using congrArg Prod.fst he₀M
          have hall : rbAllowed P e₀.1 := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₀Mem
            have hsp := list_split_at ρ ⟨i, hi⟩
            rw [hsp] at hv; exact (sysExecValid_append.1 hv).2.1.1
          have hdst := (rbAllowed_bounds hall).2.2 (hmv.symm ▸ hact)
          have hle := (execMaxRound_le e₀ he₀Mem).2
          rw [hmv] at hdst hle; dsimp only [K] at hs; omega }
    refine ⟨tr, fun k _ => ?_⟩
    have hbound := projectSteps_length_le (lo := (k : Int) - effVis P) (hi := (k : Int)) hv hcnt (by omega)
    have hsub : ((k : Int) - ((k : Int) - effVis P)).toNat = effVis P := by omega
    simpa [tr, execFootprint, hsub] using hbound
  · rintro ⟨tr, _⟩
    obtain ⟨σ₀, ρ, hi, hr, _, _, _, _, hsat⟩ := rb_lemma_B8 hwf tr
    exact ⟨σ₀, ρ, sysRunFrom σ₀ ρ, hi, hr, hsat⟩

/-- 2-state `v = 1` protocol (`q₀ —Inc→ q₁`) demonstrating why the `noIncAtK` acceptance guard is
necessary in `Algorithm 1`: omitting it produces a false acceptance on an unsatisfiable PRP. -/
def incAtKCounterProto : RBProtocol where
  numStates := 2
  dim := 1
  numData := 1
  v := 1
  d0 := ⟨0, by omega⟩
  initState := fun q => decide (q.val = 0)
  trans := [⟨⟨0, by omega⟩, .inc, ⟨1, by omega⟩⟩]

/-- **Counterexample Showing `noIncAtK` Guard Necessity in `Algorithm 1`.**
On `incAtKCounterProto` with `ψ := ¬(q₀, 0) ∧ ∀ l, ¬(q₁, l)`, no reachable configuration satisfies
`ψ`, yet the single-step deserting footprint `T_0` on `[-1, 0]` taking `((q₀, Inc, q₁), 0)` clears
`[-1, 0]` to empty while satisfying all unguarded `TestPresenceConstraint` checks at `K = 0`. -/
theorem alg1_accept_inc_at_K_counterexample :
    let P := incAtKCounterProto
    let q0 : Fin P.numStates := ⟨0, by simp [P, incAtKCounterProto]⟩
    let q1 : Fin P.numStates := ⟨1, by simp [P, incAtKCounterProto]⟩
    let ψ : RBFormula P.numStates P.dim P.numData :=
      .conj (.apc (.closed (.neg (.atom (.populated q0 (.const 0))))))
            (.apc (.forallK (.neg (.atom (.populated q1 (.varPlus 0))))))
    ¬ RBPRP P ψ ∧
    ∃ T0 : RBFootprint P (-1) 0,
      T0.initCfg = restrictCfg P (-1) 0 (mkRBInitCfg P P.initState) ∧
      T0.finalCfg.st (q0, 0) = false ∧ T0.finalCfg.st (q1, 0) = false ∧
      evalBlankProp P (.neg (.atom (.populated q1 (.varPlus 0)))) = true := by
  intro P q0 q1 ψ
  constructor
  · rintro ⟨σ₀, ρ, σ, hinit, ⟨hv, rfl⟩, hsat⟩
    rcases hsat with ⟨hnot0, hall1⟩
    have hq0init : σ₀.st (q0, 0) = true := by
      obtain ⟨⟨q, r⟩, hqr⟩ := hinit.1
      have ⟨hr0, hqi⟩ := hinit.2.1 q r hqr
      have hqEq : q = q0 := Fin.ext (by simp only [P, incAtKCounterProto, decide_eq_true_eq] at hqi; exact hqi)
      subst hr0; subst hqEq; exact hqr
    have hinv : ∀ (c : RBAbstractCfg P.numStates P.dim P.numData)
        (steps : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)),
        sysExecValid (rbAllowed P) c steps →
        (c.st (q0, 0) = true ∨ ∃ k, c.st (q1, k) = true) →
        ((sysRunFrom c steps).st (q0, 0) = true ∨ ∃ k, (sysRunFrom c steps).st (q1, k) = true) := by
      intro c steps
      induction steps generalizing c with
      | nil => intro _ h; exact h
      | cons e rest ih =>
        rcases e with ⟨mv, b⟩; intro ⟨⟨hall, _, _⟩, hvr⟩ hdisj
        obtain ⟨δ, hδ, k, hmv, _⟩ := hall
        have hδ' : δ = ⟨q0, .inc, q1⟩ := by
          change δ ∈ [⟨q0, .inc, q1⟩] at hδ; simpa using hδ
        subst hδ'
        have hdst : mv.dst = (q1, k + 1) := by rw [← hmv]; rfl
        exact ih (sysApplyStep c mv b) hvr (Or.inr ⟨k + 1, by simp [sysApplyStep, hdst]⟩)
    rcases hinv σ₀ ρ hv (Or.inl hq0init) with h0 | ⟨k, hk⟩
    · simp only [satRBFormula, satRBAPC, evalRBProp, evalRBAtom, evalRBTerm, h0] at hnot0; cases hnot0
    · have := hall1 k; simp only [evalRBProp, evalRBAtom, evalRBTerm, Nat.add_zero, hk] at this; cases this
  · let δ : RBTransition P.numStates P.dim P.numData P.v := ⟨q0, .inc, q1⟩
    let σ₀ := mkRBInitCfg P P.initState
    have hv : sysExecValid (rbAllowed P) σ₀ [(rbMoveOf δ 0, true)] :=
      ⟨⟨⟨δ, List.mem_cons_self, 0, rfl, fun _ _ _ h => by cases h⟩,
        by simp [σ₀, mkRBInitCfg, rbMoveOf, δ, P, incAtKCounterProto, q0], trivial⟩, trivial⟩
    let T0 := execFootprint P (-1) 0 hv
    refine ⟨T0, rfl, ?_, ?_, rfl⟩
    · rw [execFootprint_finalCfg]
      simp [restrictCfg, inWin, sysRunFrom, sysApplyStep, rbMoveOf, δ, q0, q1, P, incAtKCounterProto]
    · rw [execFootprint_finalCfg]
      simp [restrictCfg, inWin, sysRunFrom, sysApplyStep, rbMoveOf, δ, q0, q1, P, incAtKCounterProto,
        σ₀, mkRBInitCfg]

end PresenceAndAlg1

/-! ## Section 4: Repaired `Lemma B.12`, `Proposition 23`, and Pigeonhole Stopping Bound -/

section SpaceAndPigeonhole

/-- Exact binary bit-length of a natural number (`natBitLen 0 = 1`, `natBitLen (2^k) = k + 1`). -/
def natBitLen (n : Nat) : Nat :=
  if n ≤ 1 then 1 else natBitLen (n / 2) + 1
termination_by n

/-- `natBitLen n` is always at least `1`. -/
theorem natBitLen_pos (n : Nat) : 1 ≤ natBitLen n := by
  unfold natBitLen; split <;> omega

/-- Every `n : Nat` satisfies `n < 2 ^ natBitLen n`. -/
theorem natBitLen_lt_pow (n : Nat) : n < 2 ^ natBitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBitLen
    split
    · rename_i h; simp; omega
    · rename_i h
      have hsub : n / 2 < 2 ^ natBitLen (n / 2) := ih (n / 2) (by omega)
      rw [Nat.pow_succ]; omega

/-- `natBitLen` is monotone. -/
theorem natBitLen_mono {a b : Nat} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold natBitLen
    split
    · rename_i ha; split <;> omega
    · rename_i ha
      have hb : ¬ (b ≤ 1) := by omega
      simp only [hb, ↓reduceIte]
      have := ih (b / 2) (by omega) (a := a / 2) (by omega)
      omega

/-- Exact bit-length of powers of two: `natBitLen (2 ^ k) = k + 1`. -/
theorem natBitLen_two_pow (k : Nat) : natBitLen (2 ^ k) = k + 1 := by
  induction k with
  | zero => unfold natBitLen; simp
  | succ k ih =>
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hgt : ¬ (2 ^ (k + 1) ≤ 1) := by rw [Nat.pow_succ]; omega
    conv => lhs; unfold natBitLen
    simp only [hgt, ↓reduceIte]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]

/-- `natBitLen n ≤ n + 1` for every `n : Nat`. -/
theorem natBitLen_le_succ (n : Nat) : natBitLen n ≤ n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBitLen
    split
    · omega
    · rename_i h; have := ih (n / 2) (by omega); omega

private theorem pow2_gt_sq_of_ge5 (k : Nat) (hk : 5 ≤ k) : k * k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h5 : 5 ≤ k
    · have hih := ih h5
      have hsq : (k + 1) * (k + 1) ≤ 2 * (k * k) := by
        have h1 : 2 * k + 1 ≤ k * k := by
          have : 5 * k ≤ k * k := Nat.mul_le_mul_right k h5
          omega
        have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        omega
      rw [Nat.pow_succ]; omega
    · have hk4 : k = 4 := by omega
      subst hk4; decide

/-- Bit-size of one local configuration across `W` relative rounds. -/
def localCfgBits (P : RBProtocol) (W : Nat) : Nat :=
  W * (P.numStates + P.dim * natBitLen P.numData)

/-- Bit-size of one relative-round move plus its deserting flag across window width `W`. -/
def moveBits (P : RBProtocol) (W : Nat) : Nat :=
  2 * natBitLen P.numStates + natBitLen P.dim + natBitLen P.numData +
    natBitLen (P.v + 1) + natBitLen (W + 1) + 3

/-- Repaired move-list + initial-config footprint bit-size (`Lemma B.12`, encoding 1). -/
def footprintBitsMoveList (P : RBProtocol) (W numSteps : Nat) : Nat :=
  localCfgBits P W + numSteps * moveBits P W

/-- Repaired configuration-sequence footprint bit-size (`Lemma B.12`, encoding 2). -/
def footprintBitsCfgList (P : RBProtocol) (W numSteps : Nat) : Nat :=
  (numSteps + 1) * localCfgBits P W + numSteps * moveBits P W

/-- Maximum numeric constant occurring in a round term. -/
def rbTermMaxConst : RBTerm → Nat
  | .const m => m
  | .varPlus m => m

/-- Maximum numeric constant occurring in an atomic proposition. -/
def rbAtomMaxConst {n d m : Nat} : RBAtom n d m → Nat
  | .populated _ t => rbTermMaxConst t
  | .contains _ t _ => rbTermMaxConst t

/-- Maximum numeric constant occurring in a proposition. -/
def rbPropMaxConst {n d m : Nat} : RBProp n d m → Nat
  | .tt => 0
  | .ff => 0
  | .atom a => rbAtomMaxConst a
  | .neg φ => rbPropMaxConst φ
  | .conj φ₁ φ₂ => max (rbPropMaxConst φ₁) (rbPropMaxConst φ₂)
  | .disj φ₁ φ₂ => max (rbPropMaxConst φ₁) (rbPropMaxConst φ₂)

/-- Maximum numeric constant occurring in an APC. -/
def rbAPCMaxConst {n d m : Nat} : RBAPC n d m → Nat
  | .closed φ => rbPropMaxConst φ
  | .existsK φ => rbPropMaxConst φ
  | .forallK φ => rbPropMaxConst φ

/-- Maximum numeric constant `M` occurring anywhere in a presence constraint `ψ`. -/
def rbFormulaMaxConst {n d m : Nat} : RBFormula n d m → Nat
  | .tt => 0
  | .ff => 0
  | .apc a => rbAPCMaxConst a
  | .neg ψ => rbFormulaMaxConst ψ
  | .conj ψ₁ ψ₂ => max (rbFormulaMaxConst ψ₁) (rbFormulaMaxConst ψ₂)
  | .disj ψ₁ ψ₂ => max (rbFormulaMaxConst ψ₁) (rbFormulaMaxConst ψ₂)

/-- Number of atomic propositions appearing in a proposition. -/
def rbPropAtomCount {n d m : Nat} : RBProp n d m → Nat
  | .tt => 0
  | .ff => 0
  | .atom _ => 1
  | .neg φ => rbPropAtomCount φ
  | .conj φ₁ φ₂ => rbPropAtomCount φ₁ + rbPropAtomCount φ₂
  | .disj φ₁ φ₂ => rbPropAtomCount φ₁ + rbPropAtomCount φ₂

/-- Number of atomic propositions appearing in a presence constraint `ψ`. -/
def rbFormulaAtomCount {n d m : Nat} : RBFormula n d m → Nat
  | .tt => 0
  | .ff => 0
  | .apc (.closed φ) => rbPropAtomCount φ
  | .apc (.existsK φ) => rbPropAtomCount φ
  | .apc (.forallK φ) => rbPropAtomCount φ
  | .neg ψ => rbFormulaAtomCount ψ
  | .conj ψ₁ ψ₂ => rbFormulaAtomCount ψ₁ + rbFormulaAtomCount ψ₂
  | .disj ψ₁ ψ₂ => rbFormulaAtomCount ψ₁ + rbFormulaAtomCount ψ₂

/-- Syntactic unary size `|ψ|` of a round-based presence constraint (counting unary constants). -/
def rbFormulaSize {n d m : Nat} : RBFormula n d m → Nat
  | .tt => 1
  | .ff => 1
  | .apc a => 1 + rbAPCMaxConst a + match a with
      | .closed φ => rbPropAtomCount φ | .existsK φ => rbPropAtomCount φ | .forallK φ => rbPropAtomCount φ
  | .neg ψ => 1 + rbFormulaSize ψ
  | .conj ψ₁ ψ₂ => 1 + rbFormulaSize ψ₁ + rbFormulaSize ψ₂
  | .disj ψ₁ ψ₂ => 1 + rbFormulaSize ψ₁ + rbFormulaSize ψ₂

/-- Exact bit-budget of one `Algorithm 1` memory state `(relFootprint τ_k, E_k, relC C_k)`. -/
def alg1StateBits (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData) : Nat :=
  let v' := effVis P
  let maxSteps := (v' + 2) * (P.numStates * (2 * P.v + 5) + P.dim)
  footprintBitsMoveList P (v' + 1) maxSteps + maxSteps +
    rbFormulaSize ψ + 2 * (rbFormulaMaxConst ψ + 1) * rbFormulaAtomCount ψ

/-- **Repaired Lemma B.12 (Exact Polynomial Bit-Bounds for Normal-Form Footprints).**
Both the move-list + initial-config encoding and the configuration-sequence encoding of every
normal-form `[k - v', k]` footprint (`v' = max P.v 1`) obey the exact repaired polynomial bounds. -/
theorem rb_lemma_B12_repaired {P : RBProtocol}
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ)
    (hcnt : ∀ r, rbRoundStepCount ρ r ≤ P.numStates * (2 * P.v + 5) + P.dim) (k : Nat) :
    let v' := effVis P
    let maxSteps := (v' + 2) * (P.numStates * (2 * P.v + 5) + P.dim)
    let τ := execFootprint P ((k : Int) - v') (k : Int) hv
    τ.steps.length ≤ maxSteps ∧
    footprintBitsMoveList P (v' + 1) τ.steps.length ≤ footprintBitsMoveList P (v' + 1) maxSteps ∧
    footprintBitsCfgList P (v' + 1) τ.steps.length ≤ footprintBitsCfgList P (v' + 1) maxSteps := by
  intro v' maxSteps τ
  have hlen : τ.steps.length ≤ maxSteps := by
    have hb := projectSteps_length_le (lo := (k : Int) - v') (hi := (k : Int)) hv hcnt (by omega)
    have hsub : ((k : Int) - ((k : Int) - v')).toNat = v' := by omega
    simpa [τ, execFootprint, hsub, maxSteps] using hb
  refine ⟨hlen, ?_, ?_⟩
  · unfold footprintBitsMoveList
    have := Nat.mul_le_mul_right (moveBits P (v' + 1)) hlen; omega
  · unfold footprintBitsCfgList
    have h1 := Nat.mul_le_mul_right (localCfgBits P (v' + 1)) (Nat.add_le_add_right hlen 1)
    have h2 := Nat.mul_le_mul_right (moveBits P (v' + 1)) hlen
    omega

/-- Published `Lemma B.12` space expression `|Q|^2 (v+1)^2 + |Q| (v+1)^2 log(dim * |D|)`. -/
def paperLemmaB12Bound (Q D dim v : Nat) : Nat :=
  Q * Q * (v + 1) * (v + 1) + Q * (v + 1) * (v + 1) * natBitLen (dim * D)

/-- Parametric `|Q| = 2, |D| = 2` protocol with visibility `v` and register dimension `dim`. -/
def rbSpaceRefuteProto (v dim : Nat) : RBProtocol where
  numStates := 2
  dim := dim
  numData := 2
  v := v
  d0 := ⟨0, by omega⟩
  initState := fun q => decide (q.val = 0)
  trans := []

/-- **Refutation of the Published `Lemma B.12` Space Bound.**
Demonstrates both omitted factors in `O(|Q|^2(v+1)^2 + |Q|(v+1)^2 log(dim |D|))`:
1. Fixing `|Q| = 2, |D| = 2, v = 1` and growing `dim`, linear `dim` dominates `log(dim)`, so even
   a single 0-step local configuration exceeds `C * paperLemmaB12Bound` for every constant `C`.
2. Fixing `|Q| = 2, |D| = 2, dim = 1` and growing `v`, the explicit configuration-sequence
   footprint size grows as `Θ(v^4)` (or `Θ(v^3)` even per `|Q|(2v+5)` steps) and exceeds
   `C * paperLemmaB12Bound` (`Θ(v^2)`) for every constant `C`. -/
theorem lemmaB12_paper_bound_refutation :
    (∀ C : Nat, ∃ dim : Nat,
      let P := rbSpaceRefuteProto 1 dim
      C * paperLemmaB12Bound P.numStates P.numData P.dim P.v <
        footprintBitsMoveList P (P.v + 1) 0 ∧
      C * paperLemmaB12Bound P.numStates P.numData P.dim P.v <
        footprintBitsCfgList P (P.v + 1) 0) ∧
    (∀ C : Nat, ∃ v : Nat,
      let P := rbSpaceRefuteProto v 1
      C * paperLemmaB12Bound P.numStates P.numData P.dim P.v <
        footprintBitsCfgList P (P.v + 1) ((P.v + 1) * (P.numStates * (2 * P.v + 5) + P.dim))) := by
  constructor
  · intro C
    let k := max 5 (16 * C + 25)
    refine ⟨2 ^ k, ?_⟩
    intro P
    have hP : P.numStates = 2 ∧ P.numData = 2 ∧ P.dim = 2 ^ k ∧ P.v = 1 := ⟨rfl, rfl, rfl, rfl⟩
    have hbit : natBitLen (2 ^ k * 2) = k + 2 := by
      have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [hmul, natBitLen_two_pow]
    have hpb : paperLemmaB12Bound P.numStates P.numData P.dim P.v = 16 + 8 * (k + 2) := by
      simp only [paperLemmaB12Bound, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hbit]
    have hnb2 : natBitLen 2 = 2 := by simpa using natBitLen_two_pow 1
    have hloc : localCfgBits P (P.v + 1) = 4 + 4 * 2 ^ k := by
      simp only [localCfgBits, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hnb2]; omega
    have hsq : k * k < 2 ^ k := pow2_gt_sq_of_ge5 k (by omega)
    have hlin : C * (16 + 8 * (k + 2)) < k * k := by
      have hk1 : 16 * C + 25 ≤ k := by omega
      have hmul1 : (16 * C + 25) * k ≤ k * k := Nat.mul_le_mul_right k hk1
      have h16 : C * (16 + 8 * (k + 2)) = 32 * C + 8 * C * k := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm C 8]; omega
      have h32 : 32 * C ≤ 8 * C * k := by
        have h1 : 8 * C * 4 ≤ 8 * C * k := Nat.mul_le_mul_left (8 * C) (by omega)
        have h2 : 8 * C * 4 = 32 * C := by rw [Nat.mul_comm (8 * C) 4, ← Nat.mul_assoc]
        omega
      have h16k : 16 * C * k = 8 * C * k + 8 * C * k := by
        rw [← Nat.add_mul]; congr 1; omega
      have h25k : 25 * k ≥ 1 := by omega
      have hexp : (16 * C + 25) * k = 16 * C * k + 25 * k := Nat.add_mul (16 * C) 25 k
      omega
    have hgt : C * paperLemmaB12Bound P.numStates P.numData P.dim P.v < localCfgBits P (P.v + 1) := by
      rw [hpb, hloc]; omega
    exact ⟨by simpa [footprintBitsMoveList] using hgt, by simpa [footprintBitsCfgList] using hgt⟩
  · intro C
    let v := 2 * C + 2
    refine ⟨v, ?_⟩
    intro P
    have hP : P.numStates = 2 ∧ P.numData = 2 ∧ P.dim = 1 ∧ P.v = v := ⟨rfl, rfl, rfl, rfl⟩
    have hnb2 : natBitLen 2 = 2 := by simpa using natBitLen_two_pow 1
    have hpb : paperLemmaB12Bound P.numStates P.numData P.dim P.v = 8 * ((v + 1) * (v + 1)) := by
      have h1 : 2 * 2 * (v + 1) * (v + 1) = 4 * ((v + 1) * (v + 1)) := by
        rw [Nat.mul_assoc 4]
      have h2 : 2 * (v + 1) * (v + 1) * 2 = 4 * ((v + 1) * (v + 1)) := by
        rw [Nat.mul_comm _ 2, ← Nat.mul_assoc, ← Nat.mul_assoc]; rw [Nat.mul_assoc 4]
      simp only [paperLemmaB12Bound, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, Nat.one_mul, hnb2, h1, h2]
      omega
    have hloc : localCfgBits P (P.v + 1) = 4 * (v + 1) := by
      simp only [localCfgBits, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, Nat.one_mul, hnb2]
      rw [Nat.mul_comm]
    have hsteps : (P.v + 1) * (P.numStates * (2 * P.v + 5) + P.dim) = (v + 1) * (4 * v + 11) := by
      simp only [hP.1, hP.2.2.1, hP.2.2.2]; congr 1; omega
    have hcfgGe : (v + 1) * (v + 1) * (4 * (4 * v + 11)) ≤
        footprintBitsCfgList P (P.v + 1) ((P.v + 1) * (P.numStates * (2 * P.v + 5) + P.dim)) := by
      unfold footprintBitsCfgList; rw [hloc, hsteps]
      have h1 : ((v + 1) * (4 * v + 11)) * (4 * (v + 1)) = (v + 1) * (v + 1) * (4 * (4 * v + 11)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (4 * v + 11) (4 * (v + 1)), ← Nat.mul_assoc,
            Nat.mul_comm 4 (v + 1), ← Nat.mul_assoc, Nat.mul_assoc ((v + 1) * (v + 1))]
      have h2 : ((v + 1) * (4 * v + 11)) * (4 * (v + 1)) ≤
          ((v + 1) * (4 * v + 11) + 1) * (4 * (v + 1)) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    have hsqPos : 0 < (v + 1) * (v + 1) := Nat.mul_pos (Nat.succ_pos v) (Nat.succ_pos v)
    have hcoef : 8 * C < 4 * (4 * v + 11) := by dsimp [v]; omega
    have hmulLt : (v + 1) * (v + 1) * (8 * C) < (v + 1) * (v + 1) * (4 * (4 * v + 11)) :=
      Nat.mul_lt_mul_of_pos_left hcoef hsqPos
    have hcomm : C * (8 * ((v + 1) * (v + 1))) = (v + 1) * (v + 1) * (8 * C) := by
      rw [Nat.mul_comm ((v + 1) * (v + 1)), ← Nat.mul_assoc, Nat.mul_comm C 8, Nat.mul_assoc]
    rw [hpb, hcomm]; omega

/-- **Repaired Proposition 23 (Polynomial Space Upper Bound on `alg1StateBits`).**
`alg1StateBits P ψ` is bounded by an explicit polynomial in `P.size` and `rbFormulaSize ψ`. -/
theorem rb_proposition_23_poly_space (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData) :
    let S := P.size + 2
    let F := rbFormulaSize ψ + rbFormulaMaxConst ψ + rbFormulaAtomCount ψ + 1
    alg1StateBits P ψ ≤ 140 * (S * S * S * S) + 3 * (F * F) := by
  intro S F
  have hQ : P.numStates ≤ S := by dsimp [S, RBProtocol.size]; omega
  have hD : P.numData ≤ S := by dsimp [S, RBProtocol.size]; omega
  have hdim : P.dim ≤ S := by dsimp [S, RBProtocol.size]; omega
  have hv : P.v ≤ S := by dsimp [S, RBProtocol.size]; omega
  have hv' : effVis P + 2 ≤ S + 1 := by dsimp [effVis, S, RBProtocol.size]; omega
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hSS : S ≤ S * S := Nat.le_mul_of_pos_right S (by omega)
  have hS3 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right (S * S) (by omega)
  have hS4 : S * S * S ≤ S * S * S * S := Nat.le_mul_of_pos_right (S * S * S) (by omega)
  have hnd : natBitLen P.numData ≤ S := by
    have := natBitLen_le_succ P.numData; dsimp [S, RBProtocol.size] at *; omega
  have hnq : natBitLen P.numStates ≤ S := by
    have := natBitLen_le_succ P.numStates; dsimp [S, RBProtocol.size] at *; omega
  have hndim : natBitLen P.dim ≤ S := by
    have := natBitLen_le_succ P.dim; dsimp [S, RBProtocol.size] at *; omega
  have hnv : natBitLen (P.v + 1) ≤ S := by
    have := natBitLen_le_succ (P.v + 1); dsimp [S, RBProtocol.size] at *; omega
  have hnw : natBitLen ((effVis P + 1) + 1) ≤ S + 2 := by
    have := natBitLen_le_succ ((effVis P + 1) + 1); dsimp [effVis, S, RBProtocol.size] at *; omega
  have hmul4 : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
    rw [Nat.mul_assoc, Nat.mul_comm b (c * d), Nat.mul_assoc, Nat.mul_comm d b,
        ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hloc : localCfgBits P (effVis P + 1) ≤ 4 * (S * S * S) := by
    unfold localCfgBits
    have h1 : P.dim * natBitLen P.numData ≤ S * S := Nat.mul_le_mul hdim hnd
    have h2 : P.numStates + P.dim * natBitLen P.numData ≤ 2 * (S * S) := by omega
    have h3 : effVis P + 1 ≤ 2 * S := by omega
    have h4 := Nat.mul_le_mul h3 h2
    have h5 : (2 * S) * (2 * (S * S)) = 4 * (S * S * S) := by
      rw [hmul4, Nat.mul_comm S (S * S)]
    omega
  have hmb : moveBits P (effVis P + 1) ≤ 9 * S := by unfold moveBits; omega
  have hms : (effVis P + 2) * (P.numStates * (2 * P.v + 5) + P.dim) ≤ 12 * (S * S * S) := by
    have h2v5 : 2 * P.v + 5 ≤ 5 * S := by omega
    have h1 : P.numStates * (2 * P.v + 5) ≤ S * (5 * S) := Nat.mul_le_mul hQ h2v5
    have h1' : S * (5 * S) = 5 * (S * S) := by rw [← Nat.mul_assoc, Nat.mul_comm S 5, Nat.mul_assoc]
    have h2 : P.numStates * (2 * P.v + 5) + P.dim ≤ 6 * (S * S) := by omega
    have h3 : effVis P + 2 ≤ 2 * S := by omega
    have h4 := Nat.mul_le_mul h3 h2
    have h5 : (2 * S) * (6 * (S * S)) = 12 * (S * S * S) := by
      rw [hmul4, Nat.mul_comm S (S * S)]
    omega
  have hprod : (effVis P + 2) * (P.numStates * (2 * P.v + 5) + P.dim) * moveBits P (effVis P + 1) ≤
      108 * (S * S * S * S) := by
    have h1 := Nat.mul_le_mul hms hmb
    have h2 : (12 * (S * S * S)) * (9 * S) = 108 * (S * S * S * S) := by
      rw [hmul4]
    omega
  have hF1 : 1 ≤ F := by dsimp [F]; omega
  have hFF : F ≤ F * F := Nat.le_mul_of_pos_right F hF1
  have hC : (rbFormulaMaxConst ψ + 1) * rbFormulaAtomCount ψ ≤ F * F :=
    Nat.mul_le_mul (by dsimp [F]; omega) (by dsimp [F]; omega)
  have hsz : rbFormulaSize ψ ≤ F := by dsimp [F]; omega
  unfold alg1StateBits footprintBitsMoveList
  dsimp only
  rw [Nat.mul_assoc 2]
  omega

/-- All bitvectors of exact length `B` (`2 ^ B` distinct lists). -/
def allBitVecs : Nat → List (List Bool)
  | 0 => [[]]
  | B + 1 => (allBitVecs B).map (false :: ·) ++ (allBitVecs B).map (true :: ·)

/-- `allBitVecs B` has length `2 ^ B`. -/
theorem length_allBitVecs (B : Nat) : (allBitVecs B).length = 2 ^ B := by
  induction B with
  | zero => rfl
  | succ B ih => simp [allBitVecs, ih, Nat.pow_succ]; omega

/-- Every bitvector of length `B` belongs to `allBitVecs B`. -/
theorem mem_allBitVecs {B : Nat} {l : List Bool} (hl : l.length = B) : l ∈ allBitVecs B := by
  induction B generalizing l with
  | zero => cases l with | nil => exact List.mem_cons_self | cons _ _ => simp at hl
  | succ B ih =>
    cases l with
    | nil => simp at hl
    | cons b bs =>
      have hbs : bs ∈ allBitVecs B := ih (by simpa using hl)
      cases b with
      | false => exact List.mem_append_left _ (List.mem_map.2 ⟨bs, hbs, rfl⟩)
      | true => exact List.mem_append_right _ (List.mem_map.2 ⟨bs, hbs, rfl⟩)

/-- **Bitvector Pigeonhole Principle (`Proposition 23` stopping criterion).**
Any sequence of `2 ^ B + 1` bitvectors of length `B` contains a repeated state (`i < j`). -/
theorem pigeonhole_bitVec {B : Nat} (f : Fin (2 ^ B + 1) → List Bool)
    (hlen : ∀ i, (f i).length = B) :
    ∃ i j : Fin (2 ^ B + 1), i.val < j.val ∧ f i = f j := by
  have hnotNodup : ¬ ((List.finRange (2 ^ B + 1)).map f).Nodup := by
    intro hnd
    have hle := nodup_length_le_of_subset hnd (S := allBitVecs B) (fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; exact mem_allBitVecs (hlen i))
    rw [List.length_map, List.length_finRange, length_allBitVecs] at hle
    omega
  have hex : ∀ (l : List (Fin (2 ^ B + 1))), l.Nodup →
      ¬ (l.map f).Nodup → ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ f i = f j := by
    intro l
    induction l with
    | nil => intro _ h; exact False.elim (h List.nodup_nil)
    | cons x xs ih =>
      intro hnd hmap
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons] at hmap
      by_cases hmem : f x ∈ xs.map f
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 hmem
        have hne : x ≠ y := fun h => hnd.1 (h ▸ hy)
        exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ hy, hne, hfy.symm⟩
      · have hndxs : ¬ (xs.map f).Nodup := fun h => hmap ⟨hmem, h⟩
        obtain ⟨i, hi, j, hj, hne, heq⟩ := ih hnd.2 hndxs
        exact ⟨i, List.mem_cons_of_mem _ hi, j, List.mem_cons_of_mem _ hj, hne, heq⟩
  obtain ⟨i, _, j, _, hne, heq⟩ := hex (List.finRange (2 ^ B + 1)) (List.nodup_finRange _) hnotNodup
  by_cases hlt : i.val < j.val
  · exact ⟨i, j, hlt, heq⟩
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact ⟨j, i, hgt, heq.symm⟩

/-- **Finite-State Pigeonhole Stopping Bound (`Proposition 23` termination).**
In any transition relation `Step` over a state space encoded injectively into `B`-bit vectors
after a prefix of length `k₀`, any path of length `K` from `s₀` to an accepting state can be
shortened to length at most `k₀ + 2 ^ B`. -/
theorem finiteState_pigeonhole_stopping {State : Type} (Step : State → State → Prop)
    (Accept : State → Prop) (B k₀ : Nat) (enc : State → List Bool)
    (hlen : ∀ s, (enc s).length = B)
    (hinj : ∀ s₁ s₂, enc s₁ = enc s₂ → s₁ = s₂)
    (s₀ : State)
    (hreach : ∃ (K : Nat) (run : (k : Nat) → k ≤ K → State),
      run 0 (Nat.zero_le K) = s₀ ∧
      (∀ k (hk : k < K), Step (run k (by omega)) (run (k + 1) (by omega))) ∧
      Accept (run K (Nat.le_refl K))) :
    ∃ (K : Nat) (run : (k : Nat) → k ≤ K → State),
      K ≤ k₀ + 2 ^ B ∧
      run 0 (Nat.zero_le K) = s₀ ∧
      (∀ k (hk : k < K), Step (run k (by omega)) (run (k + 1) (by omega))) ∧
      Accept (run K (Nat.le_refl K)) := by
  obtain ⟨K, run, h0, hstep, hacc⟩ := hreach
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases hle : K ≤ k₀ + 2 ^ B
    · exact ⟨K, run, hle, h0, hstep, hacc⟩
    · let f : Fin (2 ^ B + 1) → List Bool := fun i => enc (run (k₀ + i.val) (by omega))
      obtain ⟨i, j, hij, hfEq⟩ := pigeonhole_bitVec f (fun i => hlen _)
      have hstEq : run (k₀ + i.val) (by omega) = run (k₀ + j.val) (by omega) := hinj _ _ hfEq
      let Δ := j.val - i.val
      have hΔpos : 0 < Δ := by omega
      let K' := K - Δ
      have hK'lt : K' < K := by omega
      let run' : (k : Nat) → k ≤ K' → State := fun k hk =>
        if h : k ≤ k₀ + i.val then run k (by omega) else run (k + Δ) (by omega)
      refine ih K' hK'lt run' ?_ ?_ ?_
      · dsimp [run']; exact h0
      · intro k hk
        dsimp [run']
        by_cases h1 : k < k₀ + i.val
        · have hle1 : k ≤ k₀ + i.val := by omega
          have hle2 : k + 1 ≤ k₀ + i.val := by omega
          simp only [hle1, hle2, ↓reduceDIte]
          exact hstep k (by omega)
        · by_cases hEq : k = k₀ + i.val
          · have hle1 : k ≤ k₀ + i.val := by omega
            have hgt2 : ¬ (k + 1 ≤ k₀ + i.val) := by omega
            simp only [hle1, hgt2, ↓reduceDIte]
            have hst1 : run k (by omega) = run (k₀ + j.val) (by omega) := by
              have : run k (by omega) = run (k₀ + i.val) (by omega) := by congr 1
              exact this.trans hstEq
            rw [hst1]
            have hs := hstep (k₀ + j.val) (by omega)
            have hst2 : run (k + 1 + Δ) (by omega) = run (k₀ + j.val + 1) (by omega) := by
              congr 1; omega
            rw [hst2]; exact hs
          · have hgt1 : ¬ (k ≤ k₀ + i.val) := by omega
            have hgt2 : ¬ (k + 1 ≤ k₀ + i.val) := by omega
            simp only [hgt1, hgt2, ↓reduceDIte]
            have hs := hstep (k + Δ) (by omega)
            have hst2 : run (k + 1 + Δ) (by omega) = run (k + Δ + 1) (by omega) := by
              congr 1; omega
            rw [hst2]; exact hs
      · dsimp [run']
        have hgt : ¬ (K' ≤ k₀ + i.val) := by omega
        simp only [hgt, ↓reduceDIte]
        have hstK : run (K' + Δ) (by omega) = run K (Nat.le_refl K) := by congr 1; omega
        rw [hstK]; exact hacc

end SpaceAndPigeonhole

end PNP.Waldburger23RoundBasedFootprintCore
