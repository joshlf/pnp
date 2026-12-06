/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Krivine07MachineStateCore

set_option autoImplicit false

/-!
# Krivine (2007) Head Reduction, Overhead Termination, and Lockstep Simulation

This module establishes the readback commutation laws, strict administrative overhead termination,
and exact bidirectional lockstep simulation between the Krivine Abstract Machine (`KAM`) and
weak-head call-by-name `λ`-calculus reduction, formalizing the core operational correspondence of
Jean-Louis Krivine, *"A call-by-name lambda-calculus machine"*, *Higher-Order and Symbolic
Computation* **20**(3):199–207 (2007), `doi:10.1007/s10990-007-9018-9`.

## Contents

1. **Exact Readback Commutation Lemmas (`readback_push`, `readback_access`, `readback_grab`):**
   - `Push` and `Access` leave `readbackState` strictly invariant (`0` `β`-steps).
   - `Grab` on any well-scoped configuration induces **exactly one** weak-head `CBNStep` on
     `readbackState`, via `subst0_substEnv` and `cbnStep_applyStack`.
2. **Overhead vs. Principal Transition Decomposition & Strict Measure (`stateOverhead`):**
   - Partitions `KAMStep` disjointly into administrative overhead steps `KAMOverheadStep`
     (`push`, `access`) and principal `β`-steps `KAMGrabStep` (`grab`).
   - Defines the mutually structural weight `closureWeight` / `envWeight` and configuration
     measure `stateOverhead st := st.term.size + envWeight st.env`, proving that every
     `KAMOverheadStep` strictly decreases `stateOverhead` (`kamOverheadStep_measure_lt`).
3. **Overhead Termination & Head Normalization (`kam_no_infinite_overhead`, `kam_overhead_normalize`):**
   - Proves that every sequence of `k` administrative steps satisfies `k ≤ stateOverhead st`,
     ruling out infinite `Push`/`Access` loops without a `Grab` transition.
   - Proves that every well-scoped `KAM` configuration reaches a `λ`-headed configuration
     `(λ. b, e', s')` in at most `stateOverhead st` overhead steps with identical readback.
4. **Exact Grab-Counted Bidirectional Lockstep Simulation (`KAM ↔ CBN`):**
   - Defines `KAMStepGrabs g st₁ st₂` counting principal `Grab` transitions alongside arbitrary
     overhead steps.
   - Proves forward lockstep (`kamStepGrabs_implies_cbnStepN`: `g` `Grab` steps induce exactly `g`
     weak-head `CBNStep`s on readback) and backward lockstep (`cbnStep_simulated_by_kam`,
     `cbnStepN_simulated_by_kamGrabs`, `cbn_whnf_simulated_by_kam_final`: every weak-head
     `CBNStep` is simulated by `≤ stateOverhead st` overhead steps followed by `1` `Grab` step).

## Prior Art Credit

The overhead/principal decomposition and lockstep simulation of Krivine's machine follow Krivine
(1985/2007, `doi:10.1007/s10990-007-9018-9`), Curien (1991), Biernacka & Danvy (2007), and
Accattoli, Barenbaum, & Mazza (2014). Related machine-to-calculus simulations have been
mechanized in Coq, Agda, Isabelle/HOL, and Lean in prior proof-assistant work.
-/

namespace PNP.Krivine07HeadReductionAndCBNCores

open PNP.Krivine07MachineStateCore

/-! ## Section 1: Exact Readback Commutation Lemmas -/

/-- **Push Readback Invariance (`readback_push`):**
Pushing an argument closure onto the stack leaves `readbackState` definitionally unchanged. -/
theorem readback_push (f a : KTerm) (e : Env) (s : Stack) :
    readbackState ⟨f, e, .mk a e :: s⟩ = readbackState ⟨.app f a, e, s⟩ :=
  rfl

/-- **Access Readback Invariance (`readback_access`):**
Dereferencing a variable `var n` in environment `e` leaves `readbackState` strictly invariant. -/
theorem readback_access {n : Nat} {e : Env} {t' : KTerm} {e' : Env} (s : Stack)
    (hget : e[n]? = some (.mk t' e')) :
    readbackState ⟨t', e', s⟩ = readbackState ⟨.var n, e, s⟩ := by
  have hrb : readbackClosure (.mk (.var n) e) = readbackClosure (.mk t' e') := by
    change substEnv 0 (readbackEnv e) (.var n) = readbackClosure (.mk t' e')
    simp only [substEnv, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [readbackEnv_getElem?, hget]
    simp only [Option.map_some, shift_zero]
  simp only [readbackState, hrb]

/-- **Grab Readback Commutation (`readback_grab`):**
Whenever `e` is well-scoped, a `Grab` transition `(λ. b, e, c :: s) → (b, c :: e, s)` induces
**exactly one** weak-head `β`-reduction `CBNStep` on `readbackState`. -/
theorem readback_grab {b : KTerm} {e : Env} {c : Closure} {s : Stack}
    (he : EnvWellScoped e) :
    CBNStep (readbackState ⟨.lam b, e, c :: s⟩) (readbackState ⟨b, c :: e, s⟩) := by
  have hbeta :
      CBNStep
        (.app (.lam (substEnv 1 (readbackEnv e) b)) (readbackClosure c))
        (subst0 (readbackClosure c) (substEnv 1 (readbackEnv e) b)) :=
    .beta (substEnv 1 (readbackEnv e) b) (readbackClosure c)
  have hsubst :
      subst0 (readbackClosure c) (substEnv 1 (readbackEnv e) b) =
        substEnv 0 (readbackClosure c :: readbackEnv e) b :=
    subst0_substEnv (readbackEnv_closed e he) b
  rw [hsubst] at hbeta
  exact cbnStep_applyStack s hbeta

/-- **Single-Step Readback Dichotomy (`kamStep_readback_dichotomy`):**
Every `KAM` transition from a well-scoped configuration either preserves `readbackState` identically
(`Push`/`Access`) or performs one weak-head `CBNStep` (`Grab`). -/
theorem kamStep_readback_dichotomy {st st' : KAMState}
    (hw : st.WellScoped) (hstep : KAMStep st st') :
    readbackState st' = readbackState st ∨ CBNStep (readbackState st) (readbackState st') := by
  cases hstep with
  | push f a e s =>
      exact Or.inl (readback_push f a e s)
  | access s hget =>
      exact Or.inl (readback_access s hget)
  | grab b e c s =>
      exact Or.inr (readback_grab hw.2.1)

/-! ## Section 2: Administrative Overhead vs. Principal Grab Steps and Strict Measure -/

/-- Administrative (overhead) `KAM` transitions that manipulate environments/stacks without
performing a `β`-contraction: `Push` and `Access`. -/
inductive KAMOverheadStep : KAMState → KAMState → Prop where
  -- Overhead `Push` transition.
  | push (f a : KTerm) (e : Env) (s : Stack) :
      KAMOverheadStep ⟨.app f a, e, s⟩ ⟨f, e, .mk a e :: s⟩
  -- Overhead `Access` transition.
  | access {n : Nat} {e : Env} {t' : KTerm} {e' : Env} (s : Stack) :
      e[n]? = some (.mk t' e') →
      KAMOverheadStep ⟨.var n, e, s⟩ ⟨t', e', s⟩

/-- Principal (beta-contracting) `KAM` transition: `Grab`. -/
inductive KAMGrabStep : KAMState → KAMState → Prop where
  -- Principal `Grab` transition binding the top stack closure into the environment.
  | grab (b : KTerm) (e : Env) (c : Closure) (s : Stack) :
      KAMGrabStep ⟨.lam b, e, c :: s⟩ ⟨b, c :: e, s⟩

/-- Every `KAMOverheadStep` is a `KAMStep`. -/
theorem KAMOverheadStep.toKAMStep {st st' : KAMState} (h : KAMOverheadStep st st') :
    KAMStep st st' := by
  cases h with
  | push f a e s => exact .push f a e s
  | access s hget => exact .access s hget

/-- Every `KAMGrabStep` is a `KAMStep`. -/
theorem KAMGrabStep.toKAMStep {st st' : KAMState} (h : KAMGrabStep st st') :
    KAMStep st st' := by
  cases h with
  | grab b e c s => exact .grab b e c s

/-- Exact partition of `KAMStep` into overhead steps (`Push`/`Access`) and principal `Grab` steps. -/
theorem kamStep_iff_overhead_or_grab {st st' : KAMState} :
    KAMStep st st' ↔ KAMOverheadStep st st' ∨ KAMGrabStep st st' := by
  constructor
  · intro h
    cases h with
    | push f a e s => exact Or.inl (.push f a e s)
    | access s hget => exact Or.inl (.access s hget)
    | grab b e c s => exact Or.inr (.grab b e c s)
  · intro h
    cases h with
    | inl ho => exact ho.toKAMStep
    | inr hg => exact hg.toKAMStep

/-- Overhead steps and `Grab` steps have disjoint source configurations. -/
theorem kamOverheadStep_disjoint_grab {st st₁ st₂ : KAMState}
    (ho : KAMOverheadStep st st₁) (hg : KAMGrabStep st st₂) : False := by
  cases ho <;> cases hg

/-- Every `KAMOverheadStep` preserves `readbackState` identically. -/
theorem kamOverheadStep_readback {st st' : KAMState} (ho : KAMOverheadStep st st') :
    readbackState st' = readbackState st := by
  cases ho with
  | push f a e s => exact readback_push f a e s
  | access s hget => exact readback_access s hget

/-- Every `KAMGrabStep` from a well-scoped state induces one `CBNStep` on `readbackState`. -/
theorem kamGrabStep_readback {st st' : KAMState}
    (hw : st.WellScoped) (hg : KAMGrabStep st st') :
    CBNStep (readbackState st) (readbackState st') := by
  cases hg with
  | grab b e c s => exact readback_grab hw.2.1

mutual
  /-- Structural overhead weight of a thunk closure `⟨t, e⟩`. -/
  def closureWeight : Closure → Nat
    | .mk t e => t.size + envWeight e

  /-- Combined overhead weight of an environment `e`. -/
  def envWeight : Env → Nat
    | [] => 0
    | c :: cs => 1 + closureWeight c + envWeight cs
end

/-- Administrative overhead termination measure of a `KAM` configuration `(t, e, s)`:
strictly decreases on every `Push` and every `Access` transition. -/
def stateOverhead (st : KAMState) : Nat :=
  st.term.size + envWeight st.env

/-- Every `KAM` configuration has strictly positive overhead measure. -/
theorem stateOverhead_pos (st : KAMState) : 0 < stateOverhead st := by
  have h := st.term.size_pos
  simp only [stateOverhead]
  omega

/-- Every closure in an environment has overhead weight strictly smaller than `envWeight e`. -/
theorem closureWeight_lt_envWeight_of_mem {c : Closure} {e : Env} (hmem : c ∈ e) :
    closureWeight c < envWeight e := by
  induction e with
  | nil =>
      cases hmem
  | cons hd tl ih =>
      simp only [envWeight]
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
          subst heq
          omega
      | inr htl =>
          have hlt := ih htl
          omega

/-- Any closure looked up via `e[n]? = some c` has weight strictly smaller than `envWeight e`. -/
theorem closureWeight_lt_envWeight_of_getElem? {e : Env} {n : Nat} {c : Closure}
    (hget : e[n]? = some c) : closureWeight c < envWeight e :=
  closureWeight_lt_envWeight_of_mem (List.mem_of_getElem? hget)

/-- **Strict Overhead Measure Decrease (`kamOverheadStep_measure_lt`):**
Every administrative `Push` or `Access` step strictly decreases `stateOverhead`. -/
theorem kamOverheadStep_measure_lt {st st' : KAMState} (ho : KAMOverheadStep st st') :
    stateOverhead st' < stateOverhead st := by
  cases ho with
  | push f a e s =>
      have ha := a.size_pos
      simp only [stateOverhead, KTerm.size]
      omega
  | access s hget =>
      have hlt : closureWeight (.mk _ _) < envWeight _ :=
        closureWeight_lt_envWeight_of_getElem? hget
      simp only [stateOverhead, KTerm.size, closureWeight] at hlt ⊢
      omega

/-- Exact `k`-step administrative overhead reduction `KAMOverheadN`. -/
inductive KAMOverheadN : Nat → KAMState → KAMState → Prop where
  -- Zero overhead transitions.
  | zero (st : KAMState) : KAMOverheadN 0 st st
  -- One overhead transition followed by `k` more overhead transitions.
  | succ {k : Nat} {st₁ st₂ st₃ : KAMState} :
      KAMOverheadStep st₁ st₂ → KAMOverheadN k st₂ st₃ → KAMOverheadN (k + 1) st₁ st₃

/-- Reflexive-transitive closure `KAMOverheadStar` of administrative overhead steps. -/
inductive KAMOverheadStar : KAMState → KAMState → Prop where
  -- Zero overhead transitions.
  | refl (st : KAMState) : KAMOverheadStar st st
  -- Prepend one overhead transition.
  | head {st₁ st₂ st₃ : KAMState} :
      KAMOverheadStep st₁ st₂ → KAMOverheadStar st₂ st₃ → KAMOverheadStar st₁ st₃

/-- Every `KAMOverheadN k` derivation embeds into `KAMStepN k`. -/
theorem KAMOverheadN.toKAMStepN {k : Nat} {st₁ st₂ : KAMState}
    (h : KAMOverheadN k st₁ st₂) : KAMStepN k st₁ st₂ := by
  induction h with
  | zero st => exact .zero st
  | succ ho _ ih => exact .succ ho.toKAMStep ih

/-- Every `KAMOverheadN k` derivation embeds into `KAMOverheadStar`. -/
theorem KAMOverheadN.toOverheadStar {k : Nat} {st₁ st₂ : KAMState}
    (h : KAMOverheadN k st₁ st₂) : KAMOverheadStar st₁ st₂ := by
  induction h with
  | zero st => exact .refl st
  | succ ho _ ih => exact .head ho ih

/-- Every `KAMOverheadStar` derivation embeds into `KAMStepStar`. -/
theorem KAMOverheadStar.toKAMStepStar {st₁ st₂ : KAMState}
    (h : KAMOverheadStar st₁ st₂) : KAMStepStar st₁ st₂ := by
  induction h with
  | refl st => exact .refl st
  | head ho _ ih => exact .head ho.toKAMStep ih

/-- Multi-step overhead sequences preserve `readbackState` identically. -/
theorem KAMOverheadN.readback {k : Nat} {st₁ st₂ : KAMState}
    (h : KAMOverheadN k st₁ st₂) : readbackState st₂ = readbackState st₁ := by
  induction h with
  | zero _ => rfl
  | succ ho _ ih =>
      rw [ih, kamOverheadStep_readback ho]

/-- Multi-step overhead sequences preserve `KAMState.WellScoped`. -/
theorem KAMOverheadN.wellScoped {k : Nat} {st₁ st₂ : KAMState}
    (hw : st₁.WellScoped) (h : KAMOverheadN k st₁ st₂) : st₂.WellScoped :=
  kamStepStar_wellScoped hw h.toOverheadStar.toKAMStepStar

/-! ## Section 3: Overhead Termination and Canonical Head Normalization -/

/-- **Explicit Overhead Step Bound (`kamOverheadN_le_measure`):**
Any `k`-step administrative overhead sequence from `st₁` to `st₂` satisfies
`k + stateOverhead st₂ ≤ stateOverhead st₁`. -/
theorem kamOverheadN_le_measure {k : Nat} {st₁ st₂ : KAMState}
    (h : KAMOverheadN k st₁ st₂) : k + stateOverhead st₂ ≤ stateOverhead st₁ := by
  induction h with
  | zero st =>
      simp
  | succ ho _ ih =>
      have hlt : stateOverhead _ < stateOverhead _ := kamOverheadStep_measure_lt ho
      omega

/-- Corollary: the length of any overhead sequence starting at `st` is strictly less than
`stateOverhead st`. -/
theorem kamOverheadN_lt_measure {k : Nat} {st₁ st₂ : KAMState}
    (h : KAMOverheadN k st₁ st₂) : k < stateOverhead st₁ := by
  have hle := kamOverheadN_le_measure h
  have hpos := stateOverhead_pos st₂
  omega

/-- **Overhead Termination (`kam_no_infinite_overhead`):**
There is no infinite sequence of `Push`/`Access` overhead transitions without an intervening
`Grab` `β`-reduction. -/
theorem kam_no_infinite_overhead :
    ¬ ∃ f : Nat → KAMState, ∀ i : Nat, KAMOverheadStep (f i) (f (i + 1)) := by
  rintro ⟨f, hf⟩
  have hbound : ∀ k : Nat, k + stateOverhead (f k) ≤ stateOverhead (f 0) := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hlt : stateOverhead (f (k + 1)) < stateOverhead (f k) :=
          kamOverheadStep_measure_lt (hf k)
        omega
  have hcontra := hbound (stateOverhead (f 0) + 1)
  have hpos := stateOverhead_pos (f (stateOverhead (f 0) + 1))
  omega

/-- Auxiliary bounded-measure induction proving overhead normalization to a `λ`-headed state. -/
theorem kam_overhead_normalize_bound (bound : Nat) :
    ∀ st : KAMState, stateOverhead st ≤ bound → st.WellScoped →
      ∃ (k : Nat) (b : KTerm) (e' : Env) (s' : Stack),
        k < stateOverhead st ∧
        KAMOverheadN k st ⟨.lam b, e', s'⟩ ∧
        (⟨.lam b, e', s'⟩ : KAMState).WellScoped ∧
        readbackState ⟨.lam b, e', s'⟩ = readbackState st := by
  induction bound with
  | zero =>
      intro st hle _
      have hpos := stateOverhead_pos st
      omega
  | succ bound ih =>
      intro st hle hw
      rcases st with ⟨t, e, s⟩
      cases t with
      | lam b =>
          exact ⟨0, b, e, s, stateOverhead_pos ⟨.lam b, e, s⟩, .zero _, hw, rfl⟩
      | app f a =>
          let st₁ : KAMState := ⟨f, e, .mk a e :: s⟩
          have ho : KAMOverheadStep ⟨.app f a, e, s⟩ st₁ := .push f a e s
          have hlt : stateOverhead st₁ < stateOverhead ⟨.app f a, e, s⟩ :=
            kamOverheadStep_measure_lt ho
          have hle₁ : stateOverhead st₁ ≤ bound := by omega
          have hw₁ : st₁.WellScoped := kamStep_wellScoped hw ho.toKAMStep
          rcases ih st₁ hle₁ hw₁ with ⟨k, b, e', s', hk, hsteps, hw', hrb⟩
          refine ⟨k + 1, b, e', s', ?_, .succ ho hsteps, hw', ?_⟩
          · omega
          · rw [hrb, kamOverheadStep_readback ho]
      | var n =>
          have hidx : n < e.length := hw.1
          cases hget : e[n]? with
          | none =>
              rw [List.getElem?_eq_getElem hidx] at hget
              cases hget
          | some cl =>
              cases cl with
              | mk t' e' =>
                  let st₁ : KAMState := ⟨t', e', s⟩
                  have ho : KAMOverheadStep ⟨.var n, e, s⟩ st₁ := .access s hget
                  have hlt : stateOverhead st₁ < stateOverhead ⟨.var n, e, s⟩ :=
                    kamOverheadStep_measure_lt ho
                  have hle₁ : stateOverhead st₁ ≤ bound := by omega
                  have hw₁ : st₁.WellScoped := kamStep_wellScoped hw ho.toKAMStep
                  rcases ih st₁ hle₁ hw₁ with ⟨k, b, e₂, s₂, hk, hsteps, hw', hrb⟩
                  refine ⟨k + 1, b, e₂, s₂, ?_, .succ ho hsteps, hw', ?_⟩
                  · omega
                  · rw [hrb, kamOverheadStep_readback ho]

/-- **Canonical Overhead Head Normalization (`kam_overhead_normalize`):**
Every well-scoped `KAM` configuration reaches a `λ`-headed configuration `(λ. b, e', s')` in
strictly fewer than `stateOverhead st` overhead transitions, preserving well-scopedness and
`readbackState`. -/
theorem kam_overhead_normalize {st : KAMState} (hw : st.WellScoped) :
    ∃ (k : Nat) (b : KTerm) (e' : Env) (s' : Stack),
      k < stateOverhead st ∧
      KAMOverheadN k st ⟨.lam b, e', s'⟩ ∧
      (⟨.lam b, e', s'⟩ : KAMState).WellScoped ∧
      readbackState ⟨.lam b, e', s'⟩ = readbackState st :=
  kam_overhead_normalize_bound (stateOverhead st) st (Nat.le_refl _) hw

/-! ## Section 4: Grab-Counted Multi-Step Relation and Lockstep Simulation -/

/-- Multi-step `KAM` execution indexed by the exact number `g` of principal `Grab` (`β`-head)
transitions performed, allowing arbitrary administrative `Push`/`Access` overhead steps. -/
inductive KAMStepGrabs : Nat → KAMState → KAMState → Prop where
  -- Zero transitions (`0` `Grab` steps).
  | refl (st : KAMState) : KAMStepGrabs 0 st st
  -- Prepend one administrative overhead step (`Push` or `Access`), keeping the `Grab` count `g`.
  | overhead {g : Nat} {st₁ st₂ st₃ : KAMState} :
      KAMOverheadStep st₁ st₂ → KAMStepGrabs g st₂ st₃ → KAMStepGrabs g st₁ st₃
  -- Prepend one principal `Grab` step, incrementing the `Grab` count from `g` to `g + 1`.
  | grab {g : Nat} {st₁ st₂ st₃ : KAMState} :
      KAMGrabStep st₁ st₂ → KAMStepGrabs g st₂ st₃ → KAMStepGrabs (g + 1) st₁ st₃

/-- Transitivity of `KAMStepGrabs` adds principal `Grab` counts. -/
theorem KAMStepGrabs.trans {g₁ g₂ : Nat} {st₁ st₂ st₃ : KAMState}
    (h₁ : KAMStepGrabs g₁ st₁ st₂) (h₂ : KAMStepGrabs g₂ st₂ st₃) :
    KAMStepGrabs (g₁ + g₂) st₁ st₃ := by
  induction h₁ with
  | refl _ =>
      simpa using h₂
  | overhead ho _ ih =>
      exact .overhead ho (ih h₂)
  | grab hg _ ih =>
      rw [Nat.add_right_comm]
      exact .grab hg (ih h₂)

/-- Every `KAMOverheadN k` derivation has `0` principal `Grab` steps. -/
theorem KAMOverheadN.toStepGrabs {k : Nat} {st₁ st₂ : KAMState}
    (h : KAMOverheadN k st₁ st₂) : KAMStepGrabs 0 st₁ st₂ := by
  induction h with
  | zero st => exact .refl st
  | succ ho _ ih => exact .overhead ho ih

/-- Prepending `k` overhead steps to a `KAMStepGrabs g` derivation preserves the `Grab` count `g`. -/
theorem KAMOverheadN.prependGrabs {k g : Nat} {st₁ st₂ st₃ : KAMState}
    (ho : KAMOverheadN k st₁ st₂) (h : KAMStepGrabs g st₂ st₃) :
    KAMStepGrabs g st₁ st₃ := by
  simpa using ho.toStepGrabs.trans h

/-- Forget the `Grab` count to embed `KAMStepGrabs g` into `KAMStepStar`. -/
theorem KAMStepGrabs.toKAMStepStar {g : Nat} {st₁ st₂ : KAMState}
    (h : KAMStepGrabs g st₁ st₂) : KAMStepStar st₁ st₂ := by
  induction h with
  | refl st => exact .refl st
  | overhead ho _ ih => exact .head ho.toKAMStep ih
  | grab hg _ ih => exact .head hg.toKAMStep ih

/-- `KAMStepStar` holds if and only if `KAMStepGrabs g` holds for some `Grab` count `g : Nat`. -/
theorem kamStepStar_iff_exists_grabs {st₁ st₂ : KAMState} :
    KAMStepStar st₁ st₂ ↔ ∃ g : Nat, KAMStepGrabs g st₁ st₂ := by
  constructor
  · intro h
    induction h with
    | refl st => exact ⟨0, .refl st⟩
    | head hstep _ ih =>
        rcases ih with ⟨g, hg⟩
        cases kamStep_iff_overhead_or_grab.mp hstep with
        | inl ho => exact ⟨g, .overhead ho hg⟩
        | inr hgr => exact ⟨g + 1, .grab hgr hg⟩
  · rintro ⟨g, hg⟩
    exact hg.toKAMStepStar

/-- **Forward Lockstep Simulation (`kamStepGrabs_implies_cbnStepN`):**
Every well-scoped `KAM` trace with exactly `g` principal `Grab` transitions simulates **exactly `g`**
weak-head `CBNStep` transitions on `readbackState`. -/
theorem kamStepGrabs_implies_cbnStepN {g : Nat} {st₁ st₂ : KAMState}
    (hw : st₁.WellScoped) (h : KAMStepGrabs g st₁ st₂) :
    CBNStepN g (readbackState st₁) (readbackState st₂) := by
  induction h with
  | refl st =>
      exact .zero (readbackState st)
  | overhead ho _ ih =>
      have hw₂ := kamStep_wellScoped hw ho.toKAMStep
      have hcbn := ih hw₂
      rw [kamOverheadStep_readback ho] at hcbn
      exact hcbn
  | grab hg _ ih =>
      have hw₂ := kamStep_wellScoped hw hg.toKAMStep
      exact .succ (kamGrabStep_readback hw hg) (ih hw₂)

/-- **Forward Multi-Step Readback Soundness (`kamStepStar_implies_cbnStepStar`):**
Any multi-step `KAM` execution from a well-scoped configuration maps under `readbackState` to a
valid multi-step weak-head `CBNStepStar` reduction. -/
theorem kamStepStar_implies_cbnStepStar {st₁ st₂ : KAMState}
    (hw : st₁.WellScoped) (h : KAMStepStar st₁ st₂) :
    CBNStepStar (readbackState st₁) (readbackState st₂) := by
  rcases kamStepStar_iff_exists_grabs.mp h with ⟨g, hg⟩
  exact cbnStepStar_iff_exists_cbnStepN.mpr ⟨g, kamStepGrabs_implies_cbnStepN hw hg⟩

/-- **Backward Single-Step Lockstep Simulation (`cbnStep_simulated_by_kam`):**
Whenever the readback of a well-scoped `KAM` configuration `st` takes a weak-head `CBNStep` to
`t'`, the `KAM` simulates it in lockstep via strictly fewer than `stateOverhead st` overhead steps
followed by **exactly one** `Grab` transition to a well-scoped state `st'` with
`readbackState st' = t'`. -/
theorem cbnStep_simulated_by_kam {st : KAMState} {t' : KTerm}
    (hw : st.WellScoped) (hcbn : CBNStep (readbackState st) t') :
    ∃ (k : Nat) (st_head st' : KAMState),
      k < stateOverhead st ∧
      KAMOverheadN k st st_head ∧
      KAMGrabStep st_head st' ∧
      st'.WellScoped ∧
      readbackState st' = t' := by
  rcases kam_overhead_normalize hw with ⟨k, b, e', s', hk, hoh, hw_head, hrb_head⟩
  cases s' with
  | nil =>
      rw [← hrb_head, readbackState_final] at hcbn
      cases hcbn
  | cons c s'' =>
      let st_head : KAMState := ⟨.lam b, e', c :: s''⟩
      let st' : KAMState := ⟨b, c :: e', s''⟩
      have hgrab : KAMGrabStep st_head st' := .grab b e' c s''
      have hw' : st'.WellScoped := kamStep_wellScoped hw_head hgrab.toKAMStep
      have hstep_rb : CBNStep (readbackState st_head) (readbackState st') :=
        kamGrabStep_readback hw_head hgrab
      rw [hrb_head] at hstep_rb
      have heq : readbackState st' = t' := cbnStep_det hstep_rb hcbn
      exact ⟨k, st_head, st', hk, hoh, hgrab, hw', heq⟩

/-- **Backward Multi-Step Lockstep Simulation (`cbnStepN_simulated_by_kamGrabs`):**
Any `g`-step weak-head `CBNStepN` reduction starting at `readbackState st` (for well-scoped `st`)
is simulated by a `KAM` execution with **exactly `g`** `Grab` transitions to a well-scoped state
whose readback equals the target term. -/
theorem cbnStepN_simulated_by_kamGrabs {g : Nat} {st : KAMState} {t' : KTerm}
    (hw : st.WellScoped) (hcbn : CBNStepN g (readbackState st) t') :
    ∃ st' : KAMState,
      st'.WellScoped ∧ KAMStepGrabs g st st' ∧ readbackState st' = t' := by
  generalize hs : readbackState st = s at hcbn
  induction hcbn generalizing st with
  | zero _ =>
      exact ⟨st, hw, .refl st, hs⟩
  | succ hstep _ ih =>
      rw [← hs] at hstep
      rcases cbnStep_simulated_by_kam hw hstep with
        ⟨k, st_head, st₁, _, hoh, hgrab, hw₁, hrb₁⟩
      rcases ih hw₁ hrb₁ with ⟨st₂, hw₂, hgr₂, hrb₂⟩
      have hcombined : KAMStepGrabs (_ + 1) st st₂ :=
        hoh.prependGrabs (.grab hgrab hgr₂)
      exact ⟨st₂, hw₂, hcombined, hrb₂⟩

/-- **Backward Final-State Simulation (`cbn_whnf_simulated_by_kam_final`):**
Whenever a well-scoped `KAM` configuration `st` has readback reducing in `g` `CBNStep`s to a
weak-head normal form `λ. u`, the `KAM` reaches a **final** halting state `(λ. b, e, [])` using
**exactly `g`** `Grab` transitions whose readback equals `λ. u`. -/
theorem cbn_whnf_simulated_by_kam_final {g : Nat} {st : KAMState} {u : KTerm}
    (hw : st.WellScoped) (hcbn : CBNStepN g (readbackState st) (.lam u)) :
    ∃ (b : KTerm) (e : Env),
      (⟨.lam b, e, []⟩ : KAMState).WellScoped ∧
      KAMStepGrabs g st ⟨.lam b, e, []⟩ ∧
      readbackState ⟨.lam b, e, []⟩ = .lam u := by
  rcases cbnStepN_simulated_by_kamGrabs hw hcbn with ⟨st₁, hw₁, hgr₁, hrb₁⟩
  rcases kam_overhead_normalize hw₁ with ⟨k, b, e, s, _, hoh, hw_fin, hrb_fin⟩
  rw [hrb₁] at hrb_fin
  cases s with
  | nil =>
      have htotal : KAMStepGrabs g st ⟨.lam b, e, []⟩ := by
        simpa using hgr₁.trans hoh.toStepGrabs
      exact ⟨b, e, hw_fin, htotal, hrb_fin⟩
  | cons c s' =>
      exact False.elim (applyStack_cons_ne_lam (readbackClosure (.mk (.lam b) e)) c s' u hrb_fin)

end PNP.Krivine07HeadReductionAndCBNCores
