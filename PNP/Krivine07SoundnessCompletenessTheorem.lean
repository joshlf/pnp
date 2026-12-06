/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Krivine07MachineStateCore
import PNP.Krivine07HeadReductionAndCBNCores

set_option autoImplicit false

/-!
# Krivine (2007) Soundness, Completeness, Non-Strictness Separation, and Concrete Traces

This module proves the three flagship theorems of our formalization of Jean-Louis Krivine,
*"A call-by-name lambda-calculus machine"*, *Higher-Order and Symbolic Computation*
**20**(3):199–207 (2007), `doi:10.1007/s10990-007-9018-9`:

1. **Flagship Theorem 1 — Exact Bidirectional `KAM ↔ CBN` Equivalence:**
   - For every closed term `t : KTerm` and every abstraction body `u : KTerm`:
     `CBNBigStep t (.lam u)` iff `CBNStepStar t (.lam u)` iff the `KAM` started at `(t, [], [])`
     halts at a final configuration `(λ. b, e, [])` with `readbackState ⟨.lam b, e, []⟩ = .lam u`
     (`kam_iff_cbnBigStep`, `kam_iff_cbnStepStar`, `kam_halted_iff_cbnBigStep`).
   - Exact step-for-step `Grab` correspondence (`kam_grabs_iff_cbnStepN`): `t` reaches `λ. u` in
     exact `g` weak-head `CBNStep`s iff the `KAM` halts at readback `λ. u` using exact `g`
     principal `Grab` transitions.
   - Constructive halting and infinite-divergence equivalence (`kam_halts_iff_cbn_halts`,
     `kam_infinite_iff_cbn_infinite`).
2. **Flagship Theorem 2 — Lazy Non-Strictness Separation (`KAM`/CBN vs. CBV) & Stack Space Bound:**
   - Defines deterministic small-step (`CBVStep`, `CBVStepStar`) and big-step (`CBVBigStep`)
     call-by-value semantics on `KTerm`, proving their equivalence `cbvBigStep_iff_cbvStepStar`.
   - Proves that `(λx. λy. y) Ω` halts in `O(1)` `KAM` steps (exact `2` transitions `Push`, `Grab`,
     visiting `3` states) with readback `λy. y`, while diverging under both `CBVStep` and
     `CBVBigStep` (`lazySep_kam_halts`, `lazySep_cbv_diverges`), and similarly for `K v Ω`
     (`kam_K_v_omega`, `k_v_omega_cbv_diverges`) and Curry's `Y` combinator (`yComb_cbv_diverges`).
   - Proves **Constant-Stack Space Bounds** (`KAMStepMaxStack` vs. `KAMReachesStackDepth`):
     - The infinite loop `Ω` executes forever with `stack.length ≤ 1` at every single transition
       (`omega_kam_const_stack`).
     - The terminating tail-application chain `tailChain n` performs `n` `β`-reductions (`3 * n`
       `KAM` transitions) within constant stack depth `≤ 1`, whereas the wide application spine
       `wideSpine (n + 1)` requires stack depth `≥ n + 1` to reach the same WHNF `λy. y`
       (`krivine07_stack_space_sharpness`).
3. **Flagship Theorem 3 — Kernel-Verified Concrete `rfl`/`decide` Execution Traces:**
   - Verified `kamRun` / `kamRunCount` and `readbackState` traces for Church Booleans (`not`,
     `and`, `or`, lazy `if` discarding `Ω`), Church Numerals (`add 2 3 = 5` and `mul 2 3 = 6`
     observed via exact linear-time Scott-numeral peeling `scottIs`), `K v Ω`, and Curry's
     fixed-point combinator `Y` (both single-step `Y (λr. I)` and multi-step recursive Scott
     countdown `Y countdown (scottNum 3)`).

## Prior Art Credit

The Krivine abstract machine and its call-by-name equivalence originate with Jean-Louis Krivine
(1985; HOSC 2007, `doi:10.1007/s10990-007-9018-9`), with foundational theoretical analyses by
Curien (1991), Biernacka & Danvy (2007), and Accattoli, Barenbaum, & Mazza (2014), and prior
mechanizations in Coq, Agda, Isabelle/HOL, and Lean.
-/

namespace PNP.Krivine07SoundnessCompletenessTheorem

open PNP.Krivine07MachineStateCore
open PNP.Krivine07HeadReductionAndCBNCores

/-! ## Section 1: Flagship Theorem 1 — Bidirectional `KAM ↔ CBN` Equivalence -/

/-- Forward `Grab`-counted soundness from `initKAM t` to a final configuration. -/
theorem kam_final_implies_cbnStepN {g : Nat} {t b u : KTerm} {e : Env}
    (ht : t.Closed)
    (hgr : KAMStepGrabs g (initKAM t) ⟨.lam b, e, []⟩)
    (hrb : readbackState ⟨.lam b, e, []⟩ = .lam u) :
    CBNStepN g t (.lam u) := by
  have hcbn := kamStepGrabs_implies_cbnStepN (initKAM_wellScoped ht) hgr
  rw [readbackState_init t, hrb] at hcbn
  exact hcbn

/-- **Exact `Grab`-Counted Lockstep Equivalence (`kam_grabs_iff_cbnStepN`):**
A closed term `t` reduces in exact `g` weak-head `CBNStep`s to `λ. u` if and only if the `KAM`
started at `(t, [], [])` halts at a final state `(λ. b, e, [])` using exact `g` `Grab` transitions
whose readback equals `λ. u`. -/
theorem kam_grabs_iff_cbnStepN {g : Nat} {t u : KTerm} (ht : t.Closed) :
    CBNStepN g t (.lam u) ↔
      ∃ (b : KTerm) (e : Env),
        KAMStepGrabs g (initKAM t) ⟨.lam b, e, []⟩ ∧
        readbackState ⟨.lam b, e, []⟩ = .lam u := by
  constructor
  · intro hcbn
    rw [← readbackState_init t] at hcbn
    rcases cbn_whnf_simulated_by_kam_final (initKAM_wellScoped ht) hcbn with
      ⟨b, e, _, hgr, hrb⟩
    exact ⟨b, e, hgr, hrb⟩
  · rintro ⟨b, e, hgr, hrb⟩
    exact kam_final_implies_cbnStepN ht hgr hrb

/-- **Bidirectional Small-Step Equivalence (`kam_iff_cbnStepStar`):**
A closed term `t` reduces under multi-step weak-head `CBNStepStar` to `λ. u` if and only if the
`KAM` started at `(t, [], [])` reaches a final configuration `(λ. b, e, [])` whose readback equals
`λ. u`. -/
theorem kam_iff_cbnStepStar {t u : KTerm} (ht : t.Closed) :
    CBNStepStar t (.lam u) ↔
      ∃ (b : KTerm) (e : Env),
        KAMStepStar (initKAM t) ⟨.lam b, e, []⟩ ∧
        readbackState ⟨.lam b, e, []⟩ = .lam u := by
  rw [cbnStepStar_iff_exists_cbnStepN]
  constructor
  · rintro ⟨g, hg⟩
    rcases (kam_grabs_iff_cbnStepN ht).mp hg with ⟨b, e, hgr, hrb⟩
    exact ⟨b, e, hgr.toKAMStepStar, hrb⟩
  · rintro ⟨b, e, hstar, hrb⟩
    rcases kamStepStar_iff_exists_grabs.mp hstar with ⟨g, hgr⟩
    exact ⟨g, (kam_grabs_iff_cbnStepN ht).mpr ⟨b, e, hgr, hrb⟩⟩

/-- **Flagship Theorem 1 (`kam_iff_cbnBigStep`):**
A closed term `t` evaluates to weak-head normal form `λ. u` under big-step call-by-name semantics
(`CBNBigStep`) if and only if the `KAM` started at `(t, [], [])` halts at a final configuration
`(λ. b, e, [])` whose readback equals `λ. u`. -/
theorem kam_iff_cbnBigStep {t u : KTerm} (ht : t.Closed) :
    CBNBigStep t (.lam u) ↔
      ∃ (b : KTerm) (e : Env),
        KAMStepStar (initKAM t) ⟨.lam b, e, []⟩ ∧
        readbackState ⟨.lam b, e, []⟩ = .lam u := by
  rw [cbnBigStep_iff_cbnStepStar]
  exact kam_iff_cbnStepStar ht

/-- Halted-state formulation of `kam_iff_cbnBigStep`: `CBNBigStep t (.lam u)` holds iff the `KAM`
reaches a halted state (`kamStepFn st = none`) whose readback is `λ. u`. -/
theorem kam_halted_iff_cbnBigStep {t u : KTerm} (ht : t.Closed) :
    CBNBigStep t (.lam u) ↔
      ∃ st : KAMState,
        KAMStepStar (initKAM t) st ∧
        kamStepFn st = none ∧
        readbackState st = .lam u := by
  rw [kam_iff_cbnBigStep ht]
  constructor
  · rintro ⟨b, e, hstar, hrb⟩
    exact ⟨⟨.lam b, e, []⟩, hstar, rfl, hrb⟩
  · rintro ⟨st, hstar, hhalt, hrb⟩
    have hw : st.WellScoped := kamStepStar_wellScoped (initKAM_wellScoped ht) hstar
    have hfin : st.IsFinal := (kam_halted_iff_isFinal hw).mp hhalt
    rcases st with ⟨term, e, s⟩
    rcases hfin with ⟨⟨b, hb⟩, hs⟩
    simp only at hb hs
    subst hb
    subst hs
    exact ⟨b, e, hstar, hrb⟩

/-- Predicate asserting that the `KAM` halts when started on `initKAM t`. -/
def KAMHalts (t : KTerm) : Prop :=
  ∃ st : KAMState, KAMStepStar (initKAM t) st ∧ kamStepFn st = none

/-- Predicate asserting that `t` evaluates to some weak-head normal form under `CBNBigStep`. -/
def CBNHalts (t : KTerm) : Prop :=
  ∃ u : KTerm, CBNBigStep t (.lam u)

/-- **Halting Equivalence (`kam_halts_iff_cbn_halts`):**
A closed term halts on the `KAM` if and only if it converges to a WHNF under `CBNBigStep`. -/
theorem kam_halts_iff_cbn_halts {t : KTerm} (ht : t.Closed) :
    KAMHalts t ↔ CBNHalts t := by
  constructor
  · rintro ⟨st, hstar, hhalt⟩
    have hw : st.WellScoped := kamStepStar_wellScoped (initKAM_wellScoped ht) hstar
    have hfin : st.IsFinal := (kam_halted_iff_isFinal hw).mp hhalt
    rcases st with ⟨term, e, s⟩
    rcases hfin with ⟨⟨b, hb⟩, hs⟩
    simp only at hb hs
    subst hb
    subst hs
    refine ⟨substEnv 1 (readbackEnv e) b, ?_⟩
    exact (kam_iff_cbnBigStep ht).mpr ⟨b, e, hstar, rfl⟩
  · rintro ⟨u, heval⟩
    rcases (kam_halted_iff_cbnBigStep ht).mp heval with ⟨st, hstar, hhalt, _⟩
    exact ⟨st, hstar, hhalt⟩

/-- Divergence equivalence corollary: a closed term fails to halt on the `KAM` iff it diverges
under `CBNBigStep`. -/
theorem kam_diverges_iff_cbn_diverges {t : KTerm} (ht : t.Closed) :
    ¬ KAMHalts t ↔ ¬ CBNHalts t :=
  not_congr (kam_halts_iff_cbn_halts ht)

/-- Computable single-step iterator advancing a `KAM` state when a transition exists and remaining
stationary at halted states. -/
def kamStepTotal (st : KAMState) : KAMState :=
  match kamStepFn st with
  | some st' => st'
  | none => st

/-- `n`-fold iteration of `kamStepTotal` starting at `st`. -/
def kamIter : Nat → KAMState → KAMState
  | 0, st => st
  | n + 1, st => kamIter n (kamStepTotal st)

/-- `kamIter (n + 1) st` advances one step from `kamIter n st`. -/
theorem kamIter_succ_right (n : Nat) (st : KAMState) :
    kamIter (n + 1) st = kamStepTotal (kamIter n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => exact ih (kamStepTotal st)

/-- Every iterate `kamIter n st` is reachable in `KAMStepStar` from `st`. -/
theorem kamIter_reachable (n : Nat) (st : KAMState) :
    KAMStepStar st (kamIter n st) := by
  induction n generalizing st with
  | zero => exact .refl st
  | succ n ih =>
      simp only [kamIter, kamStepTotal]
      cases h : kamStepFn st with
      | none => exact ih st
      | some st' => exact .head (kamStep_iff_fn.mpr h) (ih st')

/-- Predicate asserting that `st` admits an infinite `KAMStep` execution trace. -/
def KAMInfiniteRun (st : KAMState) : Prop :=
  ∃ f : Nat → KAMState, f 0 = st ∧ ∀ i : Nat, KAMStep (f i) (f (i + 1))

/-- Any infinite `KAM` trace starting at `st` rules out halting from `st`. -/
theorem not_halted_of_kamInfiniteRun {st : KAMState} (hinf : KAMInfiniteRun st) :
    ¬ ∃ fin : KAMState, KAMStepStar st fin ∧ kamStepFn fin = none := by
  rcases hinf with ⟨f, hf0, hfstep⟩
  rintro ⟨fin, hstar, hhalt⟩
  rcases kamStepStar_iff_exists_kamStepN.mp hstar with ⟨n, hn⟩
  have hgen : ∀ m a b, KAMStepN m a b → ∀ j, f j = a → f (j + m) = b := by
    intro m a b hnm
    induction hnm with
    | zero _ =>
        intro j hj
        simpa using hj
    | @succ m' a' b' c' hs _ ih' =>
        intro j hj
        rw [← hj] at hs
        have hnext : f (j + 1) = b' := kamStep_det (hfstep j) hs
        have hres := ih' (j + 1) hnext
        have harith : j + 1 + m' = j + (m' + 1) := by omega
        rw [harith] at hres
        exact hres
  have heq : f n = fin := by simpa using hgen n st fin hn 0 hf0
  have hstep := hfstep n
  rw [heq, kamStep_iff_fn, hhalt] at hstep
  cases hstep

/-- Constructive characterization: a `KAM` state fails to halt iff it has an infinite `KAM` run. -/
theorem kam_not_halts_iff_infinite_run (st : KAMState) :
    (¬ ∃ fin : KAMState, KAMStepStar st fin ∧ kamStepFn fin = none) ↔ KAMInfiniteRun st := by
  constructor
  · intro hno
    refine ⟨fun i => kamIter i st, rfl, ?_⟩
    intro i
    dsimp only
    rw [kamIter_succ_right, kamStepTotal]
    cases h : kamStepFn (kamIter i st) with
    | none =>
        exact False.elim (hno ⟨kamIter i st, kamIter_reachable i st, h⟩)
    | some st' =>
        exact kamStep_iff_fn.mpr h
  · exact not_halted_of_kamInfiniteRun

/-- Functional one-step weak-head CBN evaluator matching `CBNStep`. -/
def cbnStepFn : KTerm → Option KTerm
  | .app (.lam b) a => some (subst0 a b)
  | .app f a =>
      match cbnStepFn f with
      | some f' => some (.app f' a)
      | none => none
  | _ => none

/-- Exact agreement between `CBNStep` and `cbnStepFn`. -/
theorem cbnStep_iff_fn {t t' : KTerm} : CBNStep t t' ↔ cbnStepFn t = some t' := by
  constructor
  · intro h
    induction h with
    | beta b a => rfl
    | appL a hff' ih =>
        cases hff' with
        | beta b' a' =>
            simp [cbnStepFn]
        | appL a' hff'' =>
            simp [cbnStepFn, ih]
  · intro h
    induction t generalizing t' with
    | var _ => simp [cbnStepFn] at h
    | lam _ => simp [cbnStepFn] at h
    | app f a ihf _ =>
        cases f with
        | lam b =>
            simp only [cbnStepFn, Option.some.injEq] at h
            subst h
            exact .beta b a
        | var n =>
            simp [cbnStepFn] at h
        | app f₁ f₂ =>
            simp only [cbnStepFn] at h
            cases hf : cbnStepFn (.app f₁ f₂) with
            | none => simp [hf] at h
            | some f' =>
                simp only [hf, Option.some.injEq] at h
                subst h
                exact .appL a (ihf hf)

/-- Totalized single-step CBN iterator. -/
def cbnStepTotal (t : KTerm) : KTerm :=
  match cbnStepFn t with
  | some t' => t'
  | none => t

/-- `n`-fold iteration of `cbnStepTotal`. -/
def cbnIter : Nat → KTerm → KTerm
  | 0, t => t
  | n + 1, t => cbnIter n (cbnStepTotal t)

/-- `cbnIter (n + 1) t` advances one step from `cbnIter n t`. -/
theorem cbnIter_succ_right (n : Nat) (t : KTerm) :
    cbnIter (n + 1) t = cbnStepTotal (cbnIter n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (cbnStepTotal t)

/-- Every iterate `cbnIter n t` is reachable in `CBNStepStar` from `t`. -/
theorem cbnIter_reachable (n : Nat) (t : KTerm) :
    CBNStepStar t (cbnIter n t) := by
  induction n generalizing t with
  | zero => exact .refl t
  | succ n ih =>
      simp only [cbnIter, cbnStepTotal]
      cases h : cbnStepFn t with
      | none => exact ih t
      | some t' => exact .head (cbnStep_iff_fn.mpr h) (ih t')

/-- Predicate asserting that `t` admits an infinite weak-head `CBNStep` reduction sequence. -/
def CBNInfiniteRun (t : KTerm) : Prop :=
  ∃ f : Nat → KTerm, f 0 = t ∧ ∀ i : Nat, CBNStep (f i) (f (i + 1))

/-- Constructive characterization: a closed term fails to reach a WHNF under CBN iff it has an
infinite weak-head `CBNStep` sequence. -/
theorem cbn_not_halts_iff_infinite_run {t : KTerm} (ht : t.Closed) :
    ¬ CBNHalts t ↔ CBNInfiniteRun t := by
  constructor
  · intro hno
    refine ⟨fun i => cbnIter i t, rfl, ?_⟩
    intro i
    dsimp only
    rw [cbnIter_succ_right, cbnStepTotal]
    cases h : cbnStepFn (cbnIter i t) with
    | none =>
        have hcl : (cbnIter i t).Closed := cbnStepStar_closed ht (cbnIter_reachable i t)
        cases isWHNF_or_cbnStep (cbnIter i t) with
        | inl hwhnf =>
            rcases (isWHNF_closed_iff hcl).mp hwhnf with ⟨u, hu⟩
            have hstar := cbnIter_reachable i t
            rw [hu] at hstar
            exact False.elim (hno ⟨u, cbnBigStep_iff_cbnStepStar.mpr hstar⟩)
        | inr hstep =>
            rcases hstep with ⟨t', ht'⟩
            rw [cbnStep_iff_fn, h] at ht'
            cases ht'
    | some t' =>
        exact cbnStep_iff_fn.mpr h
  · rintro ⟨f, hf0, hfstep⟩ ⟨u, heval⟩
    rcases cbnStepStar_iff_exists_cbnStepN.mp (cbnBigStep_iff_cbnStepStar.mp heval) with ⟨n, hn⟩
    have hgen : ∀ m a b, CBNStepN m a b → ∀ j, f j = a → f (j + m) = b := by
      intro m a b hnm
      induction hnm with
      | zero _ =>
          intro j hj
          simpa using hj
      | @succ m' a' b' c' hs _ ih =>
          intro j hj
          rw [← hj] at hs
          have hnext : f (j + 1) = b' := cbnStep_det (hfstep j) hs
          have hres := ih (j + 1) hnext
          have harith : j + 1 + m' = j + (m' + 1) := by omega
          rw [harith] at hres
          exact hres
    have heq : f n = .lam u := by simpa using hgen n t (.lam u) hn 0 hf0
    have hstep := hfstep n
    rw [heq] at hstep
    cases hstep

/-- **Infinite-Divergence Equivalence (`kam_infinite_iff_cbn_infinite`):**
A closed term has an infinite `KAM` execution trace if and only if it has an infinite weak-head
`CBNStep` reduction sequence. -/
theorem kam_infinite_iff_cbn_infinite {t : KTerm} (ht : t.Closed) :
    KAMInfiniteRun (initKAM t) ↔ CBNInfiniteRun t := by
  rw [← kam_not_halts_iff_infinite_run (initKAM t), ← cbn_not_halts_iff_infinite_run ht]
  exact kam_diverges_iff_cbn_diverges ht

/-- **Flagship Theorem 1 Bundle (`krivine07_flagship_bidirectional_equivalence`):**
Unites exact `Grab`-counted lockstep equivalence, big-step and small-step `KAM ↔ CBN` equivalence,
halting equivalence, and infinite-divergence equivalence on all closed `KTerm`s. -/
theorem krivine07_flagship_bidirectional_equivalence :
    (∀ {t u : KTerm}, t.Closed →
      (CBNBigStep t (.lam u) ↔
        ∃ (b : KTerm) (e : Env),
          KAMStepStar (initKAM t) ⟨.lam b, e, []⟩ ∧
          readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
    (∀ {g : Nat} {t u : KTerm}, t.Closed →
      (CBNStepN g t (.lam u) ↔
        ∃ (b : KTerm) (e : Env),
          KAMStepGrabs g (initKAM t) ⟨.lam b, e, []⟩ ∧
          readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
    (∀ {t : KTerm}, t.Closed → (KAMHalts t ↔ CBNHalts t)) ∧
    (∀ {t : KTerm}, t.Closed → (KAMInfiniteRun (initKAM t) ↔ CBNInfiniteRun t)) :=
  ⟨fun ht => kam_iff_cbnBigStep ht,
   fun ht => kam_grabs_iff_cbnStepN ht,
   fun ht => kam_halts_iff_cbn_halts ht,
   fun ht => kam_infinite_iff_cbn_infinite ht⟩

/-! ## Section 2: Flagship Theorem 2 — Lazy Non-Strictness Separation and Stack Space Bounds -/

/-- Deterministic left-to-right small-step call-by-value reduction `CBVStep` on `KTerm`:
arguments must reduce to `λ`-abstraction values before `β_v`-contraction fires. -/
inductive CBVStep : KTerm → KTerm → Prop where
  -- Value `β_v`-contraction `(λ. b) (λ. v) → b[(λ. v) / 0]`.
  | betaV (b v : KTerm) : CBVStep (.app (.lam b) (.lam v)) (subst0 (.lam v) b)
  -- Reduce the function position of an application first.
  | appL {f f' : KTerm} (a : KTerm) : CBVStep f f' → CBVStep (.app f a) (.app f' a)
  -- Once the function is a `λ`-abstraction, evaluate the argument eagerly before contracting.
  | appR (b : KTerm) {a a' : KTerm} : CBVStep a a' → CBVStep (.app (.lam b) a) (.app (.lam b) a')

/-- `CBVStep` is deterministic. -/
theorem cbvStep_det {t t₁ t₂ : KTerm} (h₁ : CBVStep t t₁) (h₂ : CBVStep t t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | betaV b v =>
      cases h₂ with
      | betaV => rfl
      | appL _ hlam => cases hlam
      | appR _ hval => cases hval
  | appL a hff' ih =>
      cases h₂ with
      | betaV => cases hff'
      | appL _ hff'' => rw [ih hff'']
      | appR _ _ => cases hff'
  | appR b haa' ih =>
      cases h₂ with
      | betaV => cases haa'
      | appL _ hlam => cases hlam
      | appR _ haa'' => rw [ih haa'']

/-- Reflexive-transitive closure `CBVStepStar` of `CBVStep`. -/
inductive CBVStepStar : KTerm → KTerm → Prop where
  -- Zero `CBVStep` transitions.
  | refl (t : KTerm) : CBVStepStar t t
  -- Prepend one `CBVStep`.
  | head {t₁ t₂ t₃ : KTerm} : CBVStep t₁ t₂ → CBVStepStar t₂ t₃ → CBVStepStar t₁ t₃

/-- Transitivity of `CBVStepStar`. -/
theorem CBVStepStar.trans {t₁ t₂ t₃ : KTerm}
    (h₁ : CBVStepStar t₁ t₂) (h₂ : CBVStepStar t₂ t₃) : CBVStepStar t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

/-- Left-application congruence for `CBVStepStar`. -/
theorem cbvStepStar_appL {f f' : KTerm} (a : KTerm) (h : CBVStepStar f f') :
    CBVStepStar (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact .head (.appL a hstep) ih

/-- Right-application congruence under a `λ`-abstraction for `CBVStepStar`. -/
theorem cbvStepStar_appR (b : KTerm) {a a' : KTerm} (h : CBVStepStar a a') :
    CBVStepStar (.app (.lam b) a) (.app (.lam b) a') := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact .head (.appR b hstep) ih

/-- Order-independent big-step call-by-value semantics `CBVBigStep`:
both function and argument must converge to `λ`-abstractions before substitution. -/
inductive CBVBigStep : KTerm → KTerm → Prop where
  -- Every `λ`-abstraction evaluates to itself.
  | lam (b : KTerm) : CBVBigStep (.lam b) (.lam b)
  -- Evaluate `f` to `λ. b`, evaluate `a` eagerly to `λ. v`, then evaluate `b[(λ. v) / 0]`.
  | app {f a b v w : KTerm} :
      CBVBigStep f (.lam b) →
      CBVBigStep a (.lam v) →
      CBVBigStep (subst0 (.lam v) b) w →
      CBVBigStep (.app f a) w

/-- `CBVBigStep` is deterministic. -/
theorem cbvBigStep_det {t v₁ v₂ : KTerm}
    (h₁ : CBVBigStep t v₁) (h₂ : CBVBigStep t v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | lam _ =>
      cases h₂
      rfl
  | app hf ha hb ihf iha ihb =>
      cases h₂ with
      | app hf₂ ha₂ hb₂ =>
          have h1 := ihf hf₂
          have h2 := iha ha₂
          injection h1 with hbeq
          injection h2 with hveq
          subst hbeq
          subst hveq
          exact ihb hb₂

/-- `CBVBigStep` is closed under backward `CBVStep` expansion. -/
theorem cbvBigStep_of_cbvStep {t t' w : KTerm}
    (hstep : CBVStep t t') (heval : CBVBigStep t' w) : CBVBigStep t w := by
  induction hstep generalizing w with
  | betaV b v =>
      exact .app (.lam b) (.lam v) heval
  | appL a _ ih =>
      cases heval with
      | app hf ha hb => exact .app (ih hf) ha hb
  | appR b _ ih =>
      cases heval with
      | app hf ha hb => exact .app hf (ih ha) hb

/-- Exact equivalence between small-step `CBVStepStar` and big-step `CBVBigStep` on `λ`-values. -/
theorem cbvBigStep_iff_cbvStepStar {t u : KTerm} :
    CBVBigStep t (.lam u) ↔ CBVStepStar t (.lam u) := by
  constructor
  · intro h
    generalize hv : KTerm.lam u = val at h
    induction h generalizing u with
    | lam _ =>
        injection hv with heq
        subst heq
        exact .refl (.lam u)
    | @app f a b v w hf ha hb ihf iha ihb =>
        have h1 : CBVStepStar (.app f a) (.app (.lam b) a) := cbvStepStar_appL a (ihf rfl)
        have h2 : CBVStepStar (.app (.lam b) a) (.app (.lam b) (.lam v)) :=
          cbvStepStar_appR b (iha rfl)
        have h3 : CBVStepStar (.app (.lam b) (.lam v)) w := .head (.betaV b v) (ihb hv)
        exact (h1.trans h2).trans h3
  · intro h
    generalize hv : KTerm.lam u = val at h
    induction h generalizing u with
    | refl _ =>
        subst hv
        exact .lam u
    | head hstep _ ih =>
        exact cbvBigStep_of_cbvStep hstep (ih hv)

/-- `CBVStep` preserves closedness. -/
theorem cbvStep_closed {t t' : KTerm} (ht : t.Closed) (h : CBVStep t t') : t'.Closed := by
  induction h with
  | betaV b v => exact subst0_closed ht.2 ht.1
  | appL _ _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ _ ih => exact ⟨ht.1, ih ht.2⟩

/-- `CBVStepStar` preserves closedness. -/
theorem cbvStepStar_closed {t₁ t₂ : KTerm} (ht : t₁.Closed) (h : CBVStepStar t₁ t₂) :
    t₂.Closed := by
  induction h with
  | refl _ => exact ht
  | head hstep _ ih => exact ih (cbvStep_closed ht hstep)

/-- `CBVBigStep` preserves closedness. -/
theorem cbvBigStep_closed {t v : KTerm} (ht : t.Closed) (h : CBVBigStep t v) : v.Closed := by
  induction h with
  | lam _ => exact ht
  | app hf ha hb ihf iha ihb =>
      exact ihb (subst0_closed (iha ht.2) (ihf ht.1))

/-- Predicate asserting that `t` admits an infinite `CBVStep` reduction sequence. -/
def CBVInfiniteRun (t : KTerm) : Prop :=
  ∃ f : Nat → KTerm, f 0 = t ∧ ∀ i : Nat, CBVStep (f i) (f (i + 1))

/-- Predicate asserting that `t` converges to some value under `CBVBigStep`. -/
def CBVHalts (t : KTerm) : Prop :=
  ∃ u : KTerm, CBVBigStep t (.lam u)

/-- Any self-looping term `CBVStep t t` diverges under both `CBVStepStar` and `CBVBigStep`. -/
theorem cbv_self_loop_diverges {t : KTerm} (hloop : CBVStep t t) :
    (∀ t', CBVStepStar t t' → t' = t) ∧ CBVInfiniteRun t ∧ ¬ CBVHalts t := by
  have hstar_aux : ∀ s t', CBVStepStar s t' → s = t → t' = t := by
    intro s t' hstar
    induction hstar with
    | refl _ =>
        intro hs
        exact hs
    | head hstep _ ih =>
        intro hs
        subst hs
        exact ih (cbvStep_det hstep hloop)
  have hstar_eq : ∀ t', CBVStepStar t t' → t' = t := fun t' h => hstar_aux t t' h rfl
  have hinf : CBVInfiniteRun t := ⟨fun _ => t, rfl, fun _ => hloop⟩
  have hno : ¬ CBVHalts t := by
    rintro ⟨u, heval⟩
    have hlam : KTerm.lam u = t := hstar_eq (.lam u) (cbvBigStep_iff_cbvStepStar.mp heval)
    rw [← hlam] at hloop
    cases hloop
  exact ⟨hstar_eq, hinf, hno⟩

/-! ### Canonical Non-Strictness Witness: `(λx. λy. y) Ω` and `K v Ω` -/

/-- Identity combinator `I := λy. y`. -/
def cI : KTerm := .lam (.var 0)

/-- Constant projection combinator `K := λx. λy. x`. -/
def cK : KTerm := .lam (.lam (.var 1))

/-- Second projection / discard combinator `KI := λx. λy. y`. -/
def cKI : KTerm := .lam (.lam (.var 0))

/-- Self-application half-combinator `ω := λx. x x`. -/
def omegaHalf : KTerm := .lam (.app (.var 0) (.var 0))

/-- Canonical non-terminating term `Ω := (λx. x x) (λx. x x)`. -/
def omegaTerm : KTerm := .app omegaHalf omegaHalf

/-- `Ω` is closed. -/
theorem omegaTerm_closed : omegaTerm.Closed := by
  decide

/-- `Ω` reduces to itself in one `CBVStep`. -/
theorem omega_cbv_self_step : CBVStep omegaTerm omegaTerm :=
  .betaV (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0))

/-- `Ω` reduces to itself in one `CBNStep`. -/
theorem omega_cbn_self_step : CBNStep omegaTerm omegaTerm :=
  .beta (.app (.var 0) (.var 0)) omegaHalf

/-- `Ω` diverges under CBV (`CBVInfiniteRun` and `¬ CBVHalts`). -/
theorem omega_cbv_diverges : CBVInfiniteRun omegaTerm ∧ ¬ CBVHalts omegaTerm :=
  ⟨(cbv_self_loop_diverges omega_cbv_self_step).2.1,
   (cbv_self_loop_diverges omega_cbv_self_step).2.2⟩

/-- Canonical lazy non-strictness separation term `(λx. λy. y) Ω`. -/
def lazySepTerm : KTerm := .app cKI omegaTerm

/-- `(λx. λy. y) Ω` is closed. -/
theorem lazySepTerm_closed : lazySepTerm.Closed := by
  decide

/-- **Lazy Non-Strictness (`KAM` Halting in `O(1)` Steps):**
`(λx. λy. y) Ω` halts in exact `2` `KAM` transitions (`Push`, `Grab`, visiting `3` states) at the
final state `(λ. 0, [⟨Ω, []⟩], [])`, whose readback is `λy. y` (`cI`), without ever evaluating `Ω`.
-/
theorem lazySep_kam_halts :
    KAMStepN 2 (initKAM lazySepTerm) ⟨cI, [.mk omegaTerm []], []⟩ ∧
    kamStepFn ⟨cI, [.mk omegaTerm []], []⟩ = none ∧
    readbackState ⟨cI, [.mk omegaTerm []], []⟩ = cI ∧
    CBNBigStep lazySepTerm cI := by
  have h1 : KAMStep (initKAM lazySepTerm) ⟨cKI, [], [.mk omegaTerm []]⟩ :=
    .push cKI omegaTerm [] []
  have h2 : KAMStep ⟨cKI, [], [.mk omegaTerm []]⟩ ⟨cI, [.mk omegaTerm []], []⟩ :=
    .grab (.lam (.var 0)) [] (.mk omegaTerm []) []
  have h2n : KAMStepN 2 (initKAM lazySepTerm) ⟨cI, [.mk omegaTerm []], []⟩ :=
    .succ h1 (.succ h2 (.zero _))
  have hstar : KAMStepStar (initKAM lazySepTerm) ⟨cI, [.mk omegaTerm []], []⟩ :=
    kamStepStar_iff_exists_kamStepN.mpr ⟨2, h2n⟩
  have hrb : readbackState ⟨cI, [.mk omegaTerm []], []⟩ = cI := rfl
  have hcbn : CBNBigStep lazySepTerm cI :=
    (kam_iff_cbnBigStep lazySepTerm_closed).mpr ⟨.var 0, [.mk omegaTerm []], hstar, hrb⟩
  exact ⟨h2n, rfl, hrb, hcbn⟩

/-- **Lazy Non-Strictness (CBV Divergence):**
`(λx. λy. y) Ω` reduces to itself under `CBVStep` (`appR`), admitting an infinite CBV trace and
never converging under `CBVBigStep`. -/
theorem lazySep_cbv_diverges :
    CBVStep lazySepTerm lazySepTerm ∧ CBVInfiniteRun lazySepTerm ∧ ¬ CBVHalts lazySepTerm := by
  have hself : CBVStep lazySepTerm lazySepTerm := .appR (.lam (.var 0)) omega_cbv_self_step
  have hdiv := cbv_self_loop_diverges hself
  exact ⟨hself, hdiv.2.1, hdiv.2.2⟩

/-- **Generalized `K v Ω` Separation (`kam_K_v_omega` & CBV Divergence):**
For every closed abstraction `v = λ. b`, `((λx. λy. x) v) Ω` halts in exact `5` `KAM` transitions
(`Push Ω`, `Push v`, `Grab v`, `Grab Ω`, `Access 1`) with readback `v`, while diverging under CBV.
-/
theorem kam_K_v_omega_vs_cbv (b : KTerm) (hb : (KTerm.lam b).Closed) :
    KAMStepN 5 (initKAM (.app (.app cK (.lam b)) omegaTerm)) ⟨.lam b, [], []⟩ ∧
    readbackState ⟨.lam b, [], []⟩ = .lam b ∧
    CBNBigStep (.app (.app cK (.lam b)) omegaTerm) (.lam b) ∧
    ¬ CBVHalts (.app (.app cK (.lam b)) omegaTerm) := by
  let t : KTerm := .app (.app cK (.lam b)) omegaTerm
  let cOm : Closure := .mk omegaTerm []
  let cV : Closure := .mk (.lam b) []
  have h1 : KAMStep (initKAM t) ⟨.app cK (.lam b), [], [cOm]⟩ :=
    .push (.app cK (.lam b)) omegaTerm [] []
  have h2 : KAMStep ⟨.app cK (.lam b), [], [cOm]⟩ ⟨cK, [], [cV, cOm]⟩ :=
    .push cK (.lam b) [] [cOm]
  have h3 : KAMStep ⟨cK, [], [cV, cOm]⟩ ⟨.lam (.var 1), [cV], [cOm]⟩ :=
    .grab (.lam (.var 1)) [] cV [cOm]
  have h4 : KAMStep ⟨.lam (.var 1), [cV], [cOm]⟩ ⟨.var 1, [cOm, cV], []⟩ :=
    .grab (.var 1) [cV] cOm []
  have h5 : KAMStep ⟨.var 1, [cOm, cV], []⟩ ⟨.lam b, [], []⟩ :=
    .access [] rfl
  have h5n : KAMStepN 5 (initKAM t) ⟨.lam b, [], []⟩ :=
    .succ h1 (.succ h2 (.succ h3 (.succ h4 (.succ h5 (.zero _)))))
  have hrb : readbackState ⟨.lam b, [], []⟩ = .lam b := readbackState_init (.lam b)
  have ht_cl : t.Closed := ⟨⟨by decide, hb⟩, omegaTerm_closed⟩
  have hcbn : CBNBigStep t (.lam b) :=
    (kam_iff_cbnBigStep ht_cl).mpr
      ⟨b, [], kamStepStar_iff_exists_kamStepN.mpr ⟨5, h5n⟩, hrb⟩
  have hnocbv : ¬ CBVHalts t := by
    rintro ⟨u, heval⟩
    dsimp only [t] at heval
    cases heval with
    | app _ ha _ => exact omega_cbv_diverges.2 ⟨_, ha⟩
  exact ⟨h5n, hrb, hcbn, hnocbv⟩

/-! ### Stack-Space Bounds: Constant-Stack `O(1)` Tail Loops/Chains vs. `Ω(n)` Wide Spines -/

/-- Stack-bounded `KAM` reachability: every configuration visited along the trace from `st₁` to
`st₂` has argument stack depth `≤ bound`. -/
inductive KAMStepMaxStack (bound : Nat) : KAMState → KAMState → Prop where
  -- Zero steps at a state respecting `stack.length ≤ bound`.
  | refl {st : KAMState} : st.stack.length ≤ bound → KAMStepMaxStack bound st st
  -- One `KAM` step from a state respecting `stack.length ≤ bound`, followed by bounded steps.
  | head {st₁ st₂ st₃ : KAMState} :
      st₁.stack.length ≤ bound →
      KAMStep st₁ st₂ →
      KAMStepMaxStack bound st₂ st₃ →
      KAMStepMaxStack bound st₁ st₃

/-- Transitivity of `KAMStepMaxStack bound`. -/
theorem KAMStepMaxStack.trans {bound : Nat} {st₁ st₂ st₃ : KAMState}
    (h₁ : KAMStepMaxStack bound st₁ st₂) (h₂ : KAMStepMaxStack bound st₂ st₃) :
    KAMStepMaxStack bound st₁ st₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hle hstep _ ih => exact .head hle hstep (ih h₂)

/-- Witness that a `KAM` trace from `st₁` to `st₂` visits at least one configuration whose argument
stack depth is `≥ d`. -/
inductive KAMReachesStackDepth (d : Nat) : KAMState → KAMState → Prop where
  -- Current configuration already has `stack.length ≥ d`.
  | here {st₁ st₂ : KAMState} :
      d ≤ st₁.stack.length → KAMStepStar st₁ st₂ → KAMReachesStackDepth d st₁ st₂
  -- Advance one `KAMStep` toward a configuration reaching depth `d`.
  | step {st₁ st₂ st₃ : KAMState} :
      KAMStep st₁ st₂ → KAMReachesStackDepth d st₂ st₃ → KAMReachesStackDepth d st₁ st₃

/-- **Stack-Depth Lower-Bound Refutation (`kamReachesStackDepth_not_maxStack`):**
If a trace to a halted configuration `st₂` reaches stack depth `b + 1`, then no execution from
`st₁` to `st₂` can stay within stack bound `b`. -/
theorem kamReachesStackDepth_not_maxStack {b : Nat} {st₁ st₂ : KAMState}
    (hhalt : kamStepFn st₂ = none)
    (hreach : KAMReachesStackDepth (b + 1) st₁ st₂) :
    ¬ KAMStepMaxStack b st₁ st₂ := by
  induction hreach with
  | here hd _ =>
      intro hmax
      cases hmax with
      | refl hle => omega
      | head hle _ _ => omega
  | step hstep _ ih =>
      intro hmax
      cases hmax with
      | refl _ =>
          rw [kamStep_iff_fn, hhalt] at hstep
          cases hstep
      | head _ hstep' hrest =>
          have heq := kamStep_det hstep hstep'
          subst heq
          exact ih hhalt hrest

/-- Family of delayed thunk closures generated by the infinite `KAM` execution of `Ω`. -/
def omegaClos : Nat → Closure
  | 0 => .mk omegaHalf []
  | k + 1 => .mk (.var 0) [omegaClos k]

/-- Exact invariant describing every configuration visited during the infinite `KAM` run of `Ω`. -/
def OmegaTraceState (st : KAMState) : Prop :=
  st = initKAM omegaTerm ∨
  (∃ k : Nat, st = ⟨omegaHalf, [], [omegaClos k]⟩) ∨
  (∃ k : Nat, st = ⟨.app (.var 0) (.var 0), [omegaClos k], []⟩) ∨
  (∃ j k : Nat, st = ⟨.var 0, [omegaClos j], [omegaClos k]⟩)

/-- Every `OmegaTraceState` has stack length `≤ 1`. -/
theorem omegaTraceState_stack_le_one {st : KAMState} (h : OmegaTraceState st) :
    st.stack.length ≤ 1 := by
  rcases h with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨j, k, rfl⟩ <;> simp [initKAM]

/-- Every `OmegaTraceState` transitions deterministically to another `OmegaTraceState`. -/
theorem omegaTraceState_step {st : KAMState} (h : OmegaTraceState st) :
    ∃ st' : KAMState, KAMStep st st' ∧ OmegaTraceState st' := by
  rcases h with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨j, k, rfl⟩
  · exact ⟨⟨omegaHalf, [], [omegaClos 0]⟩, .push omegaHalf omegaHalf [] [],
      Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨⟨.app (.var 0) (.var 0), [omegaClos k], []⟩,
      .grab (.app (.var 0) (.var 0)) [] (omegaClos k) [],
      Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩
  · exact ⟨⟨.var 0, [omegaClos k], [omegaClos (k + 1)]⟩,
      .push (.var 0) (.var 0) [omegaClos k] [],
      Or.inr (Or.inr (Or.inr ⟨k, k + 1, rfl⟩))⟩
  · cases j with
    | zero =>
        exact ⟨⟨omegaHalf, [], [omegaClos k]⟩, .access [omegaClos k] rfl,
          Or.inr (Or.inl ⟨k, rfl⟩)⟩
    | succ j' =>
        exact ⟨⟨.var 0, [omegaClos j'], [omegaClos k]⟩, .access [omegaClos k] rfl,
          Or.inr (Or.inr (Or.inr ⟨j', k, rfl⟩))⟩

/-- Every `kamIter n (initKAM omegaTerm)` remains in `OmegaTraceState`. -/
theorem omega_kamIter_invariant (n : Nat) : OmegaTraceState (kamIter n (initKAM omegaTerm)) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [kamIter_succ_right, kamStepTotal]
      rcases omegaTraceState_step ih with ⟨st', hstep, hinv'⟩
      rw [kamStep_iff_fn.mp hstep]
      exact hinv'

/-- **Constant-Stack Infinite Tail-Loop Bound (`omega_kam_const_stack`):**
`Ω` executes forever on the `KAM`, and **every single state** along its infinite run maintains
argument stack depth `≤ 1` (while environment thunk indirection depth grows with iteration count).
-/
theorem omega_kam_const_stack :
    KAMInfiniteRun (initKAM omegaTerm) ∧
    (∀ n : Nat, (kamIter n (initKAM omegaTerm)).stack.length ≤ 1) ∧
    (∀ n : Nat, KAMStepMaxStack 1 (initKAM omegaTerm) (kamIter n (initKAM omegaTerm))) := by
  have hstep_all : ∀ n : Nat,
      KAMStep (kamIter n (initKAM omegaTerm)) (kamIter (n + 1) (initKAM omegaTerm)) := by
    intro n
    rw [kamIter_succ_right, kamStepTotal]
    rcases omegaTraceState_step (omega_kamIter_invariant n) with ⟨st', hstep, _⟩
    rw [kamStep_iff_fn.mp hstep]
    exact hstep
  have hstack : ∀ n : Nat, (kamIter n (initKAM omegaTerm)).stack.length ≤ 1 :=
    fun n => omegaTraceState_stack_le_one (omega_kamIter_invariant n)
  have hmax : ∀ n : Nat, KAMStepMaxStack 1 (initKAM omegaTerm) (kamIter n (initKAM omegaTerm)) := by
    intro n
    have hgen : ∀ k m : Nat,
        KAMStepMaxStack 1 (kamIter m (initKAM omegaTerm)) (kamIter (m + k) (initKAM omegaTerm)) := by
      intro k
      induction k with
      | zero =>
          intro m
          exact .refl (hstack m)
      | succ k ih =>
          intro m
          have hrest := ih (m + 1)
          have harith : m + 1 + k = m + (k + 1) := by omega
          rw [harith] at hrest
          exact .head (hstack m) (hstep_all m) hrest
    simpa [kamIter] using hgen n 0
  exact ⟨⟨fun n => kamIter n (initKAM omegaTerm), rfl, hstep_all⟩, hstack, hmax⟩

/-- Terminating right-nested identity tail-application chain: `tailChain n := I (I (... (I I)))`. -/
def tailChain : Nat → KTerm
  | 0 => cI
  | n + 1 => .app cI (tailChain n)

/-- Every `tailChain n` is closed. -/
theorem tailChain_closed (n : Nat) : (tailChain n).Closed := by
  induction n with
  | zero => decide
  | succ n ih => exact ⟨by decide, ih⟩

/-- **Constant-Stack Terminating Tail-Application Bound (`tailChain_const_stack`):**
For every `n : Nat`, `tailChain n` executes in exact `3 * n` `KAM` transitions (`n` `Grab`
`β`-steps), halts at `(cI, [], [])`, and **never exceeds stack depth `1`**. -/
theorem tailChain_const_stack (n : Nat) :
    KAMStepN (3 * n) (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
    KAMStepGrabs n (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
    KAMStepMaxStack 1 (initKAM (tailChain n)) ⟨cI, [], []⟩ := by
  induction n with
  | zero =>
      exact ⟨.zero _, .refl _, .refl (Nat.zero_le 1)⟩
  | succ n ih =>
      rcases ih with ⟨h3n, hgr, hmax⟩
      let st0 : KAMState := initKAM (tailChain (n + 1))
      let st1 : KAMState := ⟨cI, [], [.mk (tailChain n) []]⟩
      let st2 : KAMState := ⟨.var 0, [.mk (tailChain n) []], []⟩
      let st3 : KAMState := initKAM (tailChain n)
      have hp : KAMOverheadStep st0 st1 := .push cI (tailChain n) [] []
      have hg : KAMGrabStep st1 st2 := .grab (.var 0) [] (.mk (tailChain n) []) []
      have ha : KAMOverheadStep st2 st3 := .access [] rfl
      have h3n' : KAMStepN (3 * (n + 1)) st0 ⟨cI, [], []⟩ := by
        have harith : 3 * (n + 1) = (3 * n + 1) + 1 + 1 := by omega
        rw [harith]
        exact .succ hp.toKAMStep (.succ hg.toKAMStep (.succ ha.toKAMStep h3n))
      have hgr' : KAMStepGrabs (n + 1) st0 ⟨cI, [], []⟩ :=
        .overhead hp (.grab hg (.overhead ha hgr))
      have hmax' : KAMStepMaxStack 1 st0 ⟨cI, [], []⟩ :=
        .head (by simp [st0, initKAM]) hp.toKAMStep
          (.head (by simp [st1]) hg.toKAMStep
            (.head (by simp [st2]) ha.toKAMStep hmax))
      exact ⟨h3n', hgr', hmax'⟩

/-- Wrap a body in `n` nested `λ`-abstractions. -/
def nLams : Nat → KTerm → KTerm
  | 0, body => body
  | n + 1, body => .lam (nLams n body)

/-- Apply a term `f` left-associatively to `n` copies of argument `a`. -/
def applyNTimes (f : KTerm) : Nat → KTerm → KTerm
  | 0, _ => f
  | n + 1, a => .app (applyNTimes f n a) a

/-- Wide left-nested application spine `wideSpine n := ((λ^n. I) I ... I)` requiring `n` stack
frames before the first `Grab` fires. -/
def wideSpine (n : Nat) : KTerm :=
  applyNTimes (nLams n cI) n cI

/-- `nLams n cI` is well-scoped at every scope depth `k`. -/
theorem nLams_cI_wellScoped (n k : Nat) : (nLams n cI).WellScoped k := by
  induction n generalizing k with
  | zero => exact Nat.zero_lt_succ k
  | succ n ih => exact ih (k + 1)

/-- Every `wideSpine n` is closed. -/
theorem wideSpine_closed (n : Nat) : (wideSpine n).Closed := by
  have haux : ∀ m : Nat, (applyNTimes (nLams n cI) m cI).Closed := by
    intro m
    induction m with
    | zero => exact nLams_cI_wellScoped n 0
    | succ m ih => exact ⟨ih, by decide⟩
  exact haux n

/-- Pushing `m` arguments from `applyNTimes f m cI` onto stack `s` lands at `(f, [], replicate m cI ++ s)`. -/
theorem kam_push_applyNTimes (f : KTerm) (m : Nat) (s : Stack) :
    KAMStepStar ⟨applyNTimes f m cI, [], s⟩
      ⟨f, [], List.replicate m (.mk cI []) ++ s⟩ := by
  induction m generalizing s with
  | zero =>
      exact .refl _
  | succ m ih =>
      have h1 : KAMStep ⟨.app (applyNTimes f m cI) cI, [], s⟩
          ⟨applyNTimes f m cI, [], .mk cI [] :: s⟩ :=
        .push (applyNTimes f m cI) cI [] s
      have hrest := ih (.mk cI [] :: s)
      have hrep : List.replicate m (.mk cI []) ++ .mk cI [] :: s =
          List.replicate (m + 1) (.mk cI []) ++ s := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [hrep] at hrest
      exact .head h1 hrest

/-- Grabbing `m` stacked arguments into `nLams m cI` reaches `(cI, replicate m cI ++ e, [])`. -/
theorem kam_grab_nLams (m : Nat) (e : Env) :
    KAMStepStar ⟨nLams m cI, e, List.replicate m (.mk cI [])⟩
      ⟨cI, List.replicate m (.mk cI []) ++ e, []⟩ := by
  induction m generalizing e with
  | zero =>
      exact .refl _
  | succ m ih =>
      have h1 : KAMStep
          ⟨.lam (nLams m cI), e, .mk cI [] :: List.replicate m (.mk cI [])⟩
          ⟨nLams m cI, .mk cI [] :: e, List.replicate m (.mk cI [])⟩ :=
        .grab (nLams m cI) e (.mk cI []) (List.replicate m (.mk cI []))
      have hrest := ih (.mk cI [] :: e)
      have hrep : List.replicate m (.mk cI []) ++ .mk cI [] :: e =
          List.replicate (m + 1) (.mk cI []) ++ e := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [hrep] at hrest
      exact .head h1 hrest

/-- Lift `KAMReachesStackDepth` across a prepended `KAMStepStar` prefix. -/
theorem KAMReachesStackDepth.prependStar {d : Nat} {st₁ st₂ st₃ : KAMState}
    (hpre : KAMStepStar st₁ st₂) (hreach : KAMReachesStackDepth d st₂ st₃) :
    KAMReachesStackDepth d st₁ st₃ := by
  induction hpre with
  | refl _ => exact hreach
  | head hstep _ ih => exact .step hstep (ih hreach)

/-- **Linear Stack-Depth Lower Bound on `wideSpine n` (`wideSpine_linear_stack`):**
`wideSpine n` halts at `(cI, replicate n ⟨cI, []⟩, [])` (readback `cI`) while reaching argument
stack depth `n`. -/
theorem wideSpine_linear_stack (n : Nat) :
    KAMStepStar (initKAM (wideSpine n)) ⟨cI, List.replicate n (.mk cI []), []⟩ ∧
    readbackState ⟨cI, List.replicate n (.mk cI []), []⟩ = cI ∧
    KAMReachesStackDepth n (initKAM (wideSpine n)) ⟨cI, List.replicate n (.mk cI []), []⟩ := by
  have hpush : KAMStepStar (initKAM (wideSpine n))
      ⟨nLams n cI, [], List.replicate n (.mk cI [])⟩ := by
    simpa [initKAM, wideSpine] using kam_push_applyNTimes (nLams n cI) n []
  have hgrab : KAMStepStar ⟨nLams n cI, [], List.replicate n (.mk cI [])⟩
      ⟨cI, List.replicate n (.mk cI []), []⟩ := by
    simpa using kam_grab_nLams n []
  have hreach_mid : KAMReachesStackDepth n
      ⟨nLams n cI, [], List.replicate n (.mk cI [])⟩
      ⟨cI, List.replicate n (.mk cI []), []⟩ :=
    .here (by simp) hgrab
  exact ⟨hpush.trans hgrab, rfl, hreach_mid.prependStar hpush⟩

/-- **Flagship Theorem 2 Bundle (`krivine07_flagship_non_strictness_and_stack_bound`):**
Unites:
1. Lazy non-strictness separation on `(λx. λy. y) Ω` (`O(1)` `2`-transition `KAM` halting vs. CBV
   divergence) and `K v Ω`,
2. Constant-stack (`≤ 1`) infinite tail-loop execution of `Ω`,
3. Sharp `O(1)` vs. `Ω(n)` stack-space separation between terminating `tailChain n` and
   `wideSpine (n + 1)` both evaluating to WHNF `λy. y`. -/
theorem krivine07_flagship_non_strictness_and_stack_bound :
    (KAMStepN 2 (initKAM lazySepTerm) ⟨cI, [.mk omegaTerm []], []⟩ ∧
      readbackState ⟨cI, [.mk omegaTerm []], []⟩ = cI ∧
      CBNBigStep lazySepTerm cI ∧
      CBVInfiniteRun lazySepTerm ∧
      ¬ CBVHalts lazySepTerm) ∧
    (KAMInfiniteRun (initKAM omegaTerm) ∧
      ∀ n : Nat, (kamIter n (initKAM omegaTerm)).stack.length ≤ 1) ∧
    (∀ n : Nat,
      KAMStepMaxStack 1 (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
      KAMReachesStackDepth (n + 1) (initKAM (wideSpine (n + 1)))
        ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩ ∧
      ¬ KAMStepMaxStack n (initKAM (wideSpine (n + 1)))
        ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩) := by
  refine ⟨⟨lazySep_kam_halts.1, lazySep_kam_halts.2.2.1, lazySep_kam_halts.2.2.2,
      lazySep_cbv_diverges.2.1, lazySep_cbv_diverges.2.2⟩,
    ⟨omega_kam_const_stack.1, omega_kam_const_stack.2.1⟩, ?_⟩
  intro n
  have hwide := wideSpine_linear_stack (n + 1)
  exact ⟨(tailChain_const_stack n).2.2, hwide.2.2,
    kamReachesStackDepth_not_maxStack rfl hwide.2.2⟩

/-! ## Section 3: Flagship Theorem 3 — Concrete `rfl`/`decide` Execution Traces -/

/-- Run `kamRun` for `fuel` steps from `initKAM t` and read back the halted state if it converged. -/
def kamEvalReadback (fuel : Nat) (t : KTerm) : Option KTerm :=
  (kamRun fuel (initKAM t)).map readbackState

/-- Soundness of `kamEvalReadback`: if `kamEvalReadback fuel t = some (.lam u)` for closed `t`,
then both the `KAM` halts with readback `λ. u` and `CBNBigStep t (.lam u)` holds. -/
theorem kamEvalReadback_sound {fuel : Nat} {t u : KTerm}
    (ht : t.Closed) (h : kamEvalReadback fuel t = some (.lam u)) :
    (∃ st : KAMState, KAMStepStar (initKAM t) st ∧ kamStepFn st = none ∧
      readbackState st = .lam u) ∧
    CBNBigStep t (.lam u) := by
  simp only [kamEvalReadback] at h
  cases hrun : kamRun fuel (initKAM t) with
  | none => simp [hrun] at h
  | some st =>
      simp only [hrun, Option.map_some, Option.some.injEq] at h
      rcases kamRun_sound hrun with ⟨hstar, hhalt⟩
      have heval : CBNBigStep t (.lam u) :=
        (kam_halted_iff_cbnBigStep ht).mpr ⟨st, hstar, hhalt, h⟩
      exact ⟨⟨st, hstar, hhalt, h⟩, heval⟩

/-! ### Church Booleans -/

/-- Church Boolean `true := λt. λf. t`. -/
def cTrue : KTerm := cK

/-- Church Boolean `false := λt. λf. f`. -/
def cFalse : KTerm := cKI

/-- Church Boolean negation `not := λb. b false true`. -/
def cNot : KTerm := .lam (.app (.app (.var 0) cFalse) cTrue)

/-- Church Boolean conjunction `and := λa. λb. a b false`. -/
def cAnd : KTerm := .lam (.lam (.app (.app (.var 1) (.var 0)) cFalse))

/-- Church Boolean disjunction `or := λa. λb. a true b`. -/
def cOr : KTerm := .lam (.lam (.app (.app (.var 1) cTrue) (.var 0)))

/-- Verified `rfl` `KAM` execution traces for Church Booleans and lazy conditional branching. -/
theorem kam_trace_church_booleans :
    kamEvalReadback 20 (.app cNot cTrue) = some cFalse ∧
    kamEvalReadback 20 (.app cNot cFalse) = some cTrue ∧
    kamEvalReadback 20 (.app (.app cAnd cTrue) cTrue) = some cTrue ∧
    kamEvalReadback 20 (.app (.app cAnd cTrue) cFalse) = some cFalse ∧
    kamEvalReadback 20 (.app (.app cOr cFalse) cTrue) = some cTrue ∧
    kamEvalReadback 20 (.app (.app cOr cFalse) cFalse) = some cFalse ∧
    kamEvalReadback 20 (.app (.app cTrue cI) omegaTerm) = some cI ∧
    kamEvalReadback 20 (.app (.app cFalse omegaTerm) cI) = some cI :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Church Numerals and Exact Linear-Time Scott-Numeral Observers -/

/-- Apply variable `1` `n` times to variable `0` (body of Church numeral `n`). -/
def cNumBody : Nat → KTerm
  | 0 => .var 0
  | n + 1 => .app (.var 1) (cNumBody n)

/-- Church numeral `n := λf. λx. f^n x`. -/
def cNum (n : Nat) : KTerm := .lam (.lam (cNumBody n))

/-- Church addition `add := λm. λn. λf. λx. m f (n f x)`. -/
def cAdd : KTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))

/-- Church multiplication `mul := λm. λn. λf. λx. m (n f) x`. -/
def cMul : KTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var 3) (.app (.var 2) (.var 1))) (.var 0)))))

/-- Scott zero `scottZero := λz. λs. z`. -/
def scottZero : KTerm := .lam (.lam (.var 1))

/-- Scott successor `scottSucc := λn. λz. λs. s n`. -/
def scottSucc : KTerm := .lam (.lam (.lam (.app (.var 0) (.var 2))))

/-- Concrete Scott numeral `n`. -/
def scottNum : Nat → KTerm
  | 0 => scottZero
  | n + 1 => .app scottSucc (scottNum n)

/-- Convert any Church numeral `m` to its Scott numeral by applying `m scottSucc scottZero`. -/
def churchToScott (m : KTerm) : KTerm :=
  .app (.app m scottSucc) scottZero

/-- Exact WHNF equality observer `scottIs k m`: peels `k` Scott successors linearly in `O(k)`
`KAM` steps, returning `cTrue` iff `m` represents exactly `k` and `cFalse` otherwise. -/
def scottIs : Nat → KTerm → KTerm
  | 0, m => .app (.app m cTrue) (.lam cFalse)
  | k + 1, m => .app (.app m cFalse) (.lam (scottIs k (.var 0)))

/-- Verified `rfl` `KAM` execution traces for Church arithmetic (`add 2 3 = 5`, `mul 2 3 = 6`),
including exact positive match and adjacent negative (`k - 1`, `k + 1`) separation witnesses. -/
theorem kam_trace_church_arithmetic :
    kamEvalReadback 120 (scottIs 5 (churchToScott (.app (.app cAdd (cNum 2)) (cNum 3)))) =
      some cTrue ∧
    kamEvalReadback 120 (scottIs 4 (churchToScott (.app (.app cAdd (cNum 2)) (cNum 3)))) =
      some cFalse ∧
    kamEvalReadback 120 (scottIs 6 (churchToScott (.app (.app cAdd (cNum 2)) (cNum 3)))) =
      some cFalse ∧
    kamEvalReadback 160 (scottIs 6 (churchToScott (.app (.app cMul (cNum 2)) (cNum 3)))) =
      some cTrue ∧
    kamEvalReadback 160 (scottIs 5 (churchToScott (.app (.app cMul (cNum 2)) (cNum 3)))) =
      some cFalse ∧
    kamEvalReadback 160 (scottIs 7 (churchToScott (.app (.app cMul (cNum 2)) (cNum 3)))) =
      some cFalse :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verified `rfl` `KAM` execution trace for `K v Ω` and exact step counts via `kamRunCount`. -/
theorem kam_trace_K_v_omega :
    kamEvalReadback 10 (.app (.app cK cI) omegaTerm) = some cI ∧
    kamEvalReadback 10 (.app (.app cK cTrue) omegaTerm) = some cTrue ∧
    (kamRunCount 10 (initKAM lazySepTerm)).map Prod.snd = some 2 ∧
    (kamRunCount 10 (initKAM (.app (.app cK cI) omegaTerm))).map Prod.snd = some 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Curry's Fixed-Point Combinator `Y`: CBN Unfolding vs. CBV Divergence -/

/-- Half-term `yHalf f := λx. f (x x)` used in Curry's fixed-point combinator `Y`. -/
def yHalf (f : KTerm) : KTerm :=
  .lam (.app f (.app (.var 0) (.var 0)))

/-- Curry's call-by-name fixed-point combinator `Y := λf. (λx. f (x x)) (λx. f (x x))`. -/
def cY : KTerm :=
  .lam (.app (.lam (.app (.var 1) (.app (.var 0) (.var 0))))
    (.lam (.app (.var 1) (.app (.var 0) (.var 0)))))

/-- `cY` is closed. -/
theorem cY_closed : cY.Closed := by
  decide

/-- **Fixed-Point Unfolding Law (`cbnStepStar_yComb_unfold`):**
For every closed term `f`, `Y f` reduces in `2` weak-head `CBNStep`s to `f ((λx. f (x x)) (λx. f (x x)))`,
and the self-application kernel `ySelf f := (yHalf f) (yHalf f)` unfolds in `1` `CBNStep` to
`f (ySelf f)`. -/
theorem cbnStepStar_yComb_unfold {f : KTerm} (hf : f.Closed) :
    CBNStep (.app cY f) (.app (yHalf f) (yHalf f)) ∧
    CBNStep (.app (yHalf f) (yHalf f)) (.app f (.app (yHalf f) (yHalf f))) ∧
    CBNStepN 2 (.app cY f) (.app f (.app (yHalf f) (yHalf f))) := by
  have hsub1 :
      subst0 f (.app (.lam (.app (.var 1) (.app (.var 0) (.var 0))))
        (.lam (.app (.var 1) (.app (.var 0) (.var 0))))) =
      .app (yHalf f) (yHalf f) := by
    simp [subst0, substOne, shift_closed hf, yHalf]
  have hsub2 :
      subst0 (yHalf f) (.app f (.app (.var 0) (.var 0))) =
      .app f (.app (yHalf f) (yHalf f)) := by
    simp [subst0, substOne, substOne_closed hf, shift_zero]
  have h1 : CBNStep (.app cY f) (.app (yHalf f) (yHalf f)) := by
    rw [← hsub1]
    exact .beta _ f
  have h2 : CBNStep (.app (yHalf f) (yHalf f)) (.app f (.app (yHalf f) (yHalf f))) := by
    rw [← hsub2]
    exact .beta _ (yHalf f)
  exact ⟨h1, h2, .succ h1 (.succ h2 (.zero _))⟩

/-- Auxiliary lemma: `yHalf v (yHalf v)` has no `CBVBigStep` derivation for any closed `v`. -/
theorem ySelf_no_cbvBigStep {v : KTerm} (hv : v.Closed) :
    ¬ ∃ w : KTerm, CBVBigStep (.app (yHalf v) (yHalf v)) w := by
  have hsub : subst0 (yHalf v) (.app v (.app (.var 0) (.var 0))) =
      .app v (.app (yHalf v) (yHalf v)) := by
    simp [subst0, substOne, substOne_closed hv, shift_zero]
  have hrec : ∀ {t u : KTerm}, CBVBigStep t u →
      t ≠ .app (yHalf v) (yHalf v) ∧ t ≠ .app v (.app (yHalf v) (yHalf v)) := by
    intro t u h
    induction h with
    | lam _ =>
        exact ⟨(by intro hne; cases hne), (by intro hne; cases hne)⟩
    | @app f₁ a₁ b₁ v₁ w₁ hf₁ ha₁ hb₁ _ iha₁ ihb₁ =>
        refine ⟨?_, ?_⟩
        · intro h1
          injection h1 with h1f h1a
          subst h1f
          subst h1a
          cases hf₁
          cases ha₁
          exact ihb₁.2 hsub
        · intro h2
          injection h2 with _ h2a
          exact iha₁.1 h2a
  rintro ⟨w, heval⟩
  exact (hrec heval).1 rfl

/-- **CBV Divergence of Curry's `Y` (`yComb_cbv_diverges`):**
For every closed term `f`, `Y f` diverges under call-by-value `CBVBigStep` (even when `f = λr. I`),
whereas the `KAM` lazily unfolds `Y` on demand. -/
theorem yComb_cbv_diverges {f : KTerm} (hf : f.Closed) : ¬ CBVHalts (.app cY f) := by
  rintro ⟨u, heval⟩
  cases heval with
  | @app _ _ _ vb _ hfY ha hb =>
      cases hfY
      have hva_cl : (KTerm.lam vb).Closed := cbvBigStep_closed hf ha
      have hsub :
          subst0 (.lam vb) (.app (.lam (.app (.var 1) (.app (.var 0) (.var 0))))
            (.lam (.app (.var 1) (.app (.var 0) (.var 0))))) =
          .app (yHalf (.lam vb)) (yHalf (.lam vb)) := by
        simp [subst0, substOne, shift_closed hva_cl, yHalf]
      rw [hsub] at hb
      exact ySelf_no_cbvBigStep hva_cl ⟨.lam u, hb⟩

/-- Recursive Scott-numeral countdown functional `λself. λn. n true (λp. self p)`. -/
def scottCountdownBody : KTerm :=
  .lam (.lam (.app (.app (.var 0) cTrue) (.lam (.app (.var 2) (.var 0)))))

/-- Verified `rfl` `KAM` execution traces for Curry's fixed-point combinator `Y`:
1. `Y (λr. I)` halts at `I` in exact `7` `KAM` transitions (while diverging under CBV).
2. `Y scottCountdownBody (scottNum 3)` unfolds `Y` recursively across `3 → 2 → 1 → 0` and halts
   at `cTrue` in `KAM`. -/
theorem kam_trace_fixed_point_unfolding :
    kamEvalReadback 20 (.app cY (.lam cI)) = some cI ∧
    (kamRunCount 20 (initKAM (.app cY (.lam cI)))).map Prod.snd = some 7 ∧
    kamEvalReadback 120 (.app (.app cY scottCountdownBody) (scottNum 3)) = some cTrue ∧
    ¬ CBVHalts (.app cY (.lam cI)) :=
  ⟨rfl, rfl, rfl, yComb_cbv_diverges (by decide)⟩

/-- **Flagship Theorem 3 Bundle (`krivine07_flagship_concrete_traces`):**
Collects all kernel-verified `rfl` `KAM` execution traces (Church Booleans, Church arithmetic
`add 2 3 = 5` and `mul 2 3 = 6`, `K v Ω`, and fixed-point combinator `Y` unfolding). -/
theorem krivine07_flagship_concrete_traces :
    (kamEvalReadback 20 (.app cNot cTrue) = some cFalse ∧
      kamEvalReadback 20 (.app (.app cAnd cTrue) cFalse) = some cFalse ∧
      kamEvalReadback 20 (.app (.app cOr cFalse) cTrue) = some cTrue ∧
      kamEvalReadback 20 (.app (.app cTrue cI) omegaTerm) = some cI) ∧
    (kamEvalReadback 120 (scottIs 5 (churchToScott (.app (.app cAdd (cNum 2)) (cNum 3)))) =
        some cTrue ∧
      kamEvalReadback 160 (scottIs 6 (churchToScott (.app (.app cMul (cNum 2)) (cNum 3)))) =
        some cTrue) ∧
    (kamEvalReadback 10 (.app (.app cK cI) omegaTerm) = some cI ∧
      (kamRunCount 10 (initKAM (.app (.app cK cI) omegaTerm))).map Prod.snd = some 5) ∧
    (kamEvalReadback 20 (.app cY (.lam cI)) = some cI ∧
      kamEvalReadback 120 (.app (.app cY scottCountdownBody) (scottNum 3)) = some cTrue) :=
  ⟨⟨kam_trace_church_booleans.1, kam_trace_church_booleans.2.2.2.1,
    kam_trace_church_booleans.2.2.2.2.1, kam_trace_church_booleans.2.2.2.2.2.2.1⟩,
   ⟨kam_trace_church_arithmetic.1, kam_trace_church_arithmetic.2.2.2.1⟩,
   ⟨kam_trace_K_v_omega.1, kam_trace_K_v_omega.2.2.2⟩,
   ⟨kam_trace_fixed_point_unfolding.1, kam_trace_fixed_point_unfolding.2.2.1⟩⟩

end PNP.Krivine07SoundnessCompletenessTheorem
