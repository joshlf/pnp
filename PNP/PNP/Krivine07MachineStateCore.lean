/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

set_option autoImplicit false

/-!
# Krivine (2007) Abstract Machine Core: De Bruijn Terms, CBN Semantics, and KAM States

This module establishes the syntactic and operational foundation for the Krivine Abstract Machine
(KAM) of Jean-Louis Krivine, *"A call-by-name lambda-calculus machine"*, *Higher-Order and Symbolic
Computation* **20**(3):199–207 (2007), `doi:10.1007/s10990-007-9018-9`.

## Contents

1. **De Bruijn Untyped `λ`-Terms (`KTerm`):**
   - Concrete inductive syntax `KTerm` (`var`, `lam`, `app`), structural size `KTerm.size`,
     well-scopedness `KTerm.WellScoped` / `KTerm.Closed`, and a certified boolean recognizer
     `KTerm.wellScopedb`.
2. **Capture-Avoiding Shifting & Simultaneous Environment Substitution:**
   - Standard de Bruijn `shift`, single-variable substitution `substOne` / `subst0`, and
     simultaneous environment substitution `substEnv`, together with scope-preservation theorems
     and the key closure-instantiation law `substOne_substEnv`.
3. **Weak-Head Normal Forms & Call-by-Name Semantics (`IsWHNF`, `CBNStep`, `CBNBigStep`):**
   - Exact characterization of weak-head normal forms (`IsAbs`, `IsNeutral`, `IsWHNF`),
     deterministic small-step weak-head call-by-name reduction (`CBNStep`, `CBNStepN`,
     `CBNStepStar`), big-step call-by-name evaluation (`CBNBigStep`), and their exact equivalence
     `cbnBigStep_iff_cbnStepStar`.
4. **Krivine Abstract Machine (`KAM`) States, Thunk Closures, Transitions, & Readback:**
   - Mutually structured thunk closures `Closure` (`⟨term, env⟩`), environments `Env`, argument
     stacks `Stack`, and machine configurations `KAMState := (term, env, stack)`.
   - Exact three-rule `KAM` transition relation `KAMStep` (`push`, `grab`, `access`), functional
     stepper `kamStepFn`, determinism `kamStep_det`, computable bounded runner `kamRun`,
     well-scopedness preservation `kamStep_wellScoped`, progress `kam_progress`, and closure/state
     readback (`readbackClosure`, `readbackEnv`, `readbackState`) into `KTerm`.

## Prior Art Credit

The Krivine abstract machine was originally introduced by Jean-Louis Krivine in 1985 and
published in canonical form in *Higher-Order and Symbolic Computation* **20**(3):199–207 (2007),
`doi:10.1007/s10990-007-9018-9`. Foundational analyses of the KAM, explicit substitutions,
overhead bounds, and functional correspondences include Curien (1991), Biernacka & Danvy (2007),
and Accattoli, Barenbaum, & Mazza (2014). The KAM and its equivalence with call-by-name
`λ`-calculus have been formalized in Coq, Agda, Isabelle/HOL, and Lean in prior proof-assistant
literature.
-/

namespace PNP.Krivine07MachineStateCore

/-! ## Section 1: De Bruijn Untyped Lambda Terms -/

/-- Untyped `λ`-calculus terms in de Bruijn index representation. -/
inductive KTerm : Type where
  -- De Bruijn variable index `n` (0 refers to the innermost enclosing binder).
  | var (n : Nat) : KTerm
  -- Anonymous `λ`-abstraction binding index `0` in `body`.
  | lam (body : KTerm) : KTerm
  -- Function application of `fn` to `arg`.
  | app (fn arg : KTerm) : KTerm
  deriving DecidableEq, Repr

/-- Structural AST size of a `KTerm`. -/
def KTerm.size : KTerm → Nat
  | .var _ => 1
  | .lam body => 1 + body.size
  | .app fn arg => 1 + fn.size + arg.size

/-- Every `KTerm` has strictly positive structural size. -/
theorem KTerm.size_pos (t : KTerm) : 0 < t.size := by
  cases t <;> simp [KTerm.size] <;> omega

/-- Well-scopedness predicate: every free de Bruijn index in `t` is strictly less than `k`. -/
def KTerm.WellScoped : Nat → KTerm → Prop
  | k, .var n => n < k
  | k, .lam body => body.WellScoped (k + 1)
  | k, .app fn arg => fn.WellScoped k ∧ arg.WellScoped k

/-- A `KTerm` is closed when it contains no free variables (`WellScoped 0`). -/
abbrev KTerm.Closed (t : KTerm) : Prop :=
  t.WellScoped 0

/-- Boolean decision procedure for `KTerm.WellScoped`. -/
def KTerm.wellScopedb : Nat → KTerm → Bool
  | k, .var n => decide (n < k)
  | k, .lam body => body.wellScopedb (k + 1)
  | k, .app fn arg => fn.wellScopedb k && arg.wellScopedb k

/-- `KTerm.wellScopedb` agrees exactly with `KTerm.WellScoped`. -/
theorem KTerm.wellScopedb_eq_true_iff (k : Nat) (t : KTerm) :
    t.wellScopedb k = true ↔ t.WellScoped k := by
  induction t generalizing k with
  | var n =>
      simp [KTerm.wellScopedb, KTerm.WellScoped]
  | lam body ih =>
      simp [KTerm.wellScopedb, KTerm.WellScoped, ih]
  | app fn arg ihf iha =>
      simp [KTerm.wellScopedb, KTerm.WellScoped, ihf, iha]

/-- Decidability instance for `KTerm.WellScoped`. -/
instance instDecidableWellScoped (k : Nat) (t : KTerm) : Decidable (t.WellScoped k) :=
  if h : t.wellScopedb k = true then
    isTrue ((KTerm.wellScopedb_eq_true_iff k t).mp h)
  else
    isFalse (fun hw => h ((KTerm.wellScopedb_eq_true_iff k t).mpr hw))

/-- Monotonicity of `KTerm.WellScoped` under scope weakening `k ≤ k'`. -/
theorem KTerm.WellScoped.mono {k k' : Nat} (hk : k ≤ k') {t : KTerm}
    (ht : t.WellScoped k) : t.WellScoped k' := by
  induction t generalizing k k' with
  | var n =>
      exact Nat.lt_of_lt_of_le ht hk
  | lam body ih =>
      exact ih (Nat.add_le_add_right hk 1) ht
  | app fn arg ihf iha =>
      exact ⟨ihf hk ht.1, iha hk ht.2⟩

/-! ## Section 2: Capture-Avoiding Shifting and Simultaneous Substitution -/

/-- Capture-avoiding de Bruijn index shift: adds `d` to every variable index `≥ c`. -/
def shift (d c : Nat) : KTerm → KTerm
  | .var n => if n < c then .var n else .var (n + d)
  | .lam body => .lam (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)

/-- Shifting by `0` leaves every term unchanged. -/
theorem shift_zero (c : Nat) (t : KTerm) : shift 0 c t = t := by
  induction t generalizing c with
  | var n =>
      simp only [shift, Nat.add_zero]
      split <;> rfl
  | lam body ih =>
      simp [shift, ih]
  | app fn arg ihf iha =>
      simp [shift, ihf, iha]

/-- Shifting above a term's scope bound leaves the term unchanged. -/
theorem shift_of_wellScoped {d c : Nat} {t : KTerm} (ht : t.WellScoped c) :
    shift d c t = t := by
  induction t generalizing c with
  | var n =>
      simp only [KTerm.WellScoped] at ht
      simp [shift, ht]
  | lam body ih =>
      simp [shift, ih ht]
  | app fn arg ihf iha =>
      simp [shift, ihf ht.1, iha ht.2]

/-- Shifting a closed term by any offset and cutoff is the identity. -/
theorem shift_closed {d c : Nat} {t : KTerm} (ht : t.Closed) :
    shift d c t = t :=
  shift_of_wellScoped (ht.mono (Nat.zero_le c))

/-- Shifting preserves well-scopedness with scope increased by `d`. -/
theorem shift_wellScoped {d c n : Nat} {t : KTerm} (ht : t.WellScoped n) :
    (shift d c t).WellScoped (n + d) := by
  induction t generalizing c n with
  | var m =>
      simp only [shift]
      split
      · simp only [KTerm.WellScoped]
        exact Nat.lt_of_lt_of_le ht (Nat.le_add_right n d)
      · simp only [KTerm.WellScoped]
        exact Nat.add_lt_add_right ht d
  | lam body ih =>
      have h' : (shift d (c + 1) body).WellScoped ((n + 1) + d) := ih ht
      have heq : (n + 1) + d = (n + d) + 1 := by omega
      rw [heq] at h'
      exact h'
  | app fn arg ihf iha =>
      exact ⟨ihf ht.1, iha ht.2⟩

/-- Single-variable capture-avoiding substitution replacing de Bruijn index `k` by `u` and
decrementing all free indices strictly above `k`. -/
def substOne (k : Nat) (u : KTerm) : KTerm → KTerm
  | .var n =>
      if n < k then .var n
      else if n = k then shift k 0 u
      else .var (n - 1)
  | .lam body => .lam (substOne (k + 1) u body)
  | .app fn arg => .app (substOne k u fn) (substOne k u arg)

/-- Top-level `β`-substitution `b[u / 0]`, replacing variable `0` in `b` with `u`. -/
def subst0 (u b : KTerm) : KTerm :=
  substOne 0 u b

/-- Substituting at index `k` into a term well-scoped below `k` is a no-op. -/
theorem substOne_of_wellScoped {k : Nat} {u t : KTerm} (ht : t.WellScoped k) :
    substOne k u t = t := by
  induction t generalizing k with
  | var n =>
      simp only [KTerm.WellScoped] at ht
      simp [substOne, ht]
  | lam body ih =>
      simp [substOne, ih ht]
  | app fn arg ihf iha =>
      simp [substOne, ihf ht.1, iha ht.2]

/-- Substituting into a closed term leaves it unchanged. -/
theorem substOne_closed {k : Nat} {u t : KTerm} (ht : t.Closed) :
    substOne k u t = t :=
  substOne_of_wellScoped (ht.mono (Nat.zero_le k))

/-- Single-variable substitution preserves well-scopedness when substituting a closed term. -/
theorem substOne_wellScoped_closed {k n : Nat} {u t : KTerm}
    (hu : u.Closed) (hk : k ≤ n) (ht : t.WellScoped (n + 1)) :
    (substOne k u t).WellScoped n := by
  induction t generalizing k n with
  | var m =>
      simp only [substOne]
      split
      · rename_i hlt
        simp only [KTerm.WellScoped]
        omega
      · split
        · rw [shift_closed hu]
          exact hu.mono (Nat.zero_le n)
        · rename_i hge hne
          simp only [KTerm.WellScoped] at ht ⊢
          omega
  | lam body ih =>
      exact ih (Nat.add_le_add_right hk 1) ht
  | app fn arg ihf iha =>
      exact ⟨ihf hk ht.1, iha hk ht.2⟩

/-- Top-level `β`-substitution of a closed argument into a depth-1 body yields a closed term. -/
theorem subst0_closed {u b : KTerm} (hu : u.Closed) (hb : b.WellScoped 1) :
    (subst0 u b).Closed :=
  substOne_wellScoped_closed hu (Nat.le_refl 0) hb

/-- Simultaneous substitution of an environment list `e : List KTerm` starting at binder depth `k`:
indices `n < k` remain bound, indices `k ≤ n < k + e.length` are replaced by `shift k 0 e[n - k]`,
and indices `n ≥ k + e.length` are shifted down by `e.length`. -/
def substEnv (k : Nat) (e : List KTerm) : KTerm → KTerm
  | .var n =>
      if n < k then .var n
      else match e[n - k]? with
        | some v => shift k 0 v
        | none => .var (n - e.length)
  | .lam body => .lam (substEnv (k + 1) e body)
  | .app fn arg => .app (substEnv k e fn) (substEnv k e arg)

/-- Simultaneous substitution with the empty environment is the identity on all terms. -/
theorem substEnv_nil (k : Nat) (t : KTerm) : substEnv k [] t = t := by
  induction t generalizing k with
  | var n =>
      simp only [substEnv]
      split
      · rfl
      · simp
  | lam body ih =>
      simp [substEnv, ih]
  | app fn arg ihf iha =>
      simp [substEnv, ihf, iha]

/-- Simultaneous substitution of closed terms eliminates `e.length` free variables from scope. -/
theorem substEnv_wellScoped {k : Nat} {e : List KTerm} {t : KTerm}
    (he : ∀ v ∈ e, v.Closed) (ht : t.WellScoped (k + e.length)) :
    (substEnv k e t).WellScoped k := by
  induction t generalizing k with
  | var n =>
      simp only [substEnv]
      split
      · rename_i hlt
        exact hlt
      · rename_i hge
        have hidx : n - k < e.length := by
          simp only [KTerm.WellScoped] at ht
          omega
        have hget : e[n - k]? = some e[n - k] := List.getElem?_eq_getElem hidx
        rw [hget]
        dsimp only
        have hv : e[n - k].Closed := he _ (List.getElem_mem hidx)
        rw [shift_closed hv]
        exact hv.mono (Nat.zero_le k)
  | lam body ih =>
      have ht' : body.WellScoped ((k + 1) + e.length) := by
        have heq : (k + e.length) + 1 = (k + 1) + e.length := by omega
        rw [← heq]
        exact ht
      exact ih ht'
  | app fn arg ihf iha =>
      exact ⟨ihf ht.1, iha ht.2⟩

/-- **Closure-Instantiation Law (`substOne_substEnv`):**
Substituting a term `u` at depth `k` after substituting a closed environment `e` at depth `k + 1`
equals simultaneously substituting the extended environment `u :: e` at depth `k`. -/
theorem substOne_substEnv {u : KTerm} {e : List KTerm}
    (he : ∀ v ∈ e, v.Closed) (k : Nat) (t : KTerm) :
    substOne k u (substEnv (k + 1) e t) = substEnv k (u :: e) t := by
  induction t generalizing k with
  | var n =>
      simp only [substEnv]
      by_cases hlt : n < k
      · have hlt1 : n < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt1, substOne]
      · by_cases heq : n = k
        · subst heq
          have hlt1 : n < n + 1 := Nat.lt_succ_self n
          simp [hlt, hlt1, substOne]
        · have hgt : k < n := by omega
          have hnot1 : ¬ (n < k + 1) := by omega
          have hnk : n - k = (n - (k + 1)) + 1 := by omega
          simp only [hlt, hnot1, ↓reduceIte, hnk, List.getElem?_cons_succ]
          cases hget : e[n - (k + 1)]? with
          | none =>
              have hlen : e.length ≤ n - (k + 1) := List.getElem?_eq_none_iff.mp hget
              have hsub1 : ¬ (n - e.length < k) := by omega
              have hsub2 : n - e.length ≠ k := by omega
              have hsub3 : n - e.length - 1 = n - (e.length + 1) := by omega
              simp [substOne, hsub1, hsub2, hsub3]
          | some v =>
              dsimp only
              have hvmem : v ∈ e := List.mem_of_getElem? hget
              have hv : v.Closed := he v hvmem
              rw [shift_closed hv, substOne_closed hv, shift_closed hv]
  | lam body ih =>
      simp only [substEnv, substOne]
      rw [ih (k + 1)]
  | app fn arg ihf iha =>
      simp only [substEnv, substOne]
      rw [ihf k, iha k]

/-- Top-level specialization of `substOne_substEnv` at binder depth `0`. -/
theorem subst0_substEnv {u : KTerm} {e : List KTerm}
    (he : ∀ v ∈ e, v.Closed) (b : KTerm) :
    subst0 u (substEnv 1 e b) = substEnv 0 (u :: e) b :=
  substOne_substEnv he 0 b

/-! ## Section 3: Weak-Head Normal Forms and Call-by-Name Semantics -/

/-- Predicate asserting that a `KTerm` is a `λ`-abstraction. -/
def IsAbs : KTerm → Prop
  | .lam _ => True
  | _ => False

/-- Predicate asserting that a `KTerm` is a neutral spine `var n t₁ ... tₖ`. -/
def IsNeutral : KTerm → Prop
  | .var _ => True
  | .app fn _ => IsNeutral fn
  | .lam _ => False

/-- Weak-head normal form predicate: either a `λ`-abstraction or a neutral application spine. -/
def IsWHNF (t : KTerm) : Prop :=
  IsAbs t ∨ IsNeutral t

/-- Closed terms cannot be neutral, because neutral spines have a free head variable. -/
theorem not_isNeutral_of_closed {t : KTerm} (ht : t.Closed) : ¬ IsNeutral t := by
  induction t with
  | var n =>
      simp [KTerm.Closed, KTerm.WellScoped] at ht
  | lam _ =>
      simp [IsNeutral]
  | app fn _ ihf _ =>
      intro hn
      exact ihf ht.1 hn

/-- On closed terms, weak-head normal forms are precisely `λ`-abstractions. -/
theorem isWHNF_closed_iff {t : KTerm} (ht : t.Closed) :
    IsWHNF t ↔ ∃ b : KTerm, t = .lam b := by
  constructor
  · intro h
    cases h with
    | inl habs =>
        cases t with
        | lam b => exact ⟨b, rfl⟩
        | var _ => simp [IsAbs] at habs
        | app _ _ => simp [IsAbs] at habs
    | inr hneu =>
        exact False.elim (not_isNeutral_of_closed ht hneu)
  · rintro ⟨b, rfl⟩
    exact Or.inl trivial

/-- Deterministic one-step weak-head call-by-name reduction `CBNStep`. -/
inductive CBNStep : KTerm → KTerm → Prop where
  -- Head `β`-redex contraction `(λ. b) a → b[a / 0]` without evaluating `a`.
  | beta (b a : KTerm) : CBNStep (.app (.lam b) a) (subst0 a b)
  -- Left-congruence reducing the function position of an application.
  | appL {f f' : KTerm} (a : KTerm) : CBNStep f f' → CBNStep (.app f a) (.app f' a)

/-- `CBNStep` is deterministic: every term has at most one weak-head CBN successor. -/
theorem cbnStep_det {t t₁ t₂ : KTerm} (h₁ : CBNStep t t₁) (h₂ : CBNStep t t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | beta b a =>
      cases h₂ with
      | beta => rfl
      | appL _ hlam => cases hlam
  | appL a hff' ih =>
      cases h₂ with
      | beta => cases hff'
      | appL _ hff'' =>
          rw [ih hff'']

/-- Neutral terms cannot take a `CBNStep`. -/
theorem not_cbnStep_of_isNeutral {t : KTerm} (hn : IsNeutral t) {t' : KTerm} :
    ¬ CBNStep t t' := by
  induction t generalizing t' with
  | var _ =>
      intro h
      cases h
  | lam _ =>
      simp [IsNeutral] at hn
  | app fn _ ihf _ =>
      intro h
      cases h with
      | beta => simp [IsNeutral] at hn
      | appL _ hstep => exact ihf hn hstep

/-- Weak-head normal forms are irreducible under `CBNStep`. -/
theorem not_cbnStep_of_isWHNF {t : KTerm} (hw : IsWHNF t) {t' : KTerm} :
    ¬ CBNStep t t' := by
  cases hw with
  | inl habs =>
      cases t with
      | lam _ =>
          intro h
          cases h
      | var _ => simp [IsAbs] at habs
      | app _ _ => simp [IsAbs] at habs
  | inr hneu =>
      exact not_cbnStep_of_isNeutral hneu

/-- Every `KTerm` is either a weak-head normal form or can take a `CBNStep`. -/
theorem isWHNF_or_cbnStep (t : KTerm) : IsWHNF t ∨ ∃ t', CBNStep t t' := by
  induction t with
  | var _ =>
      exact Or.inl (Or.inr trivial)
  | lam _ =>
      exact Or.inl (Or.inl trivial)
  | app fn arg ihf _ =>
      cases ihf with
      | inl hwf =>
          cases hwf with
          | inl habs =>
              cases fn with
              | lam b => exact Or.inr ⟨subst0 arg b, .beta b arg⟩
              | var _ => simp [IsAbs] at habs
              | app _ _ => simp [IsAbs] at habs
          | inr hneu =>
              exact Or.inl (Or.inr hneu)
      | inr hstep =>
          rcases hstep with ⟨fn', hfn'⟩
          exact Or.inr ⟨.app fn' arg, .appL arg hfn'⟩

/-- `CBNStep` preserves closedness. -/
theorem cbnStep_closed {t t' : KTerm} (ht : t.Closed) (h : CBNStep t t') : t'.Closed := by
  induction h with
  | beta b a =>
      exact subst0_closed ht.2 ht.1
  | appL a _ ih =>
      exact ⟨ih ht.1, ht.2⟩

/-- Exact `n`-step weak-head call-by-name reduction `CBNStepN`. -/
inductive CBNStepN : Nat → KTerm → KTerm → Prop where
  -- Zero `CBNStep` transitions.
  | zero (t : KTerm) : CBNStepN 0 t t
  -- One `CBNStep` followed by `n` more `CBNStep` transitions.
  | succ {n : Nat} {t₁ t₂ t₃ : KTerm} :
      CBNStep t₁ t₂ → CBNStepN n t₂ t₃ → CBNStepN (n + 1) t₁ t₃

/-- Reflexive-transitive closure of `CBNStep`. -/
inductive CBNStepStar : KTerm → KTerm → Prop where
  -- Zero weak-head CBN steps.
  | refl (t : KTerm) : CBNStepStar t t
  -- Prepend one `CBNStep` to a multi-step CBN reduction.
  | head {t₁ t₂ t₃ : KTerm} : CBNStep t₁ t₂ → CBNStepStar t₂ t₃ → CBNStepStar t₁ t₃

/-- Embed a single `CBNStep` into `CBNStepStar`. -/
theorem CBNStepStar.single {t₁ t₂ : KTerm} (h : CBNStep t₁ t₂) : CBNStepStar t₁ t₂ :=
  .head h (.refl t₂)

/-- Transitivity of `CBNStepStar`. -/
theorem CBNStepStar.trans {t₁ t₂ t₃ : KTerm}
    (h₁ : CBNStepStar t₁ t₂) (h₂ : CBNStepStar t₂ t₃) : CBNStepStar t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

/-- Left-application congruence for `CBNStepStar`. -/
theorem cbnStepStar_appL {f f' : KTerm} (a : KTerm) (h : CBNStepStar f f') :
    CBNStepStar (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact .head (.appL a hstep) ih

/-- Left-application congruence for `CBNStepN`. -/
theorem cbnStepN_appL {n : Nat} {f f' : KTerm} (a : KTerm) (h : CBNStepN n f f') :
    CBNStepN n (.app f a) (.app f' a) := by
  induction h with
  | zero _ => exact .zero _
  | succ hstep _ ih => exact .succ (.appL a hstep) ih

/-- Transitivity of `CBNStepN` adds step counts. -/
theorem CBNStepN.trans {n m : Nat} {t₁ t₂ t₃ : KTerm}
    (h₁ : CBNStepN n t₁ t₂) (h₂ : CBNStepN m t₂ t₃) : CBNStepN (n + m) t₁ t₃ := by
  induction h₁ with
  | zero _ =>
      simpa using h₂
  | succ hstep _ ih =>
      rw [Nat.add_right_comm]
      exact .succ hstep (ih h₂)

/-- `CBNStepStar` holds if and only if `CBNStepN n` holds for some `n : Nat`. -/
theorem cbnStepStar_iff_exists_cbnStepN {t₁ t₂ : KTerm} :
    CBNStepStar t₁ t₂ ↔ ∃ n : Nat, CBNStepN n t₁ t₂ := by
  constructor
  · intro h
    induction h with
    | refl t => exact ⟨0, .zero t⟩
    | head hstep _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n + 1, .succ hstep hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero t => exact .refl t
    | succ hstep _ ih => exact .head hstep ih

/-- `CBNStepStar` preserves closedness. -/
theorem cbnStepStar_closed {t₁ t₂ : KTerm} (ht : t₁.Closed) (h : CBNStepStar t₁ t₂) :
    t₂.Closed := by
  induction h with
  | refl _ => exact ht
  | head hstep _ ih => exact ih (cbnStep_closed ht hstep)

/-- A term reduces to at most one weak-head normal form under `CBNStepStar`. -/
theorem cbnStepStar_whnf_unique {t v₁ v₂ : KTerm}
    (h₁ : CBNStepStar t v₁) (h₂ : CBNStepStar t v₂)
    (hw₁ : IsWHNF v₁) (hw₂ : IsWHNF v₂) : v₁ = v₂ := by
  induction h₁ with
  | refl _ =>
      cases h₂ with
      | refl _ => rfl
      | head hstep _ => exact False.elim (not_cbnStep_of_isWHNF hw₁ hstep)
  | head hstep₁ _ ih =>
      cases h₂ with
      | refl _ => exact False.elim (not_cbnStep_of_isWHNF hw₂ hstep₁)
      | head hstep₂ hrest₂ =>
          have heq := cbnStep_det hstep₁ hstep₂
          subst heq
          exact ih hrest₂ hw₁

/-- Big-step weak-head call-by-name evaluation `CBNBigStep`. -/
inductive CBNBigStep : KTerm → KTerm → Prop where
  -- Any `λ`-abstraction is already a weak-head normal form.
  | lam (b : KTerm) : CBNBigStep (.lam b) (.lam b)
  -- Evaluate function `f` to `λ. b`, then lazily evaluate `b[a / 0]` without evaluating `a`.
  | app {f a b v : KTerm} :
      CBNBigStep f (.lam b) →
      CBNBigStep (subst0 a b) v →
      CBNBigStep (.app f a) v

/-- `CBNBigStep` is deterministic. -/
theorem cbnBigStep_det {t v₁ v₂ : KTerm}
    (h₁ : CBNBigStep t v₁) (h₂ : CBNBigStep t v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | lam b =>
      cases h₂
      rfl
  | app hf hb ihf ihb =>
      cases h₂ with
      | app hf₂ hb₂ =>
          have hlam := ihf hf₂
          injection hlam with hbeq
          subst hbeq
          exact ihb hb₂

/-- Every result of `CBNBigStep` is a `λ`-abstraction. -/
theorem cbnBigStep_isLam {t v : KTerm} (h : CBNBigStep t v) : ∃ b : KTerm, v = .lam b := by
  induction h with
  | lam b => exact ⟨b, rfl⟩
  | app _ _ _ ihb => exact ihb

/-- `CBNBigStep` is closed under backward `CBNStep` expansion. -/
theorem cbnBigStep_of_cbnStep {t t' v : KTerm}
    (hstep : CBNStep t t') (heval : CBNBigStep t' v) : CBNBigStep t v := by
  induction hstep generalizing v with
  | beta b a =>
      exact .app (.lam b) heval
  | appL a _ ih =>
      cases heval with
      | app hf hb =>
          exact .app (ih hf) hb

/-- **Small-Step / Big-Step Equivalence (`cbnBigStep_iff_cbnStepStar`):**
A term evaluates to `λ. u` under big-step CBN if and only if it reduces to `λ. u` under
multi-step weak-head CBN reduction. -/
theorem cbnBigStep_iff_cbnStepStar {t u : KTerm} :
    CBNBigStep t (.lam u) ↔ CBNStepStar t (.lam u) := by
  constructor
  · intro h
    generalize hv : KTerm.lam u = v at h
    induction h generalizing u with
    | lam b =>
        injection hv with heq
        subst heq
        exact .refl (.lam u)
    | @app f a b v' hf hb ihf ihb =>
        have h1 : CBNStepStar (.app f a) (.app (.lam b) a) := cbnStepStar_appL a (ihf rfl)
        have h2 : CBNStepStar (.app (.lam b) a) v' := .head (.beta b a) (ihb hv)
        exact h1.trans h2
  · intro h
    generalize hv : KTerm.lam u = v at h
    induction h generalizing u with
    | refl _ =>
        subst hv
        exact .lam u
    | head hstep _ ih =>
        exact cbnBigStep_of_cbnStep hstep (ih hv)

/-- `CBNBigStep` preserves closedness. -/
theorem cbnBigStep_closed {t v : KTerm} (ht : t.Closed) (h : CBNBigStep t v) : v.Closed := by
  rcases cbnBigStep_isLam h with ⟨u, rfl⟩
  exact cbnStepStar_closed ht (cbnBigStep_iff_cbnStepStar.mp h)

/-! ## Section 4: Krivine Abstract Machine (KAM) States, Transitions, and Readback -/

/-- A Krivine thunk closure pairing a de Bruijn `KTerm` with its delayed lexical environment. -/
inductive Closure : Type where
  -- Delayed thunk closure `⟨term, env⟩`.
  | mk (term : KTerm) (env : List Closure) : Closure

/-- A Krivine lexical environment: a list of delayed thunk closures indexed by de Bruijn depth. -/
abbrev Env := List Closure

/-- A Krivine argument stack: a list of unevaluated argument thunk closures. -/
abbrev Stack := List Closure

/-- A configuration `(term, env, stack)` of the Krivine Abstract Machine (`KAM`). -/
structure KAMState : Type where
  -- Current control term under evaluation.
  term : KTerm
  -- Current lexical environment mapping free variables of `term` to delayed closures.
  env : Env
  -- Argument stack holding unevaluated closures applied to the current term.
  stack : Stack

mutual
  /-- Structural boolean equality on thunk closures `Closure`. -/
  def Closure.beq : Closure → Closure → Bool
    | .mk t₁ e₁, .mk t₂ e₂ => decide (t₁ = t₂) && envBeq e₁ e₂

  /-- Structural boolean equality on Krivine environments `Env`. -/
  def envBeq : Env → Env → Bool
    | [], [] => true
    | c₁ :: cs₁, c₂ :: cs₂ => Closure.beq c₁ c₂ && envBeq cs₁ cs₂
    | _, _ => false
end

mutual
  /-- Soundness and completeness of `Closure.beq` with respect to propositional equality. -/
  theorem Closure.beq_iff_eq : ∀ c₁ c₂ : Closure, Closure.beq c₁ c₂ = true ↔ c₁ = c₂
    | .mk t₁ e₁, .mk t₂ e₂ => by
        simp only [Closure.beq, Bool.and_eq_true, decide_eq_true_eq, Closure.mk.injEq]
        exact and_congr Iff.rfl (envBeq_iff_eq e₁ e₂)

  /-- Soundness and completeness of `envBeq` with respect to propositional equality. -/
  theorem envBeq_iff_eq : ∀ e₁ e₂ : Env, envBeq e₁ e₂ = true ↔ e₁ = e₂
    | [], [] => by simp [envBeq]
    | [], _ :: _ => by simp [envBeq]
    | _ :: _, [] => by simp [envBeq]
    | c₁ :: cs₁, c₂ :: cs₂ => by
        simp only [envBeq, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (Closure.beq_iff_eq c₁ c₂) (envBeq_iff_eq cs₁ cs₂)
end

/-- Decidable equality instance on `Closure`. -/
instance instDecidableEqClosure : DecidableEq Closure := fun c₁ c₂ =>
  if h : Closure.beq c₁ c₂ = true then
    isTrue ((Closure.beq_iff_eq c₁ c₂).mp h)
  else
    isFalse (fun heq => h ((Closure.beq_iff_eq c₁ c₂).mpr heq))

/-- Decidable equality instance on `KAMState`. -/
instance instDecidableEqKAMState : DecidableEq KAMState := fun s₁ s₂ =>
  match s₁, s₂ with
  | ⟨t₁, e₁, k₁⟩, ⟨t₂, e₂, k₂⟩ =>
      if ht : t₁ = t₂ then
        if he : e₁ = e₂ then
          if hk : k₁ = k₂ then
            isTrue (by subst ht; subst he; subst hk; rfl)
          else
            isFalse (fun h => hk (by cases h; rfl))
        else
          isFalse (fun h => he (by cases h; rfl))
      else
        isFalse (fun h => ht (by cases h; rfl))

/-- Initial `KAM` configuration for evaluating a closed term `t`: `(t, [], [])`. -/
def initKAM (t : KTerm) : KAMState :=
  ⟨t, [], []⟩

/-- A `KAM` configuration is final (halted at a weak-head normal form) when its control term is a
`λ`-abstraction and its argument stack is empty. -/
def KAMState.IsFinal (st : KAMState) : Prop :=
  (∃ b : KTerm, st.term = .lam b) ∧ st.stack = []

/-- Exact three-rule transition relation `KAMStep` of the Krivine Abstract Machine:
`push` decomposes an application onto the stack, `grab` binds the top stack closure into the
environment on entering a `λ`-abstraction, and `access` dereferences a de Bruijn variable in `env`.
-/
inductive KAMStep : KAMState → KAMState → Prop where
  -- **Push:** `(f a, e, s) → (f, e, ⟨a, e⟩ :: s)`.
  | push (f a : KTerm) (e : Env) (s : Stack) :
      KAMStep ⟨.app f a, e, s⟩ ⟨f, e, .mk a e :: s⟩
  -- **Grab:** `(λ. b, e, c :: s) → (b, c :: e, s)`.
  | grab (b : KTerm) (e : Env) (c : Closure) (s : Stack) :
      KAMStep ⟨.lam b, e, c :: s⟩ ⟨b, c :: e, s⟩
  -- **Access:** `(var n, e, s) → (t', e', s)` when `e[n]? = some ⟨t', e'⟩`.
  | access {n : Nat} {e : Env} {t' : KTerm} {e' : Env} (s : Stack) :
      e[n]? = some (.mk t' e') →
      KAMStep ⟨.var n, e, s⟩ ⟨t', e', s⟩

/-- Deterministic partial transition function `kamStepFn` implementing the three `KAM` rules. -/
def kamStepFn : KAMState → Option KAMState
  | ⟨.app f a, e, s⟩ => some ⟨f, e, .mk a e :: s⟩
  | ⟨.lam b, e, c :: s⟩ => some ⟨b, c :: e, s⟩
  | ⟨.lam _, _, []⟩ => none
  | ⟨.var n, e, s⟩ =>
      match e[n]? with
      | some (.mk t' e') => some ⟨t', e', s⟩
      | none => none

/-- Exact agreement between the relational `KAMStep` and functional `kamStepFn`. -/
theorem kamStep_iff_fn {st st' : KAMState} :
    KAMStep st st' ↔ kamStepFn st = some st' := by
  constructor
  · intro h
    cases h with
    | push f a e s => rfl
    | grab b e c s => rfl
    | access s hget =>
        simp [kamStepFn, hget]
  · intro h
    rcases st with ⟨t, e, s⟩
    cases t with
    | app f a =>
        simp only [kamStepFn, Option.some.injEq] at h
        subst h
        exact .push f a e s
    | lam b =>
        cases s with
        | nil => simp [kamStepFn] at h
        | cons c s' =>
            simp only [kamStepFn, Option.some.injEq] at h
            subst h
            exact .grab b e c s'
    | var n =>
        simp only [kamStepFn] at h
        cases hget : e[n]? with
        | none => simp [hget] at h
        | some cl =>
            cases cl with
            | mk t' e' =>
                simp only [hget, Option.some.injEq] at h
                subst h
                exact .access s hget

/-- **Determinism of the `KAM` (`kamStep_det`):** every state has at most one successor. -/
theorem kamStep_det {st st₁ st₂ : KAMState}
    (h₁ : KAMStep st st₁) (h₂ : KAMStep st st₂) : st₁ = st₂ := by
  rw [kamStep_iff_fn] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Exact `n`-step `KAM` transition relation `KAMStepN`. -/
inductive KAMStepN : Nat → KAMState → KAMState → Prop where
  -- Zero `KAM` transitions.
  | zero (st : KAMState) : KAMStepN 0 st st
  -- One `KAM` transition followed by `n` more transitions.
  | succ {n : Nat} {st₁ st₂ st₃ : KAMState} :
      KAMStep st₁ st₂ → KAMStepN n st₂ st₃ → KAMStepN (n + 1) st₁ st₃

/-- Reflexive-transitive closure `KAMStepStar` of `KAMStep`. -/
inductive KAMStepStar : KAMState → KAMState → Prop where
  -- Zero `KAM` transitions.
  | refl (st : KAMState) : KAMStepStar st st
  -- Prepend one `KAM` transition.
  | head {st₁ st₂ st₃ : KAMState} :
      KAMStep st₁ st₂ → KAMStepStar st₂ st₃ → KAMStepStar st₁ st₃

/-- Embed a single `KAMStep` into `KAMStepStar`. -/
theorem KAMStepStar.single {st₁ st₂ : KAMState} (h : KAMStep st₁ st₂) :
    KAMStepStar st₁ st₂ :=
  .head h (.refl st₂)

/-- Transitivity of `KAMStepStar`. -/
theorem KAMStepStar.trans {st₁ st₂ st₃ : KAMState}
    (h₁ : KAMStepStar st₁ st₂) (h₂ : KAMStepStar st₂ st₃) : KAMStepStar st₁ st₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

/-- Transitivity of `KAMStepN` adds step counts. -/
theorem KAMStepN.trans {n m : Nat} {st₁ st₂ st₃ : KAMState}
    (h₁ : KAMStepN n st₁ st₂) (h₂ : KAMStepN m st₂ st₃) : KAMStepN (n + m) st₁ st₃ := by
  induction h₁ with
  | zero _ =>
      simpa using h₂
  | succ hstep _ ih =>
      rw [Nat.add_right_comm]
      exact .succ hstep (ih h₂)

/-- `KAMStepStar` holds if and only if `KAMStepN n` holds for some `n : Nat`. -/
theorem kamStepStar_iff_exists_kamStepN {st₁ st₂ : KAMState} :
    KAMStepStar st₁ st₂ ↔ ∃ n : Nat, KAMStepN n st₁ st₂ := by
  constructor
  · intro h
    induction h with
    | refl st => exact ⟨0, .zero st⟩
    | head hstep _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n + 1, .succ hstep hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero st => exact .refl st
    | succ hstep _ ih => exact .head hstep ih

/-- Any `KAM` configuration reaches at most one halted state. -/
theorem kamStepStar_halted_unique {st st₁ st₂ : KAMState}
    (h₁ : KAMStepStar st st₁) (h₂ : KAMStepStar st st₂)
    (hh₁ : kamStepFn st₁ = none) (hh₂ : kamStepFn st₂ = none) : st₁ = st₂ := by
  induction h₁ with
  | refl _ =>
      cases h₂ with
      | refl _ => rfl
      | head hstep _ =>
          rw [kamStep_iff_fn] at hstep
          rw [hh₁] at hstep
          cases hstep
  | head hstep₁ _ ih =>
      cases h₂ with
      | refl _ =>
          rw [kamStep_iff_fn] at hstep₁
          rw [hh₂] at hstep₁
          cases hstep₁
      | head hstep₂ hrest₂ =>
          have heq := kamStep_det hstep₁ hstep₂
          subst heq
          exact ih hrest₂ hh₁

/-- Computable fuel-bounded `KAM` driver returning `some st_final` if the machine halts within
`fuel` steps and `none` if fuel is exhausted first. -/
def kamRun : Nat → KAMState → Option KAMState
  | 0, st =>
      match kamStepFn st with
      | none => some st
      | some _ => none
  | fuel + 1, st =>
      match kamStepFn st with
      | none => some st
      | some st' => kamRun fuel st'

/-- Soundness of the computable driver `kamRun`: any `some st'` output is reachable in
`KAMStepStar` and halted (`kamStepFn st' = none`). -/
theorem kamRun_sound {fuel : Nat} {st st' : KAMState}
    (h : kamRun fuel st = some st') :
    KAMStepStar st st' ∧ kamStepFn st' = none := by
  induction fuel generalizing st with
  | zero =>
      simp only [kamRun] at h
      cases hstep : kamStepFn st with
      | none =>
          simp only [hstep, Option.some.injEq] at h
          subst h
          exact ⟨.refl st, hstep⟩
      | some st₁ =>
          simp [hstep] at h
  | succ fuel ih =>
      simp only [kamRun] at h
      cases hstep : kamStepFn st with
      | none =>
          simp only [hstep, Option.some.injEq] at h
          subst h
          exact ⟨.refl st, hstep⟩
      | some st₁ =>
          simp only [hstep] at h
          rcases ih h with ⟨hstar, hhalt⟩
          exact ⟨.head (kamStep_iff_fn.mpr hstep) hstar, hhalt⟩

/-- Exact step-counting `KAM` execution variant returning `(finalState, stepsTaken)`. -/
def kamRunCount : Nat → KAMState → Option (KAMState × Nat)
  | 0, st =>
      match kamStepFn st with
      | none => some (st, 0)
      | some _ => none
  | fuel + 1, st =>
      match kamStepFn st with
      | none => some (st, 0)
      | some st' =>
          match kamRunCount fuel st' with
          | some (fin, n) => some (fin, n + 1)
          | none => none

/-- Soundness of `kamRunCount`: certifies exact `KAMStepN n` reachability to a halted state. -/
theorem kamRunCount_sound {fuel : Nat} {st fin : KAMState} {n : Nat}
    (h : kamRunCount fuel st = some (fin, n)) :
    KAMStepN n st fin ∧ kamStepFn fin = none := by
  induction fuel generalizing st n with
  | zero =>
      simp only [kamRunCount] at h
      cases hstep : kamStepFn st with
      | none =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨.zero st, hstep⟩
      | some _ =>
          simp [hstep] at h
  | succ fuel ih =>
      simp only [kamRunCount] at h
      cases hstep : kamStepFn st with
      | none =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨.zero st, hstep⟩
      | some st₁ =>
          simp only [hstep] at h
          cases hrec : kamRunCount fuel st₁ with
          | none => simp [hrec] at h
          | some p =>
              rcases p with ⟨fin', k⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rcases ih hrec with ⟨hsteps, hhalt⟩
              exact ⟨.succ (kamStep_iff_fn.mpr hstep) hsteps, hhalt⟩

/-! ### Well-Scopedness of Closures, Environments, Stacks, and States -/

mutual
  /-- A thunk closure `⟨t, e⟩` is well-scoped when `t` is well-scoped at `e.length` and every
  closure inside `e` is itself recursively well-scoped. -/
  def Closure.WellScoped : Closure → Prop
    | .mk t e => t.WellScoped e.length ∧ EnvWellScoped e

  /-- An environment (or stack) is well-scoped when every closure element is well-scoped. -/
  def EnvWellScoped : List Closure → Prop
    | [] => True
    | c :: cs => c.WellScoped ∧ EnvWellScoped cs
end

/-- `EnvWellScoped` holds if and only if every closure in the list is `Closure.WellScoped`. -/
theorem envWellScoped_iff_forall (cs : List Closure) :
    EnvWellScoped cs ↔ ∀ c ∈ cs, c.WellScoped := by
  induction cs with
  | nil =>
      simp [EnvWellScoped]
  | cons c cs ih =>
      simp [EnvWellScoped, ih]

/-- Lookup inside a well-scoped environment always yields a well-scoped closure. -/
theorem envWellScoped_getElem? {e : Env} {n : Nat} {c : Closure}
    (he : EnvWellScoped e) (hget : e[n]? = some c) : c.WellScoped :=
  (envWellScoped_iff_forall e).mp he c (List.mem_of_getElem? hget)

/-- A `KAMState` `(t, e, s)` is well-scoped when `t` is well-scoped in `e`, and both `e` and `s`
contain only well-scoped closures. -/
def KAMState.WellScoped (st : KAMState) : Prop :=
  st.term.WellScoped st.env.length ∧ EnvWellScoped st.env ∧ EnvWellScoped st.stack

/-- Every closed `KTerm` produces a well-scoped initial `KAM` state `(t, [], [])`. -/
theorem initKAM_wellScoped {t : KTerm} (ht : t.Closed) : (initKAM t).WellScoped :=
  ⟨ht, trivial, trivial⟩

/-- **Well-Scopedness Preservation (`kamStep_wellScoped`):** every `KAM` transition preserves
state well-scopedness. -/
theorem kamStep_wellScoped {st st' : KAMState}
    (hw : st.WellScoped) (hstep : KAMStep st st') : st'.WellScoped := by
  cases hstep with
  | push f a e s =>
      rcases hw with ⟨⟨hf, ha⟩, he, hs⟩
      exact ⟨hf, he, ⟨⟨ha, he⟩, hs⟩⟩
  | grab b e c s =>
      rcases hw with ⟨hb, he, ⟨hc, hs⟩⟩
      exact ⟨hb, ⟨hc, he⟩, hs⟩
  | access s hget =>
      rcases hw with ⟨_, he, hs⟩
      have hc : (Closure.mk _ _).WellScoped := envWellScoped_getElem? he hget
      exact ⟨hc.1, hc.2, hs⟩

/-- Multi-step `KAMStepStar` preserves state well-scopedness. -/
theorem kamStepStar_wellScoped {st st' : KAMState}
    (hw : st.WellScoped) (hstar : KAMStepStar st st') : st'.WellScoped := by
  induction hstar with
  | refl _ => exact hw
  | head hstep _ ih => exact ih (kamStep_wellScoped hw hstep)

/-- **Progress for Well-Scoped `KAM` States (`kam_progress`):**
Every well-scoped `KAM` configuration is either final (`(λ. b, e, [])`) or can take a valid
`KAMStep` (out-of-bounds `Access` never occurs). -/
theorem kam_progress {st : KAMState} (hw : st.WellScoped) :
    st.IsFinal ∨ ∃ st', KAMStep st st' := by
  rcases st with ⟨t, e, s⟩
  rcases hw with ⟨ht, _, _⟩
  cases t with
  | app f a =>
      exact Or.inr ⟨⟨f, e, .mk a e :: s⟩, .push f a e s⟩
  | lam b =>
      cases s with
      | nil => exact Or.inl ⟨⟨b, rfl⟩, rfl⟩
      | cons c s' => exact Or.inr ⟨⟨b, c :: e, s'⟩, .grab b e c s'⟩
  | var n =>
      have hlt : n < e.length := ht
      cases hget : e[n]? with
      | none =>
          rw [List.getElem?_eq_getElem hlt] at hget
          cases hget
      | some cl =>
          cases cl with
          | mk t' e' =>
              exact Or.inr ⟨⟨t', e', s⟩, .access s hget⟩

/-- On well-scoped states, halting (`kamStepFn st = none`) coincides with finality `st.IsFinal`. -/
theorem kam_halted_iff_isFinal {st : KAMState} (hw : st.WellScoped) :
    kamStepFn st = none ↔ st.IsFinal := by
  constructor
  · intro hnone
    cases kam_progress hw with
    | inl hfin => exact hfin
    | inr hstep =>
        rcases hstep with ⟨st', hst'⟩
        rw [kamStep_iff_fn] at hst'
        rw [hnone] at hst'
        cases hst'
  · rintro ⟨⟨b, hb⟩, hs⟩
    rcases st with ⟨t, e, s⟩
    simp only at hb hs
    subst hb
    subst hs
    rfl

/-! ### Closure and Machine State Readback into `KTerm` -/

mutual
  /-- Read back a thunk closure `⟨t, e⟩` into an ordinary `KTerm` by simultaneously substituting
  the recursively read-back environment `e` into `t`. -/
  def readbackClosure : Closure → KTerm
    | .mk t e => substEnv 0 (readbackEnv e) t

  /-- Read back an environment `Env` pointwise into a list of `KTerm`s. -/
  def readbackEnv : Env → List KTerm
    | [] => []
    | c :: cs => readbackClosure c :: readbackEnv cs
end

/-- Apply a list of stacked argument closures left-associatively to a head term `t`. -/
def applyStack (t : KTerm) : Stack → KTerm
  | [] => t
  | c :: s => applyStack (.app t (readbackClosure c)) s

/-- Read back a complete `KAMState` `(t, e, s)` into the corresponding `KTerm`
`readbackClosure ⟨t, e⟩ (readbackClosure c₁) ... (readbackClosure cₖ)`. -/
def readbackState (st : KAMState) : KTerm :=
  applyStack (readbackClosure (.mk st.term st.env)) st.stack

/-- `readbackEnv` preserves list length. -/
theorem readbackEnv_length (e : Env) : (readbackEnv e).length = e.length := by
  induction e with
  | nil => rfl
  | cons c cs ih => simp [readbackEnv, ih]

/-- Indexing into `readbackEnv e` corresponds to mapping `readbackClosure` over `e[n]?`. -/
theorem readbackEnv_getElem? (e : Env) (n : Nat) :
    (readbackEnv e)[n]? = (e[n]?).map readbackClosure := by
  induction e generalizing n with
  | nil =>
      simp [readbackEnv]
  | cons c cs ih =>
      cases n with
      | zero => simp [readbackEnv]
      | succ k => simp [readbackEnv, ih k]

mutual
  /-- Reading back any well-scoped thunk closure produces a closed `KTerm`. -/
  theorem readbackClosure_closed : ∀ c : Closure, c.WellScoped → (readbackClosure c).Closed
    | .mk t e, ⟨ht, he⟩ => by
        simp only [readbackClosure]
        have hlen : t.WellScoped (0 + (readbackEnv e).length) := by
          rw [Nat.zero_add, readbackEnv_length]
          exact ht
        exact substEnv_wellScoped (readbackEnv_closed e he) hlen

  /-- Every `KTerm` in the readback of a well-scoped environment is closed. -/
  theorem readbackEnv_closed : ∀ e : Env, EnvWellScoped e → ∀ v ∈ readbackEnv e, v.Closed
    | [], _, _, hv => by
        simp [readbackEnv] at hv
    | c :: cs, ⟨hc, hcs⟩, v, hv => by
        simp only [readbackEnv, List.mem_cons] at hv
        cases hv with
        | inl heq =>
            subst heq
            exact readbackClosure_closed c hc
        | inr hmem =>
            exact readbackEnv_closed cs hcs v hmem
end

/-- Applying a well-scoped argument stack to a closed head term yields a closed term. -/
theorem applyStack_closed {t : KTerm} {s : Stack}
    (ht : t.Closed) (hs : EnvWellScoped s) : (applyStack t s).Closed := by
  induction s generalizing t with
  | nil => exact ht
  | cons c s' ih =>
      exact ih ⟨ht, readbackClosure_closed c hs.1⟩ hs.2

/-- Reading back any well-scoped `KAMState` yields a closed `KTerm`. -/
theorem readbackState_closed {st : KAMState} (hw : st.WellScoped) :
    (readbackState st).Closed :=
  applyStack_closed (readbackClosure_closed (.mk st.term st.env) ⟨hw.1, hw.2.1⟩) hw.2.2

/-- Reading back the initial `KAM` state `(t, [], [])` recovers `t` identically. -/
theorem readbackState_init (t : KTerm) : readbackState (initKAM t) = t := by
  simp [readbackState, initKAM, applyStack, readbackClosure, readbackEnv, substEnv_nil]

/-- Reading back a final `KAM` state `(λ. b, e, [])` yields the `λ`-abstraction
`λ. substEnv 1 (readbackEnv e) b`. -/
theorem readbackState_final (b : KTerm) (e : Env) :
    readbackState ⟨.lam b, e, []⟩ = .lam (substEnv 1 (readbackEnv e) b) :=
  rfl

/-- Applying a non-empty stack always yields an application, never a `λ`-abstraction. -/
theorem applyStack_cons_ne_lam (t : KTerm) (c : Closure) (s : Stack) (u : KTerm) :
    applyStack t (c :: s) ≠ .lam u := by
  induction s generalizing t c with
  | nil =>
      simp [applyStack]
  | cons c' s' ih =>
      exact ih (.app t (readbackClosure c)) c'

/-- Left-congruence of `CBNStep` across an entire `KAM` argument stack `applyStack`. -/
theorem cbnStep_applyStack {t t' : KTerm} (s : Stack) (h : CBNStep t t') :
    CBNStep (applyStack t s) (applyStack t' s) := by
  induction s generalizing t t' with
  | nil => exact h
  | cons c s' ih =>
      exact ih (.appL (readbackClosure c) h)

/-- Left-congruence of `CBNStepStar` across an entire `KAM` argument stack `applyStack`. -/
theorem cbnStepStar_applyStack {t t' : KTerm} (s : Stack) (h : CBNStepStar t t') :
    CBNStepStar (applyStack t s) (applyStack t' s) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact .head (cbnStep_applyStack s hstep) ih

end PNP.Krivine07MachineStateCore
