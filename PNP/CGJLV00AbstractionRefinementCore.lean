/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Counterexample-Guided Abstraction Refinement: Existential Quotient & Preservation Core

This module formalizes the Kripke-structure, simulation, existential over-approximation,
and safety/`ACTL*` preservation foundations of Edmund Clarke, Orna Grumberg, Somesh Jha,
Yuan Lu, and Helmut Veith, *"Counterexample-Guided Abstraction Refinement"*,
*Computer Aided Verification (CAV 2000)*, LNCS 1855, pp. 154–169, 2000,
`doi:10.1007/10722167_15` (journal version *J. ACM* 50(5):752–794, 2003).

## Contents

1. **Concrete Kripke Structures, Traces, Reachability, and Safety:**
   - `KripkeSystem S AP`: general Kripke structure `M = (S, I, R, L)` over an arbitrary state
     type `S` and atomic-proposition type `AP`.
   - Finite traces (`IsPath`, `IsTrace`), reachability (`Reachable`, proved equivalent to
     `Relation.ReflTransGen M.step` from an initial state), and safety (`Safe M Bad`).
2. **Existential Over-Approximation Quotient (`existentialQuotient`) and Simulation:**
   - Given any abstraction function `h : S → A`, constructs the existential quotient
     `M_h = (A, h(I), R_h, L_h)` following Clarke–Grumberg–Long (1994) and CGJLV (2000).
   - Proves that `h` induces a transition simulation `M ⪯ M_h`, lifting every concrete finite
     trace and infinite execution path to `M_h`, and yielding the **Safety Preservation
     Theorem** `safe_of_abstract_safe : Safe M_h Bad_h → Safe M Bad` for arbitrary `h`.
   - Formalizes the universal branching-time logic `ACTL*` (`ACTLState AP`, `ACTLPath AP`) and
     proves full **`ACTL*` Preservation** under label-respecting simulations (`actlStar_preservation`)
     and existential quotients (`existentialQuotient_actlStar_preservation`).
3. **Partition Refinement Preorder & Exactness at the Discrete Partition:**
   - `Refines h' h` (`∃ proj, ∀ s, proj (h' s) = h s`) induces a chain of simulations
     `M ⪯ M_{h'} ⪯ M_h`, proving monotonicity of abstract safety under refinement
     (`safe_quotient_of_refines`).
   - When `h` is injective (the discrete partition), `M` and `M_h` satisfy bidirectional trace
     and safety exactness (`safe_quotient_iff_of_injective`).
4. **Executable Finite Kripke Structures (`FinKripke S AP`):**
   - `List`-enumerated finite Kripke structures (`states : List S`, `states_nodup`,
     `states_complete`) with canonical `Fin n` constructors (`FinKripke.ofFin`) and classical
     `Fintype` bridges (`FiniteEnum.ofFintype`).
   - Computable Boolean quotient operations (`absInit`, `absStep`, `absBad`, `activeBlocks`,
     `numBlocks`) proved strictly equivalent (`↔`) to the propositional `existentialQuotient`.

## Prior Art & Scope

Existential abstraction and simulation preservation for `ACTL*` originate with Clarke,
Grumberg, and Long (TOPLAS 1994), predicate abstraction with Graf and Saïdi (CAV 1997), and
the CEGAR refinement loop with Clarke, Grumberg, Jha, Lu, and Veith (CAV 2000; JACM 2003).
Prior interactive-theorem-prover formalizations of Kripke structures, simulations, and
abstraction-refinement frameworks include developments in Isabelle/HOL (e.g., CAVA and
abstract model-checking libraries), Coq, and Lean. The `ACTL*` semantics here evaluates
universal quantification over all infinite execution paths; safety (`Safe M Bad`) is defined
directly over all finite reachable traces without requiring totality of the transition relation.
-/

namespace PNP.CGJLV00AbstractionRefinementCore

/-! ## Section 1: Concrete Kripke Structures, Traces, Reachability, and Safety -/

/-- A Kripke / transition structure `M = (S, I, R, L)` over state space `S` and atomic
propositions `AP`. -/
structure KripkeSystem (S AP : Type) where
  -- Initial state predicate `I ⊆ S`.
  init : S → Prop
  -- Transition relation `R ⊆ S × S`.
  step : S → S → Prop
  -- State labeling `L : S → AP → Prop`.
  label : S → AP → Prop

/-- A finite list of states forms a valid path in `M` when it is nonempty and every adjacent
pair of states satisfies `M.step`. -/
def IsPath {S AP : Type} (M : KripkeSystem S AP) : List S → Prop
  | [] => False
  | [_] => True
  | s :: t :: rest => M.step s t ∧ IsPath M (t :: rest)

/-- A finite trace of `M` is a valid path whose first state is initial. -/
def IsTrace {S AP : Type} (M : KripkeSystem S AP) : List S → Prop
  | [] => False
  | s :: rest => M.init s ∧ IsPath M (s :: rest)

/-- Every trace of `M` is nonempty. -/
theorem IsTrace.ne_nil {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hπ : IsTrace M π) : π ≠ [] := by
  cases π with
  | nil => exact False.elim hπ
  | cons _ _ => exact List.cons_ne_nil _ _

/-- Every valid path of `M` is nonempty. -/
theorem IsPath.ne_nil {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hπ : IsPath M π) : π ≠ [] := by
  cases π with
  | nil => exact False.elim hπ
  | cons _ _ => exact List.cons_ne_nil _ _

/-- Appending a single step to the end of a valid path yields a valid path. -/
theorem IsPath.append_step {S AP : Type} {M : KripkeSystem S AP} {π : List S} {last nxt : S}
    (hπ : IsPath M π) (hlast : π.getLast? = some last) (hstep : M.step last nxt) :
    IsPath M (π ++ [nxt]) := by
  induction π with
  | nil => exact False.elim hπ
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          exact ⟨hstep, trivial⟩
      | cons t rest' =>
          simp only [List.cons_append]
          refine ⟨hπ.1, ih hπ.2 ?_⟩
          simpa [List.getLast?_cons_cons] using hlast

/-- Appending a single step to a valid trace yields a valid trace. -/
theorem IsTrace.append_step {S AP : Type} {M : KripkeSystem S AP} {π : List S} {last nxt : S}
    (hπ : IsTrace M π) (hlast : π.getLast? = some last) (hstep : M.step last nxt) :
    IsTrace M (π ++ [nxt]) := by
  cases π with
  | nil => exact False.elim hπ
  | cons s rest =>
      exact ⟨hπ.1, hπ.2.append_step hlast hstep⟩

/-- A valid path satisfies `M.step` at every consecutive index pair `j, j + 1`. -/
theorem IsPath.step_at {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hπ : IsPath M π) :
    ∀ (j : ℕ) (hj : j + 1 < π.length), M.step π[j] π[j + 1] := by
  induction π with
  | nil => intro j hj; exact False.elim hπ
  | cons s rest ih =>
      cases rest with
      | nil => intro j hj; simp at hj
      | cons t rest' =>
          intro j hj
          cases j with
          | zero => exact hπ.1
          | succ j' =>
              exact ih hπ.2 j' (Nat.lt_of_succ_lt_succ hj)

/-- Conversely, any nonempty list satisfying `M.step` on all adjacent pairs is a valid path. -/
theorem isPath_of_step_at {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hne : π ≠ [])
    (hstep : ∀ (j : ℕ) (hj : j + 1 < π.length), M.step π[j] π[j + 1]) :
    IsPath M π := by
  induction π with
  | nil => exact False.elim (hne rfl)
  | cons s rest ih =>
      cases rest with
      | nil => trivial
      | cons t rest' =>
          refine ⟨hstep 0 (by simp), ih (List.cons_ne_nil _ _) ?_⟩
          intro j hj
          exact hstep (j + 1) (Nat.succ_lt_succ hj)

/-- Any nonempty prefix of a valid path is a valid path. -/
theorem IsPath.take {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hπ : IsPath M π) {n : ℕ} (hn : 0 < n) : IsPath M (π.take n) := by
  have hne : π.take n ≠ [] := by
    cases π with
    | nil => exact False.elim hπ
    | cons _ _ =>
        cases n with
        | zero => omega
        | succ _ => simp
  refine isPath_of_step_at hne ?_
  intro j hj
  have hlen : (π.take n).length = min n π.length := List.length_take
  have hjπ : j + 1 < π.length := by omega
  have hjn : j + 1 < n := by omega
  have hj1 : (π.take n)[j] = π[j] := List.getElem_take
  have hj2 : (π.take n)[j + 1] = π[j + 1] := List.getElem_take
  rw [hj1, hj2]
  exact hπ.step_at j hjπ

/-- Any nonempty prefix of a valid trace is a valid trace. -/
theorem IsTrace.take {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hπ : IsTrace M π) {n : ℕ} (hn : 0 < n) : IsTrace M (π.take n) := by
  cases π with
  | nil => exact False.elim hπ
  | cons s rest =>
      cases n with
      | zero => omega
      | succ k =>
          exact ⟨hπ.1, hπ.2.take (Nat.succ_pos k)⟩

/-- State `s` is reachable in `M` iff it is the final state of some finite trace of `M`. -/
def Reachable {S AP : Type} (M : KripkeSystem S AP) (s : S) : Prop :=
  ∃ π : List S, IsTrace M π ∧ π.getLast? = some s

/-- Every initial state is reachable via the singleton trace `[s]`. -/
theorem reachable_of_init {S AP : Type} {M : KripkeSystem S AP} {s : S} (hs : M.init s) :
    Reachable M s :=
  ⟨[s], ⟨hs, trivial⟩, rfl⟩

/-- Reachability is closed under taking one transition step. -/
theorem Reachable.step {S AP : Type} {M : KripkeSystem S AP} {s t : S}
    (hs : Reachable M s) (hst : M.step s t) : Reachable M t := by
  rcases hs with ⟨π, hπ, hlast⟩
  exact ⟨π ++ [t], hπ.append_step hlast hst, by simp⟩

/-- Reachability via traces coincides with reflexive-transitive closure of `M.step` from an
initial state. -/
theorem reachable_iff_reflTransGen {S AP : Type} (M : KripkeSystem S AP) (s : S) :
    Reachable M s ↔ ∃ s₀, M.init s₀ ∧ Relation.ReflTransGen M.step s₀ s := by
  constructor
  · rintro ⟨π, hπ, hlast⟩
    cases π with
    | nil => exact False.elim hπ
    | cons s₀ rest =>
        refine ⟨s₀, hπ.1, ?_⟩
        have hpath := hπ.2
        clear hπ
        induction rest generalizing s₀ with
        | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast
            exact Relation.ReflTransGen.refl
        | cons s₁ rest' ih =>
            have hlast' : (s₁ :: rest').getLast? = some s := by
              simpa [List.getLast?_cons_cons] using hlast
            exact Relation.ReflTransGen.head hpath.1 (ih s₁ hlast' hpath.2)
  · rintro ⟨s₀, hinit, hrtc⟩
    induction hrtc with
    | refl => exact reachable_of_init hinit
    | tail _ hstep ih => exact ih.step hstep

/-- Every state appearing anywhere in a valid trace is reachable. -/
theorem reachable_of_mem_trace {S AP : Type} {M : KripkeSystem S AP} {π : List S}
    (hπ : IsTrace M π) {s : S} (hs : s ∈ π) : Reachable M s := by
  rw [List.mem_iff_getElem] at hs
  rcases hs with ⟨j, hj, rfl⟩
  have htake : IsTrace M (π.take (j + 1)) := hπ.take (Nat.succ_pos j)
  refine ⟨π.take (j + 1), htake, ?_⟩
  have hlen : (π.take (j + 1)).length = j + 1 := List.length_take_of_le (Nat.succ_le_of_lt hj)
  rw [List.getLast?_eq_getElem?]
  simp [hlen]

/-- Safety specification `AG ¬Bad`: no reachable state of `M` satisfies `Bad`. -/
def Safe {S AP : Type} (M : KripkeSystem S AP) (Bad : S → Prop) : Prop :=
  ∀ s, Reachable M s → ¬ Bad s

/-- Safety is equivalent to saying no trace ends at a `Bad` state. -/
theorem safe_iff_no_bad_trace {S AP : Type} (M : KripkeSystem S AP) (Bad : S → Prop) :
    Safe M Bad ↔ ∀ π s, IsTrace M π → π.getLast? = some s → ¬ Bad s := by
  constructor
  · intro hsafe π s hπ hlast
    exact hsafe s ⟨π, hπ, hlast⟩
  · intro h s ⟨π, hπ, hlast⟩
    exact h π s hπ hlast

/-! ## Section 2: Existential Quotient, Simulation, and `ACTL*` Preservation -/

/-- Existential over-approximation quotient `M_h = (A, h(I), R_h, L_h)` induced by an
abstraction function `h : S → A` (Clarke–Grumberg–Long 1994; CGJLV 2000). -/
def existentialQuotient {S A AP : Type} (M : KripkeSystem S AP) (h : S → A) :
    KripkeSystem A AP where
  init a := ∃ s, h s = a ∧ M.init s
  step a b := ∃ s t, h s = a ∧ h t = b ∧ M.step s t
  label a p := ∃ s, h s = a ∧ M.label s p

/-- Existential lifting of a concrete `Bad` state predicate to the abstract state space `A`. -/
def abstractBad {S A : Type} (h : S → A) (Bad : S → Prop) (a : A) : Prop :=
  ∃ s, h s = a ∧ Bad s

/-- Predicate stating that abstraction `h` respects the concrete safety predicate `Bad`
(equivalent states agree on `Bad`). -/
def RespectsBad {S A : Type} (h : S → A) (Bad : S → Prop) : Prop :=
  ∀ s t, h s = h t → (Bad s ↔ Bad t)

/-- Predicate stating that abstraction `h` respects all atomic proposition labels of `M`. -/
def RespectsLabels {S A AP : Type} (h : S → A) (M : KripkeSystem S AP) : Prop :=
  ∀ s t p, h s = h t → (M.label s p ↔ M.label t p)

/-- Under `RespectsBad`, abstract badness at `h s` coincides with concrete badness at `s`. -/
theorem abstractBad_apply_iff {S A : Type} {h : S → A} {Bad : S → Prop}
    (hresp : RespectsBad h Bad) (s : S) :
    abstractBad h Bad (h s) ↔ Bad s := by
  constructor
  · rintro ⟨t, ht, hbad⟩
    exact (hresp t s ht).mp hbad
  · intro hbad
    exact ⟨s, rfl, hbad⟩

/-- Transition simulation `M₁ ⪯ M₂` witnessed by relation `H : S₁ → S₂ → Prop` (without
requiring label equality, sufficient for reachability and safety preservation). -/
structure IsTransitionSimulation {S₁ S₂ AP : Type}
    (M₁ : KripkeSystem S₁ AP) (M₂ : KripkeSystem S₂ AP) (H : S₁ → S₂ → Prop) : Prop where
  -- Every initial state of `M₁` is related to some initial state of `M₂`.
  init_sim : ∀ s, M₁.init s → ∃ a, H s a ∧ M₂.init a
  -- Every transition in `M₁` from a related pair can be matched in `M₂`.
  step_sim : ∀ s t a, H s a → M₁.step s t → ∃ b, H t b ∧ M₂.step a b

/-- Full Kripke simulation `M₁ ⪯ M₂` requiring identical atomic-proposition labels on related
states (for full `ACTL*` preservation). -/
structure IsSimulation {S₁ S₂ AP : Type}
    (M₁ : KripkeSystem S₁ AP) (M₂ : KripkeSystem S₂ AP) (H : S₁ → S₂ → Prop) : Prop
    extends IsTransitionSimulation M₁ M₂ H where
  -- Related states agree on all atomic propositions.
  label_eq : ∀ s a p, H s a → (M₁.label s p ↔ M₂.label a p)

/-- The graph of `h : S → A` is always a transition simulation `M ⪯ M_h`. -/
theorem existentialQuotient_transitionSim {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) :
    IsTransitionSimulation M (existentialQuotient M h) (fun s a => h s = a) where
  init_sim s hs := ⟨h s, rfl, ⟨s, rfl, hs⟩⟩
  step_sim s t a hsa hst := by
    subst hsa
    exact ⟨h t, rfl, ⟨s, t, rfl, rfl, hst⟩⟩

/-- When `h` respects atomic labels, `h` is a full Kripke simulation `M ⪯ M_h`. -/
theorem existentialQuotient_simulation {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) (hresp : RespectsLabels h M) :
    IsSimulation M (existentialQuotient M h) (fun s a => h s = a) where
  toIsTransitionSimulation := existentialQuotient_transitionSim M h
  label_eq s a p hsa := by
    subst hsa
    constructor
    · intro hlp; exact ⟨s, rfl, hlp⟩
    · rintro ⟨t, ht, hlp⟩; exact (hresp t s p ht).mp hlp

/-- Transition simulation lifts every concrete path starting from related states to a matching
path of the same length in `M₂`. -/
theorem IsTransitionSimulation.lift_path {S₁ S₂ AP : Type}
    {M₁ : KripkeSystem S₁ AP} {M₂ : KripkeSystem S₂ AP} {H : S₁ → S₂ → Prop}
    (hsim : IsTransitionSimulation M₁ M₂ H) :
    ∀ {π : List S₁} {a₀ : S₂},
      IsPath M₁ π →
      (∀ s₀, π.head? = some s₀ → H s₀ a₀) →
      ∃ π', IsPath M₂ π' ∧ π'.head? = some a₀ ∧ List.Forall₂ H π π' := by
  intro π
  induction π with
  | nil => intro a₀ hπ _; exact False.elim hπ
  | cons s rest ih =>
      intro a₀ hπ hhead
      have hs : H s a₀ := hhead s rfl
      cases rest with
      | nil =>
          exact ⟨[a₀], trivial, rfl, List.Forall₂.cons hs List.Forall₂.nil⟩
      | cons t rest' =>
          rcases hsim.step_sim s t a₀ hs hπ.1 with ⟨b, htb, hab⟩
          rcases ih hπ.2 (fun s₀ hs₀ => by injection hs₀ with h; subst h; exact htb) with
            ⟨π', hπ'path, hπ'head, hrel⟩
          cases π' with
          | nil => simp at hπ'head
          | cons b' π'' =>
              simp only [List.head?_cons, Option.some.injEq] at hπ'head
              rcases hπ'head with rfl
              exact ⟨a₀ :: b' :: π'', ⟨hab, hπ'path⟩, rfl, List.Forall₂.cons hs hrel⟩

/-- Transition simulation lifts every concrete trace of `M₁` to a trace of `M₂` whose states
are pointwise `H`-related. -/
theorem IsTransitionSimulation.lift_trace {S₁ S₂ AP : Type}
    {M₁ : KripkeSystem S₁ AP} {M₂ : KripkeSystem S₂ AP} {H : S₁ → S₂ → Prop}
    (hsim : IsTransitionSimulation M₁ M₂ H) {π : List S₁} (hπ : IsTrace M₁ π) :
    ∃ π', IsTrace M₂ π' ∧ List.Forall₂ H π π' := by
  cases π with
  | nil => exact False.elim hπ
  | cons s rest =>
      rcases hsim.init_sim s hπ.1 with ⟨a₀, hsa₀, ha₀init⟩
      rcases hsim.lift_path hπ.2 (fun s₀ hs₀ => by injection hs₀ with h; subst h; exact hsa₀) with
        ⟨π', hπ'path, hπ'head, hrel⟩
      cases π' with
      | nil => simp at hπ'head
      | cons a₀' rest' =>
          simp only [List.head?_cons, Option.some.injEq] at hπ'head
          rcases hπ'head with rfl
          exact ⟨a₀' :: rest', ⟨ha₀init, hπ'path⟩, hrel⟩

/-- Every concrete path in `M` lifts directly via `List.map h` to a valid path in `M_h`. -/
theorem map_isPath_existentialQuotient {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) {π : List S} (hπ : IsPath M π) :
    IsPath (existentialQuotient M h) (π.map h) := by
  induction π with
  | nil => exact False.elim hπ
  | cons s rest ih =>
      cases rest with
      | nil => trivial
      | cons t rest' =>
          exact ⟨⟨s, t, rfl, rfl, hπ.1⟩, ih hπ.2⟩

/-- Every concrete trace `π` in `M` lifts directly via `π.map h` to a valid trace in `M_h`. -/
theorem map_isTrace_existentialQuotient {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) {π : List S} (hπ : IsTrace M π) :
    IsTrace (existentialQuotient M h) (π.map h) := by
  cases π with
  | nil => exact False.elim hπ
  | cons s rest =>
      exact ⟨⟨s, rfl, hπ.1⟩, map_isPath_existentialQuotient M h hπ.2⟩

/-- If `s` is reachable in `M`, then `h s` is reachable in the existential quotient `M_h`. -/
theorem reachable_existentialQuotient {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) {s : S} (hs : Reachable M s) :
    Reachable (existentialQuotient M h) (h s) := by
  rcases hs with ⟨π, hπ, hlast⟩
  refine ⟨π.map h, map_isTrace_existentialQuotient M h hπ, ?_⟩
  rw [List.getLast?_map, hlast]
  rfl

/-- **Simulation & Safety Preservation Theorem (Clarke–Grumberg–Long 1994; CGJLV 2000):**
Abstract safety of the existential over-approximation `M_h` implies concrete safety of `M`,
for any abstraction function `h : S → A`. -/
theorem safe_of_abstract_safe {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) (Bad : S → Prop)
    (hsafe : Safe (existentialQuotient M h) (abstractBad h Bad)) :
    Safe M Bad := by
  intro s hreach hbad
  exact hsafe (h s) (reachable_existentialQuotient M h hreach) ⟨s, rfl, hbad⟩

/-! ### Universal Branching-Time Logic (`ACTL*`) Preservation -/

/-- Infinite execution path from a given state `s` in `M`. -/
def IsInfPathFrom {S AP : Type} (M : KripkeSystem S AP) (s : S) (σ : ℕ → S) : Prop :=
  σ 0 = s ∧ ∀ n, M.step (σ n) (σ (n + 1))

/-- Infinite trace of `M` starting at an initial state. -/
def IsInfTrace {S AP : Type} (M : KripkeSystem S AP) (σ : ℕ → S) : Prop :=
  M.init (σ 0) ∧ ∀ n, M.step (σ n) (σ (n + 1))

/-- Shifting an infinite path forward by `k` steps yields a valid infinite path from `σ k`. -/
theorem IsInfPathFrom.shift {S AP : Type} {M : KripkeSystem S AP} {s : S} {σ : ℕ → S}
    (hσ : IsInfPathFrom M s σ) (k : ℕ) :
    IsInfPathFrom M (σ k) (fun n => σ (k + n)) :=
  ⟨by simp, fun n => by simpa [Nat.add_assoc] using hσ.2 (k + n)⟩

/- Mutual syntax of `ACTL*` state and path formulas in negation normal form (universal path
quantification `A φ` only, with standard temporal operators `X`, `U`, `R`). -/
mutual
  /-- Universal branching-time `ACTL*` state formulas. -/
  inductive ACTLState (AP : Type) : Type
    | tt : ACTLState AP
    | ff : ACTLState AP
    | atom : AP → ACTLState AP
    | negAtom : AP → ACTLState AP
    | and : ACTLState AP → ACTLState AP → ACTLState AP
    | or : ACTLState AP → ACTLState AP → ACTLState AP
    | allPath : ACTLPath AP → ACTLState AP

  /-- `ACTL*` path formulas. -/
  inductive ACTLPath (AP : Type) : Type
    | state : ACTLState AP → ACTLPath AP
    | and : ACTLPath AP → ACTLPath AP → ACTLPath AP
    | or : ACTLPath AP → ACTLPath AP → ACTLPath AP
    | next : ACTLPath AP → ACTLPath AP
    | until : ACTLPath AP → ACTLPath AP → ACTLPath AP
    | release : ACTLPath AP → ACTLPath AP → ACTLPath AP
end

/-- Derived `ACTL*` global-invariance (`G φ := ff R φ`) path modality. -/
def ACTLPath.always {AP : Type} (φ : ACTLPath AP) : ACTLPath AP :=
  .release (.state .ff) φ

/-- Derived `ACTL*` eventually (`F φ := tt U φ`) path modality. -/
def ACTLPath.eventually {AP : Type} (φ : ACTLPath AP) : ACTLPath AP :=
  .until (.state .tt) φ

/-- Derived `ACTL` safety operator `AG φ := A (G φ)`. -/
def ACTLState.AG {AP : Type} (φ : ACTLState AP) : ACTLState AP :=
  .allPath (.always (.state φ))

/- Mutual `ACTL*` satisfaction semantics over Kripke structures. -/
mutual
  /-- State satisfaction `M, s ⊨ φ` for an `ACTL*` state formula `φ`. -/
  def evalACTLState {S AP : Type} (M : KripkeSystem S AP) : ACTLState AP → S → Prop
    | .tt, _ => True
    | .ff, _ => False
    | .atom p, s => M.label s p
    | .negAtom p, s => ¬ M.label s p
    | .and φ ψ, s => evalACTLState M φ s ∧ evalACTLState M ψ s
    | .or φ ψ, s => evalACTLState M φ s ∨ evalACTLState M ψ s
    | .allPath ξ, s => ∀ σ, IsInfPathFrom M s σ → evalACTLPath M ξ σ

  /-- Path satisfaction `M, σ ⊨ ξ` for an `ACTL*` path formula `ξ`. -/
  def evalACTLPath {S AP : Type} (M : KripkeSystem S AP) : ACTLPath AP → (ℕ → S) → Prop
    | .state φ, σ => evalACTLState M φ (σ 0)
    | .and ξ η, σ => evalACTLPath M ξ σ ∧ evalACTLPath M η σ
    | .or ξ η, σ => evalACTLPath M ξ σ ∨ evalACTLPath M η σ
    | .next ξ, σ => evalACTLPath M ξ (fun n => σ (n + 1))
    | .until ξ η, σ =>
        ∃ k, evalACTLPath M η (fun n => σ (k + n)) ∧
          ∀ j < k, evalACTLPath M ξ (fun n => σ (j + n))
    | .release ξ η, σ =>
        ∀ k, evalACTLPath M η (fun n => σ (k + n)) ∨
          ∃ j < k, evalACTLPath M ξ (fun n => σ (j + n))
end

/-- Under a transition simulation `H`, any infinite concrete path from `s` lifts to a pointwise
`H`-related infinite path from any `a` with `H s a`. -/
theorem IsTransitionSimulation.lift_infPath {S₁ S₂ AP : Type}
    {M₁ : KripkeSystem S₁ AP} {M₂ : KripkeSystem S₂ AP} {H : S₁ → S₂ → Prop}
    (hsim : IsTransitionSimulation M₁ M₂ H) {s : S₁} {a : S₂} (hsa : H s a)
    {σ : ℕ → S₁} (hσ : IsInfPathFrom M₁ s σ) :
    ∃ τ : ℕ → S₂, IsInfPathFrom M₂ a τ ∧ ∀ n, H (σ n) (τ n) := by
  have hrec : ∀ n (x : {b : S₂ // H (σ n) b}),
      {b' : S₂ // H (σ (n + 1)) b' ∧ M₂.step x.1 b'} := fun n x =>
    let hex := hsim.step_sim (σ n) (σ (n + 1)) x.1 x.2 (hσ.2 n)
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let seq : (n : ℕ) → {b : S₂ // H (σ n) b} := fun n =>
    Nat.rec ⟨a, by rw [hσ.1]; exact hsa⟩ (fun k cur => ⟨(hrec k cur).1, (hrec k cur).2.1⟩) n
  refine ⟨fun n => (seq n).1, ⟨rfl, fun n => (hrec n (seq n)).2.2⟩, fun n => (seq n).2⟩

/- Mutual `ACTL*` preservation under full Kripke simulation `M₁ ⪯ M₂`
(Clarke–Grumberg–Long 1994, Theorem 2; CGJLV 2000, Section 2). -/
mutual
  /-- Every `ACTL*` state formula true at `a` in `M₂` holds at every `H`-related `s` in `M₁`. -/
  theorem actlState_preservation {S₁ S₂ AP : Type}
      {M₁ : KripkeSystem S₁ AP} {M₂ : KripkeSystem S₂ AP} {H : S₁ → S₂ → Prop}
      (hsim : IsSimulation M₁ M₂ H) :
      ∀ (φ : ACTLState AP) {s : S₁} {a : S₂},
        H s a → evalACTLState M₂ φ a → evalACTLState M₁ φ s
    | .tt, _, _, _, _ => trivial
    | .ff, _, _, _, h => h
    | .atom p, _, _, hsa, h => (hsim.label_eq _ _ p hsa).mpr h
    | .negAtom p, _, _, hsa, h => fun hp => h ((hsim.label_eq _ _ p hsa).mp hp)
    | .and φ ψ, _, _, hsa, ⟨h1, h2⟩ =>
        ⟨actlState_preservation hsim φ hsa h1, actlState_preservation hsim ψ hsa h2⟩
    | .or φ ψ, _, _, hsa, h =>
        h.elim (fun h1 => Or.inl (actlState_preservation hsim φ hsa h1))
          (fun h2 => Or.inr (actlState_preservation hsim ψ hsa h2))
    | .allPath ξ, s, a, hsa, hall => by
        intro σ hσ
        rcases hsim.toIsTransitionSimulation.lift_infPath hsa hσ with ⟨τ, hτ, hrel⟩
        exact actlPath_preservation hsim ξ hrel (hall τ hτ)

  /-- Every `ACTL*` path formula true on `τ` in `M₂` holds on every pointwise `H`-related `σ`
  in `M₁`. -/
  theorem actlPath_preservation {S₁ S₂ AP : Type}
      {M₁ : KripkeSystem S₁ AP} {M₂ : KripkeSystem S₂ AP} {H : S₁ → S₂ → Prop}
      (hsim : IsSimulation M₁ M₂ H) :
      ∀ (ξ : ACTLPath AP) {σ : ℕ → S₁} {τ : ℕ → S₂},
        (∀ n, H (σ n) (τ n)) → evalACTLPath M₂ ξ τ → evalACTLPath M₁ ξ σ
    | .state φ, _, _, hrel, h => actlState_preservation hsim φ (hrel 0) h
    | .and ξ η, _, _, hrel, ⟨h1, h2⟩ =>
        ⟨actlPath_preservation hsim ξ hrel h1, actlPath_preservation hsim η hrel h2⟩
    | .or ξ η, _, _, hrel, h =>
        h.elim (fun h1 => Or.inl (actlPath_preservation hsim ξ hrel h1))
          (fun h2 => Or.inr (actlPath_preservation hsim η hrel h2))
    | .next ξ, _, _, hrel, h =>
        actlPath_preservation hsim ξ (fun n => hrel (n + 1)) h
    | .until ξ η, _, _, hrel, ⟨k, hk, hpre⟩ =>
        ⟨k, actlPath_preservation hsim η (fun n => hrel (k + n)) hk,
          fun j hj => actlPath_preservation hsim ξ (fun n => hrel (j + n)) (hpre j hj)⟩
    | .release ξ η, _, _, hrel, h => by
        intro k
        rcases h k with hk | ⟨j, hj, hξ⟩
        · exact Or.inl (actlPath_preservation hsim η (fun n => hrel (k + n)) hk)
        · exact Or.inr ⟨j, hj, actlPath_preservation hsim ξ (fun n => hrel (j + n)) hξ⟩
end

/-- Global `ACTL*` satisfaction `M ⊨ φ`: every initial state of `M` satisfies `φ`. -/
def SatisfiesACTL {S AP : Type} (M : KripkeSystem S AP) (φ : ACTLState AP) : Prop :=
  ∀ s, M.init s → evalACTLState M φ s

/-- Full `ACTL*` preservation under existential over-approximation: if `h` respects atomic
labels and `M_h ⊨ φ`, then `M ⊨ φ`. -/
theorem existentialQuotient_actlStar_preservation {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) (hresp : RespectsLabels h M) (φ : ACTLState AP)
    (habs : SatisfiesACTL (existentialQuotient M h) φ) :
    SatisfiesACTL M φ := by
  intro s hs
  have hsim := existentialQuotient_simulation M h hresp
  exact actlState_preservation hsim φ rfl (habs (h s) ⟨s, rfl, hs⟩)

/-! ## Section 3: Partition Refinement Preorder & Discrete-Partition Exactness -/

/-- Abstraction `h'` refines `h` (`h' ⊑ h`) iff `h` factors through `h'` via some projection
`proj : A' → A` (equivalently, every `h'`-equivalence class is contained in an `h`-class). -/
def Refines {S A' A : Type} (h' : S → A') (h : S → A) : Prop :=
  ∃ proj : A' → A, ∀ s, proj (h' s) = h s

/-- Refinement is reflexive. -/
theorem Refines.refl {S A : Type} (h : S → A) : Refines h h :=
  ⟨id, fun _ => rfl⟩

/-- Refinement is transitive. -/
theorem Refines.trans {S A'' A' A : Type} {h'' : S → A''} {h' : S → A'} {h : S → A}
    (h1 : Refines h'' h') (h2 : Refines h' h) : Refines h'' h := by
  rcases h1 with ⟨p1, hp1⟩
  rcases h2 with ⟨p2, hp2⟩
  exact ⟨p2 ∘ p1, fun s => by simp [hp1, hp2]⟩

/-- Refinement preserves `RespectsBad`. -/
theorem Refines.respectsBad {S A' A : Type} {h' : S → A'} {h : S → A} {Bad : S → Prop}
    (href : Refines h' h) (hresp : RespectsBad h Bad) : RespectsBad h' Bad := by
  rcases href with ⟨proj, hproj⟩
  intro s t hst
  exact hresp s t (by rw [← hproj s, ← hproj t, hst])

/-- Refinement preserves `RespectsLabels`. -/
theorem Refines.respectsLabels {S A' A AP : Type} {M : KripkeSystem S AP}
    {h' : S → A'} {h : S → A} (href : Refines h' h) (hresp : RespectsLabels h M) :
    RespectsLabels h' M := by
  rcases href with ⟨proj, hproj⟩
  intro s t p hst
  exact hresp s t p (by rw [← hproj s, ← hproj t, hst])

/-- If `h'` refines `h` via `proj`, then `proj` is a transition simulation `M_{h'} ⪯ M_h`. -/
theorem existentialQuotient_refines_sim {S A' A AP : Type}
    (M : KripkeSystem S AP) {h' : S → A'} {h : S → A} {proj : A' → A}
    (hproj : ∀ s, proj (h' s) = h s) :
    IsTransitionSimulation (existentialQuotient M h') (existentialQuotient M h)
      (fun a' a => proj a' = a) where
  init_sim a' ha' := by
    rcases ha' with ⟨s, rfl, hs⟩
    exact ⟨h s, hproj s, ⟨s, rfl, hs⟩⟩
  step_sim a' b' a ha' hab' := by
    subst ha'
    rcases hab' with ⟨s, t, rfl, rfl, hst⟩
    exact ⟨h t, hproj t, ⟨s, t, (hproj s).symm, rfl, hst⟩⟩

/-- Refinement monotonicity of abstract safety: if `M_h` is safe and `h'` refines `h`, then
`M_{h'}` is also safe (and hence `M` is safe). -/
theorem safe_quotient_of_refines {S A' A AP : Type}
    (M : KripkeSystem S AP) (Bad : S → Prop) {h' : S → A'} {h : S → A}
    (href : Refines h' h)
    (hsafe : Safe (existentialQuotient M h) (abstractBad h Bad)) :
    Safe (existentialQuotient M h') (abstractBad h' Bad) := by
  rcases href with ⟨proj, hproj⟩
  have hsim := existentialQuotient_refines_sim M hproj
  intro a' ⟨π', hπ', hlast'⟩ ⟨s, hs, hbad⟩
  rcases hsim.lift_trace hπ' with ⟨π, hπ, hrel⟩
  have hlast : π.getLast? = some (proj a') := by
    have hproj_eq : π = π'.map proj := by
      clear hπ' hlast' hπ
      induction hrel with
      | nil => rfl
      | cons hxy _ ih => simp [hxy, ih]
    rw [hproj_eq, List.getLast?_map, hlast']
    simp
  exact hsafe (proj a') ⟨π, hπ, hlast⟩ ⟨s, by rw [← hs, hproj s], hbad⟩

/-- When `h` is injective (the discrete partition), every abstract path in `M_h` whose
vertices lie in the range of `h` corresponds to a concrete path in `M`, making abstract
safety exact (`Safe M_h Bad_h ↔ Safe M Bad`). -/
theorem safe_quotient_iff_of_injective {S A AP : Type}
    (M : KripkeSystem S AP) (h : S → A) (Bad : S → Prop)
    (hinj : Function.Injective h) :
    Safe (existentialQuotient M h) (abstractBad h Bad) ↔ Safe M Bad := by
  constructor
  · exact safe_of_abstract_safe M h Bad
  · intro hsafe a ⟨π, hπ, hlast⟩ ⟨s_bad, hs_bad, hbad⟩
    have hreach : Reachable M s_bad := by
      have hrtc := (reachable_iff_reflTransGen (existentialQuotient M h) a).mp ⟨π, hπ, hlast⟩
      rcases hrtc with ⟨a₀, ⟨s₀, hs₀, hinit₀⟩, hstep⟩
      subst hs₀
      have hlift : ∀ {b : A}, Relation.ReflTransGen (existentialQuotient M h).step (h s₀) b →
          ∀ s, h s = b → Relation.ReflTransGen M.step s₀ s := by
        intro b hrel
        induction hrel with
        | refl =>
            intro s hs
            rw [hinj hs]
        | tail _ hab ih =>
            intro s hs
            rcases hab with ⟨u, v, hu, hv, huv⟩
            have hsu : Relation.ReflTransGen M.step s₀ u := ih u hu
            have hvs : v = s := hinj (hv.trans hs.symm)
            subst hvs
            exact hsu.tail huv
      exact (reachable_iff_reflTransGen M s_bad).mpr ⟨s₀, hinit₀, hlift hstep s_bad hs_bad⟩
    exact hsafe s_bad hreach hbad

/-! ## Section 4: Executable Finite Kripke Structures & Boolean Quotient Reflection -/

/-- A computable enumeration of a finite type `S` as a duplicate-free complete list. -/
structure FiniteEnum (S : Type) where
  -- Exhaustive duplicate-free enumeration of all elements of `S`.
  elems : List S
  -- No state appears twice in `elems`.
  nodup : elems.Nodup
  -- Every state of `S` appears in `elems`.
  complete : ∀ s : S, s ∈ elems

/-- Canonical computable enumeration for `Fin n` via `List.finRange n`. -/
def FiniteEnum.ofFin (n : ℕ) : FiniteEnum (Fin n) where
  elems := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

/-- The length of `FiniteEnum.ofFin n` is `n`. -/
@[simp] theorem FiniteEnum.ofFin_length (n : ℕ) : (FiniteEnum.ofFin n).elems.length = n :=
  List.length_finRange

/-- Any Mathlib `Fintype S` admits a `FiniteEnum S` whose length equals `Fintype.card S`. -/
theorem FiniteEnum.exists_of_fintype (S : Type) [Fintype S] :
    ∃ e : FiniteEnum S, e.elems.length = Fintype.card S := by
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset S).val
  have hnodup : l.Nodup := by
    have hnd := (Finset.univ : Finset S).nodup
    rw [← hl] at hnd
    exact hnd
  have hcomp : ∀ s : S, s ∈ l := by
    intro s
    have hmem : s ∈ (Finset.univ : Finset S).val := Finset.mem_univ s
    rw [← hl] at hmem
    exact hmem
  have hlen : l.length = Fintype.card S := by
    change l.length = (Finset.univ : Finset S).val.card
    rw [← hl]
    rfl
  exact ⟨⟨l, hnodup, hcomp⟩, hlen⟩

/-- Executable finite Kripke structure with Boolean predicates and an explicit duplicate-free
state enumeration `states`. -/
structure FinKripke (S AP : Type) where
  -- Exhaustive duplicate-free list of concrete states.
  states : List S
  -- Duplicate-freeness of `states`.
  states_nodup : states.Nodup
  -- Completeness of `states`.
  states_complete : ∀ s : S, s ∈ states
  -- Decidable initial-state predicate.
  init : S → Bool
  -- Decidable transition relation.
  step : S → S → Bool
  -- Decidable atomic-proposition labeling.
  label : S → AP → Bool

/-- Convenience constructor for a `Fin n`-indexed executable Kripke structure. -/
def FinKripke.ofFin {n : ℕ} {AP : Type}
    (init : Fin n → Bool) (step : Fin n → Fin n → Bool) (label : Fin n → AP → Bool) :
    FinKripke (Fin n) AP where
  states := List.finRange n
  states_nodup := List.nodup_finRange n
  states_complete := List.mem_finRange
  init := init
  step := step
  label := label

/-- Embeds a `FinKripke` into the general propositional `KripkeSystem`. -/
def FinKripke.toKripke {S AP : Type} (M : FinKripke S AP) : KripkeSystem S AP where
  init s := M.init s = true
  step s t := M.step s t = true
  label s p := M.label s p = true

/-- Computes the duplicate-free list of active abstract block IDs induced by `h : S → ℕ`. -/
def activeBlocks {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) : List ℕ :=
  (M.states.map h).dedup

/-- Exact number of nonempty partition blocks induced by `h : S → ℕ`. -/
def numBlocks {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) : ℕ :=
  (activeBlocks M h).length

/-- Every abstract block `h s` belongs to `activeBlocks M h`. -/
theorem mem_activeBlocks_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) :
    a ∈ activeBlocks M h ↔ ∃ s : S, h s = a := by
  simp only [activeBlocks, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨s, _, hs⟩; exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩; exact ⟨s, M.states_complete s, hs⟩

/-- `activeBlocks M h` is always duplicate-free. -/
theorem activeBlocks_nodup {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) :
    (activeBlocks M h).Nodup :=
  List.nodup_dedup _

/-- The number of partition blocks never exceeds the number of concrete states. -/
theorem numBlocks_le_states_length {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) :
    numBlocks M h ≤ M.states.length := by
  calc numBlocks M h
      = (M.states.map h).dedup.length := rfl
    _ ≤ (M.states.map h).length := List.Sublist.length_le (List.dedup_sublist _)
    _ = M.states.length := List.length_map _

/-- For any `[Fintype S]`, `numBlocks M h` coincides with `(Finset.univ.image h).card`. -/
theorem numBlocks_eq_card_image {S AP : Type} [Fintype S]
    (M : FinKripke S AP) (h : S → ℕ) :
    numBlocks M h = (Finset.univ.image h).card := by
  have hset : (activeBlocks M h).toFinset = Finset.univ.image h := by
    ext a
    simp only [List.mem_toFinset, mem_activeBlocks_iff, Finset.mem_image, Finset.mem_univ,
      true_and]
  rw [← hset, List.toFinset_card_of_nodup (activeBlocks_nodup M h)]
  rfl

/-- For any `[Fintype S]`, `M.states.length` equals `Fintype.card S`. -/
theorem states_length_eq_card {S AP : Type} [Fintype S] [DecidableEq S]
    (M : FinKripke S AP) :
    M.states.length = Fintype.card S := by
  have hset : M.states.toFinset = Finset.univ := by
    ext s
    simp [M.states_complete s]
  rw [← Finset.card_univ, ← hset, List.toFinset_card_of_nodup M.states_nodup]

/-- If `numBlocks M h = M.states.length`, then `h` is injective on `S` (discrete partition). -/
theorem injective_of_numBlocks_eq_length {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (heq : numBlocks M h = M.states.length) : Function.Injective h := by
  have hlen : (M.states.map h).dedup.length = (M.states.map h).length := by
    simpa [numBlocks, activeBlocks, List.length_map] using heq
  have hnd : (M.states.map h).Nodup := by
    have hsub := List.dedup_sublist (M.states.map h)
    have hpeq : (M.states.map h).dedup = M.states.map h :=
      List.Sublist.eq_of_length hsub hlen
    rw [← hpeq]
    exact List.nodup_dedup _
  intro s t hst
  have hs := M.states_complete s
  have ht := M.states_complete t
  exact List.inj_on_of_nodup_map hnd hs ht hst

/-- Computable Boolean initial-state predicate of the existential quotient `M_h`. -/
def absInit {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) : Bool :=
  M.states.any fun s => decide (h s = a) && M.init s

/-- Computable Boolean transition relation of the existential quotient `M_h`. -/
def absStep {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a b : ℕ) : Bool :=
  M.states.any fun s =>
    decide (h s = a) && M.states.any fun t => decide (h t = b) && M.step s t

/-- Computable Boolean existential bad-state predicate `Bad_h`. -/
def absBad {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ) (a : ℕ) : Bool :=
  M.states.any fun s => decide (h s = a) && Bad s

/-- Boolean reflection for `absInit`. -/
theorem absInit_eq_true_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) :
    absInit M h a = true ↔ (existentialQuotient M.toKripke h).init a := by
  simp only [absInit, existentialQuotient, FinKripke.toKripke, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, hs, hinit⟩; exact ⟨s, hs, hinit⟩
  · rintro ⟨s, hs, hinit⟩; exact ⟨s, M.states_complete s, hs, hinit⟩

/-- Boolean reflection for `absStep`. -/
theorem absStep_eq_true_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a b : ℕ) :
    absStep M h a b = true ↔ (existentialQuotient M.toKripke h).step a b := by
  simp only [absStep, existentialQuotient, FinKripke.toKripke, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, hs, t, _, ht, hst⟩; exact ⟨s, t, hs, ht, hst⟩
  · rintro ⟨s, t, hs, ht, hst⟩
    exact ⟨s, M.states_complete s, hs, t, M.states_complete t, ht, hst⟩

/-- Boolean reflection for `absBad`. -/
theorem absBad_eq_true_iff {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (a : ℕ) :
    absBad M Bad h a = true ↔ abstractBad h (fun s => Bad s = true) a := by
  simp only [absBad, abstractBad, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, hs, hbad⟩; exact ⟨s, hs, hbad⟩
  · rintro ⟨s, hs, hbad⟩; exact ⟨s, M.states_complete s, hs, hbad⟩

/-- Every abstract state satisfying `absInit` belongs to `activeBlocks M h`. -/
theorem mem_activeBlocks_of_absInit {S AP : Type} {M : FinKripke S AP} {h : S → ℕ} {a : ℕ}
    (ha : absInit M h a = true) : a ∈ activeBlocks M h := by
  rcases (absInit_eq_true_iff M h a).mp ha with ⟨s, hs, _⟩
  exact (mem_activeBlocks_iff M h a).mpr ⟨s, hs⟩

/-- Both endpoints of any abstract transition in `absStep` belong to `activeBlocks M h`. -/
theorem mem_activeBlocks_of_absStep {S AP : Type} {M : FinKripke S AP} {h : S → ℕ} {a b : ℕ}
    (hab : absStep M h a b = true) : a ∈ activeBlocks M h ∧ b ∈ activeBlocks M h := by
  rcases (absStep_eq_true_iff M h a b).mp hab with ⟨s, t, hs, ht, _⟩
  exact ⟨(mem_activeBlocks_iff M h a).mpr ⟨s, hs⟩, (mem_activeBlocks_iff M h b).mpr ⟨t, ht⟩⟩

end PNP.CGJLV00AbstractionRefinementCore
