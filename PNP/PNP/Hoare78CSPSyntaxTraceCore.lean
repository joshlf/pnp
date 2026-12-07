/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

/-!
# CSP Process Algebra Syntax and Traces Semantics (Hoare 1978 / 1985)

This module formalizes the finite-process Communicating Sequential Processes (CSP) algebra and its
traces semantic model, laying the foundation for the Brookes–Hoare–Roscoe stable failures semantics
(`PNP.Hoare78FailuresRefinementCore`) and algebraic laws (`PNP.Hoare78AlgebraicLawsDeadlockTheorem`).

## Historical Context & Prior Art

- C. A. R. Hoare introduced Communicating Sequential Processes in *Communicating sequential
  processes*, *Communications of the ACM* **21**(8):666–677 (August 1978),
  `doi:10.1145/359576.359585`, originally using an imperative guarded-command and point-to-point
  input/output notation (`P?x`, `Q!e`).
- Building directly on Hoare (1978), Brookes, Hoare, and Roscoe (1984, *A Theory of Communicating
  Sequential Processes*) and Hoare (1985, *Communicating Sequential Processes*) recast CSP into the
  modern algebraic process calculus with traces and stable failures refinement, further developed in
  Roscoe (1997, 2010) and mechanized in systems such as Isabelle AFP `HOL-CSP` (Taha, Wolff, Ye) and
  Coq/Lean process-calculus libraries.

## Main Definitions and Results

1. **CSP Process Algebra (`CSPProc E`):**
   - `stop` (`STOP`, deadlock), `pref` (`a → P`), external deterministic choice `extChoice`
     (`P □ Q`), internal nondeterministic choice `intChoice` (`P ⊓ Q`), interface parallel
     composition `par A P Q` (`P ‖_A Q`, synchronizing on `A` and interleaving outside `A`), and
     acyclic event hiding `hide H P` (`P \ H`).
   - Structural depth bound `CSPProc.depth` and guarded external choice `CSPProc.prefixChoice`.
2. **Trace Relations (`SyncInterleave`, `HideTrace`):**
   - `SyncInterleave A s t u` captures synchronized interleaving on interface alphabet `A`, proved
     symmetric, associative, append-closed, and prefix-splittable.
   - `HideTrace H s u` captures event hiding on traces, proved total, functional, append-closed, and
     prefix-splittable.
3. **Traces Model (`traces P`) & Healthiness (`T1`–`T2`):**
   - Exact trace equations for all six constructors, length bound `traces_length_le_depth`,
     non-emptiness `traces_T1` (`[] ∈ traces P`), and prefix-closure `traces_T2`
     (`s ++ t ∈ traces P → s ∈ traces P`).
4. **Trace Refinement (`TraceRefines`, `⊑_T`) & Monotonicity:**
   - Preorder/equivalence properties and full monotonicity/congruence of every CSP operator under
     `TraceRefines` and `TraceEquiv`.
   - `traceEquiv_extChoice_intChoice`: `P □ Q` and `P ⊓ Q` have identical traces, motivating the
     Brookes–Hoare–Roscoe stable failures refinement model in `PNP.Hoare78FailuresRefinementCore`.
-/

namespace PNP.Hoare78CSPSyntaxTraceCore

/-! ## Section 1: Concrete CSP Process Syntax -/

/-- Finite-process CSP syntax over an alphabet of observable events `E`:
deadlock (`stop`), event prefix (`pref`), external choice (`extChoice`),
internal nondeterministic choice (`intChoice`), interface parallel composition (`par`),
and finite-process event hiding (`hide`). -/
inductive CSPProc (E : Type) : Type where
  -- Deadlocked process `STOP` that performs no events.
  | stop : CSPProc E
  -- Event prefix `a → P` that offers `a` and then behaves as `P`.
  | pref (a : E) (P : CSPProc E) : CSPProc E
  -- External (deterministic) choice `P □ Q` resolved by the environment's first event.
  | extChoice (P Q : CSPProc E) : CSPProc E
  -- Internal (nondeterministic) choice `P ⊓ Q` resolved autonomously by the process.
  | intChoice (P Q : CSPProc E) : CSPProc E
  -- Interface parallel composition `P ‖_A Q` synchronizing on `A` and interleaving outside `A`.
  | par (A : Set E) (P Q : CSPProc E) : CSPProc E
  -- Event hiding `P \ H` concealing all events in `H` on finite (acyclic) processes.
  | hide (H : Set E) (P : CSPProc E) : CSPProc E

namespace CSPProc

/-- Structural upper bound on the length of any observable trace of a finite CSP process `P`. -/
def depth {E : Type} : CSPProc E → ℕ
  | stop => 0
  | pref _ P => P.depth + 1
  | extChoice P Q => max P.depth Q.depth
  | intChoice P Q => max P.depth Q.depth
  | par _ P Q => P.depth + Q.depth
  | hide _ P => P.depth

/-- Structural AST node count of a finite CSP process `P`. -/
def size {E : Type} : CSPProc E → ℕ
  | stop => 1
  | pref _ P => P.size + 1
  | extChoice P Q => P.size + Q.size + 1
  | intChoice P Q => P.size + Q.size + 1
  | par _ P Q => P.size + Q.size + 1
  | hide _ P => P.size + 1

/-- Every CSP process has positive AST size. -/
theorem size_pos {E : Type} (P : CSPProc E) : 0 < P.size := by
  cases P <;> simp [size]

/-- Finite guarded external choice `□_{(a, P) ∈ bs} (a → P)`, defaulting to `STOP` on `[]`. -/
def prefixChoice {E : Type} : List (E × CSPProc E) → CSPProc E
  | [] => .stop
  | (a, P) :: bs => .extChoice (.pref a P) (prefixChoice bs)

/-- `prefixChoice []` is `STOP`. -/
@[simp] theorem prefixChoice_nil {E : Type} :
    prefixChoice ([] : List (E × CSPProc E)) = .stop := rfl

/-- Unfolding lemma for `prefixChoice` on a cons list. -/
@[simp] theorem prefixChoice_cons {E : Type} (a : E) (P : CSPProc E)
    (bs : List (E × CSPProc E)) :
    prefixChoice ((a, P) :: bs) = .extChoice (.pref a P) (prefixChoice bs) := rfl

end CSPProc

/-! ## Section 2: Synchronous Trace Interleaving (`SyncInterleave`) -/

/-- `SyncInterleave A s t u` holds when trace `u` is a valid synchronization of left trace `s`
and right trace `t` over interface alphabet `A`: events in `A` occur jointly in `s`, `t`, and `u`,
while events outside `A` interleave independently from either `s` or `t`. -/
inductive SyncInterleave {E : Type} (A : Set E) : List E → List E → List E → Prop where
  -- Empty traces synchronize to the empty trace.
  | nil : SyncInterleave A [] [] []
  -- A shared event `a ∈ A` advances both component traces simultaneously.
  | sync {a : E} {s t u : List E} :
      a ∈ A → SyncInterleave A s t u → SyncInterleave A (a :: s) (a :: t) (a :: u)
  -- A private left event `a ∉ A` advances only the left trace.
  | left {a : E} {s t u : List E} :
      a ∉ A → SyncInterleave A s t u → SyncInterleave A (a :: s) t (a :: u)
  -- A private right event `a ∉ A` advances only the right trace.
  | right {a : E} {s t u : List E} :
      a ∉ A → SyncInterleave A s t u → SyncInterleave A s (a :: t) (a :: u)

namespace SyncInterleave

variable {E : Type} {A : Set E}

/-- Synchronous trace interleaving is symmetric in its two component traces. -/
theorem symm {s t u : List E} (h : SyncInterleave A s t u) : SyncInterleave A t s u := by
  induction h with
  | nil => exact .nil
  | sync ha _ ih => exact .sync ha ih
  | left hna _ ih => exact .right hna ih
  | right hna _ ih => exact .left hna ih

/-- Symmetry equivalence for `SyncInterleave`. -/
theorem symm_iff {s t u : List E} : SyncInterleave A s t u ↔ SyncInterleave A t s u :=
  ⟨symm, symm⟩

/-- An empty synchronized trace forces both component traces to be empty. -/
theorem eq_nil_of_out_nil {s t : List E} (h : SyncInterleave A s t []) : s = [] ∧ t = [] := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Characterization of `SyncInterleave A s t []`. -/
@[simp] theorem out_nil_iff {s t : List E} : SyncInterleave A s t [] ↔ s = [] ∧ t = [] := by
  constructor
  · exact eq_nil_of_out_nil
  · rintro ⟨rfl, rfl⟩; exact .nil

/-- Length of a synchronized trace never exceeds the sum of component trace lengths. -/
theorem length_le {s t u : List E} (h : SyncInterleave A s t u) :
    u.length ≤ s.length + t.length := by
  induction h with
  | nil => simp
  | sync _ _ ih => simp; omega
  | left _ _ ih => simp; omega
  | right _ _ ih => simp; omega

/-- Synchronous interleaving is closed under trace concatenation. -/
theorem append {s₁ s₂ t₁ t₂ u₁ u₂ : List E}
    (h₁ : SyncInterleave A s₁ t₁ u₁) (h₂ : SyncInterleave A s₂ t₂ u₂) :
    SyncInterleave A (s₁ ++ s₂) (t₁ ++ t₂) (u₁ ++ u₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | sync ha _ ih => exact .sync ha ih
  | left hna _ ih => exact .left hna ih
  | right hna _ ih => exact .right hna ih

/-- Appending a synchronized event `a ∈ A` to both components and output. -/
theorem snoc_sync {a : E} {s t u : List E} (ha : a ∈ A) (h : SyncInterleave A s t u) :
    SyncInterleave A (s ++ [a]) (t ++ [a]) (u ++ [a]) :=
  h.append (.sync ha .nil)

/-- Appending an unsynchronized left event `a ∉ A` to the left component and output. -/
theorem snoc_left {a : E} {s t u : List E} (hna : a ∉ A) (h : SyncInterleave A s t u) :
    SyncInterleave A (s ++ [a]) t (u ++ [a]) := by
  simpa using h.append (.left hna .nil)

/-- Appending an unsynchronized right event `a ∉ A` to the right component and output. -/
theorem snoc_right {a : E} {s t u : List E} (hna : a ∉ A) (h : SyncInterleave A s t u) :
    SyncInterleave A s (t ++ [a]) (u ++ [a]) := by
  simpa using h.append (.right hna .nil)

/-- Any split `u₁ ++ u₂` of a synchronized output lifts to matching splits of both component traces. -/
theorem prefix_split {s t u₁ u₂ : List E} (h : SyncInterleave A s t (u₁ ++ u₂)) :
    ∃ s₁ s₂ t₁ t₂,
      s = s₁ ++ s₂ ∧ t = t₁ ++ t₂ ∧
      SyncInterleave A s₁ t₁ u₁ ∧ SyncInterleave A s₂ t₂ u₂ := by
  induction u₁ generalizing s t with
  | nil =>
      exact ⟨[], s, [], t, rfl, rfl, .nil, h⟩
  | cons a u₁' ih =>
      cases h with
      | sync ha h' =>
          rcases ih h' with ⟨s₁, s₂, t₁, t₂, rfl, rfl, h1, h2⟩
          exact ⟨a :: s₁, s₂, a :: t₁, t₂, rfl, rfl, .sync ha h1, h2⟩
      | left hna h' =>
          rcases ih h' with ⟨s₁, s₂, t₁, t₂, rfl, rfl, h1, h2⟩
          exact ⟨a :: s₁, s₂, t₁, t₂, rfl, rfl, .left hna h1, h2⟩
      | right hna h' =>
          rcases ih h' with ⟨s₁, s₂, t₁, t₂, rfl, rfl, h1, h2⟩
          exact ⟨s₁, s₂, a :: t₁, t₂, rfl, rfl, .right hna h1, h2⟩

/-- Left-to-right associativity of synchronous trace interleaving for a fixed interface `A`. -/
theorem assoc_left {s t r uv w : List E}
    (h₁ : SyncInterleave A s t uv) (h₂ : SyncInterleave A uv r w) :
    ∃ vw, SyncInterleave A t r vw ∧ SyncInterleave A s vw w := by
  induction h₂ generalizing s t with
  | nil =>
      rcases eq_nil_of_out_nil h₁ with ⟨rfl, rfl⟩
      exact ⟨[], .nil, .nil⟩
  | sync ha h₂' ih =>
      cases h₁ with
      | sync _ h₁' =>
          rcases ih h₁' with ⟨vw', htr, hsvw⟩
          exact ⟨_ :: vw', .sync ha htr, .sync ha hsvw⟩
      | left hna _ => exact absurd ha hna
      | right hna _ => exact absurd ha hna
  | left hna h₂' ih =>
      cases h₁ with
      | sync ha _ => exact absurd ha hna
      | left _ h₁' =>
          rcases ih h₁' with ⟨vw, htr, hsvw⟩
          exact ⟨vw, htr, .left hna hsvw⟩
      | right _ h₁' =>
          rcases ih h₁' with ⟨vw', htr, hsvw⟩
          exact ⟨_ :: vw', .left hna htr, .right hna hsvw⟩
  | right hna h₂' ih =>
      rcases ih h₁ with ⟨vw', htr, hsvw⟩
      exact ⟨_ :: vw', .right hna htr, .right hna hsvw⟩

/-- Right-to-left associativity of synchronous trace interleaving for a fixed interface `A`. -/
theorem assoc_right {s t r vw w : List E}
    (h₁ : SyncInterleave A t r vw) (h₂ : SyncInterleave A s vw w) :
    ∃ uv, SyncInterleave A s t uv ∧ SyncInterleave A uv r w := by
  rcases assoc_left h₁.symm h₂.symm with ⟨ts, hts, hrts⟩
  exact ⟨ts, hts.symm, hrts.symm⟩

/-- Pure interleaving (`A = ∅`) with an empty right trace reproduces the left trace verbatim. -/
theorem nil_right_empty {s u : List E} : SyncInterleave (∅ : Set E) s [] u ↔ s = u := by
  constructor
  · intro h
    induction s generalizing u with
    | nil =>
        cases h
        rfl
    | cons a s ih =>
        cases h with
        | left _ h' => exact congrArg (a :: ·) (ih h')
  · rintro rfl
    induction s with
    | nil => exact .nil
    | cons a s ih => exact .left (Set.notMem_empty a) ih

/-- Pure interleaving (`A = ∅`) with an empty left trace reproduces the right trace verbatim. -/
theorem nil_left_empty {t u : List E} : SyncInterleave (∅ : Set E) [] t u ↔ t = u :=
  symm_iff.trans nil_right_empty

/-- Full synchronization (`A = Set.univ`) with an empty right trace forces both left and output
traces to be empty. -/
theorem nil_right_univ {s u : List E} :
    SyncInterleave (Set.univ : Set E) s [] u ↔ s = [] ∧ u = [] := by
  constructor
  · intro h
    cases h with
    | nil => exact ⟨rfl, rfl⟩
    | left hna _ => exact absurd (Set.mem_univ _) hna
  · rintro ⟨rfl, rfl⟩
    exact .nil

/-- Full synchronization (`A = Set.univ`) with an empty left trace forces both right and output
traces to be empty. -/
theorem nil_left_univ {t u : List E} :
    SyncInterleave (Set.univ : Set E) [] t u ↔ t = [] ∧ u = [] :=
  symm_iff.trans nil_right_univ

/-- Exact three-way inversion lemma for a non-empty synchronized trace `a :: u'`. -/
theorem cons_inv {a : E} {s t u' : List E} (h : SyncInterleave A s t (a :: u')) :
    (a ∈ A ∧ ∃ s' t', s = a :: s' ∧ t = a :: t' ∧ SyncInterleave A s' t' u') ∨
    (a ∉ A ∧ ∃ s', s = a :: s' ∧ SyncInterleave A s' t u') ∨
    (a ∉ A ∧ ∃ t', t = a :: t' ∧ SyncInterleave A s t' u') := by
  cases h with
  | sync ha h' => exact Or.inl ⟨ha, _, _, rfl, rfl, h'⟩
  | left hna h' => exact Or.inr (Or.inl ⟨hna, _, rfl, h'⟩)
  | right hna h' => exact Or.inr (Or.inr ⟨hna, _, rfl, h'⟩)

end SyncInterleave

/-! ## Section 3: Trace Hiding Relation (`HideTrace`) -/

/-- `HideTrace H s u` holds when `u` is obtained from trace `s` by removing every event in `H`
and preserving the order of all events outside `H`. -/
inductive HideTrace {E : Type} (H : Set E) : List E → List E → Prop where
  -- Hiding on the empty trace yields the empty trace.
  | nil : HideTrace H [] []
  -- A hidden event `a ∈ H` is omitted from the visible trace.
  | drop {a : E} {s u : List E} : a ∈ H → HideTrace H s u → HideTrace H (a :: s) u
  -- A visible event `a ∉ H` is retained in the visible trace.
  | keep {a : E} {s u : List E} : a ∉ H → HideTrace H s u → HideTrace H (a :: s) (a :: u)

namespace HideTrace

variable {E : Type} {H : Set E}

/-- Totality of trace hiding: every trace `s` has a hidden image `u`. -/
theorem exists_image (H : Set E) (s : List E) : ∃ u, HideTrace H s u := by
  induction s with
  | nil => exact ⟨[], .nil⟩
  | cons a s ih =>
      rcases ih with ⟨u, hu⟩
      by_cases ha : a ∈ H
      · exact ⟨u, .drop ha hu⟩
      · exact ⟨a :: u, .keep ha hu⟩

/-- Functionality of trace hiding: the hidden image of `s` is unique. -/
theorem unique {s u₁ u₂ : List E} (h₁ : HideTrace H s u₁) (h₂ : HideTrace H s u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | nil => cases h₂; rfl
  | drop ha _ ih =>
      cases h₂ with
      | drop _ h₂' => exact ih h₂'
      | keep hna _ => exact absurd ha hna
  | keep hna _ ih =>
      cases h₂ with
      | drop ha _ => exact absurd ha hna
      | keep _ h₂' => exact congrArg (_ :: ·) (ih h₂')

/-- Trace hiding cannot increase trace length. -/
theorem length_le {s u : List E} (h : HideTrace H s u) : u.length ≤ s.length := by
  induction h with
  | nil => simp
  | drop _ _ ih => simp; omega
  | keep _ _ ih => simp; omega

/-- Trace hiding distributes over list concatenation. -/
theorem append {s₁ s₂ u₁ u₂ : List E}
    (h₁ : HideTrace H s₁ u₁) (h₂ : HideTrace H s₂ u₂) :
    HideTrace H (s₁ ++ s₂) (u₁ ++ u₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | drop ha _ ih => exact .drop ha ih
  | keep hna _ ih => exact .keep hna ih

/-- Appending a hidden event `a ∈ H` leaves the visible trace unchanged. -/
theorem snoc_drop {a : E} {s u : List E} (ha : a ∈ H) (h : HideTrace H s u) :
    HideTrace H (s ++ [a]) u := by
  simpa using h.append (.drop ha .nil)

/-- Appending a visible event `a ∉ H` appends `a` to the visible trace. -/
theorem snoc_keep {a : E} {s u : List E} (hna : a ∉ H) (h : HideTrace H s u) :
    HideTrace H (s ++ [a]) (u ++ [a]) :=
  h.append (.keep hna .nil)

/-- Any prefix split `u₁ ++ u₂` of a hidden trace lifts to a split `s₁ ++ s₂` of the source trace. -/
theorem prefix_split {s u₁ u₂ : List E} (h : HideTrace H s (u₁ ++ u₂)) :
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ HideTrace H s₁ u₁ ∧ HideTrace H s₂ u₂ := by
  generalize hu : u₁ ++ u₂ = u at h
  induction h generalizing u₁ u₂ with
  | nil =>
      cases u₁ with
      | nil =>
          cases u₂ with
          | nil => exact ⟨[], [], rfl, .nil, .nil⟩
          | cons _ _ => cases hu
      | cons _ _ => cases hu
  | drop ha _ ih =>
      rcases ih hu with ⟨s₁, s₂, rfl, h1, h2⟩
      exact ⟨_ :: s₁, s₂, rfl, .drop ha h1, h2⟩
  | keep hna h' ih =>
      cases u₁ with
      | nil =>
          subst hu
          exact ⟨[], _ :: _, rfl, .nil, .keep hna h'⟩
      | cons b u₁' =>
          injection hu with hba hu'
          subst hba
          rcases ih hu' with ⟨s₁, s₂, rfl, h1, h2⟩
          exact ⟨_ :: s₁, s₂, rfl, .keep hna h1, h2⟩

/-- A trace hides to `[]` iff every event occurring in it belongs to `H`. -/
theorem nil_iff_all_mem {s : List E} : HideTrace H s [] ↔ ∀ a ∈ s, a ∈ H := by
  constructor
  · intro h
    induction s with
    | nil => intro _ ha; cases ha
    | cons a s ih =>
        cases h with
        | drop ha h' =>
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha
            · exact ih h' b hb'
  · intro hall
    induction s with
    | nil => exact .nil
    | cons a s ih =>
        exact .drop (hall a (List.mem_cons_self ..)) (ih fun b hb => hall b (List.mem_cons_of_mem a hb))

/-- Appending a suffix consisting solely of hidden events preserves the hidden trace. -/
theorem append_all_mem {s w u : List E} (h : HideTrace H s u) (hw : ∀ a ∈ w, a ∈ H) :
    HideTrace H (s ++ w) u := by
  simpa using h.append (nil_iff_all_mem.mpr hw)

/-- Hiding the empty event set `∅` is the identity relation on traces. -/
theorem empty_iff {s u : List E} : HideTrace (∅ : Set E) s u ↔ s = u := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | drop ha _ => exact False.elim ha
    | keep _ _ ih => exact congrArg (_ :: ·) ih
  · rintro rfl
    induction s with
    | nil => exact .nil
    | cons a s ih => exact .keep (Set.notMem_empty a) ih

end HideTrace

/-! ## Section 4: Traces Semantics and Healthiness Laws (`T1`, `T2`) -/

/-- The CSP traces model `traces P : Set (List E)`, assigning to every finite CSP process `P`
the set of finite event sequences it can engage in. -/
def traces {E : Type} : CSPProc E → Set (List E)
  | .stop => {[]}
  | .pref a P => {[]} ∪ { s | ∃ t ∈ traces P, s = a :: t }
  | .extChoice P Q => traces P ∪ traces Q
  | .intChoice P Q => traces P ∪ traces Q
  | .par A P Q => { u | ∃ s ∈ traces P, ∃ t ∈ traces Q, SyncInterleave A s t u }
  | .hide H P => { u | ∃ s ∈ traces P, HideTrace H s u }

/-- Trace characterization of `STOP`: only the empty trace `[]`. -/
@[simp] theorem mem_traces_stop {E : Type} {s : List E} :
    s ∈ traces (.stop : CSPProc E) ↔ s = [] := Iff.rfl

/-- Trace characterization of event prefix `a → P`. -/
@[simp] theorem mem_traces_pref {E : Type} {a : E} {P : CSPProc E} {s : List E} :
    s ∈ traces (.pref a P) ↔ s = [] ∨ ∃ t ∈ traces P, s = a :: t := Iff.rfl

/-- Trace characterization of external choice `P □ Q`. -/
@[simp] theorem mem_traces_extChoice {E : Type} {P Q : CSPProc E} {s : List E} :
    s ∈ traces (.extChoice P Q) ↔ s ∈ traces P ∨ s ∈ traces Q := Iff.rfl

/-- Trace characterization of internal choice `P ⊓ Q`. -/
@[simp] theorem mem_traces_intChoice {E : Type} {P Q : CSPProc E} {s : List E} :
    s ∈ traces (.intChoice P Q) ↔ s ∈ traces P ∨ s ∈ traces Q := Iff.rfl

/-- Trace characterization of interface parallel composition `P ‖_A Q`. -/
@[simp] theorem mem_traces_par {E : Type} {A : Set E} {P Q : CSPProc E} {u : List E} :
    u ∈ traces (.par A P Q) ↔ ∃ s ∈ traces P, ∃ t ∈ traces Q, SyncInterleave A s t u := Iff.rfl

/-- Trace characterization of event hiding `P \ H`. -/
@[simp] theorem mem_traces_hide {E : Type} {H : Set E} {P : CSPProc E} {u : List E} :
    u ∈ traces (.hide H P) ↔ ∃ s ∈ traces P, HideTrace H s u := Iff.rfl

/-- Every trace of a finite CSP process `P` has length bounded by `P.depth`. -/
theorem traces_length_le_depth {E : Type} (P : CSPProc E) {s : List E} (hs : s ∈ traces P) :
    s.length ≤ P.depth := by
  induction P generalizing s with
  | stop =>
      rcases hs with rfl
      simp [CSPProc.depth]
  | pref a P ih =>
      rcases hs with rfl | ⟨t, ht, rfl⟩
      · simp [CSPProc.depth]
      · have hle := ih ht
        simp [CSPProc.depth]
        omega
  | extChoice P Q ihP ihQ =>
      rcases hs with hP | hQ
      · exact le_trans (ihP hP) (le_max_left _ _)
      · exact le_trans (ihQ hQ) (le_max_right _ _)
  | intChoice P Q ihP ihQ =>
      rcases hs with hP | hQ
      · exact le_trans (ihP hP) (le_max_left _ _)
      · exact le_trans (ihQ hQ) (le_max_right _ _)
  | par A P Q ihP ihQ =>
      rcases hs with ⟨sp, hsp, sq, hsq, hinter⟩
      have hlen := hinter.length_le
      have hP := ihP hsp
      have hQ := ihQ hsq
      simp [CSPProc.depth]
      omega
  | hide H P ih =>
      rcases hs with ⟨sp, hsp, hhide⟩
      exact le_trans hhide.length_le (ih hsp)

/-- **CSP Trace Healthiness Axiom `T1`:** Every process admits the empty trace `[]`. -/
theorem traces_T1 {E : Type} (P : CSPProc E) : [] ∈ traces P := by
  induction P with
  | stop => rfl
  | pref a P _ => exact Or.inl rfl
  | extChoice P Q ihP _ => exact Or.inl ihP
  | intChoice P Q ihP _ => exact Or.inl ihP
  | par A P Q ihP ihQ => exact ⟨[], ihP, [], ihQ, .nil⟩
  | hide H P ih => exact ⟨[], ih, .nil⟩

/-- Every CSP process has a non-empty trace set. -/
theorem traces_nonempty {E : Type} (P : CSPProc E) : (traces P).Nonempty :=
  ⟨[], traces_T1 P⟩

/-- **CSP Trace Healthiness Axiom `T2` (Prefix Closure):** Every prefix of a trace of `P` is
itself a trace of `P`. -/
theorem traces_T2 {E : Type} (P : CSPProc E) {s t : List E} (h : s ++ t ∈ traces P) :
    s ∈ traces P := by
  induction P generalizing s t with
  | stop =>
      have hnil : s ++ t = [] := h
      exact (List.append_eq_nil_iff.mp hnil).1
  | pref a P ih =>
      rcases h with hnil | ⟨u, hu, heq⟩
      · exact Or.inl (List.append_eq_nil_iff.mp hnil).1
      · cases s with
        | nil => exact Or.inl rfl
        | cons b s' =>
            injection heq with hba hus
            subst hba
            exact Or.inr ⟨s', ih (hus ▸ hu), rfl⟩
  | extChoice P Q ihP ihQ =>
      rcases h with hP | hQ
      · exact Or.inl (ihP hP)
      · exact Or.inr (ihQ hQ)
  | intChoice P Q ihP ihQ =>
      rcases h with hP | hQ
      · exact Or.inl (ihP hP)
      · exact Or.inr (ihQ hQ)
  | par A P Q ihP ihQ =>
      rcases h with ⟨sp, hsp, sq, hsq, hinter⟩
      rcases hinter.prefix_split with ⟨s₁, s₂, t₁, t₂, rfl, rfl, h1, _⟩
      exact ⟨s₁, ihP hsp, t₁, ihQ hsq, h1⟩
  | hide H P ih =>
      rcases h with ⟨sp, hsp, hhide⟩
      rcases hhide.prefix_split with ⟨s₁, s₂, rfl, h1, _⟩
      exact ⟨s₁, ih hsp, h1⟩

/-- Exact trace characterization of guarded external choice `CSPProc.prefixChoice bs`. -/
theorem mem_traces_prefixChoice {E : Type} (bs : List (E × CSPProc E)) {s : List E} :
    s ∈ traces (CSPProc.prefixChoice bs) ↔
      s = [] ∨ ∃ a P t, (a, P) ∈ bs ∧ t ∈ traces P ∧ s = a :: t := by
  induction bs with
  | nil =>
      simp [CSPProc.prefixChoice]
  | cons hd tl ih =>
      rcases hd with ⟨a₀, P₀⟩
      simp only [CSPProc.prefixChoice, mem_traces_extChoice, mem_traces_pref, ih, List.mem_cons]
      constructor
      · rintro ((rfl | ⟨t, ht, rfl⟩) | (rfl | ⟨a, P, t, hmem, ht, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr ⟨a₀, P₀, t, Or.inl rfl, ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, P, t, Or.inr hmem, ht, rfl⟩
      · rintro (rfl | ⟨a, P, t, (heq | hmem), ht, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · injection heq with ha hP
          subst ha; subst hP
          exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, P, t, hmem, ht, rfl⟩)

/-! ## Section 5: Trace Refinement (`⊑_T`), Equivalence (`≡_T`), and Congruence -/

/-- **CSP Trace Refinement (`P ⊑_T Q`):** `Q` trace-refines `P` iff every trace of `Q` is already
allowed by `P` (`traces Q ⊆ traces P`). -/
def TraceRefines {E : Type} (P Q : CSPProc E) : Prop :=
  traces Q ⊆ traces P

/-- **CSP Trace Equivalence (`P ≡_T Q`):** `P` and `Q` have identical trace sets. -/
def TraceEquiv {E : Type} (P Q : CSPProc E) : Prop :=
  traces P = traces Q

-- Scoped infix notation for trace refinement.
scoped infix:50 " ⊑_T " => TraceRefines

-- Scoped infix notation for trace equivalence.
scoped infix:50 " ≡_T " => TraceEquiv

/-- Trace refinement is reflexive. -/
theorem traceRefines_refl {E : Type} (P : CSPProc E) : P ⊑_T P :=
  Set.Subset.refl _

/-- Trace refinement is transitive. -/
theorem traceRefines_trans {E : Type} {P Q R : CSPProc E}
    (hPQ : P ⊑_T Q) (hQR : Q ⊑_T R) : P ⊑_T R :=
  Set.Subset.trans hQR hPQ

/-- Trace equivalence is reflexive. -/
theorem traceEquiv_refl {E : Type} (P : CSPProc E) : P ≡_T P := rfl

/-- Trace equivalence is symmetric. -/
theorem traceEquiv_symm {E : Type} {P Q : CSPProc E} (h : P ≡_T Q) : Q ≡_T P := h.symm

/-- Trace equivalence is transitive. -/
theorem traceEquiv_trans {E : Type} {P Q R : CSPProc E}
    (hPQ : P ≡_T Q) (hQR : Q ≡_T R) : P ≡_T R := hPQ.trans hQR

/-- Trace equivalence coincides with mutual trace refinement. -/
theorem traceEquiv_iff_refines_both {E : Type} {P Q : CSPProc E} :
    P ≡_T Q ↔ (P ⊑_T Q ∧ Q ⊑_T P) :=
  ⟨fun h => ⟨by simp [TraceRefines, TraceEquiv] at h ⊢; rw [h],
             by simp [TraceRefines, TraceEquiv] at h ⊢; rw [h]⟩,
   fun ⟨h1, h2⟩ => Set.Subset.antisymm h2 h1⟩

/-- Every process trace-refines itself and is trace-refined by `STOP`. -/
theorem traceRefines_stop {E : Type} (P : CSPProc E) : P ⊑_T .stop := by
  intro s hs
  rcases hs with rfl
  exact traces_T1 P

/-- Prefix `a → ·` is monotone under trace refinement. -/
theorem traceRefines_pref {E : Type} (a : E) {P₁ P₂ : CSPProc E} (h : P₁ ⊑_T P₂) :
    .pref a P₁ ⊑_T .pref a P₂ := by
  intro s hs
  rcases hs with rfl | ⟨t, ht, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t, h ht, rfl⟩

/-- External choice `□` is monotone under trace refinement in both arguments. -/
theorem traceRefines_extChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ⊑_T P₂) (hQ : Q₁ ⊑_T Q₂) :
    .extChoice P₁ Q₁ ⊑_T .extChoice P₂ Q₂ := by
  intro s hs
  rcases hs with h1 | h2
  · exact Or.inl (hP h1)
  · exact Or.inr (hQ h2)

/-- Internal choice `⊓` is monotone under trace refinement in both arguments. -/
theorem traceRefines_intChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ⊑_T P₂) (hQ : Q₁ ⊑_T Q₂) :
    .intChoice P₁ Q₁ ⊑_T .intChoice P₂ Q₂ := by
  intro s hs
  rcases hs with h1 | h2
  · exact Or.inl (hP h1)
  · exact Or.inr (hQ h2)

/-- Interface parallel composition `‖_A` is monotone under trace refinement in both arguments. -/
theorem traceRefines_par {E : Type} (A : Set E) {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ⊑_T P₂) (hQ : Q₁ ⊑_T Q₂) :
    .par A P₁ Q₁ ⊑_T .par A P₂ Q₂ := by
  intro u hu
  rcases hu with ⟨s, hs, t, ht, hinter⟩
  exact ⟨s, hP hs, t, hQ ht, hinter⟩

/-- Event hiding `\ H` is monotone under trace refinement. -/
theorem traceRefines_hide {E : Type} (H : Set E) {P₁ P₂ : CSPProc E} (h : P₁ ⊑_T P₂) :
    .hide H P₁ ⊑_T .hide H P₂ := by
  intro u hu
  rcases hu with ⟨s, hs, hhide⟩
  exact ⟨s, h hs, hhide⟩

/-- Prefix congruence under trace equivalence. -/
theorem traceEquiv_pref {E : Type} (a : E) {P₁ P₂ : CSPProc E} (h : P₁ ≡_T P₂) :
    .pref a P₁ ≡_T .pref a P₂ := by
  rw [traceEquiv_iff_refines_both] at h ⊢
  exact ⟨traceRefines_pref a h.1, traceRefines_pref a h.2⟩

/-- External choice congruence under trace equivalence. -/
theorem traceEquiv_extChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ≡_T P₂) (hQ : Q₁ ≡_T Q₂) :
    .extChoice P₁ Q₁ ≡_T .extChoice P₂ Q₂ := by
  rw [traceEquiv_iff_refines_both] at hP hQ ⊢
  exact ⟨traceRefines_extChoice hP.1 hQ.1, traceRefines_extChoice hP.2 hQ.2⟩

/-- Internal choice congruence under trace equivalence. -/
theorem traceEquiv_intChoice {E : Type} {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ≡_T P₂) (hQ : Q₁ ≡_T Q₂) :
    .intChoice P₁ Q₁ ≡_T .intChoice P₂ Q₂ := by
  rw [traceEquiv_iff_refines_both] at hP hQ ⊢
  exact ⟨traceRefines_intChoice hP.1 hQ.1, traceRefines_intChoice hP.2 hQ.2⟩

/-- Interface parallel congruence under trace equivalence. -/
theorem traceEquiv_par {E : Type} (A : Set E) {P₁ P₂ Q₁ Q₂ : CSPProc E}
    (hP : P₁ ≡_T P₂) (hQ : Q₁ ≡_T Q₂) :
    .par A P₁ Q₁ ≡_T .par A P₂ Q₂ := by
  rw [traceEquiv_iff_refines_both] at hP hQ ⊢
  exact ⟨traceRefines_par A hP.1 hQ.1, traceRefines_par A hP.2 hQ.2⟩

/-- Event hiding congruence under trace equivalence. -/
theorem traceEquiv_hide {E : Type} (H : Set E) {P₁ P₂ : CSPProc E} (h : P₁ ≡_T P₂) :
    .hide H P₁ ≡_T .hide H P₂ := by
  rw [traceEquiv_iff_refines_both] at h ⊢
  exact ⟨traceRefines_hide H h.1, traceRefines_hide H h.2⟩

/-- **Trace-Model Blindness to Nondeterminism:** External choice `P □ Q` and internal choice
`P ⊓ Q` have identical trace sets for every pair of processes `P` and `Q`. -/
theorem traces_extChoice_eq_intChoice {E : Type} (P Q : CSPProc E) :
    traces (.extChoice P Q) = traces (.intChoice P Q) := rfl

/-- `P □ Q` and `P ⊓ Q` are always trace-equivalent (`P □ Q ≡_T P ⊓ Q`). -/
theorem traceEquiv_extChoice_intChoice {E : Type} (P Q : CSPProc E) :
    .extChoice P Q ≡_T .intChoice P Q := rfl

/-- Bundled summary of the CSP traces model: healthiness axioms `T1`–`T2`, finite-depth bound,
trace-refinement preorder, and monotonicity of every CSP combinator. -/
theorem hoare78_traces_model_core {E : Type} :
    (∀ P : CSPProc E, [] ∈ traces P) ∧
    (∀ (P : CSPProc E) (s t : List E), s ++ t ∈ traces P → s ∈ traces P) ∧
    (∀ (P : CSPProc E) (s : List E), s ∈ traces P → s.length ≤ P.depth) ∧
    (∀ (a : E) (P₁ P₂ : CSPProc E), P₁ ⊑_T P₂ → .pref a P₁ ⊑_T .pref a P₂) ∧
    (∀ (P₁ P₂ Q₁ Q₂ : CSPProc E), P₁ ⊑_T P₂ → Q₁ ⊑_T Q₂ →
      .extChoice P₁ Q₁ ⊑_T .extChoice P₂ Q₂ ∧ .intChoice P₁ Q₁ ⊑_T .intChoice P₂ Q₂) ∧
    (∀ (A : Set E) (P₁ P₂ Q₁ Q₂ : CSPProc E), P₁ ⊑_T P₂ → Q₁ ⊑_T Q₂ →
      .par A P₁ Q₁ ⊑_T .par A P₂ Q₂) ∧
    (∀ (H : Set E) (P₁ P₂ : CSPProc E), P₁ ⊑_T P₂ → .hide H P₁ ⊑_T .hide H P₂) :=
  ⟨traces_T1, fun P _ _ h => traces_T2 P h, fun P _ h => traces_length_le_depth P h,
   fun a _ _ h => traceRefines_pref a h,
   fun _ _ _ _ hP hQ => ⟨traceRefines_extChoice hP hQ, traceRefines_intChoice hP hQ⟩,
   fun A _ _ _ _ hP hQ => traceRefines_par A hP hQ,
   fun H _ _ h => traceRefines_hide H h⟩

end PNP.Hoare78CSPSyntaxTraceCore
