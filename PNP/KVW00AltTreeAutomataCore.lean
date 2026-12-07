/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-!
# Alternating Tree Automata, Weak Stratification, and Complementation by Dualization (KVW 2000)

This module develops the foundational theory of positive Boolean formulas, finite serial Kripke
structures, alternating tree automata (`ATA`), and weak alternating tree automata (`WATA`)
following Orna Kupferman, Moshe Y. Vardi, and Pierre Wolper, *An automata-theoretic approach to
branching-time model checking* (J. ACM 47(2):312–360, March 2000, `doi:10.1145/333979.333987`,
Sections 2–3):

1. **Positive Boolean formulas (`PosBool`):** syntax (`tt`, `ff`, `var`, `and`, `or`), Boolean
   evaluation `PosBool.eval`, propositional satisfaction `PosBool.Sat`, monotonicity, structural
   dualization `PosBool.dual` (`dual_dual`, `eval_dual`, `sat_dual_iff`), variable renaming `map`,
   monadic substitution `bind`, and finite conjunction/disjunction combinators.
2. **Finite serial Kripke structures (`KripkeStruct`):** finite state space `Fin numStates`,
   concrete successor adjacency lists `succ`, atomic proposition labeling `label`, seriality
   `serial`, infinite paths `IsPath`, and the 1-state loop structure `unitKripke`.
3. **Alternating and weak alternating tree automata (`ATA`, `WATA`):** transitions over
   `PosBool (Move (Fin numStates))` with modal directions `here` (same-state), `box` (universal
   next), and `diamond` (existential next). A `WATA` partitions states by `rank : Fin numStates → ℕ`
   into accepting/rejecting strata (`stratumAcc`) where `here` strictly decreases rank and
   `box`/`diamond` weakly decrease rank.
4. **Game-theoretic run-tree semantics and acceptance collapse:** history-dependent winning
   strategies for Automaton against Pathfinder (`ValidStrategy`, `ConsistentWith`), Büchi
   acceptance (`ATAAccepts`), co-Büchi acceptance, and eventual-stratum weak acceptance
   (`WATAAccepts`). Along every rank-nonincreasing infinite play of a `WATA`, Büchi, co-Büchi,
   and weak acceptance coincide (`wata_buchi_iff_coBuchi`, `wata_coBuchi_iff_weak`,
   `wata_accepts_iff_ataAccepts`).
5. **Bottom-up stratum fixpoint characterization and Complementation by Dualization:**
   stratum-by-stratum least/greatest fixpoint solver `solveUpTo` stabilizes within
   `stratumCard A r * K.numStates` rounds per stratum, agrees identically with game-theoretic
   acceptance (`solveUpTo_iff_wataAcceptsFrom`), and flips bit-for-bit under dualization
   (`solveUpTo_dual`), yielding exact complementation by dualization
   (`wata_dual_complementation`: `WATAAccepts A.dual K s ↔ ¬ WATAAccepts A K s`).
6. **Compositional `WATA` builders (`single`, `addTopUnary`, `addTopBinary`):** size-exact
   stratified state-space constructors preserving sub-automaton semantics and the singleton-stratum
   (very-weak) invariant `IsVeryWeak`.

## Prior Art Credit

The weak alternating tree automaton model, the equivalence of Büchi, co-Büchi, and weak
acceptance on stratified automata, and linear-size complementation via transition dualization are
due to Muller–Saoudi–Schupp (1986, 1992), Bernholtz–Vardi–Wolper (1994), and
Kupferman–Vardi–Wolper (J. ACM 47(2), 2000, Sections 2–3).
-/

namespace PNP.KVW00AltTreeAutomataCore

/-! ## Section 1: Positive Boolean Formulas (`PosBool`) -/

/-- Positive Boolean formulas over an atom type `α` (monotone Boolean combinations without
negation). -/
inductive PosBool (α : Type) where
  -- Constant truth `⊤`.
  | tt : PosBool α
  -- Constant falsehood `⊥`.
  | ff : PosBool α
  -- Positive variable occurrence.
  | var : α → PosBool α
  -- Conjunction `f ∧ g`.
  | and : PosBool α → PosBool α → PosBool α
  -- Disjunction `f ∨ g`.
  | or : PosBool α → PosBool α → PosBool α
  deriving DecidableEq, Repr

namespace PosBool

variable {α β γ : Type}

/-- Syntactic node count of a positive Boolean formula. -/
def size : PosBool α → Nat
  | .tt => 1
  | .ff => 1
  | .var _ => 1
  | .and f g => 1 + f.size + g.size
  | .or f g => 1 + f.size + g.size

/-- List of all variable occurrences appearing in a positive Boolean formula. -/
def vars : PosBool α → List α
  | .tt => []
  | .ff => []
  | .var x => [x]
  | .and f g => f.vars ++ g.vars
  | .or f g => f.vars ++ g.vars

/-- Predicate asserting that every variable appearing in a formula satisfies `P`. -/
def AllVars (P : α → Prop) : PosBool α → Prop
  | .tt => True
  | .ff => True
  | .var x => P x
  | .and f g => f.AllVars P ∧ g.AllVars P
  | .or f g => f.AllVars P ∧ g.AllVars P

/-- `AllVars P f` holds if and only if `P x` holds for every `x ∈ f.vars`. -/
theorem allVars_iff_mem_vars (P : α → Prop) (f : PosBool α) :
    f.AllVars P ↔ ∀ x ∈ f.vars, P x := by
  induction f with
  | tt => simp [AllVars, vars]
  | ff => simp [AllVars, vars]
  | var x => simp [AllVars, vars]
  | and f g ihf ihg =>
    simp only [AllVars, vars, List.mem_append, ihf, ihg]
    exact ⟨fun ⟨hf, hg⟩ x hx => hx.elim (hf x) (hg x),
      fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩
  | or f g ihf ihg =>
    simp only [AllVars, vars, List.mem_append, ihf, ihg]
    exact ⟨fun ⟨hf, hg⟩ x hx => hx.elim (hf x) (hg x),
      fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩

/-- Weakening of `AllVars` along pointwise implication. -/
theorem allVars_mono {P Q : α → Prop} (hPQ : ∀ x, P x → Q x) {f : PosBool α}
    (hf : f.AllVars P) : f.AllVars Q := by
  rw [allVars_iff_mem_vars] at hf ⊢
  exact fun x hx => hPQ x (hf x hx)

/-- Computable Boolean evaluation of a positive Boolean formula under valuation `v`. -/
def eval (v : α → Bool) : PosBool α → Bool
  | .tt => true
  | .ff => false
  | .var x => v x
  | .and f g => f.eval v && g.eval v
  | .or f g => f.eval v || g.eval v

/-- Propositional satisfaction of a positive Boolean formula over a predicate `P : α → Prop`. -/
def Sat (P : α → Prop) : PosBool α → Prop
  | .tt => True
  | .ff => False
  | .var x => P x
  | .and f g => f.Sat P ∧ g.Sat P
  | .or f g => f.Sat P ∨ g.Sat P

/-- Boolean evaluation agrees with propositional satisfaction under `fun x => v x = true`. -/
theorem eval_eq_true_iff_sat (v : α → Bool) (f : PosBool α) :
    f.eval v = true ↔ f.Sat (fun x => v x = true) := by
  induction f with
  | tt => simp [eval, Sat]
  | ff => simp [eval, Sat]
  | var x => simp [eval, Sat]
  | and f g ihf ihg => simp [eval, Sat, Bool.and_eq_true, ihf, ihg]
  | or f g ihf ihg => simp [eval, Sat, Bool.or_eq_true, ihf, ihg]

/-- Propositional satisfaction is monotone in the predicate `P`. -/
theorem sat_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) {f : PosBool α}
    (hf : f.Sat P) : f.Sat Q := by
  induction f with
  | tt => trivial
  | ff => exact hf
  | var x => exact h x hf
  | and f g ihf ihg => exact ⟨ihf hf.1, ihg hf.2⟩
  | or f g ihf ihg => exact hf.elim (fun h1 => Or.inl (ihf h1)) (fun h2 => Or.inr (ihg h2))

/-- Boolean evaluation is monotone in the Boolean valuation `v`. -/
theorem eval_mono {v₁ v₂ : α → Bool} (h : ∀ x, v₁ x = true → v₂ x = true) {f : PosBool α}
    (hf : f.eval v₁ = true) : f.eval v₂ = true :=
  (eval_eq_true_iff_sat v₂ f).mpr (sat_mono h ((eval_eq_true_iff_sat v₁ f).mp hf))

/-- Satisfaction depends only on variables occurring in the formula. -/
theorem sat_congr {P Q : α → Prop} {f : PosBool α} (h : ∀ x ∈ f.vars, P x ↔ Q x) :
    f.Sat P ↔ f.Sat Q := by
  induction f with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | var x => exact h x (by simp [vars])
  | and f g ihf ihg =>
    exact and_congr
      (ihf fun x hx => h x (by simp [vars, hx]))
      (ihg fun x hx => h x (by simp [vars, hx]))
  | or f g ihf ihg =>
    exact or_congr
      (ihf fun x hx => h x (by simp [vars, hx]))
      (ihg fun x hx => h x (by simp [vars, hx]))

/-- Evaluation depends only on variables occurring in the formula. -/
theorem eval_congr {v₁ v₂ : α → Bool} {f : PosBool α} (h : ∀ x ∈ f.vars, v₁ x = v₂ x) :
    f.eval v₁ = f.eval v₂ := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_eq_true_iff_sat, eval_eq_true_iff_sat]
  exact sat_congr fun x hx => by rw [h x hx]

/-- Structural dual of a positive Boolean formula, swapping `tt ↔ ff` and `and ↔ or`. -/
def dual : PosBool α → PosBool α
  | .tt => .ff
  | .ff => .tt
  | .var x => .var x
  | .and f g => .or f.dual g.dual
  | .or f g => .and f.dual g.dual

/-- Dualization is an involution: `f.dual.dual = f`. -/
@[simp] theorem dual_dual (f : PosBool α) : f.dual.dual = f := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f g ihf ihg => simp [dual, ihf, ihg]
  | or f g ihf ihg => simp [dual, ihf, ihg]

/-- Dualization preserves the exact list of variable occurrences. -/
@[simp] theorem vars_dual (f : PosBool α) : f.dual.vars = f.vars := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f g ihf ihg => simp [dual, vars, ihf, ihg]
  | or f g ihf ihg => simp [dual, vars, ihf, ihg]

/-- Dualization preserves `AllVars P`. -/
@[simp] theorem allVars_dual (P : α → Prop) (f : PosBool α) :
    f.dual.AllVars P ↔ f.AllVars P := by
  rw [allVars_iff_mem_vars, allVars_iff_mem_vars, vars_dual]

/-- De Morgan law for Boolean evaluation of `PosBool.dual`. -/
theorem eval_dual (v : α → Bool) (f : PosBool α) :
    f.dual.eval v = !(f.eval fun x => !v x) := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var x => simp [dual, eval]
  | and f g ihf ihg => simp [dual, eval, ihf, ihg]
  | or f g ihf ihg => simp [dual, eval, ihf, ihg]

/-- Propositional De Morgan law for `PosBool.dual`: `f.dual` holds on `P` iff `f` fails on
`fun x => ¬ P x`. -/
theorem sat_dual_iff (P : α → Prop) (f : PosBool α) :
    f.dual.Sat P ↔ ¬ f.Sat (fun x => ¬ P x) := by
  induction f with
  | tt => simp [dual, Sat]
  | ff => simp [dual, Sat]
  | var x => simp [dual, Sat]
  | and f g ihf ihg =>
    simp only [dual, Sat, ihf, ihg]
    exact not_and_or.symm
  | or f g ihf ihg =>
    simp only [dual, Sat, ihf, ihg]
    exact not_or.symm

/-- Functorial renaming of variables in a positive Boolean formula. -/
def map (g : α → β) : PosBool α → PosBool β
  | .tt => .tt
  | .ff => .ff
  | .var x => .var (g x)
  | .and f₁ f₂ => .and (f₁.map g) (f₂.map g)
  | .or f₁ f₂ => .or (f₁.map g) (f₂.map g)

/-- Mapping with the identity function is the identity. -/
@[simp] theorem map_id (f : PosBool α) : f.map id = f := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f₁ f₂ ih1 ih2 => simp [map, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [map, ih1, ih2]

/-- Mapping composes functorially. -/
theorem map_comp (g : β → γ) (h : α → β) (f : PosBool α) :
    (f.map h).map g = f.map (g ∘ h) := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f₁ f₂ ih1 ih2 => simp [map, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [map, ih1, ih2]

/-- Mapping commutes with dualization. -/
theorem dual_map (g : α → β) (f : PosBool α) : (f.map g).dual = f.dual.map g := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f₁ f₂ ih1 ih2 => simp [map, dual, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [map, dual, ih1, ih2]

/-- Variables of `f.map g` are `f.vars.map g`. -/
@[simp] theorem vars_map (g : α → β) (f : PosBool α) : (f.map g).vars = f.vars.map g := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f₁ f₂ ih1 ih2 => simp [map, vars, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [map, vars, ih1, ih2]

/-- `AllVars` pulls back along `map`. -/
@[simp] theorem allVars_map (P : β → Prop) (g : α → β) (f : PosBool α) :
    (f.map g).AllVars P ↔ f.AllVars (P ∘ g) := by
  rw [allVars_iff_mem_vars, allVars_iff_mem_vars, vars_map]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Function.comp_apply]

/-- Evaluation pulls back along `map`. -/
@[simp] theorem eval_map (v : β → Bool) (g : α → β) (f : PosBool α) :
    (f.map g).eval v = f.eval (v ∘ g) := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f₁ f₂ ih1 ih2 => simp [map, eval, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [map, eval, ih1, ih2]

/-- Satisfaction pulls back along `map`. -/
@[simp] theorem sat_map (P : β → Prop) (g : α → β) (f : PosBool α) :
    (f.map g).Sat P ↔ f.Sat (P ∘ g) := by
  induction f with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | var _ => exact Iff.rfl
  | and f₁ f₂ ih1 ih2 => simp [map, Sat, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [map, Sat, ih1, ih2]

/-- Monadic substitution of formulas for variables in `PosBool`. -/
def bind (f : PosBool α) (g : α → PosBool β) : PosBool β :=
  match f with
  | .tt => .tt
  | .ff => .ff
  | .var x => g x
  | .and f₁ f₂ => .and (f₁.bind g) (f₂.bind g)
  | .or f₁ f₂ => .or (f₁.bind g) (f₂.bind g)

/-- Evaluation of `bind` evaluates the outer formula over evaluated substitutions. -/
theorem eval_bind (v : β → Bool) (f : PosBool α) (g : α → PosBool β) :
    (f.bind g).eval v = f.eval (fun x => (g x).eval v) := by
  induction f with
  | tt => rfl
  | ff => rfl
  | var _ => rfl
  | and f₁ f₂ ih1 ih2 => simp [bind, eval, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [bind, eval, ih1, ih2]

/-- `AllVars` on a substituted formula holds iff every substituted formula satisfies `AllVars`. -/
theorem allVars_bind (P : β → Prop) (f : PosBool α) (g : α → PosBool β) :
    (f.bind g).AllVars P ↔ f.AllVars (fun x => (g x).AllVars P) := by
  induction f with
  | tt => simp [bind, AllVars]
  | ff => simp [bind, AllVars]
  | var _ => simp [bind, AllVars]
  | and f₁ f₂ ih1 ih2 => simp [bind, AllVars, ih1, ih2]
  | or f₁ f₂ ih1 ih2 => simp [bind, AllVars, ih1, ih2]

/-- Finite conjunction of a list of positive Boolean formulas (empty list is `tt`). -/
def conjList : List (PosBool α) → PosBool α
  | [] => .tt
  | f :: fs => .and f (conjList fs)

/-- Finite disjunction of a list of positive Boolean formulas (empty list is `ff`). -/
def disjList : List (PosBool α) → PosBool α
  | [] => .ff
  | f :: fs => .or f (disjList fs)

/-- Evaluation of `conjList` equals `List.all` of evaluations. -/
@[simp] theorem eval_conjList (v : α → Bool) (fs : List (PosBool α)) :
    (conjList fs).eval v = fs.all (fun f => f.eval v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [conjList, eval, ih]

/-- Evaluation of `disjList` equals `List.any` of evaluations. -/
@[simp] theorem eval_disjList (v : α → Bool) (fs : List (PosBool α)) :
    (disjList fs).eval v = fs.any (fun f => f.eval v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [disjList, eval, ih]

/-- `AllVars` on `conjList` holds iff it holds for every formula in the list. -/
theorem allVars_conjList (P : α → Prop) (fs : List (PosBool α)) :
    (conjList fs).AllVars P ↔ ∀ f ∈ fs, f.AllVars P := by
  induction fs with
  | nil => simp [conjList, AllVars]
  | cons f fs ih =>
    simp only [conjList, AllVars, ih, List.mem_cons, forall_eq_or_imp]

/-- `AllVars` on `disjList` holds iff it holds for every formula in the list. -/
theorem allVars_disjList (P : α → Prop) (fs : List (PosBool α)) :
    (disjList fs).AllVars P ↔ ∀ f ∈ fs, f.AllVars P := by
  induction fs with
  | nil => simp [disjList, AllVars]
  | cons f fs ih =>
    simp only [disjList, AllVars, ih, List.mem_cons, forall_eq_or_imp]

/-- Dual of a finite conjunction is the finite disjunction of duals. -/
theorem dual_conjList (fs : List (PosBool α)) :
    (conjList fs).dual = disjList (fs.map dual) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [conjList, disjList, dual, ih]

/-- Dual of a finite disjunction is the finite conjunction of duals. -/
theorem dual_disjList (fs : List (PosBool α)) :
    (disjList fs).dual = conjList (fs.map dual) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [conjList, disjList, dual, ih]

end PosBool

/-! ## Section 2: Finite Serial Kripke Structures (`KripkeStruct`) -/

/-- A finite, total (serial) Kripke structure over atomic proposition type `AP`. States are
indexed by `Fin numStates`, with concrete successor lists `succ` and proposition valuation
`label`. Seriality (`0 < (succ s).length`) guarantees that every state initiates at least one
infinite computation path, matching standard CTL and KVW00 branching-time semantics. -/
structure KripkeStruct (AP : Type) where
  -- Number of states in the Kripke structure.
  numStates : Nat
  -- Finite adjacency list of successor states from each state.
  succ : Fin numStates → List (Fin numStates)
  -- Atomic proposition labeling at each state.
  label : Fin numStates → AP → Bool
  -- Seriality: every state has at least one outgoing transition.
  serial : ∀ s : Fin numStates, 0 < (succ s).length

namespace KripkeStruct

variable {AP : Type}

/-- An infinite path `π : ℕ → Fin K.numStates` in `K` starting at `s`. -/
def IsPath (K : KripkeStruct AP) (s : Fin K.numStates) (π : Nat → Fin K.numStates) : Prop :=
  π 0 = s ∧ ∀ i : Nat, π (i + 1) ∈ K.succ (π i)

/-- Tail of an infinite path obtained by dropping its first step. -/
theorem isPath_shift {K : KripkeStruct AP} {s : Fin K.numStates} {π : Nat → Fin K.numStates}
    (hπ : K.IsPath s π) : K.IsPath (π 1) (fun i => π (i + 1)) :=
  ⟨rfl, fun i => hπ.2 (i + 1)⟩

/-- Prepending a predecessor `s` to a path starting at `s' ∈ K.succ s` yields a path from `s`. -/
theorem isPath_cons {K : KripkeStruct AP} {s s' : Fin K.numStates}
    (hs' : s' ∈ K.succ s) {π : Nat → Fin K.numStates} (hπ : K.IsPath s' π) :
    K.IsPath s (fun i => match i with | 0 => s | i + 1 => π i) := by
  refine ⟨rfl, fun i => ?_⟩
  cases i with
  | zero => simpa [hπ.1] using hs'
  | succ k => exact hπ.2 k

/-- Default first successor of a state in a serial Kripke structure. -/
def firstSucc (K : KripkeStruct AP) (s : Fin K.numStates) : Fin K.numStates :=
  (K.succ s)[0]'(K.serial s)

/-- The default first successor lies in `K.succ s`. -/
theorem firstSucc_mem (K : KripkeStruct AP) (s : Fin K.numStates) :
    K.firstSucc s ∈ K.succ s :=
  List.getElem_mem (K.serial s)

/-- Canonical infinite path from any state `s` obtained by repeatedly taking `firstSucc`. -/
def defaultPath (K : KripkeStruct AP) (s : Fin K.numStates) : Nat → Fin K.numStates
  | 0 => s
  | i + 1 => K.firstSucc (K.defaultPath s i)

/-- Every state in a serial Kripke structure initiates an infinite path. -/
theorem exists_path_from (K : KripkeStruct AP) (s : Fin K.numStates) :
    ∃ π, K.IsPath s π :=
  ⟨K.defaultPath s, rfl, fun i => K.firstSucc_mem (K.defaultPath s i)⟩

/-- The canonical 1-state self-loop Kripke structure over the singleton alphabet `Unit`
(representing the unique 1-letter infinite unary tree in KVW00 §3.2). -/
def unitKripke : KripkeStruct Unit where
  numStates := 1
  succ := fun _ => [⟨0, Nat.zero_lt_one⟩]
  label := fun _ _ => true
  serial := fun _ => Nat.zero_lt_one

end KripkeStruct

/-! ## Section 3: Modal Moves and Transition Evaluation -/

/-- Modal transition atoms of a symmetric alternating tree automaton over state space `Q`:
staying at the current Kripke state (`here`), universally branching to all successors (`box`),
or existentially choosing a successor (`diamond`). -/
inductive Move (Q : Type) where
  -- Epsilon / same-state transition to automaton state `q` at the current Kripke state.
  | here : Q → Move Q
  -- Universal next-state transition `□ q`: `q` must hold at every Kripke successor.
  | box : Q → Move Q
  -- Existential next-state transition `◇ q`: `q` must hold at some Kripke successor.
  | diamond : Q → Move Q
  deriving DecidableEq, Repr

namespace Move

variable {Q R : Type}

/-- Target automaton state referenced by a modal move. -/
def target : Move Q → Q
  | .here q => q
  | .box q => q
  | .diamond q => q

/-- Dual modal move, fixing `here` and swapping `box ↔ diamond`. -/
def dual : Move Q → Move Q
  | .here q => .here q
  | .box q => .diamond q
  | .diamond q => .box q

/-- Dualizing a modal move twice is the identity. -/
@[simp] theorem dual_dual (m : Move Q) : m.dual.dual = m := by
  cases m <;> rfl

/-- Dualizing preserves the target state. -/
@[simp] theorem target_dual (m : Move Q) : m.dual.target = m.target := by
  cases m <;> rfl

/-- Functorial renaming of the target state in a modal move. -/
def map (g : Q → R) : Move Q → Move R
  | .here q => .here (g q)
  | .box q => .box (g q)
  | .diamond q => .diamond (g q)

/-- `Move.map` commutes with `Move.dual`. -/
@[simp] theorem dual_map (g : Q → R) (m : Move Q) : (m.map g).dual = m.dual.map g := by
  cases m <;> rfl

end Move

/-- Propositional satisfaction of a transition formula `f : PosBool (Move Q)` at Kripke state `s`
relative to an obligation predicate `S : Q × Fin K.numStates → Prop`. -/
def StepSat {AP Q : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (S : Q × Fin K.numStates → Prop) (f : PosBool (Move Q)) : Prop :=
  f.Sat fun m =>
    match m with
    | .here q' => S (q', s)
    | .box q' => ∀ s' ∈ K.succ s, S (q', s')
    | .diamond q' => ∃ s' ∈ K.succ s, S (q', s')

/-- Computable Boolean evaluation of a transition formula `f : PosBool (Move Q)` at Kripke state
`s` relative to a Boolean table `v : Q × Fin K.numStates → Bool`. -/
def evalStep {AP Q : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (v : Q × Fin K.numStates → Bool) (f : PosBool (Move Q)) : Bool :=
  f.eval fun m =>
    match m with
    | .here q' => v (q', s)
    | .box q' => (K.succ s).all fun s' => v (q', s')
    | .diamond q' => (K.succ s).any fun s' => v (q', s')

/-- `evalStep` agrees with `StepSat` under `fun p => v p = true`. -/
theorem evalStep_eq_true_iff_stepSat {AP Q : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (v : Q × Fin K.numStates → Bool) (f : PosBool (Move Q)) :
    evalStep K s v f = true ↔ StepSat K s (fun p => v p = true) f := by
  rw [evalStep, PosBool.eval_eq_true_iff_sat, StepSat]
  apply PosBool.sat_congr
  intro m _
  cases m with
  | here q' => exact Iff.rfl
  | box q' => simp [List.all_eq_true]
  | diamond q' => simp [List.any_eq_true]

/-- Monotonicity of `StepSat` in the obligation predicate `S`. -/
theorem stepSat_mono {AP Q : Type} {K : KripkeStruct AP} {s : Fin K.numStates}
    {S₁ S₂ : Q × Fin K.numStates → Prop} (h : ∀ p, S₁ p → S₂ p)
    {f : PosBool (Move Q)} (hf : StepSat K s S₁ f) : StepSat K s S₂ f := by
  refine PosBool.sat_mono (fun m hm => ?_) hf
  cases m with
  | here q' => exact h (q', s) hm
  | box q' => exact fun s' hs' => h (q', s') (hm s' hs')
  | diamond q' => exact let ⟨s', hs', hS⟩ := hm; ⟨s', hs', h (q', s') hS⟩

/-- Monotonicity of `evalStep` in the Boolean valuation `v`. -/
theorem evalStep_mono {AP Q : Type} {K : KripkeStruct AP} {s : Fin K.numStates}
    {v₁ v₂ : Q × Fin K.numStates → Bool} (h : ∀ p, v₁ p = true → v₂ p = true)
    {f : PosBool (Move Q)} (hf : evalStep K s v₁ f = true) : evalStep K s v₂ f = true :=
  (evalStep_eq_true_iff_stepSat K s v₂ f).mpr
    (stepSat_mono h ((evalStep_eq_true_iff_stepSat K s v₁ f).mp hf))

/-- De Morgan law for `evalStep` under simultaneous formula and modal dualization. -/
theorem evalStep_dual {AP Q : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (v : Q × Fin K.numStates → Bool) (f : PosBool (Move Q)) :
    evalStep K s v (f.dual.map Move.dual) = !(evalStep K s (fun p => !v p) f) := by
  unfold evalStep
  rw [PosBool.eval_map, PosBool.eval_dual]
  congr 1
  apply PosBool.eval_congr
  intro m _
  cases m with
  | here q' => simp [Move.dual]
  | box q' =>
    simp only [Function.comp_apply, Move.dual]
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  | diamond q' =>
    simp only [Function.comp_apply, Move.dual]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]

/-- Restricting an obligation set `S` to pairs actually mentioned by `f` preserves `StepSat`. -/
theorem stepSat_restrict_vars {AP Q : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (S : Q × Fin K.numStates → Prop) (f : PosBool (Move Q)) (hf : StepSat K s S f) :
    StepSat K s (fun p => S p ∧
      ((p.2 = s ∧ Move.here p.1 ∈ f.vars) ∨
       (p.2 ∈ K.succ s ∧ (Move.box p.1 ∈ f.vars ∨ Move.diamond p.1 ∈ f.vars)))) f := by
  have hcongr : StepSat K s S f ↔
      StepSat K s (fun p => S p ∧
        ((p.2 = s ∧ Move.here p.1 ∈ f.vars) ∨
         (p.2 ∈ K.succ s ∧ (Move.box p.1 ∈ f.vars ∨ Move.diamond p.1 ∈ f.vars)))) f := by
    apply PosBool.sat_congr
    intro m hm
    cases m with
    | here q' =>
      exact ⟨fun hS => ⟨hS, Or.inl ⟨rfl, hm⟩⟩, fun h => h.1⟩
    | box q' =>
      exact ⟨fun hS s' hs' => ⟨hS s' hs', Or.inr ⟨hs', Or.inl hm⟩⟩,
        fun h s' hs' => (h s' hs').1⟩
    | diamond q' =>
      exact ⟨fun ⟨s', hs', hS⟩ => ⟨s', hs', ⟨hS, Or.inr ⟨hs', Or.inr hm⟩⟩⟩,
        fun ⟨s', hs', h⟩ => ⟨s', hs', h.1⟩⟩
  exact hcongr.mp hf

/-! ## Section 4: Alternating and Weak Alternating Tree Automata (`ATA`, `WATA`) -/

/-- General alternating Büchi tree automaton over atomic proposition type `AP` running on finite
Kripke structures. States are `Fin numStates`, with initial state `init`, Büchi accepting subset
`accepting`, and positive modal transition function `delta`. -/
structure ATA (AP : Type) where
  -- Number of automaton states.
  numStates : Nat
  -- Initial automaton state.
  init : Fin numStates
  -- Accepting state predicate (Büchi condition for general `ATA`).
  accepting : Fin numStates → Bool
  -- Transition function mapping `(q, σ)` to a positive Boolean formula over modal moves.
  delta : Fin numStates → (AP → Bool) → PosBool (Move (Fin numStates))

/-- Legal single-step obligations of `A` on `K` from `(q, s)`: only `(q', s')` referenced by
`A.delta q (K.label s)` (with `s' = s` for `here` and `s' ∈ K.succ s` for `box`/`diamond`). -/
def LegalATAStep {AP : Type} (A : ATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates)
    (v' : Fin A.numStates × Fin K.numStates) : Prop :=
  (v'.2 = s ∧ Move.here v'.1 ∈ (A.delta q (K.label s)).vars) ∨
  (v'.2 ∈ K.succ s ∧
    (Move.box v'.1 ∈ (A.delta q (K.label s)).vars ∨
     Move.diamond v'.1 ∈ (A.delta q (K.label s)).vars))

/-- A history-dependent Automaton (Eve) strategy on the product game `A × K`: given the
reverse-chronological play history `h` ending at the current position, returns the set of
successor obligations offered to Pathfinder. -/
abbrev Strategy {AP : Type} (A : ATA AP) (K : KripkeStruct AP) : Type :=
  List (Fin A.numStates × Fin K.numStates) → (Fin A.numStates × Fin K.numStates → Prop)

/-- Histories and current positions reachable under strategy `σ` starting from `v₀`.
Here `h` is the strictly preceding reverse-chronological prefix before `v`. -/
inductive Reachable {V : Type} (σ : List V → V → Prop) (v₀ : V) : List V → V → Prop where
  -- Initial position with empty history.
  | start : Reachable σ v₀ [] v₀
  -- One step chosen by Pathfinder from the obligations `σ (v :: h)` offered by Automaton.
  | step {h : List V} {v v' : V} :
      Reachable σ v₀ h v → σ (v :: h) v' → Reachable σ v₀ (v :: h) v'

/-- A strategy `σ` is valid for `A` on `K` from `v₀` if at every reachable position `(q, s)`
with prefix `h`, Automaton's chosen obligation set satisfies `A.delta q (K.label s)` and consists
exclusively of legal transition targets. -/
def ValidStrategy {AP : Type} (A : ATA AP) (K : KripkeStruct AP)
    (v₀ : Fin A.numStates × Fin K.numStates) (σ : Strategy A K) : Prop :=
  ∀ h v, Reachable σ v₀ h v →
    StepSat K v.2 (σ (v :: h)) (A.delta v.1 (K.label v.2)) ∧
    ∀ v', σ (v :: h) v' → LegalATAStep A K v.1 v.2 v'

/-- Reverse-chronological prefix `[π i, ..., π 0]` of an infinite play `π`. -/
def playPrefix {V : Type} (π : Nat → V) : Nat → List V
  | 0 => [π 0]
  | i + 1 => π (i + 1) :: playPrefix π i

/-- An infinite play `π` is consistent with strategy `σ` from `v₀` if it starts at `v₀` and
every transition `π (i + 1)` belongs to Automaton's offered obligations at `playPrefix π i`. -/
def ConsistentWith {V : Type} (σ : List V → V → Prop) (v₀ : V) (π : Nat → V) : Prop :=
  π 0 = v₀ ∧ ∀ i : Nat, σ (playPrefix π i) (π (i + 1))

/-- Every prefix of a consistent play is reachable under `σ`. -/
theorem reachable_of_consistent {V : Type} {σ : List V → V → Prop} {v₀ : V} {π : Nat → V}
    (hπ : ConsistentWith σ v₀ π) :
    ∀ i : Nat, Reachable σ v₀ (match i with | 0 => [] | k + 1 => playPrefix π k) (π i)
  | 0 => hπ.1 ▸ Reachable.start
  | k + 1 => by
    have ih := reachable_of_consistent hπ k
    cases k with
    | zero =>
      exact Reachable.step ih (hπ.2 0)
    | succ m =>
      exact Reachable.step ih (hπ.2 (m + 1))

/-- Büchi acceptance condition on an infinite play: accepting states are visited infinitely
often. -/
def BuchiWin {n : Nat} {S : Type} (acc : Fin n → Bool) (π : Nat → Fin n × S) : Prop :=
  ∀ k : Nat, ∃ i ≥ k, acc (π i).1 = true

/-- Co-Büchi acceptance condition on an infinite play: from some point onward every state is
accepting. -/
def CoBuchiWin {n : Nat} {S : Type} (acc : Fin n → Bool) (π : Nat → Fin n × S) : Prop :=
  ∃ k : Nat, ∀ i ≥ k, acc (π i).1 = true

/-- General Büchi alternating tree automaton acceptance from automaton state `q` and Kripke
state `s`: Automaton has a valid strategy whose every consistent infinite play satisfies the
Büchi condition. -/
def ATAAcceptsFrom {AP : Type} (A : ATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates) : Prop :=
  ∃ σ : Strategy A K,
    ValidStrategy A K (q, s) σ ∧
    ∀ π, ConsistentWith σ (q, s) π → BuchiWin A.accepting π

/-- General `ATA` acceptance from `A.init` at Kripke state `s`. -/
def ATAAccepts {AP : Type} (A : ATA AP) (K : KripkeStruct AP) (s : Fin K.numStates) : Prop :=
  ATAAcceptsFrom A K A.init s

/-- A **Weak Alternating Tree Automaton (`WATA`)** (KVW00 Definition 3.1): an `ATA` equipped with
a stratum ranking `rank : Fin numStates → ℕ` and stratum polarity `stratumAcc : ℕ → Bool` such
that `accepting q = stratumAcc (rank q)`, every `here` move strictly decreases `rank`, and every
`box`/`diamond` move weakly decreases `rank`. -/
structure WATA (AP : Type) extends ATA AP where
  -- Stratum index of each automaton state.
  rank : Fin numStates → Nat
  -- Acceptance polarity shared by all states in stratum `r`.
  stratumAcc : Nat → Bool
  -- State acceptance is constant on each stratum.
  accepting_eq : ∀ q : Fin numStates, accepting q = stratumAcc (rank q)
  -- Weakness stratification invariant: `here` strictly lowers rank; `box`/`diamond` weakly
  -- lower rank.
  weak : ∀ (q : Fin numStates) (σ : AP → Bool),
    (delta q σ).AllVars fun m =>
      match m with
      | .here q' => rank q' < rank q
      | .box q' => rank q' ≤ rank q
      | .diamond q' => rank q' ≤ rank q

namespace WATA

variable {AP : Type}

/-- Maximum stratum rank attained by any state of `A`. -/
def maxRank (A : WATA AP) : Nat :=
  (List.finRange A.numStates).foldl (fun acc q => max acc (A.rank q)) 0

private theorem foldl_max_ge {n : Nat} (l : List (Fin n)) (init : Nat) (f : Fin n → Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨hge, hmem⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) hge, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact le_trans (le_max_right _ _) hge
    · exact hmem x hxl

/-- Every state's rank is bounded by `A.maxRank`. -/
theorem rank_le_maxRank (A : WATA AP) (q : Fin A.numStates) : A.rank q ≤ A.maxRank :=
  (foldl_max_ge (List.finRange A.numStates) 0 A.rank).2 q (List.mem_finRange q)

/-- Weak acceptance condition on an infinite play: the play eventually traps in a single stratum
`r` whose polarity `A.stratumAcc r` is `true`. -/
def WeakWin (A : WATA AP) {S : Type} (π : Nat → Fin A.numStates × S) : Prop :=
  ∃ N r : Nat, (∀ i ≥ N, A.rank (π i).1 = r) ∧ A.stratumAcc r = true

/-- Weak alternating tree automaton acceptance from automaton state `q` and Kripke state `s`. -/
def AcceptsFrom (A : WATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates) : Prop :=
  ∃ σ : Strategy A.toATA K,
    ValidStrategy A.toATA K (q, s) σ ∧
    ∀ π, ConsistentWith σ (q, s) π → WeakWin A π

/-- Weak alternating tree automaton acceptance from `A.init` at Kripke state `s`. -/
def Accepts (A : WATA AP) (K : KripkeStruct AP) (s : Fin K.numStates) : Prop :=
  A.AcceptsFrom K A.init s

/-- Any legal step of a `WATA` weakly decreases state rank. -/
theorem rank_le_of_legalStep (A : WATA AP) (K : KripkeStruct AP)
    {q : Fin A.numStates} {s : Fin K.numStates} {v' : Fin A.numStates × Fin K.numStates}
    (h : LegalATAStep A.toATA K q s v') : A.rank v'.1 ≤ A.rank q := by
  have hw := (PosBool.allVars_iff_mem_vars _ _).mp (A.weak q (K.label s))
  rcases h with ⟨_, hm⟩ | ⟨_, hm | hm⟩
  · exact Nat.le_of_lt (hw _ hm)
  · exact hw _ hm
  · exact hw _ hm

/-- Any non-increasing sequence of natural numbers eventually stabilizes at a constant value. -/
theorem nat_noninc_stabilizes :
    ∀ (m : Nat) (f : Nat → Nat), f 0 ≤ m → (∀ i, f (i + 1) ≤ f i) →
      ∃ N r, ∀ i ≥ N, f i = r := by
  intro m
  induction m with
  | zero =>
    intro f hf0 hdec
    refine ⟨0, 0, fun i _ => ?_⟩
    have hle : ∀ k, f k ≤ f 0 := by
      intro k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans (hdec k) ih
    have := Nat.le_trans (hle i) hf0
    omega
  | succ m ih =>
    intro f hf0 hdec
    by_cases hconst : ∀ i, f i = f 0
    · exact ⟨0, f 0, fun i _ => hconst i⟩
    · have hex : ∃ k, f k ≠ f 0 := by
        by_contra hall
        apply hconst
        intro i
        by_contra hne
        exact hall ⟨i, hne⟩
      obtain ⟨k, hk⟩ := hex
      have hle : ∀ j, f j ≤ f 0 := by
        intro j
        induction j with
        | zero => exact Nat.le_refl _
        | succ j ihj => exact Nat.le_trans (hdec j) ihj
      have hlt : f k < f 0 := Nat.lt_of_le_of_ne (hle k) hk
      have hk0 : f (k + 0) ≤ m := by rw [Nat.add_zero]; omega
      obtain ⟨N, r, hNr⟩ := ih (fun i => f (k + i)) hk0 (fun i => hdec (k + i))
      refine ⟨k + N, r, fun i hi => ?_⟩
      have heq : i = k + (i - k) := by omega
      rw [heq]
      exact hNr (i - k) (by omega)

/-- Along any rank-nonincreasing play of a `WATA`, Büchi acceptance is equivalent to co-Büchi
acceptance. -/
theorem buchi_iff_coBuchi {S : Type} (A : WATA AP) {π : Nat → Fin A.numStates × S}
    (hdec : ∀ i, A.rank (π (i + 1)).1 ≤ A.rank (π i).1) :
    BuchiWin A.accepting π ↔ CoBuchiWin A.accepting π := by
  obtain ⟨N, r, hNr⟩ := nat_noninc_stabilizes (A.rank (π 0).1) (fun i => A.rank (π i).1)
    (Nat.le_refl _) hdec
  constructor
  · intro hb
    obtain ⟨i, hiN, hiacc⟩ := hb N
    refine ⟨N, fun j hj => ?_⟩
    rw [A.accepting_eq, hNr j hj]
    rw [A.accepting_eq, hNr i hiN] at hiacc
    exact hiacc
  · rintro ⟨k, hk⟩ m
    exact ⟨max k m, Nat.le_max_right k m, hk (max k m) (Nat.le_max_left k m)⟩

/-- Along any rank-nonincreasing play of a `WATA`, co-Büchi acceptance is equivalent to weak
eventual-stratum acceptance. -/
theorem coBuchi_iff_weak {S : Type} (A : WATA AP) {π : Nat → Fin A.numStates × S}
    (hdec : ∀ i, A.rank (π (i + 1)).1 ≤ A.rank (π i).1) :
    CoBuchiWin A.accepting π ↔ WeakWin A π := by
  obtain ⟨N, r, hNr⟩ := nat_noninc_stabilizes (A.rank (π 0).1) (fun i => A.rank (π i).1)
    (Nat.le_refl _) hdec
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨N, r, hNr, ?_⟩
    have hm := hk (max k N) (Nat.le_max_left k N)
    rw [A.accepting_eq, hNr (max k N) (Nat.le_max_right k N)] at hm
    exact hm
  · rintro ⟨M, r', hMr', hacc⟩
    refine ⟨M, fun i hi => ?_⟩
    rw [A.accepting_eq, hMr' i hi]
    exact hacc

/-- Every play consistent with a valid strategy of a `WATA` is rank-nonincreasing. -/
theorem play_rank_noninc (A : WATA AP) (K : KripkeStruct AP)
    {v₀ : Fin A.numStates × Fin K.numStates} {σ : Strategy A.toATA K}
    (hval : ValidStrategy A.toATA K v₀ σ) {π : Nat → Fin A.numStates × Fin K.numStates}
    (hπ : ConsistentWith σ v₀ π) :
    ∀ i, A.rank (π (i + 1)).1 ≤ A.rank (π i).1 := by
  intro i
  have hr := reachable_of_consistent hπ i
  have hstep := hπ.2 i
  cases i with
  | zero =>
    have hleg := (hval [] (π 0) hr).2 (π 1) hstep
    exact A.rank_le_of_legalStep K hleg
  | succ k =>
    have hleg := (hval (playPrefix π k) (π (k + 1)) hr).2 (π (k + 2)) hstep
    exact A.rank_le_of_legalStep K hleg

/-- On any `WATA`, weak acceptance coincides exactly with general Büchi `ATA` acceptance
(KVW00 Proposition 3.1). -/
theorem acceptsFrom_iff_ataAcceptsFrom (A : WATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates) :
    A.AcceptsFrom K q s ↔ ATAAcceptsFrom A.toATA K q s := by
  constructor
  · rintro ⟨σ, hval, hwin⟩
    refine ⟨σ, hval, fun π hπ => ?_⟩
    have hdec := A.play_rank_noninc K hval hπ
    exact (A.buchi_iff_coBuchi hdec).mpr ((A.coBuchi_iff_weak hdec).mpr (hwin π hπ))
  · rintro ⟨σ, hval, hwin⟩
    refine ⟨σ, hval, fun π hπ => ?_⟩
    have hdec := A.play_rank_noninc K hval hπ
    exact (A.coBuchi_iff_weak hdec).mp ((A.buchi_iff_coBuchi hdec).mp (hwin π hπ))

/-- Initial-state weak acceptance coincides with general Büchi `ATA` acceptance. -/
theorem accepts_iff_ataAccepts (A : WATA AP) (K : KripkeStruct AP) (s : Fin K.numStates) :
    A.Accepts K s ↔ ATAAccepts A.toATA K s :=
  A.acceptsFrom_iff_ataAcceptsFrom K A.init s

/-- Dual of a weak alternating tree automaton: dualizes every transition formula (swapping
`tt ↔ ff`, `and ↔ or`, `box ↔ diamond`) and flips every stratum's acceptance polarity while
preserving the state space and rank partition verbatim. -/
def dual (A : WATA AP) : WATA AP where
  numStates := A.numStates
  init := A.init
  accepting := fun q => !A.accepting q
  delta := fun q σ => (A.delta q σ).dual.map Move.dual
  rank := A.rank
  stratumAcc := fun r => !A.stratumAcc r
  accepting_eq := fun q => by simp [A.accepting_eq]
  weak := fun q σ => by
    rw [PosBool.allVars_map, PosBool.allVars_dual]
    refine PosBool.allVars_mono (fun m hm => ?_) (A.weak q σ)
    cases m <;> simpa [Move.dual] using hm

/-- Dualizing preserves `numStates` identically (zero size blowup). -/
@[simp] theorem dual_numStates (A : WATA AP) : A.dual.numStates = A.numStates := rfl

/-- Dualizing preserves the initial state. -/
@[simp] theorem dual_init (A : WATA AP) : A.dual.init = A.init := rfl

/-- Dualizing preserves the stratum ranking. -/
@[simp] theorem dual_rank (A : WATA AP) : A.dual.rank = A.rank := rfl

/-- Dualizing flips stratum acceptance polarity. -/
@[simp] theorem dual_stratumAcc (A : WATA AP) (r : Nat) :
    A.dual.stratumAcc r = !A.stratumAcc r := rfl

/-- Dualizing preserves `maxRank`. -/
@[simp] theorem dual_maxRank (A : WATA AP) : A.dual.maxRank = A.maxRank := rfl

/-- A `WATA` is *very weak* (1-weak / linear-order weak) if every stratum is a singleton
(`A.rank` is injective), as produced by KVW00's `CTL → WATA` translation. -/
def IsVeryWeak (A : WATA AP) : Prop :=
  Function.Injective A.rank

/-- Dualizing preserves the very-weak property. -/
theorem isVeryWeak_dual {A : WATA AP} (h : A.IsVeryWeak) : A.dual.IsVeryWeak := h

end WATA

/-! ## Section 5: Bottom-Up Stratum Fixpoint Evaluation & Complementation by Dualization -/

section StratumFixpoint

variable {AP : Type}

/-- Count of automaton states in stratum `r`. -/
def stratumCard (A : WATA AP) (r : Nat) : Nat :=
  ((List.finRange A.numStates).filter fun q => A.rank q == r).length

/-- Exact cardinality of the product stratum `{(q, s) | A.rank q = r}` as a `Finset`. -/
def stratumFinset (A : WATA AP) (K : KripkeStruct AP) (r : Nat) :
    Finset (Fin A.numStates × Fin K.numStates) :=
  Finset.univ.filter fun p => A.rank p.1 = r

/-- The product stratum finset has cardinality `stratumCard A r * K.numStates`. -/
theorem card_stratumFinset (A : WATA AP) (K : KripkeStruct AP) (r : Nat) :
    (stratumFinset A K r).card = stratumCard A r * K.numStates := by
  have hprod : stratumFinset A K r =
      (Finset.univ.filter fun q : Fin A.numStates => A.rank q = r) ×ˢ
        (Finset.univ : Finset (Fin K.numStates)) := by
    ext ⟨q, s⟩
    simp [stratumFinset]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  apply congrArg (· * K.numStates)
  have hnd : ((List.finRange A.numStates).filter fun q => A.rank q == r).Nodup :=
    (List.nodup_finRange A.numStates).filter _
  rw [stratumCard, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext q
  simp

/-- One fixpoint update step on stratum `r`, keeping all lower strata (`rank q < r`) fixed to
`prev` and higher strata (`rank q > r`) at `false`. -/
def stratumStep (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev cur : Fin A.numStates × Fin K.numStates → Bool)
    (p : Fin A.numStates × Fin K.numStates) : Bool :=
  if A.rank p.1 < r then prev p
  else if A.rank p.1 = r then evalStep K p.2 cur (A.delta p.1 (K.label p.2))
  else false

/-- `k`-fold iteration of `stratumStep` starting from `initVal` on stratum `r` (`false` for least
fixpoint on rejecting strata, `true` for greatest fixpoint on accepting strata). -/
def stratumIter (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) (initVal : Bool) :
    Nat → (Fin A.numStates × Fin K.numStates → Bool)
  | 0 => fun p =>
      if A.rank p.1 < r then prev p
      else if A.rank p.1 = r then initVal
      else false
  | k + 1 => stratumStep A K r prev (stratumIter A K r prev initVal k)

/-- `stratumIter` preserves `prev` on all states with `rank < r`. -/
theorem stratumIter_lt (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) (initVal : Bool) (k : Nat)
    {p : Fin A.numStates × Fin K.numStates} (h : A.rank p.1 < r) :
    stratumIter A K r prev initVal k p = prev p := by
  cases k <;> simp [stratumIter, stratumStep, h]

/-- `stratumIter` is `false` on all states with `rank > r`. -/
theorem stratumIter_gt (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) (initVal : Bool) (k : Nat)
    {p : Fin A.numStates × Fin K.numStates} (h : r < A.rank p.1) :
    stratumIter A K r prev initVal k p = false := by
  have h1 : ¬ A.rank p.1 < r := by omega
  have h2 : A.rank p.1 ≠ r := by omega
  cases k <;> simp [stratumIter, stratumStep, h1, h2]

/-- `stratumStep` is monotone in `cur`. -/
theorem stratumStep_mono (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool)
    {c₁ c₂ : Fin A.numStates × Fin K.numStates → Bool}
    (h : ∀ p, c₁ p = true → c₂ p = true) :
    ∀ p, stratumStep A K r prev c₁ p = true → stratumStep A K r prev c₂ p = true := by
  intro p hp
  unfold stratumStep at hp ⊢
  split_ifs at hp ⊢
  · exact hp
  · exact evalStep_mono h hp

/-- Least-fixpoint iteration (`initVal = false`) is non-decreasing in `k`. -/
theorem stratumIter_false_mono (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) :
    ∀ k p, stratumIter A K r prev false k p = true →
      stratumIter A K r prev false (k + 1) p = true
  | 0, p, hp => by
    unfold stratumIter at hp ⊢
    unfold stratumStep
    split_ifs at hp ⊢
    exact hp
  | k + 1, p, hp =>
    stratumStep_mono A K r prev (stratumIter_false_mono A K r prev k) p hp

/-- Greatest-fixpoint iteration (`initVal = true`) is non-increasing in `k`. -/
theorem stratumIter_true_anti (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) :
    ∀ k p, stratumIter A K r prev true (k + 1) p = true →
      stratumIter A K r prev true k p = true
  | 0, p, hp => by
    unfold stratumIter at hp ⊢
    unfold stratumStep at hp
    split_ifs at hp ⊢
    · exact hp
    · rfl
  | k + 1, p, hp =>
    stratumStep_mono A K r prev (stratumIter_true_anti A K r prev k) p hp

/-- Any monotone sequence of Boolean predicates on a finite set `S` stabilizes by step `S.card`. -/
private theorem finset_mono_stabilizes {α : Type} [DecidableEq α] (S : Finset α)
    (f : Nat → α → Bool)
    (hmono : ∀ k a, a ∈ S → f k a = true → f (k + 1) a = true)
    (hstep : ∀ k, (∀ a ∈ S, f (k + 1) a = f k a) → ∀ a ∈ S, f (k + 2) a = f (k + 1) a) :
    ∀ a ∈ S, f (S.card + 1) a = f S.card a := by
  have hpersist : ∀ k, (∀ a ∈ S, f (k + 1) a = f k a) →
      ∀ j a, a ∈ S → f (k + j + 1) a = f (k + j) a := by
    intro k hk j
    induction j with
    | zero => simpa using hk
    | succ j ih => exact hstep (k + j) ih
  have hex : ∃ k ≤ S.card, ∀ a ∈ S, f (k + 1) a = f k a := by
    by_contra hnone
    have hstrict : ∀ k ≤ S.card,
        (S.filter fun a => f k a = true).card < (S.filter fun a => f (k + 1) a = true).card := by
      intro k hk
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · have hne : ¬ ∀ a ∈ S, f (k + 1) a = f k a := fun h => hnone ⟨k, hk, h⟩
        have hex_a : ∃ a ∈ S, f (k + 1) a ≠ f k a := by
          by_contra hall
          apply hne
          intro a ha
          by_contra hdiff
          exact hall ⟨a, ha, hdiff⟩
        obtain ⟨a, ha, hdiff⟩ := hex_a
        refine ⟨a, ?_, ?_⟩
        · cases hfk : f k a with
          | true =>
            have := hmono k a ha hfk
            rw [this, hfk] at hdiff
            exact absurd rfl hdiff
          | false =>
            have h1 : f (k + 1) a = true := by
              cases hfk1 : f (k + 1) a with
              | true => rfl
              | false => rw [hfk1, hfk] at hdiff; exact absurd rfl hdiff
            exact Finset.mem_filter.mpr ⟨ha, h1⟩
        · intro hmem
          have hfk := (Finset.mem_filter.mp hmem).2
          have := hmono k a ha hfk
          rw [this, hfk] at hdiff
          exact absurd rfl hdiff
      · intro a ha
        obtain ⟨haS, hfk⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨haS, hmono k a haS hfk⟩
    have hge : ∀ k ≤ S.card + 1, k ≤ (S.filter fun a => f k a = true).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega)
        omega
    have hbig := hge (S.card + 1) (Nat.le_refl _)
    have hle := Finset.card_filter_le S (fun a => f (S.card + 1) a = true)
    omega
  obtain ⟨k, hk, hstab⟩ := hex
  have hdiff : S.card = k + (S.card - k) := by omega
  rw [hdiff]
  exact hpersist k hstab (S.card - k)

/-- On any `stratumIter` step, agreement on `stratumFinset A K r` implies full agreement. -/
private theorem stratumIter_eq_of_stratum_eq (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) (initVal : Bool) {k : Nat}
    (h : ∀ p ∈ stratumFinset A K r,
      stratumIter A K r prev initVal (k + 1) p = stratumIter A K r prev initVal k p) :
    ∀ p, stratumIter A K r prev initVal (k + 1) p = stratumIter A K r prev initVal k p := by
  intro p
  by_cases hlt : A.rank p.1 < r
  · rw [stratumIter_lt A K r prev initVal (k + 1) hlt, stratumIter_lt A K r prev initVal k hlt]
  · by_cases heq : A.rank p.1 = r
    · exact h p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, heq⟩)
    · have hgt : r < A.rank p.1 := by omega
      rw [stratumIter_gt A K r prev initVal (k + 1) hgt, stratumIter_gt A K r prev initVal k hgt]

/-- Least-fixpoint stratum iteration reaches an exact fixed point within
`stratumCard A r * K.numStates` rounds. -/
theorem stratumIter_false_fixpoint (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) :
    ∀ p, stratumIter A K r prev false (stratumCard A r * K.numStates + 1) p =
         stratumIter A K r prev false (stratumCard A r * K.numStates) p := by
  rw [← card_stratumFinset A K r]
  apply stratumIter_eq_of_stratum_eq
  refine finset_mono_stabilizes (stratumFinset A K r) (stratumIter A K r prev false)
    (fun k p _ hp => stratumIter_false_mono A K r prev k p hp) ?_
  intro k hk p _
  have hall := stratumIter_eq_of_stratum_eq A K r prev false hk
  have hfun : stratumIter A K r prev false (k + 1) = stratumIter A K r prev false k :=
    funext hall
  change stratumStep A K r prev (stratumIter A K r prev false (k + 1)) p =
    stratumStep A K r prev (stratumIter A K r prev false k) p
  rw [hfun]

/-- Greatest-fixpoint stratum iteration reaches an exact fixed point within
`stratumCard A r * K.numStates` rounds. -/
theorem stratumIter_true_fixpoint (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev : Fin A.numStates × Fin K.numStates → Bool) :
    ∀ p, stratumIter A K r prev true (stratumCard A r * K.numStates + 1) p =
         stratumIter A K r prev true (stratumCard A r * K.numStates) p := by
  rw [← card_stratumFinset A K r]
  apply stratumIter_eq_of_stratum_eq
  have hdual := finset_mono_stabilizes (stratumFinset A K r)
    (fun k p => !stratumIter A K r prev true k p)
    (fun k p _ hp => by
      simp only [Bool.not_eq_true'] at hp ⊢
      by_contra htrue
      have h1 : stratumIter A K r prev true (k + 1) p = true := by
        cases hv : stratumIter A K r prev true (k + 1) p <;> simp_all
      have h0 := stratumIter_true_anti A K r prev k p h1
      rw [h0] at hp
      exact Bool.noConfusion hp)
    (fun k hk p _ => by
      have hk' : ∀ q ∈ stratumFinset A K r,
          stratumIter A K r prev true (k + 1) q = stratumIter A K r prev true k q := by
        intro q hq
        have := hk q hq
        exact Bool.not_inj this
      have hall := stratumIter_eq_of_stratum_eq A K r prev true hk'
      have hfun : stratumIter A K r prev true (k + 1) = stratumIter A K r prev true k :=
        funext hall
      change (!(stratumStep A K r prev (stratumIter A K r prev true (k + 1)) p)) =
        (!(stratumStep A K r prev (stratumIter A K r prev true k) p))
      rw [hfun])
  intro p hp
  exact Bool.not_inj (hdual p hp)

/-- Bottom-up stratum-by-stratum fixpoint solver for `WATA` `A` on Kripke structure `K`, solving
all strata `0, 1, ..., r` in order (`LFP` on rejecting strata, `GFP` on accepting strata). -/
def solveUpTo (A : WATA AP) (K : KripkeStruct AP) :
    Nat → (Fin A.numStates × Fin K.numStates → Bool)
  | 0 => stratumIter A K 0 (fun _ => false) (A.stratumAcc 0) (stratumCard A 0 * K.numStates)
  | r + 1 =>
      let prev := solveUpTo A K r
      stratumIter A K (r + 1) prev (A.stratumAcc (r + 1)) (stratumCard A (r + 1) * K.numStates)

/-- Solving higher strata never alters the already-settled values of lower strata. -/
theorem solveUpTo_eq_of_le (A : WATA AP) (K : KripkeStruct AP) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ →
      ∀ {p : Fin A.numStates × Fin K.numStates}, A.rank p.1 ≤ r₁ →
        solveUpTo A K r₁ p = solveUpTo A K r₂ p := by
  intro r₁ r₂ hle
  induction hle with
  | refl => intro p _; rfl
  | @step r₂ hle ih =>
    intro p hp
    rw [ih hp, solveUpTo]
    exact (stratumIter_lt A K (r₂ + 1) (solveUpTo A K r₂) (A.stratumAcc (r₂ + 1)) _
      (Nat.lt_succ_of_le (Nat.le_trans hp hle))).symm

/-- `solveUpTo` at stratum `r` is a fixed point of `evalStep` for every state of rank `r`. -/
theorem solveUpTo_fixpoint (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    {p : Fin A.numStates × Fin K.numStates} (hp : A.rank p.1 = r) :
    solveUpTo A K r p = evalStep K p.2 (solveUpTo A K r) (A.delta p.1 (K.label p.2)) := by
  cases r with
  | zero =>
    change stratumIter A K 0 (fun _ => false) (A.stratumAcc 0) (stratumCard A 0 * K.numStates) p = _
    have hfp : stratumIter A K 0 (fun _ => false) (A.stratumAcc 0)
        (stratumCard A 0 * K.numStates + 1) p =
        stratumIter A K 0 (fun _ => false) (A.stratumAcc 0)
        (stratumCard A 0 * K.numStates) p := by
      cases hacc : A.stratumAcc 0
      · exact stratumIter_false_fixpoint A K 0 (fun _ => false) p
      · exact stratumIter_true_fixpoint A K 0 (fun _ => false) p
    rw [← hfp]
    simp [stratumIter, stratumStep, hp, solveUpTo]
  | succ r =>
    change stratumIter A K (r + 1) (solveUpTo A K r) (A.stratumAcc (r + 1))
      (stratumCard A (r + 1) * K.numStates) p = _
    have hfp : stratumIter A K (r + 1) (solveUpTo A K r) (A.stratumAcc (r + 1))
        (stratumCard A (r + 1) * K.numStates + 1) p =
        stratumIter A K (r + 1) (solveUpTo A K r) (A.stratumAcc (r + 1))
        (stratumCard A (r + 1) * K.numStates) p := by
      cases hacc : A.stratumAcc (r + 1)
      · exact stratumIter_false_fixpoint A K (r + 1) (solveUpTo A K r) p
      · exact stratumIter_true_fixpoint A K (r + 1) (solveUpTo A K r) p
    rw [← hfp]
    simp [stratumIter, stratumStep, hp, solveUpTo]

/-! ### Strategy Subtree & Composition Lemmas -/

/-- Sub-strategy of `σ` obtained by conditioning on an initial step `v₀ → v₁`. -/
def shiftStrategy {AP : Type} {A : ATA AP} {K : KripkeStruct AP}
    (σ : Strategy A K) (v₀ : Fin A.numStates × Fin K.numStates) : Strategy A K :=
  fun h => σ (h ++ [v₀])

/-- Reachability in `shiftStrategy σ v₀` from `v₁` lifts to reachability in `σ` from `v₀`. -/
private theorem reachable_shiftStrategy {V : Type} {σ : List V → V → Prop} {v₀ v₁ : V}
    (h01 : σ [v₀] v₁) {h : List V} {v : V} (hr : Reachable (fun l => σ (l ++ [v₀])) v₁ h v) :
    Reachable σ v₀ (h ++ [v₀]) v := by
  induction hr with
  | start => exact Reachable.step Reachable.start h01
  | @step h' u u' _ hu ih =>
    exact Reachable.step ih hu

/-- Shifting a valid winning strategy of a `WATA` along any offered first step yields a valid
winning strategy from the successor position. -/
theorem acceptsFrom_of_first_step (A : WATA AP) (K : KripkeStruct AP)
    {v₀ v₁ : Fin A.numStates × Fin K.numStates} {σ : Strategy A.toATA K}
    (hval : ValidStrategy A.toATA K v₀ σ)
    (hwin : ∀ π, ConsistentWith σ v₀ π → A.WeakWin π)
    (h01 : σ [v₀] v₁) :
    A.AcceptsFrom K v₁.1 v₁.2 := by
  refine ⟨shiftStrategy σ v₀, ?_, ?_⟩
  · intro h v hr
    have hr' := reachable_shiftStrategy h01 hr
    exact hval (h ++ [v₀]) v hr'
  · intro π hπ
    let π' : Nat → Fin A.numStates × Fin K.numStates := fun i =>
      match i with
      | 0 => v₀
      | k + 1 => π k
    have hpref : ∀ i, playPrefix π' (i + 1) = playPrefix π i ++ [v₀] := by
      intro i
      induction i with
      | zero => rfl
      | succ k ih =>
        show π (k + 1) :: playPrefix π' (k + 1) = (π (k + 1) :: playPrefix π k) ++ [v₀]
        rw [ih]
        rfl
    have hπ' : ConsistentWith σ v₀ π' := by
      refine ⟨rfl, fun i => ?_⟩
      cases i with
      | zero => simpa [playPrefix, π', hπ.1] using h01
      | succ k =>
        rw [hpref k]
        exact hπ.2 k
    obtain ⟨N, r, hNr, hacc⟩ := hwin π' hπ'
    refine ⟨N, r, fun i hi => ?_, hacc⟩
    exact hNr (i + 1) (by omega)

/-- Combining a valid first-step obligation set `S₁` (each element of which is winning) into a
single valid winning strategy from `v₀`. -/
private theorem acceptsFrom_of_stepSat (A : WATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates)
    (S₁ : Fin A.numStates × Fin K.numStates → Prop)
    (hsat : StepSat K s S₁ (A.delta q (K.label s)))
    (hleg : ∀ v', S₁ v' → LegalATAStep A.toATA K q s v')
    (hsub : ∀ v', S₁ v' → A.AcceptsFrom K v'.1 v'.2) :
    A.AcceptsFrom K q s := by
  classical
  let pickStrat (v' : Fin A.numStates × Fin K.numStates) : Strategy A.toATA K :=
    if h : S₁ v' then Classical.choose (hsub v' h) else fun _ _ => False
  have hpick_val : ∀ v' (hv : S₁ v'), ValidStrategy A.toATA K v' (pickStrat v') := by
    intro v' hv
    simpa [pickStrat, hv] using (Classical.choose_spec (hsub v' hv)).1
  have hpick_win : ∀ v' (hv : S₁ v') π, ConsistentWith (pickStrat v') v' π → A.WeakWin π := by
    intro v' hv
    simpa [pickStrat, hv] using (Classical.choose_spec (hsub v' hv)).2
  let σ : Strategy A.toATA K := fun h =>
    match h.reverse with
    | [_] => S₁
    | _ :: v₁ :: rest => pickStrat v₁ (v₁ :: rest).reverse
    | [] => fun _ => False
  have hreach_split : ∀ h v, Reachable σ (q, s) h v →
      (h = [] ∧ v = (q, s)) ∨
      ∃ v₁ h', S₁ v₁ ∧ h = h' ++ [(q, s)] ∧ (v :: h').reverse.head? = some v₁ ∧
        Reachable (pickStrat v₁) v₁ h' v := by
    intro h v hr
    induction hr with
    | start => exact Or.inl ⟨rfl, rfl⟩
    | @step h u u' _ hu ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨v₁, h', hv₁, rfl, hhead, hr'⟩
      · have hu1 : S₁ u' := by simpa [σ] using hu
        refine Or.inr ⟨u', [], hu1, rfl, by simp, Reachable.start⟩
      · have hrev : (u :: (h' ++ [(q, s)])).reverse = (q, s) :: (u :: h').reverse := by
          simp [List.reverse_append]
        have hcons : ∃ rest, (u :: h').reverse = v₁ :: rest := by
          cases hrevu : (u :: h').reverse with
          | nil => simp [hrevu] at hhead
          | cons x xs =>
            rw [hrevu] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            exact ⟨xs, by rw [hhead]⟩
        obtain ⟨rest, hrest⟩ := hcons
        have hu' : pickStrat v₁ (u :: h') u' := by
          have : σ (u :: (h' ++ [(q, s)])) u' := hu
          simp only [σ, hrev, hrest] at this
          simpa [← hrest] using this
        refine Or.inr ⟨v₁, u :: h', hv₁, by simp, ?_, Reachable.step hr' hu'⟩
        simp [List.reverse_cons, hrest]
  refine ⟨σ, ?_, ?_⟩
  · intro h v hr
    rcases hreach_split h v hr with ⟨rfl, rfl⟩ | ⟨v₁, h', hv₁, rfl, hhead, hr'⟩
    · exact ⟨by simpa [σ] using hsat, fun v' hv' => hleg v' (by simpa [σ] using hv')⟩
    · have hrev : (v :: (h' ++ [(q, s)])).reverse = (q, s) :: (v :: h').reverse := by
        simp [List.reverse_append]
      have hcons : ∃ rest, (v :: h').reverse = v₁ :: rest := by
        cases hrevv : (v :: h').reverse with
        | nil => simp [hrevv] at hhead
        | cons x xs =>
          rw [hrevv] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact ⟨xs, by rw [hhead]⟩
      obtain ⟨rest, hrest⟩ := hcons
      have hEq : σ (v :: (h' ++ [(q, s)])) = pickStrat v₁ (v :: h') := by
        funext x
        simp only [σ, hrev, hrest]
        congr 1
        simpa [hrest] using (List.reverse_reverse (v :: h'))
      rw [hEq]
      exact hpick_val v₁ hv₁ h' v hr'
  · intro π hπ
    have hv₁ : S₁ (π 1) := by
      have h0 := hπ.2 0
      simpa [σ, playPrefix, hπ.1] using h0
    let π' : Nat → Fin A.numStates × Fin K.numStates := fun i => π (i + 1)
    have hpref : ∀ i, (playPrefix π (i + 1)).reverse = (q, s) :: (playPrefix π' i).reverse := by
      intro i
      induction i with
      | zero => simp [playPrefix, π', hπ.1]
      | succ k ih =>
        show (π (k + 2) :: playPrefix π (k + 1)).reverse =
          (q, s) :: (π (k + 2) :: playPrefix π' k).reverse
        simp [List.reverse_cons, ih]
    have hhead : ∀ i, ∃ rest, (playPrefix π' i).reverse = π 1 :: rest := by
      intro i
      induction i with
      | zero => exact ⟨[], rfl⟩
      | succ k ih =>
        obtain ⟨rest, hrest⟩ := ih
        exact ⟨rest ++ [π' (k + 1)], by simp [playPrefix, hrest]⟩
    have hπ' : ConsistentWith (pickStrat (π 1)) (π 1) π' := by
      refine ⟨rfl, fun i => ?_⟩
      have hstep := hπ.2 (i + 1)
      obtain ⟨rest, hrest⟩ := hhead i
      have hEq : σ (playPrefix π (i + 1)) = pickStrat (π 1) (playPrefix π' i) := by
        funext x
        simp only [σ, hpref i, hrest]
        congr 1
        simpa [hrest] using (List.reverse_reverse (playPrefix π' i))
      rw [hEq] at hstep
      exact hstep
    obtain ⟨N, r, hNr, hacc⟩ := hpick_win (π 1) hv₁ π' hπ'
    refine ⟨N + 1, r, fun i hi => ?_, hacc⟩
    have hi' : i = (i - 1) + 1 := by omega
    rw [hi']
    exact hNr (i - 1) (by omega)

/-- Any position reachable under a valid winning strategy of a `WATA` itself initiates a valid
winning strategy (by conditioning the strategy on the reaching prefix). -/
theorem acceptsFrom_of_reachable (A : WATA AP) (K : KripkeStruct AP)
    {p u : Fin A.numStates × Fin K.numStates} {σ : Strategy A.toATA K}
    (hval : ValidStrategy A.toATA K p σ)
    (hplay : ∀ π, ConsistentWith σ p π → A.WeakWin π)
    {h : List (Fin A.numStates × Fin K.numStates)} (hr : Reachable σ p h u) :
    A.AcceptsFrom K u.1 u.2 := by
  let σ' : Strategy A.toATA K := fun l => σ (l ++ h)
  have hr_lift : ∀ l w, Reachable σ' u l w → Reachable σ p (l ++ h) w := by
    intro l w hrl
    induction hrl with
    | start => simpa using hr
    | @step l' a b _ hab ihl => exact Reachable.step ihl hab
  have hval' : ValidStrategy A.toATA K u σ' :=
    fun l w hrl => hval (l ++ h) w (hr_lift l w hrl)
  have hprefix_play : ∀ {l w}, Reachable σ p l w →
      ∃ f : Nat → Fin A.numStates × Fin K.numStates,
        f 0 = p ∧ f l.length = w ∧
        (∀ j < l.length, σ (playPrefix f j) (f (j + 1))) ∧
        playPrefix f l.length = w :: l := by
    intro l w hrw
    induction hrw with
    | start =>
      exact ⟨fun _ => p, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), rfl⟩
    | @step l' a b hrl' hab ihl' =>
      obtain ⟨f, hf0, hfl, hstepf, hpref_f⟩ := ihl'
      let g : Nat → Fin A.numStates × Fin K.numStates := fun j =>
        if j ≤ l'.length then f j else b
      have hpg : ∀ j ≤ l'.length, playPrefix g j = playPrefix f j := by
        intro j hj
        induction j with
        | zero => simp [playPrefix, g]
        | succ m ihm =>
          have hml : m ≤ l'.length := by omega
          simp only [playPrefix, g, hj, ↓reduceIte, ihm hml]
      refine ⟨g, by simp [g, hf0], by simp [g], ?_, ?_⟩
      · intro j hj
        rw [List.length_cons] at hj
        by_cases hjl : j < l'.length
        · rw [hpg j (by omega)]
          have hj1 : j + 1 ≤ l'.length := by omega
          simpa [g, hj1] using hstepf j hjl
        · have hjeq : j = l'.length := by omega
          subst hjeq
          rw [hpg l'.length (Nat.le_refl _), hpref_f]
          have hnot : ¬ (l'.length + 1 ≤ l'.length) := by omega
          simpa [g, hnot] using hab
      · simp only [List.length_cons, playPrefix, g, Nat.not_succ_le_self, ↓reduceIte,
          hpg l'.length (Nat.le_refl _), hpref_f]
  refine ⟨σ', hval', fun π' hπ' => ?_⟩
  obtain ⟨f, hf0, hfl, hstepf, hpref_f⟩ := hprefix_play hr
  let L := h.length
  let π : Nat → Fin A.numStates × Fin K.numStates := fun j =>
    if j < L then f j else π' (j - L)
  have hp_lo : ∀ j, j < L → playPrefix π j = playPrefix f j := by
    intro j hj
    induction j with
    | zero => simp [playPrefix, π, hj]
    | succ m ihm =>
      simp only [playPrefix, π, hj, ↓reduceIte, ihm (by omega)]
  have hp_hi : ∀ k, playPrefix π (L + k) = playPrefix π' k ++ h := by
    intro k
    induction k with
    | zero =>
      cases hL : h.length with
      | zero =>
        have hnil : h = [] := List.eq_nil_of_length_eq_zero hL
        simp [playPrefix, π, L, hL, hnil, hπ'.1]
      | succ m =>
        have hmL : m < L := by simp [L, hL]
        have hpref_m : playPrefix f m = h := by
          have := hpref_f
          rw [hL] at this
          simp only [playPrefix, List.cons.injEq] at this
          exact this.2
        have hLeq : L = m + 1 := hL
        rw [Nat.add_zero, hLeq]
        simp only [playPrefix, π, show ¬ (m + 1 < L) by omega, ↓reduceIte,
          show m + 1 - L = 0 by omega, hπ'.1, List.singleton_append, hp_lo m hmL, hpref_m]
    | succ k ihk =>
      rw [show L + (k + 1) = (L + k) + 1 by omega]
      simp only [playPrefix, π, show ¬ L + k + 1 < L by omega, ↓reduceIte,
        show L + k + 1 - L = k + 1 by omega, ihk, List.cons_append]
  have hπ : ConsistentWith σ p π := by
    refine ⟨?_, fun j => ?_⟩
    · by_cases hL : 0 < L
      · simp [π, hL, hf0]
      · have hL0 : h.length = 0 := by omega
        have hu_eq : u = p := by rw [← hfl, hL0, hf0]
        simp [π, L, hL0, hπ'.1, hu_eq]
    · by_cases hj : j < L
      · rw [hp_lo j hj]
        by_cases hj1 : j + 1 < L
        · simpa [π, hj1] using hstepf j hj
        · have hj1eq : j + 1 = h.length := by omega
          have hfL : f (j + 1) = u := by rw [hj1eq]; exact hfl
          have hsub : j + 1 - L = 0 := by omega
          simpa [π, hj1, hsub, hπ'.1, hfL] using hstepf j hj
      · have hjk : j = L + (j - L) := by omega
        rw [hjk, hp_hi (j - L)]
        have hnext : π (L + (j - L) + 1) = π' (j - L + 1) := by
          simp only [π, show ¬ (L + (j - L) + 1) < L by omega, ↓reduceIte,
            show L + (j - L) + 1 - L = j - L + 1 by omega]
        rw [hnext]
        exact hπ'.2 (j - L)
  obtain ⟨N, r', hNr', hacc'⟩ := hplay π hπ
  refine ⟨N, r', fun i hi => ?_, hacc'⟩
  have hge : L + i ≥ N := by omega
  have := hNr' (L + i) hge
  simpa [π, show ¬ (L + i) < L by omega] using this

/-- Splits a chronological play list at the first position with stratum rank `≤ r`, returning
that entry position and the remaining suffix. -/
private def splitAtLower {AP : Type} (A : WATA AP) (K : KripkeStruct AP) (r : Nat) :
    List (Fin A.numStates × Fin K.numStates) →
      Option ((Fin A.numStates × Fin K.numStates) × List (Fin A.numStates × Fin K.numStates))
  | [] => none
  | v :: rest =>
    if A.rank v.1 ≤ r then some (v, rest) else splitAtLower A K r rest

/-- **Soundness and completeness of bottom-up stratum fixpoint evaluation (`solveUpTo`).**
For every stratum `r` and every `(q, s)` with `A.rank q ≤ r`, `solveUpTo A K r (q, s) = true`
if and only if Automaton has a winning weak acceptance strategy from `(q, s)`. -/
theorem solveUpTo_iff_wataAcceptsFrom (A : WATA AP) (K : KripkeStruct AP) :
    ∀ (r : Nat) (p : Fin A.numStates × Fin K.numStates), A.rank p.1 ≤ r →
      (solveUpTo A K r p = true ↔ A.AcceptsFrom K p.1 p.2) := by
  intro r
  induction r with
  | zero =>
    intro p hp
    have hr0 : A.rank p.1 = 0 := Nat.eq_zero_of_le_zero hp
    cases hacc : A.stratumAcc 0 with
    | false =>
      constructor
      · intro hsol
        have hiter : ∀ k (u : Fin A.numStates × Fin K.numStates), A.rank u.1 = 0 →
            stratumIter A K 0 (fun _ => false) false k u = true → A.AcceptsFrom K u.1 u.2 := by
          intro k
          induction k with
          | zero => intro u hu h0; simp [stratumIter, hu] at h0
          | succ k ih =>
            intro u hu hk
            simp only [stratumIter, stratumStep, Nat.not_lt_zero, ↓reduceIte, hu] at hk
            have hsat := (evalStep_eq_true_iff_stepSat K u.2 _ _).mp hk
            have hsat' := stepSat_restrict_vars K u.2 _ _ hsat
            refine acceptsFrom_of_stepSat A K u.1 u.2 _ hsat' (fun v' hv' => hv'.2) ?_
            intro v' ⟨hv_iter, hv_leg⟩
            have hrv' : A.rank v'.1 = 0 := by
              have := A.rank_le_of_legalStep K hv_leg; omega
            exact ih v' hrv' hv_iter
        simpa [solveUpTo, hacc] using hiter _ p hr0 (by simpa [solveUpTo, hacc] using hsol)
      · intro hwin
        by_contra hfalse
        have hpf : solveUpTo A K 0 p = false := by
          cases hv : solveUpTo A K 0 p <;> simp_all
        obtain ⟨σ, hval, hplay⟩ := hwin
        have hstep_next : ∀ h u, Reachable σ p h u → A.rank u.1 = 0 → solveUpTo A K 0 u = false →
            ∃ u', σ (u :: h) u' ∧ A.rank u'.1 = 0 ∧ solveUpTo A K 0 u' = false := by
          intro h u hr hu0 huf
          have ⟨hsat, hleg⟩ := hval h u hr
          have hev_false :
              evalStep K u.2 (solveUpTo A K 0) (A.delta u.1 (K.label u.2)) = false := by
            rw [← solveUpTo_fixpoint A K 0 hu0]; exact huf
          have hex : ∃ u', σ (u :: h) u' ∧ solveUpTo A K 0 u' = false := by
            by_contra hall
            have himp : ∀ u', σ (u :: h) u' → solveUpTo A K 0 u' = true := by
              intro u' hu'
              cases hv : solveUpTo A K 0 u' with
              | true => rfl
              | false => exact absurd ⟨u', hu', hv⟩ hall
            have hev_true :=
              (evalStep_eq_true_iff_stepSat K u.2 _ _).mpr (stepSat_mono himp hsat)
            rw [hev_true] at hev_false; exact Bool.noConfusion hev_false
          obtain ⟨u', hu', hu'f⟩ := hex
          have hru' : A.rank u'.1 = 0 := by
            have := A.rank_le_of_legalStep K (hleg u' hu'); omega
          exact ⟨u', hu', hru', hu'f⟩
        classical
        let stepState :
            {x : List (Fin A.numStates × Fin K.numStates) × (Fin A.numStates × Fin K.numStates) //
              Reachable σ p x.1 x.2 ∧ A.rank x.2.1 = 0 ∧ solveUpTo A K 0 x.2 = false} →
            {x : List (Fin A.numStates × Fin K.numStates) × (Fin A.numStates × Fin K.numStates) //
              Reachable σ p x.1 x.2 ∧ A.rank x.2.1 = 0 ∧ solveUpTo A K 0 x.2 = false} :=
          fun cur =>
            let hex := hstep_next cur.val.1 cur.val.2 cur.prop.1 cur.prop.2.1 cur.prop.2.2
            let u' := Classical.choose hex
            let hu' := Classical.choose_spec hex
            ⟨⟨cur.val.2 :: cur.val.1, u'⟩, Reachable.step cur.prop.1 hu'.1, hu'.2.1, hu'.2.2⟩
        let seq : Nat →
            {x : List (Fin A.numStates × Fin K.numStates) × (Fin A.numStates × Fin K.numStates) //
              Reachable σ p x.1 x.2 ∧ A.rank x.2.1 = 0 ∧ solveUpTo A K 0 x.2 = false} :=
          Nat.rec ⟨⟨[], p⟩, Reachable.start, hr0, hpf⟩ (fun _ cur => stepState cur)
        let π : Nat → Fin A.numStates × Fin K.numStates := fun i => (seq i).val.2
        have hpref_seq : ∀ i, playPrefix π i = (seq i).val.2 :: (seq i).val.1 := by
          intro i
          induction i with
          | zero => rfl
          | succ k ih =>
            change (seq (k + 1)).val.2 :: playPrefix π k =
              (seq (k + 1)).val.2 :: (seq (k + 1)).val.1
            rw [ih]
        have hπ : ConsistentWith σ p π := by
          refine ⟨rfl, fun i => ?_⟩
          rw [hpref_seq i]
          exact (Classical.choose_spec
            (hstep_next (seq i).val.1 (seq i).val.2 (seq i).prop.1 (seq i).prop.2.1
              (seq i).prop.2.2)).1
        obtain ⟨N, r', hNr', hacc'⟩ := hplay π hπ
        have hr'0 : r' = 0 := by
          rw [← hNr' N (Nat.le_refl N)]
          exact (seq N).prop.2.1
        rw [hr'0, hacc] at hacc'
        exact Bool.noConfusion hacc'
    | true =>
      constructor
      · intro hsol
        let σ : Strategy A.toATA K := fun h v' =>
          match h with
          | [] => False
          | v :: _ => solveUpTo A K 0 v' = true ∧ LegalATAStep A.toATA K v.1 v.2 v'
        have hreach_inv : ∀ h v, Reachable σ p h v →
            solveUpTo A K 0 v = true ∧ A.rank v.1 = 0 := by
          intro h v hr
          induction hr with
          | start => exact ⟨hsol, hr0⟩
          | @step h' u u' _ hu ih =>
            have hru' : A.rank u'.1 = 0 := by
              have := A.rank_le_of_legalStep K hu.2; omega
            exact ⟨hu.1, hru'⟩
        refine ⟨σ, ?_, ?_⟩
        · intro h v hr
          obtain ⟨hvsol, hv0⟩ := hreach_inv h v hr
          have hev := (solveUpTo_fixpoint A K 0 hv0).symm.trans hvsol
          have hsat := (evalStep_eq_true_iff_stepSat K v.2 _ _).mp hev
          have hsat' := stepSat_restrict_vars K v.2 _ _ hsat
          exact ⟨hsat', fun v' hv' => hv'.2⟩
        · intro π hπ
          refine ⟨0, 0, fun i _ => ?_, hacc⟩
          have hr := reachable_of_consistent hπ i
          exact (hreach_inv _ _ hr).2
      · intro hwin
        have hgfp : ∀ k (u : Fin A.numStates × Fin K.numStates), A.rank u.1 = 0 →
            A.AcceptsFrom K u.1 u.2 →
            stratumIter A K 0 (fun _ => false) true k u = true := by
          intro k
          induction k with
          | zero => intro u hu _; simp [stratumIter, hu]
          | succ k ih =>
            intro u hu ⟨σ, hval, hplay⟩
            simp only [stratumIter, stratumStep, Nat.not_lt_zero, ↓reduceIte, hu]
            have ⟨hsat, hleg⟩ := hval [] u Reachable.start
            apply (evalStep_eq_true_iff_stepSat K u.2 _ _).mpr
            refine stepSat_mono (fun v' hv' => ?_) hsat
            have hrv' : A.rank v'.1 = 0 := by
              have := A.rank_le_of_legalStep K (hleg v' hv'); omega
            exact ih v' hrv' (acceptsFrom_of_first_step A K hval hplay hv')
        simpa [solveUpTo, hacc] using hgfp _ p hr0 hwin
  | succ r ihr =>
    intro p hp
    by_cases hlt : A.rank p.1 ≤ r
    · rw [← solveUpTo_eq_of_le A K (Nat.le_succ r) hlt]
      exact ihr p hlt
    · have hreq : A.rank p.1 = r + 1 := by omega
      cases hacc : A.stratumAcc (r + 1) with
      | false =>
        -- Rejecting stratum r + 1 (LFP)
        constructor
        · intro hsol
          have hiter : ∀ k (u : Fin A.numStates × Fin K.numStates), A.rank u.1 ≤ r + 1 →
              stratumIter A K (r + 1) (solveUpTo A K r) false k u = true →
              A.AcceptsFrom K u.1 u.2 := by
            intro k
            induction k with
            | zero =>
              intro u hu h0
              by_cases hult : A.rank u.1 < r + 1
              · rw [stratumIter_lt A K (r + 1) _ false 0 hult] at h0
                exact (ihr u (by omega)).mp h0
              · have hueq : A.rank u.1 = r + 1 := by omega
                simp [stratumIter, hueq] at h0
            | succ k ih =>
              intro u hu hk
              by_cases hult : A.rank u.1 < r + 1
              · rw [stratumIter_lt A K (r + 1) _ false (k + 1) hult] at hk
                exact (ihr u (by omega)).mp hk
              · have hueq : A.rank u.1 = r + 1 := by omega
                simp only [stratumIter, stratumStep, hueq, Nat.lt_irrefl, ↓reduceIte] at hk
                have hsat := (evalStep_eq_true_iff_stepSat K u.2 _ _).mp hk
                have hsat' := stepSat_restrict_vars K u.2 _ _ hsat
                refine acceptsFrom_of_stepSat A K u.1 u.2 _ hsat' (fun v' hv' => hv'.2) ?_
                intro v' ⟨hv_iter, hv_leg⟩
                have hrv' : A.rank v'.1 ≤ r + 1 :=
                  Nat.le_trans (A.rank_le_of_legalStep K hv_leg) hu
                exact ih v' hrv' hv_iter
          simpa [solveUpTo, hacc] using hiter _ p hp (by simpa [solveUpTo, hacc] using hsol)
        · intro hwin
          by_contra hfalse
          have hpf : solveUpTo A K (r + 1) p = false := by
            cases hv : solveUpTo A K (r + 1) p <;> simp_all
          obtain ⟨σ, hval, hplay⟩ := hwin
          have hstep_next : ∀ h u, Reachable σ p h u →
              A.rank u.1 = r + 1 → solveUpTo A K (r + 1) u = false →
              ∃ u', σ (u :: h) u' ∧ A.rank u'.1 = r + 1 ∧ solveUpTo A K (r + 1) u' = false := by
            intro h u hr hu_eq huf
            have ⟨hsat, hleg⟩ := hval h u hr
            have hev_false :
                evalStep K u.2 (solveUpTo A K (r + 1)) (A.delta u.1 (K.label u.2)) = false := by
              rw [← solveUpTo_fixpoint A K (r + 1) hu_eq]; exact huf
            have hex : ∃ u', σ (u :: h) u' ∧ solveUpTo A K (r + 1) u' = false := by
              by_contra hall
              have himp : ∀ u', σ (u :: h) u' → solveUpTo A K (r + 1) u' = true := by
                intro u' hu'
                cases hv : solveUpTo A K (r + 1) u' with
                | true => rfl
                | false => exact absurd ⟨u', hu', hv⟩ hall
              have hev_true :=
                (evalStep_eq_true_iff_stepSat K u.2 _ _).mpr (stepSat_mono himp hsat)
              rw [hev_true] at hev_false; exact Bool.noConfusion hev_false
            obtain ⟨u', hu', hu'f⟩ := hex
            have hle' : A.rank u'.1 ≤ r + 1 := by
              have := A.rank_le_of_legalStep K (hleg u' hu'); omega
            by_cases hlt' : A.rank u'.1 ≤ r
            · exfalso
              have hacc_u' :=
                acceptsFrom_of_reachable A K hval hplay (Reachable.step hr hu')
              have hsol_t := (ihr u' hlt').mpr hacc_u'
              rw [solveUpTo_eq_of_le A K (Nat.le_succ r) hlt'] at hsol_t
              rw [hsol_t] at hu'f
              exact Bool.noConfusion hu'f
            · exact ⟨u', hu', by omega, hu'f⟩
          classical
          let stepState :
              {x : List (Fin A.numStates × Fin K.numStates) × (Fin A.numStates × Fin K.numStates) //
                Reachable σ p x.1 x.2 ∧ A.rank x.2.1 = r + 1 ∧ solveUpTo A K (r + 1) x.2 = false} →
              {x : List (Fin A.numStates × Fin K.numStates) × (Fin A.numStates × Fin K.numStates) //
                Reachable σ p x.1 x.2 ∧ A.rank x.2.1 = r + 1 ∧ solveUpTo A K (r + 1) x.2 = false} :=
            fun cur =>
              let hex := hstep_next cur.val.1 cur.val.2 cur.prop.1 cur.prop.2.1 cur.prop.2.2
              let u' := Classical.choose hex
              let hu' := Classical.choose_spec hex
              ⟨⟨cur.val.2 :: cur.val.1, u'⟩, Reachable.step cur.prop.1 hu'.1, hu'.2.1, hu'.2.2⟩
          let seq : Nat →
              {x : List (Fin A.numStates × Fin K.numStates) × (Fin A.numStates × Fin K.numStates) //
                Reachable σ p x.1 x.2 ∧ A.rank x.2.1 = r + 1 ∧ solveUpTo A K (r + 1) x.2 = false} :=
            Nat.rec ⟨⟨[], p⟩, Reachable.start, hreq, hpf⟩ (fun _ cur => stepState cur)
          let π : Nat → Fin A.numStates × Fin K.numStates := fun i => (seq i).val.2
          have hpref_seq : ∀ i, playPrefix π i = (seq i).val.2 :: (seq i).val.1 := by
            intro i
            induction i with
            | zero => rfl
            | succ k ih =>
              change (seq (k + 1)).val.2 :: playPrefix π k =
                (seq (k + 1)).val.2 :: (seq (k + 1)).val.1
              rw [ih]
          have hπ : ConsistentWith σ p π := by
            refine ⟨rfl, fun i => ?_⟩
            rw [hpref_seq i]
            exact (Classical.choose_spec
              (hstep_next (seq i).val.1 (seq i).val.2 (seq i).prop.1 (seq i).prop.2.1
                (seq i).prop.2.2)).1
          obtain ⟨N, r', hNr', hacc'⟩ := hplay π hπ
          have hr'eq : r' = r + 1 := by
            rw [← hNr' N (Nat.le_refl N)]
            exact (seq N).prop.2.1
          rw [hr'eq, hacc] at hacc'
          exact Bool.noConfusion hacc'
      | true =>
        -- Accepting stratum r + 1 (GFP)
        constructor
        · intro hsol
          classical
          -- For every lower-stratum winning vertex, pick a winning strategy
          let lowerStrat (u : Fin A.numStates × Fin K.numStates) : Strategy A.toATA K :=
            if h : A.rank u.1 ≤ r ∧ solveUpTo A K r u = true then
              Classical.choose ((ihr u h.1).mp h.2)
            else fun _ _ => False
          have hlow_val : ∀ u (h : A.rank u.1 ≤ r ∧ solveUpTo A K r u = true),
              ValidStrategy A.toATA K u (lowerStrat u) := by
            intro u h
            simpa [lowerStrat, h] using (Classical.choose_spec ((ihr u h.1).mp h.2)).1
          have hlow_win : ∀ u (h : A.rank u.1 ≤ r ∧ solveUpTo A K r u = true) π,
              ConsistentWith (lowerStrat u) u π → A.WeakWin π := by
            intro u h
            simpa [lowerStrat, h] using (Classical.choose_spec ((ihr u h.1).mp h.2)).2
          -- Strategy: stay in `solveUpTo (r+1)` while in stratum `r+1`; once dropped to rank ≤ r,
          -- switch permanently to `lowerStrat` at the entry vertex.
          let σ : Strategy A.toATA K := fun h v' =>
            match splitAtLower A K r h.reverse with
            | none =>
              match h with
              | [] => False
              | v :: _ => solveUpTo A K (r + 1) v' = true ∧ LegalATAStep A.toATA K v.1 v.2 v'
            | some (u, rest) => lowerStrat u (u :: rest).reverse v'
          have hsplit_append_top : ∀ l w, (∀ x ∈ l, ¬ A.rank x.1 ≤ r) →
              splitAtLower A K r (l ++ [w]) =
                if A.rank w.1 ≤ r then some (w, []) else none := by
            intro l w hl
            induction l with
            | nil => simp [splitAtLower]
            | cons a l ih =>
              have ha : ¬ A.rank a.1 ≤ r := hl a (by simp)
              simp only [List.cons_append, splitAtLower, ha, ↓reduceIte]
              exact ih (fun x hx => hl x (by simp [hx]))
          have hsplit_append_some : ∀ l u rest w, splitAtLower A K r l = some (u, rest) →
              splitAtLower A K r (l ++ [w]) = some (u, rest ++ [w]) := by
            intro l u rest w hl
            induction l generalizing rest with
            | nil => simp [splitAtLower] at hl
            | cons a l ih =>
              simp only [List.cons_append, splitAtLower] at hl ⊢
              split_ifs at hl ⊢ with ha
              · simp only [Option.some.injEq, Prod.mk.injEq] at hl
                obtain ⟨rfl, rfl⟩ := hl
                rfl
              · exact ih rest hl
          have hreach_inv : ∀ h v, Reachable σ p h v →
              (splitAtLower A K r (v :: h).reverse = none ∧
                (∀ x ∈ (v :: h).reverse, ¬ A.rank x.1 ≤ r) ∧
                A.rank v.1 = r + 1 ∧ solveUpTo A K (r + 1) v = true) ∨
              (∃ u rest hlow, splitAtLower A K r (v :: h).reverse = some (u, rest) ∧
                A.rank u.1 ≤ r ∧ solveUpTo A K r u = true ∧
                (u :: rest).reverse = v :: hlow ∧
                Reachable (lowerStrat u) u hlow v) := by
            intro h v hr
            induction hr with
            | start =>
              left
              have hnot : ¬ A.rank p.1 ≤ r := by omega
              refine ⟨by simp [splitAtLower, hnot],
                fun x hx => by simp only [List.reverse_singleton, List.mem_singleton] at hx; exact hx ▸ hnot,
                hreq, hsol⟩
            | @step h' w w' _ hw ih =>
              have hrev_step : (w' :: w :: h').reverse = (w :: h').reverse ++ [w'] := by simp
              rcases ih with ⟨hsp, hall, hwr, hwsol⟩ | ⟨u, rest, hlow, hsp, hur, husol, hrevu, hrl⟩
              · have hw' : solveUpTo A K (r + 1) w' = true ∧ LegalATAStep A.toATA K w.1 w.2 w' := by
                  have hhw : σ (w :: h') w' := hw
                  simp only [σ, hsp] at hhw
                  exact hhw
                have hle' : A.rank w'.1 ≤ r + 1 := by
                  have := A.rank_le_of_legalStep K hw'.2; omega
                rw [hrev_step, hsplit_append_top _ _ hall]
                by_cases hlt' : A.rank w'.1 ≤ r
                · right
                  have hw'r : solveUpTo A K r w' = true := by
                    rw [solveUpTo_eq_of_le A K (Nat.le_succ r) hlt']; exact hw'.1
                  exact ⟨w', [], [], by simp [hlt'], hlt', hw'r, rfl, Reachable.start⟩
                · left
                  refine ⟨by simp [hlt'], ?_, by omega, hw'.1⟩
                  intro x hx
                  rw [List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hall x hx
                  · exact hlt'
              · have hw' : lowerStrat u (w :: hlow) w' := by
                  have : σ (w :: h') w' := hw
                  simp only [σ, hsp, hrevu] at this
                  exact this
                right
                refine ⟨u, rest ++ [w'], w :: hlow, ?_, hur, husol, ?_, Reachable.step hrl hw'⟩
                · rw [hrev_step]
                  exact hsplit_append_some _ u rest w' hsp
                · have : (u :: (rest ++ [w'])).reverse = w' :: (u :: rest).reverse := by
                    simp [List.reverse_cons, List.reverse_append]
                  rw [this, hrevu]
          refine ⟨σ, ?_, ?_⟩
          · intro h v hr
            rcases hreach_inv h v hr with
              ⟨hsp, _, hvr, hvsol⟩ | ⟨u, rest, hlow, hsp, hur, husol, hrevu, hrl⟩
            · have hev := (solveUpTo_fixpoint A K (r + 1) hvr).symm.trans hvsol
              have hsat := (evalStep_eq_true_iff_stepSat K v.2 _ _).mp hev
              have hsat' := stepSat_restrict_vars K v.2 _ _ hsat
              have hEq : σ (v :: h) =
                  fun v' => solveUpTo A K (r + 1) v' = true ∧ LegalATAStep A.toATA K v.1 v.2 v' := by
                funext v'
                simp only [σ, hsp]
              rw [hEq]
              exact ⟨hsat', fun v' hv' => hv'.2⟩
            · have hEq : σ (v :: h) = lowerStrat u (v :: hlow) := by
                funext x
                simp only [σ, hsp, hrevu]
              rw [hEq]
              exact hlow_val u ⟨hur, husol⟩ hlow v hrl
          · intro π hπ
            have hplay_cons : ∀ n, playPrefix π n =
                π n :: (match n with | 0 => [] | m + 1 => playPrefix π m) := fun n => by
              cases n <;> rfl
            by_cases hex : ∃ k, A.rank (π k).1 ≤ r
            · let k₀ := Nat.find hex
              have hk₀ : A.rank (π k₀).1 ≤ r := Nat.find_spec hex
              have hlt_k₀ : ∀ j < k₀, ¬ A.rank (π j).1 ≤ r := fun j hj => Nat.find_min hex hj
              have hpref_rev : ∀ m, (playPrefix π m).reverse = (List.range (m + 1)).map π := by
                intro m
                induction m with
                | zero => simp [playPrefix]
                | succ m ihm =>
                  simp [playPrefix, List.range_succ, ihm]
              have hsplit_eq : ∀ m,
                  splitAtLower A K r (playPrefix π (k₀ + m)).reverse =
                    some (π k₀, (List.range m).map (fun j => π (k₀ + j + 1))) := by
                intro m
                induction m with
                | zero =>
                  have hsplit_lo : ∀ j ≤ k₀,
                      (∀ i < j, ¬ A.rank (π i).1 ≤ r) →
                      splitAtLower A K r ((List.range j).map π) = none := by
                    intro j _ hj
                    induction j with
                    | zero => simp [splitAtLower]
                    | succ j ihj =>
                      rw [List.range_succ, List.map_append, List.map_singleton]
                      have hall : ∀ x ∈ (List.range j).map π, ¬ A.rank x.1 ≤ r := by
                        intro x hx
                        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
                        exact hj i (by rw [List.mem_range] at hi; omega)
                      rw [hsplit_append_top _ _ hall]
                      simp [hj j (Nat.lt_succ_self j)]
                  rw [Nat.add_zero, hpref_rev k₀, List.range_succ, List.map_append,
                    List.map_singleton]
                  have hall : ∀ x ∈ (List.range k₀).map π, ¬ A.rank x.1 ≤ r := by
                    intro x hx
                    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
                    exact hlt_k₀ i (List.mem_range.mp hi)
                  rw [hsplit_append_top _ _ hall]
                  simp [hk₀]
                | succ m ihm =>
                  rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, playPrefix, List.reverse_cons]
                  rw [hsplit_append_some _ _ _ _ ihm, List.range_succ, List.map_append,
                    List.map_singleton]
              have hr_k₀ := reachable_of_consistent hπ k₀
              have hsol_k₀ : solveUpTo A K r (π k₀) = true := by
                rcases hreach_inv _ _ hr_k₀ with
                  ⟨hsp, _, _, _⟩ | ⟨u, rest, _, hsp, _, husol, _, _⟩
                · rw [← hplay_cons k₀, show k₀ = k₀ + 0 by omega, hsplit_eq 0] at hsp
                  cases hsp
                · rw [← hplay_cons k₀, show k₀ = k₀ + 0 by omega, hsplit_eq 0] at hsp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hsp
                  rw [hsp.1]
                  exact husol
              let π' : Nat → Fin A.numStates × Fin K.numStates := fun m => π (k₀ + m)
              have hrev_tail : ∀ m,
                  (π k₀ :: (List.range m).map (fun j => π (k₀ + j + 1))).reverse =
                    playPrefix π' m := by
                intro m
                induction m with
                | zero => rfl
                | succ m ihm =>
                  simp only [List.range_succ, List.map_append, List.map_singleton]
                  have : (π k₀ :: ((List.range m).map (fun j => π (k₀ + j + 1)) ++
                      [π (k₀ + m + 1)])).reverse =
                      π (k₀ + m + 1) ::
                        (π k₀ :: (List.range m).map (fun j => π (k₀ + j + 1))).reverse := by
                    simp [List.reverse_cons, List.reverse_append]
                  rw [this, ihm]
                  rfl
              have hπ' : ConsistentWith (lowerStrat (π k₀)) (π k₀) π' := by
                refine ⟨by simp [π'], fun m => ?_⟩
                have hstep := hπ.2 (k₀ + m)
                have hEq : σ (playPrefix π (k₀ + m)) = lowerStrat (π k₀) (playPrefix π' m) := by
                  funext x
                  simp only [σ, hsplit_eq m, hrev_tail m]
                rw [hEq] at hstep
                simpa [π', Nat.add_assoc] using hstep
              obtain ⟨N, r', hNr', hacc'⟩ := hlow_win (π k₀) ⟨hk₀, hsol_k₀⟩ π' hπ'
              refine ⟨k₀ + N, r', fun i hi => ?_, hacc'⟩
              have hi' : i = k₀ + (i - k₀) := by omega
              rw [hi']
              exact hNr' (i - k₀) (by omega)
            · -- Play stays in stratum `r + 1` forever: wins because `stratumAcc (r + 1) = true`!
              refine ⟨0, r + 1, fun i _ => ?_, hacc⟩
              have hr := reachable_of_consistent hπ i
              rcases hreach_inv _ _ hr with
                ⟨_, _, hir, _⟩ | ⟨u, rest, _, hsp, hur, _, _, _⟩
              · exact hir
              · exfalso
                have hmem_split : ∀ l u rest, splitAtLower A K r l = some (u, rest) → u ∈ l := by
                  intro l
                  induction l with
                  | nil => intro _ _ h; simp [splitAtLower] at h
                  | cons a l ihl =>
                    intro u rest h
                    simp only [splitAtLower] at h
                    split_ifs at h with ha
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h
                      exact h.1 ▸ List.mem_cons_self
                    · exact List.mem_cons_of_mem a (ihl u rest h)
                have hu_mem : u ∈ (playPrefix π i).reverse := by
                  rw [hplay_cons i]
                  exact hmem_split _ _ _ hsp
                have hmem_play : ∀ m x, x ∈ playPrefix π m → ∃ j ≤ m, π j = x := by
                  intro m
                  induction m with
                  | zero =>
                    intro x hx
                    simp only [playPrefix, List.mem_singleton] at hx
                    exact ⟨0, Nat.le_refl 0, hx.symm⟩
                  | succ m ihm =>
                    intro x hx
                    simp only [playPrefix, List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · exact ⟨m + 1, Nat.le_refl _, rfl⟩
                    · obtain ⟨j, hj, rfl⟩ := ihm x hx
                      exact ⟨j, by omega, rfl⟩
                obtain ⟨j, _, rfl⟩ := hmem_play i u (List.mem_reverse.mp hu_mem)
                exact hex ⟨j, hur⟩
        · intro hwin
          have hgfp : ∀ k (u : Fin A.numStates × Fin K.numStates), A.rank u.1 ≤ r + 1 →
              A.AcceptsFrom K u.1 u.2 →
              stratumIter A K (r + 1) (solveUpTo A K r) true k u = true := by
            intro k
            induction k with
            | zero =>
              intro u hu hacc_u
              by_cases hult : A.rank u.1 < r + 1
              · rw [stratumIter_lt A K (r + 1) _ true 0 hult]
                exact (ihr u (by omega)).mpr hacc_u
              · have hueq : A.rank u.1 = r + 1 := by omega
                simp [stratumIter, hueq]
            | succ k ih =>
              intro u hu hacc_u
              by_cases hult : A.rank u.1 < r + 1
              · rw [stratumIter_lt A K (r + 1) _ true (k + 1) hult]
                exact (ihr u (by omega)).mpr hacc_u
              · have hueq : A.rank u.1 = r + 1 := by omega
                obtain ⟨σ, hval, hplay⟩ := hacc_u
                simp only [stratumIter, stratumStep, hueq, Nat.lt_irrefl, ↓reduceIte]
                have ⟨hsat, hleg⟩ := hval [] u Reachable.start
                apply (evalStep_eq_true_iff_stepSat K u.2 _ _).mpr
                refine stepSat_mono (fun v' hv' => ?_) hsat
                have hrv' : A.rank v'.1 ≤ r + 1 :=
                  Nat.le_trans (A.rank_le_of_legalStep K (hleg v' hv')) hu
                exact ih v' hrv' (acceptsFrom_of_first_step A K hval hplay hv')
          simpa [solveUpTo, hacc] using hgfp _ p hp hwin

/-! ### Dualization & Complementation Theorem (KVW00 Theorem 3.2) -/

/-- Stratum cardinality is unchanged by dualization. -/
@[simp] theorem stratumCard_dual (A : WATA AP) (r : Nat) :
    stratumCard A.dual r = stratumCard A r := rfl

/-- Duality of `stratumIter`: dualizing `A` and negating both `prev` (on lower strata) and
`initVal` negates `stratumIter` at every round `k` on all strata `≤ r`. -/
theorem stratumIter_dual (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prev₁ prev₂ : Fin A.numStates × Fin K.numStates → Bool)
    (hprev : ∀ p, A.rank p.1 < r → prev₁ p = !prev₂ p)
    (initVal : Bool) :
    ∀ k p, A.rank p.1 ≤ r →
      stratumIter A.dual K r prev₁ (!initVal) k p = !(stratumIter A K r prev₂ initVal k p) := by
  intro k
  induction k with
  | zero =>
    intro p hp
    by_cases hlt : A.rank p.1 < r
    · simp only [stratumIter, WATA.dual_rank, hlt, ↓reduceIte]
      exact hprev p hlt
    · have heq : A.rank p.1 = r := by omega
      simp [stratumIter, WATA.dual_rank, heq]
  | succ k ih =>
    intro p hp
    by_cases hlt : A.rank p.1 < r
    · simp only [stratumIter, stratumStep, WATA.dual_rank, hlt, ↓reduceIte]
      exact hprev p hlt
    · have heq : A.rank p.1 = r := by omega
      simp only [stratumIter, stratumStep, WATA.dual_rank, heq, Nat.lt_irrefl, ↓reduceIte]
      have hd := evalStep_dual K p.2
        (fun x : Fin A.numStates × Fin K.numStates =>
          stratumIter A.dual K r prev₁ (!initVal) k x)
        (A.delta p.1 (K.label p.2))
      change evalStep K p.2
          (fun x : Fin A.numStates × Fin K.numStates =>
            stratumIter A.dual K r prev₁ (!initVal) k x)
          ((A.delta p.1 (K.label p.2)).dual.map Move.dual) =
        !(evalStep K p.2 (stratumIter A K r prev₂ initVal k) (A.delta p.1 (K.label p.2)))
      rw [hd]
      congr 1
      unfold evalStep
      apply PosBool.eval_congr
      intro m hm
      have hw := (PosBool.allVars_iff_mem_vars _ _).mp (A.weak p.1 (K.label p.2)) m hm
      cases m with
      | here q' =>
        have hq' : A.rank q' ≤ r := by omega
        exact (congrArg (! ·) (ih (q', p.2) hq')).trans (Bool.not_not _)
      | box q' =>
        have hq' : A.rank q' ≤ r := by omega
        dsimp only
        congr 1; funext s'
        exact (congrArg (! ·) (ih (q', s') hq')).trans (Bool.not_not _)
      | diamond q' =>
        have hq' : A.rank q' ≤ r := by omega
        dsimp only
        congr 1; funext s'
        exact (congrArg (! ·) (ih (q', s') hq')).trans (Bool.not_not _)

/-- Dualizing a `WATA` flips `solveUpTo` bit-for-bit on all strata `≤ r`. -/
theorem solveUpTo_dual (A : WATA AP) (K : KripkeStruct AP) :
    ∀ r p, A.rank p.1 ≤ r → solveUpTo A.dual K r p = !(solveUpTo A K r p) := by
  intro r
  induction r with
  | zero =>
    intro p hp
    simp only [solveUpTo, WATA.dual_stratumAcc, stratumCard_dual]
    exact stratumIter_dual A K 0 (fun _ => false) (fun _ => false)
      (fun _ hlt => absurd hlt (Nat.not_lt_zero _)) (A.stratumAcc 0) _ p hp
  | succ r ih =>
    intro p hp
    simp only [solveUpTo, WATA.dual_stratumAcc, stratumCard_dual]
    exact stratumIter_dual A K (r + 1) (solveUpTo A.dual K r) (solveUpTo A K r)
      (fun u hlt => ih u (by omega)) (A.stratumAcc (r + 1)) _ p hp

/-- **Complementation via Dualization (state-general form, KVW00 Theorem 3.2).**
For any weak alternating tree automaton `A`, finite serial Kripke structure `K`, automaton
state `q`, and Kripke state `s`, the dual automaton `A.dual` accepts from `(q, s)` if and only
if `A` does not accept from `(q, s)`. -/
theorem wata_dual_complementation_from (A : WATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates) :
    A.dual.AcceptsFrom K q s ↔ ¬ A.AcceptsFrom K q s := by
  have h1 := solveUpTo_iff_wataAcceptsFrom A.dual K (A.rank q) (q, s) (Nat.le_refl _)
  have h2 := solveUpTo_iff_wataAcceptsFrom A K (A.rank q) (q, s) (Nat.le_refl _)
  have h3 := solveUpTo_dual A K (A.rank q) (q, s) (Nat.le_refl _)
  dsimp only at h1 h2
  rw [← h1, ← h2, h3]
  cases hv : solveUpTo A K (A.rank q) (q, s) <;> simp [hv]

/-- **Complementation via Dualization (KVW00 Theorem 3.2).**
Dualizing the transition formulas and flipping stratum polarities of a `WATA` complements its
accepted language on every finite serial Kripke structure without changing the state count. -/
theorem wata_dual_complementation (A : WATA AP) (K : KripkeStruct AP) (s : Fin K.numStates) :
    A.dual.Accepts K s ↔ ¬ A.Accepts K s :=
  wata_dual_complementation_from A K A.init s

/-! ## Section 6: Compositional Stratified `WATA` Builders -/

/-- A 1-state leaf `WATA` whose transition formula mentions no state moves (e.g. `tt`, `ff`, or
a propositional test on `σ`). -/
def WATA.single (acc : Bool) (d : (AP → Bool) → PosBool (Move (Fin 1)))
    (hd : ∀ σ, (d σ).AllVars fun m => match m with | .here _ => False | _ => True) :
    WATA AP where
  numStates := 1
  init := ⟨0, Nat.zero_lt_one⟩
  accepting := fun _ => acc
  delta := fun _ => d
  rank := fun _ => 0
  stratumAcc := fun _ => acc
  accepting_eq := fun _ => rfl
  weak := fun q σ => by
    refine PosBool.allVars_mono (fun m hm => ?_) (hd σ)
    cases m with
    | here _ => exact False.elim hm
    | box _ => exact Nat.le_refl 0
    | diamond _ => exact Nat.le_refl 0

/-- Every 1-state `WATA.single` is trivially very weak (singleton strata). -/
theorem WATA.isVeryWeak_single {acc : Bool} {d : (AP → Bool) → PosBool (Move (Fin 1))}
    {hd : ∀ σ, (d σ).AllVars fun m => match m with | .here _ => False | _ => True} :
    (WATA.single acc d hd).IsVeryWeak := by
  intro q₁ q₂ _
  have h1 : q₁.val < 1 := q₁.isLt
  have h2 : q₂.val < 1 := q₂.isLt
  exact Fin.ext (by omega)

/-- Embeds a `Fin n` into `Fin (n + 1)` by preserving its value. -/
def liftLeft1 {n : Nat} (q : Fin n) : Fin (n + 1) :=
  ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩

/-- Top state `n` in `Fin (n + 1)`. -/
def topState1 (n : Nat) : Fin (n + 1) :=
  ⟨n, Nat.lt_succ_self n⟩

/-- Compositional unary extension `addTopUnary`: adds one new top initial state (at rank
`A.maxRank + 1` with polarity `topAcc`) above an existing `WATA` `A`. State count is
`A.numStates + 1`. -/
def WATA.addTopUnary (A : WATA AP) (topAcc : Bool)
    (topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + 1))))
    (htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates
      | .box _ => True
      | .diamond _ => True) : WATA AP where
  numStates := A.numStates + 1
  init := topState1 A.numStates
  accepting := fun q =>
    if h : q.val < A.numStates then A.accepting ⟨q.val, h⟩ else topAcc
  delta := fun q σ =>
    if h : q.val < A.numStates then
      (A.delta ⟨q.val, h⟩ σ).map (Move.map liftLeft1)
    else
      topDelta σ
  rank := fun q =>
    if h : q.val < A.numStates then A.rank ⟨q.val, h⟩ else A.maxRank + 1
  stratumAcc := fun r => if r ≤ A.maxRank then A.stratumAcc r else topAcc
  accepting_eq := fun q => by
    split_ifs with h hle
    · exact A.accepting_eq ⟨q.val, h⟩
    · exact absurd (A.rank_le_maxRank ⟨q.val, h⟩) hle
    · omega
    · rfl
  weak := fun q σ => by
    by_cases hq : q.val < A.numStates
    · simp only [hq, ↓reduceDIte]
      rw [PosBool.allVars_map]
      refine PosBool.allVars_mono (fun m hm => ?_) (A.weak ⟨q.val, hq⟩ σ)
      cases m with
      | here q' => simpa [Move.map, liftLeft1, q'.isLt] using hm
      | box q' => simpa [Move.map, liftLeft1, q'.isLt] using hm
      | diamond q' => simpa [Move.map, liftLeft1, q'.isLt] using hm
    · simp only [hq, ↓reduceDIte]
      refine PosBool.allVars_mono (fun m hm => ?_) (htop σ)
      cases m with
      | here q' =>
        simp only [hm, ↓reduceDIte]
        exact Nat.lt_succ_of_le (A.rank_le_maxRank ⟨q'.val, hm⟩)
      | box q' =>
        by_cases hq' : q'.val < A.numStates
        · simp only [hq', ↓reduceDIte]
          exact Nat.le_succ_of_le (A.rank_le_maxRank ⟨q'.val, hq'⟩)
        · simp [hq']
      | diamond q' =>
        by_cases hq' : q'.val < A.numStates
        · simp only [hq', ↓reduceDIte]
          exact Nat.le_succ_of_le (A.rank_le_maxRank ⟨q'.val, hq'⟩)
        · simp [hq']

/-- `addTopUnary` preserves `IsVeryWeak`. -/
theorem WATA.isVeryWeak_addTopUnary {A : WATA AP} (hA : A.IsVeryWeak)
    {topAcc : Bool} {topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + 1)))}
    {htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates
      | .box _ => True
      | .diamond _ => True} :
    (A.addTopUnary topAcc topDelta htop).IsVeryWeak := by
  intro q₁ q₂ heq
  simp only [WATA.addTopUnary] at heq
  by_cases h1 : q₁.val < A.numStates <;> by_cases h2 : q₂.val < A.numStates
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hfin := congrArg Fin.val (hA heq)
    exact Fin.ext hfin
  · simp only [h1, h2, ↓reduceDIte] at heq
    have := A.rank_le_maxRank ⟨q₁.val, h1⟩; omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    have := A.rank_le_maxRank ⟨q₂.val, h2⟩; omega
  · have h1lt : q₁.val < A.numStates + 1 := q₁.isLt
    have h2lt : q₂.val < A.numStates + 1 := q₂.isLt
    exact Fin.ext (by omega)

/-- Embeds `Fin n` into `Fin (n + m + 1)` as a left sub-automaton state. -/
def liftBinLeft {n m : Nat} (q : Fin n) : Fin (n + m + 1) :=
  ⟨q.val, by omega⟩

/-- Embeds `Fin m` into `Fin (n + m + 1)` as a right sub-automaton state. -/
def liftBinRight {n m : Nat} (q : Fin m) : Fin (n + m + 1) :=
  ⟨n + q.val, by omega⟩

/-- Top initial state `n + m` of a binary combination `Fin (n + m + 1)`. -/
def topStateBin (n m : Nat) : Fin (n + m + 1) :=
  ⟨n + m, Nat.lt_succ_self (n + m)⟩

/-- Compositional binary extension `addTopBinary`: combines two `WATA`s `A` and `B` on disjoint
stratum ranges `[0, A.maxRank]` and `[A.maxRank + 1, A.maxRank + 1 + B.maxRank]` and adds one new
top initial state at rank `A.maxRank + 1 + B.maxRank + 1` with polarity `topAcc`. State count is
exactly `A.numStates + B.numStates + 1`. -/
def WATA.addTopBinary (A B : WATA AP) (topAcc : Bool)
    (topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + B.numStates + 1))))
    (htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates + B.numStates
      | .box _ => True
      | .diamond _ => True) : WATA AP where
  numStates := A.numStates + B.numStates + 1
  init := topStateBin A.numStates B.numStates
  accepting := fun q =>
    if h1 : q.val < A.numStates then A.accepting ⟨q.val, h1⟩
    else if h2 : q.val < A.numStates + B.numStates then
      B.accepting ⟨q.val - A.numStates, by omega⟩
    else topAcc
  delta := fun q σ =>
    if h1 : q.val < A.numStates then
      (A.delta ⟨q.val, h1⟩ σ).map (Move.map liftBinLeft)
    else if h2 : q.val < A.numStates + B.numStates then
      (B.delta ⟨q.val - A.numStates, by omega⟩ σ).map (Move.map liftBinRight)
    else
      topDelta σ
  rank := fun q =>
    if h1 : q.val < A.numStates then A.rank ⟨q.val, h1⟩
    else if h2 : q.val < A.numStates + B.numStates then
      A.maxRank + 1 + B.rank ⟨q.val - A.numStates, by omega⟩
    else A.maxRank + 1 + B.maxRank + 1
  stratumAcc := fun r =>
    if r ≤ A.maxRank then A.stratumAcc r
    else if r ≤ A.maxRank + 1 + B.maxRank then B.stratumAcc (r - (A.maxRank + 1))
    else topAcc
  accepting_eq := fun q => by
    by_cases h1 : q.val < A.numStates
    · have hr := A.rank_le_maxRank ⟨q.val, h1⟩
      simp [h1, hr, A.accepting_eq]
    · by_cases h2 : q.val < A.numStates + B.numStates
      · have hr := B.rank_le_maxRank ⟨q.val - A.numStates, by omega⟩
        have hnot1 : ¬ (A.maxRank + 1 + B.rank ⟨q.val - A.numStates, by omega⟩ ≤ A.maxRank) := by
          omega
        have hle2 : A.maxRank + 1 + B.rank ⟨q.val - A.numStates, by omega⟩ ≤
            A.maxRank + 1 + B.maxRank := by omega
        have hsub : A.maxRank + 1 + B.rank ⟨q.val - A.numStates, by omega⟩ - (A.maxRank + 1) =
            B.rank ⟨q.val - A.numStates, by omega⟩ := by omega
        simp [h1, h2, hnot1, hle2, hsub, B.accepting_eq]
      · have hnot1 : ¬ (A.maxRank + 1 + B.maxRank + 1 ≤ A.maxRank) := by omega
        have hnot2 : ¬ (A.maxRank + 1 + B.maxRank + 1 ≤ A.maxRank + 1 + B.maxRank) := by omega
        simp [h1, h2, hnot1, hnot2]
  weak := fun q σ => by
    by_cases h1 : q.val < A.numStates
    · simp only [h1, ↓reduceDIte]
      rw [PosBool.allVars_map]
      refine PosBool.allVars_mono (fun m hm => ?_) (A.weak ⟨q.val, h1⟩ σ)
      cases m with
      | here q' => simpa [Move.map, liftBinLeft, q'.isLt] using hm
      | box q' => simpa [Move.map, liftBinLeft, q'.isLt] using hm
      | diamond q' => simpa [Move.map, liftBinLeft, q'.isLt] using hm
    · by_cases h2 : q.val < A.numStates + B.numStates
      · simp only [h1, h2, ↓reduceDIte]
        rw [PosBool.allVars_map]
        refine PosBool.allVars_mono (fun m hm => ?_)
          (B.weak ⟨q.val - A.numStates, by omega⟩ σ)
        cases m with
        | here q' =>
          have hnot : ¬ (A.numStates + q'.val < A.numStates) := by omega
          have hlt : A.numStates + q'.val < A.numStates + B.numStates := by omega
          have hsub : A.numStates + q'.val - A.numStates = q'.val := by omega
          simp only [Move.map, liftBinRight, hnot, hlt, ↓reduceDIte, Function.comp_apply]
          have hfin : (⟨A.numStates + q'.val - A.numStates, by omega⟩ : Fin B.numStates) = q' :=
            Fin.ext hsub
          rw [hfin]; omega
        | box q' =>
          have hnot : ¬ (A.numStates + q'.val < A.numStates) := by omega
          have hlt : A.numStates + q'.val < A.numStates + B.numStates := by omega
          have hsub : A.numStates + q'.val - A.numStates = q'.val := by omega
          simp only [Move.map, liftBinRight, hnot, hlt, ↓reduceDIte, Function.comp_apply]
          have hfin : (⟨A.numStates + q'.val - A.numStates, by omega⟩ : Fin B.numStates) = q' :=
            Fin.ext hsub
          rw [hfin]; omega
        | diamond q' =>
          have hnot : ¬ (A.numStates + q'.val < A.numStates) := by omega
          have hlt : A.numStates + q'.val < A.numStates + B.numStates := by omega
          have hsub : A.numStates + q'.val - A.numStates = q'.val := by omega
          simp only [Move.map, liftBinRight, hnot, hlt, ↓reduceDIte, Function.comp_apply]
          have hfin : (⟨A.numStates + q'.val - A.numStates, by omega⟩ : Fin B.numStates) = q' :=
            Fin.ext hsub
          rw [hfin]; omega
      · simp only [h1, h2, ↓reduceDIte]
        refine PosBool.allVars_mono (fun m hm => ?_) (htop σ)
        cases m with
        | here q' =>
          by_cases hq1 : q'.val < A.numStates
          · simp only [hq1, ↓reduceDIte]
            have := A.rank_le_maxRank ⟨q'.val, hq1⟩; omega
          · simp only [hq1, hm, ↓reduceDIte]
            have := B.rank_le_maxRank ⟨q'.val - A.numStates, by omega⟩; omega
        | box q' =>
          by_cases hq1 : q'.val < A.numStates
          · simp only [hq1, ↓reduceDIte]
            have := A.rank_le_maxRank ⟨q'.val, hq1⟩; omega
          · by_cases hq2 : q'.val < A.numStates + B.numStates
            · simp only [hq1, hq2, ↓reduceDIte]
              have := B.rank_le_maxRank ⟨q'.val - A.numStates, by omega⟩; omega
            · simp [hq1, hq2]
        | diamond q' =>
          by_cases hq1 : q'.val < A.numStates
          · simp only [hq1, ↓reduceDIte]
            have := A.rank_le_maxRank ⟨q'.val, hq1⟩; omega
          · by_cases hq2 : q'.val < A.numStates + B.numStates
            · simp only [hq1, hq2, ↓reduceDIte]
              have := B.rank_le_maxRank ⟨q'.val - A.numStates, by omega⟩; omega
            · simp [hq1, hq2]

/-- `addTopBinary` preserves `IsVeryWeak`. -/
theorem WATA.isVeryWeak_addTopBinary {A B : WATA AP} (hA : A.IsVeryWeak) (hB : B.IsVeryWeak)
    {topAcc : Bool}
    {topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + B.numStates + 1)))}
    {htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates + B.numStates
      | .box _ => True
      | .diamond _ => True} :
    (A.addTopBinary B topAcc topDelta htop).IsVeryWeak := by
  intro q₁ q₂ heq
  simp only [WATA.addTopBinary] at heq
  by_cases h1a : q₁.val < A.numStates <;> by_cases h2a : q₂.val < A.numStates
  · simp only [h1a, h2a, ↓reduceDIte] at heq
    have hfin := congrArg Fin.val (hA heq)
    exact Fin.ext hfin
  · by_cases h2b : q₂.val < A.numStates + B.numStates
    · simp only [h1a, h2a, h2b, ↓reduceDIte] at heq
      have := A.rank_le_maxRank ⟨q₁.val, h1a⟩; omega
    · simp only [h1a, h2a, h2b, ↓reduceDIte] at heq
      have := A.rank_le_maxRank ⟨q₁.val, h1a⟩; omega
  · by_cases h1b : q₁.val < A.numStates + B.numStates
    · simp only [h1a, h1b, h2a, ↓reduceDIte] at heq
      have := A.rank_le_maxRank ⟨q₂.val, h2a⟩; omega
    · simp only [h1a, h1b, h2a, ↓reduceDIte] at heq
      have := A.rank_le_maxRank ⟨q₂.val, h2a⟩; omega
  · by_cases h1b : q₁.val < A.numStates + B.numStates <;>
      by_cases h2b : q₂.val < A.numStates + B.numStates
    · simp only [h1a, h1b, h2a, h2b, ↓reduceDIte] at heq
      have hBeq : B.rank ⟨q₁.val - A.numStates, by omega⟩ =
          B.rank ⟨q₂.val - A.numStates, by omega⟩ := by omega
      have hfin : q₁.val - A.numStates = q₂.val - A.numStates := congrArg Fin.val (hB hBeq)
      exact Fin.ext (by omega)
    · simp only [h1a, h1b, h2a, h2b, ↓reduceDIte] at heq
      have := B.rank_le_maxRank ⟨q₁.val - A.numStates, by omega⟩; omega
    · simp only [h1a, h1b, h2a, h2b, ↓reduceDIte] at heq
      have := B.rank_le_maxRank ⟨q₂.val - A.numStates, by omega⟩; omega
    · have h1lt : q₁.val < A.numStates + B.numStates + 1 := q₁.isLt
      have h2lt : q₂.val < A.numStates + B.numStates + 1 := q₂.isLt
      exact Fin.ext (by omega)

/-- General embedding lemma: any map `f : Fin A.numStates → Fin B.numStates` preserving
transitions and stratum polarities preserves and reflects `WATAAcceptsFrom`. -/
theorem wata_embed_acceptsFrom {A B : WATA AP} (K : KripkeStruct AP)
    (f : Fin A.numStates → Fin B.numStates) (hf_inj : Function.Injective f)
    (hdelta : ∀ q σ, B.delta (f q) σ = (A.delta q σ).map (Move.map f))
    (hacc : ∀ q, B.accepting (f q) = A.accepting q) :
    ∀ q s, B.AcceptsFrom K (f q) s ↔ A.AcceptsFrom K q s := by
  intro q s
  rw [B.acceptsFrom_iff_ataAcceptsFrom, A.acceptsFrom_iff_ataAcceptsFrom]
  let liftV (v : Fin A.numStates × Fin K.numStates) : Fin B.numStates × Fin K.numStates :=
    (f v.1, v.2)
  have hlift_inj : Function.Injective liftV := by
    intro v₁ v₂ h
    have h1 : f v₁.1 = f v₂.1 := congrArg (fun p : Fin B.numStates × Fin K.numStates => p.1) h
    have h2 : v₁.2 = v₂.2 := congrArg (fun p : Fin B.numStates × Fin K.numStates => p.2) h
    exact Prod.ext (hf_inj h1) h2
  constructor
  · rintro ⟨σB, hvalB, hwinB⟩
    let σA : Strategy A.toATA K := fun h v' => σB (h.map liftV) (liftV v')
    have hr_lift : ∀ h v, Reachable σA (q, s) h v → Reachable σB (f q, s) (h.map liftV) (liftV v) := by
      intro h v hr
      induction hr with
      | start => exact Reachable.start
      | @step h' u u' _ hu ih => exact Reachable.step ih hu
    refine ⟨σA, ?_, ?_⟩
    · intro h v hr
      have ⟨hsatB, hlegB⟩ := hvalB (h.map liftV) (liftV v) (hr_lift h v hr)
      rw [hdelta v.1 (K.label v.2)] at hsatB
      refine ⟨?_, ?_⟩
      · unfold StepSat at hsatB ⊢
        rw [PosBool.sat_map] at hsatB
        refine PosBool.sat_mono (fun m hm => ?_) hsatB
        cases m with
        | here q' => exact hm
        | box q' => exact hm
        | diamond q' => exact hm
      · intro v' hv'
        have hleg := hlegB (liftV v') hv'
        unfold LegalATAStep at hleg ⊢
        rw [hdelta v.1 (K.label v.2), PosBool.vars_map] at hleg
        rcases hleg with ⟨hs', hm⟩ | ⟨hs', hm | hm⟩
        · obtain ⟨m, hmA, hmeq⟩ := List.mem_map.mp hm
          cases m with
          | here q' =>
            simp only [Move.map, Move.here.injEq] at hmeq
            exact Or.inl ⟨hs', hf_inj hmeq ▸ hmA⟩
          | box _ => simp [Move.map] at hmeq
          | diamond _ => simp [Move.map] at hmeq
        · obtain ⟨m, hmA, hmeq⟩ := List.mem_map.mp hm
          cases m with
          | box q' =>
            simp only [Move.map, Move.box.injEq] at hmeq
            exact Or.inr ⟨hs', Or.inl (hf_inj hmeq ▸ hmA)⟩
          | here _ => simp [Move.map] at hmeq
          | diamond _ => simp [Move.map] at hmeq
        · obtain ⟨m, hmA, hmeq⟩ := List.mem_map.mp hm
          cases m with
          | diamond q' =>
            simp only [Move.map, Move.diamond.injEq] at hmeq
            exact Or.inr ⟨hs', Or.inr (hf_inj hmeq ▸ hmA)⟩
          | here _ => simp [Move.map] at hmeq
          | box _ => simp [Move.map] at hmeq
    · intro π hπ
      let πB : Nat → Fin B.numStates × Fin K.numStates := fun i => liftV (π i)
      have hpref : ∀ i, playPrefix πB i = (playPrefix π i).map liftV := by
        intro i
        induction i with
        | zero => rfl
        | succ k ih => simp [playPrefix, πB, ih]
      have hπB : ConsistentWith σB (f q, s) πB := by
        refine ⟨congrArg liftV hπ.1, fun i => ?_⟩
        rw [hpref i]
        exact hπ.2 i
      intro k
      obtain ⟨i, hi, hiacc⟩ := hwinB πB hπB k
      exact ⟨i, hi, by simpa [πB, liftV, hacc] using hiacc⟩
  · rintro ⟨σA, hvalA, hwinA⟩
    let σB : Strategy B.toATA K := fun hB vB' =>
      ∃ hA vA', hB = hA.map liftV ∧ vB' = liftV vA' ∧ σA hA vA'
    have hr_down : ∀ hB vB, Reachable σB (f q, s) hB vB →
        ∃ hA vA, hB = hA.map liftV ∧ vB = liftV vA ∧ Reachable σA (q, s) hA vA := by
      intro hB vB hr
      induction hr with
      | start => exact ⟨[], (q, s), rfl, rfl, Reachable.start⟩
      | @step hB' uB uB' _ hu ih =>
        obtain ⟨hA', uA, rfl, rfl, hrA⟩ := ih
        obtain ⟨hA'', uA', hmeq, rfl, hstep⟩ := hu
        have hcons : (uA :: hA').map liftV = hA''.map liftV := by
          simpa [List.map_cons] using hmeq
        have heq_l : uA :: hA' = hA'' := List.map_injective_iff.mpr hlift_inj hcons
        subst heq_l
        exact ⟨uA :: hA', uA', rfl, rfl, Reachable.step hrA hstep⟩
    refine ⟨σB, ?_, ?_⟩
    · intro hB vB hrB
      obtain ⟨hA, vA, rfl, rfl, hrA⟩ := hr_down hB vB hrB
      have ⟨hsatA, hlegA⟩ := hvalA hA vA hrA
      rw [hdelta vA.1 (K.label vA.2)]
      refine ⟨?_, ?_⟩
      · unfold StepSat
        rw [PosBool.sat_map]
        refine PosBool.sat_mono (fun m hm => ?_) hsatA
        cases m with
        | here q' => exact ⟨vA :: hA, (q', vA.2), rfl, rfl, hm⟩
        | box q' => exact fun s' hs' => ⟨vA :: hA, (q', s'), rfl, rfl, hm s' hs'⟩
        | diamond q' =>
          obtain ⟨s', hs', hS⟩ := hm
          exact ⟨s', hs', ⟨vA :: hA, (q', s'), rfl, rfl, hS⟩⟩
      · rintro vB' ⟨hA', vA', hmeq, rfl, hstep⟩
        have hcons : (vA :: hA).map liftV = hA'.map liftV := by
          simpa [List.map_cons] using hmeq
        have heq_l : vA :: hA = hA' :=
          List.map_injective_iff.mpr hlift_inj hcons
        subst heq_l
        have hleg := hlegA vA' hstep
        unfold LegalATAStep at hleg ⊢
        rw [hdelta vA.1 (K.label vA.2), PosBool.vars_map]
        rcases hleg with ⟨hs', hm⟩ | ⟨hs', hm | hm⟩
        · exact Or.inl ⟨hs', List.mem_map.mpr ⟨Move.here vA'.1, hm, rfl⟩⟩
        · exact Or.inr ⟨hs', Or.inl (List.mem_map.mpr ⟨Move.box vA'.1, hm, rfl⟩)⟩
        · exact Or.inr ⟨hs', Or.inr (List.mem_map.mpr ⟨Move.diamond vA'.1, hm, rfl⟩)⟩
    · intro πB hπB
      have hpre : ∀ i, ∃ vA, πB i = liftV vA := by
        intro i
        cases i with
        | zero => exact ⟨(q, s), hπB.1⟩
        | succ k =>
          obtain ⟨_, vA', _, hv, _⟩ := hπB.2 k
          exact ⟨vA', hv⟩
      classical
      let πA : Nat → Fin A.numStates × Fin K.numStates := fun i => Classical.choose (hpre i)
      have hπA_eq : ∀ i, πB i = liftV (πA i) := fun i => Classical.choose_spec (hpre i)
      have hpref : ∀ i, playPrefix πB i = (playPrefix πA i).map liftV := by
        intro i
        induction i with
        | zero => simp [playPrefix, hπA_eq 0]
        | succ k ih => simp [playPrefix, hπA_eq (k + 1), ih]
      have hπA : ConsistentWith σA (q, s) πA := by
        refine ⟨hlift_inj (by rw [← hπA_eq 0, hπB.1]), fun i => ?_⟩
        obtain ⟨hA', vA', hmeq, hv', hstep⟩ := hπB.2 i
        rw [hpref i] at hmeq
        have hl : playPrefix πA i = hA' := List.map_injective_iff.mpr hlift_inj hmeq
        have hv : πA (i + 1) = vA' := hlift_inj (by rw [← hπA_eq (i + 1), hv'])
        rw [hl, hv]
        exact hstep
      intro k
      obtain ⟨i, hi, hiacc⟩ := hwinA πA hπA k
      exact ⟨i, hi, by rw [hπA_eq i]; simpa [liftV, hacc] using hiacc⟩

/-- Left sub-automaton preservation for `addTopUnary` in terms of `AcceptsFrom`. -/
theorem WATA.addTopUnary_acceptsFrom_left (A : WATA AP) (K : KripkeStruct AP) {topAcc : Bool}
    {topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + 1)))}
    {htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates
      | .box _ => True
      | .diamond _ => True}
    (q : Fin A.numStates) (s : Fin K.numStates) :
    (A.addTopUnary topAcc topDelta htop).AcceptsFrom K (liftLeft1 q) s ↔ A.AcceptsFrom K q s :=
  wata_embed_acceptsFrom (B := A.addTopUnary topAcc topDelta htop) K liftLeft1
    (fun a b h => Fin.ext (congrArg (fun x : Fin (A.numStates + 1) => x.val) h))
    (fun q' σ => by simp [WATA.addTopUnary, liftLeft1, q'.isLt])
    (fun q' => by simp [WATA.addTopUnary, liftLeft1, q'.isLt])
    q s

/-- Left sub-automaton preservation for `addTopBinary` in terms of `AcceptsFrom`. -/
theorem WATA.addTopBinary_acceptsFrom_left (A B : WATA AP) (K : KripkeStruct AP) {topAcc : Bool}
    {topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + B.numStates + 1)))}
    {htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates + B.numStates
      | .box _ => True
      | .diamond _ => True}
    (q : Fin A.numStates) (s : Fin K.numStates) :
    (A.addTopBinary B topAcc topDelta htop).AcceptsFrom K (liftBinLeft q) s ↔
      A.AcceptsFrom K q s :=
  wata_embed_acceptsFrom (B := A.addTopBinary B topAcc topDelta htop) K
    (liftBinLeft (m := B.numStates))
    (fun a b h => Fin.ext (congrArg (fun x : Fin (A.numStates + B.numStates + 1) => x.val) h))
    (fun q' σ => by simp [WATA.addTopBinary, liftBinLeft, q'.isLt])
    (fun q' => by simp [WATA.addTopBinary, liftBinLeft, q'.isLt])
    q s

/-- Right sub-automaton preservation for `addTopBinary` in terms of `AcceptsFrom`. -/
theorem WATA.addTopBinary_acceptsFrom_right (A B : WATA AP) (K : KripkeStruct AP) {topAcc : Bool}
    {topDelta : (AP → Bool) → PosBool (Move (Fin (A.numStates + B.numStates + 1)))}
    {htop : ∀ σ, (topDelta σ).AllVars fun m =>
      match m with
      | .here q' => q'.val < A.numStates + B.numStates
      | .box _ => True
      | .diamond _ => True}
    (q : Fin B.numStates) (s : Fin K.numStates) :
    (A.addTopBinary B topAcc topDelta htop).AcceptsFrom K (liftBinRight q) s ↔
      B.AcceptsFrom K q s :=
  wata_embed_acceptsFrom (B := A.addTopBinary B topAcc topDelta htop) K
    (liftBinRight (n := A.numStates))
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [liftBinRight] at this; omega))
    (fun q' σ => by
      have h1 : ¬ (A.numStates + q'.val < A.numStates) := by omega
      have h2 : A.numStates + q'.val < A.numStates + B.numStates := by omega
      have hfin : (⟨A.numStates + q'.val - A.numStates, by omega⟩ : Fin B.numStates) = q' :=
        Fin.ext (Nat.add_sub_cancel_left A.numStates q'.val)
      simp only [WATA.addTopBinary, liftBinRight, h1, h2, ↓reduceDIte]
      rw [hfin])
    (fun q' => by
      have h1 : ¬ (A.numStates + q'.val < A.numStates) := by omega
      have h2 : A.numStates + q'.val < A.numStates + B.numStates := by omega
      have hfin : (⟨A.numStates + q'.val - A.numStates, by omega⟩ : Fin B.numStates) = q' :=
        Fin.ext (Nat.add_sub_cancel_left A.numStates q'.val)
      simp only [WATA.addTopBinary, liftBinRight, h1, h2, ↓reduceDIte]
      rw [hfin])
    q s

/-- Exact one-step unfolding of `WATA.AcceptsFrom` via `StepSat` (fixed-point equation). -/
theorem WATA.acceptsFrom_iff_stepSat (A : WATA AP) (K : KripkeStruct AP)
    (q : Fin A.numStates) (s : Fin K.numStates) :
    A.AcceptsFrom K q s ↔
      StepSat K s (fun p => A.AcceptsFrom K p.1 p.2) (A.delta q (K.label s)) := by
  have h1 := solveUpTo_iff_wataAcceptsFrom A K (A.rank q) (q, s) (Nat.le_refl _)
  dsimp only at h1
  rw [← h1, solveUpTo_fixpoint A K (A.rank q) rfl, evalStep_eq_true_iff_stepSat]
  apply PosBool.sat_congr
  intro m hm
  have hw := (PosBool.allVars_iff_mem_vars _ _).mp (A.weak q (K.label s)) m hm
  cases m with
  | here q' =>
    have hq' := solveUpTo_iff_wataAcceptsFrom A K (A.rank q) (q', s) (Nat.le_of_lt hw)
    simpa using hq'
  | box q' =>
    refine forall_congr' fun s' => imp_congr_right fun _ => ?_
    have hq' := solveUpTo_iff_wataAcceptsFrom A K (A.rank q) (q', s') hw
    simpa using hq'
  | diamond q' =>
    refine exists_congr fun s' => and_congr_right fun _ => ?_
    have hq' := solveUpTo_iff_wataAcceptsFrom A K (A.rank q) (q', s') hw
    simpa using hq'

/-- **Least-fixpoint induction principle for singleton rejecting strata.**
If `q₀` is the unique state of rank `r₀ := A.rank q₀` and `A.stratumAcc r₀ = false`, then
`A.AcceptsFrom K q₀` is contained in every predicate `X : Fin K.numStates → Prop` closed under
one step of `A.delta q₀`. -/
theorem WATA.singleton_lfp_induction (A : WATA AP) (K : KripkeStruct AP) (q₀ : Fin A.numStates)
    (huniq : ∀ q : Fin A.numStates, A.rank q = A.rank q₀ → q = q₀)
    (hrej : A.stratumAcc (A.rank q₀) = false)
    (X : Fin K.numStates → Prop)
    (hclosed : ∀ s,
      StepSat K s (fun p => if p.1 = q₀ then X p.2 else A.AcceptsFrom K p.1 p.2)
        (A.delta q₀ (K.label s)) → X s) :
    ∀ s, A.AcceptsFrom K q₀ s → X s := by
  have hiter : ∀ (prev : Fin A.numStates × Fin K.numStates → Bool),
      (∀ q s, A.rank q < A.rank q₀ → (prev (q, s) = true ↔ A.AcceptsFrom K q s)) →
      ∀ k s, stratumIter A K (A.rank q₀) prev false k (q₀, s) = true → X s := by
    intro prev hprev k
    induction k with
    | zero => intro s h0; simp [stratumIter] at h0
    | succ k ih =>
      intro s hk
      simp only [stratumIter, stratumStep, Nat.lt_irrefl, ↓reduceIte] at hk
      apply hclosed s
      have hsat := (evalStep_eq_true_iff_stepSat K s _ _).mp hk
      have hsat' := stepSat_restrict_vars K s _ _ hsat
      refine stepSat_mono (fun p ⟨hp_iter, hp_leg⟩ => ?_) hsat'
      have hle : A.rank p.1 ≤ A.rank q₀ := A.rank_le_of_legalStep K hp_leg
      by_cases heq : p.1 = q₀
      · subst heq
        simp only [↓reduceIte]
        exact ih p.2 hp_iter
      · simp only [heq, ↓reduceIte]
        have hlt : A.rank p.1 < A.rank q₀ :=
          Nat.lt_of_le_of_ne hle (fun hr => heq (huniq p.1 hr))
        rw [stratumIter_lt A K (A.rank q₀) prev false k hlt] at hp_iter
        exact (hprev p.1 p.2 hlt).mp hp_iter
  intro s hacc
  have hsol := (solveUpTo_iff_wataAcceptsFrom A K (A.rank q₀) (q₀, s) (Nat.le_refl _)).mpr hacc
  cases hr : A.rank q₀ with
  | zero =>
    have hacc0 : A.stratumAcc 0 = false := by rw [← hr]; exact hrej
    rw [hr] at hsol
    refine hiter (fun _ => false) (fun q _ hlt => absurd hlt (by omega))
      (stratumCard A 0 * K.numStates) s ?_
    simpa [hr, solveUpTo, hacc0] using hsol
  | succ r =>
    have haccr : A.stratumAcc (r + 1) = false := by rw [← hr]; exact hrej
    rw [hr] at hsol
    refine hiter (solveUpTo A K r)
      (fun q s' hlt => by
        have hqr : A.rank q ≤ r := by omega
        exact solveUpTo_iff_wataAcceptsFrom A K r (q, s') hqr)
      (stratumCard A (r + 1) * K.numStates) s ?_
    simpa [hr, solveUpTo, haccr] using hsol

/-- **Greatest-fixpoint coinduction principle for singleton accepting strata.**
If `q₀` is the unique state of rank `r₀ := A.rank q₀` and `A.stratumAcc r₀ = true`, then every
predicate `X : Fin K.numStates → Prop` preserved by one step of `A.delta q₀` is contained in
`A.AcceptsFrom K q₀`. -/
theorem WATA.singleton_gfp_coinduction (A : WATA AP) (K : KripkeStruct AP) (q₀ : Fin A.numStates)
    (huniq : ∀ q : Fin A.numStates, A.rank q = A.rank q₀ → q = q₀)
    (hacc_r : A.stratumAcc (A.rank q₀) = true)
    (X : Fin K.numStates → Prop)
    (hpost : ∀ s, X s →
      StepSat K s (fun p => if p.1 = q₀ then X p.2 else A.AcceptsFrom K p.1 p.2)
        (A.delta q₀ (K.label s))) :
    ∀ s, X s → A.AcceptsFrom K q₀ s := by
  have hiter : ∀ (prev : Fin A.numStates × Fin K.numStates → Bool),
      (∀ q s, A.rank q < A.rank q₀ → (prev (q, s) = true ↔ A.AcceptsFrom K q s)) →
      ∀ k s, X s → stratumIter A K (A.rank q₀) prev true k (q₀, s) = true := by
    intro prev hprev k
    induction k with
    | zero => intro s _; simp [stratumIter]
    | succ k ih =>
      intro s hXs
      simp only [stratumIter, stratumStep, Nat.lt_irrefl, ↓reduceIte]
      apply (evalStep_eq_true_iff_stepSat K s _ _).mpr
      have hsat := stepSat_restrict_vars K s _ _ (hpost s hXs)
      refine stepSat_mono (fun p ⟨hp_cond, hp_leg⟩ => ?_) hsat
      have hle : A.rank p.1 ≤ A.rank q₀ := A.rank_le_of_legalStep K hp_leg
      by_cases heq : p.1 = q₀
      · subst heq
        simp only [↓reduceIte] at hp_cond
        exact ih p.2 hp_cond
      · simp only [heq, ↓reduceIte] at hp_cond
        have hlt : A.rank p.1 < A.rank q₀ :=
          Nat.lt_of_le_of_ne hle (fun hr => heq (huniq p.1 hr))
        rw [stratumIter_lt A K (A.rank q₀) prev true k hlt]
        exact (hprev p.1 p.2 hlt).mpr hp_cond
  intro s hXs
  apply (solveUpTo_iff_wataAcceptsFrom A K (A.rank q₀) (q₀, s) (Nat.le_refl _)).mp
  cases hr : A.rank q₀ with
  | zero =>
    have hacc0 : A.stratumAcc 0 = true := by rw [← hr]; exact hacc_r
    have hres := hiter (fun _ => false) (fun q _ hlt => absurd hlt (by omega))
      (stratumCard A 0 * K.numStates) s hXs
    simpa [hr, solveUpTo, hacc0] using hres
  | succ r =>
    have haccr : A.stratumAcc (r + 1) = true := by rw [← hr]; exact hacc_r
    have hres := hiter (solveUpTo A K r)
      (fun q s' hlt => by
        have hqr : A.rank q ≤ r := by omega
        exact solveUpTo_iff_wataAcceptsFrom A K r (q, s') hqr)
      (stratumCard A (r + 1) * K.numStates) s hXs
    simpa [hr, solveUpTo, haccr] using hres

end StratumFixpoint

end PNP.KVW00AltTreeAutomataCore
