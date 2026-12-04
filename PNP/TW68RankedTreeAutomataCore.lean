/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn

/-!
# Ranked trees and finite tree automata (Thatcher–Wright 1968)

This module sets up the objects of J. W. Thatcher and J. B. Wright, *"Generalized finite automata
theory with an application to a decision problem of second-order logic"* (*Mathematical Systems
Theory* 2(1):57–81, 1968, `doi:10.1007/bf01691346`): finite automata that read finite ranked
trees (terms over a finite signature) instead of finite words.

## Contents

1. **Ranked alphabets and trees.** A `RankedAlphabet` is a finite set of symbols with an arity
   function. A `RankedTree S` is a term over `S`: a symbol `f` together with exactly
   `S.arity f` subtrees. We define `height` (a leaf has height `0`), `size` (number of nodes),
   and the leaf yield `frontier`.
2. **One-hole contexts.** A `TreeContext S` is a tree with one distinguished hole; `plug` fills
   the hole, `comp` composes contexts and `iter` iterates one. The exact formulas
   `height_plug` and `size_plug` describe how plugging changes height and size.
3. **Bottom-up automata.** A deterministic automaton `DTA S Q` assigns a state to every tree
   by structural recursion (`DTA.eval`). A nondeterministic automaton `NDTA S Q` assigns a
   *set* of states (`NDTA.Reaches`, executable as `NDTA.runStates`).
4. **Subset construction.** `ndtaToDTA` determinizes an `NDTA` on the state space `Finset Q`
   of exactly `2 ^ |Q|` states, and `ndtaToDTA_accepts` shows it accepts the same trees.
5. **Boolean closure.** `complementDTA` and the product automaton `productDTA` (specialised to
   `interDTA`, `unionDTA`, `diffDTA`, `symmDiffDTA`) show that recognizable tree languages are
   closed under all Boolean operations. `unionNDTA` is the disjoint-sum union of two `NDTA`s.
6. **Top-down versus bottom-up.** A deterministic *top-down* automaton `TopDownDTA` sends a state
   from each node to each of its children. Every top-down language is bottom-up recognizable
   (`TopDownDTA.toNDTA`), but the two-tree language `{f(a, b), f(b, a)}` is bottom-up
   recognizable and not top-down recognizable (`topDown_strict_subset_bottomUp`).

## Conventions

A tree language is a predicate `RankedTree S → Prop`. `IsRecognizable L` says that some `DTA`
with a finite state type accepts exactly `L`. State types live in `Type`, and automata carry
`Bool`-valued acceptance and transition tables so that all constructions are executable.
-/

namespace PNP.TW68RankedTreeAutomataCore

/-! ## Ranked alphabets and trees -/

/-- A ranked alphabet: a finite type of symbols with decidable equality, each with an arity. -/
structure RankedAlphabet where
  -- The symbols.
  Sym : Type
  -- The number of children each symbol takes.
  arity : Sym → ℕ
  -- There are finitely many symbols.
  [fintypeSym : Fintype Sym]
  -- Symbols can be compared.
  [decEqSym : DecidableEq Sym]

attribute [instance] RankedAlphabet.fintypeSym RankedAlphabet.decEqSym

/-- A finite ranked tree over `S`: a symbol `f` with exactly `S.arity f` subtrees. -/
inductive RankedTree (S : RankedAlphabet) : Type
  | node (f : S.Sym) (children : Fin (S.arity f) → RankedTree S) : RankedTree S

namespace RankedTree

variable {S : RankedAlphabet}

/-- The root symbol of a tree. -/
def root : RankedTree S → S.Sym
  | node f _ => f

/-- Height of a tree: a leaf has height `0`, and a node is one higher than its highest child. -/
def height : RankedTree S → ℕ
  | node _ cs => Finset.univ.sup fun i => (cs i).height + 1

/-- Number of nodes of a tree. -/
def size : RankedTree S → ℕ
  | node _ cs => (∑ i, (cs i).size) + 1

/-- Leaf yield of a tree: the arity-`0` symbols read from left to right. -/
def frontier : RankedTree S → List S.Sym
  | node f cs => if S.arity f = 0 then [f] else (List.ofFn fun i => (cs i).frontier).flatten

/-- Unfolding equation for `height`. -/
theorem height_node (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) :
    (node f cs).height = Finset.univ.sup fun i => (cs i).height + 1 := rfl

/-- Unfolding equation for `size`. -/
theorem size_node (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) :
    (node f cs).size = (∑ i, (cs i).size) + 1 := rfl

/-- Every tree has at least one node. -/
theorem size_pos (t : RankedTree S) : 0 < t.size := by
  cases t with
  | node f cs => rw [size_node]; omega

/-- A child is strictly lower than its parent. -/
theorem height_child_lt (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) (i : Fin (S.arity f)) :
    (cs i).height < (node f cs).height := by
  have h := Finset.le_sup (f := fun i => (cs i).height + 1) (Finset.mem_univ i)
  rw [height_node]
  exact Nat.lt_of_succ_le h

/-- A node has height at most `n` iff every child has height below `n`. -/
theorem height_node_le_iff (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) (n : ℕ) :
    (node f cs).height ≤ n ↔ ∀ i, (cs i).height + 1 ≤ n := by
  rw [height_node, Finset.sup_le_iff]
  simp

/-- A node has height below `n + 1` iff every child has height below `n`. -/
theorem height_node_lt_succ_iff (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) (n : ℕ) :
    (node f cs).height < n + 1 ↔ ∀ i, (cs i).height < n := by
  rw [Nat.lt_succ_iff, height_node_le_iff]
  exact forall_congr' fun i => Nat.succ_le_iff

/-- A tree of positive height has a child exactly one level lower. -/
theorem exists_child_height (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S)
    (h : 0 < (node f cs).height) : ∃ i, (cs i).height + 1 = (node f cs).height := by
  by_contra hne
  have hle : (node f cs).height ≤ (node f cs).height - 1 := by
    rw [height_node_le_iff]
    intro i
    have h1 := height_child_lt f cs i
    have h2 : (cs i).height + 1 ≠ (node f cs).height := fun hi => hne ⟨i, hi⟩
    omega
  omega

/-- A child is strictly smaller than its parent. -/
theorem size_child_lt (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) (i : Fin (S.arity f)) :
    (cs i).size < (node f cs).size := by
  rw [size_node]
  have h := Finset.single_le_sum (f := fun i => (cs i).size) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  exact Nat.lt_succ_of_le h

/-- The height of a tree is strictly below its size. -/
theorem height_lt_size (t : RankedTree S) : t.height < t.size := by
  induction t with
  | node f cs ih =>
      have hle : (node f cs).height ≤ (node f cs).size - 1 := by
        rw [height_node_le_iff]
        intro i
        have h1 := ih i
        have h2 := size_child_lt f cs i
        omega
      have hpos := size_pos (node f cs)
      omega

end RankedTree

/-! ## One-hole contexts -/

/-- A one-hole context over `S`: either the bare hole, or a node whose `i`-th child is again a
context while the remaining children are the trees `siblings j` for `j ≠ i`. (The entry
`siblings i` is ignored.) -/
inductive TreeContext (S : RankedAlphabet) : Type
  | hole : TreeContext S
  | node (f : S.Sym) (i : Fin (S.arity f)) (siblings : Fin (S.arity f) → RankedTree S)
      (inner : TreeContext S) : TreeContext S

namespace TreeContext

variable {S : RankedAlphabet}

/-- Fills the hole of a context with a tree. -/
def plug : TreeContext S → RankedTree S → RankedTree S
  | hole, t => t
  | node f i cs c, t => RankedTree.node f (Function.update cs i (c.plug t))

/-- Composition of contexts: the hole of `C` is filled with the context `D`. -/
def comp : TreeContext S → TreeContext S → TreeContext S
  | hole, D => D
  | node f i cs c, D => node f i cs (c.comp D)

/-- The `k`-fold composition of a context with itself. -/
def iter (C : TreeContext S) : ℕ → TreeContext S
  | 0 => hole
  | k + 1 => C.comp (C.iter k)

/-- Depth of the hole: the number of nodes strictly above it. A context is non-trivial exactly
when its height is at least `1`. -/
def height : TreeContext S → ℕ
  | hole => 0
  | node _ _ _ c => c.height + 1

/-- Height contributed by the part of the context that is off the path to the hole. -/
def sideHeight : TreeContext S → ℕ
  | hole => 0
  | node _ i cs c => max (c.sideHeight + 1) ((Finset.univ.erase i).sup fun j => (cs j).height + 1)

/-- Number of nodes of the context, not counting the hole. -/
def extraSize : TreeContext S → ℕ
  | hole => 0
  | node _ i cs c => c.extraSize + 1 + ∑ j ∈ Finset.univ.erase i, (cs j).size

/-- Plugging into the bare hole is the identity. -/
@[simp] theorem plug_hole (t : RankedTree S) : (hole : TreeContext S).plug t = t := rfl

/-- Unfolding equation for `plug` at a node. -/
theorem plug_node (f : S.Sym) (i : Fin (S.arity f)) (cs : Fin (S.arity f) → RankedTree S)
    (c : TreeContext S) (t : RankedTree S) :
    (node f i cs c).plug t = RankedTree.node f (Function.update cs i (c.plug t)) := rfl

/-- Plugging into a composite context plugs into the inner context first. -/
theorem plug_comp (C D : TreeContext S) (t : RankedTree S) :
    (C.comp D).plug t = C.plug (D.plug t) := by
  induction C with
  | hole => rfl
  | node f i cs c ih => simp only [comp, plug, ih]

/-- Plugging into the `0`-fold iterate is the identity. -/
@[simp] theorem plug_iter_zero (C : TreeContext S) (t : RankedTree S) :
    (C.iter 0).plug t = t := rfl

/-- Plugging into the `(k + 1)`-fold iterate adds one more copy of the context on top. -/
theorem plug_iter_succ (C : TreeContext S) (k : ℕ) (t : RankedTree S) :
    (C.iter (k + 1)).plug t = C.plug ((C.iter k).plug t) := plug_comp C (C.iter k) t

/-- The hole depth of a composite context is the sum of the two hole depths. -/
theorem height_comp (C D : TreeContext S) : (C.comp D).height = C.height + D.height := by
  induction C with
  | hole => simp [comp, height]
  | node f i cs c ih => simp only [comp, height, ih]; omega

/-- A context of height `0` is the bare hole. -/
theorem eq_hole_of_height_eq_zero (C : TreeContext S) (h : C.height = 0) : C = hole := by
  cases C with
  | hole => rfl
  | node f i cs c => simp [height] at h

/-- Height of a node one of whose children has been replaced. -/
theorem height_node_update (f : S.Sym) (i : Fin (S.arity f))
    (cs : Fin (S.arity f) → RankedTree S) (x : RankedTree S) :
    (RankedTree.node f (Function.update cs i x)).height =
      max (x.height + 1) ((Finset.univ.erase i).sup fun j => (cs j).height + 1) := by
  rw [RankedTree.height_node, ← Finset.insert_erase (Finset.mem_univ i), Finset.sup_insert]
  simp only [Function.update_self]
  congr 1
  refine Finset.sup_congr (by simp) fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Size of a node one of whose children has been replaced. -/
theorem size_node_update (f : S.Sym) (i : Fin (S.arity f))
    (cs : Fin (S.arity f) → RankedTree S) (x : RankedTree S) :
    (RankedTree.node f (Function.update cs i x)).size =
      x.size + 1 + ∑ j ∈ Finset.univ.erase i, (cs j).size := by
  rw [RankedTree.size_node, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update cs i x j).size =
      ∑ j ∈ Finset.univ.erase i, (cs j).size :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  omega

/-- **Exact height of a plugged context.** The height of `C.plug x` is the larger of the
off-path height of `C` and the hole depth plus the height of `x`. -/
theorem height_plug (C : TreeContext S) (x : RankedTree S) :
    (C.plug x).height = max C.sideHeight (C.height + x.height) := by
  induction C with
  | hole => simp [sideHeight, height]
  | node f i cs c ih =>
      rw [plug_node, height_node_update, ih]
      simp only [sideHeight, height]
      omega

/-- **Exact size of a plugged context.** -/
theorem size_plug (C : TreeContext S) (x : RankedTree S) :
    (C.plug x).size = C.extraSize + x.size := by
  induction C with
  | hole => simp [extraSize]
  | node f i cs c ih =>
      rw [plug_node, size_node_update, ih]
      simp only [extraSize]
      omega

/-- A context has at least as many nodes as its hole is deep. -/
theorem height_le_extraSize (C : TreeContext S) : C.height ≤ C.extraSize := by
  induction C with
  | hole => simp [height]
  | node f i cs c ih => simp only [height, extraSize]; omega

/-- A subtree is no higher than the whole tree. -/
theorem height_le_height_plug (C : TreeContext S) (x : RankedTree S) :
    x.height ≤ (C.plug x).height := by
  rw [height_plug]; omega

/-- Plugging into a non-trivial context strictly increases the size. -/
theorem size_lt_size_plug (C : TreeContext S) (x : RankedTree S) (h : 1 ≤ C.height) :
    x.size < (C.plug x).size := by
  have := height_le_extraSize C
  rw [size_plug]; omega

/-- Hole depth of an iterated context. -/
theorem height_iter (C : TreeContext S) (k : ℕ) : (C.iter k).height = k * C.height := by
  induction k with
  | zero => simp [iter, height]
  | succ k ih => rw [iter, height_comp, ih, Nat.succ_mul, Nat.add_comm]

/-- Number of nodes of a composite context. -/
theorem extraSize_comp (C D : TreeContext S) :
    (C.comp D).extraSize = C.extraSize + D.extraSize := by
  induction C with
  | hole => simp [comp, extraSize]
  | node f i cs c ih => simp only [comp, extraSize, ih]; omega

/-- Number of nodes of an iterated context. -/
theorem extraSize_iter (C : TreeContext S) (k : ℕ) : (C.iter k).extraSize = k * C.extraSize := by
  induction k with
  | zero => simp [iter, extraSize]
  | succ k ih => rw [iter, extraSize_comp, ih, Nat.succ_mul, Nat.add_comm]

end TreeContext

/-! ## Deterministic bottom-up tree automata -/

/-- A deterministic bottom-up tree automaton over `S` with states `Q`: one transition function
per symbol, combining the states of the children, and a set of accepting states. -/
structure DTA (S : RankedAlphabet) (Q : Type) where
  -- State of a node labelled `f` whose children carry the given states.
  step : (f : S.Sym) → (Fin (S.arity f) → Q) → Q
  -- Accepting states.
  accept : Q → Bool

namespace DTA

variable {S : RankedAlphabet} {Q : Type}

/-- The state a deterministic automaton assigns to a tree. -/
def eval (A : DTA S Q) : RankedTree S → Q
  | RankedTree.node f cs => A.step f fun i => A.eval (cs i)

/-- A tree is accepted when its state is accepting. -/
def accepts (A : DTA S Q) (t : RankedTree S) : Prop := A.accept (A.eval t) = true

instance (A : DTA S Q) (t : RankedTree S) : Decidable (A.accepts t) :=
  inferInstanceAs (Decidable (_ = true))

/-- Unfolding equation for `eval`. -/
theorem eval_node (A : DTA S Q) (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) :
    A.eval (RankedTree.node f cs) = A.step f fun i => A.eval (cs i) := rfl

/-- The state transformation induced by a context: the state at the root of `C.plug t` as a
function of the state of `t`. -/
def evalCtx (A : DTA S Q) : TreeContext S → Q → Q
  | TreeContext.hole, q => q
  | TreeContext.node f i cs c, q =>
      A.step f (Function.update (fun j => A.eval (cs j)) i (A.evalCtx c q))

/-- **Compositionality.** The state of `C.plug t` depends on `t` only through its state. -/
theorem eval_plug (A : DTA S Q) (C : TreeContext S) (t : RankedTree S) :
    A.eval (C.plug t) = A.evalCtx C (A.eval t) := by
  induction C with
  | hole => rfl
  | node f i cs c ih =>
      rw [TreeContext.plug_node, eval_node, evalCtx, ← ih]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]

/-- Trees with the same state are interchangeable in every context. -/
theorem eval_plug_congr (A : DTA S Q) (C : TreeContext S) {t u : RankedTree S}
    (h : A.eval t = A.eval u) : A.eval (C.plug t) = A.eval (C.plug u) := by
  rw [eval_plug, eval_plug, h]

/-- The state transformation of a composite context is the composite transformation. -/
theorem evalCtx_comp (A : DTA S Q) (C D : TreeContext S) (q : Q) :
    A.evalCtx (C.comp D) q = A.evalCtx C (A.evalCtx D q) := by
  induction C with
  | hole => rfl
  | node f i cs c ih => simp only [TreeContext.comp, evalCtx, ih]

/-- A context that fixes a state fixes it under every iterate. -/
theorem evalCtx_iter_of_fixed (A : DTA S Q) (C : TreeContext S) {q : Q}
    (h : A.evalCtx C q = q) (k : ℕ) : A.evalCtx (C.iter k) q = q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TreeContext.iter, evalCtx_comp, ih, h]

end DTA

/-- A tree language is *recognizable* when some deterministic bottom-up automaton with finitely
many states accepts exactly its members. -/
def IsRecognizable {S : RankedAlphabet} (L : RankedTree S → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DTA S Q), ∀ t, A.accepts t ↔ L t

/-! ## Nondeterministic bottom-up tree automata -/

/-- A nondeterministic bottom-up tree automaton: for each symbol a transition *relation*
between the states of the children and the state of the node. -/
structure NDTA (S : RankedAlphabet) (Q : Type) where
  -- Whether a node labelled `f` whose children carry the given states may carry state `q`.
  step : (f : S.Sym) → (Fin (S.arity f) → Q) → Q → Bool
  -- Accepting states.
  accept : Q → Bool

namespace NDTA

variable {S : RankedAlphabet} {Q : Type}

/-- `A.Reaches t q`: some run of `A` on `t` labels the root with `q`. -/
def Reaches (A : NDTA S Q) : RankedTree S → Q → Prop
  | RankedTree.node f cs, q =>
      ∃ qs : Fin (S.arity f) → Q, (∀ i, A.Reaches (cs i) (qs i)) ∧ A.step f qs q = true

/-- A tree is accepted when some run labels its root with an accepting state. -/
def accepts (A : NDTA S Q) (t : RankedTree S) : Prop := ∃ q, A.Reaches t q ∧ A.accept q = true

/-- Unfolding equation for `Reaches`. -/
theorem reaches_node (A : NDTA S Q) (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S) (q : Q) :
    A.Reaches (RankedTree.node f cs) q ↔
      ∃ qs : Fin (S.arity f) → Q, (∀ i, A.Reaches (cs i) (qs i)) ∧ A.step f qs q = true :=
  Iff.rfl

variable [Fintype Q] [DecidableEq Q]

/-- The finite set of states some run can assign to the root of a tree, computed bottom-up. -/
def runStates (A : NDTA S Q) : RankedTree S → Finset Q
  | RankedTree.node f cs =>
      Finset.univ.filter fun q =>
        ∃ qs : Fin (S.arity f) → Q, (∀ i, qs i ∈ A.runStates (cs i)) ∧ A.step f qs q = true

/-- `runStates` computes exactly the reachable root states. -/
theorem mem_runStates (A : NDTA S Q) (t : RankedTree S) (q : Q) :
    q ∈ A.runStates t ↔ A.Reaches t q := by
  induction t generalizing q with
  | node f cs ih =>
      simp only [runStates, Finset.mem_filter, Finset.mem_univ, true_and, reaches_node]
      exact exists_congr fun qs => and_congr (forall_congr' fun i => ih i (qs i)) Iff.rfl

/-- Acceptance in terms of the executable `runStates`. -/
theorem accepts_iff_runStates (A : NDTA S Q) (t : RankedTree S) :
    A.accepts t ↔ ∃ q ∈ A.runStates t, A.accept q = true := by
  unfold accepts
  exact exists_congr fun q => by rw [mem_runStates]

instance (A : NDTA S Q) (t : RankedTree S) : Decidable (A.accepts t) :=
  decidable_of_iff _ (accepts_iff_runStates A t).symm

end NDTA

/-- A tree language is *nondeterministically recognizable* when some `NDTA` with finitely many
states accepts exactly its members. -/
def IsNDRecognizable {S : RankedAlphabet} (L : RankedTree S → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : NDTA S Q), ∀ t, A.accepts t ↔ L t

/-! ## Determinization: the subset construction -/

section Subset

variable {S : RankedAlphabet} {Q : Type}

/-- Every deterministic automaton is a nondeterministic one with a functional transition
relation. -/
def DTA.toNDTA [DecidableEq Q] (A : DTA S Q) : NDTA S Q where
  step f qs q := decide (A.step f qs = q)
  accept := A.accept

/-- The runs of `A.toNDTA` reach exactly the state `A.eval t`. -/
theorem DTA.toNDTA_reaches [DecidableEq Q] (A : DTA S Q) (t : RankedTree S) (q : Q) :
    A.toNDTA.Reaches t q ↔ A.eval t = q := by
  induction t generalizing q with
  | node f cs ih =>
      rw [NDTA.reaches_node, DTA.eval_node]
      constructor
      · rintro ⟨qs, hqs, hstep⟩
        have hfun : (fun i => A.eval (cs i)) = qs := funext fun i => (ih i (qs i)).mp (hqs i)
        rw [hfun]
        simpa [DTA.toNDTA] using hstep
      · intro h
        exact ⟨fun i => A.eval (cs i), fun i => (ih i _).mpr rfl, by simpa [DTA.toNDTA] using h⟩

/-- `A.toNDTA` accepts the same trees as `A`. -/
theorem DTA.toNDTA_accepts [DecidableEq Q] (A : DTA S Q) (t : RankedTree S) :
    A.toNDTA.accepts t ↔ A.accepts t := by
  unfold NDTA.accepts DTA.accepts
  constructor
  · rintro ⟨q, hq, hacc⟩
    rw [(A.toNDTA_reaches t q).mp hq]
    exact hacc
  · intro h
    exact ⟨A.eval t, (A.toNDTA_reaches t _).mpr rfl, h⟩

variable [Fintype Q] [DecidableEq Q]

/-- **Subset construction.** The deterministic automaton on `Finset Q` whose state on a tree is
the set of states reachable by the nondeterministic automaton. -/
def ndtaToDTA (A : NDTA S Q) : DTA S (Finset Q) where
  step f Ps :=
    Finset.univ.filter fun q =>
      ∃ qs : Fin (S.arity f) → Q, (∀ i, qs i ∈ Ps i) ∧ A.step f qs q = true
  accept P := decide (∃ q ∈ P, A.accept q = true)

/-- The subset automaton computes `runStates`. -/
theorem ndtaToDTA_eval (A : NDTA S Q) (t : RankedTree S) :
    (ndtaToDTA A).eval t = A.runStates t := by
  induction t with
  | node f cs ih =>
      have h : (fun i => (ndtaToDTA A).eval (cs i)) = fun i => A.runStates (cs i) := funext ih
      rw [DTA.eval_node, h]
      rfl

/-- **`DTA = NDTA`.** The subset automaton accepts exactly the trees the nondeterministic
automaton accepts. -/
theorem ndtaToDTA_accepts (A : NDTA S Q) (t : RankedTree S) :
    (ndtaToDTA A).accepts t ↔ A.accepts t := by
  rw [NDTA.accepts_iff_runStates, DTA.accepts, ndtaToDTA_eval]
  simp [ndtaToDTA]

/-- The subset automaton has exactly `2 ^ |Q|` states. -/
theorem ndtaToDTA_card (Q : Type) [Fintype Q] :
    Fintype.card (Finset Q) = 2 ^ Fintype.card Q := Fintype.card_finset

/-- Deterministic and nondeterministic bottom-up automata recognize the same languages. -/
theorem isNDRecognizable_iff_isRecognizable (L : RankedTree S → Prop) :
    IsNDRecognizable L ↔ IsRecognizable L := by
  constructor
  · rintro ⟨Q, _, _, A, hA⟩
    exact ⟨Finset Q, inferInstance, inferInstance, ndtaToDTA A,
      fun t => (ndtaToDTA_accepts A t).trans (hA t)⟩
  · rintro ⟨Q, _, _, A, hA⟩
    exact ⟨Q, inferInstance, inferInstance, A.toNDTA, fun t => (A.toNDTA_accepts t).trans (hA t)⟩

end Subset

/-! ## Boolean closure -/

section Boolean

variable {S : RankedAlphabet} {Q Q₁ Q₂ : Type}

/-- The complement automaton: same transitions, accepting states flipped. -/
def complementDTA (A : DTA S Q) : DTA S Q where
  step := A.step
  accept q := !A.accept q

/-- The complement automaton computes the same states. -/
theorem complementDTA_eval (A : DTA S Q) (t : RankedTree S) :
    (complementDTA A).eval t = A.eval t := by
  induction t with
  | node f cs ih =>
      have h : (fun i => (complementDTA A).eval (cs i)) = fun i => A.eval (cs i) := funext ih
      rw [DTA.eval_node, h]
      rfl

/-- The complement automaton accepts exactly the rejected trees. -/
theorem complementDTA_accepts (A : DTA S Q) (t : RankedTree S) :
    (complementDTA A).accepts t ↔ ¬ A.accepts t := by
  unfold DTA.accepts
  rw [complementDTA_eval]
  simp [complementDTA]

/-- The product automaton, accepting according to a Boolean combination `op` of the two
component verdicts. -/
def productDTA (op : Bool → Bool → Bool) (A : DTA S Q₁) (B : DTA S Q₂) : DTA S (Q₁ × Q₂) where
  step f qs := (A.step f fun i => (qs i).1, B.step f fun i => (qs i).2)
  accept q := op (A.accept q.1) (B.accept q.2)

/-- The product automaton runs both components in parallel. -/
theorem productDTA_eval (op : Bool → Bool → Bool) (A : DTA S Q₁) (B : DTA S Q₂)
    (t : RankedTree S) : (productDTA op A B).eval t = (A.eval t, B.eval t) := by
  induction t with
  | node f cs ih =>
      have h : (fun i => (productDTA op A B).eval (cs i)) = fun i => (A.eval (cs i), B.eval (cs i)) :=
        funext ih
      rw [DTA.eval_node, h]
      rfl

/-- Acceptance of the product automaton is the Boolean combination of the two acceptances. -/
theorem productDTA_accepts (op : Bool → Bool → Bool) (A : DTA S Q₁) (B : DTA S Q₂)
    (t : RankedTree S) :
    (productDTA op A B).accepts t ↔ op (A.accept (A.eval t)) (B.accept (B.eval t)) = true := by
  unfold DTA.accepts
  rw [productDTA_eval]
  rfl

/-- The product automaton has `|Q₁| · |Q₂|` states. -/
theorem productDTA_card (Q₁ Q₂ : Type) [Fintype Q₁] [Fintype Q₂] :
    Fintype.card (Q₁ × Q₂) = Fintype.card Q₁ * Fintype.card Q₂ := Fintype.card_prod Q₁ Q₂

/-- Intersection automaton. -/
def interDTA (A : DTA S Q₁) (B : DTA S Q₂) : DTA S (Q₁ × Q₂) := productDTA (· && ·) A B

/-- Union automaton. -/
def unionDTA (A : DTA S Q₁) (B : DTA S Q₂) : DTA S (Q₁ × Q₂) := productDTA (· || ·) A B

/-- Difference automaton, accepting the trees of `A` that are not trees of `B`. -/
def diffDTA (A : DTA S Q₁) (B : DTA S Q₂) : DTA S (Q₁ × Q₂) := productDTA (fun a b => a && !b) A B

/-- Symmetric-difference automaton, accepting the trees on which `A` and `B` disagree. -/
def symmDiffDTA (A : DTA S Q₁) (B : DTA S Q₂) : DTA S (Q₁ × Q₂) := productDTA xor A B

/-- `interDTA` recognizes the intersection. -/
theorem interDTA_accepts (A : DTA S Q₁) (B : DTA S Q₂) (t : RankedTree S) :
    (interDTA A B).accepts t ↔ A.accepts t ∧ B.accepts t := by
  unfold interDTA
  rw [productDTA_accepts]
  simp [DTA.accepts]

/-- `unionDTA` recognizes the union. -/
theorem unionDTA_accepts (A : DTA S Q₁) (B : DTA S Q₂) (t : RankedTree S) :
    (unionDTA A B).accepts t ↔ A.accepts t ∨ B.accepts t := by
  unfold unionDTA
  rw [productDTA_accepts]
  simp [DTA.accepts]

/-- `diffDTA` recognizes the difference. -/
theorem diffDTA_accepts (A : DTA S Q₁) (B : DTA S Q₂) (t : RankedTree S) :
    (diffDTA A B).accepts t ↔ A.accepts t ∧ ¬ B.accepts t := by
  unfold diffDTA
  rw [productDTA_accepts]
  simp [DTA.accepts]

/-- `symmDiffDTA` recognizes the symmetric difference. -/
theorem symmDiffDTA_accepts (A : DTA S Q₁) (B : DTA S Q₂) (t : RankedTree S) :
    (symmDiffDTA A B).accepts t ↔ ¬ (A.accepts t ↔ B.accepts t) := by
  unfold symmDiffDTA
  rw [productDTA_accepts]
  unfold DTA.accepts
  cases A.accept (A.eval t) <;> cases B.accept (B.eval t) <;> simp

/-- Recognizable tree languages are closed under complement. -/
theorem IsRecognizable.compl {L : RankedTree S → Prop} (h : IsRecognizable L) :
    IsRecognizable fun t => ¬ L t := by
  obtain ⟨Q, _, _, A, hA⟩ := h
  exact ⟨Q, inferInstance, inferInstance, complementDTA A,
    fun t => (complementDTA_accepts A t).trans (not_congr (hA t))⟩

/-- Recognizable tree languages are closed under intersection. -/
theorem IsRecognizable.inter {L₁ L₂ : RankedTree S → Prop} (h₁ : IsRecognizable L₁)
    (h₂ : IsRecognizable L₂) : IsRecognizable fun t => L₁ t ∧ L₂ t := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁
  obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, inferInstance, interDTA A B,
    fun t => (interDTA_accepts A B t).trans (and_congr (hA t) (hB t))⟩

/-- Recognizable tree languages are closed under union. -/
theorem IsRecognizable.union {L₁ L₂ : RankedTree S → Prop} (h₁ : IsRecognizable L₁)
    (h₂ : IsRecognizable L₂) : IsRecognizable fun t => L₁ t ∨ L₂ t := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁
  obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, inferInstance, unionDTA A B,
    fun t => (unionDTA_accepts A B t).trans (or_congr (hA t) (hB t))⟩

/-- Recognizable tree languages are closed under difference. -/
theorem IsRecognizable.diff {L₁ L₂ : RankedTree S → Prop} (h₁ : IsRecognizable L₁)
    (h₂ : IsRecognizable L₂) : IsRecognizable fun t => L₁ t ∧ ¬ L₂ t := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁
  obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, inferInstance, diffDTA A B,
    fun t => (diffDTA_accepts A B t).trans (and_congr (hA t) (not_congr (hB t)))⟩

/-- Recognizable tree languages are closed under symmetric difference. -/
theorem IsRecognizable.symmDiff {L₁ L₂ : RankedTree S → Prop} (h₁ : IsRecognizable L₁)
    (h₂ : IsRecognizable L₂) : IsRecognizable fun t => ¬ (L₁ t ↔ L₂ t) := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁
  obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, inferInstance, symmDiffDTA A B,
    fun t => (symmDiffDTA_accepts A B t).trans (not_congr (iff_congr (hA t) (hB t)))⟩

/-- Disjoint-sum union of two nondeterministic automata: a run stays entirely inside one of the
two components. -/
def unionNDTA (A : NDTA S Q₁) (B : NDTA S Q₂) : NDTA S (Q₁ ⊕ Q₂) where
  step f qs q :=
    match q with
    | Sum.inl q =>
        if h : ∀ i, (qs i).isLeft = true then A.step f (fun i => (qs i).getLeft (h i)) q
        else false
    | Sum.inr q =>
        if h : ∀ i, (qs i).isRight = true then B.step f (fun i => (qs i).getRight (h i)) q
        else false
  accept q := Sum.elim A.accept B.accept q

/-- Left states of the union are reached exactly by runs of the left component. -/
theorem unionNDTA_reaches_inl (A : NDTA S Q₁) (B : NDTA S Q₂) (t : RankedTree S) (q : Q₁) :
    (unionNDTA A B).Reaches t (Sum.inl q) ↔ A.Reaches t q := by
  induction t generalizing q with
  | node f cs ih =>
      rw [NDTA.reaches_node, NDTA.reaches_node]
      constructor
      · rintro ⟨qs, hqs, hstep⟩
        simp only [unionNDTA] at hstep
        split_ifs at hstep with h
        refine ⟨fun i => (qs i).getLeft (h i), fun i => (ih i _).mp ?_, hstep⟩
        rw [Sum.inl_getLeft]
        exact hqs i
      · rintro ⟨qs, hqs, hstep⟩
        refine ⟨fun i => Sum.inl (qs i), fun i => (ih i _).mpr (hqs i), ?_⟩
        simpa [unionNDTA] using hstep

/-- Right states of the union are reached exactly by runs of the right component. -/
theorem unionNDTA_reaches_inr (A : NDTA S Q₁) (B : NDTA S Q₂) (t : RankedTree S) (q : Q₂) :
    (unionNDTA A B).Reaches t (Sum.inr q) ↔ B.Reaches t q := by
  induction t generalizing q with
  | node f cs ih =>
      rw [NDTA.reaches_node, NDTA.reaches_node]
      constructor
      · rintro ⟨qs, hqs, hstep⟩
        simp only [unionNDTA] at hstep
        split_ifs at hstep with h
        refine ⟨fun i => (qs i).getRight (h i), fun i => (ih i _).mp ?_, hstep⟩
        rw [Sum.inr_getRight]
        exact hqs i
      · rintro ⟨qs, hqs, hstep⟩
        refine ⟨fun i => Sum.inr (qs i), fun i => (ih i _).mpr (hqs i), ?_⟩
        simpa [unionNDTA] using hstep

/-- `unionNDTA` recognizes the union. -/
theorem unionNDTA_accepts (A : NDTA S Q₁) (B : NDTA S Q₂) (t : RankedTree S) :
    (unionNDTA A B).accepts t ↔ A.accepts t ∨ B.accepts t := by
  unfold NDTA.accepts
  constructor
  · rintro ⟨q | q, hq, hacc⟩
    · exact Or.inl ⟨q, (unionNDTA_reaches_inl A B t q).mp hq, hacc⟩
    · exact Or.inr ⟨q, (unionNDTA_reaches_inr A B t q).mp hq, hacc⟩
  · rintro (⟨q, hq, hacc⟩ | ⟨q, hq, hacc⟩)
    · exact ⟨Sum.inl q, (unionNDTA_reaches_inl A B t q).mpr hq, hacc⟩
    · exact ⟨Sum.inr q, (unionNDTA_reaches_inr A B t q).mpr hq, hacc⟩

end Boolean

/-! ## Deterministic top-down automata -/

/-- A deterministic top-down tree automaton: it starts in `init` at the root, and a node
labelled `f` read in state `q` sends the state `step f q i` to its `i`-th child, provided the
pair `(f, q)` is `allowed`. A tree is accepted when every node is read in an allowed state. -/
structure TopDownDTA (S : RankedAlphabet) (Q : Type) where
  -- State in which the root is read.
  init : Q
  -- State sent to the `i`-th child of a node labelled `f` that is read in state `q`.
  step : (f : S.Sym) → Q → Fin (S.arity f) → Q
  -- Whether a node labelled `f` may be read in state `q`.
  allowed : S.Sym → Q → Bool

namespace TopDownDTA

variable {S : RankedAlphabet} {Q : Type}

/-- `M.acceptsFrom t q`: the top-down run started in state `q` at the root of `t` succeeds. -/
def acceptsFrom (M : TopDownDTA S Q) : RankedTree S → Q → Prop
  | RankedTree.node f cs, q => M.allowed f q = true ∧ ∀ i, M.acceptsFrom (cs i) (M.step f q i)

/-- A tree is accepted when the run started in the initial state succeeds. -/
def accepts (M : TopDownDTA S Q) (t : RankedTree S) : Prop := M.acceptsFrom t M.init

/-- Unfolding equation for `acceptsFrom`. -/
theorem acceptsFrom_node (M : TopDownDTA S Q) (f : S.Sym) (cs : Fin (S.arity f) → RankedTree S)
    (q : Q) :
    M.acceptsFrom (RankedTree.node f cs) q ↔
      M.allowed f q = true ∧ ∀ i, M.acceptsFrom (cs i) (M.step f q i) := Iff.rfl

/-- Reading a top-down automaton bottom-up: the node state determines the child states. -/
def toNDTA [DecidableEq Q] (M : TopDownDTA S Q) : NDTA S Q where
  step f qs q := M.allowed f q && decide (∀ i, qs i = M.step f q i)
  accept q := decide (q = M.init)

/-- The bottom-up reading reaches `q` at the root exactly when the top-down run from `q`
succeeds. -/
theorem toNDTA_reaches [DecidableEq Q] (M : TopDownDTA S Q) (t : RankedTree S) (q : Q) :
    M.toNDTA.Reaches t q ↔ M.acceptsFrom t q := by
  induction t generalizing q with
  | node f cs ih =>
      rw [NDTA.reaches_node, acceptsFrom_node]
      constructor
      · rintro ⟨qs, hqs, hstep⟩
        simp only [toNDTA, Bool.and_eq_true, decide_eq_true_eq] at hstep
        refine ⟨hstep.1, fun i => (ih i _).mp ?_⟩
        rw [← hstep.2 i]
        exact hqs i
      · rintro ⟨hal, hch⟩
        exact ⟨fun i => M.step f q i, fun i => (ih i _).mpr (hch i), by simp [toNDTA, hal]⟩

/-- The bottom-up reading accepts the same trees. -/
theorem toNDTA_accepts [DecidableEq Q] (M : TopDownDTA S Q) (t : RankedTree S) :
    M.toNDTA.accepts t ↔ M.accepts t := by
  unfold NDTA.accepts accepts
  constructor
  · rintro ⟨q, hq, hacc⟩
    have hq0 : q = M.init := by simpa [toNDTA] using hacc
    rw [← hq0]
    exact (M.toNDTA_reaches t q).mp hq
  · intro h
    exact ⟨M.init, (M.toNDTA_reaches t _).mpr h, by simp [toNDTA]⟩

end TopDownDTA

/-- A tree language is *top-down recognizable* when some deterministic top-down automaton with
finitely many states accepts exactly its members. -/
def IsTopDownRecognizable {S : RankedAlphabet} (L : RankedTree S → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : TopDownDTA S Q), ∀ t, M.accepts t ↔ L t

/-- Every top-down recognizable language is bottom-up recognizable. -/
theorem IsTopDownRecognizable.isRecognizable {S : RankedAlphabet} {L : RankedTree S → Prop}
    (h : IsTopDownRecognizable L) : IsRecognizable L := by
  obtain ⟨Q, _, _, M, hM⟩ := h
  exact (isNDRecognizable_iff_isRecognizable L).mp
    ⟨Q, inferInstance, inferInstance, M.toNDTA, fun t => (M.toNDTA_accepts t).trans (hM t)⟩

/-! ## The separating language `{f(a, b), f(b, a)}` -/

/-- The three symbols of the separating alphabet: two constants `a`, `b` and a binary `f`. -/
inductive ABFSym
  | a
  | b
  | f
  deriving DecidableEq

instance : Fintype ABFSym where
  elems := {ABFSym.a, ABFSym.b, ABFSym.f}
  complete x := by cases x <;> simp

/-- The ranked alphabet `{a/0, b/0, f/2}`. -/
@[reducible] def abfSigma : RankedAlphabet where
  Sym := ABFSym
  arity
    | ABFSym.a => 0
    | ABFSym.b => 0
    | ABFSym.f => 2

/-- The one-node tree `a`. -/
def leafA : RankedTree abfSigma := RankedTree.node ABFSym.a Fin.elim0

/-- The one-node tree `b`. -/
def leafB : RankedTree abfSigma := RankedTree.node ABFSym.b Fin.elim0

/-- The tree `f(l, r)`. -/
def nodeF (l r : RankedTree abfSigma) : RankedTree abfSigma := RankedTree.node ABFSym.f ![l, r]

/-- The two-tree language `{f(a, b), f(b, a)}`. -/
def abLang (t : RankedTree abfSigma) : Prop := t = nodeF leafA leafB ∨ t = nodeF leafB leafA

/-- Every tree over `{a, b, f}` is `a`, `b`, or `f(l, r)`. -/
theorem abf_cases (t : RankedTree abfSigma) :
    t = leafA ∨ t = leafB ∨ ∃ l r, t = nodeF l r := by
  rcases t with ⟨g, cs⟩
  cases g
  · left
    unfold leafA
    congr 1
    funext i
    exact i.elim0
  · right; left
    unfold leafB
    congr 1
    funext i
    exact i.elim0
  · right; right
    refine ⟨cs (0 : Fin 2), cs (1 : Fin 2), ?_⟩
    unfold nodeF
    congr 1
    funext i
    revert i
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

/-- `f(l, r)` determines `l` and `r`. -/
theorem nodeF_injective {l r l' r' : RankedTree abfSigma} (h : nodeF l r = nodeF l' r') :
    l = l' ∧ r = r' := by
  unfold nodeF at h
  injection h with _ h2
  exact ⟨congrFun h2 (0 : Fin 2), congrFun h2 (1 : Fin 2)⟩

/-- States of the bottom-up automaton for `{f(a, b), f(b, a)}`: "the tree is `a`", "the tree is
`b`", "the tree is in the language", and a sink. -/
inductive ABState
  | qa
  | qb
  | ok
  | dead
  deriving DecidableEq

instance : Fintype ABState where
  elems := {ABState.qa, ABState.qb, ABState.ok, ABState.dead}
  complete x := by cases x <;> simp

/-- The four-state bottom-up automaton recognizing `{f(a, b), f(b, a)}`. -/
def abDTA : DTA abfSigma ABState where
  step
    | ABFSym.a, _ => ABState.qa
    | ABFSym.b, _ => ABState.qb
    | ABFSym.f, qs =>
        let ps : Fin 2 → ABState := qs
        if (ps 0 = ABState.qa ∧ ps 1 = ABState.qb) ∨ (ps 0 = ABState.qb ∧ ps 1 = ABState.qa)
        then ABState.ok else ABState.dead
  accept q := decide (q = ABState.ok)

/-- `abDTA` sends `a` to `qa`. -/
theorem abDTA_eval_leafA : abDTA.eval leafA = ABState.qa := rfl

/-- `abDTA` sends `b` to `qb`. -/
theorem abDTA_eval_leafB : abDTA.eval leafB = ABState.qb := rfl

/-- `abDTA` on `f(l, r)`. -/
theorem abDTA_eval_nodeF (l r : RankedTree abfSigma) :
    abDTA.eval (nodeF l r) =
      if (abDTA.eval l = ABState.qa ∧ abDTA.eval r = ABState.qb) ∨
          (abDTA.eval l = ABState.qb ∧ abDTA.eval r = ABState.qa)
      then ABState.ok else ABState.dead := rfl

/-- `abDTA` reaches `qa` exactly on the tree `a`. -/
theorem abDTA_eval_eq_qa (t : RankedTree abfSigma) : abDTA.eval t = ABState.qa ↔ t = leafA := by
  rcases abf_cases t with rfl | rfl | ⟨l, r, rfl⟩
  · simp [abDTA_eval_leafA]
  · rw [abDTA_eval_leafB]
    constructor
    · intro h; cases h
    · intro h; have := congrArg RankedTree.root h; cases this
  · rw [abDTA_eval_nodeF]
    constructor
    · intro h; split_ifs at h
    · intro h; have := congrArg RankedTree.root h; cases this

/-- `abDTA` reaches `qb` exactly on the tree `b`. -/
theorem abDTA_eval_eq_qb (t : RankedTree abfSigma) : abDTA.eval t = ABState.qb ↔ t = leafB := by
  rcases abf_cases t with rfl | rfl | ⟨l, r, rfl⟩
  · rw [abDTA_eval_leafA]
    constructor
    · intro h; cases h
    · intro h; have := congrArg RankedTree.root h; cases this
  · simp [abDTA_eval_leafB]
  · rw [abDTA_eval_nodeF]
    constructor
    · intro h; split_ifs at h
    · intro h; have := congrArg RankedTree.root h; cases this

/-- **`abDTA` recognizes `{f(a, b), f(b, a)}`.** -/
theorem abDTA_accepts_iff (t : RankedTree abfSigma) : abDTA.accepts t ↔ abLang t := by
  unfold DTA.accepts abLang
  rcases abf_cases t with rfl | rfl | ⟨l, r, rfl⟩
  · rw [abDTA_eval_leafA]
    constructor
    · intro h; cases h
    · rintro (h | h) <;> · have := congrArg RankedTree.root h; cases this
  · rw [abDTA_eval_leafB]
    constructor
    · intro h; cases h
    · rintro (h | h) <;> · have := congrArg RankedTree.root h; cases this
  · rw [abDTA_eval_nodeF]
    constructor
    · intro h
      split_ifs at h with hc
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          rw [(abDTA_eval_eq_qa l).mp h1, (abDTA_eval_eq_qb r).mp h2]
        · right
          rw [(abDTA_eval_eq_qb l).mp h1, (abDTA_eval_eq_qa r).mp h2]
      · cases h
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := nodeF_injective h
        rfl
      · obtain ⟨rfl, rfl⟩ := nodeF_injective h
        rfl

/-- `{f(a, b), f(b, a)}` is bottom-up recognizable. -/
theorem abLang_isRecognizable : IsRecognizable abLang :=
  ⟨ABState, inferInstance, inferInstance, abDTA, abDTA_accepts_iff⟩

/-- A top-down run on `f(l, r)` reads the root and then both children independently. -/
theorem TopDownDTA.accepts_nodeF {Q : Type} (M : TopDownDTA abfSigma Q)
    (l r : RankedTree abfSigma) :
    M.accepts (nodeF l r) ↔
      M.allowed ABFSym.f M.init = true ∧
        M.acceptsFrom l (M.step ABFSym.f M.init (0 : Fin 2)) ∧
        M.acceptsFrom r (M.step ABFSym.f M.init (1 : Fin 2)) := by
  unfold TopDownDTA.accepts nodeF
  rw [TopDownDTA.acceptsFrom_node]
  exact and_congr Iff.rfl Fin.forall_fin_two

/-- **No deterministic top-down automaton recognizes `{f(a, b), f(b, a)}`**, whatever its state
type: accepting `f(a, b)` and `f(b, a)` forces accepting `f(a, a)`, because the states sent to
the two children cannot depend on each other. -/
theorem abLang_not_topDown {Q : Type} (M : TopDownDTA abfSigma Q) :
    ¬ ∀ t, M.accepts t ↔ abLang t := by
  intro h
  have h1 := (M.accepts_nodeF leafA leafB).mp ((h _).mpr (Or.inl rfl))
  have h2 := (M.accepts_nodeF leafB leafA).mp ((h _).mpr (Or.inr rfl))
  have h3 : M.accepts (nodeF leafA leafA) := (M.accepts_nodeF leafA leafA).mpr ⟨h1.1, h1.2.1, h2.2.2⟩
  have h4 : abDTA.accepts (nodeF leafA leafA) := (abDTA_accepts_iff _).mpr ((h _).mp h3)
  exact absurd h4 (by decide)

/-- **Strict separation `TopDownDTA ⊊ BottomUpDTA = NDTA`.** Every top-down recognizable
language is bottom-up recognizable, deterministic and nondeterministic bottom-up automata
coincide, and `{f(a, b), f(b, a)}` is bottom-up but not top-down recognizable. -/
theorem topDown_strict_subset_bottomUp :
    (∀ (S : RankedAlphabet) (L : RankedTree S → Prop),
      IsTopDownRecognizable L → IsRecognizable L) ∧
    (∀ (S : RankedAlphabet) (L : RankedTree S → Prop), IsNDRecognizable L ↔ IsRecognizable L) ∧
    IsRecognizable abLang ∧ ¬ IsTopDownRecognizable abLang := by
  refine ⟨fun S L h => h.isRecognizable, fun S L => isNDRecognizable_iff_isRecognizable L,
    abLang_isRecognizable, ?_⟩
  rintro ⟨Q, _, _, M, hM⟩
  exact abLang_not_topDown M hM

end PNP.TW68RankedTreeAutomataCore
