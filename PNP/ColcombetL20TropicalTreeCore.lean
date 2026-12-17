/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

/-!
# Tropical tree automata: terms, contexts, runs, and semantics (Colcombet–Lombardy 2020, Core)

This module sets up the objects of Section 2 of Thomas Colcombet and Sylvain Lombardy,
*"Unambiguous Separators for Tropical Tree Automata"*, *STACS 2020*, LIPIcs 154, Art. 32,
pp. 32:1–32:13 (`doi:10.4230/LIPIcs.STACS.2020.32`, `arXiv:1910.02164v1`).

The paper uses real weights. Everything here works over an arbitrary additive commutative
monoid `G` (for runs) or a linearly ordered one (for the semantics); the separation theorem
in `PNP.ColcombetL20SeparatorTheorem` needs an Archimedean linearly ordered abelian group,
introduced at the end of this module as `IsArchimedeanOrderedAddGroup`. No real numbers are
used anywhere.

## Main components

1. **Ranked alphabets and terms.** `RankedAlphabet`, `Term` (a letter of rank `n` applied to
   `n` children), `Term.height`, `Term.size`, decidable equality, and two enumerations of the
   terms of height at most `k`: the `Finset` `boundedTerms` (used for counting) and the list
   `boundedList` (used for computable search). `card_boundedTerms` proves that the number of
   terms of height at most `k` is the exact recurrence `termCount`.
2. **Contexts.** A context is a list of one-level `Step`s (a letter, the position of the hole,
   and the other children); `cplug c t` plugs `t` into the hole, `c ++ d` composes contexts,
   and the empty list is the trivial context.
3. **Automata with weights.** `TreeAuto G A Q` has a Boolean transition relation, transition
   weights, final states, and final weights. `runSet t` computes the finite set of pairs
   `(q, w)` such that some run over `t` reaches `q` with weight `w`; `ctxRuns c p` does the
   same for runs over a context whose hole carries `p`. The gluing lemma
   `mem_runSet_cplug` and the composition lemma `mem_ctxRuns_append` are the workhorses of
   the later modules.
4. **Runs as data, unambiguity, and semantics.** `TreeAuto.Run` records whole runs, so that
   `TreeAuto.Unambiguous` (at most one accepting run on each term) can be stated faithfully;
   `mem_runSet_iff_run` connects runs to `runSet`. `semMax`/`semMin` are the max-plus and
   min-plus semantics with values in `Option G` (`none` = undefined), and
   `Unambiguous.semMax_eq_semMin` shows that the two agree for unambiguous automata.
5. **Disjoint union.** `TreeAuto.union` builds the automaton `A` of Section 3.1 from `A_max`
   and `A_min` on the state space `Q_max ⊕ Q_min`.
6. **Archimedean groups.** `IsArchimedeanOrderedAddGroup` and its instance for `ℤ`.
-/

set_option autoImplicit false

namespace PNP.ColcombetL20

/-! ## Section 1: Ranked alphabets and terms -/

/-- A ranked alphabet: every letter `a` has a rank `rank a`, its number of children. -/
class RankedAlphabet (A : Type) where
  -- The rank (arity) of a letter.
  rank : A → ℕ

/-- An explicit enumeration of the letters of a ranked alphabet. It is used only to enumerate
the terms of bounded height as a list, which makes the separator construction computable. -/
class LetterEnum (A : Type) [RankedAlphabet A] where
  -- A list containing every letter.
  letters : List A
  -- Every letter occurs in `letters`.
  mem_letters : ∀ a, a ∈ letters

open RankedAlphabet

/-- Terms (finite ranked trees) over `A`: a letter of rank `n` applied to `n` subterms. -/
inductive Term (A : Type) [RankedAlphabet A] : Type where
  -- `node a ch` is the term `a(ch 0, …, ch (n-1))`.
  | node (a : A) (ch : Fin (rank a) → Term A) : Term A

namespace Term

variable {A : Type} [RankedAlphabet A]

/-- The height of a term: the length of its longest branch, so a leaf has height `0`. -/
def height : Term A → ℕ
  | .node _ ch => Finset.univ.sup fun i => (ch i).height + 1

/-- The size of a term: its number of nodes. -/
def size : Term A → ℕ
  | .node _ ch => 1 + ∑ i, (ch i).size

/-- Unfolding equation for `height`. -/
theorem height_node (a : A) (ch : Fin (rank a) → Term A) :
    (node a ch).height = Finset.univ.sup fun i => (ch i).height + 1 := rfl

/-- Unfolding equation for `size`. -/
theorem size_node (a : A) (ch : Fin (rank a) → Term A) :
    (node a ch).size = 1 + ∑ i, (ch i).size := rfl

/-- A term has height at most `k` iff every child has height at most `k - 1`. -/
theorem height_node_le_iff {a : A} {ch : Fin (rank a) → Term A} {k : ℕ} :
    (node a ch).height ≤ k ↔ ∀ i, (ch i).height + 1 ≤ k := by
  rw [height_node, Finset.sup_le_iff]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

/-- Each child is strictly lower than its parent. -/
theorem height_child_lt {a : A} {ch : Fin (rank a) → Term A} (i : Fin (rank a)) :
    (ch i).height < (node a ch).height :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun i => (ch i).height + 1) (Finset.mem_univ i))

/-- The constructor `node a` is injective in the children. -/
theorem node_inj {a : A} {ch ch' : Fin (rank a) → Term A} (h : node a ch = node a ch') :
    ch = ch' := by
  cases h
  rfl

/-- Decidable equality of terms, by structural recursion. -/
def decEq [DecidableEq A] : (s t : Term A) → Decidable (s = t)
  | .node a ch, .node b ch' =>
    if h : a = b then
      match b, h, ch' with
      | _, rfl, ch' =>
        have : Decidable (∀ i, ch i = ch' i) :=
          @Fintype.decidableForallFintype _ _ (fun i => decEq (ch i) (ch' i)) _
        if hc : ∀ i, ch i = ch' i then isTrue (by rw [funext hc])
        else isFalse (fun e => hc (by cases e; intro i; rfl))
    else isFalse (fun e => by cases e; exact h rfl)

instance [DecidableEq A] : DecidableEq (Term A) := decEq

end Term

open Term

/-! ### Enumerating the terms of bounded height -/

section Bounded

variable {A : Type} [RankedAlphabet A]

/-- Cardinality of the set of functions `Fin r → α` with values in `S`. -/
theorem card_piFinset_const {α : Type} [DecidableEq α] (S : Finset α) :
    ∀ r : ℕ, (Fintype.piFinset fun _ : Fin r => S).card = S.card ^ r
  | 0 => by
    rw [pow_zero, Finset.card_eq_one]
    refine ⟨fun i => i.elim0, ?_⟩
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
  | r + 1 => by
    have hset : (Fintype.piFinset fun _ : Fin (r + 1) => S) =
        (S ×ˢ Fintype.piFinset fun _ : Fin r => S).image fun p => Fin.cons p.1 p.2 := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · intro h
        exact ⟨f 0, Fin.tail f, ⟨h 0, fun i => h i.succ⟩, Fin.cons_self_tail f⟩
      · rintro ⟨x, g, ⟨hx, hg⟩, rfl⟩ i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hx
        · simpa using hg j
    rw [hset, Finset.card_image_of_injective, Finset.card_product, card_piFinset_const S r,
      pow_succ, Nat.mul_comm]
    rintro ⟨x, g⟩ ⟨y, h⟩ e
    have h0 := congrFun e 0
    simp only [Fin.cons_zero] at h0
    have hs : g = h := funext fun i => by simpa using congrFun e i.succ
    rw [h0, hs]

variable [Fintype A] [DecidableEq A]

/-- One layer of the enumeration: all terms whose children all lie in `S`. -/
def layer (S : Finset (Term A)) : Finset (Term A) :=
  Finset.univ.biUnion fun a => (Fintype.piFinset fun _ : Fin (rank a) => S).image (node a)

/-- Membership in `layer S`. -/
theorem mem_layer {S : Finset (Term A)} {a : A} {ch : Fin (rank a) → Term A} :
    node a ch ∈ layer S ↔ ∀ i, ch i ∈ S := by
  simp only [layer, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨b, f, hf, he⟩
    cases he
    exact hf
  · intro h
    exact ⟨a, ch, h, rfl⟩

/-- The `Finset` of all terms of height at most `k`. -/
def boundedTerms : ℕ → Finset (Term A)
  | 0 => layer ∅
  | k + 1 => layer (boundedTerms k)

/-- `boundedTerms k` contains exactly the terms of height at most `k`. -/
theorem mem_boundedTerms : ∀ (k : ℕ) (t : Term A), t ∈ boundedTerms k ↔ t.height ≤ k
  | 0, .node a ch => by
    rw [boundedTerms, mem_layer, height_node_le_iff]
    simp
  | k + 1, .node a ch => by
    rw [boundedTerms, mem_layer, height_node_le_iff]
    exact forall_congr' fun i => (mem_boundedTerms k (ch i)).trans Nat.succ_le_succ_iff.symm

/-- The number of letters is finite, and the cardinality of one layer is
`∑_a |S| ^ rank a`. -/
theorem card_layer (S : Finset (Term A)) :
    (layer S).card = ∑ a : A, S.card ^ rank a := by
  rw [layer, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_image_of_injective _ (fun ch ch' h => node_inj h), card_piFinset_const]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_image] at ht ht'
    obtain ⟨f, _, rfl⟩ := ht
    obtain ⟨g, _, he⟩ := ht'
    cases he
    exact hab rfl

variable (A) in
/-- The exact number of terms of height at most `k`: `N(0) = a₀` (the number of letters of
rank `0`) and `N(k + 1) = ∑_a N(k) ^ rank a = a₀ + ∑_{r > 0} a_r N(k) ^ r`. -/
def termCount : ℕ → ℕ
  | 0 => ∑ a : A, 0 ^ rank a
  | k + 1 => ∑ a : A, termCount k ^ rank a

/-- **Exact term count.** There are exactly `termCount A k` terms of height at most `k`.
This replaces the bound `|Terms_{≤ k}| ≤ a ^ (c ^ k)` implicit in Section 3.4 of the paper,
which is false (see `PNP.ColcombetL20SeparatorTheorem`). -/
theorem card_boundedTerms : ∀ k : ℕ, (boundedTerms (A := A) k).card = termCount A k
  | 0 => by rw [boundedTerms, card_layer, Finset.card_empty, termCount]
  | k + 1 => by rw [boundedTerms, card_layer, card_boundedTerms k, termCount]

/-- The terms of height at most `k` form a finite type, enumerated by `boundedTerms`. -/
instance boundedFintype (k : ℕ) : Fintype {t : Term A // t.height ≤ k} :=
  Fintype.subtype (boundedTerms k) (mem_boundedTerms k)

/-- The number of terms of height at most `k`, as a cardinality of a finite type. -/
theorem card_bounded_subtype (k : ℕ) :
    Fintype.card {t : Term A // t.height ≤ k} = termCount A k := by
  rw [Fintype.card_of_subtype (boundedTerms k) (mem_boundedTerms k), card_boundedTerms]

end Bounded

section BoundedList

variable {A : Type} [RankedAlphabet A]

/-- All functions `Fin n → α` with values in the list `L`, as a list. -/
def listPi {α : Type} (L : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n + 1 => L.flatMap fun x => (listPi L n).map (Fin.cons x)

/-- Membership in `listPi L n`. -/
theorem mem_listPi {α : Type} (L : List α) :
    ∀ (n : ℕ) (f : Fin n → α), f ∈ listPi L n ↔ ∀ i, f i ∈ L
  | 0, f => by
    simp only [listPi, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, f => by
    simp only [listPi, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using (mem_listPi L n g).1 hg j
    · intro h
      exact ⟨f 0, h 0, Fin.tail f, (mem_listPi L n _).2 fun i => h i.succ,
        Fin.cons_self_tail f⟩

variable [LetterEnum A]

/-- One layer of the list enumeration: all terms whose children all lie in `L`. -/
def layerList (L : List (Term A)) : List (Term A) :=
  (LetterEnum.letters (A := A)).flatMap fun a => (listPi L (rank a)).map (node a)

/-- Membership in `layerList L`. -/
theorem mem_layerList {L : List (Term A)} {a : A} {ch : Fin (rank a) → Term A} :
    node a ch ∈ layerList L ↔ ∀ i, ch i ∈ L := by
  simp only [layerList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨b, _, f, hf, he⟩
    cases he
    exact (mem_listPi L _ _).1 hf
  · intro h
    exact ⟨a, LetterEnum.mem_letters a, ch, (mem_listPi L _ _).2 h, rfl⟩

/-- The list of all terms of height at most `k` (possibly with repetitions). -/
def boundedList : ℕ → List (Term A)
  | 0 => layerList []
  | k + 1 => layerList (boundedList k)

/-- `boundedList k` contains exactly the terms of height at most `k`. -/
theorem mem_boundedList : ∀ (k : ℕ) (t : Term A), t ∈ boundedList k ↔ t.height ≤ k
  | 0, .node a ch => by
    rw [boundedList, mem_layerList, height_node_le_iff]
    simp
  | k + 1, .node a ch => by
    rw [boundedList, mem_layerList, height_node_le_iff]
    exact forall_congr' fun i => (mem_boundedList k (ch i)).trans Nat.succ_le_succ_iff.symm

end BoundedList

/-! ## Section 2: Contexts -/

/-- One level of a context: a letter `a`, the position `i` of the child that leads to the
hole, and the other children `ch` (the entry `ch i` is ignored). -/
structure Step (A : Type) [RankedAlphabet A] where
  -- The letter at this level.
  a : A
  -- The position of the child leading to the hole.
  i : Fin (rank a)
  -- The children; the entry at position `i` is replaced when plugging.
  ch : Fin (rank a) → Term A

/-- A context (a term with one hole), as the list of its levels from the root to the hole.
The empty list is the trivial context `□`, and `c ++ d` is the composition `c ∘ d`. -/
abbrev Ctx (A : Type) [RankedAlphabet A] := List (Step A)

section Contexts

variable {A : Type} [RankedAlphabet A]

/-- Plug a term into the hole of a one-level context. -/
def Step.plug (e : Step A) (t : Term A) : Term A :=
  .node e.a (Function.update e.ch e.i t)

/-- Plug a term into the hole of a context: `cplug c t = c ∘ t`. -/
def cplug (c : Ctx A) (t : Term A) : Term A :=
  c.foldr Step.plug t

/-- Plugging into the trivial context. -/
@[simp] theorem cplug_nil (t : Term A) : cplug [] t = t := rfl

/-- Plugging into a context with a first level. -/
@[simp] theorem cplug_cons (e : Step A) (c : Ctx A) (t : Term A) :
    cplug (e :: c) t = e.plug (cplug c t) := rfl

/-- Plugging is compatible with composition: `(c ∘ d) ∘ t = c ∘ (d ∘ t)`. -/
theorem cplug_append (c d : Ctx A) (t : Term A) :
    cplug (c ++ d) t = cplug c (cplug d t) := by
  simp [cplug, List.foldr_append]

/-- Size after plugging into a one-level context. -/
theorem size_step_plug (e : Step A) (t : Term A) :
    (e.plug t).size = 1 + ((∑ j ∈ Finset.univ.erase e.i, (e.ch j).size) + t.size) := by
  rw [Step.plug, size_node, ← Finset.add_sum_erase _ _ (Finset.mem_univ e.i),
    Function.update_self, Nat.add_comm (t.size)]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Plugging is strictly monotone in the size of the plugged term. -/
theorem size_cplug_lt (c : Ctx A) {t t' : Term A} (h : t.size < t'.size) :
    (cplug c t).size < (cplug c t').size := by
  induction c with
  | nil => exact h
  | cons e c ih =>
    rw [cplug_cons, cplug_cons, size_step_plug, size_step_plug]
    omega

/-- Plugging into a context does not decrease size. -/
theorem size_le_cplug (c : Ctx A) (t : Term A) : t.size ≤ (cplug c t).size := by
  induction c with
  | nil => exact le_rfl
  | cons e c ih =>
    rw [cplug_cons, size_step_plug]
    omega

/-- Plugging into a non-trivial context strictly increases size. -/
theorem size_lt_cplug {c : Ctx A} (hc : c ≠ []) (t : Term A) : t.size < (cplug c t).size := by
  cases c with
  | nil => exact absurd rfl hc
  | cons e c =>
    rw [cplug_cons, size_step_plug]
    have := size_le_cplug c t
    omega

/-- Every term `s` decomposes as `s = c ∘ b` along one of its longest branches, where the
context `c` has exactly `height s` levels. -/
theorem exists_deep_path : ∀ s : Term A, ∃ (c : Ctx A) (b : Term A),
    cplug c b = s ∧ c.length = s.height
  | .node a ch => by
    by_cases h0 : (node a ch).height = 0
    · exact ⟨[], node a ch, rfl, h0.symm⟩
    · have hne : (Finset.univ : Finset (Fin (rank a))).Nonempty := by
        by_contra hemp
        apply h0
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [height_node, hemp, Finset.sup_empty]
        rfl
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hne fun i => (ch i).height + 1
      obtain ⟨c, b, hcb, hlen⟩ := exists_deep_path (ch i)
      refine ⟨⟨a, i, ch⟩ :: c, b, ?_, ?_⟩
      · rw [cplug_cons, hcb, Step.plug]
        simp
      · rw [List.length_cons, hlen, height_node, hi]

end Contexts

/-! ## Section 3: Automata with weights and their runs -/

/-- A (non-deterministic, bottom-up) tree automaton with weights in `G`. A transition
`(p₀, …, p_{n-1}, a, q)` is present when `trans a ps q = true`; it then has weight
`wt a ps q` (values of `wt` off the transition relation are irrelevant). Final states carry
final weights `fwt`. -/
structure TreeAuto (G A Q : Type) [RankedAlphabet A] where
  -- The transition relation.
  trans : (a : A) → (Fin (rank a) → Q) → Q → Bool
  -- The weight of a transition.
  wt : (a : A) → (Fin (rank a) → Q) → Q → G
  -- The final states.
  final : Q → Bool
  -- The weight of a final state.
  fwt : Q → G

namespace TreeAuto

section Runs

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommMonoid G] [DecidableEq G]
variable (M : TreeAuto G A Q)

/-- Given, for each child position `i`, a finite set `S i` of (state, weight) pairs, the set
of (state, weight) pairs obtained by firing one transition labelled `a` on top. -/
def stepRuns (a : A) (S : Fin (rank a) → Finset (Q × G)) : Finset (Q × G) :=
  (Fintype.piFinset S).biUnion fun f =>
    (Finset.univ.filter fun q => M.trans a (fun i => (f i).1) q = true).image
      fun q => (q, M.wt a (fun i => (f i).1) q + ∑ i, (f i).2)

/-- `runSet t` is the finite set of pairs `(q, w)` such that some run of `M` over `t` reaches
state `q` at the root with weight `w`. -/
def runSet : Term A → Finset (Q × G)
  | .node a ch => M.stepRuns a fun i => runSet (ch i)

/-- Membership in `stepRuns`. -/
theorem mem_stepRuns {a : A} {S : Fin (rank a) → Finset (Q × G)} {q : Q} {w : G} :
    (q, w) ∈ M.stepRuns a S ↔ ∃ qs : Fin (rank a) → Q, ∃ ws : Fin (rank a) → G,
      (∀ i, (qs i, ws i) ∈ S i) ∧ M.trans a qs q = true ∧ w = M.wt a qs q + ∑ i, ws i := by
  simp only [stepRuns, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨f, hf, q', hq', rfl, rfl⟩
    exact ⟨fun i => (f i).1, fun i => (f i).2, fun i => hf i, hq', rfl⟩
  · rintro ⟨qs, ws, hS, ht, rfl⟩
    exact ⟨fun i => (qs i, ws i), hS, q, ht, rfl, rfl⟩

/-- Runs over a term `a(ch₀, …)`: a transition on top of runs over the children. -/
theorem mem_runSet_node {a : A} {ch : Fin (rank a) → Term A} {q : Q} {w : G} :
    (q, w) ∈ M.runSet (.node a ch) ↔ ∃ qs : Fin (rank a) → Q, ∃ ws : Fin (rank a) → G,
      (∀ i, (qs i, ws i) ∈ M.runSet (ch i)) ∧ M.trans a qs q = true ∧
        w = M.wt a qs q + ∑ i, ws i := by
  rw [runSet]
  exact M.mem_stepRuns

/-- One level of context runs: the hole-ward child ranges over `S`, the other children over
their own runs. -/
def stepCtxRuns (e : Step A) (S : Finset (Q × G)) : Finset (Q × G) :=
  M.stepRuns e.a fun j => if j = e.i then S else M.runSet (e.ch j)

/-- `ctxRuns c p` is the finite set of pairs `(q, w)` such that some run of `M` over the
context `c` goes from state `p` (at the hole) to state `q` (at the root) with weight `w`. -/
def ctxRuns (c : Ctx A) (p : Q) : Finset (Q × G) :=
  c.foldr (fun e S => M.stepCtxRuns e S) {(p, 0)}

/-- Plugging into a one-level context corresponds to one level of context runs. -/
theorem runSet_step_plug (e : Step A) (t : Term A) :
    M.runSet (e.plug t) = M.stepCtxRuns e (M.runSet t) := by
  rw [Step.plug, runSet, stepCtxRuns]
  congr 1
  funext j
  by_cases hj : j = e.i
  · subst hj
    simp
  · simp [hj]

/-- Runs over `c ∘ t` are obtained by iterating `stepCtxRuns` along `c`. -/
theorem runSet_cplug (c : Ctx A) (t : Term A) :
    M.runSet (cplug c t) = c.foldr (fun e S => M.stepCtxRuns e S) (M.runSet t) := by
  induction c with
  | nil => rfl
  | cons e c ih => rw [cplug_cons, runSet_step_plug, ih, List.foldr_cons]

/-- Normal form for one level of context runs: the hole-ward child contributes a pair from
`S`, the other children contribute runs. -/
theorem mem_stepCtxRuns {e : Step A} {S : Finset (Q × G)} {q : Q} {w : G} :
    (q, w) ∈ M.stepCtxRuns e S ↔ ∃ qs : Fin (rank e.a) → Q, ∃ ws : Fin (rank e.a) → G,
      ∃ w₁ : G, (qs e.i, w₁) ∈ S ∧ (∀ j, j ≠ e.i → (qs j, ws j) ∈ M.runSet (e.ch j)) ∧
        M.trans e.a qs q = true ∧
          w = M.wt e.a qs q + ((∑ j ∈ Finset.univ.erase e.i, ws j) + w₁) := by
  rw [stepCtxRuns, mem_stepRuns]
  constructor
  · rintro ⟨qs, ws, hS, ht, rfl⟩
    refine ⟨qs, ws, ws e.i, by simpa using hS e.i, fun j hj => by simpa [hj] using hS j, ht, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.i), add_comm (ws e.i)]
  · rintro ⟨qs, ws, w₁, h1, hS, ht, rfl⟩
    refine ⟨qs, Function.update ws e.i w₁, fun j => ?_, ht, ?_⟩
    · by_cases hj : j = e.i
      · subst hj
        simpa using h1
      · simpa [hj, Function.update_of_ne hj] using hS j hj
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.i), Function.update_self,
        add_comm w₁]
      congr 2
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- One level of context runs is linear in its input set: it decomposes through runs starting
from a single hole state. -/
theorem mem_stepCtxRuns_bind {e : Step A} {S : Finset (Q × G)} {q : Q} {w : G} :
    (q, w) ∈ M.stepCtxRuns e S ↔
      ∃ r w₁ w₂, (r, w₁) ∈ S ∧ (q, w₂) ∈ M.stepCtxRuns e {(r, 0)} ∧ w = w₂ + w₁ := by
  constructor
  · intro h
    obtain ⟨qs, ws, w₁, h1, hS, ht, rfl⟩ := M.mem_stepCtxRuns.1 h
    refine ⟨qs e.i, w₁, M.wt e.a qs q + ((∑ j ∈ Finset.univ.erase e.i, ws j) + 0), h1,
      M.mem_stepCtxRuns.2 ⟨qs, ws, 0, Finset.mem_singleton_self _, hS, ht, rfl⟩, ?_⟩
    rw [add_zero, add_assoc]
  · rintro ⟨r, w₁, w₂, h1, h2, rfl⟩
    obtain ⟨qs, ws, w₀, h0, hS, ht, rfl⟩ := M.mem_stepCtxRuns.1 h2
    rw [Finset.mem_singleton, Prod.mk.injEq] at h0
    obtain ⟨hr, rfl⟩ := h0
    refine M.mem_stepCtxRuns.2 ⟨qs, ws, w₁, hr ▸ h1, hS, ht, ?_⟩
    rw [add_zero, add_assoc]

/-- Iterating one-level context runs along a context decomposes through `ctxRuns`. -/
theorem mem_foldr_stepCtxRuns (c : Ctx A) :
    ∀ (S : Finset (Q × G)) (q : Q) (w : G),
      (q, w) ∈ c.foldr (fun e S => M.stepCtxRuns e S) S ↔
        ∃ r w₁ w₂, (r, w₁) ∈ S ∧ (q, w₂) ∈ M.ctxRuns c r ∧ w = w₂ + w₁ := by
  induction c with
  | nil =>
    intro S q w
    simp only [List.foldr_nil, ctxRuns, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨q, w, 0, h, ⟨rfl, rfl⟩, (zero_add w).symm⟩
    · rintro ⟨r, w₁, w₂, h, ⟨rfl, rfl⟩, rfl⟩
      rwa [zero_add]
  | cons e c ih =>
    intro S q w
    simp only [List.foldr_cons]
    rw [M.mem_stepCtxRuns_bind]
    constructor
    · rintro ⟨r', w₁', w₂', h1, h2, rfl⟩
      obtain ⟨r, w₁, w₂, hS, hc, rfl⟩ := (ih S r' w₁').1 h1
      refine ⟨r, w₁, w₂' + w₂, hS, ?_, by rw [add_assoc]⟩
      rw [ctxRuns, List.foldr_cons, M.mem_stepCtxRuns_bind]
      exact ⟨r', w₂, w₂', hc, h2, rfl⟩
    · rintro ⟨r, w₁, w, hS, hc, rfl⟩
      rw [ctxRuns, List.foldr_cons, M.mem_stepCtxRuns_bind] at hc
      obtain ⟨r', w₂, w₂', hc', h2, rfl⟩ := hc
      exact ⟨r', w₂ + w₁, w₂', (ih S r' _).2 ⟨r, w₁, w₂, hS, hc', rfl⟩, h2, by rw [add_assoc]⟩

/-- **Gluing and cutting runs.** A run over `c ∘ t` to `q` is exactly a run over `t` to some
`r` followed by a run over `c` from `r` to `q`, and the weights add up. -/
theorem mem_runSet_cplug {c : Ctx A} {t : Term A} {q : Q} {w : G} :
    (q, w) ∈ M.runSet (cplug c t) ↔
      ∃ r w₁ w₂, (r, w₁) ∈ M.runSet t ∧ (q, w₂) ∈ M.ctxRuns c r ∧ w = w₂ + w₁ := by
  rw [runSet_cplug]
  exact M.mem_foldr_stepCtxRuns c _ q w

/-- **Composition of context runs.** A run over `c ∘ d` from `p` to `q` is a run over `d`
from `p` to some `r` followed by a run over `c` from `r` to `q`. -/
theorem mem_ctxRuns_append {c d : Ctx A} {p q : Q} {w : G} :
    (q, w) ∈ M.ctxRuns (c ++ d) p ↔
      ∃ r w₁ w₂, (r, w₁) ∈ M.ctxRuns d p ∧ (q, w₂) ∈ M.ctxRuns c r ∧ w = w₂ + w₁ := by
  rw [ctxRuns, List.foldr_append]
  exact M.mem_foldr_stepCtxRuns c _ q w

/-- Runs over the trivial context. -/
@[simp] theorem mem_ctxRuns_nil {p q : Q} {w : G} :
    (q, w) ∈ M.ctxRuns [] p ↔ q = p ∧ w = 0 := by
  simp [ctxRuns]

/-- The trivial run over the trivial context. -/
theorem nil_mem_ctxRuns (p : Q) : (p, (0 : G)) ∈ M.ctxRuns [] p := by
  simp

/-- Gluing: a run over `t` and a run over `c` give a run over `c ∘ t`. -/
theorem glue {c : Ctx A} {t : Term A} {r q : Q} {w₁ w₂ : G} (h1 : (r, w₁) ∈ M.runSet t)
    (h2 : (q, w₂) ∈ M.ctxRuns c r) : (q, w₂ + w₁) ∈ M.runSet (cplug c t) :=
  M.mem_runSet_cplug.2 ⟨r, w₁, w₂, h1, h2, rfl⟩

/-- Composition: a run over `d` and a run over `c` give a run over `c ∘ d`. -/
theorem compose {c d : Ctx A} {p r q : Q} {w₁ w₂ : G} (h1 : (r, w₁) ∈ M.ctxRuns d p)
    (h2 : (q, w₂) ∈ M.ctxRuns c r) : (q, w₂ + w₁) ∈ M.ctxRuns (c ++ d) p :=
  M.mem_ctxRuns_append.2 ⟨r, w₁, w₂, h1, h2, rfl⟩

/-! ### Runs as data -/

/-- A run of `M` over a term `t` reaching `q` at the root, recorded as data: a transition at
the root together with runs over all children. -/
inductive Run : Term A → Q → Type where
  -- A run over `a(ch₀, …)` from the transition `(qs, a, q)` and runs over the children.
  | node {a : A} {ch : Fin (rank a) → Term A} (qs : Fin (rank a) → Q) (q : Q)
      (htr : M.trans a qs q = true) (sub : (i : Fin (rank a)) → Run (ch i) (qs i)) :
      Run (.node a ch) q

/-- The weight of a run: the sum of the weights of its transitions. -/
def Run.weight {M : TreeAuto G A Q} : {t : Term A} → {q : Q} → M.Run t q → G
  | _, _, .node qs q _ sub => M.wt _ qs q + ∑ i, (sub i).weight

omit [Fintype Q] [DecidableEq Q] [DecidableEq G] in
/-- Unfolding equation for `Run.weight`. -/
theorem Run.weight_node {a : A} {ch : Fin (rank a) → Term A} (qs : Fin (rank a) → Q) (q : Q)
    (htr : M.trans a qs q = true) (sub : (i : Fin (rank a)) → M.Run (ch i) (qs i)) :
    (Run.node (M := M) qs q htr sub).weight = M.wt a qs q + ∑ i, (sub i).weight := rfl

/-- `runSet` records exactly the root states and weights of runs. -/
theorem mem_runSet_iff_run : ∀ (t : Term A) (q : Q) (w : G),
    (q, w) ∈ M.runSet t ↔ ∃ r : M.Run t q, r.weight = w
  | .node a ch, q, w => by
    rw [mem_runSet_node]
    constructor
    · rintro ⟨qs, ws, hS, ht, rfl⟩
      have hr : ∀ i, ∃ r : M.Run (ch i) (qs i), r.weight = ws i :=
        fun i => (mem_runSet_iff_run (ch i) (qs i) (ws i)).1 (hS i)
      choose rs hrs using hr
      exact ⟨Run.node qs q ht rs, by rw [Run.weight_node]; simp only [hrs]⟩
    · rintro ⟨r, rfl⟩
      cases r with
      | node qs _ ht sub =>
        exact ⟨qs, fun i => (sub i).weight,
          fun i => (mem_runSet_iff_run (ch i) (qs i) _).2 ⟨sub i, rfl⟩, ht, rfl⟩

omit [Fintype Q] [DecidableEq Q] [AddCommMonoid G] [DecidableEq G] in
/-- **Uniqueness of runs from a top-down key.** Suppose a key `key q` of the root state
determines the keys of the children states (through `childKey`, which may depend on the
term), and that the keys together with the children states determine the root state. Then any
two runs over the same term whose root states have the same key are equal. This is the
abstract form of the unambiguity arguments for `A_pro` (Lemma 3) and `A_sep` (Lemma 13). -/
theorem Run.sigma_eq_of_key {K : Type} (key : Q → K)
    (childKey : (a : A) → (Fin (rank a) → Term A) → K → Fin (rank a) → K)
    (hchild : ∀ (a : A) (ch : Fin (rank a) → Term A) (qs : Fin (rank a) → Q) (q : Q),
      M.trans a qs q = true → ((i : Fin (rank a)) → M.Run (ch i) (qs i)) →
        ∀ i, key (qs i) = childKey a ch (key q) i)
    (hroot : ∀ (a : A) (ch : Fin (rank a) → Term A) (qs : Fin (rank a) → Q) (q₁ q₂ : Q),
      M.trans a qs q₁ = true → M.trans a qs q₂ = true →
        ((i : Fin (rank a)) → M.Run (ch i) (qs i)) → key q₁ = key q₂ → q₁ = q₂) :
    ∀ (t : Term A) (q₁ q₂ : Q) (r₁ : M.Run t q₁) (r₂ : M.Run t q₂), key q₁ = key q₂ →
      (⟨q₁, r₁⟩ : Σ q, M.Run t q) = ⟨q₂, r₂⟩ := by
  intro t
  induction t with
  | node a ch ih =>
    intro q₁ q₂ r₁ r₂ hk
    cases r₁ with
    | node qs₁ _ h₁ sub₁ =>
    cases r₂ with
    | node qs₂ _ h₂ sub₂ =>
    have hkey : ∀ i, key (qs₁ i) = key (qs₂ i) := fun i => by
      rw [hchild a ch qs₁ q₁ h₁ sub₁ i, hchild a ch qs₂ q₂ h₂ sub₂ i, hk]
    have he : ∀ i, (⟨qs₁ i, sub₁ i⟩ : Σ q, M.Run (ch i) q) = ⟨qs₂ i, sub₂ i⟩ :=
      fun i => ih i _ _ _ _ (hkey i)
    have hqs : qs₁ = qs₂ := funext fun i => congrArg Sigma.fst (he i)
    subst hqs
    have hsub : sub₁ = sub₂ := funext fun i => eq_of_heq (Sigma.mk.inj (he i)).2
    subst hsub
    have hq := hroot a ch qs₁ q₁ q₂ h₁ h₂ sub₁ hk
    subst hq
    rfl

/-- `M` is unambiguous if every term has at most one accepting run. -/
def Unambiguous : Prop :=
  ∀ (t : Term A) (q q' : Q) (r : M.Run t q) (r' : M.Run t q'),
    M.final q = true → M.final q' = true → (⟨q, r⟩ : Σ q, M.Run t q) = ⟨q', r'⟩

end Runs

/-! ## Section 4: Tropical semantics -/

section Semantics

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommMonoid G] [LinearOrder G]
variable (M : TreeAuto G A Q)

/-- The weights of the accepting runs over `t` (run weight plus final weight). -/
def accSet (t : Term A) : Finset G :=
  ((M.runSet t).filter fun x => M.final x.1 = true).image fun x => x.2 + M.fwt x.1

/-- Membership in `accSet`. -/
theorem mem_accSet {t : Term A} {v : G} :
    v ∈ M.accSet t ↔ ∃ q w, (q, w) ∈ M.runSet t ∧ M.final q = true ∧ v = w + M.fwt q := by
  simp only [accSet, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨q, w, ⟨h, hf⟩, rfl⟩
    exact ⟨q, w, h, hf, rfl⟩
  · rintro ⟨q, w, h, hf, rfl⟩
    exact ⟨q, w, ⟨h, hf⟩, rfl⟩

/-- Max-plus semantics `⟦M⟧_max`: the maximal weight of an accepting run, or `none` when
there is no accepting run. -/
def semMax (t : Term A) : Option G :=
  if h : (M.accSet t).Nonempty then some ((M.accSet t).max' h) else none

/-- Min-plus semantics `⟦M⟧_min`: the minimal weight of an accepting run, or `none` when
there is no accepting run. -/
def semMin (t : Term A) : Option G :=
  if h : (M.accSet t).Nonempty then some ((M.accSet t).min' h) else none

/-- Characterization of `semMax t = some v`. -/
theorem semMax_eq_some {t : Term A} {v : G} :
    M.semMax t = some v ↔ v ∈ M.accSet t ∧ ∀ u ∈ M.accSet t, u ≤ v := by
  unfold semMax
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Finset.max'_mem _ h, fun u hu => Finset.le_max' _ u hu⟩
    · rintro ⟨hv, hle⟩
      exact le_antisymm (Finset.max'_le _ h _ hle) (Finset.le_max' _ v hv)
  · simp only [false_iff, not_and, not_forall, not_le]
    exact fun hv => absurd ⟨v, hv⟩ h

/-- Characterization of `semMin t = some v`. -/
theorem semMin_eq_some {t : Term A} {v : G} :
    M.semMin t = some v ↔ v ∈ M.accSet t ∧ ∀ u ∈ M.accSet t, v ≤ u := by
  unfold semMin
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Finset.min'_mem _ h, fun u hu => Finset.min'_le _ u hu⟩
    · rintro ⟨hv, hle⟩
      exact le_antisymm (Finset.min'_le _ v hv) (Finset.le_min' _ h _ hle)
  · simp only [false_iff, not_and, not_forall, not_le]
    exact fun hv => absurd ⟨v, hv⟩ h

/-- `semMax t` is defined iff there is an accepting run over `t`. -/
theorem semMax_isSome {t : Term A} : (M.semMax t).isSome ↔ (M.accSet t).Nonempty := by
  unfold semMax
  split_ifs with h <;> simp [h]

/-- `semMin t` is defined iff there is an accepting run over `t`. -/
theorem semMin_isSome {t : Term A} : (M.semMin t).isSome ↔ (M.accSet t).Nonempty := by
  unfold semMin
  split_ifs with h <;> simp [h]

/-- For an unambiguous automaton, two accepting weights over the same term coincide. -/
theorem Unambiguous.accSet_subsingleton {M : TreeAuto G A Q} (hM : M.Unambiguous)
    {t : Term A} {u v : G} (hu : u ∈ M.accSet t) (hv : v ∈ M.accSet t) : u = v := by
  obtain ⟨q, w, h, hf, rfl⟩ := M.mem_accSet.1 hu
  obtain ⟨q', w', h', hf', rfl⟩ := M.mem_accSet.1 hv
  obtain ⟨r, rfl⟩ := (M.mem_runSet_iff_run t q w).1 h
  obtain ⟨r', rfl⟩ := (M.mem_runSet_iff_run t q' w').1 h'
  have e := hM t q q' r r' hf hf'
  cases e
  rfl

/-- For an unambiguous automaton the max-plus and min-plus semantics agree, so it is simply a
"tropical automaton" (Section 2.2 of the paper). -/
theorem Unambiguous.semMax_eq_semMin {M : TreeAuto G A Q} (hM : M.Unambiguous) (t : Term A) :
    M.semMax t = M.semMin t := by
  unfold semMax semMin
  split_ifs with h
  · rw [hM.accSet_subsingleton (Finset.max'_mem _ h) (Finset.min'_mem _ h)]
  · rfl

end Semantics

end TreeAuto

/-! ### Comparing partial functions -/

section OptOrder

variable {G : Type} [LE G]

/-- `OptLe x y`: comparison of possibly undefined values in which `none` is `-∞` on the left
and `+∞` on the right, i.e. `x ≤ y` whenever both are defined. This is the hypothesis
`⟦A_max⟧ ≤ ⟦A_min⟧` and the conclusion `⟦A_sep⟧ ≤ ⟦A_min⟧`. -/
def OptLe (x y : Option G) : Prop :=
  ∀ a b, x = some a → y = some b → a ≤ b

/-- `OptLeBot x y`: comparison in which `none` is `-∞` on both sides (the natural reading of
max-plus semantics): if `x` is defined then so is `y`, and `x ≤ y`. This is the conclusion
`⟦A_max⟧ ≤ ⟦A_sep⟧`. -/
def OptLeBot (x y : Option G) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ a ≤ b

end OptOrder

/-! ## Section 5: The disjoint union of a max-plus and a min-plus automaton -/

namespace TreeAuto

section Union

variable {G A Qx Qn : Type} [RankedAlphabet A]

/-- Read a tuple of states of the union as states of the left automaton (the default `d` is
used at positions holding a right state; such tuples are never transitions). -/
def leftPart {n : ℕ} (qs : Fin n → Qx ⊕ Qn) (d : Qx) : Fin n → Qx :=
  fun i => (qs i).elim id fun _ => d

/-- Read a tuple of states of the union as states of the right automaton. -/
def rightPart {n : ℕ} (qs : Fin n → Qx ⊕ Qn) (d : Qn) : Fin n → Qn :=
  fun i => (qs i).elim (fun _ => d) id

/-- The disjoint union `A` of `A_max` (left states) and `A_min` (right states), as in
Section 3.1 of the paper. -/
def union (Mx : TreeAuto G A Qx) (Mn : TreeAuto G A Qn) : TreeAuto G A (Qx ⊕ Qn) where
  trans a qs q := match q with
    | .inl q => decide (∀ i, (qs i).isLeft = true) && Mx.trans a (leftPart qs q) q
    | .inr q => decide (∀ i, (qs i).isRight = true) && Mn.trans a (rightPart qs q) q
  wt a qs q := match q with
    | .inl q => Mx.wt a (leftPart qs q) q
    | .inr q => Mn.wt a (rightPart qs q) q
  final q := q.elim Mx.final Mn.final
  fwt q := q.elim Mx.fwt Mn.fwt

variable (Mx : TreeAuto G A Qx) (Mn : TreeAuto G A Qn)

/-- Transitions of the union never mix the two automata: all states of a transition lie on
the same side. -/
theorem union_trans_isLeft {a : A} {qs : Fin (rank a) → Qx ⊕ Qn} {q : Qx ⊕ Qn}
    (h : (union Mx Mn).trans a qs q = true) (i : Fin (rank a)) :
    (qs i).isLeft = q.isLeft := by
  cases q with
  | inl q =>
    simp only [union, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1 i
  | inr q =>
    simp only [union, Bool.and_eq_true, decide_eq_true_eq] at h
    have := h.1 i
    cases hq : qs i <;> simp_all

variable [Fintype Qx] [DecidableEq Qx] [Fintype Qn] [DecidableEq Qn]

/-- A `Fintype` structure on `Qx ⊕ Qn`. It is a definition rather than an instance; the
lemmas below take an arbitrary `Fintype (Qx ⊕ Qn)` instance, and the main theorem installs
this one locally. -/
abbrev fintypeSum : Fintype (Qx ⊕ Qn) where
  elems := (Finset.univ.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
  complete x := by
    cases x <;> simp

variable [Fintype (Qx ⊕ Qn)] [AddCommMonoid G] [DecidableEq G]

omit [Fintype Qn] in
/-- Runs of the union to a left state are exactly the runs of `A_max`. -/
theorem mem_runSet_union_inl : ∀ (t : Term A) (q : Qx) (w : G),
    (Sum.inl q, w) ∈ (union Mx Mn).runSet t ↔ (q, w) ∈ Mx.runSet t
  | .node a ch, q, w => by
    rw [mem_runSet_node, mem_runSet_node]
    constructor
    · rintro ⟨qs, ws, hS, ht, rfl⟩
      simp only [union, Bool.and_eq_true, decide_eq_true_eq] at ht
      have hq : ∀ i, qs i = Sum.inl (leftPart qs q i) := fun i => by
        have := ht.1 i
        cases hqi : qs i <;> simp_all [leftPart]
      refine ⟨leftPart qs q, ws, fun i => ?_, ht.2, rfl⟩
      have := hS i
      rw [hq i] at this
      exact (mem_runSet_union_inl (ch i) _ _).1 this
    · rintro ⟨ps, ws, hS, ht, rfl⟩
      refine ⟨fun i => Sum.inl (ps i), ws,
        fun i => (mem_runSet_union_inl (ch i) _ _).2 (hS i), ?_, rfl⟩
      simp only [union, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun _ => rfl, ht⟩

omit [Fintype Qx] in
/-- Runs of the union to a right state are exactly the runs of `A_min`. -/
theorem mem_runSet_union_inr : ∀ (t : Term A) (q : Qn) (w : G),
    (Sum.inr q, w) ∈ (union Mx Mn).runSet t ↔ (q, w) ∈ Mn.runSet t
  | .node a ch, q, w => by
    rw [mem_runSet_node, mem_runSet_node]
    constructor
    · rintro ⟨qs, ws, hS, ht, rfl⟩
      simp only [union, Bool.and_eq_true, decide_eq_true_eq] at ht
      have hq : ∀ i, qs i = Sum.inr (rightPart qs q i) := fun i => by
        have := ht.1 i
        cases hqi : qs i <;> simp_all [rightPart]
      refine ⟨rightPart qs q, ws, fun i => ?_, ht.2, rfl⟩
      have := hS i
      rw [hq i] at this
      exact (mem_runSet_union_inr (ch i) _ _).1 this
    · rintro ⟨ps, ws, hS, ht, rfl⟩
      refine ⟨fun i => Sum.inr (ps i), ws,
        fun i => (mem_runSet_union_inr (ch i) _ _).2 (hS i), ?_, rfl⟩
      simp only [union, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun _ => rfl, ht⟩

end Union

end TreeAuto

/-! ## Section 6: Archimedean linearly ordered abelian groups -/

/-- An Archimedean linearly ordered abelian group: every element is exceeded by some
multiple of any positive element. Examples are `ℤ`, `ℚ`, and `ℝ`; the lexicographic group
`ℤ ×ₗ ℤ` is not Archimedean. -/
class IsArchimedeanOrderedAddGroup (G : Type) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : Prop where
  -- For `y > 0`, every `x` is below some multiple `n • y`.
  arch : ∀ (x : G) {y : G}, 0 < y → ∃ n : ℕ, x < n • y

/-- `ℤ` is an ordered additive monoid. -/
instance isOrderedAddMonoidInt : IsOrderedAddMonoid ℤ where
  add_le_add_left := fun _ _ h c => Int.add_le_add_right h c

/-- `ℤ` is Archimedean. -/
instance : IsArchimedeanOrderedAddGroup ℤ where
  arch x y hy := by
    refine ⟨x.toNat + 1, ?_⟩
    show x < ((x.toNat + 1 : ℕ) : ℤ) * y
    have h1 : (1 : ℤ) ≤ y := hy
    have h2 : ((x.toNat + 1 : ℕ) : ℤ) * 1 ≤ ((x.toNat + 1 : ℕ) : ℤ) * y :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    omega

end PNP.ColcombetL20
