/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Ranked Trees, Transitive-Closure Logic, and Nested-Pebble Automata (Engelfriet-Hoogeboom 2007, Core)

This module establishes the zero-Mathlib, zero-black-box foundations for Sections 2 and 3 of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Ranked Alphabets, Ranked Trees, and Node Addresses (Section 2):**
   - `RankedAlphabet`, `RankedAlphabet.maxRank`, `RankedTree`, `validPath`, `Node`, `rootNode`,
     `subtreeAt`, `nodeLabel`, `childNo`, `IsChild`, `childNode?`, `parentNode?`, and `IsAncestor`.
2. **Preorder Traversal and Lexicographical `k`-Tuple Order (Sections 2 & 4):**
   - Strict lexicographical path order `listLexLt` and `NodeLt`; complete duplicate-free preorder
     enumeration `preorderPaths` / `allNodes`; tree-walking preorder successor `preorderSucc` with
     exact minimality, walk-step characterization, and index bijection `preorderIdx`; and
     lexicographical `k`-tuple order `TupleLt`, carry-propagating successor `tupleLexSucc`,
     and base-`N` rank `tupleRank`.
3. **First-Order Logic with `k`-ary Transitive Closure (Section 2):**
   - Reflexive-transitive closure `RTC`, context-indexed syntax `Formula A k n`, satisfaction
     `evalFormula`, fragments `IsFO`, `IsLFO`, `IsLocal`, `IsDTC`, `IsPosTC`, `IsPosDTC`, and
     `IsNNFPosTC`, capture-free variable renaming `renameVars`, positive NNF normalization
     `toNNFPosTC`, and local definability of `x <= y` in `LFO+posDTC^k` (`elimAnc_spec`).
4. **`k`-Head Tree-Walking Automata with Nested Pebbles (Section 3):**
   - `PebTest`, `PebOp`, `PebLabel`, `PebInstr`, `NPWA`, exact determinism predicate `NPWA.IsDet`,
     LIFO pebble-stack semantics `Step`, `Reach`, `IsHalting`, `Accepts`, `AlwaysHalts`,
     step determinism `step_deterministic`, and language classes `InDPWkA` / `InNPWkA`.
5. **Monadic Trees (Strings) and Concrete Paper Examples (Examples 2.1 & 3.2):**
   - Exact bijection between strings over `Fin m` and monadic trees over `stringAlphabet m`.
   - Full formalization of Example 2.1 (`example21Formula` in `FO+DTC^1`, proven equivalent to
     `EvenBranchingSpec` on all trees over `{a, b, c}`, with positive and negative witnesses).
   - Full formalization of Example 3.2 (`example32Automaton`, exact 9-state 11-instruction
     deterministic 0-pebble automaton, proven to accept `allLeavesA` on all trees over `{a, b, c}`).
-/

set_option autoImplicit false

namespace PNP.EngelfrietH07TreeAndLogicCore

/-! ## Section 1: Ranked Alphabets, Ranked Trees, and Node Addresses -/

/-- A ranked alphabet: `numSyms` symbols together with a rank (arity) for each symbol. -/
structure RankedAlphabet where
  -- Number of symbols in the ranked alphabet.
  numSyms : Nat
  -- Arity `rank(sigma)` assigned to each symbol `sigma : Fin numSyms`.
  rank : Fin numSyms -> Nat

/-- Maximum element of a list of natural numbers (`0` on the empty list). -/
def listMaxNat : List Nat -> Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Every member of a list of natural numbers is bounded above by `listMaxNat`. -/
theorem le_listMaxNat : forall (xs : List Nat) (a : Nat),
    Membership.mem xs a -> a <= listMaxNat xs
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, a, h => by
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      exact Nat.le_max_left a (listMaxNat xs)
    | inr hmem =>
      exact Nat.le_trans (le_listMaxNat xs a hmem) (Nat.le_max_right x (listMaxNat xs))

/-- Maximum rank among all symbols in `A` (`0` if empty or all symbols are nullary). -/
def RankedAlphabet.maxRank (A : RankedAlphabet) : Nat :=
  listMaxNat ((List.finRange A.numSyms).map A.rank)

/-- Every symbol's rank is at most `A.maxRank`. -/
theorem RankedAlphabet.rank_le_maxRank (A : RankedAlphabet) (s : Fin A.numSyms) :
    A.rank s <= A.maxRank :=
  le_listMaxNat _ _ (List.mem_map.mpr (Exists.intro s (And.intro (List.mem_finRange s) rfl)))

/-- A finite ranked tree (term) over a ranked alphabet `A`. -/
inductive RankedTree (A : RankedAlphabet) where
  -- A node labeled `label` with ordered child subtrees indexed by `Fin (A.rank label)`.
  | node (label : Fin A.numSyms) (children : Fin (A.rank label) -> RankedTree A)

/-- The root label of a ranked tree. -/
def RankedTree.rootLabel {A : RankedAlphabet} : RankedTree A -> Fin A.numSyms
  | .node lbl _ => lbl

/-- Access the `j`-th child subtree of `t` (`0 <= j < rank(rootLabel t)`). -/
def RankedTree.child {A : RankedAlphabet} :
    (t : RankedTree A) -> Fin (A.rank t.rootLabel) -> RankedTree A
  | .node _ ch, j => ch j

/-- Construct a leaf tree for a nullary symbol. -/
def leafTree {A : RankedAlphabet} (lbl : Fin A.numSyms) (hr : A.rank lbl = 0) : RankedTree A :=
  .node lbl (fun j => absurd (Nat.lt_of_lt_of_eq j.isLt hr) (Nat.not_lt_zero j.val))

/-- Construct a unary tree node for a rank-1 symbol. -/
def unaryTree {A : RankedAlphabet} (lbl : Fin A.numSyms) (c : RankedTree A) : RankedTree A :=
  .node lbl (fun _ => c)

/-- Construct a binary tree node for a rank-2 symbol. -/
def binaryTree {A : RankedAlphabet} (lbl : Fin A.numSyms) (l r : RankedTree A) : RankedTree A :=
  .node lbl (fun j => if j.val = 0 then l else r)

/-- Decidable validity test for a root-to-node path `p : List Nat` in `t`. -/
def validPath {A : RankedAlphabet} : RankedTree A -> List Nat -> Bool
  | .node _ _, [] => true
  | .node lbl ch, j :: rest =>
    if h : j < A.rank lbl then validPath (ch (Fin.mk j h)) rest else false

/-- A node of a ranked tree `t`, represented canonically by its valid path from the root. -/
abbrev Node {A : RankedAlphabet} (t : RankedTree A) : Type :=
  { p : List Nat // validPath t p = true }

/-- Extensional equality for nodes via their underlying paths. -/
theorem Node.ext {A : RankedAlphabet} {t : RankedTree A} {u v : Node t}
    (h : u.val = v.val) : u = v :=
  Subtype.ext h

/-- The root node of a ranked tree `t` (empty path `[]`). -/
def rootNode {A : RankedAlphabet} (t : RankedTree A) : Node t :=
  match t with
  | .node _ _ => Subtype.mk [] rfl

/-- The root node always has empty path `[]`. -/
theorem rootNode_val {A : RankedAlphabet} : forall t : RankedTree A, (rootNode t).val = []
  | .node _ _ => rfl

/-- Validity of `[]` in any ranked tree. -/
theorem validPath_nil {A : RankedAlphabet} : forall t : RankedTree A, validPath t [] = true
  | .node _ _ => rfl

/-- Helper: decompose validity of `j :: rest` in `.node lbl ch`. -/
theorem validPath_cons_inv {A : RankedAlphabet} {lbl : Fin A.numSyms}
    {ch : Fin (A.rank lbl) -> RankedTree A} {j : Nat} {rest : List Nat}
    (h : validPath (.node lbl ch) (j :: rest) = true) :
    Exists fun hj : j < A.rank lbl => validPath (ch (Fin.mk j hj)) rest = true := by
  unfold validPath at h
  cases Nat.lt_or_ge j (A.rank lbl) with
  | inl hj =>
    simp only [hj, dite_true] at h
    exact Exists.intro hj h
  | inr hge =>
    have hnot : Not (j < A.rank lbl) := Nat.not_lt.mpr hge
    simp only [hnot, dite_false] at h
    exact absurd h (by decide)

/-- The subtree rooted at a valid path `p` in `t`. -/
def subtreeAt {A : RankedAlphabet} :
    (t : RankedTree A) -> (p : List Nat) -> validPath t p = true -> RankedTree A
  | t, [], _ => t
  | .node lbl ch, j :: rest, hp =>
    have hj : j < A.rank lbl := by
      cases validPath_cons_inv hp with
      | intro hlt _ => exact hlt
    have hrest : validPath (ch (Fin.mk j hj)) rest = true := by
      unfold validPath at hp
      simp only [hj, dite_true] at hp
      exact hp
    subtreeAt (ch (Fin.mk j hj)) rest hrest

/-- The label of a node `u` in `t`. -/
def nodeLabel {A : RankedAlphabet} (t : RankedTree A) (u : Node t) : Fin A.numSyms :=
  (subtreeAt t u.val u.property).rootLabel

/-- Subtree validity equation: `validPath t (p ++ q) = validPath (subtreeAt t p hp) q`. -/
theorem validPath_append {A : RankedAlphabet} :
    forall (t : RankedTree A) (p : List Nat) (hp : validPath t p = true) (q : List Nat),
      validPath t (p ++ q) = validPath (subtreeAt t p hp) q
  | .node _ _, [], _, _ => rfl
  | .node lbl ch, i :: rest, hp, q => by
    cases validPath_cons_inv hp with
    | intro hi hrest =>
      have hsub : subtreeAt (.node lbl ch) (i :: rest) hp =
          subtreeAt (ch (Fin.mk i hi)) rest hrest := rfl
      rw [hsub]
      simp only [List.cons_append, validPath, hi, dite_true]
      exact validPath_append (ch (Fin.mk i hi)) rest hrest q

/-- Subtree composition equation: `subtreeAt t (p ++ q) = subtreeAt (subtreeAt t p) q`. -/
theorem subtreeAt_append {A : RankedAlphabet} :
    forall (t : RankedTree A) (p : List Nat) (hp : validPath t p = true)
      (q : List Nat) (hq : validPath (subtreeAt t p hp) q = true),
      subtreeAt t (p ++ q) (by rw [validPath_append t p hp q]; exact hq) =
        subtreeAt (subtreeAt t p hp) q hq
  | .node _ _, [], _, _, _ => rfl
  | .node lbl ch, i :: rest, hp, q, hq => by
    cases validPath_cons_inv hp with
    | intro hi hrest =>
      exact subtreeAt_append (ch (Fin.mk i hi)) rest hrest q hq

/-- Any prefix of a valid path is valid in `t`. -/
theorem validPath_prefix {A : RankedAlphabet} :
    forall (t : RankedTree A) (p q : List Nat),
      validPath t (p ++ q) = true -> validPath t p = true
  | .node _ _, [], _, _ => rfl
  | .node lbl ch, i :: rest, q, hpq => by
    cases validPath_cons_inv (by simpa [List.cons_append] using hpq) with
    | intro hi hrest =>
      simp only [validPath, hi, dite_true]
      exact validPath_prefix (ch (Fin.mk i hi)) rest q hrest

/-- Extending a valid path `p` by `[j]` is valid iff `j < rank(subtreeAt t p)`. -/
theorem validPath_append_singleton {A : RankedAlphabet} (t : RankedTree A)
    (p : List Nat) (hp : validPath t p = true) (j : Nat) :
    validPath t (p ++ [j]) = true <-> j < A.rank (subtreeAt t p hp).rootLabel := by
  rw [validPath_append t p hp [j]]
  cases hsub : subtreeAt t p hp with
  | node lbl ch =>
    constructor
    . intro h
      cases validPath_cons_inv h with
      | intro hj _ => exact hj
    . intro hj
      simp only [RankedTree.rootLabel] at hj
      simp only [validPath, hj, dite_true]
      exact validPath_nil (ch (Fin.mk j hj))

/-- `p ++ [j]` is valid iff `p` is valid and `j < rank(subtreeAt t p)`. -/
theorem validPath_append_singleton_iff {A : RankedAlphabet} (t : RankedTree A)
    (p : List Nat) (j : Nat) :
    validPath t (p ++ [j]) = true <->
      Exists fun hp : validPath t p = true => j < A.rank (subtreeAt t p hp).rootLabel := by
  constructor
  . intro h
    have hp := validPath_prefix t p [j] h
    exact Exists.intro hp ((validPath_append_singleton t p hp j).mp h)
  . intro h
    cases h with
    | intro hp hj => exact (validPath_append_singleton t p hp j).mpr hj

/-- Every nonempty list decomposes as `p ++ [j]`. -/
theorem list_eq_append_singleton {alpha : Type} :
    forall (xs : List alpha), Not (xs = []) ->
      Exists fun p : List alpha => Exists fun j : alpha => xs = p ++ [j]
  | [], h => absurd rfl h
  | [x], _ => Exists.intro [] (Exists.intro x rfl)
  | x :: y :: ys, _ => by
    cases list_eq_append_singleton (y :: ys) (List.cons_ne_nil y ys) with
    | intro p hp =>
      cases hp with
      | intro j hj => exact Exists.intro (x :: p) (Exists.intro j (by rw [hj]; rfl))

/-- `getLast?` of `p ++ [j]` is `some j`. -/
theorem getLast?_append_singleton {alpha : Type} :
    forall (p : List alpha) (j : alpha), (p ++ [j]).getLast? = some j
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: ys, j => getLast?_append_singleton (y :: ys) j

/-- `dropLast` of `p ++ [j]` is `p`. -/
theorem dropLast_append_singleton {alpha : Type} :
    forall (p : List alpha) (j : alpha), (p ++ [j]).dropLast = p
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: ys, j => by
    show x :: ((y :: ys) ++ [j]).dropLast = x :: y :: ys
    rw [dropLast_append_singleton (y :: ys) j]

/-- The child number of a node (`0` at the root, `j + 1` for the `(j + 1)`-th child). -/
def childNo {A : RankedAlphabet} {t : RankedTree A} (u : Node t) : Nat :=
  match u.val.getLast? with
  | none => 0
  | some j => j + 1

/-- `childNo` of a path ending in `[j]` equals `j + 1`. -/
theorem childNo_of_append {A : RankedAlphabet} {t : RankedTree A} {u : Node t}
    {p : List Nat} {j : Nat} (h : u.val = p ++ [j]) : childNo u = j + 1 := by
  unfold childNo
  rw [h, getLast?_append_singleton]

/-- A node has child number `0` iff it is the root node. -/
theorem childNo_eq_zero_iff {A : RankedAlphabet} {t : RankedTree A} (u : Node t) :
    childNo u = 0 <-> u = rootNode t := by
  constructor
  . intro h
    cases hu : u.val with
    | nil => exact Node.ext (by rw [hu, rootNode_val])
    | cons x xs =>
      cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with
      | intro p hp =>
        cases hp with
        | intro j hj =>
          have hc : childNo u = j + 1 := childNo_of_append (hu.trans hj)
          rw [hc] at h
          exact absurd h (Nat.succ_ne_zero j)
  . intro h
    subst h
    unfold childNo
    rw [rootNode_val]
    rfl

/-- Relation `IsChild t j p c`: `c` is the `(j.val + 1)`-th child of `p` in `t`. -/
def IsChild {A : RankedAlphabet} (t : RankedTree A) (j : Fin A.maxRank)
    (p c : Node t) : Prop :=
  c.val = p.val ++ [j.val]

/-- Every node's child number is at most `A.maxRank`. -/
theorem childNo_le_maxRank {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    childNo u <= A.maxRank := by
  cases hu : u.val with
  | nil =>
    unfold childNo
    rw [hu]
    exact Nat.zero_le A.maxRank
  | cons x xs =>
    cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with
    | intro p hp =>
      cases hp with
      | intro j hj =>
        have hval : validPath t (p ++ [j]) = true := by
          rw [<- hj, <- hu]; exact u.property
        cases (validPath_append_singleton_iff t p j).mp hval with
        | intro hvp hjlt =>
          have hle := A.rank_le_maxRank (subtreeAt t p hvp).rootLabel
          rw [childNo_of_append (hu.trans hj)]
          omega

/-- If `IsChild t j p c`, then `childNo c = j.val + 1`. -/
theorem isChild_childNo {A : RankedAlphabet} {t : RankedTree A} {j : Fin A.maxRank}
    {p c : Node t} (h : IsChild t j p c) : childNo c = j.val + 1 :=
  childNo_of_append h

/-- A node `c` has child number `j.val + 1` iff it is the `(j.val + 1)`-th child of some parent. -/
theorem childNo_eq_succ_iff {A : RankedAlphabet} {t : RankedTree A} (j : Fin A.maxRank)
    (c : Node t) :
    childNo c = j.val + 1 <-> Exists fun p : Node t => IsChild t j p c := by
  constructor
  . intro h
    cases hc : c.val with
    | nil =>
      unfold childNo at h
      rw [hc] at h
      exact absurd h.symm (Nat.succ_ne_zero j.val)
    | cons x xs =>
      cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with
      | intro p hp =>
        cases hp with
        | intro j' hj' =>
          have hc' := childNo_of_append (hc.trans hj')
          rw [hc'] at h
          have hjeq : j' = j.val := Nat.succ.inj h
          subst hjeq
          have hval : validPath t (p ++ [j.val]) = true := by
            rw [<- hj', <- hc]; exact c.property
          exact Exists.intro (Subtype.mk p (validPath_prefix t p [j.val] hval))
            (by rw [IsChild, hc, hj'])
  . intro h
    cases h with
    | intro _ hp => exact isChild_childNo hp

/-- Both parent and child index are uniquely determined by a child node. -/
theorem parent_unique {A : RankedAlphabet} {t : RankedTree A}
    {j1 j2 : Fin A.maxRank} {p1 p2 c : Node t}
    (h1 : IsChild t j1 p1 c) (h2 : IsChild t j2 p2 c) :
    p1 = p2 /\ j1 = j2 := by
  have heq : p1.val ++ [j1.val] = p2.val ++ [j2.val] := h1.symm.trans h2
  have hpair := List.append_inj_left' heq rfl
  have hsing := List.append_inj_right' heq rfl
  exact And.intro (Node.ext hpair) (Fin.ext (List.cons.inj hsing).1)

/-- Computable child lookup `childNode? t u j`. -/
def childNode? {A : RankedAlphabet} (t : RankedTree A) (u : Node t)
    (j : Fin A.maxRank) : Option (Node t) :=
  if h : validPath t (u.val ++ [j.val]) = true then
    some (Subtype.mk (u.val ++ [j.val]) h)
  else
    none

/-- `childNode? t u j = some c` iff `IsChild t j u c`. -/
theorem childNode?_eq_some_iff {A : RankedAlphabet} (t : RankedTree A)
    (u c : Node t) (j : Fin A.maxRank) :
    childNode? t u j = some c <-> IsChild t j u c := by
  unfold childNode? IsChild
  by_cases hval : validPath t (u.val ++ [j.val]) = true
  . simp only [hval, dite_true, Option.some.injEq]
    exact Iff.intro (fun h => by rw [<- h]) (fun h => Node.ext h.symm)
  . simp only [hval]
    constructor
    . intro h; cases h
    . intro h
      have hv : validPath t (u.val ++ [j.val]) = true := by rw [<- h]; exact c.property
      exact absurd hv hval

/-- `childNode? t u j` succeeds iff `j.val < A.rank (nodeLabel t u)`. -/
theorem childNode?_isSome_iff {A : RankedAlphabet} (t : RankedTree A)
    (u : Node t) (j : Fin A.maxRank) :
    (Exists fun c : Node t => childNode? t u j = some c) <->
      j.val < A.rank (nodeLabel t u) := by
  constructor
  . intro h
    cases h with
    | intro c hc =>
      have his := (childNode?_eq_some_iff t u c j).mp hc
      have hv : validPath t (u.val ++ [j.val]) = true := by rw [<- his]; exact c.property
      exact (validPath_append_singleton t u.val u.property j.val).mp hv
  . intro hj
    have hv := (validPath_append_singleton t u.val u.property j.val).mpr hj
    exact Exists.intro (Subtype.mk (u.val ++ [j.val]) hv)
      ((childNode?_eq_some_iff t u _ j).mpr rfl)

/-- Computable parent lookup `parentNode? t u`. -/
def parentNode? {A : RankedAlphabet} (t : RankedTree A) (u : Node t) : Option (Node t) :=
  match u with
  | Subtype.mk [] _ => none
  | Subtype.mk (x :: xs) hp =>
    have hval : validPath t (x :: xs).dropLast = true := by
      cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with
      | intro p hpp =>
        cases hpp with
        | intro j hj =>
          rw [hj, dropLast_append_singleton]
          exact validPath_prefix t p [j] (by rw [<- hj]; exact hp)
    some (Subtype.mk (x :: xs).dropLast hval)

/-- `parentNode? t u = none` iff `u = rootNode t`. -/
theorem parentNode?_eq_none_iff {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    parentNode? t u = none <-> u = rootNode t := by
  cases u with
  | mk p hp =>
    cases p with
    | nil =>
      exact Iff.intro (fun _ => Node.ext (by rw [rootNode_val])) (fun _ => rfl)
    | cons x xs =>
      constructor
      . intro h; cases h
      . intro h
        have hnil : x :: xs = [] := by
          have := congrArg Subtype.val h
          rw [rootNode_val] at this
          exact this
        exact absurd hnil (List.cons_ne_nil x xs)

/-- `parentNode? t u = some p` iff `Exists j, IsChild t j p u`. -/
theorem parentNode?_eq_some_iff {A : RankedAlphabet} (t : RankedTree A) (u p : Node t) :
    parentNode? t u = some p <-> Exists fun j : Fin A.maxRank => IsChild t j p u := by
  cases u with
  | mk up hup =>
    cases up with
    | nil =>
      constructor
      . intro h; cases h
      . intro h
        cases h with
        | intro j hj =>
          unfold IsChild at hj
          cases p.val <;> simp at hj
    | cons x xs =>
      constructor
      . intro h
        have hpEq : Subtype.mk (x :: xs).dropLast _ = p := Option.some.inj h
        cases list_eq_append_singleton (x :: xs) (List.cons_ne_nil x xs) with
        | intro pre hpre =>
          cases hpre with
          | intro j hj =>
            have hpval : p.val = pre := by
              have hvalEq := congrArg Subtype.val hpEq
              dsimp only at hvalEq
              rw [hj, dropLast_append_singleton] at hvalEq
              exact hvalEq.symm
            have hv : validPath t (pre ++ [j]) = true := by rw [<- hj]; exact hup
            cases (validPath_append_singleton_iff t pre j).mp hv with
            | intro hpreV hjlt =>
              have hjmax : j < A.maxRank :=
                Nat.lt_of_lt_of_le hjlt (A.rank_le_maxRank (subtreeAt t pre hpreV).rootLabel)
              refine Exists.intro (Fin.mk j hjmax) ?_
              show x :: xs = p.val ++ [j]
              rw [hj, hpval]
      . intro h
        cases h with
        | intro j hj =>
          unfold parentNode?
          apply congrArg some
          apply Node.ext
          show (x :: xs).dropLast = p.val
          have heq : x :: xs = p.val ++ [j.val] := hj
          rw [heq, dropLast_append_singleton]

/-- Ancestor relation `u <= v` on nodes of `t`: `u.val` is a prefix of `v.val`. -/
def IsAncestor {A : RankedAlphabet} (t : RankedTree A) (u v : Node t) : Prop :=
  Exists fun suf : List Nat => v.val = u.val ++ suf

/-- `IsAncestor` is reflexive. -/
theorem isAncestor_refl {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    IsAncestor t u u :=
  Exists.intro [] (List.append_nil u.val).symm

/-- `IsAncestor` is transitive. -/
theorem isAncestor_trans {A : RankedAlphabet} {t : RankedTree A} {u v w : Node t}
    (h1 : IsAncestor t u v) (h2 : IsAncestor t v w) : IsAncestor t u w := by
  cases h1 with
  | intro s1 hs1 =>
    cases h2 with
    | intro s2 hs2 =>
      exact Exists.intro (s1 ++ s2) (by rw [hs2, hs1, List.append_assoc])

/-- `IsAncestor` is antisymmetric. -/
theorem isAncestor_antisymm {A : RankedAlphabet} {t : RankedTree A} {u v : Node t}
    (h1 : IsAncestor t u v) (h2 : IsAncestor t v u) : u = v := by
  cases h1 with
  | intro s1 hs1 =>
    cases h2 with
    | intro s2 hs2 =>
      have h1l : v.val.length = u.val.length + s1.length := by rw [hs1, List.length_append]
      have h2l : u.val.length = v.val.length + s2.length := by rw [hs2, List.length_append]
      have hs1nil : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact Node.ext (by rw [hs1, hs1nil, List.append_nil])

/-- The root node is an ancestor of every node in `t`. -/
theorem rootNode_isAncestor {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    IsAncestor t (rootNode t) u :=
  Exists.intro u.val (by rw [rootNode_val, List.nil_append])

/-- Every child relation witnesses an ancestor relation. -/
theorem isAncestor_of_isChild {A : RankedAlphabet} {t : RankedTree A} {j : Fin A.maxRank}
    {p c : Node t} (h : IsChild t j p c) : IsAncestor t p c :=
  Exists.intro [j.val] h

/-! ## Section 2: Preorder Traversal and Lexicographical `k`-Tuple Order -/

/-- Strict lexicographical order on node paths `List Nat` (identical to tree preorder). -/
def listLexLt : List Nat -> List Nat -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && listLexLt as bs)

/-- `listLexLt` is irreflexive. -/
theorem listLexLt_irrefl : forall p : List Nat, listLexLt p p = false
  | [] => rfl
  | _ :: as => by
    simp only [listLexLt, Nat.lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and]
    exact listLexLt_irrefl as

/-- `listLexLt` is transitive. -/
theorem listLexLt_trans : forall p q r : List Nat,
    listLexLt p q = true -> listLexLt q r = true -> listLexLt p r = true
  | [], [], _, h1, _ => by simp [listLexLt] at h1
  | [], _ :: _, [], _, h2 => by simp [listLexLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [listLexLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [listLexLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [listLexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 |-
    cases h1 with
    | inl hab =>
      cases h2 with
      | inl hbc => exact Or.inl (Nat.lt_trans hab hbc)
      | inr hbc => rw [<- hbc.1]; exact Or.inl hab
    | inr hab =>
      rw [hab.1]
      cases h2 with
      | inl hbc => exact Or.inl hbc
      | inr hbc =>
        rw [hbc.1]
        exact Or.inr (And.intro rfl (listLexLt_trans as bs cs hab.2 hbc.2))

/-- `listLexLt` is trichotomous. -/
theorem listLexLt_trichotomy : forall p q : List Nat,
    listLexLt p q = true \/ p = q \/ listLexLt q p = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: as, b :: bs => by
    cases Nat.lt_or_ge a b with
    | inl hab => exact Or.inl (by simp [listLexLt, hab])
    | inr hba =>
      cases Nat.lt_or_ge b a with
      | inl hlt => exact Or.inr (Or.inr (by simp [listLexLt, hlt]))
      | inr hle =>
        have heq : a = b := Nat.le_antisymm hle hba
        subst heq
        cases listLexLt_trichotomy as bs with
        | inl h1 => exact Or.inl (by simp [listLexLt, h1])
        | inr h23 =>
          cases h23 with
          | inl h2 => subst h2; exact Or.inr (Or.inl rfl)
          | inr h3 => exact Or.inr (Or.inr (by simp [listLexLt, h3]))

/-- `listLexLt` is asymmetric. -/
theorem listLexLt_asymm {p q : List Nat} (h1 : listLexLt p q = true) :
    listLexLt q p = false := by
  cases h2 : listLexLt q p with
  | false => rfl
  | true =>
    have hc := listLexLt_trans p q p h1 h2
    rw [listLexLt_irrefl p] at hc
    exact absurd hc (by decide)

/-- Strict preorder relation on nodes of `t`. -/
def NodeLt {A : RankedAlphabet} (t : RankedTree A) (u v : Node t) : Prop :=
  listLexLt u.val v.val = true

/-- `NodeLt` is irreflexive. -/
theorem nodeLt_irrefl {A : RankedAlphabet} {t : RankedTree A} (u : Node t) :
    Not (NodeLt t u u) := by
  unfold NodeLt; rw [listLexLt_irrefl]; decide

/-- `NodeLt` is transitive. -/
theorem nodeLt_trans {A : RankedAlphabet} {t : RankedTree A} {u v w : Node t}
    (h1 : NodeLt t u v) (h2 : NodeLt t v w) : NodeLt t u w :=
  listLexLt_trans u.val v.val w.val h1 h2

/-- `NodeLt` is trichotomous. -/
theorem nodeLt_trichotomy {A : RankedAlphabet} {t : RankedTree A} (u v : Node t) :
    NodeLt t u v \/ u = v \/ NodeLt t v u := by
  cases listLexLt_trichotomy u.val v.val with
  | inl h1 => exact Or.inl h1
  | inr h23 =>
    cases h23 with
    | inl h2 => exact Or.inr (Or.inl (Node.ext h2))
    | inr h3 => exact Or.inr (Or.inr h3)

/-- `NodeLt` is asymmetric. -/
theorem nodeLt_asymm {A : RankedAlphabet} {t : RankedTree A} {u v : Node t}
    (h : NodeLt t u v) : Not (NodeLt t v u) := by
  intro h2
  have hc := listLexLt_asymm h
  rw [h2] at hc
  exact absurd hc (by decide)

/-- Helper concatenating child preorder path lists for indices `i .. n - 1`. -/
def collectChildPaths (n : Nat) (f : Fin n -> List (List Nat)) :
    (i : Nat) -> i <= n -> List (List Nat)
  | i, _hi =>
    if hlt : i < n then
      (f (Fin.mk i hlt)).map (fun p => i :: p) ++ collectChildPaths n f (i + 1) hlt
    else
      []
termination_by i _ => n - i
decreasing_by omega

/-- Membership in `collectChildPaths`. -/
theorem mem_collectChildPaths_iff (n : Nat) (f : Fin n -> List (List Nat)) :
    forall (i : Nat) (hi : i <= n) (p : List Nat),
      Membership.mem (collectChildPaths n f i hi) p <->
        Exists fun j : Fin n => Exists fun rest : List Nat =>
          i <= j.val /\ p = j.val :: rest /\ Membership.mem (f j) rest
  | i, hi, p => by
    unfold collectChildPaths
    by_cases hlt : i < n
    . simp only [hlt, dite_true, List.mem_append, List.mem_map]
      have ih := mem_collectChildPaths_iff n f (i + 1) hlt p
      constructor
      . intro h
        cases h with
        | inl h1 =>
          cases h1 with
          | intro r hr =>
            exact Exists.intro (Fin.mk i hlt) (Exists.intro r
              (And.intro (Nat.le_refl i) (And.intro hr.2.symm hr.1)))
        | inr h2 =>
          cases ih.mp h2 with
          | intro j hj =>
            cases hj with
            | intro r hr =>
              exact Exists.intro j (Exists.intro r
                (And.intro (Nat.le_of_succ_le hr.1) hr.2))
      . intro h
        cases h with
        | intro j hj =>
          cases hj with
          | intro r hr =>
            cases Nat.eq_or_lt_of_le hr.1 with
            | inl heq =>
              have hjEq : j = Fin.mk i hlt := Fin.ext heq.symm
              subst hjEq
              exact Or.inl (Exists.intro r (And.intro hr.2.2 hr.2.1.symm))
            | inr hgt =>
              exact Or.inr (ih.mpr (Exists.intro j (Exists.intro r (And.intro hgt hr.2))))
    . simp only [hlt, dite_false, List.not_mem_nil, false_iff]
      intro h
      cases h with
      | intro j hj =>
        cases hj with
        | intro _ hr =>
          have hge : n <= i := Nat.le_of_not_lt hlt
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hge hr.1) j.isLt) (Nat.lt_irrefl n)
termination_by i _ _ => n - i
decreasing_by omega

/-- `collectChildPaths` is strictly sorted under `listLexLt` when every child list is. -/
theorem collectChildPaths_pairwise (n : Nat) (f : Fin n -> List (List Nat))
    (hf : forall j : Fin n, List.Pairwise (fun a b => listLexLt a b = true) (f j)) :
    forall (i : Nat) (hi : i <= n),
      List.Pairwise (fun a b => listLexLt a b = true) (collectChildPaths n f i hi)
  | i, _hi => by
    unfold collectChildPaths
    by_cases hlt : i < n
    . simp only [hlt, dite_true]
      apply List.pairwise_append.mpr
      refine And.intro ?_ (And.intro (collectChildPaths_pairwise n f hf (i + 1) hlt) ?_)
      . apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun {a b} hab => by simp [listLexLt, hab]) (hf (Fin.mk i hlt))
      . intro a ha b hb
        cases List.mem_map.mp ha with
        | intro ra hra =>
          cases (mem_collectChildPaths_iff n f (i + 1) hlt b).mp hb with
          | intro j hj =>
            cases hj with
            | intro rb hrb =>
              rw [<- hra.2, hrb.2.1]
              have hlt2 : i < j.val := hrb.1
              simp [listLexLt, hlt2]
    . simp only [hlt, dite_false]
      exact List.Pairwise.nil
termination_by i _ => n - i
decreasing_by omega

/-- Exact preorder listing of all valid paths in `t`. -/
def preorderPaths {A : RankedAlphabet} : RankedTree A -> List (List Nat)
  | .node lbl ch =>
    [] :: collectChildPaths (A.rank lbl) (fun j => preorderPaths (ch j)) 0 (Nat.zero_le _)

/-- A path `p` belongs to `preorderPaths t` iff `validPath t p = true`. -/
theorem mem_preorderPaths_iff {A : RankedAlphabet} :
    forall (t : RankedTree A) (p : List Nat),
      Membership.mem (preorderPaths t) p <-> validPath t p = true
  | .node _ _, [] => by simp [preorderPaths, validPath]
  | .node lbl ch, j :: rest => by
    simp only [preorderPaths, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl hnil => exact absurd hnil (List.cons_ne_nil j rest)
      | inr hchild =>
        cases (mem_collectChildPaths_iff (A.rank lbl) _ 0 (Nat.zero_le _) (j :: rest)).mp hchild with
        | intro k hk =>
          cases hk with
          | intro r hr =>
            have hcons := List.cons.inj hr.2.1
            have hjk : j = k.val := hcons.1
            have hrr : rest = r := hcons.2
            subst hjk; subst hrr
            simp only [validPath, k.isLt, dite_true]
            exact (mem_preorderPaths_iff (ch k) rest).mp hr.2.2
    . intro hv
      right
      cases validPath_cons_inv hv with
      | intro hj hrest =>
        apply (mem_collectChildPaths_iff (A.rank lbl) _ 0 (Nat.zero_le _) (j :: rest)).mpr
        exact Exists.intro (Fin.mk j hj) (Exists.intro rest
          (And.intro (Nat.zero_le j) (And.intro rfl ((mem_preorderPaths_iff (ch (Fin.mk j hj)) rest).mpr hrest))))

/-- `preorderPaths t` is strictly increasing under `listLexLt`. -/
theorem preorderPaths_pairwise_lex {A : RankedAlphabet} :
    forall t : RankedTree A,
      List.Pairwise (fun a b => listLexLt a b = true) (preorderPaths t)
  | .node lbl ch => by
    unfold preorderPaths
    apply List.pairwise_cons.mpr
    refine And.intro ?_ (collectChildPaths_pairwise (A.rank lbl) _
      (fun j => preorderPaths_pairwise_lex (ch j)) 0 (Nat.zero_le _))
    intro b hb
    cases (mem_collectChildPaths_iff (A.rank lbl) _ 0 (Nat.zero_le _) b).mp hb with
    | intro _ h1 =>
      cases h1 with
      | intro _ h2 => rw [h2.2.1]; rfl

/-- `preorderPaths t` is duplicate-free. -/
theorem preorderPaths_nodup {A : RankedAlphabet} (t : RankedTree A) :
    (preorderPaths t).Nodup :=
  List.Pairwise.imp (fun {a b} hab heq => by
    subst heq; rw [listLexLt_irrefl] at hab; exact absurd hab (by decide))
    (preorderPaths_pairwise_lex t)

/-- `preorderPaths t` is always nonempty. -/
theorem preorderPaths_length_pos {A : RankedAlphabet} :
    forall t : RankedTree A, 0 < (preorderPaths t).length
  | .node _ _ => Nat.zero_lt_succ _

/-- Number of nodes in `t`. -/
def numNodes {A : RankedAlphabet} (t : RankedTree A) : Nat :=
  (preorderPaths t).length

/-- Every ranked tree has at least one node (`0 < numNodes t`). -/
theorem numNodes_pos {A : RankedAlphabet} (t : RankedTree A) : 0 < numNodes t :=
  preorderPaths_length_pos t

/-- Index of `target` in a list of paths (`0` if absent). -/
def indexOfPath (target : List Nat) : List (List Nat) -> Nat
  | [] => 0
  | p :: ps => if p = target then 0 else indexOfPath target ps + 1

/-- If `target` is in `ps`, `indexOfPath target ps < ps.length` and `ps[idx] = target`. -/
theorem indexOfPath_spec : forall (target : List Nat) (ps : List (List Nat)),
    Membership.mem ps target ->
      Exists fun hlt : indexOfPath target ps < ps.length =>
        ps[indexOfPath target ps]'hlt = target
  | _, [], h => absurd h List.not_mem_nil
  | target, p :: ps, h => by
    unfold indexOfPath
    by_cases heq : p = target
    . simp only [heq, ite_true]
      exact Exists.intro (Nat.zero_lt_succ ps.length) rfl
    . simp only [heq, ite_false]
      have htail : Membership.mem ps target := by
        cases List.mem_cons.mp h with
        | inl h1 => exact absurd h1.symm heq
        | inr h2 => exact h2
      cases indexOfPath_spec target ps htail with
      | intro hlt hget => exact Exists.intro (Nat.succ_lt_succ hlt) hget

/-- In a strictly `listLexLt`-sorted list, earlier indices are strictly smaller. -/
theorem pairwise_getElem_lt : forall (ps : List (List Nat))
    (_hpw : List.Pairwise (fun a b => listLexLt a b = true) ps)
    (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
    i < j -> listLexLt (ps[i]'hi) (ps[j]'hj) = true
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: ps, hpw, 0, j + 1, _, hj, _ =>
    (List.pairwise_cons.mp hpw).1 (ps[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
  | _ :: ps, hpw, i + 1, j + 1, hi, hj, hij =>
    pairwise_getElem_lt ps (List.pairwise_cons.mp hpw).2 i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
  | _ :: _, _, _, 0, _, _, hij => absurd hij (Nat.not_lt_zero _)

/-- The 0-based preorder index of node `u` in `t`. -/
def preorderIdx {A : RankedAlphabet} (t : RankedTree A) (u : Node t) : Nat :=
  indexOfPath u.val (preorderPaths t)

/-- `preorderIdx t u < numNodes t`. -/
theorem preorderIdx_lt {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    preorderIdx t u < numNodes t :=
  (indexOfPath_spec u.val (preorderPaths t) ((mem_preorderPaths_iff t u.val).mpr u.property)).1

/-- Looking up `preorderIdx t u` in `preorderPaths t` recovers `u.val`. -/
theorem preorderPaths_get_preorderIdx {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    (preorderPaths t)[preorderIdx t u]'(preorderIdx_lt t u) = u.val :=
  (indexOfPath_spec u.val (preorderPaths t) ((mem_preorderPaths_iff t u.val).mpr u.property)).2

/-- `NodeLt t u v <-> preorderIdx t u < preorderIdx t v`. -/
theorem nodeLt_iff_preorderIdx_lt {A : RankedAlphabet} (t : RankedTree A) (u v : Node t) :
    NodeLt t u v <-> preorderIdx t u < preorderIdx t v := by
  have hu := preorderIdx_lt t u
  have hv := preorderIdx_lt t v
  have hgu := preorderPaths_get_preorderIdx t u
  have hgv := preorderPaths_get_preorderIdx t v
  constructor
  . intro hlt
    cases Nat.lt_or_ge (preorderIdx t u) (preorderIdx t v) with
    | inl h => exact h
    | inr hge =>
      cases Nat.lt_or_ge (preorderIdx t v) (preorderIdx t u) with
      | inl hvu =>
        have hback := pairwise_getElem_lt (preorderPaths t) (preorderPaths_pairwise_lex t)
          (preorderIdx t v) (preorderIdx t u) hv hu hvu
        rw [hgv, hgu] at hback
        exact absurd hback (nodeLt_asymm hlt)
      | inr huv =>
        have heqIdx : preorderIdx t u = preorderIdx t v := Nat.le_antisymm huv hge
        have heqVal : u.val = v.val := by rw [<- hgu, <- hgv]; congr 1
        have huvEq : u = v := Node.ext heqVal
        subst huvEq
        exact absurd hlt (nodeLt_irrefl u)
  . intro hidx
    have hpw := pairwise_getElem_lt (preorderPaths t) (preorderPaths_pairwise_lex t)
      (preorderIdx t u) (preorderIdx t v) hu hv hidx
    rw [hgu, hgv] at hpw
    exact hpw

/-- `preorderIdx t u = 0` iff `u = rootNode t`. -/
theorem preorderIdx_eq_zero_iff {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    preorderIdx t u = 0 <-> u = rootNode t := by
  cases t with
  | node lbl ch =>
    constructor
    . intro h0
      have hget := preorderPaths_get_preorderIdx (.node lbl ch) u
      have h0' : (preorderPaths (.node lbl ch))[0]'(preorderPaths_length_pos _) = u.val := by
        simpa [h0] using hget
      exact Node.ext h0'.symm
    . intro hroot
      subst hroot
      unfold preorderIdx preorderPaths
      rw [rootNode_val]
      simp [indexOfPath]

/-- Injectivity of `preorderIdx t`. -/
theorem preorderIdx_inj {A : RankedAlphabet} (t : RankedTree A) {u v : Node t}
    (h : preorderIdx t u = preorderIdx t v) : u = v := by
  cases nodeLt_trichotomy u v with
  | inl h1 => have := (nodeLt_iff_preorderIdx_lt t u v).mp h1; omega
  | inr h23 =>
    cases h23 with
    | inl h2 => exact h2
    | inr h3 => have := (nodeLt_iff_preorderIdx_lt t v u).mp h3; omega

/-- The `i`-th node of `t` in preorder (`i < numNodes t`). -/
def nodeOfIdx {A : RankedAlphabet} (t : RankedTree A) (i : Nat)
    (hi : i < numNodes t) : Node t :=
  Subtype.mk ((preorderPaths t)[i]'hi)
    ((mem_preorderPaths_iff t _).mp (List.getElem_mem hi))

/-- `preorderIdx t (nodeOfIdx t i hi) = i`. -/
theorem preorderIdx_nodeOfIdx {A : RankedAlphabet} (t : RankedTree A) (i : Nat)
    (hi : i < numNodes t) : preorderIdx t (nodeOfIdx t i hi) = i := by
  have hj := preorderIdx_lt t (nodeOfIdx t i hi)
  have hget : (preorderPaths t)[preorderIdx t (nodeOfIdx t i hi)]'hj =
      (preorderPaths t)[i]'hi := preorderPaths_get_preorderIdx t (nodeOfIdx t i hi)
  cases Nat.lt_or_ge (preorderIdx t (nodeOfIdx t i hi)) i with
  | inl hlt =>
    have hc := pairwise_getElem_lt (preorderPaths t) (preorderPaths_pairwise_lex t) _ _ hj hi hlt
    rw [hget, listLexLt_irrefl] at hc
    exact absurd hc (by decide)
  | inr hge =>
    cases Nat.lt_or_ge i (preorderIdx t (nodeOfIdx t i hi)) with
    | inl hgt =>
      have hc := pairwise_getElem_lt (preorderPaths t) (preorderPaths_pairwise_lex t) _ _ hi hj hgt
      rw [hget, listLexLt_irrefl] at hc
      exact absurd hc (by decide)
    | inr hle => exact Nat.le_antisymm hle hge

/-- Structural preorder successor path on a ranked tree `t`. -/
def preorderSuccPath {A : RankedAlphabet} : RankedTree A -> List Nat -> Option (List Nat)
  | .node lbl _, [] => if 0 < A.rank lbl then some [0] else none
  | .node lbl ch, j :: rest =>
    if h : j < A.rank lbl then
      match preorderSuccPath (ch (Fin.mk j h)) rest with
      | some rest' => some (j :: rest')
      | none => if j + 1 < A.rank lbl then some [j + 1] else none
    else
      none

/-- `preorderSuccPath` always outputs a valid path in `t`. -/
theorem preorderSuccPath_valid {A : RankedAlphabet} :
    forall (t : RankedTree A) (p q : List Nat),
      preorderSuccPath t p = some q -> validPath t q = true
  | .node lbl ch, [], q, h => by
    unfold preorderSuccPath at h
    by_cases h0 : 0 < A.rank lbl
    . simp only [h0, ite_true, Option.some.injEq] at h
      subst h
      simp only [validPath, h0, dite_true]
      exact validPath_nil (ch (Fin.mk 0 h0))
    . simp only [h0, ite_false] at h; cases h
  | .node lbl ch, j :: rest, q, h => by
    unfold preorderSuccPath at h
    by_cases hj : j < A.rank lbl
    . simp only [hj, dite_true] at h
      cases hs : preorderSuccPath (ch (Fin.mk j hj)) rest with
      | some rest' =>
        simp only [hs, Option.some.injEq] at h
        subst h
        simp only [validPath, hj, dite_true]
        exact preorderSuccPath_valid (ch (Fin.mk j hj)) rest rest' hs
      | none =>
        simp only [hs] at h
        by_cases hj1 : j + 1 < A.rank lbl
        . simp only [hj1, ite_true, Option.some.injEq] at h
          subst h
          simp only [validPath, hj1, dite_true]
          exact validPath_nil (ch (Fin.mk (j + 1) hj1))
        . simp only [hj1, ite_false] at h; cases h
    . simp only [hj, dite_false] at h; cases h

/-- `preorderSuccPath` always produces a strictly greater path under `listLexLt`. -/
theorem preorderSuccPath_gt {A : RankedAlphabet} :
    forall (t : RankedTree A) (p q : List Nat),
      preorderSuccPath t p = some q -> listLexLt p q = true
  | .node lbl _, [], q, h => by
    unfold preorderSuccPath at h
    by_cases h0 : 0 < A.rank lbl
    . simp only [h0, ite_true, Option.some.injEq] at h
      subst h; rfl
    . simp only [h0, ite_false] at h; cases h
  | .node lbl ch, j :: rest, q, h => by
    unfold preorderSuccPath at h
    by_cases hj : j < A.rank lbl
    . simp only [hj, dite_true] at h
      cases hs : preorderSuccPath (ch (Fin.mk j hj)) rest with
      | some rest' =>
        simp only [hs, Option.some.injEq] at h
        subst h
        have ih := preorderSuccPath_gt (ch (Fin.mk j hj)) rest rest' hs
        simp [listLexLt, ih]
      | none =>
        simp only [hs] at h
        by_cases hj1 : j + 1 < A.rank lbl
        . simp only [hj1, ite_true, Option.some.injEq] at h
          subst h
          have hlt : j < j + 1 := Nat.lt_succ_self j
          simp [listLexLt, hlt]
        . simp only [hj1, ite_false] at h; cases h
    . simp only [hj, dite_false] at h; cases h

/-- `preorderSuccPath` is minimal among all valid paths strictly greater than `p`. -/
theorem preorderSuccPath_minimal {A : RankedAlphabet} :
    forall (t : RankedTree A) (p w : List Nat),
      validPath t p = true -> validPath t w = true -> listLexLt p w = true ->
        Exists fun q : List Nat =>
          preorderSuccPath t p = some q /\ (w = q \/ listLexLt q w = true)
  | .node lbl ch, [], [], _, _, hlt => by simp [listLexLt] at hlt
  | .node lbl ch, [], k :: ks, _, hw, _ => by
    cases validPath_cons_inv hw with
    | intro hk _ =>
      have h0 : 0 < A.rank lbl := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
      refine Exists.intro [0] (And.intro (by simp [preorderSuccPath, h0]) ?_)
      cases k with
      | zero =>
        cases ks with
        | nil => exact Or.inl rfl
        | cons _ _ => exact Or.inr (by simp [listLexLt])
      | succ k' => exact Or.inr (by simp [listLexLt])
  | .node lbl ch, _ :: _, [], _, _, hlt => by simp [listLexLt] at hlt
  | .node lbl ch, j :: rest, k :: ks, hp, hw, hlt => by
    cases validPath_cons_inv hp with
    | intro hj hrest =>
      cases validPath_cons_inv hw with
      | intro hk hks =>
        simp only [listLexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
        cases hlt with
        | inl hjk =>
          cases hs : preorderSuccPath (ch (Fin.mk j hj)) rest with
          | some rest' =>
            refine Exists.intro (j :: rest') (And.intro ?_ ?_)
            . simp [preorderSuccPath, hj, hs]
            . exact Or.inr (by simp [listLexLt, hjk])
          | none =>
            have hj1 : j + 1 < A.rank lbl := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjk) hk
            refine Exists.intro [j + 1] (And.intro (by simp [preorderSuccPath, hj, hs, hj1]) ?_)
            cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with
            | inl hkeq =>
              subst hkeq
              cases ks with
              | nil => exact Or.inl rfl
              | cons _ _ => exact Or.inr (by simp [listLexLt])
            | inr hkgt => exact Or.inr (by simp [listLexLt, hkgt])
        | inr heq =>
          have hjk : j = k := heq.1
          subst hjk
          cases preorderSuccPath_minimal (ch (Fin.mk j hj)) rest ks hrest hks heq.2 with
          | intro rest' hrest' =>
            refine Exists.intro (j :: rest') (And.intro (by simp [preorderSuccPath, hj, hrest'.1]) ?_)
            cases hrest'.2 with
            | inl hke => exact Or.inl (by rw [hke])
            | inr hlt' => exact Or.inr (by simp [listLexLt, hlt'])

/-- Helper extracting `Node t` from `preorderSuccPath`. -/
def preorderSuccAux {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    (opt : Option (List Nat)) -> preorderSuccPath t u.val = opt -> Option (Node t)
  | none, _ => none
  | some q, h => some (Subtype.mk q (preorderSuccPath_valid t u.val q h))

/-- Tree-walking preorder successor `preorderSucc t u` (Section 2, p. 4). -/
def preorderSucc {A : RankedAlphabet} (t : RankedTree A) (u : Node t) : Option (Node t) :=
  preorderSuccAux t u (preorderSuccPath t u.val) rfl

/-- Exact path correspondence helper for `preorderSuccAux`. -/
theorem preorderSuccAux_eq_some_iff {A : RankedAlphabet} (t : RankedTree A) (u v : Node t) :
    forall (opt : Option (List Nat)) (h : preorderSuccPath t u.val = opt),
      preorderSuccAux t u opt h = some v <-> opt = some v.val
  | none, _ => Iff.intro (fun h => by cases h) (fun h => by cases h)
  | some q, h => by
    unfold preorderSuccAux
    constructor
    . intro h1
      have hqv : Subtype.mk q (preorderSuccPath_valid t u.val q h) = v := Option.some.inj h1
      rw [<- hqv]
    . intro h1
      have hqv : q = v.val := Option.some.inj h1
      apply congrArg some
      exact Node.ext hqv

/-- Exact path correspondence for `preorderSucc`. -/
theorem preorderSucc_eq_some_iff_path {A : RankedAlphabet} (t : RankedTree A) (u v : Node t) :
    preorderSucc t u = some v <-> preorderSuccPath t u.val = some v.val :=
  preorderSuccAux_eq_some_iff t u v (preorderSuccPath t u.val) rfl

/-- `preorderSucc t u = some v` implies `NodeLt t u v`. -/
theorem preorderSucc_gt {A : RankedAlphabet} (t : RankedTree A) {u v : Node t}
    (h : preorderSucc t u = some v) : NodeLt t u v :=
  preorderSuccPath_gt t u.val v.val ((preorderSucc_eq_some_iff_path t u v).mp h)

/-- `preorderSucc t u` is the exact immediate successor under `NodeLt`. -/
theorem preorderSucc_minimal {A : RankedAlphabet} (t : RankedTree A) {u w : Node t}
    (hlt : NodeLt t u w) :
    Exists fun v : Node t => preorderSucc t u = some v /\ (w = v \/ NodeLt t v w) := by
  cases preorderSuccPath_minimal t u.val w.val u.property w.property hlt with
  | intro q hq =>
    have hvalid := preorderSuccPath_valid t u.val q hq.1
    refine Exists.intro (Subtype.mk q hvalid)
      (And.intro ((preorderSucc_eq_some_iff_path t u _).mpr hq.1) ?_)
    cases hq.2 with
    | inl heq => exact Or.inl (Node.ext heq)
    | inr hlt' => exact Or.inr hlt'

/-- `preorderSucc t u = some v` iff `preorderIdx t v = preorderIdx t u + 1`. -/
theorem preorderSucc_eq_some_iff_idx {A : RankedAlphabet} (t : RankedTree A) (u v : Node t) :
    preorderSucc t u = some v <-> preorderIdx t v = preorderIdx t u + 1 := by
  constructor
  . intro h
    have hlt := (nodeLt_iff_preorderIdx_lt t u v).mp (preorderSucc_gt t h)
    have hltN : preorderIdx t u + 1 < numNodes t := Nat.lt_of_le_of_lt hlt (preorderIdx_lt t v)
    let w := nodeOfIdx t (preorderIdx t u + 1) hltN
    have hwidx : preorderIdx t w = preorderIdx t u + 1 := preorderIdx_nodeOfIdx t _ hltN
    have huw : NodeLt t u w := (nodeLt_iff_preorderIdx_lt t u w).mpr (by omega)
    cases preorderSucc_minimal t huw with
    | intro v' hv' =>
      rw [h] at hv'
      have hveq : v' = v := Option.some.inj hv'.1.symm
      rw [hveq] at hv'
      cases hv'.2 with
      | inl heq => rw [<- heq]; exact hwidx
      | inr hvw => have := (nodeLt_iff_preorderIdx_lt t v w).mp hvw; omega
  . intro hidx
    have huw : NodeLt t u v := (nodeLt_iff_preorderIdx_lt t u v).mpr (by omega)
    cases preorderSucc_minimal t huw with
    | intro v' hv' =>
      have hlt' := (nodeLt_iff_preorderIdx_lt t u v').mp (preorderSucc_gt t hv'.1)
      cases hv'.2 with
      | inl heq => subst heq; exact hv'.1
      | inr hvv' => have := (nodeLt_iff_preorderIdx_lt t v' v).mp hvv'; omega

/-- `preorderSucc t u = none` iff `preorderIdx t u + 1 = numNodes t`. -/
theorem preorderSucc_eq_none_iff_idx {A : RankedAlphabet} (t : RankedTree A) (u : Node t) :
    preorderSucc t u = none <-> preorderIdx t u + 1 = numNodes t := by
  have hlt := preorderIdx_lt t u
  constructor
  . intro hnone
    cases Nat.lt_or_ge (preorderIdx t u + 1) (numNodes t) with
    | inl hnext =>
      let w := nodeOfIdx t (preorderIdx t u + 1) hnext
      have hsome := (preorderSucc_eq_some_iff_idx t u w).mpr (preorderIdx_nodeOfIdx t _ hnext)
      rw [hnone] at hsome
      cases hsome
    | inr hge => omega
  . intro hlast
    cases hs : preorderSucc t u with
    | none => rfl
    | some v =>
      have hv := (preorderSucc_eq_some_iff_idx t u v).mp hs
      have hvlt := preorderIdx_lt t v
      omega

/-- Ascent-only tree-walking successor path (exiting the subtree of `p` to the next right sibling
of an ancestor, or `none` at the root). -/
def ascendSuccPath {A : RankedAlphabet} : RankedTree A -> List Nat -> Option (List Nat)
  | .node _ _, [] => none
  | .node lbl ch, j :: rest =>
    if h : j < A.rank lbl then
      match ascendSuccPath (ch (Fin.mk j h)) rest with
      | some rest' => some (j :: rest')
      | none => if j + 1 < A.rank lbl then some [j + 1] else none
    else
      none

/-- Tree-walking step 1: if `u` has children (`0 < rank(label u)`), `preorderSuccPath` moves
to child `0` (`u.val ++ [0]`). -/
theorem preorderSuccPath_of_hasChild {A : RankedAlphabet} :
    forall (t : RankedTree A) (p : List Nat) (hp : validPath t p = true),
      0 < A.rank (subtreeAt t p hp).rootLabel ->
      preorderSuccPath t p = some (p ++ [0])
  | .node lbl _, [], _, h0 => by
    simp only [subtreeAt, RankedTree.rootLabel] at h0
    simp only [preorderSuccPath, h0, ite_true, List.nil_append]
  | .node lbl ch, j :: rest, hp, h0 => by
    cases validPath_cons_inv hp with
    | intro hj hrest =>
      have ih := preorderSuccPath_of_hasChild (ch (Fin.mk j hj)) rest hrest h0
      simp only [preorderSuccPath, hj, dite_true, ih, List.cons_append]

/-- Tree-walking step 2: at a leaf (`rank(label u) = 0`), `preorderSuccPath` coincides with
`ascendSuccPath`. -/
theorem preorderSuccPath_of_leaf {A : RankedAlphabet} :
    forall (t : RankedTree A) (p : List Nat) (hp : validPath t p = true),
      A.rank (subtreeAt t p hp).rootLabel = 0 ->
      preorderSuccPath t p = ascendSuccPath t p
  | .node lbl _, [], _, h0 => by
    simp only [subtreeAt, RankedTree.rootLabel] at h0
    have hnot : Not (0 < A.rank lbl) := by omega
    simp only [preorderSuccPath, ascendSuccPath, hnot, ite_false]
  | .node lbl ch, j :: rest, hp, h0 => by
    cases validPath_cons_inv hp with
    | intro hj hrest =>
      have ih := preorderSuccPath_of_leaf (ch (Fin.mk j hj)) rest hrest h0
      simp only [preorderSuccPath, ascendSuccPath, hj, dite_true, ih]

/-- Tree-walking step 3: ascending from child `j` of `pre` either moves to sibling `j + 1`
(when `j + 1 < rank(pre)`) or continues ascending from `pre` (when `j` is the last child). -/
theorem ascendSuccPath_append_singleton {A : RankedAlphabet} :
    forall (t : RankedTree A) (pre : List Nat) (hpre : validPath t pre = true) (j : Nat),
      j < A.rank (subtreeAt t pre hpre).rootLabel ->
      ascendSuccPath t (pre ++ [j]) =
        if j + 1 < A.rank (subtreeAt t pre hpre).rootLabel then
          some (pre ++ [j + 1])
        else
          ascendSuccPath t pre
  | .node lbl ch, [], _, j, hj => by
    simp only [subtreeAt, RankedTree.rootLabel] at hj |-
    simp only [List.nil_append, ascendSuccPath, hj, dite_true]
    have hnil : ascendSuccPath (ch (Fin.mk j hj)) [] = none := by
      cases ch (Fin.mk j hj); rfl
    rw [hnil]
    rfl
  | .node lbl ch, i :: rest, hpre, j, hj => by
    cases validPath_cons_inv hpre with
    | intro hi hrest =>
      have ih := ascendSuccPath_append_singleton (ch (Fin.mk i hi)) rest hrest j hj
      have hsub : subtreeAt (.node lbl ch) (i :: rest) hpre =
          subtreeAt (ch (Fin.mk i hi)) rest hrest := rfl
      rw [hsub]
      simp only [List.cons_append, ascendSuccPath, hi, dite_true, ih]
      by_cases hj1 : j + 1 < A.rank (subtreeAt (ch (Fin.mk i hi)) rest hrest).rootLabel
      . simp only [hj1, ite_true]
      . simp only [hj1, ite_false]

/-- Base-`N` strict inequality helper for lexicographical rank arithmetic. -/
theorem nat_base_lt_iff {N x y a b : Nat} (ha : a < N) (hb : b < N) :
    x * N + a < y * N + b <-> x < y \/ (x = y /\ a < b) := by
  constructor
  . intro h
    cases Nat.lt_or_ge x y with
    | inl hxy => exact Or.inl hxy
    | inr hyx =>
      cases Nat.lt_or_ge y x with
      | inl hgt =>
        have hmul : (y + 1) * N <= x * N := Nat.mul_le_mul_right N hgt
        rw [Nat.succ_mul] at hmul
        omega
      | inr hle =>
        have heq : x = y := Nat.le_antisymm hle hyx
        subst heq
        exact Or.inr (And.intro rfl (by omega))
  . intro h
    cases h with
    | inl hxy =>
      have hmul : (x + 1) * N <= y * N := Nat.mul_le_mul_right N hxy
      rw [Nat.succ_mul] at hmul
      omega
    | inr heq =>
      rw [heq.1]
      omega

/-- Base-`N` equality helper for lexicographical rank arithmetic. -/
theorem nat_base_eq_iff {N x y a b : Nat} (ha : a < N) (hb : b < N) :
    x * N + a = y * N + b <-> x = y /\ a = b := by
  constructor
  . intro h
    cases Nat.lt_or_ge x y with
    | inl hlt =>
      have := (nat_base_lt_iff ha hb).mpr (Or.inl hlt)
      omega
    | inr hge =>
      cases Nat.lt_or_ge y x with
      | inl hgt =>
        have := (nat_base_lt_iff hb ha).mpr (Or.inl hgt)
        omega
      | inr hle =>
        have hxy : x = y := Nat.le_antisymm hle hge
        subst hxy
        exact And.intro rfl (by omega)
  . intro h
    rw [h.1, h.2]

/-- Strict lexicographical order on `k`-tuples of nodes of `t`. -/
def TupleLt {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u v : Fin k -> Node t) : Prop :=
  Exists fun i : Fin k =>
    (forall j : Fin k, j.val < i.val -> u j = v j) /\ NodeLt t (u i) (v i)

/-- Base-`N` prefix rank of the first `m <= k` coordinates of a `k`-tuple. -/
def tupleRankAux {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) : (m : Nat) -> m <= k -> Nat
  | 0, _ => 0
  | m + 1, hm =>
    tupleRankAux t u m (Nat.le_of_succ_le hm) * numNodes t +
      preorderIdx t (u (Fin.mk m hm))

/-- Base-`N` lexicographical rank of a `k`-tuple of nodes of `t`. -/
def tupleRank {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) : Nat :=
  tupleRankAux t u k (Nat.le_refl k)

/-- `tupleRankAux t u m hm < (numNodes t) ^ m`. -/
theorem tupleRankAux_lt {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) :
    forall (m : Nat) (hm : m <= k), tupleRankAux t u m hm < (numNodes t) ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, hm => by
    unfold tupleRankAux
    have ih := tupleRankAux_lt t u m (Nat.le_of_succ_le hm)
    have hidx := preorderIdx_lt t (u (Fin.mk m hm))
    rw [Nat.pow_succ]
    have hmul : (tupleRankAux t u m (Nat.le_of_succ_le hm) + 1) * numNodes t <=
        (numNodes t) ^ m * numNodes t := Nat.mul_le_mul_right _ ih
    rw [Nat.succ_mul] at hmul
    omega

/-- `tupleRank t u < (numNodes t) ^ k`. -/
theorem tupleRank_lt {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) : tupleRank t u < (numNodes t) ^ k :=
  tupleRankAux_lt t u k (Nat.le_refl k)

/-- Equality of `tupleRankAux` at prefix `m` iff all coordinates `< m` agree. -/
theorem tupleRankAux_eq_iff {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u v : Fin k -> Node t) :
    forall (m : Nat) (hm : m <= k),
      tupleRankAux t u m hm = tupleRankAux t v m hm <->
        forall j : Fin k, j.val < m -> u j = v j
  | 0, _ => Iff.intro (fun _ j hj => absurd hj (Nat.not_lt_zero _)) (fun _ => rfl)
  | m + 1, hm => by
    unfold tupleRankAux
    rw [nat_base_eq_iff (preorderIdx_lt t _) (preorderIdx_lt t _)]
    have ih := tupleRankAux_eq_iff t u v m (Nat.le_of_succ_le hm)
    constructor
    . intro h j hj
      cases Nat.lt_or_ge j.val m with
      | inl hlt => exact ih.mp h.1 j hlt
      | inr hge =>
        have hjeq : j = Fin.mk m hm := Fin.ext (by dsimp only; omega)
        subst hjeq
        exact preorderIdx_inj t h.2
    . intro hall
      exact And.intro (ih.mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj)))
        (by rw [hall (Fin.mk m hm) (Nat.lt_succ_self m)])

/-- Strict inequality of `tupleRankAux` at prefix `m` matches lexicographical order on `< m`. -/
theorem tupleRankAux_lt_iff {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u v : Fin k -> Node t) :
    forall (m : Nat) (hm : m <= k),
      tupleRankAux t u m hm < tupleRankAux t v m hm <->
        Exists fun i : Fin k => i.val < m /\
          (forall j : Fin k, j.val < i.val -> u j = v j) /\ NodeLt t (u i) (v i)
  | 0, _ =>
    Iff.intro (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => by cases h with | intro _ hi => exact absurd hi.1 (Nat.not_lt_zero _))
  | m + 1, hm => by
    unfold tupleRankAux
    rw [nat_base_lt_iff (preorderIdx_lt t _) (preorderIdx_lt t _)]
    have ihLt := tupleRankAux_lt_iff t u v m (Nat.le_of_succ_le hm)
    have ihEq := tupleRankAux_eq_iff t u v m (Nat.le_of_succ_le hm)
    constructor
    . intro h
      cases h with
      | inl hpre =>
        cases ihLt.mp hpre with
        | intro i hi => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)
      | inr hcur =>
        exact Exists.intro (Fin.mk m hm)
          (And.intro (Nat.lt_succ_self m)
            (And.intro (ihEq.mp hcur.1) ((nodeLt_iff_preorderIdx_lt t _ _).mpr hcur.2)))
    . intro h
      cases h with
      | intro i hi =>
        cases Nat.lt_or_ge i.val m with
        | inl hilt => exact Or.inl (ihLt.mpr (Exists.intro i (And.intro hilt hi.2)))
        | inr hige =>
          have hieq : i = Fin.mk m hm := Fin.ext (by dsimp only; omega)
          subst hieq
          exact Or.inr (And.intro (ihEq.mpr hi.2.1) ((nodeLt_iff_preorderIdx_lt t _ _).mp hi.2.2))

/-- `TupleLt t u v <-> tupleRank t u < tupleRank t v`. -/
theorem tupleLt_iff_tupleRank_lt {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u v : Fin k -> Node t) :
    TupleLt t u v <-> tupleRank t u < tupleRank t v := by
  unfold tupleRank
  rw [tupleRankAux_lt_iff t u v k (Nat.le_refl k)]
  constructor
  . intro h; cases h with | intro i hi => exact Exists.intro i (And.intro i.isLt hi)
  . intro h; cases h with | intro i hi => exact Exists.intro i hi.2

/-- Injectivity of `tupleRank`. -/
theorem tupleRank_inj {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    {u v : Fin k -> Node t} (h : tupleRank t u = tupleRank t v) : u = v := by
  funext j
  exact (tupleRankAux_eq_iff t u v k (Nat.le_refl k)).mp h j j.isLt

/-- `TupleLt` is irreflexive. -/
theorem tupleLt_irrefl {A : RankedAlphabet} {t : RankedTree A} {k : Nat}
    (u : Fin k -> Node t) : Not (TupleLt t u u) := by
  rw [tupleLt_iff_tupleRank_lt]; exact Nat.lt_irrefl _

/-- `TupleLt` is transitive. -/
theorem tupleLt_trans {A : RankedAlphabet} {t : RankedTree A} {k : Nat}
    {u v w : Fin k -> Node t} (h1 : TupleLt t u v) (h2 : TupleLt t v w) : TupleLt t u w := by
  rw [tupleLt_iff_tupleRank_lt] at h1 h2 |-
  exact Nat.lt_trans h1 h2

/-- `TupleLt` is trichotomous. -/
theorem tupleLt_trichotomy {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u v : Fin k -> Node t) : TupleLt t u v \/ u = v \/ TupleLt t v u := by
  cases Nat.lt_or_ge (tupleRank t u) (tupleRank t v) with
  | inl hlt => exact Or.inl ((tupleLt_iff_tupleRank_lt t u v).mpr hlt)
  | inr hge =>
    cases Nat.lt_or_ge (tupleRank t v) (tupleRank t u) with
    | inl hgt => exact Or.inr (Or.inr ((tupleLt_iff_tupleRank_lt t v u).mpr hgt))
    | inr hle => exact Or.inr (Or.inl (tupleRank_inj t (Nat.le_antisymm hle hge)))

/-- The all-root `k`-tuple `(root, ..., root)`. -/
def rootTuple {A : RankedAlphabet} (t : RankedTree A) (k : Nat) : Fin k -> Node t :=
  fun _ => rootNode t

/-- `tupleRank t (rootTuple t k) = 0`. -/
theorem tupleRank_rootTuple {A : RankedAlphabet} (t : RankedTree A) (k : Nat) :
    tupleRank t (rootTuple t k) = 0 := by
  suffices forall (m : Nat) (hm : m <= k), tupleRankAux t (rootTuple t k) m hm = 0 by
    exact this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero => rfl
  | succ m' ih =>
    unfold tupleRankAux
    have hrt : preorderIdx t (rootTuple t k (Fin.mk m' hm)) = 0 :=
      (preorderIdx_eq_zero_iff t _).mpr rfl
    rw [ih (Nat.le_of_succ_le hm), hrt]
    simp

/-- Right-to-left carry-propagating lexicographical successor on `k`-tuples (Section 4, pp. 9-10). -/
def tupleLexSuccAux {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) : (m : Nat) -> m <= k -> Option (Fin k -> Node t)
  | 0, _ => none
  | m + 1, hm =>
    match preorderSucc t (u (Fin.mk m hm)) with
    | some w =>
      some (fun j => if j.val < m then u j else if j.val = m then w else rootNode t)
    | none => tupleLexSuccAux t u m (Nat.le_of_succ_le hm)

/-- Lexicographical successor `tupleLexSucc t u` of a `k`-tuple of nodes of `t`. -/
def tupleLexSucc {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) : Option (Fin k -> Node t) :=
  tupleLexSuccAux t u k (Nat.le_refl k)

/-- Rank specification of `tupleLexSuccAux`. -/
theorem tupleLexSuccAux_spec {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) :
    forall (m : Nat) (hm : m <= k),
      (forall v : Fin k -> Node t,
        tupleLexSuccAux t u m hm = some v ->
          tupleRankAux t v m hm = tupleRankAux t u m hm + 1 /\
            forall j : Fin k, m <= j.val -> v j = rootNode t) /\
      (tupleLexSuccAux t u m hm = none ->
        tupleRankAux t u m hm + 1 = (numNodes t) ^ m)
  | 0, _ =>
    And.intro (fun _ h => by simp [tupleLexSuccAux] at h) (fun _ => rfl)
  | m + 1, hm => by
    have ih := tupleLexSuccAux_spec t u m (Nat.le_of_succ_le hm)
    constructor
    . intro v h
      unfold tupleLexSuccAux at h
      cases hs : preorderSucc t (u (Fin.mk m hm)) with
      | some w =>
        simp only [hs, Option.some.injEq] at h
        subst h
        have hwidx := (preorderSucc_eq_some_iff_idx t (u (Fin.mk m hm)) w).mp hs
        have hpreEq : tupleRankAux t
            (fun j => if j.val < m then u j else if j.val = m then w else rootNode t)
            m (Nat.le_of_succ_le hm) = tupleRankAux t u m (Nat.le_of_succ_le hm) :=
          (tupleRankAux_eq_iff t _ u m (Nat.le_of_succ_le hm)).mpr
            (fun j hj => by simp only [hj, ite_true])
        constructor
        . unfold tupleRankAux
          rw [hpreEq]
          have hmEq : (if m < m then u (Fin.mk m hm) else if m = m then w else rootNode t) = w := by
            simp
          rw [hmEq, hwidx]; omega
        . intro j hj
          have h1 : Not (j.val < m) := by omega
          have h2 : Not (j.val = m) := by omega
          simp [h1, h2]
      | none =>
        simp only [hs] at h
        have hlast := (preorderSucc_eq_none_iff_idx t (u (Fin.mk m hm))).mp hs
        have hrec := ih.1 v h
        have hvIdx0 : preorderIdx t (v (Fin.mk m hm)) = 0 :=
          (preorderIdx_eq_zero_iff t _).mpr (hrec.2 (Fin.mk m hm) (Nat.le_refl m))
        constructor
        . unfold tupleRankAux
          rw [hrec.1, hvIdx0, Nat.add_zero, Nat.succ_mul]
          omega
        . intro j hj
          exact hrec.2 j (Nat.le_of_succ_le hj)
    . intro hnone
      unfold tupleLexSuccAux at hnone
      cases hs : preorderSucc t (u (Fin.mk m hm)) with
      | some _ => simp only [hs] at hnone; cases hnone
      | none =>
        simp only [hs] at hnone
        have hlast := (preorderSucc_eq_none_iff_idx t (u (Fin.mk m hm))).mp hs
        have hpreLast := ih.2 hnone
        unfold tupleRankAux
        rw [Nat.pow_succ]
        have hmul : (tupleRankAux t u m (Nat.le_of_succ_le hm) + 1) * numNodes t =
            (numNodes t) ^ m * numNodes t := by rw [hpreLast]
        rw [Nat.succ_mul] at hmul
        omega

/-- `tupleLexSucc t u = some v` implies `tupleRank t v = tupleRank t u + 1`. -/
theorem tupleLexSucc_rank {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    {u v : Fin k -> Node t} (h : tupleLexSucc t u = some v) :
    tupleRank t v = tupleRank t u + 1 :=
  ((tupleLexSuccAux_spec t u k (Nat.le_refl k)).1 v h).1

/-- `tupleLexSucc t u = none` iff `tupleRank t u + 1 = (numNodes t) ^ k`. -/
theorem tupleLexSucc_none_iff {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    (u : Fin k -> Node t) :
    tupleLexSucc t u = none <-> tupleRank t u + 1 = (numNodes t) ^ k := by
  constructor
  . exact (tupleLexSuccAux_spec t u k (Nat.le_refl k)).2
  . intro hlast
    cases hs : tupleLexSucc t u with
    | none => rfl
    | some v =>
      have hv := tupleLexSucc_rank t hs
      have hvlt := tupleRank_lt t v
      omega

/-- `tupleLexSucc t u = some v` implies `TupleLt t u v`. -/
theorem tupleLexSucc_gt {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    {u v : Fin k -> Node t} (h : tupleLexSucc t u = some v) : TupleLt t u v := by
  rw [tupleLt_iff_tupleRank_lt, tupleLexSucc_rank t h]
  exact Nat.lt_succ_self _

/-- `tupleLexSucc t u` is the exact immediate successor under `TupleLt`. -/
theorem tupleLexSucc_minimal {A : RankedAlphabet} (t : RankedTree A) {k : Nat}
    {u w : Fin k -> Node t} (hlt : TupleLt t u w) :
    Exists fun v : Fin k -> Node t => tupleLexSucc t u = some v /\ (w = v \/ TupleLt t v w) := by
  have hrlt := (tupleLt_iff_tupleRank_lt t u w).mp hlt
  have hwlt := tupleRank_lt t w
  cases hs : tupleLexSucc t u with
  | none =>
    have hlast := (tupleLexSucc_none_iff t u).mp hs
    omega
  | some v =>
    refine Exists.intro v (And.intro rfl ?_)
    have hv := tupleLexSucc_rank t hs
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hrlt) with
    | inl heq => exact Or.inl (tupleRank_inj t (heq.symm.trans hv.symm))
    | inr hgt => exact Or.inr ((tupleLt_iff_tupleRank_lt t v w).mpr (by omega))

/-! ## Section 3: First-Order Logic with `k`-ary Transitive Closure -/

/-- Reflexive-transitive closure of a binary relation `R`. -/
inductive RTC {alpha : Type} (R : alpha -> alpha -> Prop) : alpha -> alpha -> Prop where
  -- Zero steps: `RTC R x x`.
  | refl (x : alpha) : RTC R x x
  -- One step followed by `RTC`: `R x y -> RTC R y z -> RTC R x z`.
  | step {x y z : alpha} (hxy : R x y) (hyz : RTC R y z) : RTC R x z

/-- `RTC R` is transitive. -/
theorem RTC.trans {alpha : Type} {R : alpha -> alpha -> Prop} {x y z : alpha}
    (h1 : RTC R x y) (h2 : RTC R y z) : RTC R x z := by
  induction h1 with
  | refl _ => exact h2
  | step hxy _ ih => exact RTC.step hxy (ih h2)

/-- Lift a single step into `RTC`. -/
theorem RTC.of_rel {alpha : Type} {R : alpha -> alpha -> Prop} {x y : alpha}
    (h : R x y) : RTC R x y :=
  RTC.step h (RTC.refl y)

/-- Right-append a single step to `RTC`. -/
theorem RTC.step_right {alpha : Type} {R : alpha -> alpha -> Prop} {x y z : alpha}
    (hxy : RTC R x y) (hyz : R y z) : RTC R x z :=
  RTC.trans hxy (RTC.of_rel hyz)

/-- Map a relation homomorphism `f : alpha -> beta` through `RTC`. -/
theorem RTC.map {alpha beta : Type} {R : alpha -> alpha -> Prop} {S : beta -> beta -> Prop}
    (f : alpha -> beta) (hf : forall a b, R a b -> S (f a) (f b)) {x y : alpha}
    (h : RTC R x y) : RTC S (f x) (f y) := by
  induction h with
  | refl a => exact RTC.refl (f a)
  | step hxy _ ih => exact RTC.step (hf _ _ hxy) ih

/-- Monotonicity of `RTC` in the underlying relation. -/
theorem RTC.mono {alpha : Type} {R S : alpha -> alpha -> Prop}
    (hRS : forall a b, R a b -> S a b) {x y : alpha} (h : RTC R x y) : RTC S x y := by
  induction h with
  | refl a => exact RTC.refl a
  | step hxy _ ih => exact RTC.step (hRS _ _ hxy) ih

/-- Extend an `n`-variable valuation `env` with a bound variable at index `n`. -/
def snocEnv {alpha : Type} {n : Nat} (env : Fin n -> alpha) (w : alpha) :
    Fin (n + 1) -> alpha :=
  fun i => if h : i.val < n then env (Fin.mk i.val h) else w

/-- Extend an `n`-variable valuation `env` with two `k`-tuples `a` and `b`. -/
def append2k {alpha : Type} {n k : Nat} (env : Fin n -> alpha)
    (a b : Fin k -> alpha) : Fin (n + 2 * k) -> alpha :=
  fun i =>
    if h1 : i.val < n then env (Fin.mk i.val h1)
    else if h2 : i.val < n + k then a (Fin.mk (i.val - n) (by omega))
    else b (Fin.mk (i.val - (n + k)) (by omega))

/-- Empty valuation on `Fin 0`. -/
def emptyEnv {alpha : Type} : Fin 0 -> alpha := Fin.elim0

/-- First-order logic with `k`-ary transitive closure over ranked alphabet `A`,
indexed by the number `n` of free variables in scope (`Fin n`). -/
inductive Formula (A : RankedAlphabet) (k : Nat) : Nat -> Type where
  -- Falsum `false`.
  | ff {n : Nat} : Formula A k n
  -- Verum `true`.
  | tt {n : Nat} : Formula A k n
  -- Node label predicate `lab_sigma(x)`.
  | lab {n : Nat} (sigma : Fin A.numSyms) (x : Fin n) : Formula A k n
  -- Ordered child edge predicate `edg_j(x, y)`: `y` is the `(j + 1)`-th child of `x`.
  | edg {n : Nat} (j : Fin A.maxRank) (x y : Fin n) : Formula A k n
  -- Tree ancestor predicate `x <= y`.
  | anc {n : Nat} (x y : Fin n) : Formula A k n
  -- Node equality predicate `x = y`.
  | eq {n : Nat} (x y : Fin n) : Formula A k n
  -- Boolean negation `not phi`.
  | neg {n : Nat} (phi : Formula A k n) : Formula A k n
  -- Conjunction `phi /\ psi`.
  | conj {n : Nat} (phi psi : Formula A k n) : Formula A k n
  -- Disjunction `phi \/ psi`.
  | disj {n : Nat} (phi psi : Formula A k n) : Formula A k n
  -- Existential quantification `exists x, phi` binding variable `n`.
  | ex {n : Nat} (phi : Formula A k (n + 1)) : Formula A k n
  -- Universal quantification `forall x, phi` binding variable `n`.
  | all {n : Nat} (phi : Formula A k (n + 1)) : Formula A k n
  -- `k`-ary transitive closure `(tc(x', y') phi)(u, v)` with possibly aliased arguments `u, v`.
  | tc {n : Nat} (phi : Formula A k (n + 2 * k)) (u v : Fin k -> Fin n) : Formula A k n

/-- Satisfaction relation `t |= phi(env)` for `Formula A k n` (Section 2, pp. 4-5). -/
def evalFormula {A : RankedAlphabet} (t : RankedTree A) {k : Nat} :
    forall {n : Nat}, Formula A k n -> (Fin n -> Node t) -> Prop
  | _, .ff, _ => False
  | _, .tt, _ => True
  | _, .lab sigma x, env => nodeLabel t (env x) = sigma
  | _, .edg j x y, env => IsChild t j (env x) (env y)
  | _, .anc x y, env => IsAncestor t (env x) (env y)
  | _, .eq x y, env => env x = env y
  | _, .neg phi, env => Not (evalFormula t phi env)
  | _, .conj phi psi, env => evalFormula t phi env /\ evalFormula t psi env
  | _, .disj phi psi, env => evalFormula t phi env \/ evalFormula t psi env
  | _, .ex phi, env => Exists fun w : Node t => evalFormula t phi (snocEnv env w)
  | _, .all phi, env => forall w : Node t, evalFormula t phi (snocEnv env w)
  | _, .tc phi u v, env =>
    RTC (fun a b : Fin k -> Node t => evalFormula t phi (append2k env a b))
      (fun i => env (u i)) (fun i => env (v i))

/-- Functionality of a `2k`-ary predicate `phi` in its trailing `2k` variables (Section 2, p. 5). -/
def IsFunctional {A : RankedAlphabet} {k n : Nat} (phi : Formula A k (n + 2 * k)) : Prop :=
  forall (t : RankedTree A) (env : Fin n -> Node t) (a b1 b2 : Fin k -> Node t),
    evalFormula t phi (append2k env a b1) ->
    evalFormula t phi (append2k env a b2) ->
    b1 = b2

/-- First-order fragment `FO`: no transitive closure operators. -/
def IsFO {A : RankedAlphabet} {k : Nat} : forall {n : Nat}, Formula A k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .anc _ _ | _, .eq _ _ => True
  | _, .neg phi | _, .ex phi | _, .all phi => IsFO phi
  | _, .conj phi psi | _, .disj phi psi => IsFO phi /\ IsFO psi
  | _, .tc _ _ _ => False

/-- Local syntax predicate: no ancestor atomic predicate `anc`. -/
def IsLocal {A : RankedAlphabet} {k : Nat} : forall {n : Nat}, Formula A k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .eq _ _ => True
  | _, .anc _ _ => False
  | _, .neg phi | _, .ex phi | _, .all phi | _, .tc phi _ _ => IsLocal phi
  | _, .conj phi psi | _, .disj phi psi => IsLocal phi /\ IsLocal psi

/-- Local first-order fragment `LFO`: `IsFO /\ IsLocal`. -/
def IsLFO {A : RankedAlphabet} {k n : Nat} (phi : Formula A k n) : Prop :=
  IsFO phi /\ IsLocal phi

/-- Deterministic transitive closure fragment `FO+DTC^k`. -/
def IsDTC {A : RankedAlphabet} {k : Nat} : forall {n : Nat}, Formula A k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .anc _ _ | _, .eq _ _ => True
  | _, .neg phi | _, .ex phi | _, .all phi => IsDTC phi
  | _, .conj phi psi | _, .disj phi psi => IsDTC phi /\ IsDTC psi
  | _, .tc phi _ _ => IsDTC phi /\ IsFunctional phi

/-- Positive transitive closure polarity predicate (`pol = true`: even negation depth). -/
def IsPosTC {A : RankedAlphabet} {k : Nat} : Bool -> forall {n : Nat}, Formula A k n -> Prop
  | _, _, .ff | _, _, .tt | _, _, .lab _ _
  | _, _, .edg _ _ _ | _, _, .anc _ _ | _, _, .eq _ _ => True
  | pol, _, .neg phi => IsPosTC (!pol) phi
  | pol, _, .conj phi psi | pol, _, .disj phi psi => IsPosTC pol phi /\ IsPosTC pol psi
  | pol, _, .ex phi | pol, _, .all phi => IsPosTC pol phi
  | pol, _, .tc phi _ _ => pol = true /\ IsPosTC true phi

/-- Positive deterministic transitive closure fragment `FO+posDTC^k`. -/
def IsPosDTC {A : RankedAlphabet} {k n : Nat} (phi : Formula A k n) : Prop :=
  IsDTC phi /\ IsPosTC true phi

/-- Atomic formula predicate (for negation normal form). -/
def IsAtom {A : RankedAlphabet} {k : Nat} : forall {n : Nat}, Formula A k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .anc _ _ | _, .eq _ _ => True
  | _, _ => False

/-- Positive NNF `FO+posTC^k`: negation appears only on atomic formulas. -/
def IsNNFPosTC {A : RankedAlphabet} {k : Nat} : forall {n : Nat}, Formula A k n -> Prop
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .anc _ _ | _, .eq _ _ => True
  | _, .neg phi => IsAtom phi
  | _, .conj phi psi | _, .disj phi psi => IsNNFPosTC phi /\ IsNNFPosTC psi
  | _, .ex phi | _, .all phi | _, .tc phi _ _ => IsNNFPosTC phi

/-- Every `IsNNFPosTC` formula satisfies `IsPosTC true`. -/
theorem isNNFPosTC_implies_isPosTC {A : RankedAlphabet} {k : Nat} :
    forall {n : Nat} (phi : Formula A k n), IsNNFPosTC phi -> IsPosTC true phi
  | _, .ff, _ | _, .tt, _ | _, .lab _ _, _
  | _, .edg _ _ _, _ | _, .anc _ _, _ | _, .eq _ _, _ => trivial
  | _, .neg psi, h => by
    cases psi with
    | ff | tt | lab _ _ | edg _ _ _ | anc _ _ | eq _ _ => trivial
    | neg _ | conj _ _ | disj _ _ | ex _ | all _ | tc _ _ _ => exact False.elim h
  | _, .conj phi psi, h =>
    And.intro (isNNFPosTC_implies_isPosTC phi h.1) (isNNFPosTC_implies_isPosTC psi h.2)
  | _, .disj phi psi, h =>
    And.intro (isNNFPosTC_implies_isPosTC phi h.1) (isNNFPosTC_implies_isPosTC psi h.2)
  | _, .ex phi, h | _, .all phi, h => isNNFPosTC_implies_isPosTC phi h
  | _, .tc phi _ _, h => And.intro rfl (isNNFPosTC_implies_isPosTC phi h)

/-- Push negations inward into atomic formulas (Section 4, p. 11). -/
def toNNFPosTC {A : RankedAlphabet} {k : Nat} :
    Bool -> forall {n : Nat}, Formula A k n -> Formula A k n
  | true, _, .ff => .ff
  | false, _, .ff => .tt
  | true, _, .tt => .tt
  | false, _, .tt => .ff
  | true, _, .lab s x => .lab s x
  | false, _, .lab s x => .neg (.lab s x)
  | true, _, .edg j x y => .edg j x y
  | false, _, .edg j x y => .neg (.edg j x y)
  | true, _, .anc x y => .anc x y
  | false, _, .anc x y => .neg (.anc x y)
  | true, _, .eq x y => .eq x y
  | false, _, .eq x y => .neg (.eq x y)
  | pol, _, .neg phi => toNNFPosTC (!pol) phi
  | true, _, .conj phi psi => .conj (toNNFPosTC true phi) (toNNFPosTC true psi)
  | false, _, .conj phi psi => .disj (toNNFPosTC false phi) (toNNFPosTC false psi)
  | true, _, .disj phi psi => .disj (toNNFPosTC true phi) (toNNFPosTC true psi)
  | false, _, .disj phi psi => .conj (toNNFPosTC false phi) (toNNFPosTC false psi)
  | true, _, .ex phi => .ex (toNNFPosTC true phi)
  | false, _, .ex phi => .all (toNNFPosTC false phi)
  | true, _, .all phi => .all (toNNFPosTC true phi)
  | false, _, .all phi => .ex (toNNFPosTC false phi)
  | true, _, .tc phi u v => .tc (toNNFPosTC true phi) u v
  | false, _, .tc _ _ _ => .ff

/-- `toNNFPosTC pol phi` always produces an `IsNNFPosTC` formula. -/
theorem toNNFPosTC_isNNF {A : RankedAlphabet} {k : Nat} :
    forall (pol : Bool) {n : Nat} (phi : Formula A k n), IsNNFPosTC (toNNFPosTC pol phi)
  | true, _, .ff | false, _, .ff | true, _, .tt | false, _, .tt
  | true, _, .lab _ _ | false, _, .lab _ _ | true, _, .edg _ _ _ | false, _, .edg _ _ _
  | true, _, .anc _ _ | false, _, .anc _ _ | true, _, .eq _ _ | false, _, .eq _ _ => trivial
  | true, _, .neg phi => toNNFPosTC_isNNF false phi
  | false, _, .neg phi => toNNFPosTC_isNNF true phi
  | true, _, .conj phi psi => And.intro (toNNFPosTC_isNNF true phi) (toNNFPosTC_isNNF true psi)
  | false, _, .conj phi psi => And.intro (toNNFPosTC_isNNF false phi) (toNNFPosTC_isNNF false psi)
  | true, _, .disj phi psi => And.intro (toNNFPosTC_isNNF true phi) (toNNFPosTC_isNNF true psi)
  | false, _, .disj phi psi => And.intro (toNNFPosTC_isNNF false phi) (toNNFPosTC_isNNF false psi)
  | true, _, .ex phi | true, _, .all phi | true, _, .tc phi _ _ => toNNFPosTC_isNNF true phi
  | false, _, .ex phi | false, _, .all phi => toNNFPosTC_isNNF false phi
  | false, _, .tc _ _ _ => trivial

/-- Semantic equivalence of `toNNFPosTC` for any formula satisfying `IsPosTC pol`. -/
theorem evalFormula_toNNFPosTC {A : RankedAlphabet} {k : Nat} :
    forall (pol : Bool) {n : Nat} (phi : Formula A k n),
      IsPosTC pol phi ->
        forall (t : RankedTree A) (env : Fin n -> Node t),
          evalFormula t (toNNFPosTC pol phi) env <->
            (if pol then evalFormula t phi env else Not (evalFormula t phi env))
  | true, _, .ff, _, _, _ | true, _, .tt, _, _, _ | true, _, .lab _ _, _, _, _
  | false, _, .lab _ _, _, _, _ | true, _, .edg _ _ _, _, _, _ | false, _, .edg _ _ _, _, _, _
  | true, _, .anc _ _, _, _, _ | false, _, .anc _ _, _, _, _
  | true, _, .eq _ _, _, _, _ | false, _, .eq _ _, _, _, _ => Iff.rfl
  | false, _, .ff, _, _, _ => by simp [toNNFPosTC, evalFormula]
  | false, _, .tt, _, _, _ => by simp [toNNFPosTC, evalFormula]
  | true, _, .neg phi, hpos, t, env => by
    simpa [toNNFPosTC, evalFormula] using evalFormula_toNNFPosTC false phi hpos t env
  | false, _, .neg phi, hpos, t, env => by
    have ih := evalFormula_toNNFPosTC true phi hpos t env
    simp only [toNNFPosTC, evalFormula, Bool.not_false, ite_true] at ih |-
    exact Iff.intro (fun h hn => hn (ih.mp h)) (fun hnn => ih.mpr (Classical.byContradiction hnn))
  | true, _, .conj phi psi, h, t, env => by
    have i1 := evalFormula_toNNFPosTC true phi h.1 t env
    have i2 := evalFormula_toNNFPosTC true psi h.2 t env
    simp only [toNNFPosTC, evalFormula, ite_true] at i1 i2 |-
    exact and_congr i1 i2
  | false, _, .conj phi psi, h, t, env => by
    have i1 := evalFormula_toNNFPosTC false phi h.1 t env
    have i2 := evalFormula_toNNFPosTC false psi h.2 t env
    simp only [toNNFPosTC, evalFormula] at i1 i2 |-
    constructor
    . intro ho hpq
      cases ho with
      | inl h1 => exact i1.mp h1 hpq.1
      | inr h2 => exact i2.mp h2 hpq.2
    . intro hnot
      cases Classical.em (evalFormula t phi env) with
      | inl hp => exact Or.inr (i2.mpr (fun hq => hnot (And.intro hp hq)))
      | inr hnp => exact Or.inl (i1.mpr hnp)
  | true, _, .disj phi psi, h, t, env => by
    have i1 := evalFormula_toNNFPosTC true phi h.1 t env
    have i2 := evalFormula_toNNFPosTC true psi h.2 t env
    simp only [toNNFPosTC, evalFormula, ite_true] at i1 i2 |-
    exact or_congr i1 i2
  | false, _, .disj phi psi, h, t, env => by
    have i1 := evalFormula_toNNFPosTC false phi h.1 t env
    have i2 := evalFormula_toNNFPosTC false psi h.2 t env
    simp only [toNNFPosTC, evalFormula] at i1 i2 |-
    constructor
    . intro h12 ho
      cases ho with
      | inl hp => exact i1.mp h12.1 hp
      | inr hq => exact i2.mp h12.2 hq
    . intro hnot
      exact And.intro (i1.mpr (fun hp => hnot (Or.inl hp))) (i2.mpr (fun hq => hnot (Or.inr hq)))
  | true, _, .ex phi, hpos, t, env => by
    simp only [toNNFPosTC, evalFormula, ite_true]
    exact Iff.intro
      (fun h => by
        cases h with | intro w hw => exact Exists.intro w ((evalFormula_toNNFPosTC true phi hpos t _).mp hw))
      (fun h => by
        cases h with | intro w hw => exact Exists.intro w ((evalFormula_toNNFPosTC true phi hpos t _).mpr hw))
  | false, _, .ex phi, hpos, t, env => by
    simp only [toNNFPosTC, evalFormula]
    exact Iff.intro
      (fun hall h => by cases h with | intro w hw => exact (evalFormula_toNNFPosTC false phi hpos t _).mp (hall w) hw)
      (fun hnot w => (evalFormula_toNNFPosTC false phi hpos t _).mpr (fun hw => hnot (Exists.intro w hw)))
  | true, _, .all phi, hpos, t, env => by
    simp only [toNNFPosTC, evalFormula, ite_true]
    exact Iff.intro
      (fun hall w => (evalFormula_toNNFPosTC true phi hpos t _).mp (hall w))
      (fun hall w => (evalFormula_toNNFPosTC true phi hpos t _).mpr (hall w))
  | false, _, .all phi, hpos, t, env => by
    simp only [toNNFPosTC, evalFormula]
    constructor
    . intro h hall
      cases h with | intro w hw => exact (evalFormula_toNNFPosTC false phi hpos t _).mp hw (hall w)
    . intro hnot
      exact Classical.byContradiction fun hne =>
        hnot fun w => Classical.byContradiction fun hnw =>
          hne (Exists.intro w ((evalFormula_toNNFPosTC false phi hpos t _).mpr hnw))
  | true, _, .tc phi _ _, hpos, t, env => by
    simp only [toNNFPosTC, evalFormula, ite_true]
    have hiff := fun a b => evalFormula_toNNFPosTC true phi hpos.2 t (append2k env a b)
    exact Iff.intro (RTC.mono (fun a b h => (hiff a b).mp h)) (RTC.mono (fun a b h => (hiff a b).mpr h))
  | false, _, .tc _ _ _, hpos, _, _ => absurd hpos.1 (by decide)

/-- Lift a variable renaming `f : Fin n -> Fin m` past 1 bound variable. -/
def liftVar1 {n m : Nat} (f : Fin n -> Fin m) : Fin (n + 1) -> Fin (m + 1) :=
  fun i =>
    if h : i.val < n then Fin.mk (f (Fin.mk i.val h)).val (Nat.lt_succ_of_lt (f (Fin.mk i.val h)).isLt)
    else Fin.mk m (Nat.lt_succ_self m)

/-- Lift a variable renaming `f : Fin n -> Fin m` past `2 * k` bound variables. -/
def liftVar2k {n m : Nat} (k : Nat) (f : Fin n -> Fin m) :
    Fin (n + 2 * k) -> Fin (m + 2 * k) :=
  fun i =>
    if h : i.val < n then Fin.mk (f (Fin.mk i.val h)).val (by have := (f (Fin.mk i.val h)).isLt; omega)
    else Fin.mk (m + (i.val - n)) (by have := i.isLt; omega)

/-- Capture-free variable renaming on `Formula A k n`. -/
def renameVars {A : RankedAlphabet} {k : Nat} :
    forall {n m : Nat}, (Fin n -> Fin m) -> Formula A k n -> Formula A k m
  | _, _, _, .ff => .ff
  | _, _, _, .tt => .tt
  | _, _, f, .lab s x => .lab s (f x)
  | _, _, f, .edg j x y => .edg j (f x) (f y)
  | _, _, f, .anc x y => .anc (f x) (f y)
  | _, _, f, .eq x y => .eq (f x) (f y)
  | _, _, f, .neg phi => .neg (renameVars f phi)
  | _, _, f, .conj phi psi => .conj (renameVars f phi) (renameVars f psi)
  | _, _, f, .disj phi psi => .disj (renameVars f phi) (renameVars f psi)
  | _, _, f, .ex phi => .ex (renameVars (liftVar1 f) phi)
  | _, _, f, .all phi => .all (renameVars (liftVar1 f) phi)
  | _, _, f, .tc phi u v =>
    .tc (renameVars (liftVar2k k f) phi) (fun i => f (u i)) (fun i => f (v i))

/-- Composition of `snocEnv` with `liftVar1`. -/
theorem snocEnv_comp_liftVar1 {alpha : Type} {n m : Nat}
    (f : Fin n -> Fin m) (env : Fin m -> alpha) (w : alpha) :
    (fun i => snocEnv env w (liftVar1 f i)) = snocEnv (fun j => env (f j)) w := by
  funext i
  unfold snocEnv liftVar1
  by_cases h : i.val < n
  . have hlt := (f (Fin.mk i.val h)).isLt
    simp only [h, dite_true, hlt]
  . have hnot : Not (m < m) := Nat.lt_irrefl m
    simp only [h, dite_false, hnot]

/-- Composition of `append2k` with `liftVar2k`. -/
theorem append2k_comp_liftVar2k {alpha : Type} {n m k : Nat}
    (f : Fin n -> Fin m) (env : Fin m -> alpha) (a b : Fin k -> alpha) :
    (fun i => append2k env a b (liftVar2k k f i)) =
      append2k (fun j => env (f j)) a b := by
  funext i
  unfold append2k liftVar2k
  by_cases h1 : i.val < n
  . have hlt := (f (Fin.mk i.val h1)).isLt
    simp only [h1, dite_true, hlt]
  . have hnot1 : Not (m + (i.val - n) < m) := by omega
    simp only [h1, hnot1, dite_false]
    by_cases h2 : i.val < n + k
    . have h2' : m + (i.val - n) < m + k := by omega
      simp only [h2, h2', dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    . have h2' : Not (m + (i.val - n) < m + k) := by omega
      simp only [h2, h2', dite_false]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Satisfaction commutes with capture-free variable renaming `renameVars`. -/
theorem evalFormula_renameVars {A : RankedAlphabet} (t : RankedTree A) {k : Nat} :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : Formula A k n) (env : Fin m -> Node t),
      evalFormula t (renameVars f phi) env <-> evalFormula t phi (fun i => env (f i))
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .anc _ _, _ | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, f, .neg phi, env => not_congr (evalFormula_renameVars t f phi env)
  | _, _, f, .conj phi psi, env =>
    and_congr (evalFormula_renameVars t f phi env) (evalFormula_renameVars t f psi env)
  | _, _, f, .disj phi psi, env =>
    or_congr (evalFormula_renameVars t f phi env) (evalFormula_renameVars t f psi env)
  | _, _, f, .ex phi, env => by
    simp only [renameVars, evalFormula]
    constructor
    . intro h
      cases h with
      | intro w hw =>
        refine Exists.intro w ?_
        have h1 := (evalFormula_renameVars t (liftVar1 f) phi (snocEnv env w)).mp hw
        rwa [snocEnv_comp_liftVar1] at h1
    . intro h
      cases h with
      | intro w hw =>
        refine Exists.intro w ((evalFormula_renameVars t (liftVar1 f) phi (snocEnv env w)).mpr ?_)
        rwa [snocEnv_comp_liftVar1]
  | _, _, f, .all phi, env => by
    simp only [renameVars, evalFormula]
    constructor
    . intro hall w
      have h1 := (evalFormula_renameVars t (liftVar1 f) phi (snocEnv env w)).mp (hall w)
      rwa [snocEnv_comp_liftVar1] at h1
    . intro hall w
      apply (evalFormula_renameVars t (liftVar1 f) phi (snocEnv env w)).mpr
      rw [snocEnv_comp_liftVar1]
      exact hall w
  | _, _, f, .tc phi _ _, env => by
    simp only [renameVars, evalFormula]
    have hstep : forall a b,
        evalFormula t (renameVars (liftVar2k k f) phi) (append2k env a b) <->
          evalFormula t phi (append2k (fun i => env (f i)) a b) := fun a b => by
      rw [evalFormula_renameVars t (liftVar2k k f) phi (append2k env a b), append2k_comp_liftVar2k]
    exact Iff.intro (RTC.mono (fun a b h => (hstep a b).mp h))
      (RTC.mono (fun a b h => (hstep a b).mpr h))

/-- `renameVars` preserves `IsFunctional`. -/
theorem isFunctional_renameVars {A : RankedAlphabet} {k n m : Nat}
    (f : Fin n -> Fin m) (phi : Formula A k (n + 2 * k)) (hfunc : IsFunctional phi) :
    IsFunctional (renameVars (liftVar2k k f) phi) := by
  intro t env a b1 b2 h1 h2
  have h1' := (evalFormula_renameVars t (liftVar2k k f) phi (append2k env a b1)).mp h1
  have h2' := (evalFormula_renameVars t (liftVar2k k f) phi (append2k env a b2)).mp h2
  rw [append2k_comp_liftVar2k] at h1' h2'
  exact hfunc t (fun i => env (f i)) a b1 b2 h1' h2'

/-- `renameVars` preserves `IsDTC`. -/
theorem isDTC_renameVars {A : RankedAlphabet} {k : Nat} :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : Formula A k n),
      IsDTC phi -> IsDTC (renameVars f phi)
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .anc _ _, _ | _, _, _, .eq _ _, _ => trivial
  | _, _, f, .neg phi, h => isDTC_renameVars f phi h
  | _, _, f, .conj phi psi, h => And.intro (isDTC_renameVars f phi h.1) (isDTC_renameVars f psi h.2)
  | _, _, f, .disj phi psi, h => And.intro (isDTC_renameVars f phi h.1) (isDTC_renameVars f psi h.2)
  | _, _, f, .ex phi, h | _, _, f, .all phi, h => isDTC_renameVars (liftVar1 f) phi h
  | _, _, f, .tc phi _ _, h =>
    And.intro (isDTC_renameVars (liftVar2k k f) phi h.1) (isFunctional_renameVars f phi h.2)

/-- `renameVars` preserves `IsPosTC`. -/
theorem isPosTC_renameVars {A : RankedAlphabet} {k : Nat} :
    forall (pol : Bool) {n m : Nat} (f : Fin n -> Fin m) (phi : Formula A k n),
      IsPosTC pol phi -> IsPosTC pol (renameVars f phi)
  | _, _, _, _, .ff, _ | _, _, _, _, .tt, _ | _, _, _, _, .lab _ _, _
  | _, _, _, _, .edg _ _ _, _ | _, _, _, _, .anc _ _, _ | _, _, _, _, .eq _ _, _ => trivial
  | pol, _, _, f, .neg phi, h => isPosTC_renameVars (!pol) f phi h
  | pol, _, _, f, .conj phi psi, h =>
    And.intro (isPosTC_renameVars pol f phi h.1) (isPosTC_renameVars pol f psi h.2)
  | pol, _, _, f, .disj phi psi, h =>
    And.intro (isPosTC_renameVars pol f phi h.1) (isPosTC_renameVars pol f psi h.2)
  | pol, _, _, f, .ex phi, h | pol, _, _, f, .all phi, h =>
    isPosTC_renameVars pol (liftVar1 f) phi h
  | _, _, _, f, .tc phi _ _, h =>
    And.intro h.1 (isPosTC_renameVars true (liftVar2k k f) phi h.2)

/-- `renameVars` preserves `IsNNFPosTC`. -/
theorem isNNFPosTC_renameVars {A : RankedAlphabet} {k : Nat} :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : Formula A k n),
      IsNNFPosTC phi -> IsNNFPosTC (renameVars f phi)
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .anc _ _, _ | _, _, _, .eq _ _, _ => trivial
  | _, _, _, .neg psi, h => by
    cases psi with
    | ff | tt | lab _ _ | edg _ _ _ | anc _ _ | eq _ _ => trivial
    | neg _ | conj _ _ | disj _ _ | ex _ | all _ | tc _ _ _ => exact False.elim h
  | _, _, f, .conj phi psi, h =>
    And.intro (isNNFPosTC_renameVars f phi h.1) (isNNFPosTC_renameVars f psi h.2)
  | _, _, f, .disj phi psi, h =>
    And.intro (isNNFPosTC_renameVars f phi h.1) (isNNFPosTC_renameVars f psi h.2)
  | _, _, f, .ex phi, h | _, _, f, .all phi, h => isNNFPosTC_renameVars (liftVar1 f) phi h
  | _, _, f, .tc phi _ _, h => isNNFPosTC_renameVars (liftVar2k k f) phi h

/-- The tree language defined by a closed formula `phi : Formula A k 0`. -/
def FormulaLang {A : RankedAlphabet} {k : Nat} (phi : Formula A k 0) : RankedTree A -> Prop :=
  fun t => evalFormula t phi emptyEnv

/-- Language class `FO`: definable by a closed `IsFO` formula. -/
def InFO (A : RankedAlphabet) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A 1 0 => IsFO phi /\ forall t, FormulaLang phi t <-> L t

/-- Language class `LFO`: definable by a closed `IsLFO` formula. -/
def InLFO (A : RankedAlphabet) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A 1 0 => IsLFO phi /\ forall t, FormulaLang phi t <-> L t

/-- Language class `FO+TC^k`. -/
def InFOTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 => forall t, FormulaLang phi t <-> L t

/-- Language class `FO+DTC^k`. -/
def InFODTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 => IsDTC phi /\ forall t, FormulaLang phi t <-> L t

/-- Language class `FO+posTC^k`. -/
def InFOposTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 => IsPosTC true phi /\ forall t, FormulaLang phi t <-> L t

/-- Language class `FO+posDTC^k`. -/
def InFOposDTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 => IsPosDTC phi /\ forall t, FormulaLang phi t <-> L t

/-- Disjunction of a finite list of formulas. -/
def disjList {A : RankedAlphabet} {k n : Nat} : List (Formula A k n) -> Formula A k n
  | [] => .ff
  | f :: fs => .disj f (disjList fs)

/-- Semantics of `disjList`. -/
theorem evalFormula_disjList {A : RankedAlphabet} (t : RankedTree A) {k n : Nat}
    (fs : List (Formula A k n)) (env : Fin n -> Node t) :
    evalFormula t (disjList fs) env <->
      Exists fun f => Membership.mem fs f /\ evalFormula t f env := by
  induction fs with
  | nil => simp [disjList, evalFormula]
  | cons f fs ih =>
    simp only [disjList, evalFormula, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl hf => exact Exists.intro f (And.intro (Or.inl rfl) hf)
      | inr hrest =>
        cases ih.mp hrest with
        | intro g hg => exact Exists.intro g (And.intro (Or.inr hg.1) hg.2)
    . intro h
      cases h with
      | intro g hg =>
        cases hg.1 with
        | inl heq => subst heq; exact Or.inl hg.2
        | inr hmem => exact Or.inr (ih.mpr (Exists.intro g (And.intro hmem hg.2)))

/-- Conjunction of a finite list of formulas. -/
def conjList {A : RankedAlphabet} {k n : Nat} : List (Formula A k n) -> Formula A k n
  | [] => .tt
  | f :: fs => .conj f (conjList fs)

/-- Semantics of `conjList`. -/
theorem evalFormula_conjList {A : RankedAlphabet} (t : RankedTree A) {k n : Nat}
    (fs : List (Formula A k n)) (env : Fin n -> Node t) :
    evalFormula t (conjList fs) env <->
      forall f, Membership.mem fs f -> evalFormula t f env := by
  induction fs with
  | nil => simp [conjList, evalFormula]
  | cons f fs ih =>
    simp only [conjList, evalFormula, List.mem_cons]
    constructor
    . intro h g hg
      cases hg with
      | inl heq => subst heq; exact h.1
      | inr hmem => exact ih.mp h.2 g hmem
    . intro hall
      exact And.intro (hall f (Or.inl rfl)) (ih.mpr (fun g hg => hall g (Or.inr hg)))

/-- Fragment preservation for `disjList`. -/
theorem disjList_preserves {A : RankedAlphabet} {k n : Nat} (fs : List (Formula A k n)) :
    ((forall f, Membership.mem fs f -> IsDTC f) -> IsDTC (disjList fs)) /\
    (forall pol, (forall f, Membership.mem fs f -> IsPosTC pol f) -> IsPosTC pol (disjList fs)) /\
    ((forall f, Membership.mem fs f -> IsNNFPosTC f) -> IsNNFPosTC (disjList fs)) /\
    ((forall f, Membership.mem fs f -> IsLocal f) -> IsLocal (disjList fs)) := by
  induction fs with
  | nil =>
    exact And.intro (fun _ => trivial)
      (And.intro (fun _ _ => trivial) (And.intro (fun _ => trivial) (fun _ => trivial)))
  | cons f fs ih =>
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.1 (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    . intro pol h
      exact And.intro (h f (List.mem_cons_self ..))
        (ih.2.1 pol (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.2.2.1 (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.2.2.2 (fun g hg => h g (List.mem_cons_of_mem _ hg)))

/-- Fragment preservation for `conjList`. -/
theorem conjList_preserves {A : RankedAlphabet} {k n : Nat} (fs : List (Formula A k n)) :
    ((forall f, Membership.mem fs f -> IsDTC f) -> IsDTC (conjList fs)) /\
    (forall pol, (forall f, Membership.mem fs f -> IsPosTC pol f) -> IsPosTC pol (conjList fs)) /\
    ((forall f, Membership.mem fs f -> IsNNFPosTC f) -> IsNNFPosTC (conjList fs)) /\
    ((forall f, Membership.mem fs f -> IsLocal f) -> IsLocal (conjList fs)) := by
  induction fs with
  | nil =>
    exact And.intro (fun _ => trivial)
      (And.intro (fun _ _ => trivial) (And.intro (fun _ => trivial) (fun _ => trivial)))
  | cons f fs ih =>
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.1 (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    . intro pol h
      exact And.intro (h f (List.mem_cons_self ..))
        (ih.2.1 pol (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.2.2.1 (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    . intro h; exact And.intro (h f (List.mem_cons_self ..)) (ih.2.2.2 (fun g hg => h g (List.mem_cons_of_mem _ hg)))

/-- Functional upward parent step on constant `k`-tuples for defining `x <= y` in `LFO+posDTC^k`
(Section 2, p. 5). -/
def parentStepFormula (A : RankedAlphabet) {k n : Nat} (hk : 1 <= k) :
    Formula A k (n + 2 * k) :=
  let a0 : Fin (n + 2 * k) := Fin.mk n (by omega)
  let b0 : Fin (n + 2 * k) := Fin.mk (n + k) (by omega)
  .conj
    (disjList ((List.finRange A.maxRank).map fun j => Formula.edg j b0 a0))
    (conjList ((List.finRange k).map fun i =>
      Formula.eq (Fin.mk (n + k + i.val) (by have := i.isLt; omega)) b0))

/-- Exact semantics of `parentStepFormula`. -/
theorem evalFormula_parentStepFormula {A : RankedAlphabet} (t : RankedTree A) {k n : Nat}
    (hk : 1 <= k) (env : Fin n -> Node t) (a b : Fin k -> Node t) :
    evalFormula t (parentStepFormula A hk) (append2k env a b) <->
      (Exists fun j : Fin A.maxRank => IsChild t j (b (Fin.mk 0 hk)) (a (Fin.mk 0 hk))) /\
      (forall i : Fin k, b i = b (Fin.mk 0 hk)) := by
  unfold parentStepFormula
  simp only [evalFormula, evalFormula_disjList, evalFormula_conjList, List.mem_map]
  have ha0 : append2k env a b (Fin.mk n (by omega)) = a (Fin.mk 0 hk) := by
    unfold append2k
    have h1 : Not (n < n) := Nat.lt_irrefl n
    have h2 : n < n + k := by omega
    simp only [h1, h2, dite_false, dite_true]
    congr 1; apply Fin.ext; dsimp only; omega
  have hb0 : append2k env a b (Fin.mk (n + k) (by omega)) = b (Fin.mk 0 hk) := by
    unfold append2k
    have h1 : Not (n + k < n) := by omega
    have h2 : Not (n + k < n + k) := Nat.lt_irrefl (n + k)
    simp only [h1, h2, dite_false]
    congr 1; apply Fin.ext; dsimp only; omega
  have hbi : forall i : Fin k,
      append2k env a b (Fin.mk (n + k + i.val) (by have := i.isLt; omega)) = b i := by
    intro i; unfold append2k
    have h1 : Not (n + k + i.val < n) := by omega
    have h2 : Not (n + k + i.val < n + k) := by omega
    simp only [h1, h2, dite_false]
    congr 1; apply Fin.ext; dsimp only; omega
  constructor
  . intro h
    constructor
    . cases h.1 with
      | intro _ hf =>
        cases hf.1 with
        | intro j hj =>
          rw [<- hj.2] at hf
          simp only [evalFormula, ha0, hb0] at hf
          exact Exists.intro j hf.2
    . intro i
      have hi := h.2 (.eq (Fin.mk (n + k + i.val) (by have := i.isLt; omega))
        (Fin.mk (n + k) (by omega))) (Exists.intro i (And.intro (List.mem_finRange i) rfl))
      simp only [evalFormula, hbi, hb0] at hi
      exact hi
  . intro h
    constructor
    . cases h.1 with
      | intro j hj =>
        refine Exists.intro (.edg j (Fin.mk (n + k) (by omega)) (Fin.mk n (by omega)))
          (And.intro (Exists.intro j (And.intro (List.mem_finRange j) rfl)) ?_)
        simp only [evalFormula, ha0, hb0]; exact hj
    . intro f hf
      cases hf with
      | intro i hi =>
        rw [<- hi.2]
        simp only [evalFormula, hbi, hb0]
        exact h.2 i

/-- `parentStepFormula` is functional. -/
theorem parentStepFormula_functional (A : RankedAlphabet) {k n : Nat} (hk : 1 <= k) :
    IsFunctional (parentStepFormula A (n := n) hk) := by
  intro t env a b1 b2 h1 h2
  have e1 := (evalFormula_parentStepFormula t hk env a b1).mp h1
  have e2 := (evalFormula_parentStepFormula t hk env a b2).mp h2
  cases e1.1 with
  | intro j1 hj1 =>
    cases e2.1 with
    | intro j2 hj2 =>
      have h0 : b1 (Fin.mk 0 hk) = b2 (Fin.mk 0 hk) := (parent_unique hj1 hj2).1
      funext i
      rw [e1.2 i, e2.2 i, h0]

/-- Local `LFO+posDTC^k` formula equivalent to `anc x y` (`x <= y`) for any `k >= 1`. -/
def ancViaLocalDTC (A : RankedAlphabet) {k n : Nat} (hk : 1 <= k) (x y : Fin n) :
    Formula A k n :=
  .tc (parentStepFormula A hk) (fun _ => y) (fun _ => x)

/-- `ancViaLocalDTC` is local, deterministic, positive, and NNF. -/
theorem ancViaLocalDTC_fragments (A : RankedAlphabet) {k n : Nat} (hk : 1 <= k) (x y : Fin n) :
    IsLocal (ancViaLocalDTC A hk x y) /\
    IsDTC (ancViaLocalDTC A hk x y) /\
    IsPosTC true (ancViaLocalDTC A hk x y) /\
    IsNNFPosTC (ancViaLocalDTC A hk x y) := by
  have hd := disjList_preserves ((List.finRange A.maxRank).map fun j =>
    Formula.edg (A := A) (k := k) (n := n + 2 * k) j (Fin.mk (n + k) (by omega)) (Fin.mk n (by omega)))
  have hc := conjList_preserves ((List.finRange k).map fun i =>
    Formula.eq (A := A) (k := k) (n := n + 2 * k)
      (Fin.mk (n + k + i.val) (by have := i.isLt; omega)) (Fin.mk (n + k) (by omega)))
  have h1 : IsLocal (parentStepFormula A (n := n) hk) := And.intro
    (hd.2.2.2 (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
    (hc.2.2.2 (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
  have h2 : IsDTC (parentStepFormula A (n := n) hk) := And.intro
    (hd.1 (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
    (hc.1 (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
  have h3 : IsPosTC true (parentStepFormula A (n := n) hk) := And.intro
    (hd.2.1 true (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
    (hc.2.1 true (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
  have h4 : IsNNFPosTC (parentStepFormula A (n := n) hk) := And.intro
    (hd.2.2.1 (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
    (hc.2.2.1 (fun _ h => by cases List.mem_map.mp h with | intro _ h1 => rw [<- h1.2]; trivial))
  exact And.intro h1 (And.intro (And.intro h2 (parentStepFormula_functional A hk))
    (And.intro (And.intro rfl h3) h4))

/-- Exact equivalence of `ancViaLocalDTC` with `IsAncestor` (Section 2, p. 5). -/
theorem evalFormula_ancViaLocalDTC {A : RankedAlphabet} (t : RankedTree A) {k n : Nat}
    (hk : 1 <= k) (x y : Fin n) (env : Fin n -> Node t) :
    evalFormula t (ancViaLocalDTC A hk x y) env <-> IsAncestor t (env x) (env y) := by
  unfold ancViaLocalDTC evalFormula
  constructor
  . intro hrtc
    suffices forall a b : Fin k -> Node t,
        RTC (fun a b => evalFormula t (parentStepFormula A hk) (append2k env a b)) a b ->
          IsAncestor t (b (Fin.mk 0 hk)) (a (Fin.mk 0 hk)) by
      exact this (fun _ => env y) (fun _ => env x) hrtc
    intro a b h
    induction h with
    | refl u => exact isAncestor_refl t (u (Fin.mk 0 hk))
    | step hst _ ih =>
      cases ((evalFormula_parentStepFormula t hk env _ _).mp hst).1 with
      | intro _ hj => exact isAncestor_trans ih (isAncestor_of_isChild hj)
  . intro hanc
    cases hanc with
    | intro suf hsuf =>
      suffices forall (len : Nat) (v : Node t) (s : List Nat),
          s.length <= len -> v.val = (env x).val ++ s ->
          RTC (fun a b => evalFormula t (parentStepFormula A hk) (append2k env a b))
            (fun _ => v) (fun _ => env x) by
        exact this suf.length (env y) suf (Nat.le_refl _) hsuf
      intro len
      induction len with
      | zero =>
        intro v s hle hv
        have hsnil : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        have hvx : v = env x := Node.ext (by simpa [hsnil] using hv)
        subst hvx
        exact RTC.refl _
      | succ len' ih =>
        intro v s hle hv
        cases s with
        | nil =>
          have hvx : v = env x := Node.ext (by simpa using hv)
          subst hvx
          exact RTC.refl _
        | cons d ds =>
          cases list_eq_append_singleton (d :: ds) (List.cons_ne_nil d ds) with
          | intro pre hpre =>
            cases hpre with
            | intro j hj =>
              have hv' : v.val = ((env x).val ++ pre) ++ [j] := by
                rw [hv, hj, List.append_assoc]
              have hval : validPath t (((env x).val ++ pre) ++ [j]) = true := by
                rw [<- hv']; exact v.property
              cases (validPath_append_singleton_iff t ((env x).val ++ pre) j).mp hval with
              | intro hpreV hjlt =>
                let pNode : Node t := Subtype.mk ((env x).val ++ pre) hpreV
                have hjmax : j < A.maxRank :=
                  Nat.lt_of_lt_of_le hjlt (A.rank_le_maxRank (subtreeAt t _ hpreV).rootLabel)
                have hst : evalFormula t (parentStepFormula A hk)
                    (append2k env (fun _ => v) (fun _ => pNode)) :=
                  (evalFormula_parentStepFormula t hk env _ _).mpr
                    (And.intro (Exists.intro (Fin.mk j hjmax) hv') (fun _ => rfl))
                have hpreLen : pre.length <= len' := by
                  have hl := congrArg List.length hj
                  simp [List.length_append] at hl
                  simp at hle
                  omega
                exact RTC.step hst (ih pNode pre hpreLen rfl)

/-- Eliminate every `anc` atom from a formula using `ancViaLocalDTC`. -/
def elimAnc {A : RankedAlphabet} {k : Nat} (hk : 1 <= k) :
    forall {n : Nat}, Formula A k n -> Formula A k n
  | _, .ff => .ff
  | _, .tt => .tt
  | _, .lab s x => .lab s x
  | _, .edg j x y => .edg j x y
  | _, .anc x y => ancViaLocalDTC A hk x y
  | _, .eq x y => .eq x y
  | _, .neg phi => .neg (elimAnc hk phi)
  | _, .conj phi psi => .conj (elimAnc hk phi) (elimAnc hk psi)
  | _, .disj phi psi => .disj (elimAnc hk phi) (elimAnc hk psi)
  | _, .ex phi => .ex (elimAnc hk phi)
  | _, .all phi => .all (elimAnc hk phi)
  | _, .tc phi u v => .tc (elimAnc hk phi) u v

/-- `elimAnc` produces an equivalent local formula and preserves `IsDTC`. -/
theorem elimAnc_spec {A : RankedAlphabet} {k : Nat} (hk : 1 <= k) :
    forall {n : Nat} (phi : Formula A k n),
      IsLocal (elimAnc hk phi) /\
      (IsDTC phi -> IsDTC (elimAnc hk phi)) /\
      (forall (t : RankedTree A) (env : Fin n -> Node t),
        evalFormula t (elimAnc hk phi) env <-> evalFormula t phi env)
  | _, .ff | _, .tt | _, .lab _ _ | _, .edg _ _ _ | _, .eq _ _ =>
    And.intro trivial (And.intro (fun _ => trivial) (fun _ _ => Iff.rfl))
  | _, .anc x y =>
    let hf := ancViaLocalDTC_fragments A hk x y
    And.intro hf.1 (And.intro (fun _ => hf.2.1) (fun t env => evalFormula_ancViaLocalDTC t hk x y env))
  | _, .neg phi =>
    let ih := elimAnc_spec hk phi
    And.intro ih.1 (And.intro ih.2.1 (fun t env => not_congr (ih.2.2 t env)))
  | _, .conj phi psi =>
    let ih1 := elimAnc_spec hk phi
    let ih2 := elimAnc_spec hk psi
    And.intro (And.intro ih1.1 ih2.1)
      (And.intro (fun h => And.intro (ih1.2.1 h.1) (ih2.2.1 h.2))
        (fun t env => and_congr (ih1.2.2 t env) (ih2.2.2 t env)))
  | _, .disj phi psi =>
    let ih1 := elimAnc_spec hk phi
    let ih2 := elimAnc_spec hk psi
    And.intro (And.intro ih1.1 ih2.1)
      (And.intro (fun h => And.intro (ih1.2.1 h.1) (ih2.2.1 h.2))
        (fun t env => or_congr (ih1.2.2 t env) (ih2.2.2 t env)))
  | _, .ex phi =>
    let ih := elimAnc_spec hk phi
    And.intro ih.1 (And.intro ih.2.1 (fun t env => Iff.intro
      (fun h => by cases h with | intro w hw => exact Exists.intro w ((ih.2.2 t _).mp hw))
      (fun h => by cases h with | intro w hw => exact Exists.intro w ((ih.2.2 t _).mpr hw))))
  | _, .all phi =>
    let ih := elimAnc_spec hk phi
    And.intro ih.1 (And.intro ih.2.1 (fun t env => Iff.intro
      (fun h w => (ih.2.2 t _).mp (h w)) (fun h w => (ih.2.2 t _).mpr (h w))))
  | _, .tc phi _ _ =>
    let ih := elimAnc_spec hk phi
    And.intro ih.1 (And.intro
      (fun h => And.intro (ih.2.1 h.1) (fun t env a b1 b2 h1 h2 =>
        h.2 t env a b1 b2 ((ih.2.2 t _).mp h1) ((ih.2.2 t _).mp h2)))
      (fun t env => Iff.intro
        (RTC.mono (fun _ _ h => (ih.2.2 t _).mp h))
        (RTC.mono (fun _ _ h => (ih.2.2 t _).mpr h))))

/-! ## Section 4: `k`-Head Tree-Walking Automata with Nested Pebbles -/

/-- Atomic tests of a `k`-head nested-pebble tree-walking automaton (Section 3, p. 7). -/
inductive PebTest (A : RankedAlphabet) (k numPebbles : Nat) where
  -- Test `lab_{i, sigma}`: head `i` visits a node labeled `sigma`.
  | lab (head : Fin k) (sigma : Fin A.numSyms) : PebTest A k numPebbles
  -- Test `peb_i(x)`: pebble `x` is currently placed on the node under head `i`.
  | peb (head : Fin k) (pebble : Fin numPebbles) : PebTest A k numPebbles
  -- Test `chno_{i, j}`: head `i` is on a node with child number `j.val + 1`.
  | chno (head : Fin k) (childIdx : Fin A.maxRank) : PebTest A k numPebbles
  deriving DecidableEq

/-- Operations of a `k`-head nested-pebble tree-walking automaton (Section 3, p. 7). -/
inductive PebOp (A : RankedAlphabet) (k numPebbles : Nat) where
  -- Move head `i` to the parent of its current node (`up_i`).
  | up (head : Fin k) : PebOp A k numPebbles
  -- Move head `i` to the `(j.val + 1)`-th child of its current node (`down_{i, j}`).
  | down (head : Fin k) (childIdx : Fin A.maxRank) : PebOp A k numPebbles
  -- Drop pebble `x` on the node under head `i` (`drop_i(x)`).
  | drop (head : Fin k) (pebble : Fin numPebbles) : PebOp A k numPebbles
  -- Retrieve the most recently dropped pebble `x` from anywhere (`retrieve(x)`).
  | retrieve (pebble : Fin numPebbles) : PebOp A k numPebbles
  deriving DecidableEq

/-- Instruction label `chi`: an operation, a positive test, or a negated test (Section 3, p. 7). -/
inductive PebLabel (A : RankedAlphabet) (k numPebbles : Nat) where
  -- Execute an operation `psi`.
  | op (o : PebOp A k numPebbles) : PebLabel A k numPebbles
  -- Execute a positive test `phi`.
  | posTest (t : PebTest A k numPebbles) : PebLabel A k numPebbles
  -- Execute a negated test `~phi`.
  | negTest (t : PebTest A k numPebbles) : PebLabel A k numPebbles
  deriving DecidableEq

/-- Complementary test-label relation (`chi1 = ~chi2` or `chi2 = ~chi1`). -/
def PebLabel.IsComplement {A : RankedAlphabet} {k numPebbles : Nat} :
    PebLabel A k numPebbles -> PebLabel A k numPebbles -> Prop
  | .posTest t1, .negTest t2 => t1 = t2
  | .negTest t1, .posTest t2 => t1 = t2
  | _, _ => False

/-- An instruction `<src, lbl, dst>` of a `k`-head nested-pebble tree-walking automaton. -/
structure PebInstr (A : RankedAlphabet) (k numStates numPebbles : Nat) where
  -- Source control state `p`.
  src : Fin numStates
  -- Operation or (possibly negated) test `chi`.
  lbl : PebLabel A k numPebbles
  -- Target control state `q`.
  dst : Fin numStates
  deriving DecidableEq

/-- A `k`-head tree-walking automaton with nested pebbles (Section 3, p. 7). -/
structure NPWA (A : RankedAlphabet) (k : Nat) where
  -- Number of finite control states `|Q|`.
  numStates : Nat
  -- Number of available pebbles `|X|`.
  numPebbles : Nat
  -- Initial control state `q_0`.
  init : Fin numStates
  -- Accepting state predicate `A subseteq Q`.
  acc : Fin numStates -> Bool
  -- Finite list of transition instructions `I`.
  instrs : List (PebInstr A k numStates numPebbles)

/-- Determinism predicate (Section 3, p. 7): distinct instructions from the same state
must carry complementary test labels. -/
def NPWA.IsDet {A : RankedAlphabet} {k : Nat} (M : NPWA A k) : Prop :=
  forall i1 i2 : PebInstr A k M.numStates M.numPebbles,
    Membership.mem M.instrs i1 -> Membership.mem M.instrs i2 ->
    i1.src = i2.src -> Not (i1 = i2) -> PebLabel.IsComplement i1.lbl i2.lbl

/-- Boolean decision procedure for complementary test labels. -/
def PebLabel.isCompBool {A : RankedAlphabet} {k numPebbles : Nat} :
    PebLabel A k numPebbles -> PebLabel A k numPebbles -> Bool
  | .posTest t1, .negTest t2 => decide (t1 = t2)
  | .negTest t1, .posTest t2 => decide (t1 = t2)
  | _, _ => false

/-- Soundness of `PebLabel.isCompBool`. -/
theorem PebLabel.isComplement_of_isCompBool {A : RankedAlphabet} {k numPebbles : Nat}
    (l1 l2 : PebLabel A k numPebbles) (h : l1.isCompBool l2 = true) : l1.IsComplement l2 := by
  cases l1 <;> cases l2 <;> simp [isCompBool, IsComplement] at h |-
  . exact h
  . exact h

/-- Boolean checker for `NPWA.IsDet`. -/
def NPWA.isDetBool {A : RankedAlphabet} {k : Nat} (M : NPWA A k) : Bool :=
  M.instrs.all fun i1 =>
    M.instrs.all fun i2 =>
      !(decide (i1.src = i2.src)) || decide (i1 = i2) || i1.lbl.isCompBool i2.lbl

/-- Soundness of `NPWA.isDetBool`: `M.isDetBool = true` implies `M.IsDet`. -/
theorem NPWA.isDet_of_isDetBool {A : RankedAlphabet} {k : Nat} (M : NPWA A k)
    (h : M.isDetBool = true) : M.IsDet := by
  intro i1 i2 h1 h2 hsrc hne
  unfold isDetBool at h
  have h1' := List.all_eq_true.mp h i1 h1
  have h2' := List.all_eq_true.mp h1' i2 h2
  simp only [hsrc, hne, decide_true, decide_false, Bool.not_true, Bool.false_or] at h2'
  exact PebLabel.isComplement_of_isCompBool i1.lbl i2.lbl h2'

/-- LIFO pebble stack stored top-first (head is the most recently dropped pebble). -/
abbrev PebStack {A : RankedAlphabet} (t : RankedTree A) (numPebbles : Nat) : Type :=
  List (Prod (Fin numPebbles) (Node t))

/-- Configuration `[p, u, alpha]` of an automaton `M` on tree `t` (Section 3, p. 7). -/
structure Config {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A) where
  -- Current control state `p in Q`.
  state : Fin M.numStates
  -- Current positions `u : Fin k -> Node t` of the `k` heads.
  heads : Fin k -> Node t
  -- Current LIFO stack `alpha` of dropped pebbles (top-first).
  stack : PebStack t M.numPebbles

/-- Initial configuration `[q_0, root^k, eps]` (Section 3, p. 7). -/
def initConfig {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A) : Config M t :=
  Config.mk M.init (rootTuple t k) []

/-- Update a single head `i` to node `w`, keeping all other heads fixed. -/
def updateHead {A : RankedAlphabet} {t : RankedTree A} {k : Nat}
    (u : Fin k -> Node t) (i : Fin k) (w : Node t) : Fin k -> Node t :=
  fun h => if h = i then w else u h

/-- Evaluate a positive atomic test `tst` on head tuple `u` and pebble stack `alpha`. -/
def evalTest {A : RankedAlphabet} {k numPebbles : Nat} (t : RankedTree A)
    (u : Fin k -> Node t) (alpha : PebStack t numPebbles) :
    PebTest A k numPebbles -> Prop
  | .lab i sigma => nodeLabel t (u i) = sigma
  | .peb i x => Membership.mem alpha (Prod.mk x (u i))
  | .chno i j => childNo (u i) = j.val + 1

/-- Single-instruction step relation `[p, u, alpha] |-_{ins} [q, v, beta]` (Section 3, p. 7). -/
def StepInstr {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (ins : PebInstr A k M.numStates M.numPebbles) (c1 c2 : Config M t) : Prop :=
  c1.state = ins.src /\ c2.state = ins.dst /\
  match ins.lbl with
  | .op (.up i) =>
    parentNode? t (c1.heads i) = some (c2.heads i) /\
    (forall h : Fin k, Not (h = i) -> c2.heads h = c1.heads h) /\
    c2.stack = c1.stack
  | .op (.down i j) =>
    childNode? t (c1.heads i) j = some (c2.heads i) /\
    (forall h : Fin k, Not (h = i) -> c2.heads h = c1.heads h) /\
    c2.stack = c1.stack
  | .op (.drop i x) =>
    Not (Membership.mem (c1.stack.map Prod.fst) x) /\
    c2.heads = c1.heads /\
    c2.stack = Prod.mk x (c1.heads i) :: c1.stack
  | .op (.retrieve x) =>
    c2.heads = c1.heads /\
    Exists fun w : Node t => c1.stack = Prod.mk x w :: c2.stack
  | .posTest tst =>
    evalTest t c1.heads c1.stack tst /\ c2.heads = c1.heads /\ c2.stack = c1.stack
  | .negTest tst =>
    Not (evalTest t c1.heads c1.stack tst) /\ c2.heads = c1.heads /\ c2.stack = c1.stack

/-- One-step configuration transition relation `|-_{M, t}` (Section 3, p. 7). -/
def Step {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (c1 c2 : Config M t) : Prop :=
  Exists fun ins => Membership.mem M.instrs ins /\ StepInstr M t ins c1 c2

/-- Multi-step reachability `|-*_{M, t}`. -/
def Reach {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (c1 c2 : Config M t) : Prop :=
  RTC (Step M t) c1 c2

/-- A configuration is halting if it has no outgoing step. -/
def IsHalting {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (c : Config M t) : Prop :=
  forall c', Not (Step M t c c')

/-- A configuration is accepting if it is halting at `root^k` with empty stack and `M.acc c.state`. -/
def IsAcceptingConfig {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (c : Config M t) : Prop :=
  IsHalting M t c /\ c.heads = rootTuple t k /\ c.stack = [] /\ M.acc c.state = true

/-- Acceptance of tree `t` by automaton `M`: `t in L(M)` (Section 3, p. 7). -/
def Accepts {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A) : Prop :=
  Exists fun c : Config M t => Reach M t (initConfig M t) c /\ IsAcceptingConfig M t c

/-- Always-halting automaton: on every tree `t`, reaches a halting configuration at `root^k`
with empty pebble stack. -/
def AlwaysHalts {A : RankedAlphabet} {k : Nat} (M : NPWA A k) : Prop :=
  forall t : RankedTree A,
    Exists fun c : Config M t =>
      Reach M t (initConfig M t) c /\ IsHalting M t c /\
      c.heads = rootTuple t k /\ c.stack = []

/-- Every single instruction determines its successor configuration uniquely. -/
theorem stepInstr_unique {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (ins : PebInstr A k M.numStates M.numPebbles) {c c1 c2 : Config M t}
    (h1 : StepInstr M t ins c c1) (h2 : StepInstr M t ins c c2) : c1 = c2 := by
  cases c1 with
  | mk s1 hd1 st1 =>
    cases c2 with
    | mk s2 hd2 st2 =>
      have hseq : s1 = s2 := h1.2.1.trans h2.2.1.symm
      subst hseq
      have hb1 := h1.2.2
      have hb2 := h2.2.2
      cases hl : ins.lbl with
      | op o =>
        rw [hl] at hb1 hb2
        cases o with
        | up i =>
          dsimp only at hb1 hb2
          have hhd : hd1 = hd2 := by
            funext h
            by_cases hi : h = i
            . subst hi; rw [hb1.1] at hb2; exact Option.some.inj hb2.1
            . rw [hb1.2.1 h hi, hb2.2.1 h hi]
          rw [hhd, hb1.2.2, hb2.2.2]
        | down i j =>
          dsimp only at hb1 hb2
          have hhd : hd1 = hd2 := by
            funext h
            by_cases hi : h = i
            . subst hi; rw [hb1.1] at hb2; exact Option.some.inj hb2.1
            . rw [hb1.2.1 h hi, hb2.2.1 h hi]
          rw [hhd, hb1.2.2, hb2.2.2]
        | drop i x =>
          dsimp only at hb1 hb2
          rw [hb1.2.1, hb2.2.1, hb1.2.2, hb2.2.2]
        | retrieve x =>
          dsimp only at hb1 hb2
          cases hb1.2 with
          | intro w1 hw1 =>
            cases hb2.2 with
            | intro w2 hw2 =>
              rw [hw1] at hw2
              rw [hb1.1, hb2.1, (List.cons.inj hw2).2]
      | posTest _ =>
        rw [hl] at hb1 hb2
        dsimp only at hb1 hb2
        rw [hb1.2.1, hb2.2.1, hb1.2.2, hb2.2.2]
      | negTest _ =>
        rw [hl] at hb1 hb2
        dsimp only at hb1 hb2
        rw [hb1.2.1, hb2.2.1, hb1.2.2, hb2.2.2]

/-- A deterministic `NPWA` has a functional one-step transition relation `Step M t`. -/
theorem step_deterministic {A : RankedAlphabet} {k : Nat} {M : NPWA A k}
    (hdet : M.IsDet) (t : RankedTree A) {c c1 c2 : Config M t}
    (h1 : Step M t c c1) (h2 : Step M t c c2) : c1 = c2 := by
  cases h1 with
  | intro i1 hi1 =>
    cases h2 with
    | intro i2 hi2 =>
      by_cases heq : i1 = i2
      . subst heq; exact stepInstr_unique M t i1 hi1.2 hi2.2
      . have hcomp := hdet i1 i2 hi1.1 hi2.1 (hi1.2.1.symm.trans hi2.2.1) heq
        have hb1 := hi1.2.2.2
        have hb2 := hi2.2.2.2
        cases hl1 : i1.lbl <;> cases hl2 : i2.lbl <;>
          simp [hl1, hl2, PebLabel.IsComplement] at hcomp hb1 hb2
        . subst hcomp; exact absurd hb1.1 hb2.1
        . subst hcomp; exact absurd hb2.1 hb1.1

/-- In a deterministic `NPWA`, any configuration reaches at most one halting configuration. -/
theorem reach_halting_unique {A : RankedAlphabet} {k : Nat} {M : NPWA A k}
    (hdet : M.IsDet) (t : RankedTree A) {c c1 c2 : Config M t}
    (hr1 : Reach M t c c1) (hh1 : IsHalting M t c1)
    (hr2 : Reach M t c c2) (hh2 : IsHalting M t c2) : c1 = c2 := by
  induction hr1 with
  | refl _ =>
    cases hr2 with
    | refl _ => rfl
    | step hst _ => exact absurd hst (hh1 _)
  | step hxy _ ih =>
    cases hr2 with
    | refl _ => exact absurd hxy (hh2 _)
    | step hxy' hy'z =>
      have hy := step_deterministic hdet t hxy hxy'
      subst hy
      exact ih hh1 hy'z

/-- Tree language class `DPW_k A` (deterministic `k`-head nested-pebble automata). -/
def InDPWkA (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun M : NPWA A k => M.IsDet /\ forall t : RankedTree A, Accepts M t <-> L t

/-- Tree language class `NPW_k A` (nondeterministic `k`-head nested-pebble automata). -/
def InNPWkA (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun M : NPWA A k => forall t : RankedTree A, Accepts M t <-> L t

/-! ## Section 5: Monadic Trees (Strings) and Concrete Paper Examples -/

/-- Monadic ranked alphabet `Sigma union {bot}` encoding strings over `Fin m` (Section 2, p. 3). -/
def stringAlphabet (m : Nat) : RankedAlphabet where
  numSyms := m + 1
  rank := fun s => if s.val < m then 1 else 0

/-- Encode a string `w : List (Fin m)` as a monadic ranked tree over `stringAlphabet m`. -/
def stringToTree {m : Nat} : List (Fin m) -> RankedTree (stringAlphabet m)
  | [] =>
    leafTree (Fin.mk m (Nat.lt_succ_self m)) (by simp [stringAlphabet])
  | a :: ws =>
    unaryTree (Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) (stringToTree ws)

/-- Decode a monadic ranked tree over `stringAlphabet m` back into a string `List (Fin m)`. -/
def treeToString {m : Nat} : RankedTree (stringAlphabet m) -> List (Fin m)
  | .node lbl ch =>
    if h : lbl.val < m then
      Fin.mk lbl.val h :: treeToString (ch (Fin.mk 0 (by simp [stringAlphabet, h])))
    else
      []

/-- `treeToString` is a left inverse to `stringToTree`. -/
theorem treeToString_stringToTree {m : Nat} :
    forall w : List (Fin m), treeToString (stringToTree w) = w
  | [] => by simp [stringToTree, leafTree, treeToString]
  | a :: ws => by
    simp only [stringToTree, unaryTree, treeToString, a.isLt, dite_true]
    rw [treeToString_stringToTree ws]

/-- `stringToTree` is a left inverse to `treeToString`. -/
theorem stringToTree_treeToString {m : Nat} :
    forall t : RankedTree (stringAlphabet m), stringToTree (treeToString t) = t
  | .node lbl ch => by
    unfold treeToString
    by_cases h : lbl.val < m
    . simp only [h, dite_true, stringToTree, unaryTree]
      congr 1
      funext j
      have hj0 : j = Fin.mk 0 (by simp [stringAlphabet, h]) := by
        apply Fin.ext
        have hlt := j.isLt
        simp only [stringAlphabet, h, ite_true] at hlt
        dsimp only
        omega
      rw [hj0]
      exact stringToTree_treeToString (ch (Fin.mk 0 (by simp [stringAlphabet, h])))
    . simp only [h, dite_false, stringToTree, leafTree]
      have hlbleq : lbl = Fin.mk m (Nat.lt_succ_self m) := by
        apply Fin.ext
        have hlt : lbl.val < m + 1 := lbl.isLt
        dsimp only
        omega
      subst hlbleq
      congr 1
      funext j
      have h0 : (stringAlphabet m).rank (Fin.mk m (Nat.lt_succ_self m)) = 0 := by
        simp [stringAlphabet]
      exact absurd (Nat.lt_of_lt_of_eq j.isLt h0) (Nat.not_lt_zero j.val)

/-- Ranked alphabet `Sigma = {a (rank 0), b (rank 0), c (rank 2)}` of Examples 2.1 & 3.2. -/
def abcAlphabet : RankedAlphabet where
  numSyms := 3
  rank := fun s => if s.val = 2 then 2 else 0

/-- Symbol `a` (rank 0) in `abcAlphabet`. -/
def symA : Fin abcAlphabet.numSyms := Fin.mk 0 (by decide)

/-- Symbol `b` (rank 0) in `abcAlphabet`. -/
def symB : Fin abcAlphabet.numSyms := Fin.mk 1 (by decide)

/-- Symbol `c` (rank 2) in `abcAlphabet`. -/
def symC : Fin abcAlphabet.numSyms := Fin.mk 2 (by decide)

/-- `abcAlphabet.maxRank = 2`. -/
theorem abcAlphabet_maxRank : abcAlphabet.maxRank = 2 := by decide

/-- Left child index `0 : Fin abcAlphabet.maxRank`. -/
def leftIdx : Fin abcAlphabet.maxRank := Fin.mk 0 (by rw [abcAlphabet_maxRank]; decide)

/-- Right child index `1 : Fin abcAlphabet.maxRank`. -/
def rightIdx : Fin abcAlphabet.maxRank := Fin.mk 1 (by rw [abcAlphabet_maxRank]; decide)

/-- Leaf tree `a` over `abcAlphabet`. -/
def treeA : RankedTree abcAlphabet := leafTree symA rfl

/-- Leaf tree `b` over `abcAlphabet`. -/
def treeB : RankedTree abcAlphabet := leafTree symB rfl

/-- Binary node `c(l, r)` over `abcAlphabet`. -/
def treeC (l r : RankedTree abcAlphabet) : RankedTree abcAlphabet := binaryTree symC l r

/-- A node `z` is branching (Example 2.1, p. 5) iff `z` is labeled `c` and both its left
and right subtrees contain an `a`-labeled leaf. -/
def IsBranching {t : RankedTree abcAlphabet} (z : Node t) : Prop :=
  nodeLabel t z = symC /\
  (Exists fun l : Node t => IsChild t leftIdx z l /\
    Exists fun la : Node t => IsAncestor t l la /\ nodeLabel t la = symA) /\
  (Exists fun r : Node t => IsChild t rightIdx z r /\
    Exists fun ra : Node t => IsAncestor t r ra /\ nodeLabel t ra = symA)

/-- `y` is the lowest strict branching ancestor of `x` (`psi(x, y)` in Example 2.1, p. 5). -/
def IsLowestBranchingAnc {t : RankedTree abcAlphabet} (x y : Node t) : Prop :=
  IsAncestor t y x /\ Not (y = x) /\ IsBranching y /\
  forall z : Node t, IsAncestor t y z -> IsAncestor t z x ->
    Not (z = y) -> Not (z = x) -> Not (IsBranching z)

/-- Ancestors of a fixed node `x` are linearly ordered by `IsAncestor`. -/
theorem ancestor_total_on_path {A : RankedAlphabet} {t : RankedTree A} {x y1 y2 : Node t}
    (h1 : IsAncestor t y1 x) (h2 : IsAncestor t y2 x) :
    IsAncestor t y1 y2 \/ IsAncestor t y2 y1 := by
  cases h1 with
  | intro s1 hs1 =>
    cases h2 with
    | intro s2 hs2 =>
      cases Nat.le_total y1.val.length y2.val.length with
      | inl hle =>
        have htake : y1.val = y2.val.take y1.val.length := by
          have h := congrArg (List.take y1.val.length) (hs1.symm.trans hs2)
          rw [List.take_left, List.take_append_of_le_length hle] at h
          exact h
        have hres := (List.take_append_drop y1.val.length y2.val).symm
        rw [<- htake] at hres
        exact Or.inl (Exists.intro (y2.val.drop y1.val.length) hres)
      | inr hge =>
        have htake : y2.val = y1.val.take y2.val.length := by
          have h := congrArg (List.take y2.val.length) (hs2.symm.trans hs1)
          rw [List.take_left, List.take_append_of_le_length hge] at h
          exact h
        have hres := (List.take_append_drop y2.val.length y1.val).symm
        rw [<- htake] at hres
        exact Or.inr (Exists.intro (y1.val.drop y2.val.length) hres)

/-- `IsLowestBranchingAnc` is functional. -/
theorem isLowestBranchingAnc_unique {t : RankedTree abcAlphabet} {x y1 y2 : Node t}
    (h1 : IsLowestBranchingAnc x y1) (h2 : IsLowestBranchingAnc x y2) : y1 = y2 := by
  by_cases heq : y1 = y2
  . exact heq
  . cases ancestor_total_on_path h1.1 h2.1 with
    | inl h12 => exact absurd h2.2.2.1 (h1.2.2.2 y2 h12 h2.1 (Ne.symm heq) h2.2.1)
    | inr h21 => exact absurd h1.2.2.1 (h2.2.2.2 y1 h21 h1.1 heq h1.2.1)

/-- Second-lowest strict branching ancestor relation `phi(x, y)`. -/
def IsSecondLowestBranchingAnc {t : RankedTree abcAlphabet} (x y : Node t) : Prop :=
  Exists fun z : Node t => IsLowestBranchingAnc x z /\ IsLowestBranchingAnc z y

/-- `IsSecondLowestBranchingAnc` is functional. -/
theorem isSecondLowestBranchingAnc_unique {t : RankedTree abcAlphabet} {x y1 y2 : Node t}
    (h1 : IsSecondLowestBranchingAnc x y1) (h2 : IsSecondLowestBranchingAnc x y2) : y1 = y2 := by
  cases h1 with
  | intro z1 hz1 =>
    cases h2 with
    | intro z2 hz2 =>
      have hz := isLowestBranchingAnc_unique hz1.1 hz2.1
      subst hz
      exact isLowestBranchingAnc_unique hz1.2 hz2.2

/-- First-order formula expressing `IsBranching(z)` in context `n` (Example 2.1, p. 5). -/
def branchingFormula {n : Nat} (z : Fin n) : Formula abcAlphabet 1 n :=
  let z1 : Fin (n + 1) := Fin.mk z.val (Nat.lt_succ_of_lt z.isLt)
  let c1 : Fin (n + 1) := Fin.mk n (Nat.lt_succ_self n)
  let c2 : Fin (n + 2) := Fin.mk n (by omega)
  let l2 : Fin (n + 2) := Fin.mk (n + 1) (by omega)
  let hasA (j : Fin abcAlphabet.maxRank) : Formula abcAlphabet 1 n :=
    .ex (.conj (.edg j z1 c1) (.ex (.conj (.anc c2 l2) (.lab symA l2))))
  .conj (.lab symC z) (.conj (hasA leftIdx) (hasA rightIdx))

/-- Semantics of `branchingFormula`. -/
theorem evalFormula_branchingFormula {t : RankedTree abcAlphabet} {n : Nat}
    (z : Fin n) (env : Fin n -> Node t) :
    evalFormula t (branchingFormula z) env <-> IsBranching (env z) := by
  unfold branchingFormula IsBranching
  simp only [evalFormula]
  have hz1 : forall w : Node t, snocEnv env w (Fin.mk z.val (Nat.lt_succ_of_lt z.isLt)) = env z :=
    fun w => by unfold snocEnv; simp [z.isLt]
  have hc1 : forall w : Node t, snocEnv env w (Fin.mk n (Nat.lt_succ_self n)) = w :=
    fun w => by unfold snocEnv; simp
  have hc2 : forall w la : Node t, snocEnv (snocEnv env w) la (Fin.mk n (by omega)) = w :=
    fun w la => by unfold snocEnv; simp
  have hl2 : forall w la : Node t, snocEnv (snocEnv env w) la (Fin.mk (n + 1) (by omega)) = la :=
    fun w la => by unfold snocEnv; simp
  simp only [hz1, hc1, hc2, hl2]

/-- Formula `psi(x, y)`: `y` is the lowest strict branching ancestor of `x` (Example 2.1, p. 5). -/
def psiExample21 {n : Nat} (x y : Fin n) : Formula abcAlphabet 1 n :=
  let x1 : Fin (n + 1) := Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)
  let y1 : Fin (n + 1) := Fin.mk y.val (Nat.lt_succ_of_lt y.isLt)
  let z1 : Fin (n + 1) := Fin.mk n (Nat.lt_succ_self n)
  .conj (.anc y x) (.conj (.neg (.eq y x)) (.conj (branchingFormula y)
    (.all (.disj (.neg (.conj (.anc y1 z1)
      (.conj (.anc z1 x1) (.conj (.neg (.eq z1 y1)) (.neg (.eq z1 x1))))))
      (.neg (branchingFormula z1))))))

/-- Semantics of `psiExample21`. -/
theorem evalFormula_psiExample21 {t : RankedTree abcAlphabet} {n : Nat}
    (x y : Fin n) (env : Fin n -> Node t) :
    evalFormula t (psiExample21 x y) env <-> IsLowestBranchingAnc (env x) (env y) := by
  unfold psiExample21 IsLowestBranchingAnc
  simp only [evalFormula, evalFormula_branchingFormula]
  have hx1 : forall w : Node t, snocEnv env w (Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)) = env x :=
    fun w => by unfold snocEnv; simp [x.isLt]
  have hy1 : forall w : Node t, snocEnv env w (Fin.mk y.val (Nat.lt_succ_of_lt y.isLt)) = env y :=
    fun w => by unfold snocEnv; simp [y.isLt]
  have hz1 : forall w : Node t, snocEnv env w (Fin.mk n (Nat.lt_succ_self n)) = w :=
    fun w => by unfold snocEnv; simp
  simp only [hx1, hy1, hz1]
  constructor
  . intro h
    refine And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 ?_))
    intro z hyz hzx hzy hzxNe
    cases h.2.2.2 z with
    | inl hneg => exact absurd (And.intro hyz (And.intro hzx (And.intro hzy hzxNe))) hneg
    | inr hnbr => exact hnbr
  . intro h
    refine And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 ?_))
    intro z
    cases Classical.em (IsAncestor t (env y) z /\ IsAncestor t z (env x) /\
        Not (z = env y) /\ Not (z = env x)) with
    | inl hc => exact Or.inr (h.2.2.2 z hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    | inr hn => exact Or.inl hn

/-- Formula `phi(x, y) := exists z, psi(x, z) /\ psi(z, y)` in context `1 + 2 * 1 = 3`. -/
def phiExample21Body : Formula abcAlphabet 1 (1 + 2 * 1) :=
  .ex (.conj (psiExample21 (Fin.mk 1 (by decide)) (Fin.mk 3 (by decide)))
             (psiExample21 (Fin.mk 3 (by decide)) (Fin.mk 2 (by decide))))

/-- `phiExample21Body` is `IsDTC` and functional. -/
theorem phiExample21Body_isDTC_and_functional :
    IsDTC phiExample21Body /\ IsFunctional phiExample21Body := by
  have hbr : forall {n : Nat} (z : Fin n), IsDTC (branchingFormula z) :=
    fun z => And.intro trivial (And.intro
      (And.intro trivial (And.intro trivial trivial))
      (And.intro trivial (And.intro trivial trivial)))
  have hpsi : forall {n : Nat} (x y : Fin n), IsDTC (psiExample21 x y) :=
    fun x y => And.intro trivial (And.intro trivial (And.intro (hbr y)
      (And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial))) (hbr _))))
  constructor
  . exact And.intro (hpsi _ _) (hpsi _ _)
  . intro t env a b1 b2 h1 h2
    unfold phiExample21Body at h1 h2
    simp only [evalFormula, evalFormula_psiExample21] at h1 h2
    have hev : forall (b : Fin 1 -> Node t) (w : Node t),
        snocEnv (append2k env a b) w (Fin.mk 1 (by decide)) = a (Fin.mk 0 (by decide)) /\
        snocEnv (append2k env a b) w (Fin.mk 2 (by decide)) = b (Fin.mk 0 (by decide)) /\
        snocEnv (append2k env a b) w (Fin.mk 3 (by decide)) = w := by
      intro b w; unfold snocEnv append2k; simp
    cases h1 with
    | intro w1 hw1 =>
      cases h2 with
      | intro w2 hw2 =>
        have e1 := hev b1 w1
        have e2 := hev b2 w2
        rw [e1.1, e1.2.1, e1.2.2] at hw1
        rw [e2.1, e2.2.1, e2.2.2] at hw2
        have h0 := isSecondLowestBranchingAnc_unique (Exists.intro w1 hw1) (Exists.intro w2 hw2)
        funext i
        have hi : i = Fin.mk 0 (by decide) := Fin.ext (by have := i.isLt; omega)
        subst hi; exact h0

/-- Weakened `phi` body in context `2 + 2 * 1` for Example 2.1's transitive closure. -/
def example21TCBody : Formula abcAlphabet 1 (2 + 2 * 1) :=
  renameVars (liftVar2k 1 (fun _ : Fin 1 => Fin.mk 0 (by decide) : Fin 1 -> Fin 2))
    phiExample21Body

/-- Closed `FO+DTC^1` formula for Example 2.1 (p. 5). -/
def example21Formula : Formula abcAlphabet 1 0 :=
  .all (.disj (.neg (.lab symA (Fin.mk 0 (by decide))))
    (.ex (.conj
      (.tc example21TCBody (fun _ => Fin.mk 0 (by decide)) (fun _ => Fin.mk 1 (by decide)))
      (.neg (.ex (psiExample21 (Fin.mk 1 (by decide)) (Fin.mk 2 (by decide))))))))

/-- `example21Formula` belongs to `FO+DTC^1`. -/
theorem example21Formula_isDTC : IsDTC example21Formula := by
  have hb := phiExample21Body_isDTC_and_functional
  have hbr : forall {n : Nat} (z : Fin n), IsDTC (branchingFormula z) :=
    fun z => And.intro trivial (And.intro
      (And.intro trivial (And.intro trivial trivial))
      (And.intro trivial (And.intro trivial trivial)))
  refine And.intro trivial (And.intro
    (And.intro (isDTC_renameVars _ _ hb.1) (isFunctional_renameVars _ _ hb.2))
    (And.intro trivial (And.intro trivial (And.intro (hbr _)
      (And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial))) (hbr _))))))

/-- Direct language specification of Example 2.1: every `a`-labeled node reaches via two-step
upward branching jumps a node with no strict branching ancestor. -/
def EvenBranchingSpec (t : RankedTree abcAlphabet) : Prop :=
  forall x : Node t, nodeLabel t x = symA ->
    Exists fun y : Node t =>
      RTC IsSecondLowestBranchingAnc x y /\ forall z : Node t, Not (IsLowestBranchingAnc y z)

/-- Exact equivalence `FormulaLang example21Formula t <-> EvenBranchingSpec t`. -/
theorem example21_equiv (t : RankedTree abcAlphabet) :
    FormulaLang example21Formula t <-> EvenBranchingSpec t := by
  unfold FormulaLang example21Formula EvenBranchingSpec
  simp only [evalFormula]
  have hstep : forall (x y : Node t) (a b : Fin 1 -> Node t),
      evalFormula t example21TCBody (append2k (snocEnv (snocEnv emptyEnv x) y) a b) <->
      IsSecondLowestBranchingAnc (a (Fin.mk 0 (by decide))) (b (Fin.mk 0 (by decide))) := by
    intro x y a b
    unfold example21TCBody
    rw [evalFormula_renameVars, append2k_comp_liftVar2k]
    unfold phiExample21Body IsSecondLowestBranchingAnc
    simp only [evalFormula, evalFormula_psiExample21]
    have h123 : forall w : Node t,
        snocEnv (append2k (fun _ : Fin 1 => snocEnv (snocEnv emptyEnv x) y (Fin.mk 0 (by decide))) a b) w
          (Fin.mk 1 (by decide)) = a (Fin.mk 0 (by decide)) /\
        snocEnv (append2k (fun _ : Fin 1 => snocEnv (snocEnv emptyEnv x) y (Fin.mk 0 (by decide))) a b) w
          (Fin.mk 2 (by decide)) = b (Fin.mk 0 (by decide)) /\
        snocEnv (append2k (fun _ : Fin 1 => snocEnv (snocEnv emptyEnv x) y (Fin.mk 0 (by decide))) a b) w
          (Fin.mk 3 (by decide)) = w := fun w => by unfold snocEnv append2k; simp
    constructor
    . intro h; cases h with | intro w hw =>
        rw [(h123 w).1, (h123 w).2.1, (h123 w).2.2] at hw; exact Exists.intro w hw
    . intro h; cases h with | intro w hw =>
        exact Exists.intro w (by rw [(h123 w).1, (h123 w).2.1, (h123 w).2.2]; exact hw)
  have hrtcIff : forall (x y : Node t),
      RTC (fun a b : Fin 1 -> Node t =>
        evalFormula t example21TCBody (append2k (snocEnv (snocEnv emptyEnv x) y) a b))
        (fun _ => x) (fun _ => y) <->
      RTC IsSecondLowestBranchingAnc x y := by
    intro x y
    constructor
    . intro hr
      exact RTC.map (fun u : Fin 1 -> Node t => u (Fin.mk 0 (by decide)))
        (fun a b h => (hstep x y a b).mp h) hr
    . intro hr
      exact RTC.map (fun u : Node t => (fun _ : Fin 1 => u))
        (fun a b h => (hstep x y (fun _ => a) (fun _ => b)).mpr h) hr
  constructor
  . intro hall x hxa
    have hx0 : snocEnv emptyEnv x (Fin.mk 0 (by decide)) = x := by unfold snocEnv; simp
    cases hall x with
    | inl hnot => rw [hx0] at hnot; exact absurd hxa hnot
    | inr hy =>
      cases hy with
      | intro y hySpec =>
        have h0 : snocEnv (snocEnv emptyEnv x) y (Fin.mk 0 (by decide)) = x := by unfold snocEnv; simp
        have h1 : snocEnv (snocEnv emptyEnv x) y (Fin.mk 1 (by decide)) = y := by unfold snocEnv; simp
        refine Exists.intro y (And.intro ?_ ?_)
        . have hrtc := hySpec.1; simp only [h0, h1] at hrtc; exact (hrtcIff x y).mp hrtc
        . intro z hz
          apply hySpec.2
          refine Exists.intro z ?_
          rw [evalFormula_psiExample21]
          have h1' : snocEnv (snocEnv (snocEnv emptyEnv x) y) z (Fin.mk 1 (by decide)) = y := by
            unfold snocEnv; simp
          have h2' : snocEnv (snocEnv (snocEnv emptyEnv x) y) z (Fin.mk 2 (by decide)) = z := by
            unfold snocEnv; simp
          rw [h1', h2']; exact hz
  . intro hspec x
    have hx0 : snocEnv emptyEnv x (Fin.mk 0 (by decide)) = x := by unfold snocEnv; simp
    by_cases hxa : nodeLabel t x = symA
    . right
      cases hspec x hxa with
      | intro y hySpec =>
        have h0 : snocEnv (snocEnv emptyEnv x) y (Fin.mk 0 (by decide)) = x := by unfold snocEnv; simp
        have h1 : snocEnv (snocEnv emptyEnv x) y (Fin.mk 1 (by decide)) = y := by unfold snocEnv; simp
        refine Exists.intro y (And.intro ?_ ?_)
        . simp only [h0, h1]; exact (hrtcIff x y).mpr hySpec.1
        . intro hzEx
          cases hzEx with
          | intro z hz =>
            rw [evalFormula_psiExample21] at hz
            have h1' : snocEnv (snocEnv (snocEnv emptyEnv x) y) z (Fin.mk 1 (by decide)) = y := by
              unfold snocEnv; simp
            have h2' : snocEnv (snocEnv (snocEnv emptyEnv x) y) z (Fin.mk 2 (by decide)) = z := by
              unfold snocEnv; simp
            rw [h1', h2'] at hz
            exact hySpec.2 z hz
    . left; rw [hx0]; exact hxa

/-- Example 2.1 positive witness: `c(a, b)` has `0` branching nodes on the path to `a`. -/
theorem example21_witness_cab : FormulaLang example21Formula (treeC treeA treeB) := by
  rw [example21_equiv]
  intro x _
  refine Exists.intro x (And.intro (RTC.refl x) ?_)
  intro z hz
  have hbr := hz.2.2.1
  cases hzv : z.val with
  | nil =>
    cases hbr.2.2 with
    | intro r hr =>
      have hrval : r.val = [1] := by rw [IsChild, hzv] at hr; exact hr.1
      cases hr.2 with
      | intro ra hra =>
        cases hra.1 with
        | intro suf hsuf =>
          rw [hrval] at hsuf
          cases suf with
          | nil =>
            have hreq : ra = Subtype.mk [1] (by decide) := Node.ext (by simpa using hsuf)
            rw [hreq] at hra
            exact absurd hra.2 (by decide)
          | cons _ _ =>
            have hv := ra.property
            rw [hsuf] at hv
            simp [validPath, treeC, treeB, binaryTree, leafTree, symC, symB, abcAlphabet] at hv
  | cons d ds =>
    have hv := z.property
    rw [hzv] at hv
    cases d with
    | zero =>
      cases ds with
      | nil =>
        have hzeq : z = Subtype.mk [0] (by decide) := Node.ext hzv
        rw [hzeq] at hbr
        exact absurd hbr.1 (by decide)
      | cons _ _ =>
        simp [validPath, treeC, treeA, binaryTree, leafTree, symC, symA, abcAlphabet] at hv
    | succ d' =>
      cases d' with
      | zero =>
        cases ds with
        | nil =>
          have hzeq : z = Subtype.mk [1] (by decide) := Node.ext hzv
          rw [hzeq] at hbr
          exact absurd hbr.1 (by decide)
        | cons _ _ =>
          simp [validPath, treeC, treeB, binaryTree, leafTree, symC, symB, abcAlphabet] at hv
      | succ _ =>
        simp [validPath, treeC, binaryTree, symC, abcAlphabet] at hv
        omega

/-- Example 2.1 negative witness: `c(a, a)` has `1` (odd) branching node on paths to `a`. -/
theorem example21_witness_caa_not : Not (FormulaLang example21Formula (treeC treeA treeA)) := by
  rw [example21_equiv]
  intro hspec
  let leftLeaf : Node (treeC treeA treeA) := Subtype.mk [0] (by decide)
  let rightLeaf : Node (treeC treeA treeA) := Subtype.mk [1] (by decide)
  let rt : Node (treeC treeA treeA) := rootNode (treeC treeA treeA)
  have hbrRt : IsBranching rt :=
    And.intro rfl (And.intro
      (Exists.intro leftLeaf (And.intro rfl (Exists.intro leftLeaf (And.intro (isAncestor_refl _ _) rfl))))
      (Exists.intro rightLeaf (And.intro rfl (Exists.intro rightLeaf (And.intro (isAncestor_refl _ _) rfl)))))
  have hlow : IsLowestBranchingAnc leftLeaf rt := by
    refine And.intro (rootNode_isAncestor _ _) (And.intro (by decide) (And.intro hbrRt ?_))
    intro z _ hzx hzy hzxNe
    cases hzx with
    | intro suf hsuf =>
      have hzlen : z.val.length <= 1 := by
        have := congrArg List.length hsuf
        simp [leftLeaf, List.length_append] at this
        omega
      cases hzv : z.val with
      | nil => exact absurd (Node.ext (by rw [hzv]; rfl)) hzy
      | cons d ds =>
        cases ds with
        | cons _ _ => rw [hzv] at hzlen; simp at hzlen
        | nil =>
          rw [hzv] at hsuf
          cases suf with
          | nil =>
            have hd0 : d = 0 := (by simpa [leftLeaf] using hsuf : 0 = d).symm
            subst hd0
            exact absurd (Node.ext hzv) hzxNe
          | cons _ _ =>
            have := congrArg List.length hsuf
            simp [leftLeaf] at this
  have hnoAboveRt : forall w : Node (treeC treeA treeA), Not (IsLowestBranchingAnc rt w) := by
    intro w hw
    cases hw.1 with
    | intro suf hsuf =>
      have hlen := congrArg List.length hsuf
      simp [rt, rootNode_val, List.length_append] at hlen
      have hnil : w.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hw.2.1 (Node.ext (by rw [hnil]; rfl))
  cases hspec leftLeaf rfl with
  | intro y hy =>
    cases hy.1 with
    | refl _ => exact hy.2 rt hlow
    | step hsec _ =>
      cases hsec with
      | intro z hz =>
        have hzrt := isLowestBranchingAnc_unique hz.1 hlow
        subst hzrt
        exact hnoAboveRt _ hz.2

/-- Direct recursive specification of Example 3.2 (pp. 7-8): all leaves are labeled `a`. -/
def allLeavesA : RankedTree abcAlphabet -> Prop
  | .node lbl ch =>
    if h : lbl = symC then
      allLeavesA (ch (Fin.mk 0 (by rw [h]; decide))) /\
      allLeavesA (ch (Fin.mk 1 (by rw [h]; decide)))
    else
      lbl = symA

/-- Head 0 of a 1-head automaton. -/
def ex32Head0 : Fin 1 := Fin.mk 0 (by decide)

/-- Exact 9-state, 11-instruction deterministic single-head 0-pebble automaton from Example 3.2
(pp. 7-8): states `0=1, 1=1', 2=1'', 3=2, 4=2', 5=3, 6=3', 7=3'', 8=h`. -/
def example32Automaton : NPWA abcAlphabet 1 where
  numStates := 9
  numPebbles := 0
  init := Fin.mk 0 (by decide)
  acc := fun s => decide (s.val = 8)
  instrs :=
    [ PebInstr.mk (Fin.mk 0 (by decide)) (.posTest (.lab ex32Head0 symC))      (Fin.mk 1 (by decide)),
      PebInstr.mk (Fin.mk 1 (by decide)) (.op (.down ex32Head0 leftIdx))       (Fin.mk 0 (by decide)),
      PebInstr.mk (Fin.mk 0 (by decide)) (.negTest (.lab ex32Head0 symC))      (Fin.mk 2 (by decide)),
      PebInstr.mk (Fin.mk 2 (by decide)) (.posTest (.lab ex32Head0 symA))      (Fin.mk 5 (by decide)),
      PebInstr.mk (Fin.mk 5 (by decide)) (.posTest (.chno ex32Head0 rightIdx)) (Fin.mk 6 (by decide)),
      PebInstr.mk (Fin.mk 6 (by decide)) (.op (.up ex32Head0))                 (Fin.mk 5 (by decide)),
      PebInstr.mk (Fin.mk 5 (by decide)) (.negTest (.chno ex32Head0 rightIdx)) (Fin.mk 7 (by decide)),
      PebInstr.mk (Fin.mk 7 (by decide)) (.posTest (.chno ex32Head0 leftIdx))  (Fin.mk 3 (by decide)),
      PebInstr.mk (Fin.mk 7 (by decide)) (.negTest (.chno ex32Head0 leftIdx))  (Fin.mk 8 (by decide)),
      PebInstr.mk (Fin.mk 3 (by decide)) (.op (.up ex32Head0))                 (Fin.mk 4 (by decide)),
      PebInstr.mk (Fin.mk 4 (by decide)) (.op (.down ex32Head0 rightIdx))      (Fin.mk 0 (by decide)) ]

/-- `example32Automaton` is deterministic (`IsDet`). -/
theorem example32Automaton_isDet : example32Automaton.IsDet :=
  example32Automaton.isDet_of_isDetBool (by decide)

/-- `subtreeAt` on the empty path returns the tree itself. -/
theorem subtreeAt_nil {A : RankedAlphabet} :
    forall (t : RankedTree A) (hp : validPath t [] = true), subtreeAt t [] hp = t
  | .node _ _, _ => rfl

/-- Subtree-run invariant for Example 3.2: starting in state `0` (`1`) at `u`, the automaton
reaches state `5` (`3`) at `u` if `allLeavesA (subtreeAt t u)` holds, and otherwise halts
at a `b`-leaf in state `2` (`1''`). -/
theorem example32_subtree_run (t : RankedTree abcAlphabet) :
    forall (sub : RankedTree abcAlphabet) (u : Node t),
      subtreeAt t u.val u.property = sub ->
      (allLeavesA sub ->
        Reach example32Automaton t
          (Config.mk (Fin.mk 0 (by decide)) (fun _ => u) [])
          (Config.mk (Fin.mk 5 (by decide)) (fun _ => u) [])) /\
      (Not (allLeavesA sub) ->
        Exists fun bLeaf : Node t =>
          Reach example32Automaton t
            (Config.mk (Fin.mk 0 (by decide)) (fun _ => u) [])
            (Config.mk (Fin.mk 2 (by decide)) (fun _ => bLeaf) []) /\
          IsHalting example32Automaton t
            (Config.mk (Fin.mk 2 (by decide)) (fun _ => bLeaf) [])) := by
  intro sub
  induction sub with
  | node lbl ch ih =>
    intro u hsub
    have hlab : nodeLabel t u = lbl := by unfold nodeLabel; rw [hsub]; rfl
    have h0only : forall h : Fin 1, Not (h = Fin.mk 0 (by decide)) -> False :=
      fun h hne => hne (Fin.ext (by have := h.isLt; omega))
    by_cases hC : lbl = symC
    . have hr0 : validPath t (u.val ++ [0]) = true := by
        rw [validPath_append_singleton t u.val u.property 0, hsub]
        simp [RankedTree.rootLabel, hC, symC, abcAlphabet]
      have hr1 : validPath t (u.val ++ [1]) = true := by
        rw [validPath_append_singleton t u.val u.property 1, hsub]
        simp [RankedTree.rootLabel, hC, symC, abcAlphabet]
      let uL : Node t := Subtype.mk (u.val ++ [0]) hr0
      let uR : Node t := Subtype.mk (u.val ++ [1]) hr1
      have hsubL : subtreeAt t uL.val uL.property = ch (Fin.mk 0 (by rw [hC]; decide)) := by
        have hq : validPath (subtreeAt t u.val u.property) [0] = true := by
          rw [hsub]; simp [validPath, hC, symC, abcAlphabet]; exact validPath_nil _
        have h1 := subtreeAt_append t u.val u.property [0] hq
        have h2 : subtreeAt (.node lbl ch) [0] (by rw [<- hsub]; exact hq) =
            ch (Fin.mk 0 (by rw [hC]; decide)) := by
          unfold subtreeAt; exact subtreeAt_nil _ _
        simpa [uL, hsub] using h1.trans (by simpa [hsub] using h2)
      have hsubR : subtreeAt t uR.val uR.property = ch (Fin.mk 1 (by rw [hC]; decide)) := by
        have hq : validPath (subtreeAt t u.val u.property) [1] = true := by
          rw [hsub]; simp [validPath, hC, symC, abcAlphabet]; exact validPath_nil _
        have h1 := subtreeAt_append t u.val u.property [1] hq
        have h2 : subtreeAt (.node lbl ch) [1] (by rw [<- hsub]; exact hq) =
            ch (Fin.mk 1 (by rw [hC]; decide)) := by
          unfold subtreeAt; exact subtreeAt_nil _ _
        simpa [uR, hsub] using h1.trans (by simpa [hsub] using h2)
      have hcL : childNo uL = 1 := isChild_childNo (j := leftIdx) (p := u) (c := uL) rfl
      have hcR : childNo uR = 2 := isChild_childNo (j := rightIdx) (p := u) (c := uR) rfl
      have s1 : Step example32Automaton t
          (Config.mk (Fin.mk 0 (by decide)) (fun _ => u) [])
          (Config.mk (Fin.mk 1 (by decide)) (fun _ => u) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 0 (by decide))
            (.posTest (.lab (Fin.mk 0 (by decide)) symC)) (Fin.mk 1 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hlab, hC]) (And.intro rfl rfl)))))
      have s2 : Step example32Automaton t
          (Config.mk (Fin.mk 1 (by decide)) (fun _ => u) [])
          (Config.mk (Fin.mk 0 (by decide)) (fun _ => uL) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 1 (by decide))
            (.op (.down (Fin.mk 0 (by decide)) leftIdx)) (Fin.mk 0 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro ((childNode?_eq_some_iff t u uL leftIdx).mpr rfl)
              (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
      have s3 : Step example32Automaton t
          (Config.mk (Fin.mk 5 (by decide)) (fun _ => uL) [])
          (Config.mk (Fin.mk 7 (by decide)) (fun _ => uL) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 5 (by decide))
            (.negTest (.chno (Fin.mk 0 (by decide)) rightIdx)) (Fin.mk 7 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hcL, rightIdx]) (And.intro rfl rfl)))))
      have s4 : Step example32Automaton t
          (Config.mk (Fin.mk 7 (by decide)) (fun _ => uL) [])
          (Config.mk (Fin.mk 3 (by decide)) (fun _ => uL) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 7 (by decide))
            (.posTest (.chno (Fin.mk 0 (by decide)) leftIdx)) (Fin.mk 3 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hcL, leftIdx]) (And.intro rfl rfl)))))
      have s5 : Step example32Automaton t
          (Config.mk (Fin.mk 3 (by decide)) (fun _ => uL) [])
          (Config.mk (Fin.mk 4 (by decide)) (fun _ => u) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 3 (by decide))
            (.op (.up (Fin.mk 0 (by decide)))) (Fin.mk 4 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro ((parentNode?_eq_some_iff t uL u).mpr (Exists.intro leftIdx rfl))
              (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
      have s6 : Step example32Automaton t
          (Config.mk (Fin.mk 4 (by decide)) (fun _ => u) [])
          (Config.mk (Fin.mk 0 (by decide)) (fun _ => uR) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 4 (by decide))
            (.op (.down (Fin.mk 0 (by decide)) rightIdx)) (Fin.mk 0 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro ((childNode?_eq_some_iff t u uR rightIdx).mpr rfl)
              (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
      have s7 : Step example32Automaton t
          (Config.mk (Fin.mk 5 (by decide)) (fun _ => uR) [])
          (Config.mk (Fin.mk 6 (by decide)) (fun _ => uR) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 5 (by decide))
            (.posTest (.chno (Fin.mk 0 (by decide)) rightIdx)) (Fin.mk 6 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hcR, rightIdx]) (And.intro rfl rfl)))))
      have s8 : Step example32Automaton t
          (Config.mk (Fin.mk 6 (by decide)) (fun _ => uR) [])
          (Config.mk (Fin.mk 5 (by decide)) (fun _ => u) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 6 (by decide))
            (.op (.up (Fin.mk 0 (by decide)))) (Fin.mk 5 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro ((parentNode?_eq_some_iff t uR u).mpr (Exists.intro rightIdx rfl))
              (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
      have ihL := ih (Fin.mk 0 (by rw [hC]; decide)) uL hsubL
      have ihR := ih (Fin.mk 1 (by rw [hC]; decide)) uR hsubR
      have rToL := RTC.step s1 (RTC.of_rel s2)
      have rLToR := RTC.step s3 (RTC.step s4 (RTC.step s5 (RTC.of_rel s6)))
      have rRToU := RTC.step s7 (RTC.of_rel s8)
      constructor
      . intro hall
        simp only [allLeavesA, hC, dite_true] at hall
        exact RTC.trans rToL (RTC.trans (ihL.1 hall.1) (RTC.trans rLToR (RTC.trans (ihR.1 hall.2) rRToU)))
      . intro hnot
        simp only [allLeavesA, hC, dite_true] at hnot
        cases Classical.em (allLeavesA (ch (Fin.mk 0 (by rw [hC]; decide)))) with
        | inl hL =>
          cases ihR.2 (fun hR => hnot (And.intro hL hR)) with
          | intro bLeaf hb =>
            exact Exists.intro bLeaf
              (And.intro (RTC.trans rToL (RTC.trans (ihL.1 hL) (RTC.trans rLToR hb.1))) hb.2)
        | inr hnotL =>
          cases ihL.2 hnotL with
          | intro bLeaf hb => exact Exists.intro bLeaf (And.intro (RTC.trans rToL hb.1) hb.2)
    . have s1pp : Step example32Automaton t
          (Config.mk (Fin.mk 0 (by decide)) (fun _ => u) [])
          (Config.mk (Fin.mk 2 (by decide)) (fun _ => u) []) :=
        Exists.intro (PebInstr.mk (Fin.mk 0 (by decide))
            (.negTest (.lab (Fin.mk 0 (by decide)) symC)) (Fin.mk 2 (by decide)))
          (And.intro (by unfold example32Automaton; decide)
            (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hlab, hC]) (And.intro rfl rfl)))))
      constructor
      . intro hall
        simp only [allLeavesA, hC, dite_false] at hall
        have s3 : Step example32Automaton t
            (Config.mk (Fin.mk 2 (by decide)) (fun _ => u) [])
            (Config.mk (Fin.mk 5 (by decide)) (fun _ => u) []) :=
          Exists.intro (PebInstr.mk (Fin.mk 2 (by decide))
              (.posTest (.lab (Fin.mk 0 (by decide)) symA)) (Fin.mk 5 (by decide)))
            (And.intro (by unfold example32Automaton; decide)
              (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hlab, hall]) (And.intro rfl rfl)))))
        exact RTC.step s1pp (RTC.of_rel s3)
      . intro hnot
        simp only [allLeavesA, hC, dite_false] at hnot
        refine Exists.intro u (And.intro (RTC.of_rel s1pp) ?_)
        intro c' hst
        cases hst with
        | intro ins hins =>
          have hall2 : example32Automaton.instrs.all (fun i =>
              !(decide (i.src = Fin.mk 2 (by decide))) ||
              decide (i = PebInstr.mk (Fin.mk 2 (by decide))
                (.posTest (.lab ex32Head0 symA)) (Fin.mk 5 (by decide)))) = true := by decide
          have hi := List.all_eq_true.mp hall2 ins hins.1
          have hsrc : ins.src = Fin.mk 2 (by decide) := hins.2.1.symm
          simp only [hsrc, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
          have hstep := hins.2
          rw [hi] at hstep
          have hl : nodeLabel t u = symA := hstep.2.2.1
          exact hnot (hlab.symm.trans hl)

/-- Full language theorem for Example 3.2 (pp. 7-8): `example32Automaton` accepts a tree `t`
over `{a, b, c}` iff all leaves of `t` are labeled `a`. -/
theorem example32_accepts_iff (t : RankedTree abcAlphabet) :
    Accepts example32Automaton t <-> allLeavesA t := by
  have hsubRoot : subtreeAt t (rootNode t).val (rootNode t).property = t := by
    cases t; rfl
  have hrun := example32_subtree_run t t (rootNode t) hsubRoot
  have hinit : initConfig example32Automaton t =
      Config.mk (Fin.mk 0 (by decide)) (fun _ => rootNode t) [] := rfl
  constructor
  . intro hacc
    cases hacc with
    | intro c hc =>
      cases Classical.em (allLeavesA t) with
      | inl h => exact h
      | inr hnot =>
        cases hrun.2 hnot with
        | intro bLeaf hb =>
          rw [hinit] at hc
          have heq := reach_halting_unique example32Automaton_isDet t hc.1 hc.2.1 hb.1 hb.2
          subst heq
          have ha := hc.2.2.2.2
          simp [example32Automaton] at ha
  . intro hall
    have hc0 : childNo (rootNode t) = 0 := (childNo_eq_zero_iff (rootNode t)).mpr rfl
    have s1 : Step example32Automaton t
        (Config.mk (Fin.mk 5 (by decide)) (fun _ => rootNode t) [])
        (Config.mk (Fin.mk 7 (by decide)) (fun _ => rootNode t) []) :=
      Exists.intro (PebInstr.mk (Fin.mk 5 (by decide))
          (.negTest (.chno (Fin.mk 0 (by decide)) rightIdx)) (Fin.mk 7 (by decide)))
        (And.intro (by unfold example32Automaton; decide)
          (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hc0, rightIdx]) (And.intro rfl rfl)))))
    have s2 : Step example32Automaton t
        (Config.mk (Fin.mk 7 (by decide)) (fun _ => rootNode t) [])
        (Config.mk (Fin.mk 8 (by decide)) (fun _ => rootNode t) []) :=
      Exists.intro (PebInstr.mk (Fin.mk 7 (by decide))
          (.negTest (.chno (Fin.mk 0 (by decide)) leftIdx)) (Fin.mk 8 (by decide)))
        (And.intro (by unfold example32Automaton; decide)
          (And.intro rfl (And.intro rfl (And.intro (by simp [evalTest, hc0, leftIdx]) (And.intro rfl rfl)))))
    have hhalt : IsHalting example32Automaton t
        (Config.mk (Fin.mk 8 (by decide)) (fun _ => rootNode t) []) := by
      intro c' hst
      cases hst with
      | intro ins hins =>
        have hall8 : example32Automaton.instrs.all (fun i =>
            !(decide (i.src = Fin.mk 8 (by decide)))) = true := by decide
        have hi := List.all_eq_true.mp hall8 ins hins.1
        have hsrc : ins.src = Fin.mk 8 (by decide) := hins.2.1.symm
        simp only [hsrc, decide_true, Bool.not_true] at hi
        cases hi
    refine Exists.intro (Config.mk (Fin.mk 8 (by decide)) (fun _ => rootNode t) [])
      (And.intro ?_ (And.intro hhalt (And.intro rfl (And.intro rfl rfl))))
    rw [hinit]
    exact RTC.trans (hrun.1 hall) (RTC.step s1 (RTC.of_rel s2))

/-- Example 3.2 positive witness: `c(a, c(a, a))` is accepted. -/
theorem example32_witness_accept :
    Accepts example32Automaton (treeC treeA (treeC treeA treeA)) := by
  rw [example32_accepts_iff]
  simp [allLeavesA, treeC, treeA, binaryTree, leafTree, symC, symA]

/-- Example 3.2 negative witness: `c(a, c(a, b))` is rejected. -/
theorem example32_witness_reject :
    Not (Accepts example32Automaton (treeC treeA (treeC treeA treeB))) := by
  rw [example32_accepts_iff]
  simp [allLeavesA, treeC, treeA, treeB, binaryTree, leafTree, symC, symA, symB]

end PNP.EngelfrietH07TreeAndLogicCore
