/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

set_option autoImplicit false

/-!
# Kildall (1973) Bounded Meet-Semilattices, Control Flow Graphs, and Meet-Over-All-Paths

This module formalizes the lattice-theoretic and graph-theoretic foundations of Gary A. Kildall,
*"A unified approach to global program optimization"*, *Proceedings of the 1st Annual ACM
SIGACT-SIGPLAN Symposium on Principles of Programming Languages (POPL '73)*, pp. 194–206 (1973),
`doi:10.1145/512927.512945`.

## Main Components

1. **Bounded Meet-Semilattices with Finite Descending Chains (`MeetSemilattice`):**
   A partial order `(L, ≤, ⊓, ⊤)` equipped with decidable equality and a strictly decreasing
   natural-number height measure `height : L → Nat` (`a < b → height a < height b`). From the
   finite descending-chain condition alone, we prove constructively (via minimal-height finite
   meets) that every predicate `S : L → Prop` admits a unique greatest lower bound `sInf S`
   witnessed by a finite list of elements of `S` (`exists_finite_witness_glb`), and by a nonempty
   finite list whenever `S` is nonempty (`exists_nonempty_list_eq_sInf`).
2. **Monotone and Distributive Transfer Functions:**
   Proves that binary distributivity `f (a ⊓ b) = f a ⊓ f b` implies monotonicity, lifts to
   arbitrary nonempty finite meets (`Distributive.map_listMeet₁`), and commutes with arbitrary
   nonempty infima (`Distributive.map_sInf_eq`) without requiring `f ⊤ = ⊤`—essential for
   gen/kill bitvector frameworks such as Reaching Definitions and Live Variables.
3. **Finite Control Flow Graphs (`CFG n`), Reversal, and Paths (`CFGPath`):**
   Concrete finite CFGs over `Fin n` with an entry node, explicit successor lists, computable
   predecessor lists (`CFG.preds`), edge-reversed CFGs (`CFG.reverse`) for backward analyses,
   inductive paths (`CFGPath`) with composition (`CFGPath.append`), and reachability.
4. **Dataflow Frameworks and Semantic Meet-Over-All-Paths (`MOP`):**
   Packages a bounded meet-semilattice, finite CFG, edge-indexed transfer functions, and an entry
   fact into `DataflowFramework`, defines `pathTransfer` and the semantic `mop` specification as
   `sInf` over all paths from `entry`, and establishes path-composition, entry-bound, and
   monotonicity invariants.

## Historical Context and Prior Art

- **Gary A. Kildall (1973, POPL '73, `doi:10.1145/512927.512945`):** Introduced the unified
  meet-semilattice framework for global dataflow analysis, the worklist algorithm for `MFP`, the
  general soundness bound `MFP ≤ MOP`, and the distributive coincidence theorem `MFP = MOP`.
- **John B. Kam & Jeffrey D. Ullman (1977):** Generalized Kildall's analysis to monotone
  (non-distributive) frameworks, establishing undecidability of `MOP` in general and analyzing
  convergence bounds of iterative algorithms.
- **Prior Mechanizations:** Dataflow analysis frameworks and Kildall's algorithm have been
  mechanized in CompCert (`backend/Kildall.v` in Coq) and Isabelle/HOL (`Jinja`/`DataFlow`),
  among other verified compiler developments.

## Honest Scope Notes

- Semilattices carry an explicit natural-number height function `height : L → Nat`, which
  captures all finite-height dataflow domains (flat constant propagation, bitvectors, finite
  products) and provides the explicit `|V| · H` termination potential used in the worklist module.
- Arbitrary infima `sInf` use classical choice (`Classical.choose`) over the existence proof
  `exists_glb`, while the executable worklist algorithm and all finite-height computations remain
  100% computable.
-/

namespace PNP.Kildall73SemilatticeCFGCore

/-! ## Section 1: Minimal-Element Witness and List-Sum Helpers -/

/-- Well-founded minimum witness on `Nat`: any nonempty predicate on `Nat` has a least element. -/
theorem exists_min_nat {P : Nat → Prop} (h : ∃ k, P k) : ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ j < n, P j
    · obtain ⟨j, hjn, hj⟩ := hlt
      exact ih j hjn hj
    · exact ⟨n, hk, fun j hjn hj => hlt ⟨j, hjn, hj⟩⟩

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Summing a constant upper bound `B` across a list `l` is bounded by `l.length * B`. -/
theorem listSum_map_le_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ B) → listSum (l.map f) ≤ l.length * B
  | [], _ => by simp [listSum]
  | a :: as, h => by
    have ha : f a ≤ B := h a (List.mem_cons_self ..)
    have has : listSum (as.map f) ≤ as.length * B :=
      listSum_map_le_mul f B as (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, listSum, List.length_cons, Nat.succ_mul]
    omega

/-- Pointwise inequality of natural-valued functions implies inequality of their `listSum`s. -/
theorem listSum_map_le_of_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → listSum (l.map f) ≤ listSum (l.map g)
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    have ha : f a ≤ g a := h a (List.mem_cons_self ..)
    have has : listSum (as.map f) ≤ listSum (as.map g) :=
      listSum_map_le_of_le f g as (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, listSum]
    omega

/-- Pointwise inequality with at least one strict drop in `l` implies a strict drop in `listSum`. -/
theorem listSum_map_lt_of_le_exists_lt {α : Type} (f g : α → Nat) :
    ∀ l : List α,
      (∀ a ∈ l, f a ≤ g a) →
      (∃ a ∈ l, f a < g a) →
      listSum (l.map f) < listSum (l.map g)
  | [], _, ⟨_, hmem, _⟩ => nomatch hmem
  | a :: as, hle, ⟨x, hxmem, hxlt⟩ => by
    simp only [List.map_cons, listSum]
    rcases List.mem_cons.mp hxmem with rfl | hxas
    · have has := listSum_map_le_of_le f g as (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      omega
    · have ha := hle a (List.mem_cons_self ..)
      have has := listSum_map_lt_of_le_exists_lt f g as
        (fun y hy => hle y (List.mem_cons_of_mem _ hy)) ⟨x, hxas, hxlt⟩
      omega

/-- Pointwise function update at a single argument `v`. -/
def fnUpdate {α β : Type} [DecidableEq α] (f : α → β) (v : α) (val : β) : α → β :=
  fun u => if u = v then val else f u

/-- Reading `fnUpdate` at the updated key returns the new value. -/
@[simp] theorem fnUpdate_self {α β : Type} [DecidableEq α] (f : α → β) (v : α) (val : β) :
    fnUpdate f v val v = val := by
  simp [fnUpdate]

/-- Reading `fnUpdate` at a distinct key returns the original value. -/
@[simp] theorem fnUpdate_ne {α β : Type} [DecidableEq α] (f : α → β) {u v : α} (h : u ≠ v)
    (val : β) : fnUpdate f v val u = f u := by
  simp [fnUpdate, h]

/-! ## Section 2: Bounded Meet-Semilattices with Finite Descending Chains -/

/-- A bounded meet-semilattice `(L, ≤, ⊓, ⊤)` equipped with decidable equality and a height
function `height : L → Nat` that strictly decreases along strict inequalities (`a < b`). -/
structure MeetSemilattice (L : Type) where
  -- Partial order `a ≤ b` (lower elements carry more conservative / merged information).
  le : L → L → Prop
  -- Binary greatest lower bound (meet) operation `a ⊓ b`.
  meet : L → L → L
  -- Greatest (top) element `⊤` representing the unvisited / optimistic initial value.
  top : L
  -- Descending-chain height measure `height : L → Nat`.
  height : L → Nat
  -- Decidable equality on lattice elements for executable worklist change detection.
  decEq : DecidableEq L
  -- Reflexivity of `le`.
  le_refl : ∀ a, le a a
  -- Transitivity of `le`.
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  -- Antisymmetry of `le`.
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  -- Meet is a lower bound of its left operand.
  meet_le_left : ∀ a b, le (meet a b) a
  -- Meet is a lower bound of its right operand.
  meet_le_right : ∀ a b, le (meet a b) b
  -- Meet is the greatest lower bound of its operands.
  le_meet : ∀ {a b c}, le c a → le c b → le c (meet a b)
  -- Every element is bounded above by `top`.
  le_top : ∀ a, le a top
  -- Strict order decrease implies strict height decrease (finite descending-chain condition).
  height_lt_of_lt : ∀ {a b}, le a b → a ≠ b → height a < height b

namespace MeetSemilattice

variable {L : Type} (lat : MeetSemilattice L)

/-- Strict partial order `a < b` derived from `le` and disequality. -/
def lt (a b : L) : Prop := lat.le a b ∧ a ≠ b

/-- Maximum height of any element in the semilattice, namely `height ⊤`. -/
def maxHeight : Nat := lat.height lat.top

/-- Meet is commutative. -/
theorem meet_comm (a b : L) : lat.meet a b = lat.meet b a :=
  lat.le_antisymm
    (lat.le_meet (lat.meet_le_right a b) (lat.meet_le_left a b))
    (lat.le_meet (lat.meet_le_right b a) (lat.meet_le_left b a))

/-- Meet is associative. -/
theorem meet_assoc (a b c : L) : lat.meet (lat.meet a b) c = lat.meet a (lat.meet b c) :=
  lat.le_antisymm
    (lat.le_meet
      (lat.le_trans (lat.meet_le_left _ _) (lat.meet_le_left _ _))
      (lat.le_meet
        (lat.le_trans (lat.meet_le_left _ _) (lat.meet_le_right _ _))
        (lat.meet_le_right _ _)))
    (lat.le_meet
      (lat.le_meet
        (lat.meet_le_left _ _)
        (lat.le_trans (lat.meet_le_right _ _) (lat.meet_le_left _ _)))
      (lat.le_trans (lat.meet_le_right _ _) (lat.meet_le_right _ _)))

/-- Meet is idempotent. -/
theorem meet_idem (a : L) : lat.meet a a = a :=
  lat.le_antisymm (lat.meet_le_left a a) (lat.le_meet (lat.le_refl a) (lat.le_refl a))

/-- `top` is a right identity for `meet`. -/
theorem meet_top (a : L) : lat.meet a lat.top = a :=
  lat.le_antisymm (lat.meet_le_left a lat.top) (lat.le_meet (lat.le_refl a) (lat.le_top a))

/-- `top` is a left identity for `meet`. -/
theorem top_meet (a : L) : lat.meet lat.top a = a := by
  rw [lat.meet_comm, lat.meet_top]

/-- Order characterization via meet: `a ≤ b` iff `a ⊓ b = a`. -/
theorem le_iff_meet_eq_left {a b : L} : lat.le a b ↔ lat.meet a b = a :=
  ⟨fun h => lat.le_antisymm (lat.meet_le_left a b) (lat.le_meet (lat.le_refl a) h),
   fun h => h ▸ lat.meet_le_right a b⟩

/-- Order characterization via right meet: `a ≤ b` iff `b ⊓ a = a`. -/
theorem le_iff_meet_eq_right {a b : L} : lat.le a b ↔ lat.meet b a = a := by
  rw [lat.meet_comm]
  exact lat.le_iff_meet_eq_left

/-- Meet is monotone in both arguments. -/
theorem meet_mono {a₁ a₂ b₁ b₂ : L} (ha : lat.le a₁ a₂) (hb : lat.le b₁ b₂) :
    lat.le (lat.meet a₁ b₁) (lat.meet a₂ b₂) :=
  lat.le_meet
    (lat.le_trans (lat.meet_le_left a₁ b₁) ha)
    (lat.le_trans (lat.meet_le_right a₁ b₁) hb)

/-- Height is monotone with respect to `le`. -/
theorem height_le_of_le {a b : L} (h : lat.le a b) : lat.height a ≤ lat.height b := by
  letI : DecidableEq L := lat.decEq
  by_cases heq : a = b
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (lat.height_lt_of_lt h heq)

/-- Every element's height is bounded above by `maxHeight = height ⊤`. -/
theorem height_le_maxHeight (a : L) : lat.height a ≤ lat.maxHeight :=
  lat.height_le_of_le (lat.le_top a)

/-- If `a ≤ b` and `height a = height b`, then `a = b`. -/
theorem eq_of_le_of_height_eq {a b : L} (hle : lat.le a b) (hh : lat.height a = lat.height b) :
    a = b := by
  letI : DecidableEq L := lat.decEq
  by_cases heq : a = b
  · exact heq
  · have hlt := lat.height_lt_of_lt hle heq
    omega

/-- Any element at height `0` is minimal: `a ≤ b` with `height b = 0` forces `a = b`. -/
theorem eq_of_le_of_height_zero {a b : L} (hle : lat.le a b) (h0 : lat.height b = 0) :
    a = b := by
  letI : DecidableEq L := lat.decEq
  by_cases heq : a = b
  · exact heq
  · have hlt := lat.height_lt_of_lt hle heq
    omega

/-! ### Finite List Meets -/

/-- Finite meet of a list of lattice elements, with empty meet `⊤`. -/
def listMeet : List L → L
  | [] => lat.top
  | x :: xs => lat.meet x (listMeet xs)

/-- Finite meet of a nonempty list presented as a head element `a` and tail `l`. -/
def listMeet₁ (a : L) : List L → L
  | [] => a
  | x :: xs => lat.meet a (listMeet₁ x xs)

/-- `listMeet` of a list is bounded above by every member of the list. -/
theorem listMeet_le : ∀ {l : List L} {x : L}, x ∈ l → lat.le (lat.listMeet l) x
  | [], _, h => nomatch h
  | a :: as, x, hx => by
    rcases List.mem_cons.mp hx with rfl | has
    · exact lat.meet_le_left _ _
    · exact lat.le_trans (lat.meet_le_right _ _) (listMeet_le has)

/-- Any common lower bound of all elements of `l` is bounded above by `listMeet l`. -/
theorem le_listMeet : ∀ {l : List L} {x : L}, (∀ y ∈ l, lat.le x y) → lat.le x (lat.listMeet l)
  | [], x, _ => lat.le_top x
  | a :: _, _, h =>
    lat.le_meet (h a (List.mem_cons_self ..))
      (le_listMeet (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- `listMeet` distributes over list append. -/
theorem listMeet_append : ∀ l₁ l₂ : List L,
    lat.listMeet (l₁ ++ l₂) = lat.meet (lat.listMeet l₁) (lat.listMeet l₂)
  | [], l₂ => by simp [listMeet, lat.top_meet]
  | a :: as, l₂ => by
    simp only [List.cons_append, listMeet]
    rw [listMeet_append as l₂, lat.meet_assoc]

/-- On any nonempty list `a :: l`, `listMeet (a :: l)` coincides with `listMeet₁ a l`. -/
theorem listMeet_cons_eq_listMeet₁ : ∀ (a : L) (l : List L),
    lat.listMeet (a :: l) = lat.listMeet₁ a l
  | a, [] => by simp [listMeet, listMeet₁, lat.meet_top]
  | a, b :: bs => by
    change lat.meet a (lat.listMeet (b :: bs)) = lat.meet a (lat.listMeet₁ b bs)
    rw [listMeet_cons_eq_listMeet₁ b bs]

/-- `listMeet₁ a l` is bounded above by `a`. -/
theorem listMeet₁_le_head (a : L) (l : List L) : lat.le (lat.listMeet₁ a l) a := by
  rw [← lat.listMeet_cons_eq_listMeet₁]
  exact lat.listMeet_le (List.mem_cons_self ..)

/-- `listMeet₁ a l` is bounded above by every element of `l`. -/
theorem listMeet₁_le_mem {a x : L} {l : List L} (hx : x ∈ l) : lat.le (lat.listMeet₁ a l) x := by
  rw [← lat.listMeet_cons_eq_listMeet₁]
  exact lat.listMeet_le (List.mem_cons_of_mem _ hx)

/-- Any common lower bound of `a` and all elements of `l` lies below `listMeet₁ a l`. -/
theorem le_listMeet₁ {a x : L} {l : List L} (ha : lat.le x a) (hl : ∀ y ∈ l, lat.le x y) :
    lat.le x (lat.listMeet₁ a l) := by
  rw [← lat.listMeet_cons_eq_listMeet₁]
  refine lat.le_listMeet (fun y hy => ?_)
  rcases List.mem_cons.mp hy with rfl | hyl
  · exact ha
  · exact hl y hyl

/-! ### Arbitrary Infima via Finite Descending Chains -/

/-- `x` is a lower bound of predicate `S : L → Prop`. -/
def IsLowerBound (S : L → Prop) (x : L) : Prop :=
  ∀ y, S y → lat.le x y

/-- `m` is the greatest lower bound (infimum) of predicate `S : L → Prop`. -/
def IsGLB (S : L → Prop) (m : L) : Prop :=
  lat.IsLowerBound S m ∧ ∀ x, lat.IsLowerBound S x → lat.le x m

/-- Greatest lower bounds are unique. -/
theorem IsGLB.unique {S : L → Prop} {m₁ m₂ : L}
    (h₁ : lat.IsGLB S m₁) (h₂ : lat.IsGLB S m₂) : m₁ = m₂ :=
  lat.le_antisymm (h₂.2 m₁ h₁.1) (h₁.2 m₂ h₂.1)

/-- Finite-Witness Infimum Theorem: in a bounded meet-semilattice with finite descending chains,
every predicate `S : L → Prop` (even infinite) admits a finite list `l` of elements of `S` whose
`listMeet` is the exact greatest lower bound of `S`. -/
theorem exists_finite_witness_glb (S : L → Prop) :
    ∃ l : List L, (∀ y ∈ l, S y) ∧ lat.IsGLB S (lat.listMeet l) := by
  let P : Nat → Prop := fun k =>
    ∃ l : List L, (∀ y ∈ l, S y) ∧ lat.height (lat.listMeet l) = k
  have hP : ∃ k, P k := ⟨lat.height lat.top, [], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  obtain ⟨kmin, ⟨l, hlS, hlk⟩, hmin⟩ := exists_min_nat hP
  refine ⟨l, hlS, ?_, ?_⟩
  · intro y hy
    letI : DecidableEq L := lat.decEq
    have hle : lat.le (lat.meet y (lat.listMeet l)) (lat.listMeet l) := lat.meet_le_right _ _
    by_cases heq : lat.meet y (lat.listMeet l) = lat.listMeet l
    · exact lat.le_iff_meet_eq_right.mpr heq
    · have hlt : lat.height (lat.meet y (lat.listMeet l)) < kmin := by
        rw [← hlk]
        exact lat.height_lt_of_lt hle heq
      have hPl : P (lat.height (lat.meet y (lat.listMeet l))) := by
        refine ⟨y :: l, ?_, rfl⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzl
        · exact hy
        · exact hlS z hzl
      exact False.elim (hmin _ hlt hPl)
  · intro x hx
    exact lat.le_listMeet (fun y hy => hx y (hlS y hy))

/-- Every predicate `S : L → Prop` has a greatest lower bound in `L`. -/
theorem exists_glb (S : L → Prop) : ∃ m : L, lat.IsGLB S m := by
  obtain ⟨l, _, hglb⟩ := lat.exists_finite_witness_glb S
  exact ⟨lat.listMeet l, hglb⟩

/-- Arbitrary infimum `sInf S` of a predicate `S : L → Prop`, defined via finite-chain existence. -/
noncomputable def sInf (S : L → Prop) : L :=
  Classical.choose (lat.exists_glb S)

/-- `sInf S` satisfies the greatest-lower-bound specification `IsGLB S`. -/
theorem sInf_isGLB (S : L → Prop) : lat.IsGLB S (lat.sInf S) :=
  Classical.choose_spec (lat.exists_glb S)

/-- `sInf S` is a lower bound of every element satisfying `S`. -/
theorem sInf_le {S : L → Prop} {y : L} (hy : S y) : lat.le (lat.sInf S) y :=
  (lat.sInf_isGLB S).1 y hy

/-- Any common lower bound of `S` lies below `sInf S`. -/
theorem le_sInf {S : L → Prop} {x : L} (hx : ∀ y, S y → lat.le x y) : lat.le x (lat.sInf S) :=
  (lat.sInf_isGLB S).2 x hx

/-- Uniqueness characterization of `sInf S`. -/
theorem sInf_eq_of_isGLB {S : L → Prop} {m : L} (hm : lat.IsGLB S m) : lat.sInf S = m :=
  IsGLB.unique lat (lat.sInf_isGLB S) hm

/-- The infimum of an empty predicate is `top`. -/
theorem sInf_empty {S : L → Prop} (hempty : ∀ y, ¬ S y) : lat.sInf S = lat.top :=
  lat.sInf_eq_of_isGLB
    ⟨fun y hy => False.elim (hempty y hy), fun x _ => lat.le_top x⟩

/-- If `S₁` implies `S₂`, then `sInf S₂ ≤ sInf S₁` (antitonicity of infimum). -/
theorem sInf_antitone {S₁ S₂ : L → Prop} (h : ∀ y, S₁ y → S₂ y) :
    lat.le (lat.sInf S₂) (lat.sInf S₁) :=
  lat.le_sInf (fun y hy => lat.sInf_le (h y hy))

/-- Nonempty Finite-Witness Theorem: whenever `S` is nonempty, `sInf S` equals `listMeet₁ a l`
for some element `a` and finite list `l` all satisfying `S`. -/
theorem exists_nonempty_list_eq_sInf {S : L → Prop} (hne : ∃ y, S y) :
    ∃ (a : L) (l : List L), S a ∧ (∀ y ∈ l, S y) ∧ lat.listMeet₁ a l = lat.sInf S := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨l, hlS, hglb⟩ := lat.exists_finite_witness_glb S
  have heq_m : lat.listMeet l = lat.sInf S := (lat.sInf_eq_of_isGLB hglb).symm
  refine ⟨a, l, ha, hlS, ?_⟩
  rw [← lat.listMeet_cons_eq_listMeet₁, listMeet, heq_m]
  exact lat.le_iff_meet_eq_right.mp (lat.sInf_le ha)

/-! ### Monotone and Distributive Transfer Functions -/

/-- A transfer function `f : L → L` is monotone when `a ≤ b → f a ≤ f b`. -/
def Monotone (f : L → L) : Prop :=
  ∀ a b, lat.le a b → lat.le (f a) (f b)

/-- A transfer function `f : L → L` is distributive when `f (a ⊓ b) = f a ⊓ f b`. -/
def Distributive (f : L → L) : Prop :=
  ∀ a b, f (lat.meet a b) = lat.meet (f a) (f b)

/-- Every distributive transfer function is monotone. -/
theorem Distributive.monotone {f : L → L} (hd : lat.Distributive f) : lat.Monotone f := by
  intro a b hab
  have hmeet : lat.meet a b = a := lat.le_iff_meet_eq_left.mp hab
  have hfm : lat.meet (f a) (f b) = f a := by
    rw [← hd a b, hmeet]
  exact lat.le_iff_meet_eq_left.mpr hfm

/-- The identity transfer function is monotone. -/
theorem monotone_id : lat.Monotone id := fun _ _ h => h

/-- Composition of monotone transfer functions is monotone. -/
theorem monotone_comp {f g : L → L} (hf : lat.Monotone f) (hg : lat.Monotone g) :
    lat.Monotone (fun x => f (g x)) :=
  fun _ _ h => hf _ _ (hg _ _ h)

/-- The identity transfer function is distributive. -/
theorem distributive_id : lat.Distributive id := fun _ _ => rfl

/-- Constant transfer functions are distributive (via idempotence of meet). -/
theorem distributive_const (c : L) : lat.Distributive (fun _ => c) :=
  fun _ _ => (lat.meet_idem c).symm

/-- Composition of distributive transfer functions is distributive. -/
theorem distributive_comp {f g : L → L} (hf : lat.Distributive f) (hg : lat.Distributive g) :
    lat.Distributive (fun x => f (g x)) := by
  intro a b
  dsimp only
  rw [hg a b, hf (g a) (g b)]

/-- A distributive function commutes with every nonempty finite meet `listMeet₁`. -/
theorem Distributive.map_listMeet₁ {f : L → L} (hd : lat.Distributive f) :
    ∀ (a : L) (l : List L), f (lat.listMeet₁ a l) = lat.listMeet₁ (f a) (l.map f)
  | _, [] => rfl
  | a, b :: bs => by
    change f (lat.meet a (lat.listMeet₁ b bs)) = lat.meet (f a) (lat.listMeet₁ (f b) (bs.map f))
    rw [hd, map_listMeet₁ hd b bs]

/-- A distributive function that preserves `top` commutes with arbitrary `listMeet`. -/
theorem Distributive.map_listMeet_of_top {f : L → L} (hd : lat.Distributive f)
    (htop : f lat.top = lat.top) :
    ∀ l : List L, f (lat.listMeet l) = lat.listMeet (l.map f)
  | [] => htop
  | a :: as => by
    change f (lat.meet a (lat.listMeet as)) = lat.meet (f a) (lat.listMeet (as.map f))
    rw [hd, map_listMeet_of_top hd htop as]

/-- Image predicate `f '' S` of a predicate `S : L → Prop` under `f : L → L`. -/
def ImagePred (f : L → L) (S : L → Prop) : L → Prop :=
  fun y => ∃ x, S x ∧ f x = y

/-- Semidistributivity of monotone functions: `f (sInf S) ≤ sInf (f '' S)`. -/
theorem Monotone.map_sInf_le {f : L → L} (hm : lat.Monotone f) (S : L → Prop) :
    lat.le (f (lat.sInf S)) (lat.sInf (ImagePred f S)) := by
  refine lat.le_sInf (fun y hy => ?_)
  obtain ⟨x, hxS, rfl⟩ := hy
  exact hm _ _ (lat.sInf_le hxS)

/-- Complete distributivity over nonempty predicates: for any distributive `f` and nonempty `S`,
`f (sInf S) = sInf (f '' S)` (without requiring `f ⊤ = ⊤`). -/
theorem Distributive.map_sInf_eq {f : L → L} (hd : lat.Distributive f)
    {S : L → Prop} (hne : ∃ y, S y) :
    f (lat.sInf S) = lat.sInf (ImagePred f S) := by
  refine lat.le_antisymm (Monotone.map_sInf_le lat (Distributive.monotone lat hd) S) ?_
  obtain ⟨a, l, ha, hl, hmeet⟩ := lat.exists_nonempty_list_eq_sInf hne
  rw [← hmeet, Distributive.map_listMeet₁ lat hd a l]
  refine lat.le_listMeet₁ ?_ ?_
  · exact lat.sInf_le ⟨a, ha, rfl⟩
  · intro y hy
    obtain ⟨x, hxl, rfl⟩ := List.mem_map.mp hy
    exact lat.sInf_le ⟨x, hl x hxl, rfl⟩

/-! ### Pointwise State Lattice and Sum-of-Heights Potential -/

/-- Pointwise partial order on node valuations `Fin n → L`. -/
def StateLe {n : Nat} (s₁ s₂ : Fin n → L) : Prop :=
  ∀ u : Fin n, lat.le (s₁ u) (s₂ u)

/-- Pointwise state order is reflexive. -/
theorem stateLe_refl {n : Nat} (s : Fin n → L) : lat.StateLe s s :=
  fun u => lat.le_refl (s u)

/-- Pointwise state order is transitive. -/
theorem stateLe_trans {n : Nat} {s₁ s₂ s₃ : Fin n → L}
    (h₁₂ : lat.StateLe s₁ s₂) (h₂₃ : lat.StateLe s₂ s₃) : lat.StateLe s₁ s₃ :=
  fun u => lat.le_trans (h₁₂ u) (h₂₃ u)

/-- Pointwise state order is antisymmetric. -/
theorem stateLe_antisymm {n : Nat} {s₁ s₂ : Fin n → L}
    (h₁₂ : lat.StateLe s₁ s₂) (h₂₁ : lat.StateLe s₂ s₁) : s₁ = s₂ :=
  funext (fun u => lat.le_antisymm (h₁₂ u) (h₂₁ u))

/-- Sum-of-heights Lyapunov potential `∑ u : Fin n, height (s u)`. -/
def potential {n : Nat} (s : Fin n → L) : Nat :=
  listSum ((List.finRange n).map (fun u => lat.height (s u)))

/-- The sum-of-heights potential is always bounded by `n * maxHeight` (`|V| · H`). -/
theorem potential_le_mul_maxHeight {n : Nat} (s : Fin n → L) :
    lat.potential s ≤ n * lat.maxHeight := by
  have h := listSum_map_le_mul (fun u : Fin n => lat.height (s u)) lat.maxHeight
    (List.finRange n) (fun u _ => lat.height_le_maxHeight (s u))
  simpa [potential, List.length_finRange] using h

/-- Pointwise order `s₁ ≤ s₂` implies `potential s₁ ≤ potential s₂`. -/
theorem potential_le_of_stateLe {n : Nat} {s₁ s₂ : Fin n → L} (h : lat.StateLe s₁ s₂) :
    lat.potential s₁ ≤ lat.potential s₂ :=
  listSum_map_le_of_le (fun u => lat.height (s₁ u)) (fun u => lat.height (s₂ u))
    (List.finRange n) (fun u _ => lat.height_le_of_le (h u))

/-- Strictly lowering at least one node in `s₁ ≤ s₂` strictly decreases `potential`. -/
theorem potential_lt_of_stateLe_exists_ne {n : Nat} {s₁ s₂ : Fin n → L}
    (h : lat.StateLe s₁ s₂) (hne : ∃ v : Fin n, s₁ v ≠ s₂ v) :
    lat.potential s₁ < lat.potential s₂ := by
  obtain ⟨v, hv⟩ := hne
  exact listSum_map_lt_of_le_exists_lt
    (fun u => lat.height (s₁ u)) (fun u => lat.height (s₂ u)) (List.finRange n)
    (fun u _ => lat.height_le_of_le (h u))
    ⟨v, List.mem_finRange v, lat.height_lt_of_lt (h v) hv⟩

/-- Strictly updating a single node `v` to a strictly lower value decreases `potential` by ≥ 1. -/
theorem potential_update_lt {n : Nat} (s : Fin n → L) (v : Fin n) (x : L)
    (hle : lat.le x (s v)) (hne : x ≠ s v) :
    lat.potential (fnUpdate s v x) < lat.potential s := by
  refine lat.potential_lt_of_stateLe_exists_ne ?_ ⟨v, by simp [hne]⟩
  intro u
  by_cases huv : u = v
  · subst huv; simpa using hle
  · simp [huv, lat.le_refl]

end MeetSemilattice

/-! ## Section 3: Concrete Finite Control Flow Graphs and Paths -/

/-- A concrete finite Control Flow Graph on vertex set `Fin n` with designated `entry` node
and finite outgoing adjacency list `succs`. -/
structure CFG (n : Nat) where
  -- Distinguished entry node of the control flow graph.
  entry : Fin n
  -- Outgoing successor list for each node.
  succs : Fin n → List (Fin n)

namespace CFG

variable {n : Nat}

/-- Directed edge relation: `cfg.HasEdge u v` holds when `v` appears in `cfg.succs u`. -/
def HasEdge (cfg : CFG n) (u v : Fin n) : Prop :=
  v ∈ cfg.succs u

/-- Decidability of the directed edge relation. -/
instance instDecidableHasEdge (cfg : CFG n) (u v : Fin n) : Decidable (cfg.HasEdge u v) :=
  inferInstanceAs (Decidable (v ∈ cfg.succs u))

/-- Computable list of incoming predecessors of node `v` in `cfg`. -/
def preds (cfg : CFG n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => decide (cfg.HasEdge u v))

/-- Membership in `cfg.preds v` coincides exactly with `cfg.HasEdge u v`. -/
theorem mem_preds_iff (cfg : CFG n) (u v : Fin n) :
    u ∈ cfg.preds v ↔ cfg.HasEdge u v := by
  simp [preds, List.mem_filter, List.mem_finRange]

/-- Reversed control flow graph with `exitNode` as entry and all edges reversed, used to cast
backward dataflow analyses (such as Live Variables) directly as forward Kildall instances. -/
def reverse (cfg : CFG n) (exitNode : Fin n) : CFG n where
  entry := exitNode
  succs := cfg.preds

/-- Edges of `cfg.reverse exitNode` are exactly the reversed edges of `cfg`. -/
theorem hasEdge_reverse_iff (cfg : CFG n) (exitNode u v : Fin n) :
    (cfg.reverse exitNode).HasEdge u v ↔ cfg.HasEdge v u := by
  exact cfg.mem_preds_iff v u

end CFG

/-- Inductive directed paths in `cfg` from start node `u` to end node `v`. -/
inductive CFGPath {n : Nat} (cfg : CFG n) (u : Fin n) : Fin n → Type where
  -- Empty zero-edge path from `u` to `u`.
  | nil : CFGPath cfg u u
  -- Extending a path `u →* v` by a single edge `v → w`.
  | snoc {v w : Fin n} (p : CFGPath cfg u v) (h : cfg.HasEdge v w) : CFGPath cfg u w

namespace CFGPath

variable {n : Nat} {cfg : CFG n}

/-- Number of edges traversed by a path. -/
def length {u : Fin n} : {v : Fin n} → CFGPath cfg u v → Nat
  | _, .nil => 0
  | _, .snoc p _ => p.length + 1

/-- Concatenation (composition) of paths `u →* v` and `v →* w`. -/
def append {u v : Fin n} (p : CFGPath cfg u v) : {w : Fin n} → CFGPath cfg v w → CFGPath cfg u w
  | _, .nil => p
  | _, .snoc q h => .snoc (p.append q) h

/-- Prepending a single edge `u → v` to a path `v →* w`. -/
def cons {u v w : Fin n} (h : cfg.HasEdge u v) (p : CFGPath cfg v w) : CFGPath cfg u w :=
  append (.snoc .nil h) p

/-- Length is additive under path concatenation. -/
theorem length_append {u v : Fin n} (p : CFGPath cfg u v) :
    ∀ {w : Fin n} (q : CFGPath cfg v w), (p.append q).length = p.length + q.length
  | _, .nil => by simp [append, length]
  | _, .snoc q _ => by
    simp only [append, length, length_append p q]
    omega

/-- Path concatenation with `nil` on the left is the identity. -/
theorem nil_append {u : Fin n} : ∀ {v : Fin n} (p : CFGPath cfg u v),
    (CFGPath.nil : CFGPath cfg u u).append p = p
  | _, .nil => rfl
  | _, .snoc p h => by simp [append, nil_append p]

/-- Path concatenation is associative. -/
theorem append_assoc {a b c : Fin n} (p : CFGPath cfg a b) (q : CFGPath cfg b c) :
    ∀ {d : Fin n} (r : CFGPath cfg c d), (p.append q).append r = p.append (q.append r)
  | _, .nil => rfl
  | _, .snoc r h => by simp [append, append_assoc p q r]

/-- Reversing a path `u →* v` in `cfg` yields a path `v →* u` in `cfg.reverse exitNode`. -/
def reverse (exitNode : Fin n) {u : Fin n} :
    {v : Fin n} → CFGPath cfg u v → CFGPath (cfg.reverse exitNode) v u
  | _, .nil => .nil
  | _, .snoc p h =>
    CFGPath.cons ((cfg.hasEdge_reverse_iff exitNode _ _).mpr h) (p.reverse exitNode)

end CFGPath

namespace CFG

variable {n : Nat}

/-- Reachability from the entry node of `cfg`. -/
def Reachable (cfg : CFG n) (u : Fin n) : Prop :=
  Nonempty (CFGPath cfg cfg.entry u)

/-- Every node in `cfg` is reachable from `cfg.entry` (Kildall's standard flow-graph condition). -/
def AllReachable (cfg : CFG n) : Prop :=
  ∀ u : Fin n, cfg.Reachable u

/-- The entry node is always reachable via the empty path. -/
theorem reachable_entry (cfg : CFG n) : cfg.Reachable cfg.entry :=
  ⟨.nil⟩

/-- Reachability propagates forward along CFG edges. -/
theorem reachable_of_edge {cfg : CFG n} {u v : Fin n}
    (hu : cfg.Reachable u) (h : cfg.HasEdge u v) : cfg.Reachable v := by
  obtain ⟨p⟩ := hu
  exact ⟨.snoc p h⟩

end CFG

/-! ## Section 4: Dataflow Frameworks and Semantic Meet-Over-All-Paths (`MOP`) -/

/-- A concrete dataflow analysis framework over a finite CFG on `Fin n` and a bounded
meet-semilattice `L`, with edge-indexed transfer functions `transfer u v : L → L` and entry
fact `entryFact : L`. -/
structure DataflowFramework (n : Nat) (L : Type) where
  -- Bounded meet-semilattice of dataflow facts with finite descending chains.
  lat : MeetSemilattice L
  -- Underlying finite control flow graph.
  cfg : CFG n
  -- Transfer function applied when traversing edge `u → v`.
  transfer : Fin n → Fin n → L → L
  -- Dataflow fact holding on entry to `cfg.entry`.
  entryFact : L

namespace DataflowFramework

variable {n : Nat} {L : Type} (df : DataflowFramework n L)

/-- A framework is monotone when every edge transfer function is monotone. -/
def IsMonotone : Prop :=
  ∀ u v : Fin n, df.cfg.HasEdge u v → df.lat.Monotone (df.transfer u v)

/-- A framework is distributive when every edge transfer function distributes over binary meets. -/
def IsDistributive : Prop :=
  ∀ u v : Fin n, df.cfg.HasEdge u v → df.lat.Distributive (df.transfer u v)

/-- Every distributive dataflow framework is monotone. -/
theorem IsDistributive.isMonotone (hd : df.IsDistributive) : df.IsMonotone :=
  fun u v h => (hd u v h).monotone

/-- Forward composition of edge transfer functions along a CFG path `p : u →* v`. -/
def pathTransfer {u : Fin n} : {v : Fin n} → CFGPath df.cfg u v → L → L
  | _, .nil, x => x
  | w, .snoc (v := v) p _, x => df.transfer v w (pathTransfer p x)

/-- Path transfer along the empty path is the identity. -/
@[simp] theorem pathTransfer_nil (u : Fin n) (x : L) :
    df.pathTransfer (.nil : CFGPath df.cfg u u) x = x := rfl

/-- Path transfer along `p.snoc h` applies the final edge's transfer function after `p`. -/
@[simp] theorem pathTransfer_snoc {u v w : Fin n} (p : CFGPath df.cfg u v)
    (h : df.cfg.HasEdge v w) (x : L) :
    df.pathTransfer (.snoc p h) x = df.transfer v w (df.pathTransfer p x) := rfl

/-- Path transfer respects path concatenation: `f_{p ++ q} = f_q ∘ f_p`. -/
theorem pathTransfer_append {u v : Fin n} (p : CFGPath df.cfg u v) :
    ∀ {w : Fin n} (q : CFGPath df.cfg v w) (x : L),
      df.pathTransfer (p.append q) x = df.pathTransfer q (df.pathTransfer p x)
  | _, .nil, _ => rfl
  | _, .snoc q h, x => by
    simp only [CFGPath.append, pathTransfer_snoc, pathTransfer_append p q x]

/-- Path transfer in a monotone framework is monotone for every path. -/
theorem pathTransfer_monotone (hm : df.IsMonotone) {u : Fin n} :
    ∀ {v : Fin n} (p : CFGPath df.cfg u v), df.lat.Monotone (df.pathTransfer p)
  | _, .nil => fun _ _ h => h
  | _, .snoc p h => fun a b hab => hm _ _ h _ _ (pathTransfer_monotone hm p a b hab)

/-- Path transfer in a distributive framework is distributive for every path. -/
theorem pathTransfer_distributive (hd : df.IsDistributive) {u : Fin n} :
    ∀ {v : Fin n} (p : CFGPath df.cfg u v), df.lat.Distributive (df.pathTransfer p)
  | _, .nil => fun _ _ => rfl
  | _, .snoc p h => fun a b => by
    simp only [pathTransfer_snoc]
    rw [pathTransfer_distributive hd p a b, hd _ _ h]

/-- The set (predicate) of all dataflow facts reaching node `u` along finite paths from `entry`. -/
def pathFacts (u : Fin n) : L → Prop :=
  fun x => ∃ p : CFGPath df.cfg df.cfg.entry u, df.pathTransfer p df.entryFact = x

/-- Every reachable node has a nonempty set of path-transferred facts. -/
theorem pathFacts_nonempty_of_reachable {u : Fin n} (hr : df.cfg.Reachable u) :
    ∃ x : L, df.pathFacts u x := by
  obtain ⟨p⟩ := hr
  exact ⟨df.pathTransfer p df.entryFact, p, rfl⟩

/-- Semantic **Meet-Over-All-Paths (`MOP`)** solution at node `u`: the greatest lower bound in
`df.lat` over all paths `p : entry →* u` of `pathTransfer p entryFact`. -/
noncomputable def mop (u : Fin n) : L :=
  df.lat.sInf (df.pathFacts u)

/-- `MOP u` is bounded above by the transferred fact along every path `entry →* u`. -/
theorem mop_le_pathTransfer {u : Fin n} (p : CFGPath df.cfg df.cfg.entry u) :
    df.lat.le (df.mop u) (df.pathTransfer p df.entryFact) :=
  df.lat.sInf_le ⟨p, rfl⟩

/-- Any lattice element below every path-transferred fact into `u` lies below `MOP u`. -/
theorem le_mop_of_forall_paths {u : Fin n} {x : L}
    (h : ∀ p : CFGPath df.cfg df.cfg.entry u, df.lat.le x (df.pathTransfer p df.entryFact)) :
    df.lat.le x (df.mop u) := by
  refine df.lat.le_sInf (fun y hy => ?_)
  obtain ⟨p, rfl⟩ := hy
  exact h p

/-- At the entry node, `MOP entry ≤ entryFact` (witnessed by the empty path). -/
theorem mop_entry_le_entryFact : df.lat.le (df.mop df.cfg.entry) df.entryFact :=
  df.mop_le_pathTransfer .nil

/-- At any unreachable node, `MOP u = ⊤`. -/
theorem mop_unreachable {u : Fin n} (hun : ¬ df.cfg.Reachable u) : df.mop u = df.lat.top := by
  refine df.lat.sInf_empty (fun y hy => ?_)
  obtain ⟨p, _⟩ := hy
  exact hun ⟨p⟩

/-- For any edge `u → v`, `MOP v` lies below the infimum of `transfer u v` applied to all
facts reaching `u`. -/
theorem mop_le_sInf_edge_image {u v : Fin n} (h : df.cfg.HasEdge u v) :
    df.lat.le (df.mop v) (df.lat.sInf (MeetSemilattice.ImagePred (df.transfer u v) (df.pathFacts u))) := by
  refine df.lat.le_sInf (fun y hy => ?_)
  obtain ⟨x, ⟨p, rfl⟩, rfl⟩ := hy
  exact df.mop_le_pathTransfer (.snoc p h)

/-- In a monotone framework, `transfer u v (MOP u)` also lies below `sInf (transfer u v '' pathFacts u)`
(semidistributivity). -/
theorem monotone_transfer_mop_le_sInf_edge_image (hm : df.IsMonotone)
    {u v : Fin n} (h : df.cfg.HasEdge u v) :
    df.lat.le (df.transfer u v (df.mop u))
      (df.lat.sInf (MeetSemilattice.ImagePred (df.transfer u v) (df.pathFacts u))) :=
  MeetSemilattice.Monotone.map_sInf_le df.lat (hm u v h) (df.pathFacts u)

/-- If the entry node has no incoming edges, every path `entry →* entry` is empty, so
`MOP entry = entryFact`. -/
theorem mop_entry_eq_entryFact_of_no_preds (hno : ∀ u : Fin n, ¬ df.cfg.HasEdge u df.cfg.entry) :
    df.mop df.cfg.entry = df.entryFact := by
  refine df.lat.le_antisymm df.mop_entry_le_entryFact ?_
  refine df.le_mop_of_forall_paths (fun p => ?_)
  cases p with
  | nil => exact df.lat.le_refl df.entryFact
  | snoc _ h => exact False.elim (hno _ h)

/-- Length-bounded path facts reaching node `u` in at most `k` edges. -/
def pathFactsBounded (k : Nat) (u : Fin n) : L → Prop :=
  fun x => ∃ p : CFGPath df.cfg df.cfg.entry u, p.length ≤ k ∧ df.pathTransfer p df.entryFact = x

/-- Length-bounded Meet-Over-All-Paths `mopBounded k u` over paths of length at most `k`. -/
noncomputable def mopBounded (k : Nat) (u : Fin n) : L :=
  df.lat.sInf (df.pathFactsBounded k u)

/-- Unbounded `MOP u` is always below every length-bounded approximation `mopBounded k u`. -/
theorem mop_le_mopBounded (k : Nat) (u : Fin n) : df.lat.le (df.mop u) (df.mopBounded k u) :=
  df.lat.sInf_antitone (fun _ ⟨p, _, hp⟩ => ⟨p, hp⟩)

/-- Increasing the path-length bound monotonically decreases `mopBounded`. -/
theorem mopBounded_antitone {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (u : Fin n) :
    df.lat.le (df.mopBounded k₂ u) (df.mopBounded k₁ u) :=
  df.lat.sInf_antitone (fun _ ⟨p, hlen, hp⟩ => ⟨p, Nat.le_trans hlen hk, hp⟩)

end DataflowFramework

end PNP.Kildall73SemilatticeCFGCore
