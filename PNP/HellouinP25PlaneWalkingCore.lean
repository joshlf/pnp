/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Plane-Walking Automata on Two-Dimensional Subshifts: Core Theory

This module formalizes the foundational definitions and structural theorems of
Benjamin Hellouin de Menibus and Pacome Perrotin, *"Subshifts Defined by Nondeterministic
and Alternating Plane-Walking Automata"*, STACS 2025, LIPIcs Vol. 327, Article 48,
pp. 48:1-48:15 (`doi:10.4230/LIPIcs.STACS.2025.48`).

## Contents

1. **Symbolic Dynamics on `Int x Int` (Section 2.1):**
   - Lattice positions `Pos`, five-way directions `Dir5`, two-dimensional configurations
     `Config2D`, shifts `shift2D`, one-block projections `mapConfig2D`, finite patterns
     `Pattern2D`, forbidden-pattern subshifts `ForbSubshift2D`, general finite-type subshifts
     `IsSFT2D`, nearest-neighbor subshifts of finite type `IsNNSFT2D`, four-cell neighborhood
     SFTs `IsLocal4SFT2D`, and sofic subshifts `IsSofic2D`.
2. **Core Finite Combinatorics (Zero External Dependencies):**
   - Explicit finite bijections `FinBij`, finite pigeonhole principle `fin_pigeonhole`,
     discrete intermediate value lemmas `discrete_ivt_first` and `discrete_ivt_last`,
     interval avoidance `exists_int_avoiding_list`, and an explicit lattice bijection
     `enumPos` / `posIdx` between `Nat` and `Pos`.
3. **Recognisable Subshifts and Proposition 3 (Section 2.3):**
   - Recognising two-dimensional automata `RecAutomaton2D`, recognised finite patterns
     `RecLang`, recognised subshifts `RecSubshift`, pure-core Konig compactness on `Pos`,
     and the three-way characterization `prop3_sofic_equiv`.
4. **Alternating Plane-Walking Automata and Coinductive Acceptance (Section 3.1):**
   - Alternating PWAs `AltPWA`, greatest-fixed-point acceptance `StepClosed` / `AcceptFrom` /
     `Accepts`, shift invariance, existential infinite-branch characterization
     `acceptFrom_iff_exists_branch`, and universal finite-rejecting-walk characterization
     `acceptFrom_iff_no_rejecting_walk`.
5. **Alternation Hierarchy (Section 4.1, Definitions 11-13):**
   - Deterministic PWAs `IsDetPWA`, quantifier-block decompositions `IsSigmaN` / `IsPiN`,
     bounded-alternation classes `IsDeltaN`, and hierarchy inclusions.
6. **Proposition 7 (`Alt <= Sofic`), Lemma 15 (SFT Intersection), and Proposition 6:**
   - Repaired powerset SFT encoding (`prop7_alt_subset_sofic`) with both the label guard and
     non-emptiness clause for universal states, plus formal counterexamples to the unguarded
     and unguarded-sink formulations (`prop7_literal_cond3_label_bug`,
     `prop7_literal_cond3_sink_bug`).
   - Deterministic `{stay, left, right, up}` SFT intersection (`lemma15_local4_inter_sigmaN`,
     `lemma15_local4_inter_piN`, `lemma15_local4_inter_deltaN`, and nearest-neighbor
     specializations).
   - Strict inclusion `SFT < Delta_1 <= Alt` (`prop6_sft_strict_sub_delta1`) via an explicit
     five-state deterministic PWA recognizing even-length runs of ones.
-/

namespace PNP.HellouinP25PlaneWalkingCore

/-! ## Section 1: Positions, Directions, Configurations, and Subshifts -/

/-- A two-dimensional integer lattice position `(x, y)`. -/
abbrev Pos := Prod Int Int

/-- Componentwise addition on `Pos`. -/
def posAdd (p q : Pos) : Pos := (p.1 + q.1, p.2 + q.2)

/-- Componentwise subtraction on `Pos`. -/
def posSub (p q : Pos) : Pos := (p.1 - q.1, p.2 - q.2)

/-- Componentwise negation on `Pos`. -/
def posNeg (p : Pos) : Pos := (-p.1, -p.2)

/-- Integer scalar multiplication on `Pos`. -/
def posScale (m : Int) (p : Pos) : Pos := (m * p.1, m * p.2)

/-- The `L^1` (Manhattan) norm of a lattice position. -/
def norm1 (p : Pos) : Nat := p.1.natAbs + p.2.natAbs

/-- The Manhattan distance between two lattice positions. -/
def manhattan (p q : Pos) : Nat := norm1 (posSub p q)

/-- Exact integer 2x2 determinant `p.1 * q.2 - p.2 * q.1`. -/
def det2 (p q : Pos) : Int := p.1 * q.2 - p.2 * q.1

/-- Adding `(0, 0)` on the right leaves a position unchanged. -/
theorem posAdd_zero (p : Pos) : posAdd p (0, 0) = p := by
  cases p; simp [posAdd]

/-- Adding `(0, 0)` on the left leaves a position unchanged. -/
theorem zero_posAdd (p : Pos) : posAdd (0, 0) p = p := by
  cases p; simp [posAdd]

/-- Associativity of position addition. -/
theorem posAdd_assoc (p q r : Pos) : posAdd (posAdd p q) r = posAdd p (posAdd q r) := by
  cases p; cases q; cases r; simp only [posAdd, Prod.mk.injEq]; omega

/-- Commutativity of position addition. -/
theorem posAdd_comm (p q : Pos) : posAdd p q = posAdd q p := by
  cases p; cases q; simp only [posAdd, Prod.mk.injEq]; omega

/-- Canceling a position with its negation gives the origin. -/
theorem posAdd_posNeg (p : Pos) : posAdd p (posNeg p) = (0, 0) := by
  cases p; simp only [posAdd, posNeg, Prod.mk.injEq]; omega

/-- Subtracting and re-adding recovers the original position. -/
theorem posAdd_posSub (p q : Pos) : posAdd (posSub p q) q = p := by
  cases p; cases q; simp only [posAdd, posSub, Prod.mk.injEq]; omega

/-- The `L^1` norm is zero if and only if the position is `(0, 0)`. -/
theorem norm1_eq_zero_iff (p : Pos) : norm1 p = 0 <-> p = (0, 0) := by
  cases p; simp only [norm1, Prod.mk.injEq]; omega

/-- Triangle inequality for `norm1`. -/
theorem norm1_posAdd_le (p q : Pos) : norm1 (posAdd p q) <= norm1 p + norm1 q := by
  cases p; cases q; simp only [norm1, posAdd]; omega

/-- Negation preserves `norm1`. -/
theorem norm1_posNeg (p : Pos) : norm1 (posNeg p) = norm1 p := by
  cases p; simp only [norm1, posNeg]; omega

/-- Scaling multiplies `norm1` by `m.natAbs`. -/
theorem norm1_posScale (m : Int) (p : Pos) : norm1 (posScale m p) = m.natAbs * norm1 p := by
  cases p; simp only [norm1, posScale, Int.natAbs_mul, Nat.mul_add]

/-- The five allowed plane-walking directions: stay, right, left, up, down. -/
inductive Dir5 where
  -- Stay at the current position `(0, 0)`.
  | stay
  -- Move east `(1, 0)`.
  | right
  -- Move west `(-1, 0)`.
  | left
  -- Move north `(0, 1)`.
  | up
  -- Move south `(0, -1)`.
  | down
  deriving DecidableEq, Repr

/-- The displacement vector associated with a `Dir5` move. -/
def Dir5.vec : Dir5 -> Pos
  | Dir5.stay => (0, 0)
  | Dir5.right => (1, 0)
  | Dir5.left => (-1, 0)
  | Dir5.up => (0, 1)
  | Dir5.down => (0, -1)

/-- The opposite direction of a `Dir5` move. -/
def Dir5.inv : Dir5 -> Dir5
  | Dir5.stay => Dir5.stay
  | Dir5.right => Dir5.left
  | Dir5.left => Dir5.right
  | Dir5.up => Dir5.down
  | Dir5.down => Dir5.up

/-- Exhaustive list of all five directions. -/
def Dir5.all : List Dir5 := [Dir5.stay, Dir5.right, Dir5.left, Dir5.up, Dir5.down]

/-- Every `Dir5` belongs to `Dir5.all`. -/
theorem Dir5.mem_all (d : Dir5) : Membership.mem Dir5.all d := by
  cases d <;> simp [Dir5.all]

/-- Every `Dir5` step has `L^1` norm at most `1`. -/
theorem Dir5.norm1_vec_le_one (d : Dir5) : norm1 d.vec <= 1 := by
  cases d <;> decide

/-- Adding a direction vector and its inverse returns to the starting position. -/
theorem Dir5.posAdd_inv (p : Pos) (d : Dir5) : posAdd (posAdd p d.vec) d.inv.vec = p := by
  cases p; cases d <;> simp only [Dir5.vec, Dir5.inv, posAdd, Prod.mk.injEq] <;> omega

/-- A two-dimensional configuration assigning a symbol in `Sigma` to each lattice position. -/
abbrev Config2D (Sigma : Type) := Pos -> Sigma

/-- A one-dimensional configuration assigning a symbol in `Sigma` to each integer coordinate. -/
abbrev Config1D (Sigma : Type) := Int -> Sigma

/-- Translate a two-dimensional configuration by offset `p`. -/
def shift2D {Sigma : Type} (p : Pos) (x : Config2D Sigma) : Config2D Sigma :=
  fun q => x (posAdd p q)

/-- Translate a one-dimensional configuration by offset `k`. -/
def shift1D {Sigma : Type} (k : Int) (x : Config1D Sigma) : Config1D Sigma :=
  fun i => x (i + k)

/-- Apply a letter-to-letter projection pointwise to a two-dimensional configuration. -/
def mapConfig2D {Sigma' Sigma : Type} (pi : Sigma' -> Sigma) (x : Config2D Sigma') :
    Config2D Sigma :=
  fun p => pi (x p)

/-- A finite two-dimensional pattern with explicit finite support list `supp` and values `val`. -/
structure Pattern2D (Sigma : Type) where
  -- Finite list of relative positions forming the pattern support.
  supp : List Pos
  -- Symbol value assigned at each relative position.
  val : Pos -> Sigma

/-- A pattern `pat` appears in configuration `x` at translation offset `offset`. -/
def patternAppearsAt {Sigma : Type} (pat : Pattern2D Sigma) (x : Config2D Sigma)
    (offset : Pos) : Prop :=
  forall p, Membership.mem pat.supp p -> x (posAdd offset p) = pat.val p

/-- A pattern `pat` appears somewhere in configuration `x`. -/
def patternAppears {Sigma : Type} (pat : Pattern2D Sigma) (x : Config2D Sigma) : Prop :=
  exists offset, patternAppearsAt pat x offset

/-- The subshift of configurations avoiding all patterns satisfying predicate `F`. -/
def ForbSubshift2D {Sigma : Type} (F : Pattern2D Sigma -> Prop) : Config2D Sigma -> Prop :=
  fun x => forall pat, F pat -> Not (patternAppears pat x)

/-- The subshift of configurations avoiding every pattern in a finite list `F`. -/
def ForbList2D {Sigma : Type} (F : List (Pattern2D Sigma)) : Config2D Sigma -> Prop :=
  fun x => forall pat, Membership.mem F pat -> Not (patternAppears pat x)

/-- A two-dimensional subshift of finite type (defined by a finite list of forbidden patterns). -/
def IsSFT2D {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists F : List (Pattern2D Sigma), forall x, X x <-> ForbList2D F x

/-- A nearest-neighbor two-dimensional SFT defined by horizontal and vertical adjacency checks. -/
def IsNNSFT2D {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists (hOk vOk : Sigma -> Sigma -> Bool),
    forall x, X x <->
      (forall p, hOk (x p) (x (posAdd p (1, 0))) = true /\
                 vOk (x p) (x (posAdd p (0, 1))) = true)

/-- A four-cell neighborhood SFT defined by a local check on `{center, left, right, up}`. -/
def IsLocal4SFT2D {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists ok4 : Sigma -> Sigma -> Sigma -> Sigma -> Bool,
    forall x, X x <->
      forall p, ok4 (x p) (x (posAdd p (-1, 0))) (x (posAdd p (1, 0))) (x (posAdd p (0, 1))) = true

/-- Every nearest-neighbor SFT is a four-cell neighborhood SFT. -/
theorem isNNSFT2D_implies_isLocal4SFT2D {Sigma : Type} {X : Config2D Sigma -> Prop}
    (hX : IsNNSFT2D X) : IsLocal4SFT2D X := by
  cases hX with
  | intro hOk hrest =>
    cases hrest with
    | intro vOk hiff =>
      refine Exists.intro (fun c _ r u => hOk c r && vOk c u) ?_
      intro x
      rw [hiff x]
      exact Iff.intro
        (fun h p => by simp only [Bool.and_eq_true]; exact h p)
        (fun h p => by have hp := h p; simp only [Bool.and_eq_true] at hp; exact hp)

/-- A two-dimensional sofic subshift: letter-to-letter projection of a finite-alphabet NN-SFT. -/
def IsSofic2D {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists (m : Nat) (hOk vOk : Fin m -> Fin m -> Bool) (pi : Fin m -> Sigma),
    forall x, X x <->
      exists y : Config2D (Fin m),
        (forall p, hOk (y p) (y (posAdd p (1, 0))) = true /\
                   vOk (y p) (y (posAdd p (0, 1))) = true) /\
        (forall p, pi (y p) = x p)

/-! ## Section 2: Pure-Core Finite Combinatorics and Lattice Enumeration -/

/-- An explicit bijection between a finite type `alpha` and `Fin card`. -/
structure FinBij (alpha : Type) where
  -- Number of elements of `alpha`.
  card : Nat
  -- Encoding map into `Fin card`.
  toFin : alpha -> Fin card
  -- Decoding map from `Fin card`.
  ofFin : Fin card -> alpha
  -- Round-trip identity on `alpha`.
  left_inv : forall a, ofFin (toFin a) = a
  -- Round-trip identity on `Fin card`.
  right_inv : forall i, toFin (ofFin i) = i

/-- Identity finite bijection on `Fin n`. -/
def FinBij.fin (n : Nat) : FinBij (Fin n) where
  card := n
  toFin := fun i => i
  ofFin := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Explicit finite bijection on `Bool` with cardinality `2`. -/
def FinBij.bool : FinBij Bool where
  card := 2
  toFin := fun b => if b then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
  ofFin := fun i => decide (i.1 = 1)
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    intro i
    cases i with
    | mk v hv =>
      have hcases : v = 0 \/ v = 1 := by omega
      cases hcases with
      | inl h0 => subst h0; rfl
      | inr h1 => subst h1; rfl

/-- Explicit finite bijection on a product type `Prod alpha beta`. -/
def FinBij.prod {alpha beta : Type} (e1 : FinBij alpha) (e2 : FinBij beta) :
    FinBij (Prod alpha beta) :=
  if h2 : e2.card = 0 then
    { card := 0
      toFin := fun p => Fin.elim0 (Eq.mp (congrArg Fin h2) (e2.toFin p.2))
      ofFin := fun i => Fin.elim0 i
      left_inv := fun p => Fin.elim0 (Eq.mp (congrArg Fin h2) (e2.toFin p.2))
      right_inv := fun i => Fin.elim0 i }
  else
    have h2pos : 0 < e2.card := Nat.pos_of_ne_zero h2
    { card := e1.card * e2.card
      toFin := fun p =>
        Fin.mk ((e1.toFin p.1).1 * e2.card + (e2.toFin p.2).1) (by
          have h1lt := (e1.toFin p.1).2
          have h2lt := (e2.toFin p.2).2
          have hmul : ((e1.toFin p.1).1 + 1) * e2.card <= e1.card * e2.card :=
            Nat.mul_le_mul_right e2.card h1lt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega)
      ofFin := fun i =>
        (e1.ofFin (Fin.mk (i.1 / e2.card)
            (Nat.div_lt_of_lt_mul
              (Eq.mp (congrArg (fun m => i.1 < m) (Nat.mul_comm e1.card e2.card)) i.2))),
         e2.ofFin (Fin.mk (i.1 % e2.card) (Nat.mod_lt i.1 h2pos)))
      left_inv := by
        intro p
        cases p with
        | mk a b =>
          have h1lt := (e1.toFin a).2
          have h2lt := (e2.toFin b).2
          have hdiv : ((e1.toFin a).1 * e2.card + (e2.toFin b).1) / e2.card = (e1.toFin a).1 := by
            rw [Nat.mul_comm, Nat.mul_add_div h2pos, Nat.div_eq_of_lt h2lt, Nat.add_zero]
          have hmod : ((e1.toFin a).1 * e2.card + (e2.toFin b).1) % e2.card = (e2.toFin b).1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2lt]
          apply Prod.ext
          . have hbd : ((e1.toFin a).1 * e2.card + (e2.toFin b).1) / e2.card < e1.card := by
              rw [hdiv]; exact h1lt
            have heq : Fin.mk (((e1.toFin a).1 * e2.card + (e2.toFin b).1) / e2.card) hbd =
                e1.toFin a := Fin.ext hdiv
            dsimp only
            rw [heq, e1.left_inv]
          . have heq : Fin.mk (((e1.toFin a).1 * e2.card + (e2.toFin b).1) % e2.card)
                (Nat.mod_lt _ h2pos) = e2.toFin b := Fin.ext hmod
            dsimp only
            rw [heq, e2.left_inv]
      right_inv := by
        intro i
        apply Fin.ext
        dsimp only
        rw [e1.right_inv, e2.right_inv]
        have hdm := Nat.div_add_mod i.1 e2.card
        rw [Nat.mul_comm] at hdm
        exact hdm }

/-- Explicit finite bijection on a disjoint union `Sum alpha beta`. -/
def FinBij.sum {alpha beta : Type} (e1 : FinBij alpha) (e2 : FinBij beta) :
    FinBij (Sum alpha beta) where
  card := e1.card + e2.card
  toFin := fun s =>
    match s with
    | Sum.inl a => Fin.mk (e1.toFin a).1 (by have h := (e1.toFin a).2; omega)
    | Sum.inr b => Fin.mk (e1.card + (e2.toFin b).1) (by have h := (e2.toFin b).2; omega)
  ofFin := fun i =>
    if h : i.1 < e1.card then Sum.inl (e1.ofFin (Fin.mk i.1 h))
    else Sum.inr (e2.ofFin (Fin.mk (i.1 - e1.card) (by omega)))
  left_inv := by
    intro s
    cases s with
    | inl a =>
      have hlt : (e1.toFin a).1 < e1.card := (e1.toFin a).2
      dsimp only; simp only [hlt, dite_true]
      exact congrArg Sum.inl (e1.left_inv a)
    | inr b =>
      have h2lt : (e2.toFin b).1 < e2.card := (e2.toFin b).2
      have hge : Not (e1.card + (e2.toFin b).1 < e1.card) := by omega
      dsimp only; simp only [hge, dite_false]
      have hsub : e1.card + (e2.toFin b).1 - e1.card = (e2.toFin b).1 := by omega
      have hfin : Fin.mk (e1.card + (e2.toFin b).1 - e1.card) (by omega) = e2.toFin b :=
        Fin.ext hsub
      rw [hfin, e2.left_inv]
  right_inv := by
    intro i
    by_cases h : i.1 < e1.card
    . simp only [h, dite_true, e1.right_inv]
    . simp only [h, dite_false, e2.right_inv]
      apply Fin.ext; dsimp only; omega

/-- Explicit finite bijection on finite function spaces `Fin n -> alpha`. -/
def FinBij.finFun {alpha : Type} (e : FinBij alpha) : (n : Nat) -> FinBij (Fin n -> alpha)
  | 0 =>
    { card := 1
      toFin := fun _ => Fin.mk 0 Nat.zero_lt_one
      ofFin := fun _ i => Fin.elim0 i
      left_inv := by intro f; funext i; exact Fin.elim0 i
      right_inv := by intro i; apply Fin.ext; omega }
  | n + 1 =>
    let tail := FinBij.finFun e n
    let prodBij := FinBij.prod e tail
    { card := prodBij.card
      toFin := fun f => prodBij.toFin (f (Fin.mk 0 (Nat.zero_lt_succ n)), fun i => f i.succ)
      ofFin := fun idx j =>
        let pair := prodBij.ofFin idx
        if hj : j.1 = 0 then pair.1 else pair.2 (Fin.mk (j.1 - 1) (by omega))
      left_inv := by
        intro f
        funext j
        dsimp only
        rw [prodBij.left_inv]
        by_cases hj : j.1 = 0
        . simp only [hj, dite_true]
          have hjeq : Fin.mk 0 (Nat.zero_lt_succ n) = j := Fin.ext (Eq.symm hj)
          rw [hjeq]
        . simp only [hj, dite_false]
          have hjeq : (Fin.mk (j.1 - 1) (by omega) : Fin n).succ = j := by
            apply Fin.ext; simp only [Fin.succ]; omega
          rw [hjeq]
      right_inv := by
        intro idx
        have hpair :
            ((prodBij.ofFin idx).1,
             fun i : Fin n =>
               if h : i.succ.1 = 0 then (prodBij.ofFin idx).1
               else (prodBij.ofFin idx).2 (Fin.mk (i.succ.1 - 1) (by omega))) =
            prodBij.ofFin idx := by
          cases h : prodBij.ofFin idx with
          | mk a g =>
            apply Prod.ext
            . rfl
            . funext i
              have hne' : Not (i.succ.1 = 0) := by simp [Fin.succ]
              simp only [hne', dite_false]
              have hieq : Fin.mk (i.succ.1 - 1) (by omega) = i := by
                apply Fin.ext; simp [Fin.succ]
              rw [hieq]
        dsimp only; simp only [dite_true]
        rw [hpair, prodBij.right_inv] }

/-- Finite pigeonhole principle: every map `Fin (n + 1) -> Fin n` has a strict collision. -/
theorem fin_pigeonhole : forall (n : Nat) (f : Fin (n + 1) -> Fin n),
    exists i j : Fin (n + 1), i.1 < j.1 /\ f i = f j
  | 0, f => Fin.elim0 (f (Fin.mk 0 Nat.zero_lt_one))
  | n + 1, f => by
    let last : Fin (n + 2) := Fin.mk (n + 1) (Nat.lt_succ_self (n + 1))
    by_cases hhit : exists i : Fin (n + 1), f (Fin.mk i.1 (by omega)) = f last
    . cases hhit with
      | intro i hi =>
        exact Exists.intro (Fin.mk i.1 (by omega)) (Exists.intro last (And.intro i.2 hi))
    . let g : Fin (n + 1) -> Fin n := fun i =>
        let fi := f (Fin.mk i.1 (by omega))
        if hlt : fi.1 < (f last).1 then Fin.mk fi.1 (by omega)
        else Fin.mk (fi.1 - 1) (by
          have hneq : Not (fi.1 = (f last).1) := fun h => hhit (Exists.intro i (Fin.ext h))
          omega)
      cases fin_pigeonhole n g with
      | intro i hi =>
        cases hi with
        | intro j hij =>
          have hfeq : f (Fin.mk i.1 (by omega)) = f (Fin.mk j.1 (by omega)) := by
            have hi_ne : Not ((f (Fin.mk i.1 (by omega))).1 = (f last).1) :=
              fun h => hhit (Exists.intro i (Fin.ext h))
            have hj_ne : Not ((f (Fin.mk j.1 (by omega))).1 = (f last).1) :=
              fun h => hhit (Exists.intro j (Fin.ext h))
            have hval : (g i).1 = (g j).1 := congrArg Fin.val hij.2
            apply Fin.ext
            by_cases h1 : (f (Fin.mk i.1 (by omega))).1 < (f last).1 <;>
              by_cases h2 : (f (Fin.mk j.1 (by omega))).1 < (f last).1
            . simp only [g, h1, h2, dite_true] at hval; omega
            . simp only [g, h1, h2, dite_true, dite_false] at hval; omega
            . simp only [g, h1, h2, dite_true, dite_false] at hval; omega
            . simp only [g, h1, h2, dite_false] at hval; omega
          exact Exists.intro (Fin.mk i.1 (by omega))
            (Exists.intro (Fin.mk j.1 (by omega)) (And.intro hij.1 hfeq))

/-- Well-ordering on bounded natural numbers: if `P` holds below `n`, it has a least witness. -/
theorem exists_least_nat_le (P : Nat -> Prop) :
    forall n : Nat, (exists t, t <= n /\ P t) ->
      exists t, t <= n /\ P t /\ (forall u, u < t -> Not (P u)) := by
  intro n
  induction n with
  | zero =>
    intro hex
    cases hex with
    | intro t ht =>
      have ht0 : t = 0 := by omega
      subst ht0
      exact Exists.intro 0 (And.intro (Nat.le_refl 0)
        (And.intro ht.2 (fun u hu => False.elim (Nat.not_lt_zero u hu))))
  | succ n ih =>
    intro hex
    by_cases hprev : exists t, t <= n /\ P t
    . cases ih hprev with
      | intro t ht =>
        exact Exists.intro t (And.intro (Nat.le_trans ht.1 (Nat.le_succ n)) ht.2)
    . cases hex with
      | intro t ht =>
        have hteq : t = n + 1 := by
          by_cases hlt : t <= n
          . exact False.elim (hprev (Exists.intro t (And.intro hlt ht.2)))
          . omega
        subst hteq
        refine Exists.intro (n + 1) (And.intro (Nat.le_refl _) (And.intro ht.2 ?_))
        intro u hu hpu
        exact hprev (Exists.intro u (And.intro (by omega) hpu))

/-- Discrete intermediate value theorem (first hit) for unit-upward-step integer sequences. -/
theorem discrete_ivt_first (f : Nat -> Int) (hstep : forall t, f (t + 1) <= f t + 1)
    (target : Int) (T : Nat) (h0 : f 0 <= target) (hT : target <= f T) :
    exists t : Nat, t <= T /\ f t = target /\ (forall u, u < t -> f u < target) := by
  have hex : exists t, t <= T /\ target <= f t := Exists.intro T (And.intro (Nat.le_refl T) hT)
  cases exists_least_nat_le (fun t => target <= f t) T hex with
  | intro t ht =>
    refine Exists.intro t (And.intro ht.1 (And.intro ?_ ?_))
    . cases t with
      | zero => have hge := ht.2.1; omega
      | succ t' =>
        have hge := ht.2.1
        have hlt : Not (target <= f t') := ht.2.2 t' (Nat.lt_succ_self t')
        have hs := hstep t'
        omega
    . intro u hu; have hnot := ht.2.2 u hu; omega

/-- Discrete intermediate value theorem (last hit) for unit-upward-step integer sequences. -/
theorem discrete_ivt_last (f : Nat -> Int) (hstep : forall t, f (t + 1) <= f t + 1)
    (target : Int) (T : Nat) (h0 : f 0 <= target) (hT : target < f T) :
    exists t : Nat, t < T /\ f t = target /\ (forall u, t < u -> u <= T -> target < f u) := by
  have hex : exists k, k <= T /\ f (T - k) <= target := by
    refine Exists.intro T (And.intro (Nat.le_refl T) ?_); rw [Nat.sub_self]; exact h0
  cases exists_least_nat_le (fun k => f (T - k) <= target) T hex with
  | intro k hk =>
    have hkpos : 0 < k := by
      cases k with
      | zero => have hle := hk.2.1; rw [Nat.sub_zero] at hle; omega
      | succ k' => exact Nat.zero_lt_succ k'
    refine Exists.intro (T - k) (And.intro (by omega) (And.intro ?_ ?_))
    . have hle := hk.2.1
      have hgt : Not (f (T - (k - 1)) <= target) := hk.2.2 (k - 1) (by omega)
      have hidx : T - (k - 1) = (T - k) + 1 := by omega
      rw [hidx] at hgt
      have hs := hstep (T - k); omega
    . intro u htu huT
      have hnot := hk.2.2 (T - u) (by omega)
      have hidx : T - (T - u) = u := by omega
      rw [hidx] at hnot; omega

/-- Erase a single occurrence of an integer from a list. -/
private def eraseInt (x : Int) : List Int -> List Int
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseInt x ys

/-- Membership in `eraseInt x L` for any `z` distinct from `x`. -/
private theorem mem_eraseInt_of_ne {x z : Int} (hne : Not (z = x)) :
    forall L : List Int, Membership.mem L z -> Membership.mem (eraseInt x L) z := by
  intro L; induction L with
  | nil => intro h; cases h
  | cons y ys ih =>
    intro h; simp only [eraseInt]
    by_cases hy : y = x
    . simp only [hy, ite_true]; rw [List.mem_cons] at h
      cases h with | inl hzy => exact False.elim (hne (Eq.trans hzy hy)) | inr hm => exact hm
    . simp only [hy, ite_false]; rw [List.mem_cons] at h |-
      cases h with | inl hzy => exact Or.inl hzy | inr hm => exact Or.inr (ih hm)

/-- Erasing a member strictly decreases list length. -/
private theorem length_eraseInt_lt {x : Int} :
    forall L : List Int, Membership.mem L x -> (eraseInt x L).length + 1 = L.length := by
  intro L; induction L with
  | nil => intro h; cases h
  | cons y ys ih =>
    intro h; simp only [eraseInt]
    by_cases hy : y = x
    . simp only [hy, ite_true, List.length_cons]
    . simp only [hy, ite_false, List.length_cons]; rw [List.mem_cons] at h
      cases h with
      | inl hxy => exact False.elim (hy (Eq.symm hxy))
      | inr hm => have hrec := ih hm; omega

/-- Every interval `[a, a + n - 1]` strictly larger than a list `L` avoids `L`. -/
theorem exists_int_avoiding_list_len :
    forall (n : Nat) (a : Int) (L : List Int), L.length < n ->
      exists k : Nat, k < n /\ Not (Membership.mem L (a + (k : Int))) := by
  intro n; induction n with
  | zero => intro _ _ hlt; omega
  | succ n ih =>
    intro a L hlt
    by_cases hmem : Membership.mem L a
    . have hlen : (eraseInt a L).length < n := by have hdec := length_eraseInt_lt L hmem; omega
      cases ih (a + 1) (eraseInt a L) hlen with
      | intro k hk =>
        refine Exists.intro (k + 1) (And.intro (by have := hk.1; omega) ?_)
        intro hin
        have hne : Not (a + ((k + 1 : Nat) : Int) = a) := by omega
        have hin' := mem_eraseInt_of_ne hne L hin
        have heq : a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) := by omega
        rw [heq] at hin'; exact hk.2 hin'
    . refine Exists.intro 0 (And.intro (Nat.zero_lt_succ n) ?_)
      have h0 : a + ((0 : Nat) : Int) = a := by omega
      rw [h0]; exact hmem

/-- Every list `L` of integers is avoided by some point in `[a, a + L.length]`. -/
theorem exists_int_avoiding_list (a : Int) (L : List Int) :
    exists z : Int, a <= z /\ z <= a + (L.length : Int) /\ Not (Membership.mem L z) := by
  cases exists_int_avoiding_list_len (L.length + 1) a L (Nat.lt_succ_self L.length) with
  | intro k hk =>
    have hklt := hk.1
    exact Exists.intro (a + (k : Int)) (And.intro (by omega) (And.intro (by omega) hk.2))

/-- Zigzag decoding from `Nat` to `Int`. -/
def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then ((n / 2 : Nat) : Int) else -(((n / 2 + 1 : Nat) : Int))

/-- Zigzag encoding from `Int` to `Nat`. -/
def intToNat (z : Int) : Nat :=
  if 0 <= z then 2 * z.natAbs else 2 * z.natAbs - 1

/-- Round-trip identity `natToInt (intToNat z) = z`. -/
theorem natToInt_intToNat (z : Int) : natToInt (intToNat z) = z := by
  unfold natToInt intToNat
  by_cases h : 0 <= z
  . simp only [h, ite_true]
    have hmod : (2 * z.natAbs) % 2 = 0 := by omega
    simp only [hmod, ite_true]; omega
  . simp only [h, ite_false]
    have hpos : 0 < z.natAbs := by omega
    have hmod : Not ((2 * z.natAbs - 1) % 2 = 0) := by omega
    simp only [hmod, ite_false]; omega

/-- Round-trip identity `intToNat (natToInt n) = n`. -/
theorem intToNat_natToInt (n : Nat) : intToNat (natToInt n) = n := by
  unfold natToInt intToNat
  by_cases h : n % 2 = 0
  . simp only [h, ite_true]
    have hnonneg : (0 : Int) <= ((n / 2 : Nat) : Int) := by omega
    simp only [hnonneg, ite_true]; omega
  . simp only [h, ite_false]
    have hneg : Not ((0 : Int) <= -(((n / 2 + 1 : Nat) : Int))) := by omega
    simp only [hneg, ite_false]; omega

/-- Successor in diagonal enumeration of `Prod Nat Nat`. -/
private def nextPair : Prod Nat Nat -> Prod Nat Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

/-- Predecessor in diagonal enumeration of `Prod Nat Nat`. -/
private def prevPair : Prod Nat Nat -> Prod Nat Nat
  | (0, 0) => (0, 0)
  | (a + 1, 0) => (0, a)
  | (a, b + 1) => (a + 1, b)

/-- Diagonal enumeration decoding `Nat -> Prod Nat Nat`. -/
def natToPair : Nat -> Prod Nat Nat
  | 0 => (0, 0)
  | n + 1 => nextPair (natToPair n)

/-- Cantor diagonal encoding `Prod Nat Nat -> Nat`. -/
def pairToNat (p : Prod Nat Nat) : Nat :=
  ((p.1 + p.2) * (p.1 + p.2 + 1)) / 2 + p.2

/-- Advancing by `nextPair` increments `pairToNat` by `1`. -/
private theorem pairToNat_nextPair (p : Prod Nat Nat) :
    pairToNat (nextPair p) = pairToNat p + 1 := by
  cases p with
  | mk a b =>
    cases a with
    | zero =>
      simp only [nextPair, pairToNat, Nat.zero_add, Nat.add_zero]
      have hmul : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by
        rw [Nat.mul_add, Nat.mul_comm (b + 1) b, Nat.mul_comm (b + 1) 2]
      have hdiv : (b * (b + 1) + 2 * (b + 1)) / 2 = (b * (b + 1)) / 2 + (b + 1) :=
        Nat.add_mul_div_left (b * (b + 1)) (b + 1) (by omega)
      rw [hmul, hdiv]; omega
    | succ a' =>
      simp only [nextPair, pairToNat]
      have hsum : a' + (b + 1) = a' + 1 + b := by omega
      rw [hsum]; omega

/-- Round-trip identity `pairToNat (natToPair n) = n`. -/
theorem pairToNat_natToPair (n : Nat) : pairToNat (natToPair n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natToPair, pairToNat_nextPair, ih]

/-- `nextPair (prevPair p) = p` for every nonzero pair `p`. -/
private theorem nextPair_prevPair (p : Prod Nat Nat) (hne : Not (p = (0, 0))) :
    nextPair (prevPair p) = p := by
  cases p with
  | mk a b =>
    cases b with
    | zero =>
      cases a with
      | zero => exact False.elim (hne rfl)
      | succ a' => rfl
    | succ b' => cases a <;> rfl

/-- Auxiliary induction proving `natToPair (pairToNat p) = p`. -/
private theorem natToPair_of_pairToNat_eq :
    forall (k : Nat) (p : Prod Nat Nat), pairToNat p = k -> natToPair k = p := by
  intro k; induction k with
  | zero =>
    intro p hp
    cases p with
    | mk a b =>
      simp only [pairToNat] at hp
      have hb0 : b = 0 := by omega
      subst hb0; simp only [Nat.add_zero] at hp
      cases a with
      | zero => rfl
      | succ a' =>
        have hpos : 2 <= (a' + 1) * (a' + 1 + 1) := by
          have hm := Nat.mul_le_mul (show 1 <= a' + 1 by omega) (show 2 <= a' + 1 + 1 by omega)
          omega
        have hdiv : 1 <= ((a' + 1) * (a' + 1 + 1)) / 2 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hpos
        omega
  | succ k ih =>
    intro p hp
    have hne : Not (p = (0, 0)) := by intro h0; subst h0; simp [pairToNat] at hp
    have hnp := nextPair_prevPair p hne
    have hprev : pairToNat (prevPair p) = k := by
      have hstep := pairToNat_nextPair (prevPair p); rw [hnp, hp] at hstep; omega
    simp only [natToPair, ih (prevPair p) hprev, hnp]

/-- Round-trip identity `natToPair (pairToNat p) = p`. -/
theorem natToPair_pairToNat (p : Prod Nat Nat) : natToPair (pairToNat p) = p :=
  natToPair_of_pairToNat_eq (pairToNat p) p rfl

/-- Explicit bijection enumerating all two-dimensional lattice positions `Nat -> Pos`. -/
def enumPos (n : Nat) : Pos :=
  let pr := natToPair n
  (natToInt pr.1, natToInt pr.2)

/-- Inverse index of a lattice position `Pos -> Nat`. -/
def posIdx (p : Pos) : Nat :=
  pairToNat (intToNat p.1, intToNat p.2)

/-- Round-trip identity `enumPos (posIdx p) = p`. -/
theorem enumPos_posIdx (p : Pos) : enumPos (posIdx p) = p := by
  cases p; simp only [enumPos, posIdx, natToPair_pairToNat, natToInt_intToNat]

/-- Round-trip identity `posIdx (enumPos n) = n`. -/
theorem posIdx_enumPos (n : Nat) : posIdx (enumPos n) = n := by
  unfold enumPos posIdx
  cases h : natToPair n with
  | mk a b =>
    simp only [intToNat_natToInt]
    have hp := pairToNat_natToPair n
    rw [h] at hp
    exact hp

/-! ## Section 3: Recognisable Subshifts and Proposition 3 (Konig Compactness) -/

/-- A two-dimensional recognising automaton with directions `{right, up}` (Definition 2). -/
structure RecAutomaton2D (Sigma : Type) where
  -- Number of states.
  numStates : Nat
  -- Symbol label of each state.
  label : Fin numStates -> Sigma
  -- Allowed horizontal transitions `(v, v', right)`.
  edgeRight : Fin numStates -> Fin numStates -> Bool
  -- Allowed vertical transitions `(v, v', up)`.
  edgeUp : Fin numStates -> Fin numStates -> Bool

/-- A global recognising run of `A` on a two-dimensional configuration `x`. -/
def IsRecRun {Sigma : Type} (A : RecAutomaton2D Sigma) (x : Config2D Sigma)
    (r : Pos -> Fin A.numStates) : Prop :=
  (forall p, A.label (r p) = x p) /\
  (forall p, A.edgeRight (r p) (r (posAdd p (1, 0))) = true) /\
  (forall p, A.edgeUp (r p) (r (posAdd p (0, 1))) = true)

/-- The recognised subshift `R_inf(A)` (Definition 2). -/
def RecSubshift {Sigma : Type} (A : RecAutomaton2D Sigma) (x : Config2D Sigma) : Prop :=
  exists r, IsRecRun A x r

/-- A recognising run of `A` on a finite pattern `pat`. -/
def IsFiniteRecRun {Sigma : Type} (A : RecAutomaton2D Sigma) (pat : Pattern2D Sigma)
    (r : Pos -> Fin A.numStates) : Prop :=
  (forall p, Membership.mem pat.supp p -> A.label (r p) = pat.val p) /\
  (forall p, Membership.mem pat.supp p -> Membership.mem pat.supp (posAdd p (1, 0)) ->
    A.edgeRight (r p) (r (posAdd p (1, 0))) = true) /\
  (forall p, Membership.mem pat.supp p -> Membership.mem pat.supp (posAdd p (0, 1)) ->
    A.edgeUp (r p) (r (posAdd p (0, 1))) = true)

/-- The recognised finite-pattern language `R_f(A)` (Definition 2). -/
def RecLang {Sigma : Type} (A : RecAutomaton2D Sigma) (pat : Pattern2D Sigma) : Prop :=
  exists r, IsFiniteRecRun A pat r

/-- Locally valid prefix assignment on the first `n` enumerated lattice positions. -/
private def PrefixValid {Sigma : Type} (A : RecAutomaton2D Sigma) (x : Config2D Sigma)
    (n : Nat) (f : Fin n -> Fin A.numStates) : Prop :=
  (forall i : Fin n, A.label (f i) = x (enumPos i.1)) /\
  (forall i j : Fin n, enumPos j.1 = posAdd (enumPos i.1) (1, 0) ->
    A.edgeRight (f i) (f j) = true) /\
  (forall i j : Fin n, enumPos j.1 = posAdd (enumPos i.1) (0, 1) ->
    A.edgeUp (f i) (f j) = true)

/-- A prefix assignment `f : Fin n -> Fin A.numStates` extends to arbitrarily long valid prefixes. -/
private def Extensible {Sigma : Type} (A : RecAutomaton2D Sigma) (x : Config2D Sigma)
    (n : Nat) (f : Fin n -> Fin A.numStates) : Prop :=
  forall (N : Nat) (hN : n <= N),
    exists g : Fin N -> Fin A.numStates,
      PrefixValid A x N g /\ (forall i : Fin n, g (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hN)) = f i)

/-- Append one state `v` to a prefix assignment `f : Fin n -> Fin m`. -/
private def snocFin {m n : Nat} (f : Fin n -> Fin m) (v : Fin m) : Fin (n + 1) -> Fin m :=
  fun i => if h : i.1 < n then f (Fin.mk i.1 h) else v

/-- Maximum of a bounded family of natural numbers `b : Fin k -> Nat`. -/
def finMax : forall (k : Nat), (Fin k -> Nat) -> Nat
  | 0, _ => 0
  | k + 1, b => max (b (Fin.mk k (Nat.lt_succ_self k)))
      (finMax k (fun i => b (Fin.mk i.1 (by omega))))

/-- Every value `b i` is at most `finMax k b`. -/
theorem le_finMax : forall (k : Nat) (b : Fin k -> Nat) (i : Fin k),
    b i <= finMax k b
  | 0, _, i => Fin.elim0 i
  | k + 1, b, i => by
    dsimp only [finMax]
    by_cases h : i.1 = k
    . have heq : i = Fin.mk k (Nat.lt_succ_self k) := Fin.ext h
      rw [heq]; exact Nat.le_max_left _ _
    . have hlt : i.1 < k := by omega
      exact Nat.le_trans (le_finMax k (fun j => b (Fin.mk j.1 (by omega))) (Fin.mk i.1 hlt))
        (Nat.le_max_right _ _)

/-- Konig finite-branching extension step for `Extensible`. -/
private theorem extensible_step {Sigma : Type} (A : RecAutomaton2D Sigma) (x : Config2D Sigma)
    (n : Nat) (f : Fin n -> Fin A.numStates) (hf : Extensible A x n f) :
    exists v : Fin A.numStates, Extensible A x (n + 1) (snocFin f v) := by
  apply Classical.byContradiction
  intro hno
  have hall : forall v : Fin A.numStates,
      exists B : Nat, exists hB : n + 1 <= B,
        Not (exists g : Fin B -> Fin A.numStates,
          PrefixValid A x B g /\
          (forall i : Fin (n + 1), g (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hB)) = snocFin f v i)) := by
    intro v
    have hnv : Not (Extensible A x (n + 1) (snocFin f v)) := fun hex => hno (Exists.intro v hex)
    apply Classical.byContradiction
    intro hnotB
    apply hnv
    intro B hle
    apply Classical.byContradiction
    intro hnotg
    exact hnotB (Exists.intro B (Exists.intro hle hnotg))
  let boundOf : Fin A.numStates -> Nat := fun v => Classical.choose (hall v)
  let M : Nat := max (n + 1) (finMax A.numStates boundOf)
  have hMn : n <= M := by omega
  cases hf M hMn with
  | intro g hg =>
    have hnM : n < M := by omega
    let v0 : Fin A.numStates := g (Fin.mk n hnM)
    cases Classical.choose_spec (hall v0) with
    | intro hB_ge hnotg =>
      have hB_le_M : boundOf v0 <= M :=
        Nat.le_trans (le_finMax A.numStates boundOf v0) (Nat.le_max_right _ _)
      apply hnotg
      let g' : Fin (boundOf v0) -> Fin A.numStates :=
        fun i => g (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hB_le_M))
      refine Exists.intro g' (And.intro ?_ ?_)
      . refine And.intro (fun i => hg.1.1 (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hB_le_M))) (And.intro ?_ ?_)
        . intro i j hij
          exact hg.1.2.1 (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hB_le_M))
            (Fin.mk j.1 (Nat.lt_of_lt_of_le j.2 hB_le_M)) hij
        . intro i j hij
          exact hg.1.2.2 (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hB_le_M))
            (Fin.mk j.1 (Nat.lt_of_lt_of_le j.2 hB_le_M)) hij
      . intro i
        dsimp only [g', snocFin]
        by_cases hilt : i.1 < n
        . simp only [hilt, dite_true]
          exact hg.2 (Fin.mk i.1 hilt)
        . simp only [hilt, dite_false]
          have hi := i.2
          have hieq : i.1 = n := by omega
          have hfin : (Fin.mk i.1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 hB_ge) hB_le_M) : Fin M) =
              Fin.mk n hnM := Fin.ext hieq
          rw [hfin]

/-- Pure-core Konig compactness: if every finite pattern of `x` is in `RecLang A`,
then `x` admits a global recognising run in `RecSubshift A`. -/
theorem recSubshift_of_forb_recLang {Sigma : Type} (A : RecAutomaton2D Sigma)
    (x : Config2D Sigma) (hforb : ForbSubshift2D (fun pat => Not (RecLang A pat)) x) :
    RecSubshift A x := by
  have h0 : Extensible A x 0 Fin.elim0 := by
    intro N _
    let pat : Pattern2D Sigma := { supp := (List.range N).map enumPos, val := x }
    have hrec : RecLang A pat := by
      apply Classical.byContradiction
      intro hnot
      apply hforb pat hnot
      refine Exists.intro (0, 0) (fun p _ => by rw [zero_posAdd])
    cases hrec with
    | intro r hr =>
      let g : Fin N -> Fin A.numStates := fun i => r (enumPos i.1)
      have hmem : forall i : Fin N, Membership.mem pat.supp (enumPos i.1) := fun i =>
        List.mem_map.mpr (Exists.intro i.1 (And.intro (List.mem_range.mpr i.2) rfl))
      refine Exists.intro g (And.intro ?_ (fun i => Fin.elim0 i))
      refine And.intro (fun i => hr.1 (enumPos i.1) (hmem i)) (And.intro ?_ ?_)
      . intro i j hij
        dsimp only [g]; rw [hij]
        exact hr.2.1 (enumPos i.1) (hmem i) (by rw [Eq.symm hij]; exact hmem j)
      . intro i j hij
        dsimp only [g]; rw [hij]
        exact hr.2.2 (enumPos i.1) (hmem i) (by rw [Eq.symm hij]; exact hmem j)
  let chain : (n : Nat) -> Subtype (Extensible A x n) := fun n =>
    Nat.rec (Subtype.mk Fin.elim0 h0)
      (fun k prev =>
        let hex := extensible_step A x k prev.1 prev.2
        Subtype.mk (snocFin prev.1 (Classical.choose hex)) (Classical.choose_spec hex))
      n
  have hchain_ext : forall (m n : Nat) (hmn : m <= n) (i : Fin m),
      (chain n).1 (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hmn)) = (chain m).1 i := by
    intro m n
    induction n with
    | zero =>
      intro hmn i
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm0
      exact Fin.elim0 i
    | succ n ih =>
      intro hmn i
      by_cases hle : m <= n
      . have hstep : (chain (n + 1)).1 (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hmn)) =
            (chain n).1 (Fin.mk i.1 (Nat.lt_of_lt_of_le i.2 hle)) := by
          dsimp only [chain, snocFin]
          have hilt : i.1 < n := Nat.lt_of_lt_of_le i.2 hle
          simp only [hilt, dite_true]
        rw [hstep, ih hle i]
      . have hmeq : m = n + 1 := by omega
        subst hmeq
        exact congrArg (chain (n + 1)).1 (Fin.ext rfl)
  have hchain_valid : forall n : Nat, PrefixValid A x n (chain n).1 := by
    intro n
    cases (chain n).2 n (Nat.le_refl n) with
    | intro g hg =>
      have hgeq : g = (chain n).1 := funext (fun i => hg.2 i)
      rw [hgeq] at hg; exact hg.1
  let r : Pos -> Fin A.numStates :=
    fun p => (chain (posIdx p + 1)).1 (Fin.mk (posIdx p) (Nat.lt_succ_self _))
  refine Exists.intro r (And.intro ?_ (And.intro ?_ ?_))
  . intro p
    have hv := (hchain_valid (posIdx p + 1)).1 (Fin.mk (posIdx p) (Nat.lt_succ_self _))
    rw [enumPos_posIdx] at hv; exact hv
  . intro p
    let q := posAdd p (1, 0)
    let N := max (posIdx p) (posIdx q) + 1
    have hpN : posIdx p + 1 <= N := by omega
    have hqN : posIdx q + 1 <= N := by omega
    have hrp : r p = (chain N).1 (Fin.mk (posIdx p) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hpN)) :=
      Eq.symm (hchain_ext (posIdx p + 1) N hpN (Fin.mk (posIdx p) (Nat.lt_succ_self _)))
    have hrq : r q = (chain N).1 (Fin.mk (posIdx q) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hqN)) :=
      Eq.symm (hchain_ext (posIdx q + 1) N hqN (Fin.mk (posIdx q) (Nat.lt_succ_self _)))
    rw [hrp, hrq]
    apply (hchain_valid N).2.1
    rw [enumPos_posIdx, enumPos_posIdx]
  . intro p
    let q := posAdd p (0, 1)
    let N := max (posIdx p) (posIdx q) + 1
    have hpN : posIdx p + 1 <= N := by omega
    have hqN : posIdx q + 1 <= N := by omega
    have hrp : r p = (chain N).1 (Fin.mk (posIdx p) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hpN)) :=
      Eq.symm (hchain_ext (posIdx p + 1) N hpN (Fin.mk (posIdx p) (Nat.lt_succ_self _)))
    have hrq : r q = (chain N).1 (Fin.mk (posIdx q) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hqN)) :=
      Eq.symm (hchain_ext (posIdx q + 1) N hqN (Fin.mk (posIdx q) (Nat.lt_succ_self _)))
    rw [hrp, hrq]
    apply (hchain_valid N).2.2
    rw [enumPos_posIdx, enumPos_posIdx]

/-- Proposition 3 (Hellouin de Menibus and Perrotin, STACS 2025): for any subshift `X`,
being sofic (`IsSofic2D`), being `R_inf(A)` for some recognising automaton `A`, and being
defined by forbidden patterns `R_f(A)^c` for some recognising automaton `A` are equivalent. -/
theorem prop3_sofic_equiv {Sigma : Type} (X : Config2D Sigma -> Prop) :
    (IsSofic2D X <-> exists A : RecAutomaton2D Sigma, forall x, X x <-> RecSubshift A x) /\
    (forall A : RecAutomaton2D Sigma, forall x,
      RecSubshift A x <-> ForbSubshift2D (fun pat => Not (RecLang A pat)) x) := by
  constructor
  . constructor
    . intro hsof
      cases hsof with | intro m hm => cases hm with | intro hOk hh =>
      cases hh with | intro vOk hv => cases hv with | intro pi hiff =>
      let A : RecAutomaton2D Sigma :=
        { numStates := m, label := pi, edgeRight := hOk, edgeUp := vOk }
      refine Exists.intro A (fun x => by
        rw [hiff x]
        exact Iff.intro
          (fun hy => by cases hy with | intro y hy =>
            exact Exists.intro y (And.intro hy.2 (And.intro (fun p => (hy.1 p).1) (fun p => (hy.1 p).2))))
          (fun hr => by cases hr with | intro r hr =>
            exact Exists.intro r (And.intro (fun p => And.intro (hr.2.1 p) (hr.2.2 p)) hr.1)))
    . intro hA
      cases hA with | intro A hiff =>
      refine Exists.intro A.numStates (Exists.intro A.edgeRight
        (Exists.intro A.edgeUp (Exists.intro A.label (fun x => by
          rw [hiff x]
          exact Iff.intro
            (fun hr => by cases hr with | intro r hr =>
              exact Exists.intro r (And.intro (fun p => And.intro (hr.2.1 p) (hr.2.2 p)) hr.1))
            (fun hy => by cases hy with | intro y hy =>
              exact Exists.intro y (And.intro hy.2 (And.intro (fun p => (hy.1 p).1) (fun p => (hy.1 p).2))))))))
  . intro A x
    constructor
    . intro hr pat hnot happ
      cases hr with | intro r hr => cases happ with | intro off hoff =>
      apply hnot
      refine Exists.intro (fun p => r (posAdd off p)) (And.intro ?_ (And.intro ?_ ?_))
      . intro p hp; dsimp only; rw [hr.1 (posAdd off p), hoff p hp]
      . intro p _ _; dsimp only
        have hpos : posAdd off (posAdd p (1, 0)) = posAdd (posAdd off p) (1, 0) :=
          Eq.symm (posAdd_assoc off p (1, 0))
        rw [hpos]; exact hr.2.1 (posAdd off p)
      . intro p _ _; dsimp only
        have hpos : posAdd off (posAdd p (0, 1)) = posAdd (posAdd off p) (0, 1) :=
          Eq.symm (posAdd_assoc off p (0, 1))
        rw [hpos]; exact hr.2.2 (posAdd off p)
    . exact recSubshift_of_forb_recLang A x

/-! ## Section 4: Alternating Plane-Walking Automata and Coinductive Acceptance -/

/-- State quantifier of an alternating plane-walking automaton (Definition 1). -/
inductive Quant where
  -- Existential branching state.
  | ex
  -- Universal branching state.
  | fa
  deriving DecidableEq, Repr

/-- An alternating plane-walking automaton over alphabet `Sigma` with directions `Dir5`
(Definitions 1 and 4). The bijection `D : I -> Sigma` is witnessed by `init` and `init_label`. -/
structure AltPWA (Sigma : Type) where
  -- Number of finite states.
  numStates : Nat
  -- Symbol associated with each state (`D : V -> Sigma`).
  label : Fin numStates -> Sigma
  -- Quantifier associated with each state (`Q : V -> {ex, fa}`).
  quant : Fin numStates -> Quant
  -- Unique initial state `i_a` associated with each symbol `a : Sigma`.
  init : Sigma -> Fin numStates
  -- Label consistency `D(i_a) = a` ensuring `D` is bijective on `I = range init`.
  init_label : forall a, label (init a) = a
  -- Transition relation `E` restricted to five-way directions `Dir5`.
  edge : Fin numStates -> Fin numStates -> Dir5 -> Bool

/-- Build an `AltPWA` from an arbitrary finite state type equipped with a `FinBij`. -/
def AltPWA.ofFinBij {Sigma V : Type} (e : FinBij V)
    (label : V -> Sigma) (quant : V -> Quant)
    (init : Sigma -> V) (init_label : forall a, label (init a) = a)
    (edge : V -> V -> Dir5 -> Bool) : AltPWA Sigma where
  numStates := e.card
  label := fun i => label (e.ofFin i)
  quant := fun i => quant (e.ofFin i)
  init := fun a => e.toFin (init a)
  init_label := fun a => by simp only [e.left_inv, init_label]
  edge := fun i j d => edge (e.ofFin i) (e.ofFin j) d

/-- Coinductive invariant condition for accepting states of an alternating PWA (Definition 4). -/
def StepClosed {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma)
    (S : Pos -> Fin A.numStates -> Prop) : Prop :=
  forall p v, S p v ->
    A.label v = x p /\
    match A.quant v with
    | Quant.ex =>
        exists v' d, A.edge v v' d = true /\ S (posAdd p d.vec) v'
    | Quant.fa =>
        (exists v' d, A.edge v v' d = true /\ A.label v' = x (posAdd p d.vec)) /\
        (forall v' d, A.edge v v' d = true -> A.label v' = x (posAdd p d.vec) ->
          S (posAdd p d.vec) v')

/-- Greatest-fixed-point acceptance from `(p, v)` on configuration `x` (Definition 4). -/
def AcceptFrom {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma)
    (p : Pos) (v : Fin A.numStates) : Prop :=
  exists S : Pos -> Fin A.numStates -> Prop, StepClosed A x S /\ S p v

/-- Subshift acceptance `x in L_inf(A)`: every position accepts from its initial state. -/
def Accepts {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma) : Prop :=
  forall p, AcceptFrom A x p (A.init (x p))

/-- Coinduction principle for `AcceptFrom`. -/
theorem acceptFrom_coind {Sigma : Type} {A : AltPWA Sigma} {x : Config2D Sigma}
    (S : Pos -> Fin A.numStates -> Prop) (hS : StepClosed A x S)
    {p : Pos} {v : Fin A.numStates} (hpv : S p v) : AcceptFrom A x p v :=
  Exists.intro S (And.intro hS hpv)

/-- `AcceptFrom A x` is itself `StepClosed`. -/
theorem stepClosed_acceptFrom {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma) :
    StepClosed A x (AcceptFrom A x) := by
  intro p v hacc
  cases hacc with
  | intro S hS =>
    have hstep := hS.1 p v hS.2
    refine And.intro hstep.1 ?_
    cases hq : A.quant v
    . have hex := hstep.2; rw [hq] at hex
      cases hex with | intro v' hv' => cases hv' with | intro d hd =>
      exact Exists.intro v' (Exists.intro d
        (And.intro hd.1 (Exists.intro S (And.intro hS.1 hd.2))))
    . have hfa := hstep.2; rw [hq] at hfa
      exact And.intro hfa.1 (fun v' d hedge hlab =>
        Exists.intro S (And.intro hS.1 (hfa.2 v' d hedge hlab)))

/-- Exact fixed-point unfolding of `AcceptFrom` (Definition 4). -/
theorem acceptFrom_iff {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma)
    (p : Pos) (v : Fin A.numStates) :
    AcceptFrom A x p v <->
      A.label v = x p /\
      match A.quant v with
      | Quant.ex =>
          exists v' d, A.edge v v' d = true /\ AcceptFrom A x (posAdd p d.vec) v'
      | Quant.fa =>
          (exists v' d, A.edge v v' d = true /\ A.label v' = x (posAdd p d.vec)) /\
          (forall v' d, A.edge v v' d = true -> A.label v' = x (posAdd p d.vec) ->
            AcceptFrom A x (posAdd p d.vec) v') := by
  constructor
  . exact stepClosed_acceptFrom A x p v
  . intro hrhs
    let S : Pos -> Fin A.numStates -> Prop :=
      fun q u => AcceptFrom A x q u \/ (q = p /\ u = v)
    apply acceptFrom_coind S _ (Or.inr (And.intro rfl rfl))
    intro q u hqu
    cases hqu with
    | inl hacc =>
      have hst := stepClosed_acceptFrom A x q u hacc
      refine And.intro hst.1 ?_
      cases hq : A.quant u
      . have hex := hst.2; rw [hq] at hex
        cases hex with | intro v' hv' => cases hv' with | intro d hd =>
        exact Exists.intro v' (Exists.intro d (And.intro hd.1 (Or.inl hd.2)))
      . have hfa := hst.2; rw [hq] at hfa
        exact And.intro hfa.1 (fun v' d hedge hlab => Or.inl (hfa.2 v' d hedge hlab))
    | inr heq =>
      cases heq with
      | intro hqp huv =>
        subst hqp; subst huv
        refine And.intro hrhs.1 ?_
        cases hq : A.quant u
        . have hex := hrhs.2; rw [hq] at hex
          cases hex with | intro v' hv' => cases hv' with | intro d hd =>
          exact Exists.intro v' (Exists.intro d (And.intro hd.1 (Or.inl hd.2)))
        . have hfa := hrhs.2; rw [hq] at hfa
          exact And.intro hfa.1 (fun v' d hedge hlab => Or.inl (hfa.2 v' d hedge hlab))

/-- Translation invariance of `AcceptFrom` under lattice shifts. -/
theorem acceptFrom_shift2D {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma)
    (off p : Pos) (v : Fin A.numStates) :
    AcceptFrom A (shift2D off x) p v <-> AcceptFrom A x (posAdd off p) v := by
  constructor
  . intro hacc
    cases hacc with
    | intro S hS =>
      let S' : Pos -> Fin A.numStates -> Prop := fun q u => S (posSub q off) u
      have hsub : posSub (posAdd off p) off = p := by
        cases off; cases p; simp only [posSub, posAdd, Prod.mk.injEq]; omega
      apply acceptFrom_coind S' _ (by dsimp only [S']; rw [hsub]; exact hS.2)
      intro q u hqu
      have hst := hS.1 (posSub q off) u hqu
      have hadd : posAdd off (posSub q off) = q := by
        cases off; cases q; simp only [posAdd, posSub, Prod.mk.injEq]; omega
      have hlab : A.label u = x q := by
        have h1 := hst.1; dsimp only [shift2D] at h1; rw [hadd] at h1; exact h1
      refine And.intro hlab ?_
      cases hq : A.quant u
      . have hex := hst.2; rw [hq] at hex
        cases hex with | intro v' hv' => cases hv' with | intro d hd =>
        have hpos : posSub (posAdd q d.vec) off = posAdd (posSub q off) d.vec := by
          cases off; cases q; cases d <;> simp only [posSub, posAdd, Dir5.vec, Prod.mk.injEq] <;> omega
        refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
        dsimp only [S']; rw [hpos]; exact hd.2
      . have hfa := hst.2; rw [hq] at hfa
        have hshift_pos : forall d : Dir5,
            posAdd off (posAdd (posSub q off) d.vec) = posAdd q d.vec := fun d => by
          rw [Eq.symm (posAdd_assoc off (posSub q off) d.vec), hadd]
        refine And.intro ?_ ?_
        . cases hfa.1 with | intro v' hv' => cases hv' with | intro d hd =>
          have hl := hd.2; dsimp only [shift2D] at hl; rw [hshift_pos d] at hl
          exact Exists.intro v' (Exists.intro d (And.intro hd.1 hl))
        . intro v' d hedge hl
          have hl' : A.label v' = shift2D off x (posAdd (posSub q off) d.vec) := by
            dsimp only [shift2D]; rw [hshift_pos d]; exact hl
          have hpos : posSub (posAdd q d.vec) off = posAdd (posSub q off) d.vec := by
            cases off; cases q; cases d <;>
              simp only [posSub, posAdd, Dir5.vec, Prod.mk.injEq] <;> omega
          dsimp only [S']; rw [hpos]; exact hfa.2 v' d hedge hl'
  . intro hacc
    cases hacc with
    | intro S hS =>
      let S' : Pos -> Fin A.numStates -> Prop := fun q u => S (posAdd off q) u
      apply acceptFrom_coind S' _ hS.2
      intro q u hqu
      have hst := hS.1 (posAdd off q) u hqu
      refine And.intro hst.1 ?_
      cases hq : A.quant u
      . have hex := hst.2; rw [hq] at hex
        cases hex with | intro v' hv' => cases hv' with | intro d hd =>
        have hpos : posAdd off (posAdd q d.vec) = posAdd (posAdd off q) d.vec :=
          Eq.symm (posAdd_assoc off q d.vec)
        refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
        dsimp only [S']; rw [hpos]; exact hd.2
      . have hfa := hst.2; rw [hq] at hfa
        refine And.intro ?_ ?_
        . cases hfa.1 with | intro v' hv' => cases hv' with | intro d hd =>
          have hpos : posAdd off (posAdd q d.vec) = posAdd (posAdd off q) d.vec :=
            Eq.symm (posAdd_assoc off q d.vec)
          refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
          dsimp only [shift2D]; rw [hpos]; exact hd.2
        . intro v' d hedge hl
          have hpos : posAdd off (posAdd q d.vec) = posAdd (posAdd off q) d.vec :=
            Eq.symm (posAdd_assoc off q d.vec)
          have hl' : A.label v' = x (posAdd (posAdd off q) d.vec) := by
            dsimp only [shift2D] at hl; rw [Eq.symm hpos]; exact hl
          dsimp only [S']; rw [hpos]; exact hfa.2 v' d hedge hl'

/-- `Accepts A` is invariant under arbitrary lattice shifts. -/
theorem accepts_shift2D {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma) (off : Pos) :
    Accepts A (shift2D off x) <-> Accepts A x := by
  constructor
  . intro h p
    have hp := (acceptFrom_shift2D A x off (posSub p off) (A.init (x p))).mp
    have hadd : posAdd off (posSub p off) = p := by
      cases off; cases p; simp only [posAdd, posSub, Prod.mk.injEq]; omega
    rw [hadd] at hp; apply hp
    have h0 := h (posSub p off); dsimp only [shift2D] at h0; rw [hadd] at h0; exact h0
  . intro h p; rw [acceptFrom_shift2D]; exact h (posAdd off p)

/-- An infinite valid branch of `A` on `x` starting at `(p, v)`. -/
def IsInfiniteBranch {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma)
    (p : Pos) (v : Fin A.numStates) (seq : Nat -> Prod Pos (Fin A.numStates)) : Prop :=
  seq 0 = (p, v) /\
  (forall t, A.label (seq t).2 = x (seq t).1) /\
  (forall t, exists d : Dir5,
    A.edge (seq t).2 (seq (t + 1)).2 d = true /\
    (seq (t + 1)).1 = posAdd (seq t).1 d.vec)

/-- Existential (`Sigma_1`) acceptance coincides with existence of an infinite valid branch. -/
theorem acceptFrom_iff_exists_branch {Sigma : Type} (A : AltPWA Sigma)
    (hEx : forall v, A.quant v = Quant.ex) (x : Config2D Sigma)
    (p : Pos) (v : Fin A.numStates) :
    AcceptFrom A x p v <-> exists seq, IsInfiniteBranch A x p v seq := by
  constructor
  . intro hacc
    have hstep : forall st : Subtype (fun pv : Prod Pos (Fin A.numStates) =>
        AcceptFrom A x pv.1 pv.2),
        exists st' : Subtype (fun pv : Prod Pos (Fin A.numStates) =>
          AcceptFrom A x pv.1 pv.2),
          exists d : Dir5, A.edge st.1.2 st'.1.2 d = true /\ st'.1.1 = posAdd st.1.1 d.vec := by
      intro st
      have hst := (acceptFrom_iff A x st.1.1 st.1.2).mp st.2
      have hex := hst.2; rw [hEx st.1.2] at hex
      cases hex with | intro v' hv' => cases hv' with | intro d hd =>
      exact Exists.intro (Subtype.mk (posAdd st.1.1 d.vec, v') hd.2)
        (Exists.intro d (And.intro hd.1 rfl))
    let run : Nat -> Subtype (fun pv : Prod Pos (Fin A.numStates) =>
        AcceptFrom A x pv.1 pv.2) := fun t =>
      Nat.rec (Subtype.mk (p, v) hacc) (fun _ cur => Classical.choose (hstep cur)) t
    refine Exists.intro (fun t => (run t).1) (And.intro rfl (And.intro ?_ ?_))
    . intro t; exact ((acceptFrom_iff A x (run t).1.1 (run t).1.2).mp (run t).2).1
    . intro t; exact Classical.choose_spec (hstep (run t))
  . intro hex
    cases hex with | intro seq hseq =>
    let S : Pos -> Fin A.numStates -> Prop := fun q u => exists t, seq t = (q, u)
    apply acceptFrom_coind S _ (Exists.intro 0 hseq.1)
    intro q u hqu
    cases hqu with | intro t ht =>
    have hl : A.label u = x q := by have h1 := hseq.2.1 t; rw [ht] at h1; exact h1
    refine And.intro hl ?_; rw [hEx u]
    cases hseq.2.2 t with | intro d hd =>
    have he := hd.1; have hp := hd.2; rw [ht] at he hp
    refine Exists.intro (seq (t + 1)).2 (Exists.intro d (And.intro he ?_))
    exact Exists.intro (t + 1) (Prod.ext hp rfl)

/-- A finite valid walk in `A` on `x` from `(p, v)` to `(q, u)`. -/
inductive FiniteWalk {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma) :
    Pos -> Fin A.numStates -> Pos -> Fin A.numStates -> List (Prod Pos (Fin A.numStates)) ->
    Prop where
  -- Zero-step walk staying at `(p, v)` when `A.label v = x p`.
  | nil (p : Pos) (v : Fin A.numStates) (hl : A.label v = x p) :
      FiniteWalk A x p v p v [(p, v)]
  -- One-step extension along a matching transition `(v, v', d)`.
  | cons (p : Pos) (v v' : Fin A.numStates) (d : Dir5) (q : Pos) (u : Fin A.numStates)
      (w : List (Prod Pos (Fin A.numStates)))
      (hl : A.label v = x p) (hedge : A.edge v v' d = true)
      (hrest : FiniteWalk A x (posAdd p d.vec) v' q u w) :
      FiniteWalk A x p v q u ((p, v) :: w)

/-- A position-state pair `(q, u)` is a dead end on `x` if no transition matches `x`. -/
def IsDeadEnd {Sigma : Type} (A : AltPWA Sigma) (x : Config2D Sigma)
    (q : Pos) (u : Fin A.numStates) : Prop :=
  Not (exists u' d, A.edge u u' d = true /\ A.label u' = x (posAdd q d.vec))

/-- Universal (`Pi_1`) acceptance coincides with `A.label v = x p` and having no finite
valid walk from `(p, v)` ending in a dead end. -/
theorem acceptFrom_iff_no_rejecting_walk {Sigma : Type} (A : AltPWA Sigma)
    (hFa : forall v, A.quant v = Quant.fa) (x : Config2D Sigma)
    (p : Pos) (v : Fin A.numStates) :
    AcceptFrom A x p v <->
      A.label v = x p /\
      Not (exists q u w, FiniteWalk A x p v q u w /\ IsDeadEnd A x q u) := by
  constructor
  . intro hacc
    have hlab := ((acceptFrom_iff A x p v).mp hacc).1
    refine And.intro hlab ?_
    intro hrej
    cases hrej with | intro q hq => cases hq with | intro u hu => cases hu with | intro w hw =>
    have hacc_end : forall p1 v1 q1 u1 w1,
        FiniteWalk A x p1 v1 q1 u1 w1 -> AcceptFrom A x p1 v1 -> AcceptFrom A x q1 u1 := by
      intro p1 v1 q1 u1 w1 hwalk
      induction hwalk with
      | nil _ _ _ => intro ha; exact ha
      | cons p1 v1 v' d q1 u1 w1 _ hedge hrest ih =>
        intro ha
        have hst := (acceptFrom_iff A x p1 v1).mp ha
        have hfa := hst.2; rw [hFa v1] at hfa
        have hv'lab : A.label v' = x (posAdd p1 d.vec) := by
          cases hrest with | nil _ _ hl' => exact hl' | cons _ _ _ _ _ _ _ hl' _ _ => exact hl'
        exact ih (hfa.2 v' d hedge hv'lab)
    have hend := hacc_end p v q u w hw.1 hacc
    have hst := (acceptFrom_iff A x q u).mp hend
    have hfa := hst.2; rw [hFa u] at hfa
    exact hw.2 hfa.1
  . intro h
    let S : Pos -> Fin A.numStates -> Prop :=
      fun p1 v1 => A.label v1 = x p1 /\
        Not (exists q u w, FiniteWalk A x p1 v1 q u w /\ IsDeadEnd A x q u)
    apply acceptFrom_coind S _ h
    intro p1 v1 hp1
    refine And.intro hp1.1 ?_; rw [hFa v1]
    refine And.intro ?_ ?_
    . apply Classical.byContradiction; intro hdead
      exact hp1.2 (Exists.intro p1 (Exists.intro v1
        (Exists.intro [(p1, v1)] (And.intro (FiniteWalk.nil p1 v1 hp1.1) hdead))))
    . intro v' d hedge hv'lab
      refine And.intro hv'lab ?_
      intro hrej
      cases hrej with | intro q hq => cases hq with | intro u hu => cases hu with | intro w hw =>
      exact hp1.2 (Exists.intro q (Exists.intro u
        (Exists.intro ((p1, v1) :: w)
          (And.intro (FiniteWalk.cons p1 v1 v' d q u w hp1.1 hedge hw.1) hw.2))))

/-! ## Section 5: Alternation Hierarchy (Definitions 11, 12, and 13) -/

/-- A plane-walking automaton is deterministic (`Delta_1`) if every state has at most one
outgoing direction and distinct target labels along that direction (Section 3.1). -/
def IsDetPWA {Sigma : Type} (A : AltPWA Sigma) : Prop :=
  forall v v1 v2 d1 d2, A.edge v v1 d1 = true -> A.edge v v2 d2 = true ->
    d1 = d2 /\ (A.label v1 = A.label v2 -> v1 = v2)

/-- Computable determinism checker for finite-alphabet PWAs. -/
def isDetPWABool {Sigma : Type} [DecidableEq Sigma] (A : AltPWA Sigma) : Bool :=
  (List.finRange A.numStates).all fun v =>
    (List.finRange A.numStates).all fun v1 =>
      (List.finRange A.numStates).all fun v2 =>
        Dir5.all.all fun d1 =>
          Dir5.all.all fun d2 =>
            !(A.edge v v1 d1 && A.edge v v2 d2) ||
            ((d1 == d2) && (!(A.label v1 == A.label v2) || (v1 == v2)))

/-- Soundness of `isDetPWABool`: returning `true` certifies `IsDetPWA A`. -/
theorem isDetPWA_of_bool {Sigma : Type} [DecidableEq Sigma] (A : AltPWA Sigma)
    (hb : isDetPWABool A = true) : IsDetPWA A := by
  intro v v1 v2 d1 d2 he1 he2
  unfold isDetPWABool at hb
  simp only [List.all_eq_true] at hb
  have h := hb v (List.mem_finRange v) v1 (List.mem_finRange v1) v2 (List.mem_finRange v2)
    d1 (Dir5.mem_all d1) d2 (Dir5.mem_all d2)
  rw [he1, he2] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
  refine And.intro h.1 ?_
  intro hl
  cases h.2 with
  | inl hne => exact False.elim (hne hl)
  | inr heq => exact heq

/-- Existential (`Sigma_1`) PWA predicate: every state carries quantifier `Quant.ex`. -/
def IsSigma1PWA {Sigma : Type} (A : AltPWA Sigma) : Prop :=
  forall v, A.quant v = Quant.ex

/-- Universal (`Pi_1`) PWA predicate: every state carries quantifier `Quant.fa`. -/
def IsPi1PWA {Sigma : Type} (A : AltPWA Sigma) : Prop :=
  forall v, A.quant v = Quant.fa

/-- Relabel all quantifiers of `A` to a constant quantifier `q`. -/
def AltPWA.withQuant {Sigma : Type} (A : AltPWA Sigma) (q : Quant) : AltPWA Sigma where
  numStates := A.numStates
  label := A.label
  quant := fun _ => q
  init := A.init
  init_label := A.init_label
  edge := A.edge

/-- On a deterministic PWA, changing the quantifier map leaves `AcceptFrom` unchanged. -/
theorem isDetPWA_acceptFrom_withQuant {Sigma : Type} (A : AltPWA Sigma) (hdet : IsDetPWA A)
    (q : Quant) (x : Config2D Sigma) (p : Pos) (v : Fin A.numStates) :
    AcceptFrom (A.withQuant q) x p v <-> AcceptFrom A x p v := by
  constructor
  . intro ha
    cases ha with
    | intro S hS =>
      apply @acceptFrom_coind Sigma A x S _ p v hS.2
      intro p1 v1 h1
      have hst := hS.1 p1 v1 h1
      refine And.intro hst.1 ?_
      have hex_next : exists v' d, A.edge v1 v' d = true /\ S (posAdd p1 d.vec) v' := by
        cases hq : q
        . have h2 := hst.2; simp only [AltPWA.withQuant, hq] at h2; exact h2
        . have h2 := hst.2; simp only [AltPWA.withQuant, hq] at h2
          cases h2.1 with | intro v' hv' => cases hv' with | intro d hd =>
          exact Exists.intro v' (Exists.intro d (And.intro hd.1 (h2.2 v' d hd.1 hd.2)))
      cases hqv : A.quant v1
      . exact hex_next
      . cases hex_next with | intro v' hv' => cases hv' with | intro d hd =>
        have hl' : A.label v' = x (posAdd p1 d.vec) := (hS.1 (posAdd p1 d.vec) v' hd.2).1
        refine And.intro (Exists.intro v' (Exists.intro d (And.intro hd.1 hl'))) ?_
        intro v2 d2 he2 hl2
        have huniq := hdet v1 v' v2 d d2 hd.1 he2
        have hdeq : d = d2 := huniq.1; subst hdeq
        have hv2 : v' = v2 := huniq.2 (Eq.trans hl' (Eq.symm hl2)); subst hv2
        exact hd.2
  . intro ha
    cases ha with
    | intro S hS =>
      apply @acceptFrom_coind Sigma (A.withQuant q) x S _ p v hS.2
      intro p1 v1 h1
      have hst := hS.1 p1 v1 h1
      refine And.intro hst.1 ?_
      have hex_next : exists v' d, A.edge v1 v' d = true /\ S (posAdd p1 d.vec) v' := by
        cases hqv : A.quant v1
        . have h2 := hst.2; rw [hqv] at h2; exact h2
        . have h2 := hst.2; rw [hqv] at h2
          cases h2.1 with | intro v' hv' => cases hv' with | intro d hd =>
          exact Exists.intro v' (Exists.intro d (And.intro hd.1 (h2.2 v' d hd.1 hd.2)))
      dsimp only [AltPWA.withQuant]
      cases hq : q
      . exact hex_next
      . cases hex_next with | intro v' hv' => cases hv' with | intro d hd =>
        have hl' : A.label v' = x (posAdd p1 d.vec) := (hS.1 (posAdd p1 d.vec) v' hd.2).1
        refine And.intro (Exists.intro v' (Exists.intro d (And.intro hd.1 hl'))) ?_
        intro v2 d2 he2 hl2
        have huniq := hdet v1 v' v2 d d2 hd.1 he2
        have hdeq : d = d2 := huniq.1; subst hdeq
        have hv2 : v' = v2 := huniq.2 (Eq.trans hl' (Eq.symm hl2)); subst hv2
        exact hd.2

/-- Decomposition of a state subset `U` in `A` into a first block `S` and remainder `U \ S`
with no edge from `U \ S` into `S` (Definition 11). -/
def IsSubDecomp {Sigma : Type} (A : AltPWA Sigma)
    (U S : Fin A.numStates -> Prop) : Prop :=
  (forall v, S v -> U v) /\
  (forall u v d, U u -> U v -> A.edge u v d = true -> Not (S u) -> Not (S v))

mutual
  /-- Inductive `Sigma_n` decomposition on a state subset `U` (Definition 12). -/
  def IsSigmaNOn {Sigma : Type} (A : AltPWA Sigma) (U : Fin A.numStates -> Prop) : Nat -> Prop
    | 0 => False
    | 1 => forall v, U v -> A.quant v = Quant.ex
    | n + 2 => exists S : Fin A.numStates -> Prop,
        IsSubDecomp A U S /\
        (forall v, S v -> A.quant v = Quant.ex) /\
        IsPiNOn A (fun v => U v /\ Not (S v)) (n + 1)

  /-- Inductive `Pi_n` decomposition on a state subset `U` (Definition 12). -/
  def IsPiNOn {Sigma : Type} (A : AltPWA Sigma) (U : Fin A.numStates -> Prop) : Nat -> Prop
    | 0 => False
    | 1 => forall v, U v -> A.quant v = Quant.fa
    | n + 2 => exists S : Fin A.numStates -> Prop,
        IsSubDecomp A U S /\
        (forall v, S v -> A.quant v = Quant.fa) /\
        IsSigmaNOn A (fun v => U v /\ Not (S v)) (n + 1)
end

/-- `A` is a `Sigma_n`-automaton (Definition 12). -/
def IsSigmaN {Sigma : Type} (A : AltPWA Sigma) (n : Nat) : Prop :=
  IsSigmaNOn A (fun _ => True) n

/-- `A` is a `Pi_n`-automaton (Definition 12). -/
def IsPiN {Sigma : Type} (A : AltPWA Sigma) (n : Nat) : Prop :=
  IsPiNOn A (fun _ => True) n

/-- Count the number of quantifier blocks in a nonempty state path in `A`. -/
def countQuantBlocks {Sigma : Type} (A : AltPWA Sigma) : List (Fin A.numStates) -> Nat
  | [] => 0
  | [_] => 1
  | u :: v :: rest =>
      (if A.quant u = A.quant v then 0 else 1) + countQuantBlocks A (v :: rest)

/-- A valid edge path in the underlying state graph of `A`. -/
inductive StatePath {Sigma : Type} (A : AltPWA Sigma) : List (Fin A.numStates) -> Prop where
  -- Single-vertex path.
  | single (v : Fin A.numStates) : StatePath A [v]
  -- Edge extension `(u, v, d)`.
  | cons (u v : Fin A.numStates) (d : Dir5) (rest : List (Fin A.numStates))
      (hedge : A.edge u v d = true) (hrest : StatePath A (v :: rest)) :
      StatePath A (u :: v :: rest)

/-- `A` is a `Delta_n`-automaton: deterministic for `n = 1`, and at most `n - 1` quantifier
blocks on every state path starting from an initial state for `n >= 2` (Definition 13). -/
def IsDeltaN {Sigma : Type} (A : AltPWA Sigma) : Nat -> Prop
  | 0 => False
  | 1 => IsDetPWA A
  | n + 2 =>
      forall a : Sigma, forall path : List (Fin A.numStates),
        StatePath A (A.init a :: path) ->
        countQuantBlocks A (A.init a :: path) <= n + 1

/-- Subshift class `Alt`: recognised by some alternating PWA. -/
def InAlt {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, forall x, X x <-> Accepts A x

/-- Subshift class `Delta_1`: recognised by some deterministic PWA. -/
def InDelta1 {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, IsDetPWA A /\ forall x, X x <-> Accepts A x

/-- Subshift class `Sigma_1`: recognised by some existential PWA. -/
def InSigma1 {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, IsSigma1PWA A /\ forall x, X x <-> Accepts A x

/-- Subshift class `Pi_1`: recognised by some universal PWA. -/
def InPi1 {Sigma : Type} (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, IsPi1PWA A /\ forall x, X x <-> Accepts A x

/-- Subshift class `Sigma_n` (Definition 12). -/
def InSigmaN {Sigma : Type} (n : Nat) (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, IsSigmaN A n /\ forall x, X x <-> Accepts A x

/-- Subshift class `Pi_n` (Definition 12). -/
def InPiN {Sigma : Type} (n : Nat) (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, IsPiN A n /\ forall x, X x <-> Accepts A x

/-- Subshift class `Delta_n` (Definition 13). -/
def InDeltaN {Sigma : Type} (n : Nat) (X : Config2D Sigma -> Prop) : Prop :=
  exists A : AltPWA Sigma, IsDeltaN A n /\ forall x, X x <-> Accepts A x

/-- `Delta_1` is contained in `Sigma_1`. -/
theorem inDelta1_sub_inSigma1 {Sigma : Type} {X : Config2D Sigma -> Prop}
    (hX : InDelta1 X) : InSigma1 X := by
  cases hX with | intro A hA =>
  refine Exists.intro (A.withQuant Quant.ex) (And.intro (fun _ => rfl) (fun x => by
    rw [hA.2 x]
    exact Iff.intro
      (fun ha p => (isDetPWA_acceptFrom_withQuant A hA.1 Quant.ex x p (A.init (x p))).mpr (ha p))
      (fun ha p => (isDetPWA_acceptFrom_withQuant A hA.1 Quant.ex x p (A.init (x p))).mp (ha p))))

/-- `Delta_1` is contained in `Pi_1`. -/
theorem inDelta1_sub_inPi1 {Sigma : Type} {X : Config2D Sigma -> Prop}
    (hX : InDelta1 X) : InPi1 X := by
  cases hX with | intro A hA =>
  refine Exists.intro (A.withQuant Quant.fa) (And.intro (fun _ => rfl) (fun x => by
    rw [hA.2 x]
    exact Iff.intro
      (fun ha p => (isDetPWA_acceptFrom_withQuant A hA.1 Quant.fa x p (A.init (x p))).mpr (ha p))
      (fun ha p => (isDetPWA_acceptFrom_withQuant A hA.1 Quant.fa x p (A.init (x p))).mp (ha p))))

/-- Helper bounding quantifier blocks on a path inside a `Sigma_n` or `Pi_n` subset. -/
private theorem countQuantBlocks_le_of_decomp {Sigma : Type} (A : AltPWA Sigma) :
    forall (n : Nat) (U : Fin A.numStates -> Prop),
      (IsSigmaNOn A U n ->
        forall path, StatePath A path -> (forall v, Membership.mem path v -> U v) ->
          countQuantBlocks A path <= n) /\
      (IsPiNOn A U n ->
        forall path, StatePath A path -> (forall v, Membership.mem path v -> U v) ->
          countQuantBlocks A path <= n) := by
  intro n; induction n with
  | zero => intro _; exact And.intro (fun h => False.elim h) (fun h => False.elim h)
  | succ n ih =>
    cases n with
    | zero =>
      intro U
      have hconst : forall (q : Quant), (forall v, U v -> A.quant v = q) ->
          forall path, StatePath A path -> (forall v, Membership.mem path v -> U v) ->
            countQuantBlocks A path <= 1 := by
        intro q hq path hsp; induction hsp with
        | single _ => intro _; simp [countQuantBlocks]
        | cons u v _ rest _ _ ihr =>
          intro hin
          have hu := hq u (hin u (by simp)); have hv := hq v (hin v (by simp))
          simp only [countQuantBlocks, hu, hv, ite_true, Nat.zero_add]
          exact ihr (fun w hw => hin w (List.mem_cons_of_mem u hw))
      exact And.intro (hconst Quant.ex) (hconst Quant.fa)
    | succ n' =>
      intro U
      have hstay : forall (S : Fin A.numStates -> Prop), IsSubDecomp A U S ->
          forall p, StatePath A p -> (forall w, Membership.mem p w -> U w) ->
            (match p with | [] => True | x :: _ => Not (S x)) ->
            forall w, Membership.mem p w -> U w /\ Not (S w) := by
        intro S hdec p hp; induction hp with
        | single x =>
          intro hU hnx w hw; rw [List.mem_singleton] at hw; subst hw
          exact And.intro (hU w (by simp)) hnx
        | cons x y dy _ he _ ihp =>
          intro hU hnx w hw
          have hny := hdec.2 x y dy (hU x (by simp)) (hU y (by simp)) he hnx
          rw [List.mem_cons] at hw
          cases hw with
          | inl hwx => subst hwx; exact And.intro (hU w (by simp)) hnx
          | inr hw' => exact ihp (fun z hz => hU z (List.mem_cons_of_mem x hz)) hny w hw'
      have hstep : forall (q : Quant) (S : Fin A.numStates -> Prop), IsSubDecomp A U S ->
          (forall v, S v -> A.quant v = q) ->
          (forall path, StatePath A path ->
            (forall v, Membership.mem path v -> U v /\ Not (S v)) ->
            countQuantBlocks A path <= n' + 1) ->
          forall path, StatePath A path -> (forall v, Membership.mem path v -> U v) ->
            countQuantBlocks A path <= n' + 2 := by
        intro q S hdec hq htail path hsp; induction hsp with
        | single _ => intro _; simp [countQuantBlocks]
        | cons u v d rest hedge hrest ihr =>
          intro hin
          by_cases hSu : S u
          . by_cases hSv : S v
            . have hu := hq u hSu; have hv := hq v hSv
              simp only [countQuantBlocks, hu, hv, ite_true, Nat.zero_add]
              exact ihr (fun w hw => hin w (List.mem_cons_of_mem u hw))
            . have hle := htail (v :: rest) hrest
                (hstay S hdec (v :: rest) hrest (fun w hw => hin w (List.mem_cons_of_mem u hw)) hSv)
              simp only [countQuantBlocks]
              by_cases hquv : A.quant u = A.quant v
              . simp only [hquv, ite_true]; omega
              . simp only [hquv, ite_false]; omega
          . have hle := htail (u :: v :: rest) (StatePath.cons u v d rest hedge hrest)
              (hstay S hdec (u :: v :: rest) (StatePath.cons u v d rest hedge hrest) hin hSu)
            omega
      constructor
      . intro hsig; cases hsig with | intro S hS =>
        exact hstep Quant.ex S hS.1 hS.2.1 ((ih (fun v => U v /\ Not (S v))).2 hS.2.2)
      . intro hpi; cases hpi with | intro S hS =>
        exact hstep Quant.fa S hS.1 hS.2.1 ((ih (fun v => U v /\ Not (S v))).1 hS.2.2)

/-- `Sigma_n` is contained in `Delta_{n+1}` for every `n >= 1`. -/
theorem inSigmaN_sub_inDeltaN_succ {Sigma : Type} {n : Nat} {X : Config2D Sigma -> Prop}
    (hn : 1 <= n) (hX : InSigmaN n X) : InDeltaN (n + 1) X := by
  cases n with
  | zero => omega
  | succ m =>
    cases hX with | intro A hA =>
    exact Exists.intro A (And.intro (fun a path hsp =>
      (countQuantBlocks_le_of_decomp A (m + 1) (fun _ => True)).1 hA.1
        (A.init a :: path) hsp (fun _ _ => True.intro)) hA.2)

/-- `Pi_n` is contained in `Delta_{n+1}` for every `n >= 1`. -/
theorem inPiN_sub_inDeltaN_succ {Sigma : Type} {n : Nat} {X : Config2D Sigma -> Prop}
    (hn : 1 <= n) (hX : InPiN n X) : InDeltaN (n + 1) X := by
  cases n with
  | zero => omega
  | succ m =>
    cases hX with | intro A hA =>
    exact Exists.intro A (And.intro (fun a path hsp =>
      (countQuantBlocks_le_of_decomp A (m + 1) (fun _ => True)).2 hA.1
        (A.init a :: path) hsp (fun _ _ => True.intro)) hA.2)

/-! ## Section 6: Repaired Proposition 7 (`Alt <= Sofic`) and Negative Controls -/

/-- A symbol-mask cell `(s, S)` in the Proposition 7 powerset alphabet `Sigma x P(V)`. -/
abbrev PowCell (k n : Nat) := Prod (Fin k) (Fin n -> Bool)

/-- A five-cell neighborhood cross `(center, left, right, up, down)` over `PowCell k n`. -/
abbrev PowCross (k n : Nat) :=
  Prod (PowCell k n) (Prod (PowCell k n) (Prod (PowCell k n) (Prod (PowCell k n) (PowCell k n))))

/-- Extract the neighbor cell in direction `d` from a five-cell cross. -/
def powCrossAt {k n : Nat} (cr : PowCross k n) (d : Dir5) : PowCell k n :=
  match d with
  | Dir5.stay => cr.1
  | Dir5.left => cr.2.1
  | Dir5.right => cr.2.2.1
  | Dir5.up => cr.2.2.2.1
  | Dir5.down => cr.2.2.2.2

/-- Repaired local validity predicate for Proposition 7 (Conditions 1, 2, and repaired
Condition 3 with both the `A.label v' = s'` guard and existential non-emptiness for `fa`). -/
def prop7LocalOk {k : Nat} (A : AltPWA (Fin k)) (cr : PowCross k A.numStates) : Bool :=
  let c := cr.1
  let cond1 : Bool :=
    (List.finRange A.numStates).all fun v => !(c.2 v) || (A.label v == c.1)
  let cond2 : Bool := c.2 (A.init c.1)
  let cond3 : Bool :=
    (List.finRange A.numStates).all fun v =>
      !(c.2 v) ||
      match A.quant v with
      | Quant.ex =>
          (List.finRange A.numStates).any fun v' =>
            Dir5.all.any fun d => A.edge v v' d && (powCrossAt cr d).2 v'
      | Quant.fa =>
          ((List.finRange A.numStates).any fun v' =>
            Dir5.all.any fun d => A.edge v v' d && (A.label v' == (powCrossAt cr d).1)) &&
          ((List.finRange A.numStates).all fun v' =>
            Dir5.all.all fun d =>
              !(A.edge v v' d && (A.label v' == (powCrossAt cr d).1)) ||
              (powCrossAt cr d).2 v')
  cond1 && cond2 && cond3

/-- Decidable equality check between two `PowCell k n` values. -/
def powCellEq {k n : Nat} (a b : PowCell k n) : Bool :=
  (a.1 == b.1) && ((List.finRange n).all fun v => a.2 v == b.2 v)

/-- `powCellEq a b = true` if and only if `a = b`. -/
theorem powCellEq_iff {k n : Nat} (a b : PowCell k n) :
    powCellEq a b = true <-> a = b := by
  cases a with | mk sa ma => cases b with | mk sb mb =>
  simp only [powCellEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Prod.mk.injEq]
  exact Iff.intro
    (fun h => And.intro h.1 (funext (fun v => h.2 v (List.mem_finRange v))))
    (fun h => And.intro h.1 (fun v _ => congrFun h.2 v))

/-- Finite bijection encoding `PowCross k n` into `Fin M`. -/
def powCrossBij (k n : Nat) : FinBij (PowCross k n) :=
  let cellBij : FinBij (PowCell k n) := FinBij.prod (FinBij.fin k) (FinBij.finFun FinBij.bool n)
  FinBij.prod cellBij (FinBij.prod cellBij (FinBij.prod cellBij (FinBij.prod cellBij cellBij)))

/-- Characterization of `prop7LocalOk A cr = true` in propositional form. -/
theorem prop7LocalOk_iff {k : Nat} (A : AltPWA (Fin k)) (cr : PowCross k A.numStates) :
    prop7LocalOk A cr = true <->
      (forall v, cr.1.2 v = true -> A.label v = cr.1.1) /\
      cr.1.2 (A.init cr.1.1) = true /\
      (forall v, cr.1.2 v = true ->
        match A.quant v with
        | Quant.ex =>
            exists v' d, A.edge v v' d = true /\ (powCrossAt cr d).2 v' = true
        | Quant.fa =>
            (exists v' d, A.edge v v' d = true /\ A.label v' = (powCrossAt cr d).1) /\
            (forall v' d, A.edge v v' d = true -> A.label v' = (powCrossAt cr d).1 ->
              (powCrossAt cr d).2 v' = true)) := by
  unfold prop7LocalOk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  . intro h
    refine And.intro ?_ (And.intro h.1.2 ?_)
    . intro v hv
      have h1 := h.1.1 v (List.mem_finRange v)
      cases h1 with | inl hf => rw [hv] at hf; cases hf | inr heq => exact beq_iff_eq.mp heq
    . intro v hv
      have h3 := h.2 v (List.mem_finRange v)
      cases h3 with
      | inl hf => rw [hv] at hf; cases hf
      | inr hq =>
        cases hqv : A.quant v
        . rw [hqv] at hq
          simp only [List.any_eq_true, Bool.and_eq_true] at hq
          cases hq with | intro v' hv' => cases hv'.2 with | intro d hd =>
          exact Exists.intro v' (Exists.intro d hd.2)
        . rw [hqv] at hq
          simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hq
          refine And.intro ?_ ?_
          . cases hq.1 with | intro v' hv' => cases hv'.2 with | intro d hd =>
            exact Exists.intro v' (Exists.intro d hd.2)
          . intro v' d hedge hlab
            have hall := hq.2 v' (List.mem_finRange v') d (Dir5.mem_all d)
            cases hall with
            | inl hneg =>
              rw [hedge, beq_iff_eq.mpr hlab] at hneg; cases hneg
            | inr hok => exact hok
  . intro h
    refine And.intro (And.intro ?_ h.2.1) ?_
    . intro v _
      cases hv : cr.1.2 v
      . exact Or.inl rfl
      . exact Or.inr (beq_iff_eq.mpr (h.1 v hv))
    . intro v _
      cases hv : cr.1.2 v
      . exact Or.inl rfl
      . right
        have h3 := h.2.2 v hv
        cases hqv : A.quant v
        . rw [hqv] at h3
          simp only [List.any_eq_true, Bool.and_eq_true]
          cases h3 with | intro v' hv' => cases hv' with | intro d hd =>
          exact Exists.intro v' (And.intro (List.mem_finRange v')
            (Exists.intro d (And.intro (Dir5.mem_all d) hd)))
        . rw [hqv] at h3
          simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
          refine And.intro ?_ ?_
          . cases h3.1 with | intro v' hv' => cases hv' with | intro d hd =>
            exact Exists.intro v' (And.intro (List.mem_finRange v')
              (Exists.intro d (And.intro (Dir5.mem_all d) hd)))
          . intro v' _ d _
            by_cases hm : A.edge v v' d = true /\ A.label v' = (powCrossAt cr d).1
            . exact Or.inr (h3.2 v' d hm.1 hm.2)
            . left
              cases he : A.edge v v' d
              . rfl
              . cases hl : (A.label v' == (powCrossAt cr d).1)
                . rfl
                . exact False.elim (hm (And.intro he (beq_iff_eq.mp hl)))

/-- Proposition 7 (Hellouin de Menibus and Perrotin, STACS 2025, repaired): every subshift
accepted by an alternating plane-walking automaton over `Fin k` is two-dimensional sofic. -/
theorem prop7_alt_subset_sofic {k : Nat} (A : AltPWA (Fin k)) :
    IsSofic2D (Accepts A) := by
  let bij := powCrossBij k A.numStates
  let hOk : Fin bij.card -> Fin bij.card -> Bool := fun i j =>
    let ci := bij.ofFin i; let cj := bij.ofFin j
    prop7LocalOk A ci && prop7LocalOk A cj && powCellEq ci.2.2.1 cj.1 && powCellEq cj.2.1 ci.1
  let vOk : Fin bij.card -> Fin bij.card -> Bool := fun i j =>
    let ci := bij.ofFin i; let cj := bij.ofFin j
    prop7LocalOk A ci && prop7LocalOk A cj && powCellEq ci.2.2.2.1 cj.1 && powCellEq cj.2.2.2.2 ci.1
  let pi : Fin bij.card -> Fin k := fun i => (bij.ofFin i).1.1
  refine Exists.intro bij.card (Exists.intro hOk (Exists.intro vOk (Exists.intro pi ?_)))
  intro x
  constructor
  . intro hacc
    let cellAt : Pos -> PowCell k A.numStates :=
      fun p => (x p, fun v => @decide (AcceptFrom A x p v) (Classical.propDecidable _))
    let y : Config2D (Fin bij.card) :=
      fun p => bij.toFin (cellAt p,
        (cellAt (posAdd p (-1, 0)),
         (cellAt (posAdd p (1, 0)),
          (cellAt (posAdd p (0, 1)), cellAt (posAdd p (0, -1))))))
    have hy_local : forall p, prop7LocalOk A (bij.ofFin (y p)) = true := by
      intro p
      dsimp only [y]; rw [bij.left_inv, prop7LocalOk_iff]
      have hnb : forall d : Dir5,
          powCrossAt (cellAt p, (cellAt (posAdd p (-1, 0)), (cellAt (posAdd p (1, 0)),
            (cellAt (posAdd p (0, 1)), cellAt (posAdd p (0, -1)))))) d =
          cellAt (posAdd p d.vec) := fun d => by
        cases d <;> simp [powCrossAt, Dir5.vec, posAdd_zero]
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro v hv
        exact ((acceptFrom_iff A x p v).mp (@of_decide_eq_true _ (Classical.propDecidable _) hv)).1
      . exact @decide_eq_true _ (Classical.propDecidable _) (hacc p)
      . intro v hv
        have hst := (acceptFrom_iff A x p v).mp (@of_decide_eq_true _ (Classical.propDecidable _) hv)
        cases hqv : A.quant v
        . have hex := hst.2; rw [hqv] at hex
          cases hex with | intro v' hv' => cases hv' with | intro d hd =>
          refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
          rw [hnb d]; exact @decide_eq_true _ (Classical.propDecidable _) hd.2
        . have hfa := hst.2; rw [hqv] at hfa
          refine And.intro ?_ ?_
          . cases hfa.1 with | intro v' hv' => cases hv' with | intro d hd =>
            refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
            rw [hnb d]; exact hd.2
          . intro v' d hedge hl
            rw [hnb d] at hl |-
            exact @decide_eq_true _ (Classical.propDecidable _) (hfa.2 v' d hedge hl)
    refine Exists.intro y (And.intro ?_ ?_)
    . intro p
      have hsub1 : posAdd (posAdd p (1, 0)) (-1, 0) = p := by
        cases p; simp only [posAdd, Prod.mk.injEq]; omega
      have hsub2 : posAdd (posAdd p (0, 1)) (0, -1) = p := by
        cases p; simp only [posAdd, Prod.mk.injEq]; omega
      constructor
      . dsimp only [hOk]
        rw [hy_local p, hy_local (posAdd p (1, 0))]
        dsimp only [y]; rw [bij.left_inv, bij.left_inv, hsub1]
        simp only [Bool.true_and, (powCellEq_iff _ _).mpr rfl]
      . dsimp only [vOk]
        rw [hy_local p, hy_local (posAdd p (0, 1))]
        dsimp only [y]; rw [bij.left_inv, bij.left_inv, hsub2]
        simp only [Bool.true_and, (powCellEq_iff _ _).mpr rfl]
    . intro p; dsimp only [pi, y]; rw [bij.left_inv]
  . intro hy
    cases hy with | intro y hy =>
    let S : Pos -> Fin A.numStates -> Prop := fun p v => (bij.ofFin (y p)).1.2 v = true
    have hnb : forall p d, powCrossAt (bij.ofFin (y p)) d = (bij.ofFin (y (posAdd p d.vec))).1 := by
      intro p d
      cases d with
      | stay => simp [powCrossAt, Dir5.vec, posAdd_zero]
      | right =>
        have hh := (hy.1 p).1; dsimp only [hOk] at hh; simp only [Bool.and_eq_true] at hh
        exact (powCellEq_iff _ _).mp hh.1.2
      | left =>
        have hback : posAdd (posAdd p (-1, 0)) (1, 0) = p := by
          cases p; simp only [posAdd, Prod.mk.injEq]; omega
        have hh := (hy.1 (posAdd p (-1, 0))).1; dsimp only [hOk] at hh
        rw [hback] at hh; simp only [Bool.and_eq_true] at hh
        exact (powCellEq_iff _ _).mp hh.2
      | up =>
        have hv := (hy.1 p).2; dsimp only [vOk] at hv; simp only [Bool.and_eq_true] at hv
        exact (powCellEq_iff _ _).mp hv.1.2
      | down =>
        have hback : posAdd (posAdd p (0, -1)) (0, 1) = p := by
          cases p; simp only [posAdd, Prod.mk.injEq]; omega
        have hv := (hy.1 (posAdd p (0, -1))).2; dsimp only [vOk] at hv
        rw [hback] at hv; simp only [Bool.and_eq_true] at hv
        exact (powCellEq_iff _ _).mp hv.2
    have hloc : forall p, prop7LocalOk A (bij.ofFin (y p)) = true := fun p => by
      have hh := (hy.1 p).1; dsimp only [hOk] at hh; simp only [Bool.and_eq_true] at hh
      exact hh.1.1.1
    have hclosed : StepClosed A x S := by
      intro p v hpv
      have hcond := (prop7LocalOk_iff A (bij.ofFin (y p))).mp (hloc p)
      refine And.intro (Eq.trans (hcond.1 v hpv) (hy.2 p)) ?_
      have h3 := hcond.2.2 v hpv
      cases hqv : A.quant v
      . rw [hqv] at h3
        cases h3 with | intro v' hv' => cases hv' with | intro d hd =>
        have hmask := hd.2; rw [hnb p d] at hmask
        exact Exists.intro v' (Exists.intro d (And.intro hd.1 hmask))
      . rw [hqv] at h3
        refine And.intro ?_ ?_
        . cases h3.1 with | intro v' hv' => cases hv' with | intro d hd =>
          have hlab := hd.2; rw [hnb p d] at hlab
          have hpi_d : (bij.ofFin (y (posAdd p d.vec))).1.1 = x (posAdd p d.vec) := hy.2 (posAdd p d.vec)
          rw [hpi_d] at hlab
          exact Exists.intro v' (Exists.intro d (And.intro hd.1 hlab))
        . intro v' d hedge hlab
          have hpi_d : (bij.ofFin (y (posAdd p d.vec))).1.1 = x (posAdd p d.vec) := hy.2 (posAdd p d.vec)
          have hlab' : A.label v' = (powCrossAt (bij.ofFin (y p)) d).1 := by
            rw [hnb p d, hpi_d]; exact hlab
          have hmask := h3.2 v' d hedge hlab'; rw [hnb p d] at hmask; exact hmask
    intro p
    apply acceptFrom_coind S hclosed
    have hcond := (prop7LocalOk_iff A (bij.ofFin (y p))).mp (hloc p)
    have hpip : (bij.ofFin (y p)).1.1 = x p := hy.2 p
    dsimp only [S]; rw [Eq.symm hpip]; exact hcond.2.1

/-- Negative control for Proposition 7 Condition 3 (missing label guard `D(v') = s'`):
on a two-state universal PWA accepting every binary configuration by stepping right to
whichever symbol appears, the unguarded Condition 3 rejects every configuration. -/
theorem prop7_literal_cond3_label_bug :
    let A : AltPWA (Fin 2) :=
      { numStates := 2
        label := fun v => v
        quant := fun _ => Quant.fa
        init := fun a => a
        init_label := fun _ => rfl
        edge := fun _ _ d => decide (d = Dir5.right) }
    (forall x : Config2D (Fin 2), Accepts A x) /\
    (forall cr : PowCross 2 A.numStates,
      (forall v, cr.1.2 v = true -> A.label v = cr.1.1) ->
      (forall v, cr.2.2.1.2 v = true -> A.label v = cr.2.2.1.1) ->
      cr.1.2 (A.init cr.1.1) = true ->
      Not (forall v, cr.1.2 v = true ->
        forall v' d, A.edge v v' d = true -> (powCrossAt cr d).2 v' = true)) := by
  intro A
  constructor
  . intro x p
    apply acceptFrom_coind (fun q v => A.label v = x q) _ (A.init_label (x p))
    intro q v hv
    refine And.intro hv ?_
    dsimp only [A]
    refine And.intro (Exists.intro (x (posAdd q (1, 0)))
      (Exists.intro Dir5.right (And.intro rfl rfl))) (fun _ _ _ hl => hl)
  . intro cr _ hc1r hc2 hun
    let v0 : Fin A.numStates := Fin.mk 0 (Nat.zero_lt_two)
    let v1 : Fin A.numStates := Fin.mk 1 (Nat.lt_succ_self 1)
    have h0 : (powCrossAt cr Dir5.right).2 v0 = true := hun (A.init cr.1.1) hc2 v0 Dir5.right rfl
    have h1 : (powCrossAt cr Dir5.right).2 v1 = true := hun (A.init cr.1.1) hc2 v1 Dir5.right rfl
    have hcontra : A.label v0 = A.label v1 := Eq.trans (hc1r v0 h0) (Eq.symm (hc1r v1 h1))
    cases hcontra

/-- Negative control for Proposition 7 Condition 3 (missing existential non-emptiness):
on a zero-out-edge universal PWA rejecting every configuration, omitting the non-emptiness
clause lets the all-initial-singleton cross satisfy Conditions 1, 2, and vacuous Condition 3. -/
theorem prop7_literal_cond3_sink_bug :
    let A : AltPWA (Fin 2) :=
      { numStates := 2
        label := fun v => v
        quant := fun _ => Quant.fa
        init := fun a => a
        init_label := fun _ => rfl
        edge := fun _ _ _ => false }
    (forall x : Config2D (Fin 2), Not (Accepts A x)) /\
    (exists cr : PowCross 2 A.numStates,
      (forall v, cr.1.2 v = true -> A.label v = cr.1.1) /\
      cr.1.2 (A.init cr.1.1) = true /\
      (forall v, cr.1.2 v = true ->
        forall v' d, A.edge v v' d = true -> A.label v' = (powCrossAt cr d).1 ->
          (powCrossAt cr d).2 v' = true)) := by
  intro A
  constructor
  . intro x hacc
    have hst := (acceptFrom_iff A x (0, 0) (A.init (x (0, 0)))).mp (hacc (0, 0))
    cases hst.2.1 with | intro _ h1 => cases h1 with | intro _ h2 => cases h2.1
  . let cell0 : PowCell 2 2 := (Fin.mk 0 Nat.zero_lt_two, fun v => decide (v = Fin.mk 0 Nat.zero_lt_two))
    refine Exists.intro (cell0, (cell0, (cell0, (cell0, cell0)))) (And.intro ?_ (And.intro rfl ?_))
    . intro v hv; exact of_decide_eq_true hv
    . intro _ _ _ _ hedge _; cases hedge

/-! ## Section 7: Lemma 15 (Deterministic Four-Neighbor and NN-SFT Intersection) -/

/-- Six-step deterministic state space checking `{center, left, right, up}` before running `A`. -/
private inductive Guard4St (k n : Nat) where
  | orig (v : Fin n)
  | s0 (c : Fin k)
  | s1 (c l : Fin k)
  | s2 (c l : Fin k)
  | s3 (c l r : Fin k)
  | s4 (c l r : Fin k)
  | s5 (c l r u : Fin k)
  deriving DecidableEq

/-- Explicit finite bijection for `Guard4St k n`. -/
private def guard4Bij (k n : Nat) : FinBij (Guard4St k n) :=
  let fk := FinBij.fin k
  let e01 := FinBij.sum (FinBij.fin n) fk
  let e23 := FinBij.sum (FinBij.prod fk fk) (FinBij.prod fk fk)
  let e45 := FinBij.sum (FinBij.prod fk (FinBij.prod fk fk))
    (FinBij.sum (FinBij.prod fk (FinBij.prod fk fk))
      (FinBij.prod fk (FinBij.prod fk (FinBij.prod fk fk))))
  let eAll := FinBij.sum e01 (FinBij.sum e23 e45)
  { card := eAll.card
    toFin := fun st =>
      eAll.toFin <| match st with
        | Guard4St.orig v => Sum.inl (Sum.inl v)
        | Guard4St.s0 c => Sum.inl (Sum.inr c)
        | Guard4St.s1 c l => Sum.inr (Sum.inl (Sum.inl (c, l)))
        | Guard4St.s2 c l => Sum.inr (Sum.inl (Sum.inr (c, l)))
        | Guard4St.s3 c l r => Sum.inr (Sum.inr (Sum.inl (c, (l, r))))
        | Guard4St.s4 c l r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, (l, r)))))
        | Guard4St.s5 c l r u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, (l, (r, u))))))
    ofFin := fun idx =>
      match eAll.ofFin idx with
      | Sum.inl (Sum.inl v) => Guard4St.orig v
      | Sum.inl (Sum.inr c) => Guard4St.s0 c
      | Sum.inr (Sum.inl (Sum.inl (c, l))) => Guard4St.s1 c l
      | Sum.inr (Sum.inl (Sum.inr (c, l))) => Guard4St.s2 c l
      | Sum.inr (Sum.inr (Sum.inl (c, (l, r)))) => Guard4St.s3 c l r
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, (l, r))))) => Guard4St.s4 c l r
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, (l, (r, u)))))) => Guard4St.s5 c l r u
    left_inv := by intro st; cases st <;> simp [eAll.left_inv]
    right_inv := by
      intro idx; have hinv := eAll.right_inv idx
      cases h : eAll.ofFin idx with
      | inl a => cases a <;> (dsimp only; rw [Eq.symm h]; exact hinv)
      | inr a =>
        cases a with
        | inl b => cases b with
          | inl p => cases p; dsimp only; rw [Eq.symm h]; exact hinv
          | inr p => cases p; dsimp only; rw [Eq.symm h]; exact hinv
        | inr b => cases b with
          | inl p => cases p with | mk _ lr => cases lr; dsimp only; rw [Eq.symm h]; exact hinv
          | inr b2 => cases b2 with
            | inl p => cases p with | mk _ lr => cases lr; dsimp only; rw [Eq.symm h]; exact hinv
            | inr p => cases p with | mk _ lru => cases lru with | mk _ ru =>
              cases ru; dsimp only; rw [Eq.symm h]; exact hinv }

/-- Prepend the six-step deterministic `{center, left, right, up}` check `ok4` to `A`. -/
private def buildGuard4 {k : Nat} (A : AltPWA (Fin k))
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) (guardQ : Fin k -> Quant) :
    AltPWA (Fin k) :=
  AltPWA.ofFinBij (guard4Bij k A.numStates)
    (fun st => match st with
      | Guard4St.orig v => A.label v
      | Guard4St.s0 c => c | Guard4St.s1 _ l => l | Guard4St.s2 c _ => c
      | Guard4St.s3 _ _ r => r | Guard4St.s4 c _ _ => c | Guard4St.s5 _ _ _ u => u)
    (fun st => match st with
      | Guard4St.orig v => A.quant v
      | Guard4St.s0 c => guardQ c | Guard4St.s1 c _ => guardQ c | Guard4St.s2 c _ => guardQ c
      | Guard4St.s3 c _ _ => guardQ c | Guard4St.s4 c _ _ => guardQ c
      | Guard4St.s5 c _ _ _ => guardQ c)
    Guard4St.s0
    (fun _ => rfl)
    (fun u v d => match u, v with
      | Guard4St.orig u0, Guard4St.orig v0 => A.edge u0 v0 d
      | Guard4St.s0 c, Guard4St.s1 c' _ => (c' == c) && (d == Dir5.left)
      | Guard4St.s1 c l, Guard4St.s2 c' l' => (c' == c) && (l' == l) && (d == Dir5.right)
      | Guard4St.s2 c l, Guard4St.s3 c' l' _ => (c' == c) && (l' == l) && (d == Dir5.right)
      | Guard4St.s3 c l r, Guard4St.s4 c' l' r' =>
          (c' == c) && (l' == l) && (r' == r) && (d == Dir5.left)
      | Guard4St.s4 c l r, Guard4St.s5 c' l' r' _ =>
          (c' == c) && (l' == l) && (r' == r) && (d == Dir5.up)
      | Guard4St.s5 c l r u0, Guard4St.orig v0 =>
          ok4 c l r u0 && (v0 == A.init c) && (d == Dir5.down)
      | _, _ => false)

/-- Helper: stepping from a deterministic state with a unique matching outgoing edge. -/
private theorem acceptFrom_det_step {Sigma : Type} {A : AltPWA Sigma} {x : Config2D Sigma}
    {p : Pos} {v v' : Fin A.numStates} {d : Dir5}
    (hl : A.label v = x p) (hedge : A.edge v v' d = true) (hl' : A.label v' = x (posAdd p d.vec))
    (huniq : forall v2 d2, A.edge v v2 d2 = true -> A.label v2 = x (posAdd p d2.vec) ->
      v2 = v' /\ d2 = d) :
    AcceptFrom A x p v <-> AcceptFrom A x (posAdd p d.vec) v' := by
  rw [acceptFrom_iff]
  constructor
  . intro h
    cases hq : A.quant v
    . have hex := h.2; rw [hq] at hex
      cases hex with | intro v2 hv2 => cases hv2 with | intro d2 hd2 =>
      have hl2 : A.label v2 = x (posAdd p d2.vec) := ((acceptFrom_iff A x _ _).mp hd2.2).1
      have hu := huniq v2 d2 hd2.1 hl2
      have hv2eq := hu.1; have hd2eq := hu.2; subst hv2eq; subst hd2eq; exact hd2.2
    . have hfa := h.2; rw [hq] at hfa; exact hfa.2 v' d hedge hl'
  . intro ha'
    refine And.intro hl ?_
    cases hq : A.quant v
    . exact Exists.intro v' (Exists.intro d (And.intro hedge ha'))
    . refine And.intro (Exists.intro v' (Exists.intro d (And.intro hedge hl'))) ?_
      intro v2 d2 he2 hl2
      have hu := huniq v2 d2 he2 hl2
      have hv2eq := hu.1; have hd2eq := hu.2; subst hv2eq; subst hd2eq; exact ha'

/-- Acceptance equivalence for `buildGuard4`: accepts `x` iff `A` accepts `x` and `ok4` holds
at every lattice position. -/
private theorem buildGuard4_accepts {k : Nat} (A : AltPWA (Fin k))
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) (guardQ : Fin k -> Quant)
    (x : Config2D (Fin k)) :
    Accepts (buildGuard4 A ok4 guardQ) x <->
      Accepts A x /\
      forall p, ok4 (x p) (x (posAdd p (-1, 0))) (x (posAdd p (1, 0))) (x (posAdd p (0, 1))) = true := by
  have hbij_left := (guard4Bij k A.numStates).left_inv
  have hbij_right := (guard4Bij k A.numStates).right_inv
  have horig : forall p v,
      AcceptFrom (buildGuard4 A ok4 guardQ) x p ((guard4Bij k A.numStates).toFin (Guard4St.orig v)) <->
      AcceptFrom A x p v := by
    intro p v
    constructor
    . intro ha; cases ha with | intro S hS =>
      apply acceptFrom_coind (fun q u => S q ((guard4Bij k A.numStates).toFin (Guard4St.orig u))) _ hS.2
      intro q u hqu
      have hst := hS.1 q ((guard4Bij k A.numStates).toFin (Guard4St.orig u)) hqu
      dsimp only [buildGuard4, AltPWA.ofFinBij] at hst; rw [hbij_left] at hst; dsimp only at hst
      refine And.intro hst.1 ?_
      cases hq : A.quant u
      . have hex := hst.2; rw [hq] at hex
        cases hex with | intro idx' h1 => cases h1 with | intro d hd =>
        have he := hd.1
        cases hof : (guard4Bij k A.numStates).ofFin idx' with
        | orig v' =>
          rw [hof] at he
          have hidx : idx' = (guard4Bij k A.numStates).toFin (Guard4St.orig v') := by
            rw [Eq.symm hof, hbij_right]
          have hnext := hd.2; rw [hidx] at hnext
          exact Exists.intro v' (Exists.intro d (And.intro he hnext))
        | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he; cases he
      . have hfa := hst.2; rw [hq] at hfa
        refine And.intro ?_ ?_
        . cases hfa.1 with | intro idx' h1 => cases h1 with | intro d hd =>
          have he := hd.1; have hl := hd.2
          cases hof : (guard4Bij k A.numStates).ofFin idx' with
          | orig v' => rw [hof] at he hl; exact Exists.intro v' (Exists.intro d (And.intro he hl))
          | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he; cases he
        . intro v' d he hl
          apply hfa.2 ((guard4Bij k A.numStates).toFin (Guard4St.orig v')) d
          . rw [hbij_left]; exact he
          . rw [hbij_left]; exact hl
    . intro ha; cases ha with | intro S hS =>
      let S' : Pos -> Fin (guard4Bij k A.numStates).card -> Prop := fun q idx =>
        match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig u => S q u | _ => False
      apply @acceptFrom_coind (Fin k) (buildGuard4 A ok4 guardQ) x S' _ p _
        (by dsimp only [S']; rw [hbij_left]; exact hS.2)
      intro q idx hqidx
      cases hof : (guard4Bij k A.numStates).ofFin idx with
      | orig u =>
        dsimp only [S'] at hqidx; rw [hof] at hqidx
        have hst := hS.1 q u hqidx
        dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hof]; dsimp only
        refine And.intro hst.1 ?_
        cases hq : A.quant u
        . have hex := hst.2; rw [hq] at hex
          cases hex with | intro v' hv' => cases hv' with | intro d hd =>
          refine Exists.intro ((guard4Bij k A.numStates).toFin (Guard4St.orig v'))
            (Exists.intro d (And.intro ?_ ?_))
          . rw [hbij_left]; exact hd.1
          . dsimp only [S']; rw [hbij_left]; exact hd.2
        . have hfa := hst.2; rw [hq] at hfa
          refine And.intro ?_ ?_
          . cases hfa.1 with | intro v' hv' => cases hv' with | intro d hd =>
            refine Exists.intro ((guard4Bij k A.numStates).toFin (Guard4St.orig v'))
              (Exists.intro d (And.intro ?_ ?_))
            . rw [hbij_left]; exact hd.1
            . rw [hbij_left]; exact hd.2
          . intro idx' d he hl
            cases hof' : (guard4Bij k A.numStates).ofFin idx' with
            | orig v' => rw [hof'] at he hl; dsimp only [S']; rw [hof']; exact hfa.2 v' d he hl
            | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof'] at he; cases he
      | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
        dsimp only [S'] at hqidx; rw [hof] at hqidx; exact False.elim hqidx
  have hpoint : forall p,
      AcceptFrom (buildGuard4 A ok4 guardQ) x p ((buildGuard4 A ok4 guardQ).init (x p)) <->
        AcceptFrom A x p (A.init (x p)) /\
        ok4 (x p) (x (posAdd p (-1, 0))) (x (posAdd p (1, 0))) (x (posAdd p (0, 1))) = true := by
    intro p
    let c := x p; let l := x (posAdd p (-1, 0))
    let r := x (posAdd p (1, 0)); let u := x (posAdd p (0, 1))
    have hlr : posAdd (posAdd p (-1, 0)) (1, 0) = p := by
      cases p; simp only [posAdd, Prod.mk.injEq]; omega
    have hrl : posAdd (posAdd p (1, 0)) (-1, 0) = p := by
      cases p; simp only [posAdd, Prod.mk.injEq]; omega
    have hud : posAdd (posAdd p (0, 1)) (0, -1) = p := by
      cases p; simp only [posAdd, Prod.mk.injEq]; omega
    have h01 : AcceptFrom (buildGuard4 A ok4 guardQ) x p ((guard4Bij k A.numStates).toFin (Guard4St.s0 c)) <->
        AcceptFrom (buildGuard4 A ok4 guardQ) x (posAdd p (-1, 0))
          ((guard4Bij k A.numStates).toFin (Guard4St.s1 c l)) := by
      apply @acceptFrom_det_step (Fin k) (buildGuard4 A ok4 guardQ) x p _ _ Dir5.left
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left, hbij_left]; simp
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]; rfl
      . intro v2 d2 he2 hl2
        dsimp only [buildGuard4, AltPWA.ofFinBij] at he2 hl2; rw [hbij_left] at he2
        cases hof : (guard4Bij k A.numStates).ofFin v2 with
        | s1 c' l' =>
          rw [hof] at he2 hl2; simp only [Bool.and_eq_true, beq_iff_eq] at he2
          have heq_st : (guard4Bij k A.numStates).ofFin v2 = Guard4St.s1 c l := by
            rw [hof, he2.1]; dsimp only [l]; rw [he2.2] at hl2; exact congrArg (Guard4St.s1 c) hl2
          exact And.intro (Eq.trans (Eq.symm (hbij_right v2))
                (congrArg (guard4Bij k A.numStates).toFin heq_st)) he2.2
        | orig _ | s0 _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he2; cases he2
    have h12 : AcceptFrom (buildGuard4 A ok4 guardQ) x (posAdd p (-1, 0))
        ((guard4Bij k A.numStates).toFin (Guard4St.s1 c l)) <->
        AcceptFrom (buildGuard4 A ok4 guardQ) x p ((guard4Bij k A.numStates).toFin (Guard4St.s2 c l)) := by
      have hs := @acceptFrom_det_step (Fin k) (buildGuard4 A ok4 guardQ) x (posAdd p (-1, 0))
        ((guard4Bij k A.numStates).toFin (Guard4St.s1 c l))
        ((guard4Bij k A.numStates).toFin (Guard4St.s2 c l)) Dir5.right
        (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left])
        (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left, hbij_left]; simp)
        (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]; dsimp only [Dir5.vec]; rw [hlr])
        (by
          intro v2 d2 he2 _
          dsimp only [buildGuard4, AltPWA.ofFinBij] at he2; rw [hbij_left] at he2
          cases hof : (guard4Bij k A.numStates).ofFin v2 with
          | s2 c' l' =>
            rw [hof] at he2; simp only [Bool.and_eq_true, beq_iff_eq] at he2
            have heq_st : (guard4Bij k A.numStates).ofFin v2 = Guard4St.s2 c l := by
              rw [hof, he2.1.1, he2.1.2]
            exact And.intro (Eq.trans (Eq.symm (hbij_right v2))
                (congrArg (guard4Bij k A.numStates).toFin heq_st)) he2.2
          | orig _ | s0 _ | s1 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he2; cases he2)
      dsimp only [Dir5.vec] at hs; rw [hlr] at hs; exact hs
    have h23 : AcceptFrom (buildGuard4 A ok4 guardQ) x p ((guard4Bij k A.numStates).toFin (Guard4St.s2 c l)) <->
        AcceptFrom (buildGuard4 A ok4 guardQ) x (posAdd p (1, 0))
          ((guard4Bij k A.numStates).toFin (Guard4St.s3 c l r)) := by
      apply @acceptFrom_det_step (Fin k) (buildGuard4 A ok4 guardQ) x p _ _ Dir5.right
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left, hbij_left]; simp
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]; rfl
      . intro v2 d2 he2 hl2
        dsimp only [buildGuard4, AltPWA.ofFinBij] at he2 hl2; rw [hbij_left] at he2
        cases hof : (guard4Bij k A.numStates).ofFin v2 with
        | s3 c' l' r' =>
          rw [hof] at he2 hl2; simp only [Bool.and_eq_true, beq_iff_eq] at he2
          have heq_st : (guard4Bij k A.numStates).ofFin v2 = Guard4St.s3 c l r := by
            rw [hof, he2.1.1, he2.1.2]; dsimp only [r]; rw [he2.2] at hl2; exact congrArg (Guard4St.s3 c l) hl2
          exact And.intro (Eq.trans (Eq.symm (hbij_right v2))
                (congrArg (guard4Bij k A.numStates).toFin heq_st)) he2.2
        | orig _ | s0 _ | s1 _ _ | s2 _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he2; cases he2
    have h34 : AcceptFrom (buildGuard4 A ok4 guardQ) x (posAdd p (1, 0))
        ((guard4Bij k A.numStates).toFin (Guard4St.s3 c l r)) <->
        AcceptFrom (buildGuard4 A ok4 guardQ) x p
          ((guard4Bij k A.numStates).toFin (Guard4St.s4 c l r)) := by
      have hs := @acceptFrom_det_step (Fin k) (buildGuard4 A ok4 guardQ) x (posAdd p (1, 0))
        ((guard4Bij k A.numStates).toFin (Guard4St.s3 c l r))
        ((guard4Bij k A.numStates).toFin (Guard4St.s4 c l r)) Dir5.left
        (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left])
        (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left, hbij_left]; simp)
        (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]; dsimp only [Dir5.vec]; rw [hrl])
        (by
          intro v2 d2 he2 _
          dsimp only [buildGuard4, AltPWA.ofFinBij] at he2; rw [hbij_left] at he2
          cases hof : (guard4Bij k A.numStates).ofFin v2 with
          | s4 c' l' r' =>
            rw [hof] at he2; simp only [Bool.and_eq_true, beq_iff_eq] at he2
            have heq_st : (guard4Bij k A.numStates).ofFin v2 = Guard4St.s4 c l r := by
              rw [hof, he2.1.1.1, he2.1.1.2, he2.1.2]
            exact And.intro (Eq.trans (Eq.symm (hbij_right v2))
                (congrArg (guard4Bij k A.numStates).toFin heq_st)) he2.2
          | orig _ | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s5 _ _ _ _ => rw [hof] at he2; cases he2)
      dsimp only [Dir5.vec] at hs; rw [hrl] at hs; exact hs
    have h45 : AcceptFrom (buildGuard4 A ok4 guardQ) x p
        ((guard4Bij k A.numStates).toFin (Guard4St.s4 c l r)) <->
        AcceptFrom (buildGuard4 A ok4 guardQ) x (posAdd p (0, 1))
          ((guard4Bij k A.numStates).toFin (Guard4St.s5 c l r u)) := by
      apply @acceptFrom_det_step (Fin k) (buildGuard4 A ok4 guardQ) x p _ _ Dir5.up
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left, hbij_left]; simp
      . dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]; rfl
      . intro v2 d2 he2 hl2
        dsimp only [buildGuard4, AltPWA.ofFinBij] at he2 hl2; rw [hbij_left] at he2
        cases hof : (guard4Bij k A.numStates).ofFin v2 with
        | s5 c' l' r' u' =>
          rw [hof] at he2 hl2; simp only [Bool.and_eq_true, beq_iff_eq] at he2
          have heq_st : (guard4Bij k A.numStates).ofFin v2 = Guard4St.s5 c l r u := by
            rw [hof, he2.1.1.1, he2.1.1.2, he2.1.2]; dsimp only [u]; rw [he2.2] at hl2
            exact congrArg (Guard4St.s5 c l r) hl2
          exact And.intro (Eq.trans (Eq.symm (hbij_right v2))
                (congrArg (guard4Bij k A.numStates).toFin heq_st)) he2.2
        | orig _ | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ => rw [hof] at he2; cases he2
    have h56 : AcceptFrom (buildGuard4 A ok4 guardQ) x (posAdd p (0, 1))
        ((guard4Bij k A.numStates).toFin (Guard4St.s5 c l r u)) <->
        AcceptFrom A x p (A.init c) /\ ok4 c l r u = true := by
      cases hok : ok4 c l r u
      . constructor
        . intro ha; exfalso
          have hst := (acceptFrom_iff (buildGuard4 A ok4 guardQ) x (posAdd p (0, 1))
            ((guard4Bij k A.numStates).toFin (Guard4St.s5 c l r u))).mp ha
          have hno : forall v2 d2, (buildGuard4 A ok4 guardQ).edge
              ((guard4Bij k A.numStates).toFin (Guard4St.s5 c l r u)) v2 d2 = false := by
            intro v2 d2; dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
            cases (guard4Bij k A.numStates).ofFin v2 <;> simp [hok]
          cases hq : (buildGuard4 A ok4 guardQ).quant
              ((guard4Bij k A.numStates).toFin (Guard4St.s5 c l r u))
          . have hex := hst.2; rw [hq] at hex
            cases hex with | intro v2 h2 => cases h2 with | intro d2 hd2 =>
            have he := hd2.1; rw [hno v2 d2] at he; cases he
          . have hfa := hst.2; rw [hq] at hfa
            cases hfa.1 with | intro v2 h2 => cases h2 with | intro d2 hd2 =>
            have he := hd2.1; rw [hno v2 d2] at he; cases he
        . intro h; cases h.2
      . have hs := @acceptFrom_det_step (Fin k) (buildGuard4 A ok4 guardQ) x (posAdd p (0, 1))
          ((guard4Bij k A.numStates).toFin (Guard4St.s5 c l r u))
          ((guard4Bij k A.numStates).toFin (Guard4St.orig (A.init c))) Dir5.down
          (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left])
          (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left, hbij_left]; simp [hok])
          (by dsimp only [buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
              dsimp only [Dir5.vec]; rw [hud, A.init_label])
          (by
            intro v2 d2 he2 _
            dsimp only [buildGuard4, AltPWA.ofFinBij] at he2; rw [hbij_left] at he2
            cases hof : (guard4Bij k A.numStates).ofFin v2 with
            | orig v0 =>
              rw [hof] at he2; simp only [hok, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at he2
              have heq_st : (guard4Bij k A.numStates).ofFin v2 = Guard4St.orig (A.init c) := by
                rw [hof, he2.1]
              exact And.intro (Eq.trans (Eq.symm (hbij_right v2))
                (congrArg (guard4Bij k A.numStates).toFin heq_st)) he2.2
            | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he2; cases he2)
        dsimp only [Dir5.vec] at hs; rw [hud, horig] at hs; rw [hs]
        exact Iff.intro (fun ha => And.intro ha rfl) (fun h => h.1)
    change AcceptFrom (buildGuard4 A ok4 guardQ) x p
      ((guard4Bij k A.numStates).toFin (Guard4St.s0 c)) <-> _
    rw [h01, h12, h23, h34, h45, h56]
  exact Iff.intro
    (fun ha => And.intro (fun p => ((hpoint p).mp (ha p)).1) (fun p => ((hpoint p).mp (ha p)).2))
    (fun h p => (hpoint p).mpr (And.intro (h.1 p) (h.2 p)))

/-- `buildGuard4` preserves determinism (`IsDetPWA`). -/
private theorem buildGuard4_isDet {k : Nat} (A : AltPWA (Fin k)) (hdet : IsDetPWA A)
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) (guardQ : Fin k -> Quant) :
    IsDetPWA (buildGuard4 A ok4 guardQ) := by
  have hinj : forall i j : Fin (guard4Bij k A.numStates).card,
      (guard4Bij k A.numStates).ofFin i = (guard4Bij k A.numStates).ofFin j -> i = j := by
    intro i j hij
    have h := congrArg (guard4Bij k A.numStates).toFin hij
    rw [(guard4Bij k A.numStates).right_inv, (guard4Bij k A.numStates).right_inv] at h; exact h
  intro v v1 v2 d1 d2 he1 he2
  dsimp only [buildGuard4, AltPWA.ofFinBij] at he1 he2 |-
  cases hv : (guard4Bij k A.numStates).ofFin v <;> rw [hv] at he1 he2 <;>
    cases hv1 : (guard4Bij k A.numStates).ofFin v1 <;> rw [hv1] at he1 <;>
    cases hv2 : (guard4Bij k A.numStates).ofFin v2 <;> rw [hv2] at he2
  all_goals first
    | cases he1
    | cases he2
    | (have hd := hdet _ _ _ d1 d2 he1 he2
       exact And.intro hd.1 (fun hl => hinj v1 v2 (by rw [hv1, hv2, hd.2 hl])))
    | (simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
       refine And.intro (Eq.trans he1.2 (Eq.symm he2.2)) (fun hl => hinj v1 v2 ?_)
       rw [hv1, hv2]
       first
         | (have h1 := Eq.trans he1.1 (Eq.symm he2.1); cases h1; cases hl; rfl)
         | (have h1 := Eq.trans he1.1.1 (Eq.symm he2.1.1)
            have h2 := Eq.trans he1.1.2 (Eq.symm he2.1.2)
            cases h1; cases h2; first | rfl | (cases hl; rfl))
         | (have h1 := Eq.trans he1.1.1.1 (Eq.symm he2.1.1.1)
            have h2 := Eq.trans he1.1.1.2 (Eq.symm he2.1.1.2)
            have h3 := Eq.trans he1.1.2 (Eq.symm he2.1.2)
            cases h1; cases h2; cases h3; first | rfl | (cases hl; rfl))
         | (have h1 := Eq.trans he1.1.2 (Eq.symm he2.1.2); cases h1; rfl))

/-- Lift `IsSigmaNOn` / `IsPiNOn` onto the embedded `Guard4St.orig` copy inside `buildGuard4`. -/
private theorem lift_guard4_orig {k : Nat} (A : AltPWA (Fin k))
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) (guardQ : Fin k -> Quant) :
    forall (n : Nat) (U : Fin A.numStates -> Prop),
      let liftU : Fin (buildGuard4 A ok4 guardQ).numStates -> Prop := fun idx =>
        match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => U v | _ => False
      (IsSigmaNOn A U n -> IsSigmaNOn (buildGuard4 A ok4 guardQ) liftU n) /\
      (IsPiNOn A U n -> IsPiNOn (buildGuard4 A ok4 guardQ) liftU n) := by
  intro n; induction n with
  | zero => intro _; exact And.intro (fun h => h) (fun h => h)
  | succ n ih =>
    cases n with
    | zero =>
      intro U
      constructor
      . intro hsig idx hidx
        dsimp only [buildGuard4, AltPWA.ofFinBij]
        cases hof : (guard4Bij k A.numStates).ofFin idx with
        | orig v => rw [hof] at hidx; exact hsig v hidx
        | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
          rw [hof] at hidx; exact False.elim hidx
      . intro hpi idx hidx
        dsimp only [buildGuard4, AltPWA.ofFinBij]
        cases hof : (guard4Bij k A.numStates).ofFin idx with
        | orig v => rw [hof] at hidx; exact hpi v hidx
        | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
          rw [hof] at hidx; exact False.elim hidx
    | succ n' =>
      intro U
      have hsub_eq : forall (S : Fin A.numStates -> Prop),
          (fun idx : Fin (guard4Bij k A.numStates).card =>
            (match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => U v | _ => False) /\
            Not (match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => S v | _ => False)) =
          (fun idx : Fin (guard4Bij k A.numStates).card =>
            match (guard4Bij k A.numStates).ofFin idx with
            | Guard4St.orig v => U v /\ Not (S v) | _ => False) := fun S => by
        funext idx; cases (guard4Bij k A.numStates).ofFin idx <;> simp
      have hdec_lift : forall (S : Fin A.numStates -> Prop), IsSubDecomp A U S ->
          IsSubDecomp (buildGuard4 A ok4 guardQ)
            (fun idx => match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => U v | _ => False)
            (fun idx => match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => S v | _ => False) := by
        intro S hdec
        constructor
        . intro idx hS
          cases hof : (guard4Bij k A.numStates).ofFin idx with
          | orig v => rw [hof] at hS; exact hdec.1 v hS
          | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
            rw [hof] at hS; exact False.elim hS
        . intro i1 i2 d hU1 hU2 he hns1
          dsimp only [buildGuard4, AltPWA.ofFinBij] at he
          dsimp only at hU1 hU2 hns1 |-
          cases h1 : (guard4Bij k A.numStates).ofFin i1 with
          | orig u =>
            rw [h1] at hU1 hns1 he
            cases h2 : (guard4Bij k A.numStates).ofFin i2 with
            | orig v => rw [h2] at hU2 he; exact hdec.2 u v d hU1 hU2 he hns1
            | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
              rw [h2] at hU2; exact False.elim hU2
          | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
            rw [h1] at hU1; exact False.elim hU1
      constructor
      . intro hsig; cases hsig with | intro S hS =>
        refine Exists.intro (fun idx => match (guard4Bij k A.numStates).ofFin idx with
            | Guard4St.orig v => S v | _ => False)
          (And.intro (hdec_lift S hS.1) (And.intro ?_ ?_))
        . intro idx hS'; dsimp only [buildGuard4, AltPWA.ofFinBij]
          cases hof : (guard4Bij k A.numStates).ofFin idx with
          | orig v => rw [hof] at hS'; exact hS.2.1 v hS'
          | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
            rw [hof] at hS'; exact False.elim hS'
        . change IsPiNOn (buildGuard4 A ok4 guardQ)
            (fun idx : Fin (guard4Bij k A.numStates).card =>
              (match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => U v | _ => False) /\
              Not (match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => S v | _ => False))
            (n' + 1)
          rw [hsub_eq S]; exact (ih (fun v => U v /\ Not (S v))).2 hS.2.2
      . intro hpi; cases hpi with | intro S hS =>
        refine Exists.intro (fun idx => match (guard4Bij k A.numStates).ofFin idx with
            | Guard4St.orig v => S v | _ => False)
          (And.intro (hdec_lift S hS.1) (And.intro ?_ ?_))
        . intro idx hS'; dsimp only [buildGuard4, AltPWA.ofFinBij]
          cases hof : (guard4Bij k A.numStates).ofFin idx with
          | orig v => rw [hof] at hS'; exact hS.2.1 v hS'
          | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
            rw [hof] at hS'; exact False.elim hS'
        . change IsSigmaNOn (buildGuard4 A ok4 guardQ)
            (fun idx : Fin (guard4Bij k A.numStates).card =>
              (match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => U v | _ => False) /\
              Not (match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => S v | _ => False))
            (n' + 1)
          rw [hsub_eq S]; exact (ih (fun v => U v /\ Not (S v))).1 hS.2.2

/-- `buildGuard4` with `Quant.ex` preserves `IsSigmaN`. -/
private theorem buildGuard4_isSigmaN {k n : Nat} (A : AltPWA (Fin k)) (hsig : IsSigmaN A n)
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) :
    IsSigmaN (buildGuard4 A ok4 (fun _ => Quant.ex)) n := by
  cases n with
  | zero => exact False.elim hsig
  | succ m =>
    cases m with
    | zero =>
      intro idx _; dsimp only [buildGuard4, AltPWA.ofFinBij]
      cases (guard4Bij k A.numStates).ofFin idx
      all_goals first | rfl | exact hsig _ True.intro
    | succ m' =>
      cases hsig with | intro S hS =>
      let S' : Fin (guard4Bij k A.numStates).card -> Prop := fun idx =>
        match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => S v | _ => True
      refine Exists.intro S' (And.intro ?_ (And.intro ?_ ?_))
      . refine And.intro (fun _ _ => True.intro) ?_
        intro i1 i2 d _ _ he hns1
        dsimp only [S', buildGuard4, AltPWA.ofFinBij] at he hns1 |-
        cases h1 : (guard4Bij k A.numStates).ofFin i1 <;> rw [h1] at he hns1
        all_goals first | exact False.elim (hns1 True.intro) | (
          cases h2 : (guard4Bij k A.numStates).ofFin i2 <;> rw [h2] at he
          all_goals first | cases he | exact hS.1.2 _ _ d True.intro True.intro he hns1)
      . intro idx hS'; dsimp only [S', buildGuard4, AltPWA.ofFinBij] at hS' |-
        cases h : (guard4Bij k A.numStates).ofFin idx <;> rw [h] at hS'
        all_goals first | rfl | exact hS.2.1 _ hS'
      . have hrem : (fun idx : Fin (guard4Bij k A.numStates).card => True /\ Not (S' idx)) =
            (fun idx => match (guard4Bij k A.numStates).ofFin idx with
              | Guard4St.orig v => True /\ Not (S v) | _ => False) := by
          funext idx; dsimp only [S']; cases (guard4Bij k A.numStates).ofFin idx <;> simp
        change IsPiNOn (buildGuard4 A ok4 (fun _ => Quant.ex))
          (fun idx : Fin (guard4Bij k A.numStates).card => True /\ Not (S' idx)) (m' + 1)
        rw [hrem]
        exact (lift_guard4_orig A ok4 (fun _ => Quant.ex) (m' + 1)
          (fun v => True /\ Not (S v))).2 hS.2.2

/-- `buildGuard4` with `Quant.fa` preserves `IsPiN`. -/
private theorem buildGuard4_isPiN {k n : Nat} (A : AltPWA (Fin k)) (hpi : IsPiN A n)
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) :
    IsPiN (buildGuard4 A ok4 (fun _ => Quant.fa)) n := by
  cases n with
  | zero => exact False.elim hpi
  | succ m =>
    cases m with
    | zero =>
      intro idx _; dsimp only [buildGuard4, AltPWA.ofFinBij]
      cases (guard4Bij k A.numStates).ofFin idx
      all_goals first | rfl | exact hpi _ True.intro
    | succ m' =>
      cases hpi with | intro S hS =>
      let S' : Fin (guard4Bij k A.numStates).card -> Prop := fun idx =>
        match (guard4Bij k A.numStates).ofFin idx with | Guard4St.orig v => S v | _ => True
      refine Exists.intro S' (And.intro ?_ (And.intro ?_ ?_))
      . refine And.intro (fun _ _ => True.intro) ?_
        intro i1 i2 d _ _ he hns1
        dsimp only [S', buildGuard4, AltPWA.ofFinBij] at he hns1 |-
        cases h1 : (guard4Bij k A.numStates).ofFin i1 <;> rw [h1] at he hns1
        all_goals first | exact False.elim (hns1 True.intro) | (
          cases h2 : (guard4Bij k A.numStates).ofFin i2 <;> rw [h2] at he
          all_goals first | cases he | exact hS.1.2 _ _ d True.intro True.intro he hns1)
      . intro idx hS'; dsimp only [S', buildGuard4, AltPWA.ofFinBij] at hS' |-
        cases h : (guard4Bij k A.numStates).ofFin idx <;> rw [h] at hS'
        all_goals first | rfl | exact hS.2.1 _ hS'
      . have hrem : (fun idx : Fin (guard4Bij k A.numStates).card => True /\ Not (S' idx)) =
            (fun idx => match (guard4Bij k A.numStates).ofFin idx with
              | Guard4St.orig v => True /\ Not (S v) | _ => False) := by
          funext idx; dsimp only [S']; cases (guard4Bij k A.numStates).ofFin idx <;> simp
        change IsSigmaNOn (buildGuard4 A ok4 (fun _ => Quant.fa))
          (fun idx : Fin (guard4Bij k A.numStates).card => True /\ Not (S' idx)) (m' + 1)
        rw [hrem]
        exact (lift_guard4_orig A ok4 (fun _ => Quant.fa) (m' + 1)
          (fun v => True /\ Not (S v))).1 hS.2.2

/-- Guard-symbol tag invariant for `Delta_n` path preservation in `buildGuard4`. -/
private def guard4Tag {k : Nat} (A : AltPWA (Fin k)) (a : Fin k)
    (st : Guard4St k A.numStates) : Prop :=
  match st with
  | Guard4St.orig v => v = A.init a
  | Guard4St.s0 c => c = a | Guard4St.s1 c _ => c = a | Guard4St.s2 c _ => c = a
  | Guard4St.s3 c _ _ => c = a | Guard4St.s4 c _ _ => c = a | Guard4St.s5 c _ _ _ => c = a

/-- `buildGuard4` with per-symbol quantifier `fun a => A.quant (A.init a)` preserves `IsDeltaN`. -/
private theorem buildGuard4_isDeltaN {k n : Nat} (A : AltPWA (Fin k)) (hdel : IsDeltaN A n)
    (ok4 : Fin k -> Fin k -> Fin k -> Fin k -> Bool) :
    IsDeltaN (buildGuard4 A ok4 (fun a => A.quant (A.init a))) n := by
  cases n with
  | zero => exact False.elim hdel
  | succ m =>
    cases m with
    | zero => exact buildGuard4_isDet A hdel ok4 (fun a => A.quant (A.init a))
    | succ m' =>
      intro a path hsp
      have hbij_left := (guard4Bij k A.numStates).left_inv
      have hbij_right := (guard4Bij k A.numStates).right_inv
      let G := buildGuard4 A ok4 (fun a => A.quant (A.init a))
      have hq_tag : forall idx : Fin G.numStates,
          guard4Tag A a ((guard4Bij k A.numStates).ofFin idx) -> G.quant idx = A.quant (A.init a) := by
        intro idx ht; dsimp only [G, buildGuard4, AltPWA.ofFinBij]
        cases hof : (guard4Bij k A.numStates).ofFin idx <;> (dsimp only [guard4Tag] at ht; rw [hof] at ht)
        all_goals rw [ht]
      have hstep_tag : forall (uIdx nxt : Fin G.numStates) (d : Dir5),
          guard4Tag A a ((guard4Bij k A.numStates).ofFin uIdx) ->
          (match (guard4Bij k A.numStates).ofFin uIdx with | Guard4St.orig _ => False | _ => True) ->
          G.edge uIdx nxt d = true ->
          guard4Tag A a ((guard4Bij k A.numStates).ofFin nxt) := by
        intro uIdx nxt d ht hnotOrig he
        dsimp only [G, buildGuard4, AltPWA.ofFinBij] at he
        cases h1 : (guard4Bij k A.numStates).ofFin uIdx <;> rw [h1] at ht hnotOrig he
        all_goals first | exact False.elim hnotOrig | (
          cases h2 : (guard4Bij k A.numStates).ofFin nxt <;> rw [h2] at he
          all_goals first | cases he | (
            dsimp only [guard4Tag] at ht |-
            simp only [Bool.and_eq_true, beq_iff_eq] at he
            first
              | exact Eq.trans he.1 ht
              | exact Eq.trans he.1.1 ht
              | exact Eq.trans he.1.1.1 ht
              | (rw [Eq.symm ht]; exact he.1.2)))
      have horig_path : forall (u : Fin A.numStates) (p : List (Fin G.numStates)),
          StatePath G ((guard4Bij k A.numStates).toFin (Guard4St.orig u) :: p) ->
          exists pA : List (Fin A.numStates),
            StatePath A (u :: pA) /\
            countQuantBlocks G ((guard4Bij k A.numStates).toFin (Guard4St.orig u) :: p) =
            countQuantBlocks A (u :: pA) := by
        intro u p; induction p generalizing u with
        | nil => intro _; exact Exists.intro [] (And.intro (StatePath.single u) rfl)
        | cons nxt rest ihr =>
          intro hpath; cases hpath with
          | cons _ _ d _ he hrest =>
            dsimp only [G, buildGuard4, AltPWA.ofFinBij] at he; rw [hbij_left] at he
            cases hof : (guard4Bij k A.numStates).ofFin nxt with
            | orig v =>
              rw [hof] at he
              have hnxt : nxt = (guard4Bij k A.numStates).toFin (Guard4St.orig v) :=
                Eq.trans (Eq.symm (hbij_right nxt)) (congrArg (guard4Bij k A.numStates).toFin hof)
              rw [hnxt] at hrest |-
              cases ihr v hrest with | intro pA hpA =>
              refine Exists.intro (v :: pA) (And.intro (StatePath.cons u v d pA he hpA.1) ?_)
              have hqu : G.quant ((guard4Bij k A.numStates).toFin (Guard4St.orig u)) = A.quant u := by
                dsimp only [G, buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
              have hqv : G.quant ((guard4Bij k A.numStates).toFin (Guard4St.orig v)) = A.quant v := by
                dsimp only [G, buildGuard4, AltPWA.ofFinBij]; rw [hbij_left]
              simp only [countQuantBlocks, hqu, hqv]; rw [hpA.2]
            | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ => rw [hof] at he; cases he
      have hguard_path : forall (uIdx : Fin G.numStates) (p : List (Fin G.numStates)),
          guard4Tag A a ((guard4Bij k A.numStates).ofFin uIdx) ->
          StatePath G (uIdx :: p) -> countQuantBlocks G (uIdx :: p) <= m' + 1 := by
        intro uIdx p; induction p generalizing uIdx with
        | nil => intro _ _; simp [countQuantBlocks]
        | cons nxt rest ihr =>
          intro ht hpath
          cases hof : (guard4Bij k A.numStates).ofFin uIdx with
          | orig v =>
            dsimp only [guard4Tag] at ht; rw [hof] at ht
            have hv : v = A.init a := ht
            have hu : uIdx = (guard4Bij k A.numStates).toFin (Guard4St.orig (A.init a)) := by
              have h1 : (guard4Bij k A.numStates).ofFin uIdx = Guard4St.orig (A.init a) := by
                rw [hof, hv]
              have h2 := congrArg (guard4Bij k A.numStates).toFin h1
              exact Eq.trans (Eq.symm (hbij_right uIdx)) h2
            rw [hu] at hpath |-
            cases horig_path (A.init a) (nxt :: rest) hpath with
            | intro pA hpA => rw [hpA.2]; exact hdel a pA hpA.1
          | s0 _ | s1 _ _ | s2 _ _ | s3 _ _ _ | s4 _ _ _ | s5 _ _ _ _ =>
            cases hpath with
            | cons _ _ d _ he hrest =>
              have hnt := hstep_tag uIdx nxt d ht (by rw [hof]; exact True.intro) he
              have hq1 := hq_tag uIdx ht; have hq2 := hq_tag nxt hnt
              simp only [countQuantBlocks, hq1, hq2, ite_true, Nat.zero_add]
              exact ihr nxt hnt hrest
      exact hguard_path ((guard4Bij k A.numStates).toFin (Guard4St.s0 a)) path
        (by dsimp only [guard4Tag]; rw [hbij_left]) hsp

/-- Lemma 15 for `Sigma_n` (Hellouin de Menibus and Perrotin, STACS 2025): intersecting a
`Sigma_n` subshift with any four-neighbor (in particular nearest-neighbor) SFT preserves `Sigma_n`. -/
theorem lemma15_local4_inter_sigmaN {k n : Nat} {X Y : Config2D (Fin k) -> Prop}
    (hX : InSigmaN n X) (hY : IsLocal4SFT2D Y) :
    InSigmaN n (fun x => X x /\ Y x) := by
  cases hX with | intro A hA => cases hY with | intro ok4 hok =>
  refine Exists.intro (buildGuard4 A ok4 (fun _ => Quant.ex))
    (And.intro (buildGuard4_isSigmaN A hA.1 ok4) ?_)
  intro x; dsimp only; rw [buildGuard4_accepts, hA.2 x, hok x]

/-- Lemma 15 for `Pi_n`: intersecting a `Pi_n` subshift with any four-neighbor SFT preserves `Pi_n`. -/
theorem lemma15_local4_inter_piN {k n : Nat} {X Y : Config2D (Fin k) -> Prop}
    (hX : InPiN n X) (hY : IsLocal4SFT2D Y) :
    InPiN n (fun x => X x /\ Y x) := by
  cases hX with | intro A hA => cases hY with | intro ok4 hok =>
  refine Exists.intro (buildGuard4 A ok4 (fun _ => Quant.fa))
    (And.intro (buildGuard4_isPiN A hA.1 ok4) ?_)
  intro x; dsimp only; rw [buildGuard4_accepts, hA.2 x, hok x]

/-- Lemma 15 for `Delta_n`: intersecting a `Delta_n` subshift with any four-neighbor SFT preserves `Delta_n`. -/
theorem lemma15_local4_inter_deltaN {k n : Nat} {X Y : Config2D (Fin k) -> Prop}
    (hX : InDeltaN n X) (hY : IsLocal4SFT2D Y) :
    InDeltaN n (fun x => X x /\ Y x) := by
  cases hX with | intro A hA => cases hY with | intro ok4 hok =>
  refine Exists.intro (buildGuard4 A ok4 (fun a => A.quant (A.init a)))
    (And.intro (buildGuard4_isDeltaN A hA.1 ok4) ?_)
  intro x; dsimp only; rw [buildGuard4_accepts, hA.2 x, hok x]

/-- Lemma 15 specialized to `Sigma_1` subshifts and four-neighbor SFTs. -/
theorem lemma15_local4_inter_sigma1 {k : Nat} {X Y : Config2D (Fin k) -> Prop}
    (hX : InSigma1 X) (hY : IsLocal4SFT2D Y) :
    InSigma1 (fun x => X x /\ Y x) := by
  cases hX with | intro A hA =>
  have h1 : InSigmaN 1 X := Exists.intro A (And.intro (fun v _ => hA.1 v) hA.2)
  cases lemma15_local4_inter_sigmaN h1 hY with
  | intro B hB => exact Exists.intro B (And.intro (fun v => hB.1 v True.intro) hB.2)

/-- Lemma 15 specialized to `Pi_1` subshifts and four-neighbor SFTs. -/
theorem lemma15_local4_inter_pi1 {k : Nat} {X Y : Config2D (Fin k) -> Prop}
    (hX : InPi1 X) (hY : IsLocal4SFT2D Y) :
    InPi1 (fun x => X x /\ Y x) := by
  cases hX with | intro A hA =>
  have h1 : InPiN 1 X := Exists.intro A (And.intro (fun v _ => hA.1 v) hA.2)
  cases lemma15_local4_inter_piN h1 hY with
  | intro B hB => exact Exists.intro B (And.intro (fun v => hB.1 v True.intro) hB.2)

/-- Lemma 15 specialized to `Delta_1` deterministic subshifts and nearest-neighbor SFTs. -/
theorem lemma15_nnsft_inter_delta1 {k : Nat} {X Y : Config2D (Fin k) -> Prop}
    (hX : InDelta1 X) (hY : IsNNSFT2D Y) :
    InDelta1 (fun x => X x /\ Y x) :=
  @lemma15_local4_inter_deltaN k 1 X Y hX (isNNSFT2D_implies_isLocal4SFT2D hY)

/-! ## Section 8: Proposition 6 (`SFT < Delta_1 <= Alt`, Self-Contained Witness) -/

/-- Every four-neighbor SFT over `Fin k` is accepted by a deterministic PWA. -/
theorem local4SFT_subset_delta1 {k : Nat} {Y : Config2D (Fin k) -> Prop}
    (hY : IsLocal4SFT2D Y) : InDelta1 Y := by
  let Afull : AltPWA (Fin k) :=
    { numStates := k, label := fun a => a, quant := fun _ => Quant.ex,
      init := fun a => a, init_label := fun _ => rfl,
      edge := fun u v d => (u == v) && (d == Dir5.stay) }
  have hfull_det : IsDetPWA Afull := by
    intro v v1 v2 d1 d2 h1 h2
    simp only [Afull, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact And.intro (Eq.trans h1.2 (Eq.symm h2.2)) (fun _ => Eq.trans (Eq.symm h1.1) h2.1)
  have hfull_acc : InDeltaN 1 (fun _ : Config2D (Fin k) => True) := by
    refine Exists.intro Afull (And.intro hfull_det (fun x => Iff.intro (fun _ p => ?_) (fun _ => True.intro)))
    apply acceptFrom_coind (fun q v => v = x q) _ rfl
    intro q v hv
    refine And.intro hv (Exists.intro v (Exists.intro Dir5.stay (And.intro (by simp [Afull]) ?_)))
    rw [Dir5.vec, posAdd_zero]; exact hv
  cases @lemma15_local4_inter_deltaN k 1 _ Y hfull_acc hY with
  | intro B hB =>
    refine Exists.intro B (And.intro hB.1 (fun x =>
      Iff.trans (Iff.intro (fun hy => And.intro True.intro hy) (fun h => h.2)) (hB.2 x)))

/-- Every nearest-neighbor SFT over `Fin k` lies in `Delta_1`. -/
theorem nnsft_subset_delta1 {k : Nat} {Y : Config2D (Fin k) -> Prop}
    (hY : IsNNSFT2D Y) : InDelta1 Y :=
  local4SFT_subset_delta1 (isNNSFT2D_implies_isLocal4SFT2D hY)

/-- The even-runs-of-ones two-dimensional binary subshift `X_even1s`: no horizontal finite
block `0 1^(2m+1) 0` of odd length occurs on any row. -/
def EvenRunsSubshift (x : Config2D (Fin 2)) : Prop :=
  forall (i j : Int) (m : Nat),
    x (i, j) = Fin.mk 0 (by omega) ->
    (forall t : Nat, t < 2 * m + 1 -> x (i + 1 + (t : Int), j) = Fin.mk 1 (by omega)) ->
    Not (x (i + 1 + ((2 * m + 1 : Nat) : Int), j) = Fin.mk 0 (by omega))

/-- Five-state deterministic PWA recognizing `EvenRunsSubshift`:
state `0` = `init0`, `1` = `init1` (self-loop), `2` = `ok0` (self-loop),
`3` = `odd1` (label `1`), `4` = `even1` (label `1`). -/
def evenRunsPWA : AltPWA (Fin 2) where
  numStates := 5
  label := fun v =>
    match v.1 with
    | 0 => Fin.mk 0 (by omega) | 1 => Fin.mk 1 (by omega)
    | 2 => Fin.mk 0 (by omega) | 3 => Fin.mk 1 (by omega) | _ => Fin.mk 1 (by omega)
  quant := fun _ => Quant.ex
  init := fun a => if a.1 = 0 then Fin.mk 0 (by omega) else Fin.mk 1 (by omega)
  init_label := by
    intro a; cases a with | mk v hv =>
    have hc : v = 0 \/ v = 1 := by omega
    cases hc with | inl h0 => subst h0; rfl | inr h1 => subst h1; rfl
  edge := fun u v d =>
    match u.1, v.1, d with
    | 1, 1, Dir5.stay => true | 2, 2, Dir5.stay => true
    | 0, 2, Dir5.right => true | 0, 3, Dir5.right => true
    | 3, 4, Dir5.right => true | 4, 2, Dir5.right => true | 4, 3, Dir5.right => true
    | _, _, _ => false

/-- `evenRunsPWA` is deterministic (`IsDetPWA`), certified by `isDetPWABool`. -/
theorem evenRunsPWA_isDet : IsDetPWA evenRunsPWA :=
  isDetPWA_of_bool evenRunsPWA (by decide)

/-- Helper: extracting the unique outgoing edge from state `3` (`odd1`) in `evenRunsPWA`. -/
private theorem evenRuns_step_odd (x : Config2D (Fin 2)) (i j : Int)
    (ha : AcceptFrom evenRunsPWA x (i, j) (Fin.mk 3 (by decide))) :
    AcceptFrom evenRunsPWA x (i + 1, j) (Fin.mk 4 (by decide)) := by
  have hst := (acceptFrom_iff evenRunsPWA x (i, j) (Fin.mk 3 (by decide))).mp ha
  cases hst.2 with | intro v' hv' => cases hv' with | intro d hd =>
  cases v' with | mk w hw =>
  have h1 := hd.1
  cases d <;> simp [evenRunsPWA] at h1
  have hw4 : w = 4 := by
    have hw5 : w < 5 := hw
    cases w with
    | zero => simp at h1 | succ w1 => cases w1 with
    | zero => simp at h1 | succ w2 => cases w2 with
    | zero => simp at h1 | succ w3 => cases w3 with
    | zero => simp at h1 | succ w4 => cases w4 with | zero => rfl | succ _ => omega
  subst hw4
  have hn := hd.2; simp only [Dir5.vec, posAdd, Int.add_zero] at hn; exact hn

/-- Helper: extracting the unique `1`-labeled outgoing edge from state `4` (`even1`). -/
private theorem evenRuns_step_even (x : Config2D (Fin 2)) (i j : Int)
    (ha : AcceptFrom evenRunsPWA x (i, j) (Fin.mk 4 (by decide)))
    (hx1 : x (i + 1, j) = Fin.mk 1 (by decide)) :
    AcceptFrom evenRunsPWA x (i + 1, j) (Fin.mk 3 (by decide)) := by
  have hst := (acceptFrom_iff evenRunsPWA x (i, j) (Fin.mk 4 (by decide))).mp ha
  cases hst.2 with | intro v' hv' => cases hv' with | intro d hd =>
  cases v' with | mk w hw =>
  have h1 := hd.1; cases d <;> simp [evenRunsPWA] at h1
  have h23 : w = 2 \/ w = 3 := by
    have hw5 : w < 5 := hw
    cases w with
    | zero => simp at h1 | succ w1 => cases w1 with
    | zero => simp at h1 | succ w2 => cases w2 with
    | zero => exact Or.inl rfl | succ w3 => cases w3 with
    | zero => exact Or.inr rfl | succ w4 => cases w4 with | zero => simp at h1 | succ _ => omega
  cases h23 with
  | inl hw2 =>
    subst hw2; have hn := hd.2; simp only [Dir5.vec, posAdd, Int.add_zero] at hn
    have hl := ((acceptFrom_iff evenRunsPWA x (i + 1, j) (Fin.mk 2 (by decide))).mp hn).1
    rw [hx1] at hl; cases hl
  | inr hw3 =>
    subst hw3; have hn := hd.2; simp only [Dir5.vec, posAdd, Int.add_zero] at hn; exact hn

/-- `EvenRunsSubshift` is accepted by `evenRunsPWA`, hence lies in `Delta_1`. -/
theorem evenRunsSubshift_in_delta1 : InDelta1 EvenRunsSubshift := by
  refine Exists.intro evenRunsPWA (And.intro evenRunsPWA_isDet ?_)
  intro x
  let s0 : Fin 5 := Fin.mk 0 (by omega); let s1 : Fin 5 := Fin.mk 1 (by omega)
  let s2 : Fin 5 := Fin.mk 2 (by omega); let s3 : Fin 5 := Fin.mk 3 (by omega)
  let s4 : Fin 5 := Fin.mk 4 (by omega)
  constructor
  . intro heven p; cases p with | mk i j =>
    cases hval : x (i, j) with | mk b hb =>
    have hbc : b = 0 \/ b = 1 := by omega
    cases hbc with
    | inl hb0 =>
      subst hb0
      change AcceptFrom evenRunsPWA x (i, j) s0
      let Inv : Pos -> Fin 5 -> Prop := fun q v =>
        (v = s0 /\ q = (i, j) /\ x (i, j) = Fin.mk 0 (by omega)) \/
        (v = s2 /\ x q = Fin.mk 0 (by omega)) \/
        (v = s3 /\ exists m : Nat, q = (i + 1 + ((2 * m : Nat) : Int), j) /\
          forall t : Nat, t <= 2 * m -> x (i + 1 + (t : Int), j) = Fin.mk 1 (by omega)) \/
        (v = s4 /\ exists m : Nat, q = (i + 1 + ((2 * m + 1 : Nat) : Int), j) /\
          forall t : Nat, t <= 2 * m + 1 -> x (i + 1 + (t : Int), j) = Fin.mk 1 (by omega))
      apply acceptFrom_coind Inv _ (Or.inl (And.intro rfl (And.intro rfl hval)))
      intro q v hinv
      cases hinv with
      | inl h0 =>
        have hv := h0.1; have hq := h0.2.1; have hx0 := h0.2.2; subst hv; subst hq
        refine And.intro (Eq.symm hx0) ?_
        cases hn : x (i + 1, j) with | mk bn hbn =>
        have hbnc : bn = 0 \/ bn = 1 := by omega
        cases hbnc with
        | inl hbn0 =>
          subst hbn0
          refine Exists.intro s2 (Exists.intro Dir5.right (And.intro rfl ?_))
          simp only [Dir5.vec, posAdd, Int.add_zero]; exact Or.inr (Or.inl (And.intro rfl hn))
        | inr hbn1 =>
          subst hbn1
          refine Exists.intro s3 (Exists.intro Dir5.right (And.intro rfl ?_))
          simp only [Dir5.vec, posAdd, Int.add_zero]
          refine Or.inr (Or.inr (Or.inl (And.intro rfl (Exists.intro 0 (And.intro ?_ ?_)))))
          . simp only [Nat.mul_zero, Int.ofNat_zero, Int.add_zero]
          . intro t ht
            have ht0 : t = 0 := by omega
            rw [ht0]
            simp only [Int.ofNat_zero, Int.add_zero]
            exact hn
      | inr hr1 =>
        cases hr1 with
        | inl h2 =>
          have hv := h2.1; have hx0 := h2.2; subst hv
          refine And.intro (Eq.symm hx0) (Exists.intro s2 (Exists.intro Dir5.stay (And.intro rfl ?_)))
          rw [Dir5.vec, posAdd_zero]; exact Or.inr (Or.inl (And.intro rfl hx0))
        | inr hr2 =>
          cases hr2 with
          | inl h3 =>
            have hv := h3.1; subst hv
            cases h3.2 with | intro m hm =>
            have hq := hm.1; have hones := hm.2; subst hq
            refine And.intro (Eq.symm (hones (2 * m) (Nat.le_refl _))) ?_
            have hnext1 : x (i + 1 + ((2 * m + 1 : Nat) : Int), j) = Fin.mk 1 (by omega) := by
              have hnot0 := heven i j m hval (fun t ht => hones t (by omega))
              cases hn : x (i + 1 + ((2 * m + 1 : Nat) : Int), j) with | mk bn hbn =>
              have hbnc : bn = 0 \/ bn = 1 := by omega
              cases hbnc with | inl h0 => subst h0; exact False.elim (hnot0 hn) | inr h1 => subst h1; rfl
            refine Exists.intro s4 (Exists.intro Dir5.right (And.intro rfl ?_))
            have hpos : posAdd (i + 1 + ((2 * m : Nat) : Int), j) Dir5.right.vec =
                (i + 1 + ((2 * m + 1 : Nat) : Int), j) := by
              simp only [Dir5.vec, posAdd, Prod.mk.injEq]; omega
            rw [hpos]
            refine Or.inr (Or.inr (Or.inr (And.intro rfl (Exists.intro m (And.intro rfl ?_)))))
            intro t ht
            by_cases hlt : t <= 2 * m
            . exact hones t hlt
            . have hteq : t = 2 * m + 1 := by omega
              rw [hteq]
              exact hnext1
          | inr h4 =>
            have hv := h4.1; subst hv
            cases h4.2 with | intro m hm =>
            have hq := hm.1; have hones := hm.2; subst hq
            refine And.intro (Eq.symm (hones (2 * m + 1) (Nat.le_refl _))) ?_
            have hpos : posAdd (i + 1 + ((2 * m + 1 : Nat) : Int), j) Dir5.right.vec =
                (i + 1 + ((2 * (m + 1) : Nat) : Int), j) := by
              simp only [Dir5.vec, posAdd, Prod.mk.injEq]; omega
            cases hn : x (i + 1 + ((2 * (m + 1) : Nat) : Int), j) with | mk bn hbn =>
            have hbnc : bn = 0 \/ bn = 1 := by omega
            cases hbnc with
            | inl hbn0 =>
              subst hbn0
              refine Exists.intro s2 (Exists.intro Dir5.right (And.intro rfl ?_))
              rw [hpos]; exact Or.inr (Or.inl (And.intro rfl hn))
            | inr hbn1 =>
              subst hbn1
              refine Exists.intro s3 (Exists.intro Dir5.right (And.intro rfl ?_))
              rw [hpos]
              refine Or.inr (Or.inr (Or.inl (And.intro rfl (Exists.intro (m + 1) (And.intro rfl ?_)))))
              intro t ht
              by_cases hlt : t <= 2 * m + 1
              . exact hones t hlt
              . have hteq : t = 2 * (m + 1) := by omega
                rw [hteq]
                exact hn
    | inr hb1 =>
      subst hb1
      change AcceptFrom evenRunsPWA x (i, j) s1
      apply acceptFrom_coind (fun q v => q = (i, j) /\ v = s1) _ (And.intro rfl rfl)
      intro q v hqv; have hq := hqv.1; have hv := hqv.2; subst hq; subst hv
      refine And.intro (Eq.symm hval) (Exists.intro s1 (Exists.intro Dir5.stay (And.intro rfl ?_)))
      rw [Dir5.vec, posAdd_zero]; exact And.intro rfl rfl
  . intro hacc i j m hx0 hones hnext0
    have ha0 : AcceptFrom evenRunsPWA x (i, j) s0 := by
      have h := hacc (i, j); have hinit : evenRunsPWA.init (x (i, j)) = s0 := by rw [hx0]; rfl
      rw [hinit] at h; exact h
    have ha_start : AcceptFrom evenRunsPWA x (i + 1, j) s3 := by
      have hst := (acceptFrom_iff evenRunsPWA x (i, j) s0).mp ha0
      cases hst.2 with | intro v' hv' => cases hv' with | intro d hd =>
      cases v' with | mk w hw =>
      have h1 := hd.1; cases d <;> simp [evenRunsPWA, s0] at h1
      have h23 : w = 2 \/ w = 3 := by
        have hw5 : w < 5 := hw
        cases w with
        | zero => simp at h1 | succ w1 => cases w1 with
        | zero => simp at h1 | succ w2 => cases w2 with
        | zero => exact Or.inl rfl | succ w3 => cases w3 with
        | zero => exact Or.inr rfl | succ w4 => cases w4 with | zero => simp at h1 | succ _ => omega
      cases h23 with
      | inl hw2 =>
        subst hw2; have hn := hd.2; simp only [Dir5.vec, posAdd, Int.add_zero] at hn
        have hl := ((acceptFrom_iff evenRunsPWA x (i + 1, j) s2).mp hn).1
        have h1x := hones 0 (by omega); simp only [Int.ofNat_zero, Int.add_zero] at h1x
        rw [h1x] at hl; cases hl
      | inr hw3 => subst hw3; have hn := hd.2; simp only [Dir5.vec, posAdd, Int.add_zero] at hn; exact hn
    have hind : forall k : Nat, k <= m ->
        AcceptFrom evenRunsPWA x (i + 1 + ((2 * k : Nat) : Int), j) s3 := by
      intro k; induction k with
      | zero => intro _; simp only [Nat.mul_zero, Int.ofNat_zero, Int.add_zero]; exact ha_start
      | succ k' ihk =>
        intro hle
        have h4 := evenRuns_step_odd x (i + 1 + ((2 * k' : Nat) : Int)) j (ihk (by omega))
        have hpos1 : (i + 1 + ((2 * k' : Nat) : Int) + 1) =
            i + 1 + ((2 * k' + 1 : Nat) : Int) := by omega
        rw [hpos1] at h4
        have hpos2 : i + 1 + ((2 * k' + 1 : Nat) : Int) + 1 =
            i + 1 + ((2 * (k' + 1) : Nat) : Int) := by omega
        have h1at : x (i + 1 + ((2 * k' + 1 : Nat) : Int) + 1, j) = Fin.mk 1 (by omega) := by
          rw [hpos2]; exact hones (2 * (k' + 1)) (by omega)
        have h3 := evenRuns_step_even x (i + 1 + ((2 * k' + 1 : Nat) : Int)) j h4 h1at
        rw [hpos2] at h3; exact h3
    have ha_end := evenRuns_step_odd x (i + 1 + ((2 * m : Nat) : Int)) j (hind m (Nat.le_refl m))
    have hlab := ((acceptFrom_iff evenRunsPWA x _ s4).mp ha_end).1
    have hpos : i + 1 + ((2 * m : Nat) : Int) + 1 = i + 1 + ((2 * m + 1 : Nat) : Int) := by omega
    rw [hpos, hnext0] at hlab; cases hlab

/-- Maximum horizontal radius of a finite list of patterns. -/
private def maxPatXRadius {Sigma : Type} : List (Pattern2D Sigma) -> Nat
  | [] => 0
  | pat :: rest => max (pat.supp.foldl (fun acc p => max acc p.1.natAbs) 0) (maxPatXRadius rest)

/-- Every relative position in every pattern of `F` has `p.1.natAbs <= maxPatXRadius F`. -/
private theorem pat_x_le_maxPatXRadius {Sigma : Type} :
    forall (F : List (Pattern2D Sigma)) (pat : Pattern2D Sigma) (p : Pos),
      Membership.mem F pat -> Membership.mem pat.supp p -> p.1.natAbs <= maxPatXRadius F := by
  have hfold : forall (L : List Pos) (acc : Nat) (p : Pos),
      Membership.mem L p -> p.1.natAbs <= L.foldl (fun a q => max a q.1.natAbs) acc := by
    intro L; induction L with
    | nil => intro _ _ h; cases h
    | cons q qs ih =>
      intro acc p hp; simp only [List.foldl_cons]
      have hmono : forall (M : List Pos) (a b : Nat),
          a <= b -> a <= M.foldl (fun c r => max c r.1.natAbs) b := by
        intro M; induction M with
        | nil => intro a b hab; exact hab
        | cons r rs ihm =>
          intro a b hab; simp only [List.foldl_cons]
          exact ihm a (max b r.1.natAbs) (Nat.le_trans hab (Nat.le_max_left _ _))
      rw [List.mem_cons] at hp
      cases hp with
      | inl hpq => subst hpq; exact hmono qs p.1.natAbs (max acc p.1.natAbs) (Nat.le_max_right _ _)
      | inr hps => exact ih (max acc q.1.natAbs) p hps
  intro F; induction F with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro pat p hpat hp; simp only [maxPatXRadius]; rw [List.mem_cons] at hpat
    cases hpat with
    | inl hhd => subst hhd; exact Nat.le_trans (hfold pat.supp 0 p hp) (Nat.le_max_left _ _)
    | inr htl => exact Nat.le_trans (ih pat p htl hp) (Nat.le_max_right _ _)

/-- `EvenRunsSubshift` is not a two-dimensional SFT (for any finite list of forbidden patterns). -/
theorem evenRunsSubshift_not_isSFT2D : Not (IsSFT2D EvenRunsSubshift) := by
  intro hF; cases hF with | intro F hF =>
  let R : Nat := maxPatXRadius F; let N : Nat := 2 * R + 3
  let xBad : Config2D (Fin 2) := fun p =>
    if 1 <= p.1 /\ p.1 <= (N : Int) then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
  let xRight : Config2D (Fin 2) := fun p =>
    if 1 <= p.1 then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
  let xLeft : Config2D (Fin 2) := fun p =>
    if p.1 <= (N : Int) then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
  have hRight_in : EvenRunsSubshift xRight := by
    intro i j m hx0 hones hnext0
    dsimp only [xRight] at hx0 hnext0
    have hi : Not (1 <= i) := fun h => by simp only [h, ite_true] at hx0; cases hx0
    have h1 := hones 0 (by omega); dsimp only [xRight] at h1
    have hi1 : 1 <= i + 1 + ((0 : Nat) : Int) := by
      by_cases h : 1 <= i + 1 + ((0 : Nat) : Int)
      . exact h
      . simp only [h, ite_false] at h1; cases h1
    have hge : 1 <= i + 1 + ((2 * m + 1 : Nat) : Int) := by omega
    simp only [hge, ite_true] at hnext0; cases hnext0
  have hLeft_in : EvenRunsSubshift xLeft := by
    intro i j m hx0 hones _
    dsimp only [xLeft] at hx0
    have hi : Not (i <= (N : Int)) := fun h => by simp only [h, ite_true] at hx0; cases hx0
    have h1 := hones 0 (by omega); dsimp only [xLeft] at h1
    have hnot : Not (i + 1 + ((0 : Nat) : Int) <= (N : Int)) := by omega
    simp only [hnot, ite_false] at h1; cases h1
  have hBad_forb : ForbList2D F xBad := by
    intro pat hpat happ; cases happ with | intro off hoff =>
    by_cases hmid : off.1 <= (R : Int) + 1
    . apply (hF xRight).mp hRight_in pat hpat
      refine Exists.intro off (fun p hp => ?_)
      have hrad := pat_x_le_maxPatXRadius F pat p hpat hp
      have hleN : off.1 + p.1 <= (N : Int) := by dsimp only [N, R] at *; omega
      have hagree : xRight (posAdd off p) = xBad (posAdd off p) := by
        dsimp only [xRight, xBad, posAdd]
        by_cases hge1 : 1 <= off.1 + p.1
        . simp only [hge1, hleN, and_self, ite_true]
        . simp only [hge1, false_and, ite_false]
      rw [hagree]; exact hoff p hp
    . apply (hF xLeft).mp hLeft_in pat hpat
      refine Exists.intro off (fun p hp => ?_)
      have hrad := pat_x_le_maxPatXRadius F pat p hpat hp
      have hge1 : 1 <= off.1 + p.1 := by dsimp only [R] at *; omega
      have hagree : xLeft (posAdd off p) = xBad (posAdd off p) := by
        dsimp only [xLeft, xBad, posAdd]
        by_cases hleN : off.1 + p.1 <= (N : Int)
        . simp only [hge1, hleN, and_self, ite_true]
        . simp only [hleN, and_false, ite_false]
      rw [hagree]; exact hoff p hp
  have hBad_in : EvenRunsSubshift xBad := (hF xBad).mpr hBad_forb
  apply hBad_in 0 0 (R + 1)
  . dsimp only [xBad]; simp
  . intro t ht; dsimp only [xBad, N]
    have h1 : 1 <= (0 : Int) + 1 + (t : Int) /\
        (0 : Int) + 1 + (t : Int) <= ((2 * R + 3 : Nat) : Int) := by omega
    simp only [h1.1, h1.2, and_self, ite_true]
  . dsimp only [xBad, N]
    have hnot : Not (1 <= (0 : Int) + 1 + ((2 * (R + 1) + 1 : Nat) : Int) /\
        (0 : Int) + 1 + ((2 * (R + 1) + 1 : Nat) : Int) <= ((2 * R + 3 : Nat) : Int)) := by omega
    simp only [hnot, ite_false]

/-- Proposition 6 (Hellouin de Menibus and Perrotin, STACS 2025, self-contained):
nearest-neighbor (and four-neighbor) SFTs are strictly contained in `Delta_1`, which is
contained in `Alt`. -/
theorem prop6_sft_strict_sub_delta1 :
    (forall {k : Nat} (Y : Config2D (Fin k) -> Prop), IsNNSFT2D Y -> InDelta1 Y) /\
    (exists X : Config2D (Fin 2) -> Prop, InDelta1 X /\ Not (IsSFT2D X)) /\
    (forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InAlt X) := by
  refine And.intro (fun Y hY => nnsft_subset_delta1 hY) (And.intro ?_ ?_)
  . exact Exists.intro EvenRunsSubshift (And.intro evenRunsSubshift_in_delta1 evenRunsSubshift_not_isSFT2D)
  . intro Sigma X hX; cases hX with | intro A hA => exact Exists.intro A hA.2

end PNP.HellouinP25PlaneWalkingCore
