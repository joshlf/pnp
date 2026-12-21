/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Order Ideals over `N^d_omega`, Canonical Decompositions, and Thinness Core

This module provides a self-contained, standalone Lean 4 foundation for Sections 2 and 3.1 of:
- Sylvain Schmitz and Lia Schutze,
  *"On the Length of Strongly Monotone Descending Chains over N^d"*,
  *51st International Colloquium on Automata, Languages, and Programming (ICALP 2024)*,
  LIPIcs Vol. 297, Article 153 (`doi:10.4230/LIPIcs.ICALP.2024.153`, `arXiv:2310.02847v2`).

## Contents

1. **Extended Naturals `NatOmega` and Coordinate Vectors (Section 1):**
   - `NatOmega`, pointwise order `NatOmega.le`, `NatOmega.min`, vectors `Vec d := Fin d -> Nat`,
     order ideals `Ideal d := Fin d -> NatOmega`, computable `DecidableEq`, finite/infinite
     coordinate counts `Ideal.dim` and `Ideal.fdim`, and the order-ideal norm `Ideal.norm`.
   - Fundamental ideal characterizations: downward closure, directedness, irreducibility,
     inclusion-order equivalence (`ideal_subset_iff_le`), intersection (`ideal_inf_mem_iff`),
     and complement (`ideal_not_mem_iff`).
2. **Canonical Ideal Decompositions of Downwards-Closed Sets (Section 2):**
   - `IsDownwardClosed`, `IsUpwardClosed`, `IsMinimal`, well-founded minimal-element existence
     (`exists_minimal_le`), `DCSet.denote`, `IsCanonicalDecomp`, `dcset_denote_subset_iff`,
     `canonical_ext`, `canonicalize`, `DCSet.inter`, `DCSet.complFilter`, and `DCSet.complBasis`.
3. **Control Functions and Inductive Bounds `N_i`, `L_i` (Section 3):**
   - `IsControl`, `iterNat`, inductive sequences `thinN`, `thinL`, `thinProd` (Equations (3)-(4)),
     and monotonicity (`remark3_1_NL_mono`, Remark 3.1).
4. **Thin Order Ideals and Cardinality Bounds (Section 4):**
   - Definition 3.2 (`IsThin`), equivalent ordered-list characterization (`IsThinList`),
     monotonicity under equal-dimension inclusion (`isThin_of_le_of_dim_eq`), explicit finite
     enumeration (`thinCodes`, `allThinIdeals`), and Remark 3.3 (`remark3_3_thin_fdim_card`,
     `remark3_3_all_thin_card`: `|Idl_thin(N^d)| <= 1 + L_d`).
5. **Exact Low-Dimensional Boundaries `d = 0` and `d = 1` (Section 5):**
   - Exact formulas `thinL_zero_dim_eq` (`L_0 + 1 = 1`), `thinL_one_dim_eq` (`L_1 + 1 = g n0 + 2`),
     and linear-control specialization `thinL_one_dim_linear_eq` (`L_1 + 1 = 2 * n + 2`).
-/

set_option autoImplicit false

namespace PNP.SchmitzS24OrderIdealsAndThinnessCore

/-! ## Section 1: Extended Naturals `NatOmega`, Vectors, and Order Ideals -/

/-- Extended natural numbers `N_omega = N union {omega}`, where `omega` is the top element. -/
inductive NatOmega : Type where
  -- Finite natural-number coordinate value.
  | fin : Nat -> NatOmega
  -- Top element representing an unbounded coordinate.
  | omega : NatOmega
  deriving DecidableEq, Repr

/-- Extract the underlying natural number of a `NatOmega`, returning `0` on `omega`. -/
def NatOmega.val : NatOmega -> Nat
  | .fin n => n
  | .omega => 0

/-- Test whether a `NatOmega` value is the top element `omega`. -/
def NatOmega.isOmega : NatOmega -> Bool
  | .fin _ => false
  | .omega => true

/-- Test whether a `NatOmega` value is finite. -/
def NatOmega.isFin : NatOmega -> Bool
  | .fin _ => true
  | .omega => false

/-- Order relation on `NatOmega`, with `omega` strictly above every finite natural number. -/
def NatOmega.le : NatOmega -> NatOmega -> Prop
  | .fin a, .fin b => a <= b
  | .fin _, .omega => True
  | .omega, .fin _ => False
  | .omega, .omega => True

/-- Boolean decision procedure for `NatOmega.le`. -/
def NatOmega.leBool : NatOmega -> NatOmega -> Bool
  | .fin a, .fin b => decide (a <= b)
  | .fin _, .omega => true
  | .omega, .fin _ => false
  | .omega, .omega => true

/-- Equivalence between `NatOmega.leBool` and `NatOmega.le`. -/
theorem NatOmega.leBool_eq_true_iff (x y : NatOmega) :
    NatOmega.leBool x y = true <-> NatOmega.le x y := by
  cases x <;> cases y <;> simp [NatOmega.leBool, NatOmega.le]

/-- Decidability of `NatOmega.le`. -/
instance NatOmega.decidableLe (x y : NatOmega) : Decidable (NatOmega.le x y) :=
  if h : NatOmega.leBool x y = true then
    isTrue ((NatOmega.leBool_eq_true_iff x y).mp h)
  else
    isFalse (fun hle => h ((NatOmega.leBool_eq_true_iff x y).mpr hle))

/-- Reflexivity of `NatOmega.le`. -/
theorem NatOmega.le_refl (x : NatOmega) : NatOmega.le x x := by
  cases x with
  | fin a => exact Nat.le_refl a
  | omega => trivial

/-- Transitivity of `NatOmega.le`. -/
theorem NatOmega.le_trans {x y z : NatOmega}
    (hxy : NatOmega.le x y) (hyz : NatOmega.le y z) : NatOmega.le x z := by
  cases x <;> cases y <;> cases z
  . exact Nat.le_trans hxy hyz
  . trivial
  . exact False.elim hyz
  . trivial
  . exact False.elim hxy
  . exact False.elim hxy
  . exact False.elim hyz
  . trivial

/-- Antisymmetry of `NatOmega.le`. -/
theorem NatOmega.le_antisymm {x y : NatOmega}
    (hxy : NatOmega.le x y) (hyx : NatOmega.le y x) : x = y := by
  cases x <;> cases y
  . exact congrArg NatOmega.fin (Nat.le_antisymm hxy hyx)
  . exact False.elim hyx
  . exact False.elim hxy
  . rfl

/-- Minimum of two elements of `NatOmega`. -/
def NatOmega.min : NatOmega -> NatOmega -> NatOmega
  | .fin a, .fin b => .fin (Nat.min a b)
  | .fin a, .omega => .fin a
  | .omega, .fin b => .fin b
  | .omega, .omega => .omega

/-- Left bound for `NatOmega.min`. -/
theorem NatOmega.min_le_left (x y : NatOmega) : NatOmega.le (NatOmega.min x y) x := by
  cases x <;> cases y
  . exact Nat.min_le_left _ _
  . exact Nat.le_refl _
  . trivial
  . trivial

/-- Right bound for `NatOmega.min`. -/
theorem NatOmega.min_le_right (x y : NatOmega) : NatOmega.le (NatOmega.min x y) y := by
  cases x <;> cases y
  . exact Nat.min_le_right _ _
  . trivial
  . exact Nat.le_refl _
  . trivial

/-- Greatest-lower-bound property for `NatOmega.min`. -/
theorem NatOmega.le_min {x y z : NatOmega}
    (hxy : NatOmega.le x y) (hxz : NatOmega.le x z) : NatOmega.le x (NatOmega.min y z) := by
  cases x <;> cases y <;> cases z
  . exact Nat.le_min.mpr (And.intro hxy hxz)
  . exact hxy
  . exact hxz
  . trivial
  . exact False.elim hxy
  . exact False.elim hxy
  . exact False.elim hxz
  . trivial

/-- Finite value of `NatOmega.min x y` is bounded by `Nat.max x.val y.val`. -/
theorem NatOmega.min_val_le_max (x y : NatOmega) :
    (NatOmega.min x y).val <= Nat.max x.val y.val := by
  cases x <;> cases y
  . simp only [NatOmega.min, NatOmega.val]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  . simp only [NatOmega.min, NatOmega.val]
    exact Nat.le_max_left _ _
  . simp only [NatOmega.min, NatOmega.val]
    exact Nat.le_max_right _ _
  . simp [NatOmega.min, NatOmega.val]

/-- Every `Fin d` element appears in `List.finRange d`. -/
theorem mem_finRange {d : Nat} (i : Fin d) : Membership.mem (List.finRange d) i :=
  List.mem_finRange i

/-- `List.finRange d` has no duplicates. -/
theorem nodup_finRange (d : Nat) : (List.finRange d).Nodup :=
  List.nodup_finRange d

/-- Computable universal quantifier over `Fin d` via `List.finRange d`. -/
def forallFinBool (d : Nat) (p : Fin d -> Bool) : Bool :=
  (List.finRange d).all p

/-- Specification of `forallFinBool`. -/
theorem forallFinBool_eq_true_iff {d : Nat} (p : Fin d -> Bool) :
    forallFinBool d p = true <-> forall i : Fin d, p i = true := by
  unfold forallFinBool
  rw [List.all_eq_true]
  constructor
  . intro h i
    exact h i (mem_finRange i)
  . intro h i _
    exact h i

/-- Computable `DecidableEq` for functions out of `Fin d` into any decidable-equality type. -/
def decEqFinFun {d : Nat} {alpha : Type} [DecidableEq alpha]
    (f g : Fin d -> alpha) : Decidable (f = g) :=
  if h : forallFinBool d (fun i => decide (f i = g i)) = true then
    isTrue (funext fun i => of_decide_eq_true ((forallFinBool_eq_true_iff _).mp h i))
  else
    isFalse (fun hEq =>
      h ((forallFinBool_eq_true_iff _).mpr (fun i => decide_eq_true (congrFun hEq i))))

/-- A `d`-dimensional vector of natural numbers `N^d`. -/
abbrev Vec (d : Nat) : Type := Fin d -> Nat

/-- An order ideal of `N^d`, represented as a vector in `N_omega^d`. -/
abbrev Ideal (d : Nat) : Type := Fin d -> NatOmega

/-- Decidable equality on `Vec d`. -/
instance vecDecidableEq (d : Nat) : DecidableEq (Vec d) := decEqFinFun

/-- Decidable equality on `Ideal d`. -/
instance idealDecidableEq (d : Nat) : DecidableEq (Ideal d) := decEqFinFun

/-- Component-wise product order on `Vec d`. -/
def Vec.le {d : Nat} (u v : Vec d) : Prop :=
  forall i : Fin d, u i <= v i

/-- Decidability of `Vec.le`. -/
instance Vec.decidableLe {d : Nat} (u v : Vec d) : Decidable (Vec.le u v) :=
  if h : forallFinBool d (fun i => decide (u i <= v i)) = true then
    isTrue (fun i => of_decide_eq_true ((forallFinBool_eq_true_iff _).mp h i))
  else
    isFalse (fun hle => h ((forallFinBool_eq_true_iff _).mpr (fun i => decide_eq_true (hle i))))

/-- Strict component-wise product order on `Vec d`. -/
def Vec.lt {d : Nat} (u v : Vec d) : Prop :=
  Vec.le u v /\ Not (u = v)

/-- Reflexivity of `Vec.le`. -/
theorem Vec.le_refl {d : Nat} (u : Vec d) : Vec.le u u :=
  fun i => Nat.le_refl (u i)

/-- Transitivity of `Vec.le`. -/
theorem Vec.le_trans {d : Nat} {u v w : Vec d}
    (huv : Vec.le u v) (hvw : Vec.le v w) : Vec.le u w :=
  fun i => Nat.le_trans (huv i) (hvw i)

/-- Antisymmetry of `Vec.le`. -/
theorem Vec.le_antisymm {d : Nat} {u v : Vec d}
    (huv : Vec.le u v) (hvu : Vec.le v u) : u = v :=
  funext fun i => Nat.le_antisymm (huv i) (hvu i)

/-- Component-wise zero vector in `N^d`. -/
def Vec.zero (d : Nat) : Vec d := fun _ => 0

/-- Unit vector `e_i` scaled by `c` in coordinate `i` and `0` elsewhere. -/
def Vec.scaledUnit {d : Nat} (i : Fin d) (c : Nat) : Vec d :=
  fun j => if j = i then c else 0

/-- Component-wise supremum (maximum) of two vectors in `N^d`. -/
def Vec.sup {d : Nat} (u v : Vec d) : Vec d :=
  fun i => Nat.max (u i) (v i)

/-- Maximum of a list of natural numbers (returning `0` on the empty list). -/
def listMax : List Nat -> Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

/-- Every element of a list is bounded by `listMax`. -/
theorem le_listMax {x : Nat} {xs : List Nat} (hx : Membership.mem xs x) : x <= listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listMax]
    cases List.mem_cons.mp hx with
    | inl hEq => rw [hEq]; exact Nat.le_max_left _ _
    | inr hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- `listMax xs <= M` iff every element of `xs` is at most `M`. -/
theorem listMax_le_iff {xs : List Nat} {M : Nat} :
    listMax xs <= M <-> forall x, Membership.mem xs x -> x <= M := by
  induction xs with
  | nil =>
    constructor
    . intro _ x hx; cases hx
    . intro _; exact Nat.zero_le M
  | cons y ys ih =>
    simp only [listMax, Nat.max_le]
    constructor
    . intro h x hx
      cases List.mem_cons.mp hx with
      | inl hEq => rw [hEq]; exact h.1
      | inr hmem => exact ih.mp h.2 x hmem
    . intro h
      exact And.intro (h y List.mem_cons_self)
        (ih.mpr (fun x hx => h x (List.mem_cons_of_mem y hx)))

/-- Every non-empty list of natural numbers has an element equal to `listMax`. -/
theorem exists_eq_listMax_of_ne_nil {xs : List Nat} (hne : Not (xs = [])) :
    exists x, Membership.mem xs x /\ x = listMax xs := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine Exists.intro y (And.intro List.mem_cons_self ?_)
      simp [listMax]
    | cons z zs =>
      have hne' : Not (z :: zs = []) := by intro h; cases h
      match ih hne' with
      | Exists.intro m (And.intro hm hmEq) =>
        by_cases hle : y <= listMax (z :: zs)
        . refine Exists.intro m (And.intro (List.mem_cons_of_mem y hm) ?_)
          change m = Nat.max y (listMax (z :: zs))
          rw [hmEq]
          simp only [Nat.max_def, hle, ite_true]
        . refine Exists.intro y (And.intro List.mem_cons_self ?_)
          change y = Nat.max y (listMax (z :: zs))
          simp only [Nat.max_def, hle, ite_false]

/-- Sum of a list of natural numbers. -/
def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Product of a list of natural numbers. -/
def listProd : List Nat -> Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Infinity norm `||u|| = max_{i} u(i)` of a vector `u : Vec d`. -/
def Vec.norm {d : Nat} (u : Vec d) : Nat :=
  listMax ((List.finRange d).map u)

/-- Every coordinate of `u` is bounded by `Vec.norm u`. -/
theorem Vec.coord_le_norm {d : Nat} (u : Vec d) (i : Fin d) : u i <= Vec.norm u :=
  le_listMax (List.mem_map_of_mem (mem_finRange i))

/-- Characterization of `Vec.norm u <= M`. -/
theorem Vec.norm_le_iff {d : Nat} (u : Vec d) (M : Nat) :
    Vec.norm u <= M <-> forall i : Fin d, u i <= M := by
  unfold Vec.norm
  rw [listMax_le_iff]
  constructor
  . intro h i
    exact h (u i) (List.mem_map_of_mem (mem_finRange i))
  . intro h x hx
    match List.mem_map.mp hx with
    | Exists.intro i (And.intro _ hEq) =>
      rw [<- hEq]
      exact h i

/-- Coordinate sum `sum_{i} u(i)` of a vector `u : Vec d`, used for well-founded descent. -/
def Vec.coordSum {d : Nat} (u : Vec d) : Nat :=
  listSum ((List.finRange d).map u)

private theorem listSum_map_le {alpha : Type} (l : List alpha) (f g : alpha -> Nat)
    (h : forall x, Membership.mem l x -> f x <= g x) :
    listSum (l.map f) <= listSum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem listSum_map_lt {alpha : Type} (l : List alpha) (f g : alpha -> Nat)
    (hle : forall x, Membership.mem l x -> f x <= g x)
    (hlt : exists x, Membership.mem l x /\ f x < g x) :
    listSum (l.map f) < listSum (l.map g) := by
  induction l with
  | nil =>
    match hlt with
    | Exists.intro _ (And.intro hx _) => cases hx
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    match hlt with
    | Exists.intro x (And.intro hx hfx) =>
      cases List.mem_cons.mp hx with
      | inl hEq =>
        rw [hEq] at hfx
        have hrest := listSum_map_le as f g (fun y hy => hle y (List.mem_cons_of_mem a hy))
        omega
      | inr hmem =>
        have ha := hle a List.mem_cons_self
        have hrest := ih (fun y hy => hle y (List.mem_cons_of_mem a hy))
          (Exists.intro x (And.intro hmem hfx))
        omega

/-- Strictly smaller vectors in `Vec.lt` have strictly smaller coordinate sums. -/
theorem Vec.coordSum_lt_of_lt {d : Nat} {u v : Vec d} (h : Vec.lt u v) :
    Vec.coordSum u < Vec.coordSum v := by
  have hle := h.1
  have hne := h.2
  have hex : exists i : Fin d, u i < v i :=
    Classical.byContradiction fun hno =>
      hne (funext fun i =>
        have hge : v i <= u i := Classical.byContradiction fun hlt =>
          hno (Exists.intro i (Nat.lt_of_not_le hlt))
        Nat.le_antisymm (hle i) hge)
  match hex with
  | Exists.intro i hi =>
    exact listSum_map_lt (List.finRange d) u v (fun j _ => hle j)
      (Exists.intro i (And.intro (mem_finRange i) hi))

/-- Component-wise order on `Ideal d`. -/
def Ideal.le {d : Nat} (I J : Ideal d) : Prop :=
  forall i : Fin d, NatOmega.le (I i) (J i)

/-- Decidability of `Ideal.le`. -/
instance Ideal.decidableLe {d : Nat} (I J : Ideal d) : Decidable (Ideal.le I J) :=
  if h : forallFinBool d (fun i => NatOmega.leBool (I i) (J i)) = true then
    isTrue (fun i => (NatOmega.leBool_eq_true_iff _ _).mp ((forallFinBool_eq_true_iff _).mp h i))
  else
    isFalse (fun hle =>
      h ((forallFinBool_eq_true_iff _).mpr
        (fun i => (NatOmega.leBool_eq_true_iff _ _).mpr (hle i))))

/-- Reflexivity of `Ideal.le`. -/
theorem Ideal.le_refl {d : Nat} (I : Ideal d) : Ideal.le I I :=
  fun i => NatOmega.le_refl (I i)

/-- Transitivity of `Ideal.le`. -/
theorem Ideal.le_trans {d : Nat} {I J K : Ideal d}
    (hIJ : Ideal.le I J) (hJK : Ideal.le J K) : Ideal.le I K :=
  fun i => NatOmega.le_trans (hIJ i) (hJK i)

/-- Antisymmetry of `Ideal.le`. -/
theorem Ideal.le_antisymm {d : Nat} {I J : Ideal d}
    (hIJ : Ideal.le I J) (hJI : Ideal.le J I) : I = J :=
  funext fun i => NatOmega.le_antisymm (hIJ i) (hJI i)

/-- Component-wise intersection `I /\ J` of two order ideals. -/
def Ideal.inf {d : Nat} (I J : Ideal d) : Ideal d :=
  fun i => NatOmega.min (I i) (J i)

/-- Top order ideal `(omega, ..., omega)` representing all of `N^d`. -/
def Ideal.top (d : Nat) : Ideal d := fun _ => .omega

/-- Embed a finite vector `v : Vec d` as a principal finite order ideal. -/
def Ideal.ofVec {d : Nat} (v : Vec d) : Ideal d := fun i => .fin (v i)

/-- Membership of a vector `v : Vec d` in the order ideal denoted by `I : Ideal d`. -/
def Ideal.mem {d : Nat} (v : Vec d) (I : Ideal d) : Prop :=
  forall i : Fin d, NatOmega.le (.fin (v i)) (I i)

/-- Decidability of `Ideal.mem`. -/
instance Ideal.decidableMem {d : Nat} (v : Vec d) (I : Ideal d) : Decidable (Ideal.mem v I) :=
  Ideal.decidableLe (Ideal.ofVec v) I

/-- Boolean indicator of infinite coordinates `omega(I)`. -/
def Ideal.isOmega {d : Nat} (I : Ideal d) (i : Fin d) : Bool :=
  (I i).isOmega

/-- Boolean indicator of finite coordinates `fin(I)`. -/
def Ideal.isFin {d : Nat} (I : Ideal d) (i : Fin d) : Bool :=
  (I i).isFin

/-- `isFin` is the Boolean negation of `isOmega`. -/
theorem Ideal.isFin_eq_not_isOmega {d : Nat} (I : Ideal d) (i : Fin d) :
    I.isFin i = !(I.isOmega i) := by
  unfold Ideal.isFin Ideal.isOmega
  cases I i <;> rfl

/-- Dimension `dim(I) = |omega(I)|` of an order ideal. -/
def Ideal.dim {d : Nat} (I : Ideal d) : Nat :=
  (List.finRange d).countP I.isOmega

/-- Finite dimension `fdim(I) = |fin(I)|` of an order ideal. -/
def Ideal.fdim {d : Nat} (I : Ideal d) : Nat :=
  (List.finRange d).countP I.isFin

/-- Norm `||I|| = max_{i in fin(I)} I(i)` of an order ideal (`0` when `fin(I)` is empty). -/
def Ideal.norm {d : Nat} (I : Ideal d) : Nat :=
  listMax ((List.finRange d).map (fun i => (I i).val))

/-- Every finite coordinate of `I` is bounded by `I.norm`. -/
theorem Ideal.val_le_norm {d : Nat} (I : Ideal d) (i : Fin d) :
    (I i).val <= I.norm :=
  le_listMax (List.mem_map_of_mem (mem_finRange i))

/-- Characterization of `I.norm <= M`. -/
theorem Ideal.norm_le_iff {d : Nat} (I : Ideal d) (M : Nat) :
    I.norm <= M <-> forall i : Fin d, I.isFin i = true -> (I i).val <= M := by
  unfold Ideal.norm
  rw [listMax_le_iff]
  constructor
  . intro h i _
    exact h (I i).val (List.mem_map_of_mem (mem_finRange i))
  . intro h x hx
    match List.mem_map.mp hx with
    | Exists.intro i (And.intro _ hEq) =>
      rw [<- hEq]
      cases hIi : I i with
      | omega => simp [NatOmega.val]
      | fin a =>
        have hfin : I.isFin i = true := by simp [Ideal.isFin, hIi, NatOmega.isFin]
        have hle := h i hfin
        rw [hIi] at hle
        exact hle

/-- Norm of the intersection `I /\ J` is bounded by `max ||I|| ||J||`. -/
theorem Ideal.norm_inf_le {d : Nat} (I J : Ideal d) :
    (I.inf J).norm <= Nat.max I.norm J.norm := by
  rw [Ideal.norm_le_iff]
  intro i _
  have h1 := NatOmega.min_val_le_max (I i) (J i)
  have h2 := Ideal.val_le_norm I i
  have h3 := Ideal.val_le_norm J i
  exact Nat.le_trans h1
    (Nat.max_le.mpr (And.intro (Nat.le_trans h2 (Nat.le_max_left _ _))
      (Nat.le_trans h3 (Nat.le_max_right _ _))))

/-- Every order ideal is downward-closed. -/
theorem ideal_mem_downward {d : Nat} {I : Ideal d} {u v : Vec d}
    (hle : Vec.le u v) (hv : Ideal.mem v I) : Ideal.mem u I :=
  fun i => NatOmega.le_trans (x := .fin (u i)) (y := .fin (v i)) (hle i) (hv i)

/-- Every order ideal contains the zero vector. -/
theorem ideal_mem_zero {d : Nat} (I : Ideal d) : Ideal.mem (Vec.zero d) I := by
  intro i
  cases I i with
  | fin a => exact Nat.zero_le a
  | omega => trivial

/-- Every order ideal is directed (closed under pointwise supremum). -/
theorem ideal_mem_sup {d : Nat} {I : Ideal d} {u v : Vec d}
    (hu : Ideal.mem u I) (hv : Ideal.mem v I) : Ideal.mem (Vec.sup u v) I := by
  intro i
  have hui := hu i
  have hvi := hv i
  cases hIi : I i with
  | omega => trivial
  | fin a =>
    simp only [hIi] at hui hvi
    exact Nat.max_le.mpr (And.intro hui hvi)

/-- A subset `S : Vec d -> Prop` is downward-closed. -/
def IsDownwardClosed {d : Nat} (S : Vec d -> Prop) : Prop :=
  forall u v : Vec d, Vec.le u v -> S v -> S u

/-- A subset `U : Vec d -> Prop` is upward-closed. -/
def IsUpwardClosed {d : Nat} (U : Vec d -> Prop) : Prop :=
  forall u v : Vec d, Vec.le u v -> U u -> U v

/-- Order ideals are irreducible among downward-closed subsets of `N^d`. -/
theorem ideal_mem_irreducible {d : Nat} (I : Ideal d) {D1 D2 : Vec d -> Prop}
    (hD1 : IsDownwardClosed D1) (hD2 : IsDownwardClosed D2)
    (hsub : forall v, Ideal.mem v I -> D1 v \/ D2 v) :
    (forall v, Ideal.mem v I -> D1 v) \/ (forall v, Ideal.mem v I -> D2 v) := by
  by_cases h1 : forall v, Ideal.mem v I -> D1 v
  . exact Or.inl h1
  . right
    exact Classical.byContradiction fun h2 =>
      have hx : exists x, Ideal.mem x I /\ Not (D1 x) :=
        Classical.byContradiction fun hno =>
          h1 (fun v hv => Classical.byContradiction fun hnd => hno (Exists.intro v (And.intro hv hnd)))
      have hy : exists y, Ideal.mem y I /\ Not (D2 y) :=
        Classical.byContradiction fun hno =>
          h2 (fun v hv => Classical.byContradiction fun hnd => hno (Exists.intro v (And.intro hv hnd)))
      match hx, hy with
      | Exists.intro x (And.intro hxI hnx), Exists.intro y (And.intro hyI hny) =>
        match hsub (Vec.sup x y) (ideal_mem_sup hxI hyI) with
        | Or.inl hdz1 => hnx (hD1 x (Vec.sup x y) (fun i => Nat.le_max_left _ _) hdz1)
        | Or.inr hdz2 => hny (hD2 y (Vec.sup x y) (fun i => Nat.le_max_right _ _) hdz2)

/-- Subset inclusion of ideal denotations is equivalent to component-wise `Ideal.le`. -/
theorem ideal_subset_iff_le {d : Nat} (I J : Ideal d) :
    (forall v : Vec d, Ideal.mem v I -> Ideal.mem v J) <-> Ideal.le I J := by
  constructor
  . intro hsub i
    cases hIi : I i with
    | fin a =>
      have hmem : Ideal.mem (Vec.scaledUnit i a) I := by
        intro j
        unfold Vec.scaledUnit
        by_cases hj : j = i
        . subst hj; simp [hIi, NatOmega.le]
        . simp only [hj, ite_false]
          cases I j with
          | fin b => exact Nat.zero_le b
          | omega => trivial
      have hJ := hsub (Vec.scaledUnit i a) hmem i
      simp only [Vec.scaledUnit, ite_true] at hJ
      exact hJ
    | omega =>
      cases hJi : J i with
      | omega => trivial
      | fin b =>
        have hmem : Ideal.mem (Vec.scaledUnit i (b + 1)) I := by
          intro j
          unfold Vec.scaledUnit
          by_cases hj : j = i
          . subst hj; simp [hIi, NatOmega.le]
          . simp only [hj, ite_false]
            cases I j with
            | fin c => exact Nat.zero_le c
            | omega => trivial
        have hJ := hsub (Vec.scaledUnit i (b + 1)) hmem i
        simp only [Vec.scaledUnit, ite_true, hJi, NatOmega.le] at hJ
        omega
  . intro hle v hv i
    exact NatOmega.le_trans (hv i) (hle i)

/-- Intersection of two ideals denotes the intersection of their sets of vectors. -/
theorem ideal_inf_mem_iff {d : Nat} (I J : Ideal d) (v : Vec d) :
    Ideal.mem v (I.inf J) <-> Ideal.mem v I /\ Ideal.mem v J := by
  constructor
  . intro h
    exact And.intro
      (fun i => NatOmega.le_trans (h i) (NatOmega.min_le_left _ _))
      (fun i => NatOmega.le_trans (h i) (NatOmega.min_le_right _ _))
  . intro h i
    exact NatOmega.le_min (h.1 i) (h.2 i)

/-- Complement characterization of an order ideal: `v notin I` iff some finite coordinate exceeds `I(i)`. -/
theorem ideal_not_mem_iff {d : Nat} (I : Ideal d) (v : Vec d) :
    Not (Ideal.mem v I) <-> exists i : Fin d, I.isFin i = true /\ (I i).val + 1 <= v i := by
  constructor
  . intro hnot
    exact Classical.byContradiction fun hno =>
      hnot (fun i =>
        match hIi : I i with
        | .omega => trivial
        | .fin a =>
          Classical.byContradiction fun hgt =>
            have hle : a + 1 <= v i := Nat.lt_of_not_le hgt
            hno (Exists.intro i (And.intro
              (by simp [Ideal.isFin, hIi, NatOmega.isFin])
              (by simp only [hIi, NatOmega.val]; exact hle))))
  . intro hex hmem
    match hex with
    | Exists.intro i (And.intro hfin hle) =>
      have hmi := hmem i
      cases hIi : I i with
      | omega => simp [Ideal.isFin, hIi, NatOmega.isFin] at hfin
      | fin a =>
        simp only [hIi, NatOmega.val] at hle
        simp only [hIi, NatOmega.le] at hmi
        omega

private theorem length_filter_eq_countP_aux {alpha : Type} (l : List alpha) (p : alpha -> Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa, ih]

private theorem countP_add_countP_not {alpha : Type} (l : List alpha) (p : alpha -> Bool) :
    l.countP p + l.countP (fun x => !(p x)) = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

private theorem countP_mono {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (h : forall x, Membership.mem l x -> p x = true -> q x = true) :
    l.countP p <= l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a with
    | false =>
      cases hqa : q a <;> simp [hpa, hqa] <;> omega
    | true =>
      have hqa : q a = true := h a List.mem_cons_self hpa
      simp [hpa, hqa]
      omega

private theorem countP_eq_imp_iff {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (himp : forall x, Membership.mem l x -> p x = true -> q x = true)
    (heq : l.countP p = l.countP q) :
    forall x, Membership.mem l x -> p x = q x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    have hsub := countP_mono as p q (fun x hx => himp x (List.mem_cons_of_mem a hx))
    cases hpa : p a with
    | true =>
      have hqa : q a = true := himp a List.mem_cons_self hpa
      simp only [List.countP_cons, hpa, hqa, ite_true] at heq
      have hasEq : as.countP p = as.countP q := by omega
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hEq => rw [hEq, hpa, hqa]
      | inr hmem => exact ih (fun y hy => himp y (List.mem_cons_of_mem a hy)) hasEq x hmem
    | false =>
      cases hqa : q a with
      | true =>
        simp only [List.countP_cons, hpa, hqa, ite_true, Bool.false_eq_true, ite_false] at heq
        omega
      | false =>
        simp only [List.countP_cons, hpa, hqa, Bool.false_eq_true, ite_false] at heq
        intro x hx
        cases List.mem_cons.mp hx with
        | inl hEq => rw [hEq, hpa, hqa]
        | inr hmem => exact ih (fun y hy => himp y (List.mem_cons_of_mem a hy)) heq x hmem

/-- `dim(I) + fdim(I) = d` for every order ideal `I` of `N^d`. -/
theorem ideal_dim_add_fdim {d : Nat} (I : Ideal d) : I.dim + I.fdim = d := by
  unfold Ideal.dim Ideal.fdim
  have hfun : I.isFin = fun i => !(I.isOmega i) := funext (Ideal.isFin_eq_not_isOmega I)
  rw [hfun, countP_add_countP_not, List.length_finRange]

/-- Inclusion of ideals implies inclusion of infinite-coordinate sets `omega(I) subseteq omega(J)`. -/
theorem ideal_le_omega_subset {d : Nat} {I J : Ideal d} (h : Ideal.le I J) :
    forall i : Fin d, I.isOmega i = true -> J.isOmega i = true := by
  intro i hi
  have hle := h i
  cases hIi : I i with
  | fin _ => simp [Ideal.isOmega, hIi, NatOmega.isOmega] at hi
  | omega =>
    cases hJi : J i with
    | fin _ => simp [hIi, hJi, NatOmega.le] at hle
    | omega => simp [Ideal.isOmega, hJi, NatOmega.isOmega]

/-- Inclusion of ideals implies `dim(I) <= dim(J)`. -/
theorem ideal_le_dim_le {d : Nat} {I J : Ideal d} (h : Ideal.le I J) :
    I.dim <= J.dim :=
  countP_mono (List.finRange d) I.isOmega J.isOmega
    (fun i _ hi => ideal_le_omega_subset h i hi)

/-- Inclusion of ideals implies `fdim(J) <= fdim(I)`. -/
theorem ideal_le_fdim_ge {d : Nat} {I J : Ideal d} (h : Ideal.le I J) :
    J.fdim <= I.fdim := by
  have h1 := ideal_dim_add_fdim I
  have h2 := ideal_dim_add_fdim J
  have h3 := ideal_le_dim_le h
  omega

/-- If `I <= J` and `dim(I) = dim(J)`, then `I` and `J` have identical `omega`-sets. -/
theorem ideal_le_omega_eq_of_dim_eq {d : Nat} {I J : Ideal d}
    (hle : Ideal.le I J) (hdim : I.dim = J.dim) :
    forall i : Fin d, I.isOmega i = J.isOmega i := by
  intro i
  exact countP_eq_imp_iff (List.finRange d) I.isOmega J.isOmega
    (fun x _ hx => ideal_le_omega_subset hle x hx) hdim i (mem_finRange i)

/-- If `I <= J` and `dim(I) = dim(J)`, then `I` and `J` have identical finite-coordinate sets. -/
theorem ideal_le_fin_eq_of_dim_eq {d : Nat} {I J : Ideal d}
    (hle : Ideal.le I J) (hdim : I.dim = J.dim) :
    forall i : Fin d, I.isFin i = J.isFin i := by
  intro i
  rw [Ideal.isFin_eq_not_isOmega, Ideal.isFin_eq_not_isOmega, ideal_le_omega_eq_of_dim_eq hle hdim i]

/-- `dim(I) = d` iff `I = Ideal.top d`. -/
theorem ideal_dim_eq_d_iff_top {d : Nat} (I : Ideal d) :
    I.dim = d <-> I = Ideal.top d := by
  constructor
  . intro hdim
    have hle : Ideal.le I (Ideal.top d) := fun i => by cases I i <;> trivial
    have htopDim : (Ideal.top d).dim = d := by
      unfold Ideal.dim
      have h : (List.finRange d).countP (Ideal.top d).isOmega = (List.finRange d).length := by
        rw [List.countP_eq_length]
        intro i _
        rfl
      rw [h, List.length_finRange]
    have hEq := ideal_le_omega_eq_of_dim_eq hle (by rw [hdim, htopDim])
    funext i
    have hi := hEq i
    cases hIi : I i with
    | omega => rfl
    | fin _ =>
      simp [Ideal.isOmega, Ideal.top, hIi, NatOmega.isOmega] at hi
  . intro hEq
    subst hEq
    unfold Ideal.dim
    have h : (List.finRange d).countP (Ideal.top d).isOmega = (List.finRange d).length := by
      rw [List.countP_eq_length]
      intro i _
      rfl
    rw [h, List.length_finRange]

/-- `fdim(I) = 0` iff `I = Ideal.top d`. -/
theorem ideal_fdim_eq_zero_iff_top {d : Nat} (I : Ideal d) :
    I.fdim = 0 <-> I = Ideal.top d := by
  rw [<- ideal_dim_eq_d_iff_top]
  have h := ideal_dim_add_fdim I
  omega

/-- Every vector belongs to the top ideal. -/
theorem ideal_mem_top {d : Nat} (v : Vec d) : Ideal.mem v (Ideal.top d) :=
  fun _ => trivial

/-! ## Section 2: Canonical Ideal Decompositions of Downwards-Closed Sets -/

/-- `v` is a `Vec.le`-minimal element of `U : Vec d -> Prop`. -/
def IsMinimal {d : Nat} (U : Vec d -> Prop) (v : Vec d) : Prop :=
  U v /\ forall u : Vec d, U u -> Vec.le u v -> u = v

/-- Well-foundedness of `Vec.le`: every element of `U` lies above a minimal element of `U`. -/
theorem exists_minimal_le {d : Nat} (U : Vec d -> Prop) (w : Vec d) (hw : U w) :
    exists v : Vec d, IsMinimal U v /\ Vec.le v w := by
  suffices h : forall s : Nat, forall u : Vec d, Vec.coordSum u <= s -> U u ->
      exists v : Vec d, IsMinimal U v /\ Vec.le v u from
    h (Vec.coordSum w) w (Nat.le_refl _) hw
  intro s
  induction s with
  | zero =>
    intro u hsum hu
    refine Exists.intro u (And.intro (And.intro hu (fun x _ hle => ?_)) (Vec.le_refl u))
    exact Classical.byContradiction fun hne =>
      have hltSum := Vec.coordSum_lt_of_lt (And.intro hle hne)
      by omega
  | succ s ih =>
    intro u hsum hu
    by_cases hmin : IsMinimal U u
    . exact Exists.intro u (And.intro hmin (Vec.le_refl u))
    . have hex : exists x : Vec d, U x /\ Vec.lt x u :=
        Classical.byContradiction fun hno =>
          hmin (And.intro hu (fun x hx hle =>
            Classical.byContradiction fun hne =>
              hno (Exists.intro x (And.intro hx (And.intro hle hne)))))
      match hex with
      | Exists.intro x (And.intro hx hxlt) =>
        have hxSum : Vec.coordSum x <= s := by
          have hlt := Vec.coordSum_lt_of_lt hxlt
          omega
        match ih x hxSum hx with
        | Exists.intro v (And.intro hvMin hvx) =>
          exact Exists.intro v (And.intro hvMin (Vec.le_trans hvx hxlt.1))

/-- Downwards-closed set denoted by a finite list of order ideals `D : List (Ideal d)`. -/
def DCSet.denote {d : Nat} (D : List (Ideal d)) (v : Vec d) : Prop :=
  exists I : Ideal d, Membership.mem D I /\ Ideal.mem v I

/-- `DCSet.denote D` is always downward-closed. -/
theorem dcset_denote_downward {d : Nat} (D : List (Ideal d)) :
    IsDownwardClosed (DCSet.denote D) := by
  intro u v hle hv
  match hv with
  | Exists.intro I (And.intro hI hvI) =>
    exact Exists.intro I (And.intro hI (ideal_mem_downward hle hvI))

/-- A list of order ideals is a canonical decomposition when duplicate-free and pairwise incomparable. -/
def IsCanonicalDecomp {d : Nat} (D : List (Ideal d)) : Prop :=
  D.Nodup /\ forall I, Membership.mem D I -> forall J, Membership.mem D J -> Ideal.le I J -> I = J

/-- Norm `||D|| = max_{I in D} ||I||` of a finite union of order ideals (`0` when empty). -/
def DCSet.norm {d : Nat} (D : List (Ideal d)) : Nat :=
  listMax (D.map Ideal.norm)

/-- Norm bound characterization for `DCSet.norm`. -/
theorem DCSet.norm_le_iff {d : Nat} (D : List (Ideal d)) (M : Nat) :
    DCSet.norm D <= M <-> forall I, Membership.mem D I -> I.norm <= M := by
  unfold DCSet.norm
  rw [listMax_le_iff]
  constructor
  . intro h I hI
    exact h I.norm (List.mem_map_of_mem hI)
  . intro h x hx
    match List.mem_map.mp hx with
    | Exists.intro I (And.intro hI hEq) =>
      rw [<- hEq]
      exact h I hI

/-- Every ideal in `D` has norm at most `DCSet.norm D`. -/
theorem DCSet.ideal_norm_le {d : Nat} {D : List (Ideal d)} {I : Ideal d} (hI : Membership.mem D I) :
    I.norm <= DCSet.norm D :=
  (DCSet.norm_le_iff D (DCSet.norm D)).mp (Nat.le_refl _) I hI

private theorem ideal_subset_dcset_exists {d : Nat} (I : Ideal d) (D : List (Ideal d))
    (hsub : forall v : Vec d, Ideal.mem v I -> DCSet.denote D v) :
    exists J : Ideal d, Membership.mem D J /\ Ideal.le I J := by
  induction D with
  | nil =>
    exfalso
    match hsub (Vec.zero d) (ideal_mem_zero I) with
    | Exists.intro _ (And.intro hJ _) => cases hJ
  | cons K Ks ih =>
    have hsplit : forall v : Vec d, Ideal.mem v I -> Ideal.mem v K \/ DCSet.denote Ks v := by
      intro v hv
      match hsub v hv with
      | Exists.intro J (And.intro hJ hvJ) =>
        cases List.mem_cons.mp hJ with
        | inl hEq => rw [hEq] at hvJ; exact Or.inl hvJ
        | inr hmem => exact Or.inr (Exists.intro J (And.intro hmem hvJ))
    have hD1 : IsDownwardClosed (fun v => Ideal.mem v K) :=
      fun _ _ hle hv => ideal_mem_downward hle hv
    have hD2 : IsDownwardClosed (DCSet.denote Ks) := dcset_denote_downward Ks
    cases ideal_mem_irreducible I hD1 hD2 hsplit with
    | inl hK =>
      exact Exists.intro K (And.intro List.mem_cons_self ((ideal_subset_iff_le I K).mp hK))
    | inr hKs =>
      match ih hKs with
      | Exists.intro J (And.intro hJ hle) =>
        exact Exists.intro J (And.intro (List.mem_cons_of_mem K hJ) hle)

/-- Inclusion of downwards-closed sets equals domination on their ideal lists. -/
theorem dcset_denote_subset_iff {d : Nat} (D D' : List (Ideal d)) :
    (forall v : Vec d, DCSet.denote D v -> DCSet.denote D' v) <->
    (forall I : Ideal d, Membership.mem D I -> exists J : Ideal d, Membership.mem D' J /\ Ideal.le I J) := by
  constructor
  . intro hsub I hI
    exact ideal_subset_dcset_exists I D' (fun v hv => hsub v (Exists.intro I (And.intro hI hv)))
  . intro hdom v hv
    match hv with
    | Exists.intro I (And.intro hI hvI) =>
      match hdom I hI with
      | Exists.intro J (And.intro hJ hle) =>
        exact Exists.intro J (And.intro hJ ((ideal_subset_iff_le I J).mpr hle v hvI))

/-- Uniqueness of canonical decompositions: equal denotations have identical maximal ideals. -/
theorem canonical_ext {d : Nat} {D D' : List (Ideal d)}
    (hD : IsCanonicalDecomp D) (hD' : IsCanonicalDecomp D')
    (heq : forall v : Vec d, DCSet.denote D v <-> DCSet.denote D' v) :
    forall I : Ideal d, Membership.mem D I <-> Membership.mem D' I := by
  have h1 := (dcset_denote_subset_iff D D').mp (fun v hv => (heq v).mp hv)
  have h2 := (dcset_denote_subset_iff D' D).mp (fun v hv => (heq v).mpr hv)
  intro I
  constructor
  . intro hI
    match h1 I hI with
    | Exists.intro J (And.intro hJ hIJ) =>
      match h2 J hJ with
      | Exists.intro I' (And.intro hI' hJI') =>
        have hEqI : I = I' := hD.2 I hI I' hI' (Ideal.le_trans hIJ hJI')
        subst hEqI
        have hEqJ : I = J := Ideal.le_antisymm hIJ hJI'
        rwa [hEqJ]
  . intro hI
    match h2 I hI with
    | Exists.intro J (And.intro hJ hIJ) =>
      match h1 J hJ with
      | Exists.intro I' (And.intro hI' hJI') =>
        have hEqI : I = I' := hD'.2 I hI I' hI' (Ideal.le_trans hIJ hJI')
        subst hEqI
        have hEqJ : I = J := Ideal.le_antisymm hIJ hJI'
        rwa [hEqJ]

/-- Deduplicate a list while keeping only the last occurrence of each element. -/
def dedupList {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if rest.contains x then rest else x :: rest

private theorem mem_iff_contains_eq_true {alpha : Type} [DecidableEq alpha] (l : List alpha) (x : alpha) :
    l.contains x = true <-> Membership.mem l x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl hEq => exact Or.inl hEq
      | inr hrest => exact Or.inr (ih.mp hrest)
    . intro h
      cases h with
      | inl hEq => exact Or.inl hEq
      | inr hrest => exact Or.inr (ih.mpr hrest)

/-- Membership in `dedupList` matches membership in the original list. -/
theorem mem_dedupList {alpha : Type} [DecidableEq alpha] (l : List alpha) (x : alpha) :
    Membership.mem (dedupList l) x <-> Membership.mem l x := by
  induction l with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    cases hmem : (dedupList ys).contains y with
    | true =>
      simp only [ite_true]
      rw [ih]
      constructor
      . intro hx; exact List.mem_cons_of_mem y hx
      . intro hx
        cases List.mem_cons.mp hx with
        | inl hEq =>
          subst hEq
          exact ih.mp ((mem_iff_contains_eq_true _ _).mp hmem)
        | inr hy => exact hy
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons]
      rw [ih]

/-- `dedupList l` is duplicate-free. -/
theorem nodup_dedupList {alpha : Type} [DecidableEq alpha] (l : List alpha) :
    (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    cases hmem : (dedupList ys).contains y with
    | true =>
      simp only [ite_true]; exact ih
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hnot : Not (Membership.mem (dedupList ys) y) := fun hm => by
        have htrue := (mem_iff_contains_eq_true _ _).mpr hm
        rw [hmem] at htrue
        cases htrue
      exact List.nodup_cons.mpr (And.intro hnot ih)

/-- `dedupList` never increases list length. -/
theorem length_dedupList_le {alpha : Type} [DecidableEq alpha] (l : List alpha) :
    (dedupList l).length <= l.length := by
  induction l with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    cases hmem : (dedupList ys).contains y with
    | true => simp only [ite_true, List.length_cons]; omega
    | false => simp only [Bool.false_eq_true, ite_false, List.length_cons]; omega

/-- Canonicalize any finite list of order ideals by keeping maximal ideals and deduplicating. -/
def canonicalize {d : Nat} (L : List (Ideal d)) : List (Ideal d) :=
  dedupList (L.filter (fun I => !(L.any (fun J => decide (Ideal.le I J /\ Not (I = J))))))

private theorem length_filter_lt_of_false {alpha : Type} (l : List alpha) (p : alpha -> Bool)
    (a : alpha) (ha : Membership.mem l a) (hpa : p a = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases List.mem_cons.mp ha with
    | inl hEq =>
      rw [hEq] at hpa
      simp only [hpa, Bool.false_eq_true, ite_false, List.length_cons]
      have hle := List.length_filter_le p xs
      omega
    | inr hmem =>
      have hlt := ih hmem
      cases hpx : p x with
      | true => simp only [ite_true, List.length_cons]; omega
      | false => simp only [Bool.false_eq_true, ite_false, List.length_cons]; omega

private theorem exists_maximal_in_list {d : Nat} (L : List (Ideal d)) :
    forall I, Membership.mem L I -> exists M, Membership.mem L M /\ Ideal.le I M /\
      forall J, Membership.mem L J -> Ideal.le M J -> M = J := by
  suffices h : forall n : Nat, forall L' : List (Ideal d), L'.length <= n ->
      forall I, Membership.mem L' I -> exists M, Membership.mem L' M /\ Ideal.le I M /\
        forall J, Membership.mem L' J -> Ideal.le M J -> M = J from
    h L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro L' hlen I hI
    cases L' with
    | nil => cases hI
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L' hlen I hI
    by_cases hmax : forall J, Membership.mem L' J -> Ideal.le I J -> I = J
    . exact Exists.intro I (And.intro hI (And.intro (Ideal.le_refl I) hmax))
    . have hex : exists J, Membership.mem L' J /\ Ideal.le I J /\ Not (I = J) :=
        Classical.byContradiction fun hno =>
          hmax (fun J hJ hle =>
            Classical.byContradiction fun hne =>
              hno (Exists.intro J (And.intro hJ (And.intro hle hne))))
      match hex with
      | Exists.intro J (And.intro hJ (And.intro hIJ hne)) =>
        let p : Ideal d -> Bool := fun K => decide (Not (K = I))
        let L'' := L'.filter p
        have hlen'' : L''.length <= n := by
          have hlt := length_filter_lt_of_false L' p I hI (by simp [p])
          change (L'.filter p).length <= n
          omega
        have hJ'' : Membership.mem L'' J :=
          List.mem_filter.mpr (And.intro hJ (decide_eq_true (fun hEq => hne hEq.symm)))
        match ih L'' hlen'' J hJ'' with
        | Exists.intro M (And.intro hM'' (And.intro hJM hMmax)) =>
          have hM : Membership.mem L' M := (List.mem_filter.mp hM'').1
          refine Exists.intro M (And.intro hM (And.intro (Ideal.le_trans hIJ hJM) (fun K hK hMK => ?_)))
          by_cases hKI : K = I
          . subst hKI
            exact False.elim (hne (Ideal.le_antisymm hIJ (Ideal.le_trans hJM hMK)))
          . have hK'' : Membership.mem L'' K := List.mem_filter.mpr (And.intro hK (decide_eq_true hKI))
            exact hMmax K hK'' hMK

/-- Membership characterization for `canonicalize`. -/
theorem mem_canonicalize_iff {d : Nat} (L : List (Ideal d)) (I : Ideal d) :
    Membership.mem (canonicalize L) I <->
      Membership.mem L I /\ forall J, Membership.mem L J -> Ideal.le I J -> I = J := by
  unfold canonicalize
  rw [mem_dedupList, List.mem_filter]
  constructor
  . intro h
    refine And.intro h.1 (fun J hJ hle => Classical.byContradiction fun hne => ?_)
    have hany : L.any (fun J => decide (Ideal.le I J /\ Not (I = J))) = true :=
      List.any_eq_true.mpr (Exists.intro J (And.intro hJ (decide_eq_true (And.intro hle hne))))
    have h2 := h.2
    rw [hany] at h2
    cases h2
  . intro h
    refine And.intro h.1 ?_
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro J hJ
    simp only [decide_eq_true_eq, not_and]
    intro hle hne
    exact hne (h.2 J hJ hle)

/-- `canonicalize L` is always a canonical decomposition. -/
theorem canonicalize_isCanonical {d : Nat} (L : List (Ideal d)) :
    IsCanonicalDecomp (canonicalize L) := by
  refine And.intro (nodup_dedupList _) (fun I hI J hJ hle => ?_)
  exact ((mem_canonicalize_iff L I).mp hI).2 J ((mem_canonicalize_iff L J).mp hJ).1 hle

/-- `canonicalize L` preserves denotation. -/
theorem canonicalize_denote_iff {d : Nat} (L : List (Ideal d)) (v : Vec d) :
    DCSet.denote (canonicalize L) v <-> DCSet.denote L v := by
  constructor
  . intro hv
    match hv with
    | Exists.intro I (And.intro hI hvI) =>
      exact Exists.intro I (And.intro ((mem_canonicalize_iff L I).mp hI).1 hvI)
  . intro hv
    match hv with
    | Exists.intro I (And.intro hI hvI) =>
      match exists_maximal_in_list L I hI with
      | Exists.intro M (And.intro hM (And.intro hIM hMmax)) =>
        have hMc : Membership.mem (canonicalize L) M :=
          (mem_canonicalize_iff L M).mpr (And.intro hM hMmax)
        exact Exists.intro M (And.intro hMc ((ideal_subset_iff_le I M).mpr hIM v hvI))

/-- `canonicalize L` never increases norm. -/
theorem canonicalize_norm_le {d : Nat} (L : List (Ideal d)) :
    DCSet.norm (canonicalize L) <= DCSet.norm L := by
  rw [DCSet.norm_le_iff]
  intro I hI
  exact DCSet.ideal_norm_le ((mem_canonicalize_iff L I).mp hI).1

/-- Canonical intersection of two ideal lists. -/
def DCSet.inter {d : Nat} (D1 D2 : List (Ideal d)) : List (Ideal d) :=
  canonicalize (D1.flatMap (fun I => D2.map (Ideal.inf I)))

/-- `DCSet.inter` produces a canonical decomposition. -/
theorem dcset_inter_isCanonical {d : Nat} (D1 D2 : List (Ideal d)) :
    IsCanonicalDecomp (DCSet.inter D1 D2) :=
  canonicalize_isCanonical _

/-- `DCSet.inter` denotes the set intersection of `D1` and `D2`. -/
theorem dcset_inter_denote_iff {d : Nat} (D1 D2 : List (Ideal d)) (v : Vec d) :
    DCSet.denote (DCSet.inter D1 D2) v <-> DCSet.denote D1 v /\ DCSet.denote D2 v := by
  unfold DCSet.inter
  rw [canonicalize_denote_iff]
  constructor
  . intro hv
    match hv with
    | Exists.intro K (And.intro hK hvK) =>
      match List.mem_flatMap.mp hK with
      | Exists.intro I (And.intro hI hK') =>
        match List.mem_map.mp hK' with
        | Exists.intro J (And.intro hJ hEq) =>
          rw [<- hEq] at hvK
          have hpair := (ideal_inf_mem_iff I J v).mp hvK
          exact And.intro (Exists.intro I (And.intro hI hpair.1)) (Exists.intro J (And.intro hJ hpair.2))
  . intro h
    match h.1, h.2 with
    | Exists.intro I (And.intro hI hvI), Exists.intro J (And.intro hJ hvJ) =>
      refine Exists.intro (I.inf J)
        (And.intro ?_ ((ideal_inf_mem_iff I J v).mpr (And.intro hvI hvJ)))
      exact List.mem_flatMap.mpr (Exists.intro I (And.intro hI (List.mem_map_of_mem hJ)))

/-- The single-coordinate upper-bounded ideal with `c` in coordinate `i` and `omega` elsewhere. -/
def Ideal.coordCap {d : Nat} (i : Fin d) (c : Nat) : Ideal d :=
  fun j => if j = i then .fin c else .omega

/-- Canonical decomposition of the complement `N^d \ up(v)` of a principal filter. -/
def DCSet.complFilter {d : Nat} (v : Vec d) : List (Ideal d) :=
  ((List.finRange d).filter (fun i => decide (0 < v i))).map
    (fun i => Ideal.coordCap i (v i - 1))

/-- `DCSet.complFilter v` denotes `N^d \ up(v)`. -/
theorem complFilter_denote_iff {d : Nat} (v u : Vec d) :
    DCSet.denote (DCSet.complFilter v) u <-> Not (Vec.le v u) := by
  unfold DCSet.complFilter DCSet.denote
  constructor
  . intro hu hle
    match hu with
    | Exists.intro I (And.intro hI huI) =>
      match List.mem_map.mp hI with
      | Exists.intro i (And.intro hi hEq) =>
        rw [<- hEq] at huI
        have hpos : 0 < v i := of_decide_eq_true (List.mem_filter.mp hi).2
        have hmi := huI i
        simp only [Ideal.coordCap, ite_true, NatOmega.le] at hmi
        have hlei := hle i
        omega
  . intro hnot
    have hex : exists i : Fin d, u i < v i :=
      Classical.byContradiction fun hno =>
        hnot (fun i =>
          Classical.byContradiction fun hlt =>
            hno (Exists.intro i (Nat.lt_of_not_le hlt)))
    match hex with
    | Exists.intro i hi =>
      refine Exists.intro (Ideal.coordCap i (v i - 1)) (And.intro ?_ ?_)
      . exact List.mem_map_of_mem
          (List.mem_filter.mpr (And.intro (mem_finRange i) (decide_eq_true (by omega))))
      . intro j
        unfold Ideal.coordCap
        by_cases hj : j = i
        . subst hj; simp only [ite_true, NatOmega.le]; omega
        . simp only [hj, ite_false, NatOmega.le]

/-- `DCSet.complFilter v` is already canonical (duplicate-free and pairwise incomparable). -/
theorem complFilter_isCanonical {d : Nat} (v : Vec d) :
    IsCanonicalDecomp (DCSet.complFilter v) := by
  have hinj : forall i j : Fin d,
      Ideal.le (Ideal.coordCap i (v i - 1)) (Ideal.coordCap j (v j - 1)) -> i = j := by
    intro i j hle
    exact Classical.byContradiction fun hne =>
      have hlj := hle j
      have hne' : Not (j = i) := fun h => hne h.symm
      by simp [Ideal.coordCap, hne', NatOmega.le] at hlj
  constructor
  . unfold DCSet.complFilter
    have hnodup := (nodup_finRange d).filter (fun i => decide (0 < v i))
    have hinjEq : forall i j : Fin d,
        Ideal.coordCap i (v i - 1) = Ideal.coordCap j (v j - 1) -> i = j := by
      intro i j hEq
      exact hinj i j (by rw [hEq]; exact Ideal.le_refl _)
    exact List.Pairwise.map (fun i => Ideal.coordCap i (v i - 1))
      (fun i j hne hEq => hne (hinjEq i j hEq)) hnodup
  . intro I hI J hJ hle
    match List.mem_map.mp hI, List.mem_map.mp hJ with
    | Exists.intro i (And.intro _ hEqI), Exists.intro j (And.intro _ hEqJ) =>
      rw [<- hEqI, <- hEqJ] at hle |-
      have hEq := hinj i j hle
      subst hEq
      rfl

/-- Canonical decomposition of `N^d \ up(B)` for a finite basis `B : List (Vec d)`. -/
def DCSet.complBasis {d : Nat} : List (Vec d) -> List (Ideal d)
  | [] => [Ideal.top d]
  | v :: vs => DCSet.inter (DCSet.complFilter v) (DCSet.complBasis vs)

/-- `DCSet.complBasis B` is always canonical. -/
theorem complBasis_isCanonical {d : Nat} (B : List (Vec d)) :
    IsCanonicalDecomp (DCSet.complBasis B) := by
  cases B with
  | nil =>
    refine And.intro (by simp [DCSet.complBasis]) (fun I hI J hJ _ => ?_)
    simp only [DCSet.complBasis, List.mem_singleton] at hI hJ
    rw [hI, hJ]
  | cons v vs =>
    exact dcset_inter_isCanonical _ _

/-- `DCSet.complBasis B` denotes the complement of the upward closure of `B`. -/
theorem complBasis_denote_iff {d : Nat} (B : List (Vec d)) (u : Vec d) :
    DCSet.denote (DCSet.complBasis B) u <-> forall v, Membership.mem B v -> Not (Vec.le v u) := by
  induction B with
  | nil =>
    constructor
    . intro _ v hv; cases hv
    . intro _
      exact Exists.intro (Ideal.top d) (And.intro (by simp [DCSet.complBasis]) (ideal_mem_top u))
  | cons w ws ih =>
    simp only [DCSet.complBasis]
    rw [dcset_inter_denote_iff, complFilter_denote_iff, ih]
    constructor
    . intro h v hv
      cases List.mem_cons.mp hv with
      | inl hEq => rw [hEq]; exact h.1
      | inr hmem => exact h.2 v hmem
    . intro h
      exact And.intro (h w List.mem_cons_self) (fun v hv => h v (List.mem_cons_of_mem w hv))

/-! ## Section 3: Control Functions and Inductive Sequences `N_i`, `L_i` (Remark 3.1) -/

/-- A control function `g : Nat -> Nat` is monotone and expansive. -/
def IsControl (g : Nat -> Nat) : Prop :=
  (forall x y : Nat, x <= y -> g x <= g y) /\ (forall x : Nat, x <= g x)

/-- The `k`-th iterate `g^k(x)` of a function `g : Nat -> Nat`. -/
def iterNat (g : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, x => x
  | k + 1, x => g (iterNat g k x)

/-- Every `k`-th iterate of a control function is monotone in its argument. -/
theorem iterNat_mono_arg {g : Nat -> Nat} (hg : IsControl g) (k : Nat) {x y : Nat} (h : x <= y) :
    iterNat g k x <= iterNat g k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact hg.1 _ _ ih

/-- Every `k`-th iterate of a control function is monotone in the step count `k`. -/
theorem iterNat_mono_steps {g : Nat -> Nat} (hg : IsControl g) {k1 k2 : Nat} (h : k1 <= k2) (x : Nat) :
    iterNat g k1 x <= iterNat g k2 x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (hg.2 _)

/-- `x <= iterNat g k x` for any control function `g`. -/
theorem le_iterNat {g : Nat -> Nat} (hg : IsControl g) (k x : Nat) :
    x <= iterNat g k x :=
  iterNat_mono_steps hg (Nat.zero_le k) x

/-- Explicit formula for iterating the linear control function `x |-> x + c`. -/
theorem iterNat_add (c k x : Nat) :
    iterNat (fun y => y + c) k x = x + k * c := by
  induction k with
  | zero => simp [iterNat]
  | succ k ih =>
    simp only [iterNat, ih, Nat.succ_mul]
    omega

/-- Linear function `x |-> x + c` is a valid control function. -/
theorem isControl_add (c : Nat) : IsControl (fun y => y + c) :=
  And.intro (fun _ _ h => Nat.add_le_add_right h c) (fun x => Nat.le_add_right x c)

/-- Joint recursion computing `(L_i, P_i)` where `P_i = prod_{1 <= j <= i} (d - j + 1) * (N_j + 1)`. -/
def thinState (g : Nat -> Nat) (n0 d : Nat) : Nat -> Prod Nat Nat
  | 0 => (0, 1)
  | i + 1 =>
    let st := thinState g n0 d i
    let nNext := iterNat g (st.1 + 1) n0
    let pNext := st.2 * ((d - i) * (nNext + 1))
    (st.1 + pNext, pNext)

/-- Length bound `L_i` from Equation (4) of Schmitz and Schutze (ICALP 2024). -/
def thinL (g : Nat -> Nat) (n0 d i : Nat) : Nat :=
  (thinState g n0 d i).1

/-- Product term `P_i = prod_{1 <= j <= i} (d - j + 1) * (N_j + 1)` from Equation (4). -/
def thinProd (g : Nat -> Nat) (n0 d i : Nat) : Nat :=
  (thinState g n0 d i).2

/-- Size bound `N_i` from Equation (3) of Schmitz and Schutze (ICALP 2024). -/
def thinN (g : Nat -> Nat) (n0 d : Nat) : Nat -> Nat
  | 0 => n0
  | i + 1 => iterNat g (thinL g n0 d i + 1) n0

/-- Base equation `N_0 = n0`. -/
theorem thinN_zero (g : Nat -> Nat) (n0 d : Nat) : thinN g n0 d 0 = n0 := rfl

/-- Base equation `L_0 = 0`. -/
theorem thinL_zero (g : Nat -> Nat) (n0 d : Nat) : thinL g n0 d 0 = 0 := rfl

/-- Base equation `P_0 = 1`. -/
theorem thinProd_zero (g : Nat -> Nat) (n0 d : Nat) : thinProd g n0 d 0 = 1 := rfl

/-- Step equation `N_{i+1} = g^{L_i + 1}(n0)`. -/
theorem thinN_succ (g : Nat -> Nat) (n0 d i : Nat) :
    thinN g n0 d (i + 1) = iterNat g (thinL g n0 d i + 1) n0 := rfl

/-- Step equation `P_{i+1} = P_i * ((d - i) * (N_{i+1} + 1))`. -/
theorem thinProd_succ (g : Nat -> Nat) (n0 d i : Nat) :
    thinProd g n0 d (i + 1) = thinProd g n0 d i * ((d - i) * (thinN g n0 d (i + 1) + 1)) := rfl

/-- Step equation `L_{i+1} = L_i + P_{i+1}`. -/
theorem thinL_succ (g : Nat -> Nat) (n0 d i : Nat) :
    thinL g n0 d (i + 1) = thinL g n0 d i + thinProd g n0 d (i + 1) := rfl

/-- Positivity of `thinProd g n0 d i` for all `i <= d`. -/
theorem thinProd_pos (g : Nat -> Nat) (n0 d : Nat) {i : Nat} (hi : i <= d) :
    0 < thinProd g n0 d i := by
  induction i with
  | zero => simp [thinProd_zero]
  | succ i ih =>
    rw [thinProd_succ]
    have h1 : 0 < thinProd g n0 d i := ih (Nat.le_of_succ_le hi)
    have h2 : 0 < d - i := by omega
    have h3 : 0 < thinN g n0 d (i + 1) + 1 := Nat.succ_pos _
    exact Nat.mul_pos h1 (Nat.mul_pos h2 h3)

/-- Monotonicity of `thinL` for arbitrary indices. -/
theorem thinL_mono (g : Nat -> Nat) (n0 d : Nat) {i j : Nat} (h : i <= j) :
    thinL g n0 d i <= thinL g n0 d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [thinL_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Strict monotonicity of `thinL` for `i < j <= d`. -/
theorem thinL_strictMono (g : Nat -> Nat) (n0 d : Nat) {i j : Nat} (hij : i < j) (hjd : j <= d) :
    thinL g n0 d i < thinL g n0 d j := by
  have h1 : thinL g n0 d i <= thinL g n0 d (j - 1) := thinL_mono g n0 d (by omega)
  have h2 : thinL g n0 d (j - 1) < thinL g n0 d j := by
    have hjEq : j = (j - 1) + 1 := by omega
    have hpos : 0 < thinProd g n0 d j := thinProd_pos g n0 d hjd
    conv => rhs; rw [hjEq]
    rw [thinL_succ, <- hjEq]
    omega
  exact Nat.lt_of_le_of_lt h1 h2

/-- Monotonicity of `thinN` for a control function `g`. -/
theorem thinN_mono {g : Nat -> Nat} (hg : IsControl g) (n0 d : Nat) {i j : Nat} (h : i <= j) :
    thinN g n0 d i <= thinN g n0 d j := by
  cases i with
  | zero =>
    cases j with
    | zero => exact Nat.le_refl _
    | succ j =>
      rw [thinN_zero, thinN_succ]
      exact le_iterNat hg _ _
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [thinN_succ, thinN_succ]
      exact iterNat_mono_steps hg
        (Nat.add_le_add_right (thinL_mono g n0 d (Nat.le_of_succ_le_succ h)) 1) n0

/-- Remark 3.1: for all `0 <= i < j <= d`, `0 <= L_i < L_j` and `n0 <= N_i <= N_j`. -/
theorem remark3_1_NL_mono {g : Nat -> Nat} (hg : IsControl g) (n0 d : Nat)
    {i j : Nat} (hij : i < j) (hjd : j <= d) :
    0 <= thinL g n0 d i /\ thinL g n0 d i < thinL g n0 d j /\
    n0 <= thinN g n0 d i /\ thinN g n0 d i <= thinN g n0 d j :=
  And.intro (Nat.zero_le _)
    (And.intro (thinL_strictMono g n0 d hij hjd)
      (And.intro (thinN_mono hg n0 d (Nat.zero_le i))
        (thinN_mono hg n0 d (Nat.le_of_lt hij))))

/-! ## Section 4: Thin Order Ideals (Definition 3.2) and Cardinality Bounds (Remark 3.3) -/

/-- Definition 3.2: an order ideal `I` of `N^d` is thin if there exists a bijection
`sigma : fin(I) -> {1, ..., fdim(I)}` with `I(i) <= N_{sigma(i)}` for all `i in fin(I)`. -/
def IsThin (g : Nat -> Nat) (n0 : Nat) {d : Nat} (I : Ideal d) : Prop :=
  exists sigma : Fin d -> Nat,
    (forall i : Fin d, I.isFin i = true -> 1 <= sigma i /\ sigma i <= I.fdim) /\
    (forall i j : Fin d, I.isFin i = true -> I.isFin j = true -> sigma i = sigma j -> i = j) /\
    (forall i : Fin d, I.isFin i = true -> (I i).val <= thinN g n0 d (sigma i))

/-- Ordered-list thinness witness: a duplicate-free list of all finite coordinates of `I`
whose `k`-th coordinate (`0`-indexed) has value at most `N_{k+1}`. -/
def IsThinList (g : Nat -> Nat) (n0 : Nat) {d : Nat} (I : Ideal d) : Prop :=
  exists cs : List (Fin d),
    cs.Nodup /\ cs.length = I.fdim /\
    (forall c : Fin d, Membership.mem cs c <-> I.isFin c = true) /\
    (forall (k : Nat) (hk : k < cs.length), (I (cs[k])).val <= thinN g n0 d (k + 1))

/-- Pigeonhole length bound for duplicate-free lists contained in another list. -/
theorem nodup_subset_length_le {alpha : Type} {l1 l2 : List alpha}
    (hnd : l1.Nodup) (hsub : forall x, Membership.mem l1 x -> Membership.mem l2 x) :
    l1.length <= l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have hndC := List.nodup_cons.mp hnd
    have haNotIn := hndC.1
    have hasNd := hndC.2
    have haIn : Membership.mem l2 a := hsub a List.mem_cons_self
    match List.append_of_mem haIn with
    | Exists.intro p (Exists.intro s hEq) =>
      subst hEq
      have hsub' : forall x, Membership.mem as x -> Membership.mem (p ++ s) x := by
        intro x hx
        have hxin : Membership.mem (p ++ a :: s) x := hsub x (List.mem_cons_of_mem a hx)
        cases List.mem_append.mp hxin with
        | inl hp => exact List.mem_append_left s hp
        | inr has =>
          cases List.mem_cons.mp has with
          | inl hEqx => rw [hEqx] at hx; exact False.elim (haNotIn hx)
          | inr hs => exact List.mem_append_right p hs
      have hle := ih hasNd hsub'
      simp only [List.length_append, List.length_cons] at hle |-
      omega

/-- A duplicate-free sublist of equal length contains every element of the ambient list. -/
theorem nodup_subset_eq_length_mem {alpha : Type} {l1 l2 : List alpha}
    (hnd : l1.Nodup) (hsub : forall x, Membership.mem l1 x -> Membership.mem l2 x)
    (hlen : l1.length = l2.length) :
    forall x, Membership.mem l2 x -> Membership.mem l1 x := by
  intro x hx
  exact Classical.byContradiction fun hnot =>
    have hnd' : (x :: l1).Nodup := List.nodup_cons.mpr (And.intro hnot hnd)
    have hsub' : forall y, Membership.mem (x :: l1) y -> Membership.mem l2 y := fun y hy =>
      match List.mem_cons.mp hy with
      | Or.inl hEq => by rw [hEq]; exact hx
      | Or.inr hmem => hsub y hmem
    have hle := nodup_subset_length_le hnd' hsub'
    by simp only [List.length_cons] at hle; omega

/-- Mapping an injective function over a duplicate-free list preserves `Nodup`. -/
theorem nodup_map_inj {alpha beta : Type} {l : List alpha} {f : alpha -> beta}
    (hnd : l.Nodup)
    (hinj : forall x y, Membership.mem l x -> Membership.mem l y -> f x = f y -> x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hndC := List.nodup_cons.mp hnd
    have haNotIn := hndC.1
    have hasNd := hndC.2
    rw [List.map_cons, List.nodup_cons]
    refine And.intro ?_
      (ih hasNd (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)))
    intro hmem
    match List.mem_map.mp hmem with
    | Exists.intro b (And.intro hb hfb) =>
      have hEq := hinj b a (List.mem_cons_of_mem a hb) List.mem_cons_self hfb
      subst hEq
      exact haNotIn hb

/-- Equivalence between `IsThin` (bijection `sigma`) and `IsThinList` (ordered coordinate list). -/
theorem isThin_iff_isThinList (g : Nat -> Nat) (n0 : Nat) {d : Nat} (I : Ideal d) :
    IsThin g n0 I <-> IsThinList g n0 I := by
  constructor
  . intro hthin
    match hthin with
    | Exists.intro sigma (And.intro hrange (And.intro hinj hval)) =>
      let finList : List (Fin d) := (List.finRange d).filter I.isFin
      have hfinNd : finList.Nodup := (nodup_finRange d).filter _
      have hfinLen : finList.length = I.fdim := by
        unfold finList Ideal.fdim
        exact length_filter_eq_countP_aux (List.finRange d) I.isFin
      have hfinMem : forall c : Fin d, Membership.mem finList c <-> I.isFin c = true := by
        intro c
        simp [finList]
      have himgNd : (finList.map sigma).Nodup :=
        nodup_map_inj hfinNd (fun x y hx hy => hinj x y ((hfinMem x).mp hx) ((hfinMem y).mp hy))
      have himgSub : forall n, Membership.mem (finList.map sigma) n ->
          Membership.mem ((List.range I.fdim).map (fun x => x + 1)) n := by
        intro n hn
        match List.mem_map.mp hn with
        | Exists.intro c (And.intro hc hEq) =>
          rw [<- hEq]
          have hrc := hrange c ((hfinMem c).mp hc)
          refine List.mem_map.mpr (Exists.intro (sigma c - 1)
            (And.intro (List.mem_range.mpr (by omega)) (by omega)))
      have himgLen :
          (finList.map sigma).length = ((List.range I.fdim).map (fun x => x + 1)).length := by
        simp [hfinLen]
      have hsurj : forall k, k < I.fdim ->
          exists c : Fin d, Membership.mem finList c /\ sigma c = k + 1 := by
        intro k hk
        have hmem : Membership.mem ((List.range I.fdim).map (fun x => x + 1)) (k + 1) :=
          List.mem_map.mpr (Exists.intro k (And.intro (List.mem_range.mpr hk) rfl))
        have hin := nodup_subset_eq_length_mem himgNd himgSub himgLen (k + 1) hmem
        exact List.mem_map.mp hin
      have hfind : forall k, k < I.fdim ->
          (finList.find? (fun c => decide (sigma c = k + 1))).isSome = true := by
        intro k hk
        match hsurj k hk with
        | Exists.intro c (And.intro hc hsc) =>
          rw [List.find?_isSome]
          exact Exists.intro c (And.intro hc (decide_eq_true hsc))
      cases d with
      | zero =>
        have hf0 : I.fdim = 0 := by
          have hadd := ideal_dim_add_fdim I
          omega
        refine Exists.intro [] (And.intro List.nodup_nil (And.intro (by simp [hf0]) (And.intro ?_ ?_)))
        . intro c; exact Fin.elim0 c
        . intro k hk; cases hk
      | succ d' =>
        let pick (k : Nat) : Fin (d' + 1) :=
          match finList.find? (fun c => decide (sigma c = k + 1)) with
          | some c => c
          | none => Fin.mk 0 (Nat.zero_lt_succ d')
        have hpick_spec : forall k, k < I.fdim ->
            Membership.mem finList (pick k) /\ sigma (pick k) = k + 1 := by
          intro k hk
          have hsome := hfind k hk
          cases hf : finList.find? (fun c => decide (sigma c = k + 1)) with
          | none => simp [hf] at hsome
          | some c =>
            have hmem := List.mem_of_find?_eq_some hf
            have hpred := List.find?_some hf
            simp only [pick, hf]
            exact And.intro hmem (of_decide_eq_true hpred)
        let cs : List (Fin (d' + 1)) := (List.range I.fdim).map pick
        have hcsLen : cs.length = I.fdim := by simp [cs]
        have hcsNd : cs.Nodup := by
          unfold cs
          refine nodup_map_inj List.nodup_range ?_
          intro x y hx hy hEq
          have hx' := hpick_spec x (List.mem_range.mp hx)
          have hy' := hpick_spec y (List.mem_range.mp hy)
          have hsig : sigma (pick x) = sigma (pick y) := congrArg sigma hEq
          rw [hx'.2, hy'.2] at hsig
          omega
        have hcsSub : forall c, Membership.mem cs c -> Membership.mem finList c := by
          intro c hc
          match List.mem_map.mp hc with
          | Exists.intro k (And.intro hk hEq) =>
            rw [<- hEq]
            exact (hpick_spec k (List.mem_range.mp hk)).1
        have hcsMem : forall c, Membership.mem cs c <-> I.isFin c = true := by
          intro c
          rw [<- hfinMem c]
          exact Iff.intro (hcsSub c)
            (nodup_subset_eq_length_mem hcsNd hcsSub (by rw [hcsLen, hfinLen]) c)
        refine Exists.intro cs (And.intro hcsNd (And.intro hcsLen (And.intro hcsMem ?_)))
        intro k hk
        have hk' : k < I.fdim := by omega
        have hget : cs[k] = pick k := by simp [cs]
        rw [hget]
        have hp := hpick_spec k hk'
        have hv := hval (pick k) ((hfinMem _).mp hp.1)
        rwa [hp.2] at hv
  . intro hlist
    match hlist with
    | Exists.intro cs (And.intro _ (And.intro hlen (And.intro hmem hval))) =>
      let sigma (i : Fin d) : Nat := (cs.idxOf i) + 1
      refine Exists.intro sigma (And.intro ?_ (And.intro ?_ ?_))
      . intro i hi
        have hidx : cs.idxOf i < cs.length := List.idxOf_lt_length_of_mem ((hmem i).mpr hi)
        simp only [sigma]
        omega
      . intro i j hi hj hEq
        have hci : Membership.mem cs i := (hmem i).mpr hi
        have hcj : Membership.mem cs j := (hmem j).mpr hj
        have hidxEq : cs.idxOf i = cs.idxOf j := by simp only [sigma] at hEq; omega
        have hlti : cs.idxOf i < cs.length := List.idxOf_lt_length_of_mem hci
        have hltj : cs.idxOf j < cs.length := List.idxOf_lt_length_of_mem hcj
        have hiEq : cs[cs.idxOf i]'hlti = i := List.getElem_idxOf hlti
        have hjEq : cs[cs.idxOf j]'hltj = j := List.getElem_idxOf hltj
        rw [<- hiEq, <- hjEq]
        simp [hidxEq]
      . intro i hi
        have hci : Membership.mem cs i := (hmem i).mpr hi
        have hlti : cs.idxOf i < cs.length := List.idxOf_lt_length_of_mem hci
        have hiEq : cs[cs.idxOf i]'hlti = i := List.getElem_idxOf hlti
        have hv := hval (cs.idxOf i) hlti
        rwa [hiEq] at hv

/-- The top ideal `(omega, ..., omega)` is always thin. -/
theorem isThin_top (g : Nat -> Nat) (n0 d : Nat) : IsThin g n0 (Ideal.top d) := by
  rw [isThin_iff_isThinList]
  refine Exists.intro [] (And.intro List.nodup_nil (And.intro ?_ (And.intro ?_ ?_)))
  . have h := (ideal_fdim_eq_zero_iff_top (Ideal.top d)).mpr rfl
    simp [h]
  . intro c
    simp [Ideal.isFin, Ideal.top, NatOmega.isFin]
  . intro k hk
    cases hk

/-- Any order ideal with `||I|| <= n0` is thin whenever `g` is a control function. -/
theorem isThin_of_norm_le_n0 {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat) {d : Nat}
    {I : Ideal d} (hnorm : I.norm <= n0) : IsThin g n0 I := by
  rw [isThin_iff_isThinList]
  let cs : List (Fin d) := (List.finRange d).filter I.isFin
  refine Exists.intro cs (And.intro ((nodup_finRange d).filter _)
    (And.intro ?_ (And.intro ?_ ?_)))
  . unfold cs Ideal.fdim
    exact length_filter_eq_countP_aux (List.finRange d) I.isFin
  . intro c
    simp [cs]
  . intro k hk
    have h1 : (I (cs[k])).val <= I.norm := Ideal.val_le_norm I _
    have h2 : n0 <= thinN g n0 d (k + 1) := thinN_mono hg n0 d (Nat.zero_le (k + 1))
    exact Nat.le_trans (Nat.le_trans h1 hnorm) h2

/-- Thinness is preserved downwards among ideals of equal dimension (`I <= I'`, `dim I = dim I'`). -/
theorem isThin_of_le_of_dim_eq (g : Nat -> Nat) (n0 : Nat) {d : Nat} {I I' : Ideal d}
    (hthin : IsThin g n0 I') (hle : Ideal.le I I') (hdim : I.dim = I'.dim) :
    IsThin g n0 I := by
  rw [isThin_iff_isThinList] at hthin |-
  match hthin with
  | Exists.intro cs (And.intro hnd (And.intro hlen (And.intro hmem hval))) =>
    have hfinEq := ideal_le_fin_eq_of_dim_eq hle hdim
    have hfdimEq : I.fdim = I'.fdim := by
      have h1 := ideal_dim_add_fdim I
      have h2 := ideal_dim_add_fdim I'
      omega
    refine Exists.intro cs
      (And.intro hnd (And.intro (by omega)
        (And.intro (fun c => by rw [hmem c, hfinEq c]) (fun k hk => ?_))))
    have hle_c := hle (cs[k])
    have hfin' : I'.isFin (cs[k]) = true := (hmem _).mp (List.getElem_mem hk)
    have hfin : I.isFin (cs[k]) = true := by rw [hfinEq]; exact hfin'
    cases hIc : I (cs[k]) with
    | omega => simp [Ideal.isFin, hIc, NatOmega.isFin] at hfin
    | fin a =>
      cases hI'c : I' (cs[k]) with
      | omega => simp [Ideal.isFin, hI'c, NatOmega.isFin] at hfin'
      | fin b =>
        simp only [hIc, hI'c, NatOmega.le] at hle_c
        have hv := hval k hk
        simp only [hI'c, NatOmega.val] at hv
        simp only [NatOmega.val]
        exact Nat.le_trans hle_c hv

/-- Enumerate all ordered code lists `[(c_0, v_0), ..., (c_{i-1}, v_{i-1})]` with distinct
coordinates `c_k : Fin d` and `v_k <= N_{k+1}`. -/
def thinCodes (g : Nat -> Nat) (n0 d : Nat) : Nat -> List (List (Prod (Fin d) Nat))
  | 0 => [[]]
  | i + 1 =>
    (thinCodes g n0 d i).flatMap fun code =>
      let used := code.map Prod.fst
      let avail := (List.finRange d).filter (fun c => !(used.contains c))
      avail.flatMap fun c =>
        (List.range (thinN g n0 d (i + 1) + 1)).map fun v =>
          code ++ [(c, v)]

private theorem length_filter_not_contains_finRange {d : Nat} (used : List (Fin d)) (hnd : used.Nodup) :
    ((List.finRange d).filter (fun c => !(used.contains c))).length = d - used.length := by
  have hcount : (List.finRange d).countP (fun c => used.contains c) = used.length := by
    have h1 : ((List.finRange d).filter (fun c => used.contains c)).Nodup :=
      (nodup_finRange d).filter _
    have h2 : forall c, Membership.mem ((List.finRange d).filter (fun c => used.contains c)) c ->
        Membership.mem used c := by
      intro c hc
      exact (mem_iff_contains_eq_true used c).mp (List.mem_filter.mp hc).2
    have h3 : forall c, Membership.mem used c ->
        Membership.mem ((List.finRange d).filter (fun c => used.contains c)) c := by
      intro c hc
      exact List.mem_filter.mpr (And.intro (mem_finRange c) ((mem_iff_contains_eq_true used c).mpr hc))
    have hle1 := nodup_subset_length_le h1 h2
    have hle2 := nodup_subset_length_le hnd h3
    rw [<- length_filter_eq_countP_aux]
    exact Nat.le_antisymm hle1 hle2
  have hadd := countP_add_countP_not (List.finRange d) (fun c => used.contains c)
  rw [List.length_finRange, hcount] at hadd
  rw [length_filter_eq_countP_aux]
  omega

private theorem thinCodes_code_spec (g : Nat -> Nat) (n0 d : Nat) :
    forall i code, Membership.mem (thinCodes g n0 d i) code ->
      code.length = i /\ (code.map Prod.fst).Nodup := by
  intro i
  induction i with
  | zero =>
    intro code hcode
    simp only [thinCodes, List.mem_singleton] at hcode
    subst hcode
    simp
  | succ i ih =>
    intro code hcode
    match List.mem_flatMap.mp hcode with
    | Exists.intro prev (And.intro hprev h1) =>
      match List.mem_flatMap.mp h1 with
      | Exists.intro c (And.intro hc h2) =>
        match List.mem_map.mp h2 with
        | Exists.intro v (And.intro _ hEq) =>
          subst hEq
          have hspec := ih prev hprev
          have hcNotB : (!((prev.map Prod.fst).contains c)) = true := (List.mem_filter.mp hc).2
          have hcNot : Not (Membership.mem (prev.map Prod.fst) c) := by
            intro hm
            have htrue := (mem_iff_contains_eq_true (prev.map Prod.fst) c).mpr hm
            rw [htrue] at hcNotB
            cases hcNotB
          refine And.intro (by simp [hspec.1]) ?_
          rw [List.map_append, List.map_singleton, List.nodup_append]
          have hsing : [c].Nodup := List.nodup_cons.mpr (And.intro (by simp) List.nodup_nil)
          refine And.intro hspec.2 (And.intro hsing ?_)
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy
          subst hxy
          exact hcNot hx

private theorem length_flatMap_const {alpha beta : Type} (l : List alpha) (f : alpha -> List beta)
    (k : Nat) (h : forall x, Membership.mem l x -> (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx)), Nat.succ_mul]
    omega

/-- Exact cardinality of `thinCodes g n0 d i`: equals `thinProd g n0 d i`. -/
theorem length_thinCodes (g : Nat -> Nat) (n0 d i : Nat) :
    (thinCodes g n0 d i).length = thinProd g n0 d i := by
  induction i with
  | zero => simp [thinCodes, thinProd_zero]
  | succ i ih =>
    simp only [thinCodes, thinProd_succ]
    rw [length_flatMap_const (thinCodes g n0 d i) _ ((d - i) * (thinN g n0 d (i + 1) + 1))]
    . rw [ih]
    . intro code hcode
      have hspec := thinCodes_code_spec g n0 d i code hcode
      have havail :
          ((List.finRange d).filter (fun c => !((code.map Prod.fst).contains c))).length = d - i := by
        rw [length_filter_not_contains_finRange _ hspec.2, List.length_map, hspec.1]
      rw [length_flatMap_const _ _ (thinN g n0 d (i + 1) + 1)]
      . rw [havail]
      . intro _ _
        simp

/-- Decode a coordinate-value list `code` into an `Ideal d`, setting listed coordinates
to their finite values and all other coordinates to `omega`. -/
def decodeThinCode {d : Nat} (code : List (Prod (Fin d) Nat)) : Ideal d :=
  fun i =>
    match code.find? (fun p => decide (p.1 = i)) with
    | some p => .fin p.2
    | none => .omega

private theorem exists_snoc_of_length_succ {alpha : Type} {l : List alpha} {n : Nat}
    (hlen : l.length = n + 1) :
    exists pref : List alpha, exists last : alpha, l = pref ++ [last] /\ pref.length = n := by
  induction l generalizing n with
  | nil => simp at hlen
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hn : n = 0 := by omega
      subst hn
      exact Exists.intro [] (Exists.intro a (And.intro rfl rfl))
    | cons b bs =>
      simp only [List.length_cons] at hlen
      cases n with
      | zero => omega
      | succ m =>
        match ih (by simp only [List.length_cons] at hlen |-; omega : (b :: bs).length = m + 1) with
        | Exists.intro pref (Exists.intro last (And.intro hEq hplen)) =>
          refine Exists.intro (a :: pref) (Exists.intro last (And.intro ?_ (by simp [hplen])))
          simp [hEq]

private theorem mem_thinCodes_of_spec (g : Nat -> Nat) (n0 d : Nat) :
    forall i (code : List (Prod (Fin d) Nat)),
      code.length = i ->
      (code.map Prod.fst).Nodup ->
      (forall (k : Nat) (hk : k < code.length), (code[k]).2 <= thinN g n0 d (k + 1)) ->
      Membership.mem (thinCodes g n0 d i) code := by
  intro i
  induction i with
  | zero =>
    intro code hlen _ _
    cases code with
    | nil => simp [thinCodes]
    | cons _ _ => simp at hlen
  | succ i ih =>
    intro code hlen hnd hval
    match exists_snoc_of_length_succ hlen with
    | Exists.intro pref (Exists.intro last (And.intro hcodeEq hprefLen)) =>
      have hndApp : (pref.map Prod.fst ++ [last.1]).Nodup := by
        have h := hnd
        rw [hcodeEq, List.map_append, List.map_singleton] at h
        exact h
      have hndParts := List.nodup_append.mp hndApp
      have hprefNd : (pref.map Prod.fst).Nodup := hndParts.1
      have hlastNot : Not (Membership.mem (pref.map Prod.fst) last.1) := by
        intro hm
        exact hndParts.2.2 last.1 hm last.1 List.mem_cons_self rfl
      have hprefVal : forall (k : Nat) (hk : k < pref.length), (pref[k]).2 <= thinN g n0 d (k + 1) := by
        intro k hk
        have hk' : k < code.length := by omega
        have hget : pref[k] = code[k] := by
          have h1 : code[k]'hk' = (pref ++ [last])[k]'(by rw [<- hcodeEq]; exact hk') := by
            simp [hcodeEq]
          rw [List.getElem_append_left hk] at h1
          exact h1.symm
        rw [hget]
        exact hval k hk'
      have hprefIn : Membership.mem (thinCodes g n0 d i) pref := ih pref hprefLen hprefNd hprefVal
      have hlastVal : last.2 <= thinN g n0 d (i + 1) := by
        have hiLt : i < code.length := by omega
        have hget : code[i]'hiLt = last := by
          have h1 : code[i]'hiLt = (pref ++ [last])[i]'(by rw [<- hcodeEq]; exact hiLt) := by
            simp [hcodeEq]
          rw [List.getElem_append_right (by omega)] at h1
          simp only [hprefLen, Nat.sub_self, List.getElem_singleton] at h1
          exact h1
        have hv := hval i hiLt
        rwa [hget] at hv
      rw [hcodeEq]
      simp only [thinCodes]
      refine List.mem_flatMap.mpr (Exists.intro pref (And.intro hprefIn ?_))
      have hnotCont : (!((pref.map Prod.fst).contains last.1)) = true := by
        cases hc : (pref.map Prod.fst).contains last.1 with
        | false => rfl
        | true => exact False.elim (hlastNot ((mem_iff_contains_eq_true _ _).mp hc))
      refine List.mem_flatMap.mpr (Exists.intro last.1
        (And.intro (List.mem_filter.mpr (And.intro (mem_finRange last.1) hnotCont)) ?_))
      exact List.mem_map.mpr (Exists.intro last.2 (And.intro (List.mem_range.mpr (by omega)) rfl))

private theorem decodeThinCode_eq_of_isThinList {d : Nat} (I : Ideal d) (cs : List (Fin d))
    (hmem : forall c : Fin d, Membership.mem cs c <-> I.isFin c = true) :
    decodeThinCode (cs.map (fun c => (c, (I c).val))) = I := by
  funext i
  unfold decodeThinCode
  cases hf : (cs.map (fun c => (c, (I c).val))).find? (fun p => decide (p.1 = i)) with
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hpeq : p.1 = i := of_decide_eq_true hpred
    match List.mem_map.mp hpmem with
    | Exists.intro c (And.intro hc hEq) =>
      rw [<- hEq] at hpeq |-
      simp only at hpeq
      subst hpeq
      have hfin : I.isFin c = true := (hmem c).mp hc
      cases hIc : I c with
      | omega => simp [Ideal.isFin, hIc, NatOmega.isFin] at hfin
      | fin a => simp [NatOmega.val]
  | none =>
    have hnot : Not (Membership.mem cs i) := by
      intro hc
      have hpmem : Membership.mem (cs.map (fun c => (c, (I c).val))) (i, (I i).val) :=
        List.mem_map_of_mem hc
      have hfalse := List.find?_eq_none.mp hf (i, (I i).val) hpmem
      simp at hfalse
    have hnotFin : I.isFin i = false := by
      cases hfi : I.isFin i with
      | false => rfl
      | true => exact False.elim (hnot ((hmem i).mpr hfi))
    cases hIi : I i with
    | omega => rfl
    | fin a => simp [Ideal.isFin, hIi, NatOmega.isFin] at hnotFin

/-- Every thin order ideal of finite dimension `i` appears in `(thinCodes g n0 d i).map decodeThinCode`. -/
theorem mem_map_decodeThinCode_of_isThin (g : Nat -> Nat) (n0 : Nat) {d : Nat}
    {I : Ideal d} (hthin : IsThin g n0 I) :
    Membership.mem ((thinCodes g n0 d I.fdim).map decodeThinCode) I := by
  rw [isThin_iff_isThinList] at hthin
  match hthin with
  | Exists.intro cs (And.intro hnd (And.intro hlen (And.intro hmem hval))) =>
    let code := cs.map (fun c => (c, (I c).val))
    have hcodeIn : Membership.mem (thinCodes g n0 d I.fdim) code := by
      refine mem_thinCodes_of_spec g n0 d I.fdim code ?_ ?_ ?_
      . simp [code, hlen]
      . have hmap : code.map Prod.fst = cs := by
          simp [code, List.map_map, Function.comp_def]
        rw [hmap]
        exact hnd
      . intro k hk
        have hk' : k < cs.length := by simpa [code] using hk
        have hget : (code[k]).2 = (I (cs[k]'hk')).val := by simp [code]
        rw [hget]
        exact hval k hk'
    have hdec := decodeThinCode_eq_of_isThinList I cs hmem
    exact List.mem_map.mpr (Exists.intro code (And.intro hcodeIn hdec))

/-- Remark 3.3 (per finite dimension): any duplicate-free list of thin order ideals of finite
dimension `i` has length at most `thinProd g n0 d i = prod_{1 <= j <= i} (d - j + 1) * (N_j + 1)`. -/
theorem remark3_3_thin_fdim_card (g : Nat -> Nat) (n0 : Nat) {d i : Nat}
    (L : List (Ideal d)) (hnd : L.Nodup)
    (hthin : forall I, Membership.mem L I -> IsThin g n0 I /\ I.fdim = i) :
    L.length <= thinProd g n0 d i := by
  have hsub : forall I, Membership.mem L I ->
      Membership.mem ((thinCodes g n0 d i).map decodeThinCode) I := by
    intro I hI
    have hpair := hthin I hI
    rw [<- hpair.2]
    exact mem_map_decodeThinCode_of_isThin g n0 hpair.1
  have hle := nodup_subset_length_le hnd hsub
  rw [List.length_map, length_thinCodes] at hle
  exact hle

/-- Explicit finite list of all thin order ideals of `N^d` (deduplicated). -/
def allThinIdeals (g : Nat -> Nat) (n0 d : Nat) : List (Ideal d) :=
  dedupList
    (Ideal.top d ::
      ((List.range d).flatMap (fun k => (thinCodes g n0 d (k + 1)).map decodeThinCode)))

/-- `allThinIdeals` is duplicate-free. -/
theorem nodup_allThinIdeals (g : Nat -> Nat) (n0 d : Nat) :
    (allThinIdeals g n0 d).Nodup :=
  nodup_dedupList _

/-- Every thin order ideal of `N^d` belongs to `allThinIdeals g n0 d`. -/
theorem mem_allThinIdeals_of_isThin (g : Nat -> Nat) (n0 : Nat) {d : Nat}
    {I : Ideal d} (hthin : IsThin g n0 I) :
    Membership.mem (allThinIdeals g n0 d) I := by
  unfold allThinIdeals
  rw [mem_dedupList, List.mem_cons]
  cases hf : I.fdim with
  | zero =>
    exact Or.inl ((ideal_fdim_eq_zero_iff_top I).mp hf)
  | succ k =>
    right
    have hkLt : k < d := by
      have hadd := ideal_dim_add_fdim I
      omega
    refine List.mem_flatMap.mpr (Exists.intro k (And.intro (List.mem_range.mpr hkLt) ?_))
    have hmem := mem_map_decodeThinCode_of_isThin g n0 hthin
    rwa [hf] at hmem

private theorem length_flatMap_thinCodes_eq_thinL (g : Nat -> Nat) (n0 d : Nat) :
    forall m : Nat,
      ((List.range m).flatMap (fun k => (thinCodes g n0 d (k + 1)).map decodeThinCode)).length =
      thinL g n0 d m := by
  intro m
  induction m with
  | zero => simp [thinL_zero]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [ih, List.length_map, length_thinCodes, thinL_succ]

/-- Remark 3.3 (total cardinality): `|Idl_thin(N^d)| <= 1 + L_d`. -/
theorem remark3_3_all_thin_card (g : Nat -> Nat) (n0 d : Nat) :
    (allThinIdeals g n0 d).length <= 1 + thinL g n0 d d := by
  unfold allThinIdeals
  have h1 := length_dedupList_le
    (Ideal.top d :: ((List.range d).flatMap (fun k => (thinCodes g n0 d (k + 1)).map decodeThinCode)))
  simp only [List.length_cons, length_flatMap_thinCodes_eq_thinL] at h1
  omega

/-- Corollary of Remark 3.3: any duplicate-free list of thin ideals has length `<= 1 + L_d`. -/
theorem nodup_thin_ideals_length_le (g : Nat -> Nat) (n0 : Nat) {d : Nat}
    (L : List (Ideal d)) (hnd : L.Nodup) (hthin : forall I, Membership.mem L I -> IsThin g n0 I) :
    L.length <= 1 + thinL g n0 d d := by
  have hsub : forall I, Membership.mem L I -> Membership.mem (allThinIdeals g n0 d) I :=
    fun I hI => mem_allThinIdeals_of_isThin g n0 (hthin I hI)
  exact Nat.le_trans (nodup_subset_length_le hnd hsub) (remark3_3_all_thin_card g n0 d)

/-! ## Section 5: Exact Low-Dimensional Boundaries `d = 0` and `d = 1` -/

/-- Exact `d = 0` boundary: `L_0 + 1 = 1` for every `(g, n0)`. -/
theorem thinL_zero_dim_eq (g : Nat -> Nat) (n0 : Nat) :
    thinL g n0 0 0 + 1 = 1 := rfl

/-- Exact `d = 1` boundary: `L_1 + 1 = g(n0) + 2` for every `(g, n0)`. -/
theorem thinL_one_dim_eq (g : Nat -> Nat) (n0 : Nat) :
    thinL g n0 1 1 + 1 = g n0 + 2 := by
  simp only [thinL, thinState, iterNat]
  omega

/-- Exact `d = 1` linear-control boundary: for `g(x) = x + n`, `n0 = n`, `L_1 + 1 = 2 * n + 2`. -/
theorem thinL_one_dim_linear_eq (n : Nat) :
    thinL (fun x => x + n) n 1 1 + 1 = 2 * n + 2 := by
  rw [thinL_one_dim_eq]
  omega

end PNP.SchmitzS24OrderIdealsAndThinnessCore
