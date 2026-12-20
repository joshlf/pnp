/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Almagor24CounterNetDimensionCore
import PNP.AlmagorCY25TwoWayOneCounterNetsCore

/-!
# Parametrized Universality Problems for One-Counter Nets: Core Model, Bridges, and Cycle Algebra

This module builds the foundational one-counter net (OCN) path semantics, bridges to existing
counter-net and two-way one-counter net formalizations, and proves the cycle iteration, nadir
rotation (`Observation 3`), and simple-cycle extraction lemmas for:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **One-Counter Net Path Semantics and Bridges (Section 1):**
   - Bridges 1-dimensional `CounterNet alpha Q 1` runs (`Almagor24CounterNetDimensionCore`) to an
     algebraic edge-path model (`OCNEdge`, `ValidPath`, `pathEffect`, `minPrefixEffect`,
     `maxPrefixEffect`, `pathDepth`, `pathHeight`, `ExecutableFrom`, `BoundedExecutable`).
   - Defines parametrized languages `LangFrom` and `BoundedLangFrom`, universality predicates
     `IsUniversalFrom`, `IsInitialValUniversal`, `IsBoundedUniversal`, unambiguity, and underlying
     NFA acceptance (`UnderlyingNFALang`).
   - Embeds one-way one-counter nets into right-moving two-way one-counter nets
     (`oneWayToTwoWayOCN`, `oneWayToTwoWayOCN_isWellFormed`, `oneWayToTwoWayOCN_accepts_iff`,
     `AlmagorCY25TwoWayOneCounterNetsCore`).
2. **Cycles, Nadirs, and Observation 3 (Section 2):**
   - Cycle iteration algebra (`repeatPath`) for non-negative, negative, and zero-effect cycles.
   - Nadir rotation (`exists_nadir_split`, `minPrefixEffect_nadir_rotate`, `obs3_shiftedCycle_nadir`,
     `obs3_shiftedCycle_good`, `obs3_shiftedCycle_neg_depth`).
   - Simple-cycle extraction from any path with a repeated state or length at least `|Q|`
     (`exists_simple_cycle_in_cycle`, `exists_simple_cycle_of_not_nodup`,
     `exists_simple_cycle_of_len_ge`).
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20ParamOCNCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorCY25TwoWayOneCounterNetsCore
open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.TwoWayDFA

/-! ## Section 1: Pure ASCII Utilities, 1-OCN Path Algebra, and Anchor Bridges -/

/-- Rewrites an `if-then-else` expression to its true branch under a true guard. -/
theorem ite_eq_left {alpha : Type*} {p : Prop} [h : Decidable p] {a b : alpha} (hp : p) :
    (if p then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

/-- Rewrites an `if-then-else` expression to its false branch under a false guard. -/
theorem ite_eq_right {alpha : Type*} {p : Prop} [h : Decidable p] {a b : alpha} (hnp : Not p) :
    (if p then a else b) = b := by
  cases h with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

/-- Lifts a natural-number counter value `c` to a `1`-dimensional counter vector `Fin 1 -> Nat`. -/
def vec1 (c : Nat) : Fin 1 -> Nat := fun _ => c

/-- Lifts an integer counter effect `e` to a `1`-dimensional effect vector `Fin 1 -> Int`. -/
def eff1 (e : Int) : Fin 1 -> Int := fun _ => e

/-- Extensional characterization of `vec1` equality. -/
theorem vec1_inj {a b : Nat} (h : vec1 a = vec1 b) : a = b :=
  congrFun h (Fin.mk 0 Nat.zero_lt_one)

/-- Extensional characterization of `eff1` equality. -/
theorem eff1_inj {a b : Int} (h : eff1 a = eff1 b) : a = b :=
  congrFun h (Fin.mk 0 Nat.zero_lt_one)

/-- Every `1`-dimensional natural vector `u : Fin 1 -> Nat` equals `vec1 (u 0)`. -/
theorem eq_vec1 (u : Fin 1 -> Nat) : u = vec1 (u (Fin.mk 0 Nat.zero_lt_one)) := by
  funext j
  have hj : j = Fin.mk 0 Nat.zero_lt_one := Fin.ext (by omega)
  rw [hj]
  rfl

/-- Every `1`-dimensional integer vector `e : Fin 1 -> Int` equals `eff1 (e 0)`. -/
theorem eq_eff1 (e : Fin 1 -> Int) : e = eff1 (e (Fin.mk 0 Nat.zero_lt_one)) := by
  funext j
  have hj : j = Fin.mk 0 Nat.zero_lt_one := Fin.ext (by omega)
  rw [hj]
  rfl

/-- One-dimensional `vecDiff` equals `eff1 e` iff `(c : Int) + e = (c' : Int)`. -/
theorem vecDiff_vec1_eq_eff1_iff (c c' : Nat) (e : Int) :
    CounterNet.vecDiff (vec1 c') (vec1 c) = eff1 e <-> (c : Int) + e = (c' : Int) := by
  constructor
  . intro h
    have h0 := congrFun h (Fin.mk 0 Nat.zero_lt_one)
    simp only [CounterNet.vecDiff, vec1, eff1] at h0
    omega
  . intro h
    funext j
    simp only [CounterNet.vecDiff, vec1, eff1]
    omega

/-- A single transition edge `(src, sym, eff, dst)` of a one-counter net. -/
structure OCNEdge (alpha Q : Type*) where
  -- Source control state of the transition.
  src : Q
  -- Input symbol consumed by the transition.
  sym : alpha
  -- Integer counter update effect.
  eff : Int
  -- Target control state of the transition.
  dst : Q
  deriving DecidableEq, Repr

/-- Membership of a 1-OCN edge `e` in a `1`-dimensional `CounterNet`. -/
def HasEdge {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (e : OCNEdge alpha Q) : Prop :=
  Membership.mem A.trans (e.src, e.sym, eff1 e.eff, e.dst)

/-- Validity of an edge path `pi` in `A` from state `p` to state `q`. -/
inductive ValidPath {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) : Q -> List (OCNEdge alpha Q) -> Q -> Prop where
  | nil (p : Q) : ValidPath A p [] p
  | cons {p r q : Q} {e : OCNEdge alpha Q} {pi : List (OCNEdge alpha Q)} :
      e.src = p -> e.dst = r -> HasEdge A e -> ValidPath A r pi q -> ValidPath A p (e :: pi) q

/-- Word read along an edge path. -/
def pathWord {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) : List alpha :=
  pi.map OCNEdge.sym

/-- Total counter effect accumulated along an edge path. -/
def pathEffect {alpha Q : Type*} : List (OCNEdge alpha Q) -> Int
  | [] => 0
  | e :: rest => e.eff + pathEffect rest

/-- Minimum counter effect attained over all prefixes of an edge path (always `<= 0`). -/
def minPrefixEffect {alpha Q : Type*} : List (OCNEdge alpha Q) -> Int
  | [] => 0
  | e :: rest => min 0 (e.eff + minPrefixEffect rest)

/-- Maximum counter effect attained over all prefixes of an edge path (always `>= 0`). -/
def maxPrefixEffect {alpha Q : Type*} : List (OCNEdge alpha Q) -> Int
  | [] => 0
  | e :: rest => max 0 (e.eff + maxPrefixEffect rest)

/-- Depth of an edge path: the negation of its minimum prefix effect as a natural number. -/
def pathDepth {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) : Nat :=
  (-minPrefixEffect pi).toNat

/-- Height of an edge path: its maximum prefix effect as a natural number. -/
def pathHeight {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) : Nat :=
  (maxPrefixEffect pi).toNat

/-- Executability of an edge path from initial counter value `c0`: no prefix drops below `0`. -/
def ExecutableFrom {alpha Q : Type*} (c0 : Nat) (pi : List (OCNEdge alpha Q)) : Prop :=
  0 <= (c0 : Int) + minPrefixEffect pi

/-- `b`-bounded executability of an edge path from `c0`: all prefixes stay in `[0, b]`. -/
def BoundedExecutable {alpha Q : Type*} (c0 b : Nat) (pi : List (OCNEdge alpha Q)) : Prop :=
  ExecutableFrom c0 pi /\ (c0 : Int) + maxPrefixEffect pi <= (b : Int)

/-- Maximum absolute transition effect `||delta||` of a `1`-dimensional counter net. -/
def maxAbsEffect {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) : Nat :=
  A.trans.sup (fun t => (t.2.2.1 (Fin.mk 0 Nat.zero_lt_one)).natAbs)

/-- Every transition edge in `A` has absolute effect at most `maxAbsEffect A`. -/
theorem hasEdge_abs_le {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {e : OCNEdge alpha Q} (h : HasEdge A e) :
    e.eff.natAbs <= maxAbsEffect A := by
  have hle := Finset.le_sup (f := fun t : Prod Q (Prod alpha (Prod (Fin 1 -> Int) Q)) =>
    (t.2.2.1 (Fin.mk 0 Nat.zero_lt_one)).natAbs) h
  simpa [eff1, maxAbsEffect] using hle

/-- Concatenation of valid paths. -/
theorem validPath_append {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r q : Q} {pi1 pi2 : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi1 r) (h2 : ValidPath A r pi2 q) :
    ValidPath A p (pi1 ++ pi2) q := by
  induction h1 with
  | nil _ => exact h2
  | cons hs hd he _ ih => exact ValidPath.cons hs hd he (ih h2)

/-- Splitting a valid path at an append boundary. -/
theorem validPath_append_iff {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi1 pi2 : List (OCNEdge alpha Q)} :
    ValidPath A p (pi1 ++ pi2) q <->
      Exists fun r => ValidPath A p pi1 r /\ ValidPath A r pi2 q := by
  constructor
  . intro h
    induction pi1 generalizing p with
    | nil => exact Exists.intro p (And.intro (ValidPath.nil p) h)
    | cons e rest ih =>
      cases h with
      | cons hs hd he hrest =>
        cases ih hrest with
        | intro r hr =>
          exact Exists.intro r (And.intro (ValidPath.cons hs hd he hr.1) hr.2)
  . intro h
    cases h with
    | intro r hr =>
      exact validPath_append hr.1 hr.2

/-- Path word distributes over concatenation. -/
theorem pathWord_append {alpha Q : Type*} (pi1 pi2 : List (OCNEdge alpha Q)) :
    pathWord (pi1 ++ pi2) = pathWord pi1 ++ pathWord pi2 :=
  List.map_append

/-- Length of `pathWord pi` equals `pi.length`. -/
theorem pathWord_length {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    (pathWord pi).length = pi.length := by
  simp [pathWord]

/-- Total effect is additive under path concatenation. -/
theorem pathEffect_append {alpha Q : Type*} (pi1 pi2 : List (OCNEdge alpha Q)) :
    pathEffect (pi1 ++ pi2) = pathEffect pi1 + pathEffect pi2 := by
  induction pi1 with
  | nil => simp [pathEffect]
  | cons e rest ih =>
    simp only [List.cons_append, pathEffect, ih]
    omega

/-- Minimum prefix effect is always non-positive. -/
theorem minPrefixEffect_nonpos {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    minPrefixEffect pi <= 0 := by
  cases pi with
  | nil => exact Int.le_refl 0
  | cons e rest =>
    simp only [minPrefixEffect]
    exact Int.min_le_left _ _

/-- Minimum prefix effect is at most the total path effect. -/
theorem minPrefixEffect_le_pathEffect {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    minPrefixEffect pi <= pathEffect pi := by
  induction pi with
  | nil => exact Int.le_refl 0
  | cons e rest ih =>
    simp only [minPrefixEffect, pathEffect]
    have h1 : min 0 (e.eff + minPrefixEffect rest) <= e.eff + minPrefixEffect rest :=
      Int.min_le_right _ _
    omega

/-- Maximum prefix effect is always non-negative. -/
theorem maxPrefixEffect_nonneg {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    0 <= maxPrefixEffect pi := by
  cases pi with
  | nil => exact Int.le_refl 0
  | cons e rest =>
    simp only [maxPrefixEffect]
    exact Int.le_max_left _ _

/-- Total path effect is at most the maximum prefix effect. -/
theorem pathEffect_le_maxPrefixEffect {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    pathEffect pi <= maxPrefixEffect pi := by
  induction pi with
  | nil => exact Int.le_refl 0
  | cons e rest ih =>
    simp only [maxPrefixEffect, pathEffect]
    have h1 : e.eff + maxPrefixEffect rest <= max 0 (e.eff + maxPrefixEffect rest) :=
      Int.le_max_right _ _
    omega

/-- Negated `pathDepth` equals `minPrefixEffect`. -/
theorem neg_pathDepth_eq_minPrefixEffect {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    -(pathDepth pi : Int) = minPrefixEffect pi := by
  have h := minPrefixEffect_nonpos pi
  simp only [pathDepth]
  omega

/-- Cast `pathHeight` equals `maxPrefixEffect`. -/
theorem pathHeight_eq_maxPrefixEffect {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    (pathHeight pi : Int) = maxPrefixEffect pi := by
  have h := maxPrefixEffect_nonneg pi
  simp only [pathHeight]
  omega

/-- Exact composition formula for `minPrefixEffect` over concatenation. -/
theorem minPrefixEffect_append {alpha Q : Type*} (pi1 pi2 : List (OCNEdge alpha Q)) :
    minPrefixEffect (pi1 ++ pi2) = min (minPrefixEffect pi1) (pathEffect pi1 + minPrefixEffect pi2) := by
  induction pi1 with
  | nil =>
    simp only [List.nil_append, minPrefixEffect, pathEffect, Int.zero_add]
    have h := minPrefixEffect_nonpos pi2
    omega
  | cons e rest ih =>
    simp only [List.cons_append, minPrefixEffect, pathEffect, ih]
    omega

/-- Exact composition formula for `maxPrefixEffect` over concatenation. -/
theorem maxPrefixEffect_append {alpha Q : Type*} (pi1 pi2 : List (OCNEdge alpha Q)) :
    maxPrefixEffect (pi1 ++ pi2) = max (maxPrefixEffect pi1) (pathEffect pi1 + maxPrefixEffect pi2) := by
  induction pi1 with
  | nil =>
    simp only [List.nil_append, maxPrefixEffect, pathEffect, Int.zero_add]
    have h := maxPrefixEffect_nonneg pi2
    omega
  | cons e rest ih =>
    simp only [List.cons_append, maxPrefixEffect, pathEffect, ih]
    omega

/-- Executability of `pi1 ++ pi2` from `c0` decomposes into executability of `pi1` and `pi2`. -/
theorem executableFrom_append {alpha Q : Type*} (c0 : Nat) (pi1 pi2 : List (OCNEdge alpha Q)) :
    ExecutableFrom c0 (pi1 ++ pi2) <->
      ExecutableFrom c0 pi1 /\
      ExecutableFrom ((c0 : Int) + pathEffect pi1).toNat pi2 := by
  simp only [ExecutableFrom, minPrefixEffect_append]
  have hle := minPrefixEffect_le_pathEffect pi1
  constructor
  . intro h
    have h1 : 0 <= (c0 : Int) + minPrefixEffect pi1 := by omega
    have h2 : 0 <= (c0 : Int) + pathEffect pi1 := by omega
    have h3 : 0 <= (c0 : Int) + (pathEffect pi1 + minPrefixEffect pi2) := by omega
    refine And.intro h1 ?_
    omega
  . intro h
    have h1 := h.1
    have h2 := h.2
    have hpos : 0 <= (c0 : Int) + pathEffect pi1 := by omega
    omega

/-- Bounded executability decomposes across path concatenation. -/
theorem boundedExecutable_append {alpha Q : Type*} (c0 b : Nat) (pi1 pi2 : List (OCNEdge alpha Q)) :
    BoundedExecutable c0 b (pi1 ++ pi2) <->
      BoundedExecutable c0 b pi1 /\
      BoundedExecutable ((c0 : Int) + pathEffect pi1).toNat b pi2 := by
  simp only [BoundedExecutable, executableFrom_append, maxPrefixEffect_append]
  have hle := minPrefixEffect_le_pathEffect pi1
  constructor
  . intro h
    have he1 := h.1.1
    have he2 := h.1.2
    have hm := h.2
    have hpos : 0 <= (c0 : Int) + pathEffect pi1 := by
      simp only [ExecutableFrom] at he1; omega
    refine And.intro (And.intro he1 (by omega)) (And.intro he2 ?_)
    omega
  . intro h
    have he1 := h.1.1
    have hm1 := h.1.2
    have he2 := h.2.1
    have hm2 := h.2.2
    have hpos : 0 <= (c0 : Int) + pathEffect pi1 := by
      simp only [ExecutableFrom] at he1; omega
    refine And.intro (And.intro he1 he2) ?_
    omega

/-- Executability is monotone in the initial counter value. -/
theorem executableFrom_mono {alpha Q : Type*} {c1 c2 : Nat} {pi : List (OCNEdge alpha Q)}
    (hle : c1 <= c2) (h : ExecutableFrom c1 pi) : ExecutableFrom c2 pi := by
  simp only [ExecutableFrom] at h
  simp only [ExecutableFrom]
  omega

/-- Bounded executability is monotone in the counter ceiling `b`. -/
theorem boundedExecutable_mono_bound {alpha Q : Type*} {c0 b1 b2 : Nat}
    {pi : List (OCNEdge alpha Q)} (hle : b1 <= b2) (h : BoundedExecutable c0 b1 pi) :
    BoundedExecutable c0 b2 pi :=
  And.intro h.1 (by have := h.2; omega)

/-- Bounds on path effect, depth, and height in terms of `pi.length * maxAbsEffect A`. -/
theorem validPath_effect_bounds {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) :
    -((pi.length * maxAbsEffect A : Nat) : Int) <= minPrefixEffect pi /\
    maxPrefixEffect pi <= ((pi.length * maxAbsEffect A : Nat) : Int) /\
    -((pi.length * maxAbsEffect A : Nat) : Int) <= pathEffect pi /\
    pathEffect pi <= ((pi.length * maxAbsEffect A : Nat) : Int) := by
  induction hv with
  | nil _ =>
    simp [minPrefixEffect, maxPrefixEffect, pathEffect]
  | @cons p0 r0 q0 e rest _ _ he _ ih =>
    have hmin := ih.1
    have hmax := ih.2.1
    have heffL := ih.2.2.1
    have heffU := ih.2.2.2
    have habs : e.eff.natAbs <= maxAbsEffect A := hasEdge_abs_le he
    have heL : -((maxAbsEffect A : Nat) : Int) <= e.eff := by omega
    have heU : e.eff <= ((maxAbsEffect A : Nat) : Int) := by omega
    simp only [List.length_cons, Nat.succ_mul, Nat.cast_add, minPrefixEffect, maxPrefixEffect, pathEffect]
    refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (by omega)))

/-- Bridge: valid executable paths correspond exactly to `CounterNet.IsRun` runs. -/
theorem validPath_executable_iff_isRun {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (p q : Q) (c0 c1 : Nat) (w : List alpha) :
    (Exists fun pi => ValidPath A p pi q /\ pathWord pi = w /\ ExecutableFrom c0 pi /\
      (c0 : Int) + pathEffect pi = (c1 : Int)) <->
    (Exists fun cfgs => A.IsRun w cfgs /\
      cfgs.head? = some (p, vec1 c0) /\ cfgs.getLast? = some (q, vec1 c1)) := by
  constructor
  . intro h
    cases h with
    | intro pi hpi =>
      have hv := hpi.1
      have hw := hpi.2.1
      have hex := hpi.2.2.1
      have heff := hpi.2.2.2
      clear hpi
      induction hv generalizing c0 w with
      | nil p =>
        subst hw
        have hc : c0 = c1 := by simp only [pathEffect] at heff; omega
        subst hc
        exact Exists.intro [(p, vec1 c0)] (And.intro (CounterNet.IsRun.single _) (And.intro rfl rfl))
      | @cons p0 r0 q0 e rest hs hd he hrest ih =>
        subst hw
        simp only [ExecutableFrom, minPrefixEffect] at hex
        have hmp := minPrefixEffect_nonpos rest
        have hcNextNonneg : 0 <= (c0 : Int) + e.eff := by omega
        let cNext : Nat := ((c0 : Int) + e.eff).toNat
        have hcNextEq : (c0 : Int) + e.eff = (cNext : Int) := by omega
        have hexRest : ExecutableFrom cNext rest := by
          simp only [ExecutableFrom]
          omega
        have heffRest : (cNext : Int) + pathEffect rest = (c1 : Int) := by
          simp only [pathEffect] at heff
          omega
        cases ih cNext (pathWord rest) rfl hexRest heffRest with
        | intro cfgs hcfgs =>
          have hrun := hcfgs.1
          have hhead := hcfgs.2.1
          have hlast := hcfgs.2.2
          cases cfgs with
          | nil => simp at hhead
          | cons hdCfg tlCfg =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            have htr : Membership.mem A.trans
                (p0, e.sym, CounterNet.vecDiff (vec1 cNext) (vec1 c0), r0) := by
              rw [(vecDiff_vec1_eq_eff1_iff c0 cNext e.eff).mpr hcNextEq]
              rw [<- hs, <- hd]
              exact he
            refine Exists.intro ((p0, vec1 c0) :: (r0, vec1 cNext) :: tlCfg)
              (And.intro (CounterNet.IsRun.step htr hrun) (And.intro rfl ?_))
            simpa using hlast
  . intro h
    cases h with
    | intro cfgs hcfgs =>
      have hrun := hcfgs.1
      have hhead := hcfgs.2.1
      have hlast := hcfgs.2.2
      clear hcfgs
      induction hrun generalizing p c0 with
      | single cfg =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
        have hpq : (p, vec1 c0) = (q, vec1 c1) := hhead.symm.trans hlast
        have hp : p = q := congrArg Prod.fst hpq
        have hc : c0 = c1 := vec1_inj (congrArg Prod.snd hpq)
        subst hp; subst hc
        exact Exists.intro [] (And.intro (ValidPath.nil p)
          (And.intro rfl (And.intro (by simp [ExecutableFrom, minPrefixEffect]) (by simp [pathEffect]))))
      | @step wRest tlCfgs p0 r0 u0 v0 a0 htr hrest ih =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have hp0 : p0 = p := congrArg Prod.fst hhead
        have hu0 : u0 = vec1 c0 := congrArg Prod.snd hhead
        subst hp0; subst hu0
        let cNext : Nat := v0 (Fin.mk 0 Nat.zero_lt_one)
        have hv0 : v0 = vec1 cNext := eq_vec1 v0
        have hlastRest : ((r0, v0) :: tlCfgs).getLast? = some (q, vec1 c1) := by
          simpa using hlast
        have hheadRest : ((r0, v0) :: tlCfgs).head? = some (r0, vec1 cNext) := by
          simp [hv0]
        cases ih r0 cNext hheadRest hlastRest with
        | intro piRest hpiRest =>
          let eVal : Int := (cNext : Int) - (c0 : Int)
          let e : OCNEdge alpha Q := { src := p0, sym := a0, eff := eVal, dst := r0 }
          have he : HasEdge A e := by
            simp only [HasEdge, e]
            have hvd : CounterNet.vecDiff (vec1 cNext) (vec1 c0) = eff1 eVal :=
              (vecDiff_vec1_eq_eff1_iff c0 cNext eVal).mpr (by omega)
            rw [<- hvd, <- hv0]
            exact htr
          refine Exists.intro (e :: piRest) (And.intro (ValidPath.cons rfl rfl he hpiRest.1)
            (And.intro ?_ (And.intro ?_ ?_)))
          . simp only [pathWord, List.map_cons, e]
            have hwRest : piRest.map OCNEdge.sym = wRest := hpiRest.2.1
            rw [hwRest]
          . simp only [ExecutableFrom, minPrefixEffect, e]
            have hexRest := hpiRest.2.2.1
            simp only [ExecutableFrom] at hexRest
            omega
          . simp only [pathEffect, e]
            have heffRest := hpiRest.2.2.2
            omega

/-- Bridge: `b`-bounded valid paths correspond exactly to `b`-bounded `CounterNet.IsRun` runs. -/
theorem validPath_bounded_iff_isRun {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (p q : Q) (c0 c1 b : Nat) (w : List alpha) :
    (Exists fun pi => ValidPath A p pi q /\ pathWord pi = w /\ BoundedExecutable c0 b pi /\
      (c0 : Int) + pathEffect pi = (c1 : Int)) <->
    (Exists fun cfgs => A.IsRun w cfgs /\
      cfgs.head? = some (p, vec1 c0) /\ cfgs.getLast? = some (q, vec1 c1) /\
      (forall cfg, Membership.mem cfgs cfg -> cfg.2 (Fin.mk 0 Nat.zero_lt_one) <= b)) := by
  constructor
  . intro h
    cases h with
    | intro pi hpi =>
      have hv := hpi.1
      have hw := hpi.2.1
      have hb := hpi.2.2.1
      have heff := hpi.2.2.2
      clear hpi
      induction hv generalizing c0 w with
      | nil p =>
        subst hw
        have hc : c0 = c1 := by simp only [pathEffect] at heff; omega
        subst hc
        have hcb : c0 <= b := by
          have hm := hb.2
          simp only [maxPrefixEffect] at hm
          omega
        refine Exists.intro [(p, vec1 c0)]
          (And.intro (CounterNet.IsRun.single _) (And.intro rfl (And.intro rfl ?_)))
        intro cfg hmem
        have hcfg := List.mem_singleton.mp hmem
        subst hcfg
        exact hcb
      | @cons p0 r0 q0 e rest hs hd he hrest ih =>
        subst hw
        have hex := hb.1
        have hmax := hb.2
        simp only [ExecutableFrom, minPrefixEffect] at hex
        simp only [maxPrefixEffect] at hmax
        have hc0b : c0 <= b := by omega
        have hmp := minPrefixEffect_nonpos rest
        have hcNextNonneg : 0 <= (c0 : Int) + e.eff := by omega
        let cNext : Nat := ((c0 : Int) + e.eff).toNat
        have hcNextEq : (c0 : Int) + e.eff = (cNext : Int) := by omega
        have hbRest : BoundedExecutable cNext b rest := by
          refine And.intro ?_ ?_
          . simp only [ExecutableFrom]; omega
          . omega
        have heffRest : (cNext : Int) + pathEffect rest = (c1 : Int) := by
          simp only [pathEffect] at heff
          omega
        cases ih cNext (pathWord rest) rfl hbRest heffRest with
        | intro cfgs hcfgs =>
          have hrun := hcfgs.1
          have hhead := hcfgs.2.1
          have hlast := hcfgs.2.2.1
          have hbd := hcfgs.2.2.2
          cases cfgs with
          | nil => simp at hhead
          | cons hdCfg tlCfg =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            have htr : Membership.mem A.trans
                (p0, e.sym, CounterNet.vecDiff (vec1 cNext) (vec1 c0), r0) := by
              rw [(vecDiff_vec1_eq_eff1_iff c0 cNext e.eff).mpr hcNextEq]
              rw [<- hs, <- hd]
              exact he
            refine Exists.intro ((p0, vec1 c0) :: (r0, vec1 cNext) :: tlCfg)
              (And.intro (CounterNet.IsRun.step htr hrun)
                (And.intro rfl (And.intro (by simpa using hlast) ?_)))
            intro cfg hmem
            cases List.mem_cons.mp hmem with
            | inl hEq => subst hEq; exact hc0b
            | inr hTail => exact hbd cfg hTail
  . intro h
    cases h with
    | intro cfgs hcfgs =>
      have hrun := hcfgs.1
      have hhead := hcfgs.2.1
      have hlast := hcfgs.2.2.1
      have hbd := hcfgs.2.2.2
      clear hcfgs
      induction hrun generalizing p c0 with
      | single cfg =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
        have hpq : (p, vec1 c0) = (q, vec1 c1) := hhead.symm.trans hlast
        have hp : p = q := congrArg Prod.fst hpq
        have hc : c0 = c1 := vec1_inj (congrArg Prod.snd hpq)
        subst hp; subst hc
        have hc0b : c0 <= b := by
          have hmem : Membership.mem [cfg] cfg := List.mem_cons_self
          have h1 := hbd cfg hmem
          rw [hhead] at h1
          exact h1
        refine Exists.intro [] (And.intro (ValidPath.nil p)
          (And.intro rfl (And.intro (And.intro (by simp [ExecutableFrom, minPrefixEffect]) ?_)
            (by simp [pathEffect]))))
        simp only [maxPrefixEffect]; omega
      | @step wRest tlCfgs p0 r0 u0 v0 a0 htr hrest ih =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have hp0 : p0 = p := congrArg Prod.fst hhead
        have hu0 : u0 = vec1 c0 := congrArg Prod.snd hhead
        subst hp0; subst hu0
        let cNext : Nat := v0 (Fin.mk 0 Nat.zero_lt_one)
        have hv0 : v0 = vec1 cNext := eq_vec1 v0
        have hc0b : c0 <= b := hbd (p0, vec1 c0) List.mem_cons_self
        have hbdRest : forall cfg, Membership.mem ((r0, v0) :: tlCfgs) cfg ->
            cfg.2 (Fin.mk 0 Nat.zero_lt_one) <= b :=
          fun cfg hm => hbd cfg (List.mem_cons_of_mem _ hm)
        have hheadRest : ((r0, v0) :: tlCfgs).head? = some (r0, vec1 cNext) := by
          simp [hv0]
        have hlastRest : ((r0, v0) :: tlCfgs).getLast? = some (q, vec1 c1) := by
          simpa using hlast
        cases ih r0 cNext hheadRest hlastRest hbdRest with
        | intro piRest hpiRest =>
          let eVal : Int := (cNext : Int) - (c0 : Int)
          let e : OCNEdge alpha Q := { src := p0, sym := a0, eff := eVal, dst := r0 }
          have he : HasEdge A e := by
            simp only [HasEdge, e]
            have hvd : CounterNet.vecDiff (vec1 cNext) (vec1 c0) = eff1 eVal :=
              (vecDiff_vec1_eq_eff1_iff c0 cNext eVal).mpr (by omega)
            rw [<- hvd, <- hv0]
            exact htr
          refine Exists.intro (e :: piRest) (And.intro (ValidPath.cons rfl rfl he hpiRest.1)
            (And.intro ?_ (And.intro (And.intro ?_ ?_) ?_)))
          . simp only [pathWord, List.map_cons, e]
            have hwRest : piRest.map OCNEdge.sym = wRest := hpiRest.2.1
            rw [hwRest]
          . simp only [ExecutableFrom, minPrefixEffect, e]
            have hexRest := hpiRest.2.2.1.1
            simp only [ExecutableFrom] at hexRest
            omega
          . simp only [maxPrefixEffect, e]
            have hmaxRest := hpiRest.2.2.1.2
            omega
          . simp only [pathEffect, e]
            have heffRest := hpiRest.2.2.2
            omega

/-- Accepting run predicate starting from an arbitrary configuration `(s0, c0)`. -/
def IsAcceptingFrom {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) (w : List alpha)
    (cfgs : List (Prod Q (Fin 1 -> Nat))) : Prop :=
  A.IsRun w cfgs /\
    cfgs.head? = some (s0, vec1 c0) /\
    Exists fun qf => Exists fun vf =>
      cfgs.getLast? = some (qf, vf) /\ Membership.mem A.final qf

/-- Language `L(s0, c0)` accepted by one-counter net `A` from initial configuration `(s0, c0)`. -/
def LangFrom {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) (w : List alpha) : Prop :=
  Exists fun cfgs => IsAcceptingFrom A s0 c0 w cfgs

/-- `b`-bounded accepting run predicate starting from `(s0, c0)`. -/
def IsBoundedAccepting {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (w : List alpha)
    (cfgs : List (Prod Q (Fin 1 -> Nat))) : Prop :=
  IsAcceptingFrom A s0 c0 w cfgs /\
    forall cfg, Membership.mem cfgs cfg -> cfg.2 (Fin.mk 0 Nat.zero_lt_one) <= b

/-- `b`-bounded language `L^{<= b}(s0, c0)` accepted by `A` from `(s0, c0)`. -/
def BoundedLangFrom {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (w : List alpha) : Prop :=
  Exists fun cfgs => IsBoundedAccepting A s0 c0 b w cfgs

/-- Path-based characterization of `LangFrom`. -/
theorem langFrom_iff_path {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) (w : List alpha) :
    LangFrom A s0 c0 w <->
      Exists fun qf => Exists fun pi =>
        ValidPath A s0 pi qf /\ Membership.mem A.final qf /\ pathWord pi = w /\ ExecutableFrom c0 pi := by
  constructor
  . intro h
    cases h with
    | intro cfgs hcfgs =>
      cases hcfgs.2.2 with
      | intro qf hqf =>
        cases hqf with
        | intro vf hvf =>
          let c1 : Nat := vf (Fin.mk 0 Nat.zero_lt_one)
          have hvfEq : vf = vec1 c1 := eq_vec1 vf
          have hlast' : cfgs.getLast? = some (qf, vec1 c1) := by
            rw [<- hvfEq]; exact hvf.1
          have hrun := (validPath_executable_iff_isRun A s0 qf c0 c1 w).mpr
            (Exists.intro cfgs (And.intro hcfgs.1 (And.intro hcfgs.2.1 hlast')))
          cases hrun with
          | intro pi hpi =>
            exact Exists.intro qf (Exists.intro pi
              (And.intro hpi.1 (And.intro hvf.2 (And.intro hpi.2.1 hpi.2.2.1))))
  . intro h
    cases h with
    | intro qf hqf =>
      cases hqf with
      | intro pi hpi =>
        have hpos : 0 <= (c0 : Int) + pathEffect pi := by
          have hle := minPrefixEffect_le_pathEffect pi
          have hex := hpi.2.2.2
          simp only [ExecutableFrom] at hex
          omega
        let c1 : Nat := ((c0 : Int) + pathEffect pi).toNat
        have heff : (c0 : Int) + pathEffect pi = (c1 : Int) := by omega
        have hrun := (validPath_executable_iff_isRun A s0 qf c0 c1 w).mp
          (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 heff))))
        cases hrun with
        | intro cfgs hcfgs =>
          exact Exists.intro cfgs (And.intro hcfgs.1 (And.intro hcfgs.2.1
            (Exists.intro qf (Exists.intro (vec1 c1) (And.intro hcfgs.2.2 hpi.2.1)))))

/-- Path-based characterization of `BoundedLangFrom`. -/
theorem boundedLangFrom_iff_path {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (w : List alpha) :
    BoundedLangFrom A s0 c0 b w <->
      Exists fun qf => Exists fun pi =>
        ValidPath A s0 pi qf /\ Membership.mem A.final qf /\ pathWord pi = w /\ BoundedExecutable c0 b pi := by
  constructor
  . intro h
    cases h with
    | intro cfgs hcfgs =>
      cases hcfgs.1.2.2 with
      | intro qf hqf =>
        cases hqf with
        | intro vf hvf =>
          let c1 : Nat := vf (Fin.mk 0 Nat.zero_lt_one)
          have hvfEq : vf = vec1 c1 := eq_vec1 vf
          have hlast' : cfgs.getLast? = some (qf, vec1 c1) := by
            rw [<- hvfEq]; exact hvf.1
          have hrun := (validPath_bounded_iff_isRun A s0 qf c0 c1 b w).mpr
            (Exists.intro cfgs (And.intro hcfgs.1.1
              (And.intro hcfgs.1.2.1 (And.intro hlast' hcfgs.2))))
          cases hrun with
          | intro pi hpi =>
            exact Exists.intro qf (Exists.intro pi
              (And.intro hpi.1 (And.intro hvf.2 (And.intro hpi.2.1 hpi.2.2.1))))
  . intro h
    cases h with
    | intro qf hqf =>
      cases hqf with
      | intro pi hpi =>
        have hpos : 0 <= (c0 : Int) + pathEffect pi := by
          have hle := minPrefixEffect_le_pathEffect pi
          have hex := hpi.2.2.2.1
          simp only [ExecutableFrom] at hex
          omega
        let c1 : Nat := ((c0 : Int) + pathEffect pi).toNat
        have heff : (c0 : Int) + pathEffect pi = (c1 : Int) := by omega
        have hrun := (validPath_bounded_iff_isRun A s0 qf c0 c1 b w).mp
          (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 heff))))
        cases hrun with
        | intro cfgs hcfgs =>
          exact Exists.intro cfgs (And.intro (And.intro hcfgs.1 (And.intro hcfgs.2.1
            (Exists.intro qf (Exists.intro (vec1 c1) (And.intro hcfgs.2.2.1 hpi.2.1))))) hcfgs.2.2.2)

/-- Coincidence with `Almagor24CounterNetDimensionCore.CounterNet.language` at `c0 = 0, init = {s0}`. -/
theorem langFrom_zero_eq_language {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (hinit : A.init = {s0}) (w : List alpha) :
    LangFrom A s0 0 w <-> Membership.mem A.language w := by
  constructor
  . intro h
    cases h with
    | intro cfgs hcfgs =>
      cases hcfgs.2.2 with
      | intro qf hqf =>
        cases hqf with
        | intro vf hvf =>
          refine Exists.intro cfgs (And.intro hcfgs.1 (And.intro ?_ ?_))
          . refine Exists.intro s0 (Exists.intro (vec1 0) (And.intro hcfgs.2.1 (And.intro ?_ ?_)))
            . rw [hinit]; exact Finset.mem_singleton_self s0
            . funext j; rfl
          . exact Exists.intro qf (Exists.intro vf hvf)
  . intro h
    cases h with
    | intro cfgs hcfgs =>
      cases hcfgs.2.1 with
      | intro q0 hq0 =>
        cases hq0 with
        | intro v0 hv0 =>
          cases hcfgs.2.2 with
          | intro qf hqf =>
            cases hqf with
            | intro vf hvf =>
              have hq0Eq : q0 = s0 := by
                have hm := hv0.2.1
                rw [hinit, Finset.mem_singleton] at hm
                exact hm
              subst hq0Eq
              have hv0Eq : v0 = vec1 0 := by
                rw [hv0.2.2]; funext j; rfl
              have hhead : cfgs.head? = some (q0, vec1 0) := by
                rw [<- hv0Eq]; exact hv0.1
              exact Exists.intro cfgs (And.intro hcfgs.1 (And.intro hhead
                (Exists.intro qf (Exists.intro vf hvf))))

/-- Monotonicity of `LangFrom` in the initial counter value. -/
theorem langFrom_mono {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) {c1 c2 : Nat} (hle : c1 <= c2) (w : List alpha) :
    LangFrom A s0 c1 w -> LangFrom A s0 c2 w := by
  intro h
  rw [langFrom_iff_path] at h
  rw [langFrom_iff_path]
  cases h with
  | intro qf hqf =>
    cases hqf with
    | intro pi hpi =>
      exact Exists.intro qf (Exists.intro pi
        (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 (executableFrom_mono hle hpi.2.2.2)))))

/-- Monotonicity of `BoundedLangFrom` in the counter ceiling `b`. -/
theorem boundedLangFrom_mono {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) {b1 b2 : Nat} (hle : b1 <= b2) (w : List alpha) :
    BoundedLangFrom A s0 c0 b1 w -> BoundedLangFrom A s0 c0 b2 w := by
  intro h
  rw [boundedLangFrom_iff_path] at h
  rw [boundedLangFrom_iff_path]
  cases h with
  | intro qf hqf =>
    cases hqf with
    | intro pi hpi =>
      exact Exists.intro qf (Exists.intro pi
        (And.intro hpi.1 (And.intro hpi.2.1
          (And.intro hpi.2.2.1 (boundedExecutable_mono_bound hle hpi.2.2.2)))))

/-- Ordinary universality of `A` from `(s0, c0)`. -/
def IsUniversalFrom {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) : Prop :=
  forall w : List alpha, LangFrom A s0 c0 w

/-- Initial-value universality: there exists `c0` making `L(s0, c0)` universal. -/
def IsInitialValUniversal {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  Exists fun c0 => IsUniversalFrom A s0 c0

/-- Bounded universality: there exists `b` making `L^{<= b}(s0, c0)` universal. -/
def IsBoundedUniversal {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) : Prop :=
  Exists fun b => forall w : List alpha, BoundedLangFrom A s0 c0 b w

/-- Unambiguity of `A` from `(s0, c0)`: every word admits at most one accepting edge path. -/
def IsUnambiguousFrom {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) : Prop :=
  forall (w : List alpha) (q1 q2 : Q) (pi1 pi2 : List (OCNEdge alpha Q)),
    ValidPath A s0 pi1 q1 -> Membership.mem A.final q1 -> pathWord pi1 = w -> ExecutableFrom c0 pi1 ->
    ValidPath A s0 pi2 q2 -> Membership.mem A.final q2 -> pathWord pi2 = w -> ExecutableFrom c0 pi2 ->
    pi1 = pi2

/-- Structural unambiguity: unambiguous from `(s0, c0)` for every initial counter `c0`. -/
def IsStructurallyUnambiguous {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  forall c0 : Nat, IsUnambiguousFrom A s0 c0

/-- Underlying NFA acceptance (ignoring counter effects) from `s0`. -/
def UnderlyingNFALang {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (w : List alpha) : Prop :=
  Exists fun qf => Exists fun pi =>
    ValidPath A s0 pi qf /\ Membership.mem A.final qf /\ pathWord pi = w

/-- State space for embedding a one-way `CounterNet alpha Q 1` into `AlmagorCY25.TwoWayOCN`. -/
inductive TwoWayEmbState (Q : Type) : Type where
  | start : TwoWayEmbState Q
  | run (q : Q) : TwoWayEmbState Q
  | acc : TwoWayEmbState Q
  deriving DecidableEq, Repr

/-- Embeds a finite one-way one-counter net `(A, s0)` as a right-moving `TwoWayOCN` over `fullTape w`. -/
noncomputable def oneWayToTwoWayOCN {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : TwoWayOCN (TwoWayEmbState Q) alpha where
  qinit := TwoWayEmbState.start
  qacc := TwoWayEmbState.acc
  trans :=
    (TwoWayEmbState.start, TapeSym.leftEnd, 0, Dir.R, TwoWayEmbState.run s0) ::
    ((A.trans.toList.map fun t =>
      (TwoWayEmbState.run t.1, TapeSym.sym t.2.1,
       t.2.2.1 (Fin.mk 0 Nat.zero_lt_one), Dir.R, TwoWayEmbState.run t.2.2.2)) ++
    (A.final.toList.map fun qf =>
      (TwoWayEmbState.run qf, TapeSym.rightEnd, 0, Dir.L, TwoWayEmbState.acc)))

private theorem fullTape_len_eq {alpha : Type} (w : List alpha) :
    (fullTape w).length = w.length + 2 := by
  simp [fullTape, prefixTape]

private theorem fullTape_sym_at {alpha : Type} (w : List alpha) (i : Nat)
    (hi : i < w.length) (hp : i + 1 < (fullTape w).length) :
    (fullTape w)[i + 1]'hp = TapeSym.sym (w[i]'hi) := by
  simp only [fullTape, prefixTape]
  rw [List.getElem_append_left (by simp; omega)]
  simp only [List.getElem_cons_succ, List.getElem_map]

private theorem fullTape_left_at {alpha : Type} (w : List alpha)
    (hp : 0 < (fullTape w).length) :
    (fullTape w)[0]'hp = TapeSym.leftEnd := by
  simp [fullTape, prefixTape]

private theorem fullTape_right_at {alpha : Type} (w : List alpha)
    (hp : w.length + 1 < (fullTape w).length) :
    (fullTape w)[w.length + 1]'hp = TapeSym.rightEnd := by
  simp only [fullTape, prefixTape]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Every embedded `oneWayToTwoWayOCN` is well-formed (`IsWellFormed`). -/
theorem oneWayToTwoWayOCN_isWellFormed {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) :
    (oneWayToTwoWayOCN A s0).IsWellFormed := by
  intro q sig e d q' hmem
  simp only [oneWayToTwoWayOCN, List.mem_cons, List.mem_append, List.mem_map] at hmem
  rcases hmem with h0 | hrest
  . simp only [Prod.mk.injEq] at h0
    rw [h0.2.1, h0.2.2.2.1]
    exact And.intro (fun _ => rfl) (fun h => by cases h)
  . rcases hrest with ht | hq
    . cases ht with
      | intro t hti =>
        have hEq := hti.2
        simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.2.1, <- hEq.2.2.2.1]
        exact And.intro (fun h => by cases h) (fun h => by cases h)
    . cases hq with
      | intro qf hqi =>
        have hEq := hqi.2
        simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.2.1, <- hEq.2.2.2.1]
        exact And.intro (fun h => by cases h) (fun _ => rfl)

private theorem emb_steps_of_validPath {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (w : List alpha) :
    forall (pi : List (OCNEdge alpha Q)) (p q : Q) (c0 c1 idx : Nat),
      ValidPath A p pi q ->
      ExecutableFrom c0 pi ->
      (c0 : Int) + pathEffect pi = (c1 : Int) ->
      (hlen : idx + pi.length <= w.length) ->
      (forall j (hj : j < pi.length),
        (pi[j]'hj).sym = w[idx + j]'(by omega)) ->
      (oneWayToTwoWayOCN A s0).Steps (fullTape w) pi.length
        (OCNCfg.mk (TwoWayEmbState.run p) c0 (idx + 1))
        (OCNCfg.mk (TwoWayEmbState.run q) c1 (idx + pi.length + 1)) := by
  intro pi
  induction pi with
  | nil =>
    intro p q c0 c1 idx hv _ heff _ _
    cases hv
    have hc : c0 = c1 := by simp only [pathEffect] at heff; omega
    subst hc
    simpa using TwoWayOCN.Steps.refl (OCNCfg.mk (TwoWayEmbState.run p) c0 (idx + 1))
  | cons e rest ih =>
    intro p q c0 c1 idx hv hex heff hlen hmatch
    cases hv with
    | cons hs hd he hrest =>
      subst hd
      simp only [ExecutableFrom, minPrefixEffect] at hex
      have hmp := minPrefixEffect_nonpos rest
      have hcNextNonneg : 0 <= (c0 : Int) + e.eff := by omega
      let cNext : Nat := ((c0 : Int) + e.eff).toNat
      have hcNextEq : (c0 : Int) + e.eff = (cNext : Int) := by omega
      have hidxLt : idx < w.length := by simp only [List.length_cons] at hlen; omega
      have hpLt : idx + 1 < (fullTape w).length := by rw [fullTape_len_eq]; omega
      have hsym : (fullTape w)[idx + 1]'hpLt = TapeSym.sym e.sym := by
        rw [fullTape_sym_at w idx hidxLt hpLt]
        have hm0 := hmatch 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero, Nat.add_zero] at hm0
        rw [hm0]
      have htr : Membership.mem (oneWayToTwoWayOCN A s0).trans
          (TwoWayEmbState.run p, TapeSym.sym e.sym, e.eff, Dir.R, TwoWayEmbState.run e.dst) := by
        simp only [oneWayToTwoWayOCN, List.mem_cons, List.mem_append, List.mem_map]
        right; left
        refine Exists.intro (e.src, e.sym, eff1 e.eff, e.dst) (And.intro ?_ ?_)
        . exact Finset.mem_toList.mpr he
        . simp [eff1, hs]
      have hstep : (oneWayToTwoWayOCN A s0).Step (fullTape w)
          (OCNCfg.mk (TwoWayEmbState.run p) c0 (idx + 1))
          (OCNCfg.mk (TwoWayEmbState.run e.dst) cNext (idx + 2)) := by
        refine And.intro (fun h => by cases h)
          (Exists.intro hpLt (Exists.intro e.eff (Exists.intro Dir.R
            (And.intro ?_ (And.intro hcNextEq ?_)))))
        . rw [hsym]; exact htr
        . simp only [movePos]
          have hlt2 : idx + 1 + 1 < (fullTape w).length := by rw [fullTape_len_eq]; omega
          rw [ite_eq_left hlt2]
      have hexRest : ExecutableFrom cNext rest := by
        simp only [ExecutableFrom]; omega
      have heffRest : (cNext : Int) + pathEffect rest = (c1 : Int) := by
        simp only [pathEffect] at heff; omega
      have hlenRest : (idx + 1) + rest.length <= w.length := by
        simp only [List.length_cons] at hlen; omega
      have hmatchRest : forall j (hj : j < rest.length),
          (rest[j]'hj).sym = w[(idx + 1) + j]'(by omega) := by
        intro j hj
        have hm := hmatch (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ] at hm
        have hidxEq : idx + (j + 1) = (idx + 1) + j := by omega
        simpa [hidxEq] using hm
      have hstepsRest := ih e.dst q cNext c1 (idx + 1) hrest hexRest heffRest hlenRest hmatchRest
      have hposEq : idx + (e :: rest).length + 1 = (idx + 1) + rest.length + 1 := by
        simp only [List.length_cons]; omega
      rw [hposEq, List.length_cons]
      exact TwoWayOCN.Steps.step hstep hstepsRest

private theorem validPath_of_emb_steps {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (w : List alpha) :
    forall (n : Nat) (p : Q) (c0 idx : Nat) (cEnd : OCNCfg (TwoWayEmbState Q)),
      (oneWayToTwoWayOCN A s0).Steps (fullTape w) n
        (OCNCfg.mk (TwoWayEmbState.run p) c0 (idx + 1)) cEnd ->
      cEnd.q = TwoWayEmbState.acc ->
      idx <= w.length ->
      Exists fun qf => Exists fun pi =>
        ValidPath A p pi qf /\ Membership.mem A.final qf /\
        pathWord pi = w.drop idx /\ ExecutableFrom c0 pi := by
  intro n
  induction n with
  | zero =>
    intro p c0 idx cEnd hsteps hacc _
    cases hsteps
    cases hacc
  | succ n ih =>
    intro p c0 idx cEnd hsteps hacc hidx
    cases hsteps with
    | @step _ _ c2 _ hst hrest =>
      cases hst.2 with
      | intro hp h1 =>
        cases h1 with
        | intro e h2 =>
          cases h2 with
          | intro d h3 =>
            have htr := h3.1
            have heq := h3.2.1
            have hmv := h3.2.2
            simp only [oneWayToTwoWayOCN, List.mem_cons, List.mem_append, List.mem_map] at htr
            rcases htr with h0 | htrRest
            . simp only [Prod.mk.injEq] at h0
              cases h0.1
            . rcases htrRest with ht | hqfEx
              . cases ht with
                | intro t hti =>
                  have hEq := hti.2
                  simp only [Prod.mk.injEq] at hEq
                  have hq1 : TwoWayEmbState.run t.1 = TwoWayEmbState.run p := hEq.1
                  have hsym : TapeSym.sym t.2.1 = (fullTape w)[idx + 1]'hp := hEq.2.1
                  have heff : t.2.2.1 (Fin.mk 0 Nat.zero_lt_one) = e := hEq.2.2.1
                  have hd : Dir.R = d := hEq.2.2.2.1
                  have hq2 : TwoWayEmbState.run t.2.2.2 = c2.q := hEq.2.2.2.2
                  have hsymAt := hsym.symm
                  have hidxLt : idx < w.length := by
                    by_cases hlt : idx < w.length
                    . exact hlt
                    . have hEqLen : idx = w.length := by omega
                      subst hEqLen
                      have hR := fullTape_right_at w hp
                      rw [hR] at hsymAt
                      cases hsymAt
                  have hsymW : (fullTape w)[idx + 1]'hp = TapeSym.sym (w[idx]'hidxLt) :=
                    fullTape_sym_at w idx hidxLt hp
                  rw [hsymW] at hsymAt
                  injection hsymAt with hletter
                  have hq1' : t.1 = p := by injection hq1
                  have hpos2 : c2.pos = idx + 2 := by
                    subst hd
                    simp only [movePos] at hmv
                    by_cases hlt2 : idx + 1 + 1 < (fullTape w).length
                    . rw [ite_eq_left hlt2] at hmv
                      injection hmv with hmv'
                      omega
                    . rw [ite_eq_right hlt2] at hmv
                      cases hmv
                  have hc2q : c2.q = TwoWayEmbState.run t.2.2.2 := hq2.symm
                  have hrest' : (oneWayToTwoWayOCN A s0).Steps (fullTape w) n
                      (OCNCfg.mk (TwoWayEmbState.run t.2.2.2) c2.cnt ((idx + 1) + 1)) cEnd := by
                    have hc2Eq : c2 = OCNCfg.mk (TwoWayEmbState.run t.2.2.2) c2.cnt ((idx + 1) + 1) := by
                      cases c2 with
                      | mk q2 cnt2 pos2 =>
                        simp only at hc2q hpos2
                        subst hc2q
                        have hpeq : pos2 = idx + 1 + 1 := by omega
                        subst hpeq
                        rfl
                    rwa [<- hc2Eq]
                  cases ih t.2.2.2 c2.cnt (idx + 1) cEnd hrest' hacc (by omega) with
                  | intro qf hqf =>
                    cases hqf with
                    | intro piRest hpiRest =>
                      let ed : OCNEdge alpha Q := { src := p, sym := t.2.1, eff := e, dst := t.2.2.2 }
                      have hed : HasEdge A ed := by
                        simp only [HasEdge, ed]
                        have htIn : Membership.mem A.trans t := Finset.mem_toList.mp hti.1
                        have hte : t.2.2.1 = eff1 e := by
                          have h1 := eq_eff1 t.2.2.1
                          rw [<- heff]
                          exact h1
                        have htTuple : (p, t.2.1, eff1 e, t.2.2.2) = t := by
                          cases t with
                          | mk s1 rest1 =>
                            cases rest1 with
                            | mk a1 rest2 =>
                              cases rest2 with
                              | mk v1 s2 =>
                                simp only at hq1' hte
                                rw [hq1', hte]
                        rw [htTuple]
                        exact htIn
                      refine Exists.intro qf (Exists.intro (ed :: piRest)
                        (And.intro (ValidPath.cons rfl rfl hed hpiRest.1)
                          (And.intro hpiRest.2.1 (And.intro ?_ ?_))))
                      . simp only [pathWord, List.map_cons, ed]
                        have hwRest : piRest.map OCNEdge.sym = w.drop (idx + 1) := hpiRest.2.2.1
                        rw [<- hletter, hwRest]
                        exact List.cons_getElem_drop_succ (h := hidxLt)
                      . simp only [ExecutableFrom, minPrefixEffect, ed]
                        have hexRest := hpiRest.2.2.2
                        simp only [ExecutableFrom] at hexRest
                        simp only at heq
                        omega
              . cases hqfEx with
                | intro qf hqi =>
                  have hEq := hqi.2
                  simp only [Prod.mk.injEq] at hEq
                  have hq1 : TwoWayEmbState.run qf = TwoWayEmbState.run p := hEq.1
                  have hsym : TapeSym.rightEnd = (fullTape w)[idx + 1]'hp := hEq.2.1
                  have hq1' : qf = p := by injection hq1
                  subst hq1'
                  have hidxEq : idx = w.length := by
                    by_cases hlt : idx < w.length
                    . have hS := fullTape_sym_at w idx hlt hp
                      rw [hS] at hsym
                      cases hsym
                    . omega
                  subst hidxEq
                  have hfin : Membership.mem A.final qf := Finset.mem_toList.mp hqi.1
                  refine Exists.intro qf (Exists.intro []
                    (And.intro (ValidPath.nil qf) (And.intro hfin (And.intro ?_ ?_))))
                  . simp [pathWord]
                  . simp [ExecutableFrom, minPrefixEffect]

/-- Exact language equivalence between one-way `CounterNet alpha Q 1` from `(s0, 0)` and
its embedded right-moving `AlmagorCY25.TwoWayOCN`. -/
theorem oneWayToTwoWayOCN_accepts_iff {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (w : List alpha) :
    (oneWayToTwoWayOCN A s0).accepts w <-> LangFrom A s0 0 w := by
  rw [langFrom_iff_path]
  constructor
  . intro hacc
    cases hacc with
    | intro n hn =>
      cases hn with
      | intro cEnd hcEnd =>
        have hsteps := hcEnd.1
        have hq := hcEnd.2
        cases hsteps with
        | refl _ => cases hq
        | @step _ _ c2 _ hst hrest =>
          cases hst.2 with
          | intro hp h1 =>
            cases h1 with
            | intro e h2 =>
              cases h2 with
              | intro d h3 =>
                have htr := h3.1
                have heq := h3.2.1
                have hmv := h3.2.2
                simp only [oneWayToTwoWayOCN, List.mem_cons, List.mem_append, List.mem_map] at htr
                rcases htr with h0 | htrRest
                . simp only [Prod.mk.injEq] at h0
                  have he : e = 0 := h0.2.2.1
                  have hd : d = Dir.R := h0.2.2.2.1
                  have hq2 : c2.q = TwoWayEmbState.run s0 := h0.2.2.2.2
                  have hc2cnt : c2.cnt = 0 := by simp only at heq; subst he; omega
                  have hc2pos : c2.pos = 1 := by
                    subst hd
                    simp only [movePos] at hmv
                    have hlt1 : 0 + 1 < (fullTape w).length := by rw [fullTape_len_eq]; omega
                    rw [ite_eq_left hlt1] at hmv
                    injection hmv with hmv'
                    omega
                  have hc2q : c2.q = TwoWayEmbState.run s0 := hq2
                  have hc2Eq : c2 = OCNCfg.mk (TwoWayEmbState.run s0) 0 1 := by
                    cases c2; simp only at hc2q hc2cnt hc2pos
                    subst hc2q; subst hc2cnt; subst hc2pos; rfl
                  rw [hc2Eq] at hrest
                  cases validPath_of_emb_steps A s0 w _ s0 0 0 cEnd hrest hq (Nat.zero_le _) with
                  | intro qf hqf =>
                    cases hqf with
                    | intro pi hpi =>
                      have hw := hpi.2.2.1
                      simp only [List.drop_zero] at hw
                      exact Exists.intro qf (Exists.intro pi
                        (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hw hpi.2.2.2))))
                . rcases htrRest with ht | hqfEx
                  . cases ht with
                    | intro _ hti =>
                      have hEq := hti.2
                      simp only [Prod.mk.injEq] at hEq
                      cases hEq.1
                  . cases hqfEx with
                    | intro _ hqi =>
                      have hEq := hqi.2
                      simp only [Prod.mk.injEq] at hEq
                      cases hEq.1
  . intro h
    cases h with
    | intro qf hqf =>
      cases hqf with
      | intro pi hpi =>
        have hv := hpi.1
        have hfin := hpi.2.1
        have hw := hpi.2.2.1
        have hex := hpi.2.2.2
        have hpos : 0 <= (0 : Int) + pathEffect pi := by
          have hle := minPrefixEffect_le_pathEffect pi
          simp only [ExecutableFrom] at hex
          omega
        let c1 : Nat := ((0 : Int) + pathEffect pi).toNat
        have heff : (0 : Int) + pathEffect pi = (c1 : Int) := by omega
        have hlen : pi.length = w.length := by
          have h1 := congrArg List.length hw
          rwa [pathWord_length] at h1
        have hstep0 : (oneWayToTwoWayOCN A s0).Step (fullTape w)
            (OCNCfg.mk TwoWayEmbState.start 0 0) (OCNCfg.mk (TwoWayEmbState.run s0) 0 1) := by
          have hp0 : 0 < (fullTape w).length := by rw [fullTape_len_eq]; omega
          refine And.intro (fun h => by cases h)
            (Exists.intro hp0 (Exists.intro 0 (Exists.intro Dir.R
              (And.intro ?_ (And.intro rfl ?_)))))
          . rw [fullTape_left_at w hp0]
            simp [oneWayToTwoWayOCN]
          . simp only [movePos]
            have hlt1 : 0 + 1 < (fullTape w).length := by rw [fullTape_len_eq]; omega
            rw [ite_eq_left hlt1]
        have hmid := emb_steps_of_validPath A s0 w pi s0 qf 0 c1 0 hv hex heff (by omega) (by
          intro j hj
          have hj' : j < (pathWord pi).length := by rw [pathWord_length]; exact hj
          have hget : (pathWord pi)[j]'hj' = w[j]'(by omega) := by
            subst hw; rfl
          simpa [pathWord] using hget)
        have hstepEnd : (oneWayToTwoWayOCN A s0).Step (fullTape w)
            (OCNCfg.mk (TwoWayEmbState.run qf) c1 (w.length + 1))
            (OCNCfg.mk TwoWayEmbState.acc c1 w.length) := by
          have hpR : w.length + 1 < (fullTape w).length := by rw [fullTape_len_eq]; omega
          refine And.intro (fun h => by cases h)
            (Exists.intro hpR (Exists.intro 0 (Exists.intro Dir.L
              (And.intro ?_ (And.intro (by simp) ?_)))))
          . rw [fullTape_right_at w hpR]
            simp only [oneWayToTwoWayOCN, List.mem_cons, List.mem_append, List.mem_map]
            right; right
            exact Exists.intro qf (And.intro (Finset.mem_toList.mpr hfin) rfl)
          . simp only [movePos]
            have hne : Not (w.length + 1 = 0) := by omega
            have hlt : w.length + 1 - 1 < (fullTape w).length := by rw [fullTape_len_eq]; omega
            rw [ite_eq_right hne, ite_eq_left hlt]
            simp
        have hmid' : (oneWayToTwoWayOCN A s0).Steps (fullTape w)
            pi.length (OCNCfg.mk (TwoWayEmbState.run s0) 0 1)
            (OCNCfg.mk (TwoWayEmbState.run qf) c1 (w.length + 1)) := by
          simpa [hlen] using hmid
        have hfull := TwoWayOCN.Steps.step hstep0 (TwoWayOCN.steps_snoc hmid' hstepEnd)
        exact Exists.intro (pi.length + 1 + 1)
          (Exists.intro (OCNCfg.mk TwoWayEmbState.acc c1 w.length) (And.intro hfull rfl))

/-! ## Section 2: Cycles, Nadirs, Observation 3, and Simple-Cycle Extraction -/

/-- Repeating an edge path `k` times. -/
def repeatPath {alpha Q : Type*} : Nat -> List (OCNEdge alpha Q) -> List (OCNEdge alpha Q)
  | 0, _ => []
  | k + 1, gamma => gamma ++ repeatPath k gamma

/-- Length of `repeatPath k gamma` is `k * gamma.length`. -/
theorem repeatPath_length {alpha Q : Type*} (k : Nat) (gamma : List (OCNEdge alpha Q)) :
    (repeatPath k gamma).length = k * gamma.length := by
  induction k with
  | zero => simp [repeatPath]
  | succ k ih =>
    simp only [repeatPath, List.length_append, ih, Nat.succ_mul]
    omega

/-- Effect of `repeatPath k gamma` is `(k : Int) * pathEffect gamma`. -/
theorem repeatPath_effect {alpha Q : Type*} (k : Nat) (gamma : List (OCNEdge alpha Q)) :
    pathEffect (repeatPath k gamma) = (k : Int) * pathEffect gamma := by
  induction k with
  | zero => simp [repeatPath, pathEffect]
  | succ k ih =>
    simp only [repeatPath, pathEffect_append, ih, Nat.cast_add, Nat.cast_one]
    have h : ((k : Int) + 1) * pathEffect gamma = pathEffect gamma + (k : Int) * pathEffect gamma := by
      rw [Int.add_mul, Int.one_mul, Int.add_comm]
    omega

/-- Validity of `repeatPath k gamma` on a cycle at `q`. -/
theorem validPath_repeatPath {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} {gamma : List (OCNEdge alpha Q)}
    (hc : ValidPath A q gamma q) (k : Nat) :
    ValidPath A q (repeatPath k gamma) q := by
  induction k with
  | zero => exact ValidPath.nil q
  | succ k ih => exact validPath_append hc ih

/-- Concatenating `repeatPath k1 gamma` and `repeatPath k2 gamma` equals `repeatPath (k1 + k2) gamma`. -/
theorem repeatPath_add {alpha Q : Type*} (k1 k2 : Nat) (gamma : List (OCNEdge alpha Q)) :
    repeatPath k1 gamma ++ repeatPath k2 gamma = repeatPath (k1 + k2) gamma := by
  induction k1 with
  | zero => simp [repeatPath]
  | succ k1 ih =>
    simp only [repeatPath, List.append_assoc, ih, Nat.succ_add]

/-- Minimum prefix effect of `repeatPath k gamma` for a non-negative cycle (`k >= 1`). -/
theorem repeatPath_minPrefixEffect_nonneg {alpha Q : Type*} {gamma : List (OCNEdge alpha Q)}
    (hnn : 0 <= pathEffect gamma) :
    forall k, 1 <= k -> minPrefixEffect (repeatPath k gamma) = minPrefixEffect gamma := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [repeatPath, List.append_nil]
    | succ k' =>
      rw [repeatPath, minPrefixEffect_append]
      rw [ih (Nat.succ_le_succ (Nat.zero_le _))]
      omega

/-- Minimum prefix effect of `repeatPath k gamma` for a good cycle (`effect >= 0`, `minPrefix = 0`). -/
theorem repeatPath_minPrefixEffect_good {alpha Q : Type*} {gamma : List (OCNEdge alpha Q)}
    (hnn : 0 <= pathEffect gamma) (hmp : minPrefixEffect gamma = 0) (k : Nat) :
    minPrefixEffect (repeatPath k gamma) = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    rw [repeatPath_minPrefixEffect_nonneg hnn (k' + 1) (Nat.succ_le_succ (Nat.zero_le _)), hmp]

/-- Minimum prefix effect of `repeatPath k gamma` for a negative cycle (`k >= 1`):
the last iteration attains the minimum `(k - 1) * effect(gamma) + minPrefixEffect(gamma)`. -/
theorem repeatPath_minPrefixEffect_neg {alpha Q : Type*} {gamma : List (OCNEdge alpha Q)}
    (hneg : pathEffect gamma < 0) :
    forall k, 1 <= k ->
      minPrefixEffect (repeatPath k gamma) =
        ((k - 1 : Nat) : Int) * pathEffect gamma + minPrefixEffect gamma := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [repeatPath, List.append_nil, Nat.sub_self, Nat.cast_zero, Int.zero_mul, Int.zero_add]
    | succ k' =>
      rw [repeatPath, minPrefixEffect_append]
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le _))
      rw [ih']
      have hk1 : ((k' + 1 : Nat) : Int) * pathEffect gamma =
          pathEffect gamma + (k' : Int) * pathEffect gamma := by
        rw [Nat.cast_add, Nat.cast_one, Int.add_mul, Int.one_mul, Int.add_comm]
      have hle : (k' : Int) * pathEffect gamma <= 0 := by
        have hk0 : (0 : Int) <= (k' : Int) := Int.natCast_nonneg k'
        exact Int.mul_nonpos_of_nonneg_of_nonpos hk0 (Int.le_of_lt hneg)
      have hsub1 : k' + 1 + 1 - 1 = k' + 1 := by omega
      have hsub0 : k' + 1 - 1 = k' := by omega
      rw [hsub1, hsub0]
      omega

/-- Exact bounds on `minPrefixEffect` and `maxPrefixEffect` of a repeated zero-effect cycle. -/
theorem repeatPath_zero_bounds {alpha Q : Type*} {gamma : List (OCNEdge alpha Q)}
    (hz : pathEffect gamma = 0) :
    forall k, 1 <= k ->
      minPrefixEffect (repeatPath k gamma) = minPrefixEffect gamma /\
      maxPrefixEffect (repeatPath k gamma) = maxPrefixEffect gamma := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine And.intro ?_ ?_
      . simp [repeatPath]
      . simp [repeatPath]
    | succ k' =>
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le _))
      refine And.intro ?_ ?_
      . rw [repeatPath, minPrefixEffect_append, hz, Int.zero_add, ih'.1, Int.min_self]
      . rw [repeatPath, maxPrefixEffect_append, hz, Int.zero_add, ih'.2, Int.max_self]

/-- Sequence of vertices visited by a path `pi` starting from state `p` (length `pi.length + 1`). -/
def pathVerts {alpha Q : Type*} (p : Q) : List (OCNEdge alpha Q) -> List Q
  | [] => [p]
  | e :: rest => p :: pathVerts e.dst rest

/-- Length of `pathVerts p pi` equals `pi.length + 1`. -/
theorem pathVerts_length {alpha Q : Type*} (p : Q) (pi : List (OCNEdge alpha Q)) :
    (pathVerts p pi).length = pi.length + 1 := by
  induction pi generalizing p with
  | nil => rfl
  | cons e rest ih => simp [pathVerts, ih]

/-- Vertex list of a concatenated valid path. -/
theorem pathVerts_append {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r : Q} {pi1 pi2 : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi1 r) :
    pathVerts p (pi1 ++ pi2) = (pathVerts p pi1).dropLast ++ pathVerts r pi2 := by
  induction h1 with
  | nil _ => simp [pathVerts]
  | @cons p0 r0 q0 e rest _ hd _ hrest ih =>
    subst hd
    simp only [List.cons_append, pathVerts]
    have hne : Not (pathVerts e.dst rest = []) := by
      cases rest <;> simp [pathVerts]
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih]

/-- Non-empty simple cycle at state `q`: `pi` is nonempty, loops back to `q`, and visits no
intermediate state twice (equivalently, `(pathVerts q pi).dropLast.Nodup`). -/
def IsSimpleCycle {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (q : Q) (pi : List (OCNEdge alpha Q)) : Prop :=
  ValidPath A q pi q /\ 0 < pi.length /\ (pathVerts q pi).dropLast.Nodup

/-- A good cycle at `q`: a simple, non-negative cycle with `minPrefixEffect = 0` (`depth = 0`). -/
def IsGoodCycle {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (q : Q) (pi : List (OCNEdge alpha Q)) : Prop :=
  IsSimpleCycle A q pi /\ 0 <= pathEffect pi /\ minPrefixEffect pi = 0

/-- A nadir-aligned cycle at `q`: a simple cycle whose minimum prefix effect equals
`min 0 (pathEffect pi)` (i.e., `0` if non-negative and `pathEffect pi` if negative). -/
def IsNadirCycle {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (q : Q) (pi : List (OCNEdge alpha Q)) : Prop :=
  IsSimpleCycle A q pi /\ minPrefixEffect pi = min 0 (pathEffect pi)

/-- Every good cycle is a nadir-aligned cycle. -/
theorem isGoodCycle_isNadirCycle {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} {pi : List (OCNEdge alpha Q)}
    (hg : IsGoodCycle A q pi) : IsNadirCycle A q pi := by
  refine And.intro hg.1 ?_
  have hnn := hg.2.1
  have hmp := hg.2.2
  omega

/-- Every simple cycle has length at most `Fintype.card Q`. -/
theorem isSimpleCycle_length_le {alpha Q : Type*} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {q : Q} {pi : List (OCNEdge alpha Q)}
    (hs : IsSimpleCycle A q pi) : pi.length <= Fintype.card Q := by
  have hlen : (pathVerts q pi).dropLast.length = pi.length := by
    rw [List.length_dropLast, pathVerts_length]
    omega
  rw [<- hlen]
  exact hs.2.2.length_le_card

/-- Existence of a nadir split `pi = u ++ v` attaining `pathEffect u = minPrefixEffect pi`. -/
theorem exists_nadir_split {alpha Q : Type*} (pi : List (OCNEdge alpha Q)) :
    Exists fun u => Exists fun v =>
      pi = u ++ v /\ pathEffect u = minPrefixEffect pi := by
  induction pi with
  | nil =>
    exact Exists.intro [] (Exists.intro [] (And.intro rfl rfl))
  | cons e rest ih =>
    cases ih with
    | intro u hu =>
      cases hu with
      | intro v hv =>
        simp only [minPrefixEffect]
        by_cases hle : 0 <= e.eff + minPrefixEffect rest
        . refine Exists.intro [] (Exists.intro (e :: rest) (And.intro rfl ?_))
          simp only [pathEffect]
          omega
        . refine Exists.intro (e :: u) (Exists.intro v (And.intro (by rw [hv.1]; rfl) ?_))
          simp only [pathEffect, hv.2]
          omega

/-- Core nadir-rotation identity: if `pi = u ++ v` with `pathEffect u = minPrefixEffect (u ++ v)`,
then the rotated path `v ++ u` satisfies `minPrefixEffect (v ++ u) = min 0 (pathEffect (u ++ v))`. -/
theorem minPrefixEffect_nadir_rotate {alpha Q : Type*}
    {u v : List (OCNEdge alpha Q)}
    (hnadir : pathEffect u = minPrefixEffect (u ++ v)) :
    minPrefixEffect (v ++ u) = min 0 (pathEffect (u ++ v)) := by
  have hv0 : minPrefixEffect v = 0 := by
    have h1 := minPrefixEffect_append u v
    have h2 : minPrefixEffect v <= 0 := minPrefixEffect_nonpos v
    omega
  have huLe : minPrefixEffect u <= pathEffect u := minPrefixEffect_le_pathEffect u
  have hminU : minPrefixEffect (u ++ v) <= minPrefixEffect u := by
    rw [minPrefixEffect_append]
    exact Int.min_le_left _ _
  have huEq : minPrefixEffect u = pathEffect u := by omega
  rw [minPrefixEffect_append, hv0, huEq, pathEffect_append]
  omega

/-- Rotating a simple cycle preserves `IsSimpleCycle`. -/
theorem isSimpleCycle_rotate {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q r : Q} {u v : List (OCNEdge alpha Q)}
    (hs : IsSimpleCycle A q (u ++ v))
    (hu : ValidPath A q u r) (hv : ValidPath A r v q) :
    IsSimpleCycle A r (v ++ u) := by
  have hpos := hs.2.1
  have hnd := hs.2.2
  refine And.intro (validPath_append hv hu)
    (And.intro (by simp only [List.length_append] at hpos; simp only [List.length_append]; omega) ?_)
  have hdropUV : (pathVerts q (u ++ v)).dropLast =
      (pathVerts q u).dropLast ++ (pathVerts r v).dropLast := by
    rw [pathVerts_append hu]
    have hne : Not (pathVerts r v = []) := by cases v <;> simp [pathVerts]
    exact List.dropLast_append_of_ne_nil hne
  have hdropVU : (pathVerts r (v ++ u)).dropLast =
      (pathVerts r v).dropLast ++ (pathVerts q u).dropLast := by
    rw [pathVerts_append hv]
    have hne : Not (pathVerts q u = []) := by cases u <;> simp [pathVerts]
    exact List.dropLast_append_of_ne_nil hne
  rw [hdropUV] at hnd
  rw [hdropVU]
  exact (List.perm_append_comm.nodup_iff).mp hnd

/-- Observation 3 (both cases): every simple cycle `gamma` at `q` rotates at its nadir `r` to a
nadir-aligned simple cycle `gamma'` of the same length and effect (`IsNadirCycle A r gamma'`),
where `gamma'` is good when `effect(gamma) >= 0` and has `effect(gamma') = -depth(gamma')` when
`effect(gamma) < 0`. -/
theorem obs3_shiftedCycle_nadir {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} {gamma : List (OCNEdge alpha Q)}
    (hs : IsSimpleCycle A q gamma) :
    Exists fun r => Exists fun u => Exists fun v =>
      gamma = u ++ v /\ ValidPath A q u r /\ ValidPath A r v q /\
      IsNadirCycle A r (v ++ u) /\
      (v ++ u).length = gamma.length /\
      pathEffect (v ++ u) = pathEffect gamma := by
  cases exists_nadir_split gamma with
  | intro u huEx =>
    cases huEx with
    | intro v hvPair =>
      have hsplit := hvPair.1
      have hnadir := hvPair.2
      have hvalid : ValidPath A q (u ++ v) q := by rw [<- hsplit]; exact hs.1
      cases validPath_append_iff.mp hvalid with
      | intro r hr =>
        have hsUV : IsSimpleCycle A q (u ++ v) := by rw [<- hsplit]; exact hs
        have hs' : IsSimpleCycle A r (v ++ u) := isSimpleCycle_rotate hsUV hr.1 hr.2
        have hnadirUV : pathEffect u = minPrefixEffect (u ++ v) := by rw [<- hsplit]; exact hnadir
        have hmp : minPrefixEffect (v ++ u) = min 0 (pathEffect (v ++ u)) := by
          have h1 := minPrefixEffect_nadir_rotate hnadirUV
          have h2 : pathEffect (v ++ u) = pathEffect (u ++ v) := by
            rw [pathEffect_append, pathEffect_append, Int.add_comm]
          rw [h2]; exact h1
        refine Exists.intro r (Exists.intro u (Exists.intro v
          (And.intro hsplit (And.intro hr.1 (And.intro hr.2 (And.intro (And.intro hs' hmp)
            (And.intro ?_ ?_)))))))
        . rw [hsplit, List.length_append, List.length_append, Nat.add_comm]
        . rw [hsplit, pathEffect_append, pathEffect_append, Int.add_comm]

/-- Observation 3 (non-negative case): shifting a non-negative simple cycle to its nadir yields a
good cycle (`depth = 0`, executable from any counter value). -/
theorem obs3_shiftedCycle_good {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} {gamma : List (OCNEdge alpha Q)}
    (hs : IsSimpleCycle A q gamma) (hnn : 0 <= pathEffect gamma) :
    Exists fun r => Exists fun gamma' =>
      IsGoodCycle A r gamma' /\
      gamma'.length = gamma.length /\
      pathEffect gamma' = pathEffect gamma /\
      Membership.mem (pathVerts q gamma) r := by
  cases obs3_shiftedCycle_nadir hs with
  | intro r hr =>
    cases hr with
    | intro u hu =>
      cases hu with
      | intro v hv =>
        have hsplit := hv.1
        have hvu := hv.2.1
        have hnad := hv.2.2.2.1
        have hlen := hv.2.2.2.2.1
        have heff := hv.2.2.2.2.2
        have hnn' : 0 <= pathEffect (v ++ u) := by omega
        have hmp0 : minPrefixEffect (v ++ u) = 0 := by have := hnad.2; omega
        have hrMem : Membership.mem (pathVerts q gamma) r := by
          rw [hsplit, pathVerts_append hvu]
          apply List.mem_append_right
          cases v <;> simp [pathVerts]
        exact Exists.intro r (Exists.intro (v ++ u)
          (And.intro (And.intro hnad.1 (And.intro hnn' hmp0))
            (And.intro hlen (And.intro heff hrMem))))

/-- Observation 3 (negative case): shifting a negative simple cycle to its nadir yields a simple
cycle with `effect = -depth`. -/
theorem obs3_shiftedCycle_neg_depth {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} {gamma : List (OCNEdge alpha Q)}
    (hs : IsSimpleCycle A q gamma) (hneg : pathEffect gamma < 0) :
    Exists fun r => Exists fun gamma' =>
      IsNadirCycle A r gamma' /\
      pathEffect gamma' = -(pathDepth gamma' : Int) /\
      gamma'.length = gamma.length /\
      pathEffect gamma' = pathEffect gamma /\
      Membership.mem (pathVerts q gamma) r := by
  cases obs3_shiftedCycle_nadir hs with
  | intro r hr =>
    cases hr with
    | intro u hu =>
      cases hu with
      | intro v hv =>
        have hsplit := hv.1
        have hvu := hv.2.1
        have hnad := hv.2.2.2.1
        have hlen := hv.2.2.2.2.1
        have heff := hv.2.2.2.2.2
        have hmp : minPrefixEffect (v ++ u) = pathEffect (v ++ u) := by
          have := hnad.2; omega
        have hdep : pathEffect (v ++ u) = -(pathDepth (v ++ u) : Int) := by
          rw [neg_pathDepth_eq_minPrefixEffect, hmp]
        have hrMem : Membership.mem (pathVerts q gamma) r := by
          rw [hsplit, pathVerts_append hvu]
          apply List.mem_append_right
          cases v <;> simp [pathVerts]
        exact Exists.intro r (Exists.intro (v ++ u)
          (And.intro hnad (And.intro hdep (And.intro hlen (And.intro heff hrMem)))))

/-- A valid path with a repeated vertex contains a nonempty cycle `gamma`. -/
private theorem exists_cycle_of_not_nodup {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} :
    forall {p q : Q} {pi : List (OCNEdge alpha Q)},
      ValidPath A p pi q -> Not (pathVerts p pi).Nodup ->
      Exists fun x => Exists fun pre => Exists fun gamma => Exists fun suf =>
        pi = pre ++ gamma ++ suf /\
        ValidPath A p pre x /\ ValidPath A x gamma x /\ ValidPath A x suf q /\
        0 < gamma.length := by
  intro p q pi hv
  induction hv with
  | nil p =>
    intro hnd
    exact absurd (List.nodup_singleton p) hnd
  | @cons p0 r0 q0 e0 rest0 hs hd he hrest ih =>
    subst hd
    intro hnd
    simp only [pathVerts, List.nodup_cons] at hnd
    by_cases hmem : Membership.mem (pathVerts e0.dst rest0) p0
    . clear ih hnd
      have hsplit : forall {a b : Q} {xs : List (OCNEdge alpha Q)},
          ValidPath A a xs b -> Membership.mem (pathVerts a xs) p0 ->
          Exists fun xs1 => Exists fun xs2 =>
            xs = xs1 ++ xs2 /\ ValidPath A a xs1 p0 /\ ValidPath A p0 xs2 b := by
        intro a b xs hxs
        induction hxs with
        | nil a =>
          intro hm
          simp only [pathVerts, List.mem_singleton] at hm
          subst hm
          exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro (ValidPath.nil _) (ValidPath.nil _))))
        | @cons a1 r1 b1 e1 rest1 hs1 hd1 he1 hrest1 ih1 =>
          subst hd1
          intro hm
          simp only [pathVerts, List.mem_cons] at hm
          cases hm with
          | inl hEq =>
            subst hEq
            exact Exists.intro [] (Exists.intro (e1 :: rest1)
              (And.intro rfl (And.intro (ValidPath.nil _) (ValidPath.cons hs1 rfl he1 hrest1))))
          | inr hmTail =>
            cases ih1 hmTail with
            | intro xs1 hxs1 =>
              cases hxs1 with
              | intro xs2 hxs2 =>
                exact Exists.intro (e1 :: xs1) (Exists.intro xs2
                  (And.intro (by rw [hxs2.1]; rfl)
                    (And.intro (ValidPath.cons hs1 rfl he1 hxs2.2.1) hxs2.2.2)))
      cases hsplit hrest hmem with
      | intro xs1 hxs1 =>
        cases hxs1 with
        | intro xs2 hxs2 =>
          refine Exists.intro p0 (Exists.intro [] (Exists.intro (e0 :: xs1) (Exists.intro xs2
            (And.intro (by simp [hxs2.1]) (And.intro (ValidPath.nil p0)
              (And.intro (ValidPath.cons hs rfl he hxs2.2.1) (And.intro hxs2.2.2 (Nat.zero_lt_succ _))))))))
    . have hndRest : Not (pathVerts e0.dst rest0).Nodup := fun h => hnd (And.intro hmem h)
      cases ih hndRest with
      | intro x hx =>
        cases hx with
        | intro pre hpre =>
          cases hpre with
          | intro gamma hgam =>
            cases hgam with
            | intro suf hsuf =>
              refine Exists.intro x (Exists.intro (e0 :: pre) (Exists.intro gamma (Exists.intro suf
                (And.intro (by simp [hsuf.1]) (And.intro (ValidPath.cons hs rfl he hsuf.2.1)
                  (And.intro hsuf.2.2.1 (And.intro hsuf.2.2.2.1 hsuf.2.2.2.2)))))))

/-- Every nonempty cycle contains a simple cycle as an infix (proved by strong induction on length). -/
theorem exists_simple_cycle_in_cycle {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} :
    forall (n : Nat) {p : Q} {gamma : List (OCNEdge alpha Q)},
      gamma.length = n -> ValidPath A p gamma p -> 0 < gamma.length ->
      Exists fun x => Exists fun pre => Exists fun cyc => Exists fun suf =>
        gamma = pre ++ cyc ++ suf /\
        ValidPath A p pre x /\ IsSimpleCycle A x cyc /\ ValidPath A x suf p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p gamma hlen hv hpos
    by_cases hnd : (pathVerts p gamma).dropLast.Nodup
    . exact Exists.intro p (Exists.intro [] (Exists.intro gamma (Exists.intro []
        (And.intro (by simp) (And.intro (ValidPath.nil p)
          (And.intro (And.intro hv (And.intro hpos hnd)) (ValidPath.nil p)))))))
    . cases gamma with
      | nil => simp at hpos
      | cons e rest =>
        cases hv with
        | cons hs hd he hrest =>
          subst hd
          have hdl : (pathVerts p (e :: rest)).dropLast = p :: (pathVerts e.dst rest).dropLast := by
            simp only [pathVerts]
            have hne : Not (pathVerts e.dst rest = []) := by cases rest <;> simp [pathVerts]
            exact List.dropLast_cons_of_ne_nil hne
          rw [hdl, List.nodup_cons] at hnd
          by_cases hmem : Membership.mem (pathVerts e.dst rest).dropLast p
          . have hsplit : forall {a b : Q} {xs : List (OCNEdge alpha Q)},
                ValidPath A a xs b -> Membership.mem (pathVerts a xs).dropLast p ->
                Exists fun xs1 => Exists fun xs2 =>
                  xs = xs1 ++ xs2 /\ ValidPath A a xs1 p /\ ValidPath A p xs2 b /\ 0 < xs2.length := by
              intro a b xs hxs
              induction hxs with
              | nil a =>
                intro hm; simp [pathVerts] at hm
              | @cons a1 r1 b1 e1 rest1 hs1 hd1 he1 hrest1 ih1 =>
                subst hd1
                intro hm
                have hdl1 : (pathVerts a1 (e1 :: rest1)).dropLast =
                    a1 :: (pathVerts e1.dst rest1).dropLast := by
                  simp only [pathVerts]
                  have hne1 : Not (pathVerts e1.dst rest1 = []) := by cases rest1 <;> simp [pathVerts]
                  exact List.dropLast_cons_of_ne_nil hne1
                rw [hdl1, List.mem_cons] at hm
                cases hm with
                | inl hEq =>
                  subst hEq
                  exact Exists.intro [] (Exists.intro (e1 :: rest1)
                    (And.intro rfl (And.intro (ValidPath.nil _)
                      (And.intro (ValidPath.cons hs1 rfl he1 hrest1) (Nat.zero_lt_succ _)))))
                | inr hmTail =>
                  cases ih1 hmTail with
                  | intro xs1 hxs1 =>
                    cases hxs1 with
                    | intro xs2 hxs2 =>
                      exact Exists.intro (e1 :: xs1) (Exists.intro xs2
                        (And.intro (by rw [hxs2.1]; rfl)
                          (And.intro (ValidPath.cons hs1 rfl he1 hxs2.2.1)
                            (And.intro hxs2.2.2.1 hxs2.2.2.2))))
            cases hsplit hrest hmem with
            | intro xs1 hxs1 =>
              cases hxs1 with
              | intro xs2 hxs2 =>
                have hlt : (e :: xs1).length < n := by
                  have hl : rest.length = xs1.length + xs2.length := by rw [hxs2.1, List.length_append]
                  have hpos2 := hxs2.2.2.2
                  simp only [List.length_cons] at hlen
                  simp only [List.length_cons]
                  omega
                cases ih (e :: xs1).length hlt rfl (ValidPath.cons hs rfl he hxs2.2.1) (Nat.zero_lt_succ _) with
                | intro x hx =>
                  cases hx with
                  | intro pre hpre =>
                    cases hpre with
                    | intro cyc hcyc =>
                      cases hcyc with
                      | intro suf hsuf =>
                        refine Exists.intro x (Exists.intro pre (Exists.intro cyc (Exists.intro (suf ++ xs2)
                          (And.intro ?_ (And.intro hsuf.2.1
                            (And.intro hsuf.2.2.1 (validPath_append hsuf.2.2.2 hxs2.2.2.1)))))))
                        have hcat : e :: rest = (e :: xs1) ++ xs2 := by rw [hxs2.1]; rfl
                        rw [hcat, hsuf.1]
                        simp [List.append_assoc]
          . have hndRest : Not (pathVerts e.dst rest).dropLast.Nodup :=
              fun h => hnd (And.intro hmem h)
            have hndFull : Not (pathVerts e.dst rest).Nodup :=
              fun h => hndRest (h.sublist (List.dropLast_sublist (pathVerts e.dst rest)))
            cases exists_cycle_of_not_nodup hrest hndFull with
            | intro y hy =>
              cases hy with
              | intro pre1 hpre1 =>
                cases hpre1 with
                | intro gam1 hgam1 =>
                  cases hgam1 with
                  | intro suf1 hsuf1 =>
                    have hlt : gam1.length < n := by
                      have hl : rest.length = pre1.length + gam1.length + suf1.length := by
                        rw [hsuf1.1, List.length_append, List.length_append]
                      simp only [List.length_cons] at hlen
                      omega
                    cases ih gam1.length hlt rfl hsuf1.2.2.1 hsuf1.2.2.2.2 with
                    | intro x hx =>
                      cases hx with
                      | intro pre2 hpre2 =>
                        cases hpre2 with
                        | intro cyc hcyc =>
                          cases hcyc with
                          | intro suf2 hsuf2 =>
                            refine Exists.intro x
                              (Exists.intro ((e :: pre1) ++ pre2)
                                (Exists.intro cyc (Exists.intro (suf2 ++ suf1)
                                  (And.intro ?_
                                    (And.intro (validPath_append (ValidPath.cons hs rfl he hsuf1.2.1) hsuf2.2.1)
                                      (And.intro hsuf2.2.2.1 (validPath_append hsuf2.2.2.2 hsuf1.2.2.2.1)))))))
                            have hcat : e :: rest = (e :: pre1) ++ gam1 ++ suf1 := by
                              rw [hsuf1.1]; simp [List.append_assoc]
                            rw [hcat, hsuf2.1]
                            simp [List.append_assoc]

/-- Every valid path with a repeated vertex contains a simple cycle as an infix. -/
theorem exists_simple_cycle_of_not_nodup {alpha Q : Type*} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (hnd : Not (pathVerts p pi).Nodup) :
    Exists fun x => Exists fun pre => Exists fun cyc => Exists fun suf =>
      pi = pre ++ cyc ++ suf /\
      ValidPath A p pre x /\ IsSimpleCycle A x cyc /\ ValidPath A x suf q := by
  cases exists_cycle_of_not_nodup hv hnd with
  | intro y hy =>
    cases hy with
    | intro pre1 hpre1 =>
      cases hpre1 with
      | intro gam1 hgam1 =>
        cases hgam1 with
        | intro suf1 hsuf1 =>
          cases exists_simple_cycle_in_cycle gam1.length rfl hsuf1.2.2.1 hsuf1.2.2.2.2 with
          | intro x hx =>
            cases hx with
            | intro pre2 hpre2 =>
              cases hpre2 with
              | intro cyc hcyc =>
                cases hcyc with
                | intro suf2 hsuf2 =>
                  refine Exists.intro x (Exists.intro (pre1 ++ pre2)
                    (Exists.intro cyc (Exists.intro (suf2 ++ suf1)
                      (And.intro ?_ (And.intro (validPath_append hsuf1.2.1 hsuf2.2.1)
                        (And.intro hsuf2.2.2.1 (validPath_append hsuf2.2.2.2 hsuf1.2.2.2.1)))))))
                  rw [hsuf1.1, hsuf2.1]
                  simp [List.append_assoc]

/-- Every valid path of length at least `Fintype.card Q` contains a simple cycle as an infix. -/
theorem exists_simple_cycle_of_len_ge {alpha Q : Type*} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (hlen : Fintype.card Q <= pi.length) :
    Exists fun x => Exists fun pre => Exists fun cyc => Exists fun suf =>
      pi = pre ++ cyc ++ suf /\
      ValidPath A p pre x /\ IsSimpleCycle A x cyc /\ ValidPath A x suf q := by
  have hnd : Not (pathVerts p pi).Nodup := by
    intro h
    have hcard := h.length_le_card
    rw [pathVerts_length] at hcard
    omega
  exact exists_simple_cycle_of_not_nodup hv hnd

end PNP.AlmagorBHT20ParamOCNCore
