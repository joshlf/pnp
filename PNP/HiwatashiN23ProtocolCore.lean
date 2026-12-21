/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Hiwatashi & Nuida (ITC 2023) Module 1: Protocol Core, Security Bridge, and Appendix A

This module provides the pure standalone `Init` (zero-Mathlib, zero-black-box) foundations for
Keitaro Hiwatashi and Koji Nuida, *"Exponential Correlated Randomness Is Necessary in
Communication-Optimal Perfectly Secure Two-Party Computation"*, 4th Conference on
Information-Theoretic Cryptography (ITC 2023), LIPIcs Vol. 267, Article No. 18, pp. 18:1-18:16,
`doi:10.4230/LIPIcs.ITC.2023.18`.

## Contents

1. **Abelian Groups (`AbGroup`) and Finite Combinatorics (`Equiv`, `Fin` Pigeonhole):**
   - Ring-free `AbGroup` interface with cancellation and telescoping lemmas, instantiated for
     `Bool` (XOR) and `Prod Bool Bool` (bitwise XOR on `{0, 1}^2`).
   - Explicit equivalences (`Equiv`), constructive `Fin` pigeonhole (`fin_pigeonhole_lt`),
     injective-implies-bijective on equal-size finite types (`bijective_of_injective_of_card_eq`),
     constructive inverse `invOfInjectiveCardEq`, product and Boolean-function cardinalities
     (`finProdEquiv`, `finBoolFunEquiv`, `finMatrixBoolEquiv`), and finite cardinality lower bounds
     from injections (`card_le_of_injective`).
2. **Zero-Mathlib Distributional-to-Support Security Bridge (`PosWeight`, `NNRat`, `FinitePMF`):**
   - Abstract strictly-positive ordered additive monoid `PosWeight`, instantiated by `Nat` and
     exact nonnegative rationals `NNRat`.
   - `FinitePMF` with `pushforwardWeight` and `pushforwardWeight_pos_iff`, proving that full
     distributional security implies support-level security (`dist_indep_implies_support_indep`)
     and zero failure weight implies pointwise correctness on the support.
3. **Online-Optimal Protocols (Definition 1, Section 2.2):**
   - Support-level `OnlineOptimalProtocol` and distributional `DistOnlineOptimalProtocol`, with
     non-redundant correlated randomness (`CR` nonempty, left-active, right-active) and the bridge
     `DistOnlineOptimalProtocol.toSupport`.
4. **Multi-Round Communication-Optimal Protocols (Definition 2, Section 2.3):**
   - Causal round-by-round `T`-round protocol (`CommOptimalProtocol` and
     `DistCommOptimalProtocol`), where round `t` depends strictly on rounds `s < t`.
   - Transcript splitting (`P0Msg`, `P1Msg`), party response maps (`party0Map`, `party1Map`), and
     the bridge `DistCommOptimalProtocol.toSupport`.
5. **Non-Redundant Functions (Definition 3, Section 2.4) and Section 4.2 Function `f_hn23`:**
   - `NonRedundantP0`, `NonRedundantP1`, `NonRedundant`, and the concrete target function
     `f_hn23 : Fin N -> Fin N -> Prod Bool Bool` with complete `N = 0 / 1 / 2 / >= 3`
     non-redundancy proof, plus coordinate-split redundancy controls at `N = 2` (equality alone)
     and `N >= 3` (point indicator alone).
6. **Appendix A Non-Redundant Quotient Reduction:**
   - Equivalence relations `equiv0`, `equiv1`, representative systems `QuotientRepSystem`,
     non-redundancy of the restricted function `f'` (via `h1(y) - h1(y) = 0` cancellation),
     telescoping correctness `f'(phi0 x0, phi1 x1) + (h0 x0 + h1 x1) = f(x0, x1)`, and
     overhead/security-preserving reductions for both one-round and multi-round protocols.
-/

set_option autoImplicit false

namespace PNP.HiwatashiN23ProtocolCore

universe u v

/-! ## Section 1: Abelian Groups and Finite Combinatorics -/

/-- Abelian group with additive operation `add`, identity `zero`, and inverse `neg`. -/
class AbGroup (G : Type u) where
  zero : G
  add : G -> G -> G
  neg : G -> G
  add_assoc : forall a b c : G, add (add a b) c = add a (add b c)
  zero_add : forall a : G, add zero a = a
  add_comm : forall a b : G, add a b = add b a
  add_left_neg : forall a : G, add (neg a) a = zero

namespace AbGroup

/-- Group subtraction `a - b := a + (-b)`. -/
def sub {G : Type u} [AbGroup G] (a b : G) : G :=
  add a (neg b)

/-- Right identity law `a + 0 = a`. -/
theorem add_zero {G : Type u} [AbGroup G] (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

/-- Right inverse law `a + (-a) = 0`. -/
theorem add_right_neg {G : Type u} [AbGroup G] (a : G) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

/-- Subtraction of an element from itself equals zero. -/
theorem sub_self {G : Type u} [AbGroup G] (a : G) : sub a a = zero :=
  add_right_neg a

/-- Left cancellation: `c + a = c + b -> a = b`. -/
theorem add_left_cancel {G : Type u} [AbGroup G] {a b c : G}
    (h : add c a = add c b) : a = b := by
  have h1 := congrArg (add (neg c)) h
  rw [<- add_assoc, <- add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

/-- Right cancellation: `a + c = b + c -> a = b`. -/
theorem add_right_cancel {G : Type u} [AbGroup G] {a b c : G}
    (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

/-- Negation of zero is zero. -/
theorem neg_zero {G : Type u} [AbGroup G] : neg (zero : G) = zero := by
  apply add_left_cancel (c := zero)
  rw [add_right_neg, add_zero]

/-- Double negation cancels. -/
theorem neg_neg {G : Type u} [AbGroup G] (a : G) : neg (neg a) = a := by
  apply add_left_cancel (c := neg a)
  rw [add_right_neg, add_left_neg]

/-- Negation distributes over addition. -/
theorem neg_add {G : Type u} [AbGroup G] (a b : G) :
    neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (c := add a b)
  rw [add_right_neg]
  symm
  calc
    add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc a b (add (neg a) (neg b))
    _ = add a (add (neg a) (add b (neg b))) := by
        rw [<- add_assoc b (neg a) (neg b), add_comm b (neg a), add_assoc (neg a) b (neg b)]
    _ = add a (add (neg a) zero) := by rw [add_right_neg]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_right_neg a

/-- Subtracting zero leaves an element unchanged. -/
theorem sub_zero {G : Type u} [AbGroup G] (a : G) : sub a zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

/-- Negating a difference swaps its arguments. -/
theorem neg_sub {G : Type u} [AbGroup G] (a b : G) : neg (sub a b) = sub b a := by
  unfold sub
  rw [neg_add, neg_neg, add_comm]

/-- Adding `b` after subtracting `b` cancels. -/
theorem sub_add_cancel {G : Type u} [AbGroup G] (a b : G) : add (sub a b) b = a := by
  unfold sub
  rw [add_assoc, add_left_neg, add_zero]

/-- Subtracting `b` after adding `b` cancels. -/
theorem add_sub_cancel {G : Type u} [AbGroup G] (a b : G) : sub (add a b) b = a := by
  unfold sub
  rw [add_assoc, add_right_neg, add_zero]

/-- Difference telescopes across an intermediate element. -/
theorem sub_add_sub {G : Type u} [AbGroup G] (a b c : G) :
    add (sub a b) (sub b c) = sub a c := by
  unfold sub
  rw [add_assoc, <- add_assoc (neg b) b (neg c), add_left_neg, zero_add]

/-- Equal right summands cancel when subtracting `a1 + c = b1` and `a2 + c = b2`. -/
theorem sub_eq_sub_of_add_eq_add {G : Type u} [AbGroup G] {a1 a2 b1 b2 c : G}
    (h1 : add a1 c = b1) (h2 : add a2 c = b2) : sub a1 a2 = sub b1 b2 := by
  rw [<- h1, <- h2]
  unfold sub
  rw [neg_add]
  calc
    add a1 (neg a2) = add (add a1 (neg a2)) zero := (add_zero _).symm
    _ = add (add a1 (neg a2)) (add c (neg c)) := by rw [add_right_neg]
    _ = add a1 (add (neg a2) (add c (neg c))) := add_assoc _ _ _
    _ = add a1 (add c (add (neg a2) (neg c))) := by
        rw [<- add_assoc (neg a2) c (neg c), add_comm (neg a2) c, add_assoc c (neg a2) (neg c)]
    _ = add (add a1 c) (add (neg a2) (neg c)) := (add_assoc _ _ _).symm

/-- Equal left summands cancel when subtracting `c + a1 = b1` and `c + a2 = b2`. -/
theorem sub_eq_sub_of_add_eq_add_left {G : Type u} [AbGroup G] {a1 a2 b1 b2 c : G}
    (h1 : add c a1 = b1) (h2 : add c a2 = b2) : sub a1 a2 = sub b1 b2 := by
  rw [add_comm c a1] at h1
  rw [add_comm c a2] at h2
  exact sub_eq_sub_of_add_eq_add h1 h2

/-- Adding the same right offset to both terms of a difference leaves it unchanged. -/
theorem add_sub_add_right {G : Type u} [AbGroup G] (a b c : G) :
    sub (add a c) (add b c) = sub a b :=
  (sub_eq_sub_of_add_eq_add (c := c) rfl rfl).symm

/-- Rewriting `a - b = c` as `a = b + c`. -/
theorem eq_add_of_sub_eq {G : Type u} [AbGroup G] {a b c : G}
    (h : sub a b = c) : a = add b c := by
  rw [<- h, add_comm, sub_add_cancel]

/-- Four-term additive rearrangement `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem add_add_add_comm {G : Type u} [AbGroup G] (a b c d : G) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, add_assoc, <- add_assoc b c d, add_comm b c, add_assoc c b d]

end AbGroup

/-- Boolean XOR forms a characteristic-2 Abelian group. -/
instance instAbGroupBool : AbGroup Bool where
  zero := false
  add := xor
  neg := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_left_neg a := by cases a <;> rfl

/-- Bitwise XOR on pairs `Prod Bool Bool` (`{0, 1}^2`) forms an Abelian group. -/
instance instAbGroupBoolProd : AbGroup (Prod Bool Bool) where
  zero := (false, false)
  add p q := (xor p.1 q.1, xor p.2 q.2)
  neg := id
  add_assoc a b c := by
    cases a; cases b; cases c
    simp only [Prod.mk.injEq]
    exact And.intro (AbGroup.add_assoc _ _ _) (AbGroup.add_assoc _ _ _)
  zero_add a := by
    cases a
    simp only [Prod.mk.injEq]
    exact And.intro (AbGroup.zero_add _) (AbGroup.zero_add _)
  add_comm a b := by
    cases a; cases b
    simp only [Prod.mk.injEq]
    exact And.intro (AbGroup.add_comm _ _) (AbGroup.add_comm _ _)
  add_left_neg a := by
    cases a
    simp only [id_eq, Prod.mk.injEq]
    exact And.intro (AbGroup.add_left_neg _) (AbGroup.add_left_neg _)

/-- In `Bool`, subtraction coincides with XOR addition. -/
theorem bool_sub_eq_xor (a b : Bool) : AbGroup.sub a b = xor a b := rfl

/-- In `Prod Bool Bool`, subtraction is componentwise XOR. -/
theorem boolProd_sub_eq (a b : Prod Bool Bool) :
    AbGroup.sub a b = (xor a.1 b.1, xor a.2 b.2) := rfl

/-- First projection from `Prod Bool Bool` to `Bool` preserves addition. -/
theorem boolProd_add_fst (a b : Prod Bool Bool) :
    (AbGroup.add a b).1 = xor a.1 b.1 := rfl

/-- Second projection from `Prod Bool Bool` to `Bool` preserves addition. -/
theorem boolProd_add_snd (a b : Prod Bool Bool) :
    (AbGroup.add a b).2 = xor a.2 b.2 := rfl

/-- Injectivity of a function. -/
def Injective {alpha : Type u} {beta : Type v} (f : alpha -> beta) : Prop :=
  forall {a1 a2}, f a1 = f a2 -> a1 = a2

/-- Surjectivity of a function. -/
def Surjective {alpha : Type u} {beta : Type v} (f : alpha -> beta) : Prop :=
  forall b, exists a, f a = b

/-- Bijectivity of a function (injective and surjective). -/
def Bijective {alpha : Type u} {beta : Type v} (f : alpha -> beta) : Prop :=
  Injective f /\ Surjective f

/-- Explicit bijection (equivalence) between two types. -/
structure Equiv (alpha : Type u) (beta : Type v) where
  toFun : alpha -> beta
  invFun : beta -> alpha
  left_inv : forall a, invFun (toFun a) = a
  right_inv : forall b, toFun (invFun b) = b

namespace Equiv

/-- Identity equivalence. -/
def refl (alpha : Type u) : Equiv alpha alpha where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse equivalence. -/
def symm {alpha : Type u} {beta : Type v} (e : Equiv alpha beta) : Equiv beta alpha where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of equivalences. -/
def trans {alpha : Type u} {beta : Type v} {gamma : Type _}
    (e1 : Equiv alpha beta) (e2 : Equiv beta gamma) : Equiv alpha gamma where
  toFun a := e2.toFun (e1.toFun a)
  invFun c := e1.invFun (e2.invFun c)
  left_inv a := by rw [e2.left_inv, e1.left_inv]
  right_inv c := by rw [e1.right_inv, e2.right_inv]

/-- Product congruence of equivalences. -/
def prodCongr {a1 a2 b1 b2 : Type _}
    (e1 : Equiv a1 b1) (e2 : Equiv a2 b2) : Equiv (Prod a1 a2) (Prod b1 b2) where
  toFun p := (e1.toFun p.1, e2.toFun p.2)
  invFun q := (e1.invFun q.1, e2.invFun q.2)
  left_inv p := by
    cases p
    simp only [e1.left_inv, e2.left_inv]
  right_inv q := by
    cases q
    simp only [e1.right_inv, e2.right_inv]

/-- Forward map of an equivalence is injective. -/
theorem toFun_injective {alpha : Type u} {beta : Type v} (e : Equiv alpha beta) :
    Injective e.toFun := by
  intro a1 a2 h
  have h1 := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h1
  exact h1

/-- Inverse map of an equivalence is injective. -/
theorem invFun_injective {alpha : Type u} {beta : Type v} (e : Equiv alpha beta) :
    Injective e.invFun :=
  e.symm.toFun_injective

end Equiv

/-- Delete one value `v` from `Fin (n + 1)`, mapping all `x != v` injectively into `Fin n`. -/
def finRemoveVal {n : Nat} (v x : Fin (n + 1)) (hne : Ne x v) : Fin n :=
  if h : x.val < v.val then
    Fin.mk x.val (by omega)
  else
    Fin.mk (x.val - 1) (by
      have hne' : Not (x.val = v.val) := fun heq => hne (Fin.ext heq)
      omega)

/-- `finRemoveVal v` is injective on elements different from `v`. -/
theorem finRemoveVal_injective {n : Nat} (v x y : Fin (n + 1))
    (hx : Ne x v) (hy : Ne y v)
    (heq : finRemoveVal v x hx = finRemoveVal v y hy) : x = y := by
  have hxne : Not (x.val = v.val) := fun h => hx (Fin.ext h)
  have hyne : Not (y.val = v.val) := fun h => hy (Fin.ext h)
  unfold finRemoveVal at heq
  split at heq <;> split at heq <;> simp only [Fin.mk.injEq] at heq <;> apply Fin.ext <;> omega

/-- Constructive pigeonhole principle on `Fin`: if `n < m`, no `Fin m -> Fin n` is injective. -/
theorem fin_pigeonhole_lt : forall {n m : Nat}, n < m ->
    forall f : Fin m -> Fin n, Not (Injective f)
  | 0, m, hm, f, _ =>
    Nat.not_lt_zero (f (Fin.mk 0 hm)).val (f (Fin.mk 0 hm)).isLt
  | n + 1, m, hm, f, hinj => by
    cases m with
    | zero => omega
    | succ m' =>
      have hlt : n < m' := by omega
      let last : Fin (m' + 1) := Fin.mk m' (Nat.lt_succ_self m')
      let g : Fin m' -> Fin n := fun i =>
        let i' : Fin (m' + 1) := Fin.mk i.val (Nat.lt_trans i.isLt (Nat.lt_succ_self m'))
        have hne : Ne (f i') (f last) := by
          intro hEq
          have hi := hinj hEq
          have hv : i.val = m' := congrArg Fin.val hi
          omega
        finRemoveVal (f last) (f i') hne
      have hginj : Injective g := by
        intro i j hij
        have hfij := finRemoveVal_injective (f last) _ _ _ _ hij
        have heq := hinj hfij
        exact Fin.ext (show i.val = j.val from congrArg (fun z : Fin (m' + 1) => z.val) heq)
      exact fin_pigeonhole_lt hlt g hginj

/-- Decidable search for a preimage of `y` under `f : Fin n -> Fin n` up to bound `k <= n`. -/
def finFindPreimageAux {n : Nat} (f : Fin n -> Fin n) (y : Fin n) :
    (k : Nat) -> k <= n -> Option { x : Fin n // f x = y }
  | 0, _ => none
  | k + 1, hk =>
    if h : f (Fin.mk k (by omega)) = y then
      some (Subtype.mk (Fin.mk k (by omega)) h)
    else
      finFindPreimageAux f y k (by omega)

/-- If `finFindPreimageAux` returns `none`, then no index `< k` maps to `y`. -/
theorem finFindPreimageAux_none {n : Nat} (f : Fin n -> Fin n) (y : Fin n) :
    forall (k : Nat) (hk : k <= n),
      finFindPreimageAux f y k hk = none ->
      forall (i : Fin n), i.val < k -> Ne (f i) y
  | 0, _, _, i, hi => by omega
  | k + 1, hk, hnone, i, hi => by
    unfold finFindPreimageAux at hnone
    split at hnone
    . cases hnone
    . rename_i hne
      by_cases hik : i.val = k
      . have hieq : i = Fin.mk k (by omega) := Fin.ext hik
        rw [hieq]
        exact hne
      . exact finFindPreimageAux_none f y k (by omega) hnone i (by omega)

/-- Any injective endomap `Fin n -> Fin n` is surjective (constructive, zero choice). -/
theorem fin_surjective_of_injective {n : Nat} {f : Fin n -> Fin n}
    (hinj : Injective f) : Surjective f := by
  intro y
  cases h : finFindPreimageAux f y n (Nat.le_refl n) with
  | some p => exact Exists.intro p.1 p.2
  | none =>
    have hmiss : forall i : Fin n, Ne (f i) y :=
      fun i => finFindPreimageAux_none f y n (Nat.le_refl n) h i i.isLt
    let ext : Fin (n + 1) -> Fin n := fun i =>
      if hi : i.val < n then f (Fin.mk i.val hi) else y
    have hext : Injective ext := by
      intro a b hab
      dsimp only [ext] at hab
      split at hab <;> split at hab
      . rename_i ha hb
        have hfeq := hinj hab
        exact Fin.ext (show a.val = b.val from congrArg (fun z : Fin n => z.val) hfeq)
      . rename_i ha _
        exact False.elim (hmiss (Fin.mk a.val ha) hab)
      . rename_i _ hb
        exact False.elim (hmiss (Fin.mk b.val hb) hab.symm)
      . rename_i ha hb
        apply Fin.ext
        omega
    exact False.elim (fin_pigeonhole_lt (Nat.lt_succ_self n) ext hext)

/-- Constructive inverse of an injective endomap `Fin n -> Fin n`. -/
def finInvOfInjective {n : Nat} (f : Fin n -> Fin n) (hinj : Injective f) (y : Fin n) :
    { x : Fin n // f x = y } :=
  match h : finFindPreimageAux f y n (Nat.le_refl n) with
  | some p => p
  | none =>
    False.elim (by
      cases fin_surjective_of_injective hinj y with
      | intro x hx => exact finFindPreimageAux_none f y n (Nat.le_refl n) h x x.isLt hx)

/-- Any injective map between two finite types of equal cardinality `n` is bijective. -/
theorem bijective_of_injective_of_card_eq {alpha : Type u} {beta : Type v} {n : Nat}
    (ea : Equiv alpha (Fin n)) (eb : Equiv beta (Fin n))
    {f : alpha -> beta} (hinj : Injective f) : Bijective f := by
  refine And.intro hinj ?_
  intro b
  let g : Fin n -> Fin n := fun i => eb.toFun (f (ea.invFun i))
  have hginj : Injective g := fun hij =>
    ea.invFun_injective (hinj (eb.toFun_injective hij))
  cases fin_surjective_of_injective hginj (eb.toFun b) with
  | intro i hi =>
    exact Exists.intro (ea.invFun i) (eb.toFun_injective hi)

/-- Constructive inverse of an injective map between equal-size finite types. -/
def invOfInjectiveCardEq {alpha : Type u} {beta : Type v} {n : Nat}
    (ea : Equiv alpha (Fin n)) (eb : Equiv beta (Fin n))
    (f : alpha -> beta) (hinj : Injective f) : Equiv alpha beta :=
  let g : Fin n -> Fin n := fun i => eb.toFun (f (ea.invFun i))
  have hginj : Injective g := fun hij =>
    ea.invFun_injective (hinj (eb.toFun_injective hij))
  { toFun := f
    invFun := fun b => ea.invFun (finInvOfInjective g hginj (eb.toFun b)).1
    left_inv := fun a => by
      have hprop := (finInvOfInjective g hginj (eb.toFun (f a))).2
      exact hinj (eb.toFun_injective hprop)
    right_inv := fun b =>
      eb.toFun_injective (finInvOfInjective g hginj (eb.toFun b)).2 }

/-- Cardinality lower bound: an injection `Fin k -> R` into `R ~= Fin c` implies `k <= c`. -/
theorem card_le_of_injective {R : Type u} {k c : Nat}
    (eR : Equiv R (Fin c)) (g : Fin k -> R) (hinj : Injective g) : k <= c := by
  by_cases h : k <= c
  . exact h
  . have hlt : c < k := by omega
    have hcomp : Injective (fun i : Fin k => eR.toFun (g i)) :=
      fun hij => hinj (eR.toFun_injective hij)
    exact False.elim (fin_pigeonhole_lt hlt _ hcomp)

/-- Canonical bijection `Prod (Fin m) (Fin n) ~= Fin (m * n)`. -/
def finProdEquiv (m n : Nat) : Equiv (Prod (Fin m) (Fin n)) (Fin (m * n)) where
  toFun p := Fin.mk (p.1.val * n + p.2.val) (by
    have h1 : p.1.val + 1 <= m := p.1.isLt
    have h2 : (p.1.val + 1) * n <= m * n := Nat.mul_le_mul_right n h1
    have h3 : p.1.val * n + n = (p.1.val + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega)
  invFun k :=
    have hn : 0 < n := by
      cases n with
      | zero =>
        have hk : k.val < 0 := Nat.lt_of_lt_of_eq k.isLt (Nat.mul_zero m)
        exact False.elim (Nat.not_lt_zero _ hk)
      | succ _ => exact Nat.zero_lt_succ _
    have hdiv : k.val / n < m :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))
    (Fin.mk (k.val / n) hdiv, Fin.mk (k.val % n) (Nat.mod_lt k.val hn))
  left_inv p := by
    cases p with
    | mk a b =>
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
      apply Prod.ext
      . apply Fin.ext
        dsimp only
        rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      . apply Fin.ext
        dsimp only
        rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (k.val / n) n, Nat.div_add_mod]

/-- Canonical bijection `Bool ~= Fin 2`. -/
def boolEquivFin2 : Equiv Bool (Fin 2) where
  toFun b := if b then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ v' =>
        cases v' with
        | zero => rfl
        | succ _ => omega

/-- Canonical bijection `(Fin k -> Bool) ~= Fin (2 ^ k)`. -/
def finBoolFunEquiv : (k : Nat) -> Equiv (Fin k -> Bool) (Fin (2 ^ k))
  | 0 =>
    { toFun := fun _ => Fin.mk 0 (by decide)
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun i => by
        cases i with
        | mk v hv =>
          apply Fin.ext
          have : v = 0 := by omega
          exact this.symm }
  | k + 1 =>
    let step : Equiv (Fin (k + 1) -> Bool) (Prod Bool (Fin k -> Bool)) :=
      { toFun := fun f => (f (Fin.mk k (Nat.lt_succ_self k)),
            fun i => f (Fin.mk i.val (Nat.lt_trans i.isLt (Nat.lt_succ_self k))))
        invFun := fun p i =>
          if h : i.val < k then p.2 (Fin.mk i.val h) else p.1
        left_inv := fun f => funext fun i => by
          dsimp only
          split
          . rfl
          . rename_i h
            have hlt : i.val < k + 1 := i.isLt
            have hi : i = Fin.mk k (Nat.lt_succ_self k) :=
              Fin.ext (by show i.val = k; omega)
            rw [hi]
        right_inv := fun p => by
          cases p with
          | mk b rest =>
            apply Prod.ext
            . dsimp only
              have hnk : Not (k < k) := Nat.lt_irrefl k
              simp only [hnk, dite_false]
            . funext i
              dsimp only
              simp only [i.isLt, dite_true] }
    let castPow : Equiv (Fin (2 * 2 ^ k)) (Fin (2 ^ (k + 1))) :=
      { toFun := fun i => Fin.mk i.val
          (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))
        invFun := fun i => Fin.mk i.val
          (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    (step.trans (Equiv.prodCongr boolEquivFin2 (finBoolFunEquiv k))).trans
      ((finProdEquiv 2 (2 ^ k)).trans castPow)

/-- Canonical bijection `(Fin m -> Fin n -> Bool) ~= Fin (2 ^ (m * n))`. -/
def finMatrixBoolEquiv (m n : Nat) :
    Equiv (Fin m -> Fin n -> Bool) (Fin (2 ^ (m * n))) :=
  let curryEquiv : Equiv (Fin m -> Fin n -> Bool) (Fin (m * n) -> Bool) :=
    { toFun := fun M idx =>
        let p := (finProdEquiv m n).invFun idx
        M p.1 p.2
      invFun := fun v i j => v ((finProdEquiv m n).toFun (i, j))
      left_inv := fun M => funext fun i => funext fun j => by
        dsimp only
        rw [(finProdEquiv m n).left_inv (i, j)]
      right_inv := fun v => funext fun idx => by
        dsimp only
        rw [(finProdEquiv m n).right_inv idx] }
  curryEquiv.trans (finBoolFunEquiv (m * n))

/-! ## Section 2: Zero-Mathlib Distributional-to-Support Security Bridge -/

/-- Ordered additive monoid with strict positivity, supporting `Nat` and exact `NNRat` PMFs. -/
class PosWeight (P : Type u) where
  zero : P
  add : P -> P -> P
  le : P -> P -> Prop
  lt : P -> P -> Prop
  zero_add : forall a : P, add zero a = a
  add_zero : forall a : P, add a zero = a
  add_assoc : forall a b c : P, add (add a b) c = add a (add b c)
  add_comm : forall a b : P, add a b = add b a
  le_refl : forall a : P, le a a
  le_of_lt : forall {a b : P}, lt a b -> le a b
  lt_irrefl : forall a : P, Not (lt a a)
  zero_le_add : forall {a b : P}, le zero a -> le zero b -> le zero (add a b)
  zero_lt_add_left : forall {a b : P}, lt zero a -> le zero b -> lt zero (add a b)
  zero_lt_add_right : forall {a b : P}, le zero a -> lt zero b -> lt zero (add a b)
  eq_zero_or_pos : forall {a : P}, le zero a -> a = zero \/ lt zero a

/-- `Nat` satisfies `PosWeight` (exact integer-scaled distributions). -/
instance instPosWeightNat : PosWeight Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  lt := Nat.lt
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  le_refl := Nat.le_refl
  le_of_lt h := Nat.le_of_lt h
  lt_irrefl := Nat.lt_irrefl
  zero_le_add _ _ := Nat.zero_le _
  zero_lt_add_left ha _ := Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
  zero_lt_add_right _ hb := Nat.lt_of_lt_of_le hb (Nat.le_add_left _ _)
  eq_zero_or_pos {a} _ := by
    cases a with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (Nat.zero_lt_succ k)

/-- Raw nonnegative fraction `num / den` with positive denominator `den > 0`. -/
structure NNRatRaw where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Equivalence relation on raw nonnegative fractions: `a/b ~ c/d` iff `a * d = c * b`. -/
def NNRatRaw.equiv (x y : NNRatRaw) : Prop :=
  x.num * y.den = y.num * x.den

/-- Cross-multiplication helper for `NNRat` well-definedness proofs. -/
theorem nat_cross_mul4 {a b c d e f : Nat} (h : a * e = b * c) :
    a * d * (e * f) = b * f * (c * d) := by
  have h1 : a * d * (e * f) = (a * e) * (d * f) := by
    ac_rfl
  have h2 : b * f * (c * d) = (b * c) * (d * f) := by
    ac_rfl
  rw [h1, h2, h]

/-- Setoid of nonnegative fractions. -/
def nnRatSetoid : Setoid NNRatRaw where
  r := NNRatRaw.equiv
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} hab hbc => by
        unfold NNRatRaw.equiv at hab hbc
        unfold NNRatRaw.equiv
        have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
          calc
            a.num * c.den * b.den = (a.num * b.den) * c.den := by
              ac_rfl
            _ = (b.num * a.den) * c.den := by rw [hab]
            _ = a.den * (b.num * c.den) := by
              ac_rfl
            _ = a.den * (c.num * b.den) := by rw [hbc]
            _ = c.num * a.den * b.den := by
              ac_rfl
        exact Nat.eq_of_mul_eq_mul_right b.den_pos hmul }

/-- Exact zero-Mathlib nonnegative rational numbers `Q>=0`. -/
def NNRat : Type := Quotient nnRatSetoid

namespace NNRat

/-- Construct a nonnegative rational `n / d` from `0 < d`. -/
def mk (n d : Nat) (hd : 0 < d) : NNRat :=
  Quotient.mk nnRatSetoid (NNRatRaw.mk n d hd)

/-- Zero in `NNRat`. -/
def zero : NNRat := mk 0 1 (Nat.zero_lt_succ 0)

/-- One in `NNRat`. -/
def one : NNRat := mk 1 1 (Nat.zero_lt_succ 0)

/-- Addition of raw nonnegative fractions. -/
def addRaw (x y : NNRatRaw) : NNRatRaw :=
  NNRatRaw.mk (x.num * y.den + y.num * x.den) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)

/-- Addition on `NNRat` via curried `Quotient.lift` (pure 7-bit ASCII). -/
def add (p q : NNRat) : NNRat :=
  Quotient.lift (fun x =>
    Quotient.lift (fun y => Quotient.mk nnRatSetoid (addRaw x y)) (by
      intro b1 b2 hb
      apply Quotient.sound
      show (x.num * b1.den + b1.num * x.den) * (x.den * b2.den) =
        (x.num * b2.den + b2.num * x.den) * (x.den * b1.den)
      rw [Nat.add_mul, Nat.add_mul]
      have t1 : x.num * b1.den * (x.den * b2.den) = x.num * b2.den * (x.den * b1.den) := by
        ac_rfl
      have t2 : b1.num * x.den * (x.den * b2.den) = b2.num * x.den * (x.den * b1.den) := by
        have h' : b1.num * b2.den = b2.num * b1.den := hb
        have l1 : b1.num * x.den * (x.den * b2.den) = (b1.num * b2.den) * (x.den * x.den) := by
          ac_rfl
        have l2 : b2.num * x.den * (x.den * b1.den) = (b2.num * b1.den) * (x.den * x.den) := by
          ac_rfl
        rw [l1, l2, h']
      rw [t1, t2]) q) (by
    intro a1 a2 ha
    refine Quotient.ind (motive := fun z =>
      Quotient.lift (fun y => Quotient.mk nnRatSetoid (addRaw a1 y)) _ z =
      Quotient.lift (fun y => Quotient.mk nnRatSetoid (addRaw a2 y)) _ z) ?_ q
    intro y
    apply Quotient.sound
    show (a1.num * y.den + y.num * a1.den) * (a2.den * y.den) =
      (a2.num * y.den + y.num * a2.den) * (a1.den * y.den)
    rw [Nat.add_mul, Nat.add_mul]
    have t1 : a1.num * y.den * (a2.den * y.den) = a2.num * y.den * (a1.den * y.den) :=
      nat_cross_mul4 ha
    have t2 : y.num * a1.den * (a2.den * y.den) = y.num * a2.den * (a1.den * y.den) := by
      ac_rfl
    rw [t1, t2]) p

/-- Non-strict inequality on `NNRat`. -/
def le (p q : NNRat) : Prop :=
  Quotient.lift (fun x =>
    Quotient.lift (fun y => x.num * y.den <= y.num * x.den) (by
      intro b1 b2 hb
      apply propext
      have hscale : forall u v k : Nat, 0 < k -> (u <= v <-> u * k <= v * k) := fun u v k hk =>
        Iff.intro (fun h => Nat.mul_le_mul_right k h) (fun h => Nat.le_of_mul_le_mul_right h hk)
      rw [hscale (x.num * b1.den) (b1.num * x.den) b2.den b2.den_pos]
      rw [hscale (x.num * b2.den) (b2.num * x.den) b1.den b1.den_pos]
      have t1 : x.num * b1.den * b2.den = x.num * b2.den * b1.den := by
        ac_rfl
      have t2 : b1.num * x.den * b2.den = b2.num * x.den * b1.den := by
        have h' : b1.num * b2.den = b2.num * b1.den := hb
        have l1 : b1.num * x.den * b2.den = (b1.num * b2.den) * x.den := by
          ac_rfl
        have l2 : b2.num * x.den * b1.den = (b2.num * b1.den) * x.den := by
          ac_rfl
        rw [l1, l2, h']
      rw [t1, t2]) q) (by
    intro a1 a2 ha
    refine Quotient.ind (motive := fun z =>
      Quotient.lift (fun y => a1.num * y.den <= y.num * a1.den) _ z =
      Quotient.lift (fun y => a2.num * y.den <= y.num * a2.den) _ z) ?_ q
    intro y
    apply propext
    show a1.num * y.den <= y.num * a1.den <-> a2.num * y.den <= y.num * a2.den
    have hscale : forall u v k : Nat, 0 < k -> (u <= v <-> u * k <= v * k) := fun u v k hk =>
      Iff.intro (fun h => Nat.mul_le_mul_right k h) (fun h => Nat.le_of_mul_le_mul_right h hk)
    rw [hscale (a1.num * y.den) (y.num * a1.den) a2.den a2.den_pos]
    rw [hscale (a2.num * y.den) (y.num * a2.den) a1.den a1.den_pos]
    have t1 : a1.num * y.den * a2.den = a2.num * y.den * a1.den := by
      have h' : a1.num * a2.den = a2.num * a1.den := ha
      have l1 : a1.num * y.den * a2.den = (a1.num * a2.den) * y.den := by
        ac_rfl
      have l2 : a2.num * y.den * a1.den = (a2.num * a1.den) * y.den := by
        ac_rfl
      rw [l1, l2, h']
    have t2 : y.num * a1.den * a2.den = y.num * a2.den * a1.den := by
      ac_rfl
    rw [t1, t2]) p

/-- Strict inequality on `NNRat`. -/
def lt (x y : NNRat) : Prop :=
  le x y /\ Ne x y

/-- `NNRat` satisfies `PosWeight`, enabling exact rational PMFs with zero Mathlib. -/
instance instPosWeightNNRat : PosWeight NNRat where
  zero := NNRat.zero
  add := NNRat.add
  le := NNRat.le
  lt := NNRat.lt
  zero_add := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      show (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]
  add_zero := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      show (x.num * 1 + 0 * x.den) * x.den = x.num * (x.den * 1)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  add_assoc := fun a b c => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          apply Quotient.sound
          show ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) *
              (x.den * (y.den * z.den)) =
            (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) *
              (x.den * y.den * z.den)
          have hnum : (x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den) =
              x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
            have t1 : x.num * y.den * z.den = x.num * (y.den * z.den) := Nat.mul_assoc _ _ _
            have t2 : y.num * x.den * z.den = y.num * z.den * x.den := by
              rw [Nat.mul_assoc, Nat.mul_comm x.den z.den, <- Nat.mul_assoc]
            have t3 : z.num * (x.den * y.den) = z.num * y.den * x.den := by
              rw [Nat.mul_comm x.den y.den, <- Nat.mul_assoc]
            rw [t1, t2, t3]
          rw [hnum, Nat.mul_assoc x.den y.den z.den]
  add_comm := fun a b => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        apply Quotient.sound
        show (x.num * y.den + y.num * x.den) * (y.den * x.den) =
          (y.num * x.den + x.num * y.den) * (x.den * y.den)
        rw [Nat.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]
  le_refl := fun a => by
    induction a using Quotient.ind with
    | _ x => exact Nat.le_refl (x.num * x.den)
  le_of_lt h := h.1
  lt_irrefl _ h := h.2 rfl
  zero_le_add := fun {a b} _ _ => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        show 0 * (x.den * y.den) <= (x.num * y.den + y.num * x.den) * 1
        rw [Nat.zero_mul]
        exact Nat.zero_le _
  zero_lt_add_left := fun {a b} hxa _ => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        refine And.intro (by
          show 0 * (x.den * y.den) <= (x.num * y.den + y.num * x.den) * 1
          rw [Nat.zero_mul]
          exact Nat.zero_le _) ?_
        intro heq
        have hraw := Quotient.exact heq
        change 0 * (x.den * y.den) = (x.num * y.den + y.num * x.den) * 1 at hraw
        rw [Nat.zero_mul, Nat.mul_one] at hraw
        have hx0 : x.num * y.den = 0 := by omega
        have hxn : x.num = 0 := by
          cases Nat.mul_eq_zero.mp hx0 with
          | inl h0 => exact h0
          | inr hd0 => exact False.elim (Nat.ne_of_gt y.den_pos hd0)
        apply hxa.2
        apply Quotient.sound
        show 0 * x.den = x.num * 1
        rw [hxn, Nat.zero_mul, Nat.zero_mul]
  zero_lt_add_right := fun {a b} _ hxb => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        refine And.intro (by
          show 0 * (x.den * y.den) <= (x.num * y.den + y.num * x.den) * 1
          rw [Nat.zero_mul]
          exact Nat.zero_le _) ?_
        intro heq
        have hraw := Quotient.exact heq
        change 0 * (x.den * y.den) = (x.num * y.den + y.num * x.den) * 1 at hraw
        rw [Nat.zero_mul, Nat.mul_one] at hraw
        have hy0 : y.num * x.den = 0 := by omega
        have hyn : y.num = 0 := by
          cases Nat.mul_eq_zero.mp hy0 with
          | inl h0 => exact h0
          | inr hd0 => exact False.elim (Nat.ne_of_gt x.den_pos hd0)
        apply hxb.2
        apply Quotient.sound
        show 0 * y.den = y.num * 1
        rw [hyn, Nat.zero_mul, Nat.zero_mul]
  eq_zero_or_pos := fun {a} _ => by
    induction a using Quotient.ind with
    | _ x =>
      cases hx : x.num with
      | zero =>
        left
        apply Quotient.sound
        show x.num * 1 = 0 * x.den
        simp only [hx, Nat.zero_mul]
      | succ k =>
        right
        refine And.intro (by show 0 * x.den <= x.num * 1; rw [Nat.zero_mul]; exact Nat.zero_le _) ?_
        intro heq
        have hraw := Quotient.exact heq
        change 0 * x.den = x.num * 1 at hraw
        rw [hx, Nat.zero_mul, Nat.mul_one] at hraw
        exact Nat.succ_ne_zero k hraw.symm

end NNRat

/-- Sum of a list of weights in a `PosWeight` monoid. -/
def listWeightSum {P : Type v} [PosWeight P] : List P -> P
  | [] => PosWeight.zero
  | w :: ws => PosWeight.add w (listWeightSum ws)

/-- Sum of nonnegative weights is nonnegative. -/
theorem listWeightSum_nonneg {P : Type v} [PosWeight P] :
    forall (l : List P), (forall w, List.Mem w l -> PosWeight.le PosWeight.zero w) ->
      PosWeight.le PosWeight.zero (listWeightSum l)
  | [], _ => PosWeight.le_refl PosWeight.zero
  | w :: ws, h =>
    PosWeight.zero_le_add
      (h w (List.Mem.head _))
      (listWeightSum_nonneg ws (fun u hu => h u (List.Mem.tail _ hu)))

/-- Sum of nonnegative weights is strictly positive iff at least one entry is strictly positive. -/
theorem listWeightSum_pos_iff {P : Type v} [PosWeight P] :
    forall (l : List P), (forall w, List.Mem w l -> PosWeight.le PosWeight.zero w) ->
      (PosWeight.lt PosWeight.zero (listWeightSum l) <->
        exists w, List.Mem w l /\ PosWeight.lt PosWeight.zero w)
  | [], _ =>
    Iff.intro
      (fun h => False.elim (PosWeight.lt_irrefl PosWeight.zero h))
      (fun h => by cases h with | intro _ hm => cases hm.1)
  | w :: ws, h => by
    have hw : PosWeight.le PosWeight.zero w := h w (List.Mem.head _)
    have hws : forall u, List.Mem u ws -> PosWeight.le PosWeight.zero u :=
      fun u hu => h u (List.Mem.tail _ hu)
    have hsum_nn : PosWeight.le PosWeight.zero (listWeightSum ws) := listWeightSum_nonneg ws hws
    constructor
    . intro hpos
      cases PosWeight.eq_zero_or_pos hw with
      | inl hw0 =>
        rw [listWeightSum, hw0, PosWeight.zero_add] at hpos
        cases (listWeightSum_pos_iff ws hws).mp hpos with
        | intro u hu => exact Exists.intro u (And.intro (List.Mem.tail _ hu.1) hu.2)
      | inr hwp =>
        exact Exists.intro w (And.intro (List.Mem.head _) hwp)
    . intro hex
      cases hex with
      | intro u hu =>
        cases hu.1 with
        | head =>
          exact PosWeight.zero_lt_add_left hu.2 hsum_nn
        | tail _ hmem =>
          have hws_pos : PosWeight.lt PosWeight.zero (listWeightSum ws) :=
            (listWeightSum_pos_iff ws hws).mpr (Exists.intro u (And.intro hmem hu.2))
          exact PosWeight.zero_lt_add_right hw hws_pos

/-- Finite probability mass function over `Omega` valued in any `PosWeight P`. -/
structure FinitePMF (Omega : Type u) (P : Type v) [PosWeight P] where
  support : List Omega
  nodup : support.Nodup
  weight : Omega -> P
  nonneg : forall w, PosWeight.le PosWeight.zero (weight w)
  pos_iff_mem : forall w, PosWeight.lt PosWeight.zero (weight w) <-> List.Mem w support
  nonempty : exists w, List.Mem w support

/-- Total mass of a `FinitePMF`. -/
def FinitePMF.totalWeight {Omega : Type u} {P : Type v} [PosWeight P]
    (pmf : FinitePMF Omega P) : P :=
  listWeightSum (pmf.support.map pmf.weight)

/-- Pushforward probability mass of a single observation `v` under observable map `obs`. -/
def FinitePMF.pushforwardWeight {Omega : Type u} {View : Type _} {P : Type v} [PosWeight P]
    [DecidableEq View] (pmf : FinitePMF Omega P) (obs : Omega -> View) (v : View) : P :=
  listWeightSum (pmf.support.map fun w => if obs w = v then pmf.weight w else PosWeight.zero)

/-- Pushforward mass at `v` is strictly positive iff some support element maps to `v`. -/
theorem FinitePMF.pushforwardWeight_pos_iff {Omega : Type u} {View : Type _} {P : Type v}
    [PosWeight P] [DecidableEq View]
    (pmf : FinitePMF Omega P) (obs : Omega -> View) (v : View) :
    PosWeight.lt PosWeight.zero (pmf.pushforwardWeight obs v) <->
      exists w, List.Mem w pmf.support /\ obs w = v := by
  unfold FinitePMF.pushforwardWeight
  have hnn : forall p,
      List.Mem p (pmf.support.map fun w => if obs w = v then pmf.weight w else PosWeight.zero) ->
      PosWeight.le PosWeight.zero p := by
    intro p hp
    cases List.mem_map.mp hp with
    | intro w hw =>
      rw [<- hw.2]
      split
      . exact pmf.nonneg w
      . exact PosWeight.le_refl PosWeight.zero
  rw [listWeightSum_pos_iff _ hnn]
  constructor
  . intro hex
    cases hex with
    | intro p hp =>
      cases List.mem_map.mp hp.1 with
      | intro w hw =>
        have hpos := hp.2
        rw [<- hw.2] at hpos
        split at hpos
        . rename_i hobs
          exact Exists.intro w (And.intro hw.1 hobs)
        . exact False.elim (PosWeight.lt_irrefl PosWeight.zero hpos)
  . intro hex
    cases hex with
    | intro w hw =>
      refine Exists.intro (pmf.weight w) (And.intro ?_ ((pmf.pos_iff_mem w).mpr hw.1))
      apply List.mem_map.mpr
      refine Exists.intro w (And.intro hw.1 ?_)
      simp only [hw.2, ite_true]

/-- Distributional independence of an indexed observable family implies support independence. -/
theorem dist_indep_implies_support_indep {Omega : Type u} {Idx : Type _} {View : Type _}
    {P : Type v} [PosWeight P] [DecidableEq View]
    (pmf : FinitePMF Omega P) (obs : Idx -> Omega -> View)
    (hdist : forall i j v, pmf.pushforwardWeight (obs i) v = pmf.pushforwardWeight (obs j) v) :
    forall i j v,
      (exists w, List.Mem w pmf.support /\ obs i w = v) ->
      (exists w, List.Mem w pmf.support /\ obs j w = v) := by
  intro i j v hi
  have hpos_i : PosWeight.lt PosWeight.zero (pmf.pushforwardWeight (obs i) v) :=
    (pmf.pushforwardWeight_pos_iff (obs i) v).mpr hi
  rw [hdist i j v] at hpos_i
  exact (pmf.pushforwardWeight_pos_iff (obs j) v).mp hpos_i

/-- Complement weight of a Boolean failure event: zero iff no support element fails. -/
def FinitePMF.failWeight {Omega : Type u} {P : Type v} [PosWeight P]
    (pmf : FinitePMF Omega P) (ok : Omega -> Bool) : P :=
  listWeightSum (pmf.support.map fun w => if ok w then PosWeight.zero else pmf.weight w)

/-- Zero failure probability implies pointwise correctness on every element of the support. -/
theorem FinitePMF.all_ok_of_failWeight_zero {Omega : Type u} {P : Type v} [PosWeight P]
    (pmf : FinitePMF Omega P) (ok : Omega -> Bool)
    (hzero : pmf.failWeight ok = PosWeight.zero) :
    forall w, List.Mem w pmf.support -> ok w = true := by
  intro w hw
  cases hok : ok w with
  | true => rfl
  | false =>
    have hnn : forall p,
        List.Mem p (pmf.support.map fun u => if ok u then PosWeight.zero else pmf.weight u) ->
        PosWeight.le PosWeight.zero p := by
      intro p hp
      cases List.mem_map.mp hp with
      | intro u hu =>
        rw [<- hu.2]
        split
        . exact PosWeight.le_refl PosWeight.zero
        . exact pmf.nonneg u
    have hpos : PosWeight.lt PosWeight.zero (pmf.failWeight ok) := by
      unfold FinitePMF.failWeight
      rw [listWeightSum_pos_iff _ hnn]
      refine Exists.intro (pmf.weight w) (And.intro ?_ ((pmf.pos_iff_mem w).mpr hw))
      apply List.mem_map.mpr
      refine Exists.intro w (And.intro hw ?_)
      simp only [hok, Bool.false_eq_true, ite_false]
    rw [hzero] at hpos
    exact False.elim (PosWeight.lt_irrefl PosWeight.zero hpos)

/-! ## Section 3: Definition 1 (Online-Optimal Secure Two-Party Protocols) -/

/-- Support-level online-optimal secure two-party protocol (Hiwatashi-Nuida 2023, Def. 1). -/
structure OnlineOptimalProtocol
    (X0 X1 M0 M1 R0 R1 G : Type) [AbGroup G] (f : X0 -> X1 -> G) where
  n0 : Nat
  n1 : Nat
  eX0 : Equiv X0 (Fin n0)
  eM0 : Equiv M0 (Fin n0)
  eX1 : Equiv X1 (Fin n1)
  eM1 : Equiv M1 (Fin n1)
  CR : R0 -> R1 -> Prop
  cr_nonempty : exists r0 r1, CR r0 r1
  left_active : forall r0, exists r1, CR r0 r1
  right_active : forall r1, exists r0, CR r0 r1
  msg0 : X0 -> R0 -> M0
  msg1 : X1 -> R1 -> M1
  eval0 : X0 -> R0 -> M1 -> G
  eval1 : X1 -> R1 -> M0 -> G
  correct : forall x0 x1 r0 r1, CR r0 r1 ->
    AbGroup.add (eval0 x0 r0 (msg1 x1 r1)) (eval1 x1 r1 (msg0 x0 r0)) = f x0 x1
  sec0 : forall x1 x1' r0 m1,
    (exists r1, CR r0 r1 /\ msg1 x1 r1 = m1) ->
    (exists r1', CR r0 r1' /\ msg1 x1' r1' = m1)
  sec1 : forall x0 x0' r1 m0,
    (exists r0, CR r0 r1 /\ msg0 x0 r0 = m0) ->
    (exists r0', CR r0' r1 /\ msg0 x0' r0' = m0)

/-- Full distributional online-optimal secure two-party protocol (exact Def. 1 with `FinitePMF`). -/
structure DistOnlineOptimalProtocol
    (X0 X1 M0 M1 R0 R1 G P : Type) [AbGroup G] [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1]
    (f : X0 -> X1 -> G) where
  n0 : Nat
  n1 : Nat
  eX0 : Equiv X0 (Fin n0)
  eM0 : Equiv M0 (Fin n0)
  eX1 : Equiv X1 (Fin n1)
  eM1 : Equiv M1 (Fin n1)
  gen : FinitePMF (Prod R0 R1) P
  left_active : forall r0, exists r1, List.Mem (r0, r1) gen.support
  right_active : forall r1, exists r0, List.Mem (r0, r1) gen.support
  msg0 : X0 -> R0 -> M0
  msg1 : X1 -> R1 -> M1
  eval0 : X0 -> R0 -> M1 -> G
  eval1 : X1 -> R1 -> M0 -> G
  correct : forall x0 x1 r0 r1, List.Mem (r0, r1) gen.support ->
    AbGroup.add (eval0 x0 r0 (msg1 x1 r1)) (eval1 x1 r1 (msg0 x0 r0)) = f x0 x1
  dist_sec0 : forall x1 x1' v,
    gen.pushforwardWeight (fun p => (p.1, msg1 x1 p.2)) v =
    gen.pushforwardWeight (fun p => (p.1, msg1 x1' p.2)) v
  dist_sec1 : forall x0 x0' v,
    gen.pushforwardWeight (fun p => (p.2, msg0 x0 p.1)) v =
    gen.pushforwardWeight (fun p => (p.2, msg0 x0' p.1)) v

/-- Bridge: every distributionally secure online-optimal protocol is support-level secure. -/
def DistOnlineOptimalProtocol.toSupport
    {X0 X1 M0 M1 R0 R1 G P : Type} [AbGroup G] [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1]
    {f : X0 -> X1 -> G} (proto : DistOnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G P f) :
    OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f where
  n0 := proto.n0
  n1 := proto.n1
  eX0 := proto.eX0
  eM0 := proto.eM0
  eX1 := proto.eX1
  eM1 := proto.eM1
  CR r0 r1 := List.Mem (r0, r1) proto.gen.support
  cr_nonempty := by
    cases proto.gen.nonempty with
    | intro p hmem =>
      cases p with
      | mk r0 r1 => exact Exists.intro r0 (Exists.intro r1 hmem)
  left_active := proto.left_active
  right_active := proto.right_active
  msg0 := proto.msg0
  msg1 := proto.msg1
  eval0 := proto.eval0
  eval1 := proto.eval1
  correct := proto.correct
  sec0 := by
    intro x1 x1' r0 m1 h
    cases h with
    | intro r1 hr1 =>
      have hsup := dist_indep_implies_support_indep proto.gen
        (fun x (p : Prod R0 R1) => (p.1, proto.msg1 x p.2)) proto.dist_sec0
        x1 x1' (r0, m1)
        (Exists.intro (r0, r1) (And.intro hr1.1 (by simp only [hr1.2])))
      cases hsup with
      | intro p hp =>
        cases p with
        | mk r0' r1' =>
          have hpair := hp.2
          simp only [Prod.mk.injEq] at hpair
          cases hpair.1
          exact Exists.intro r1' (And.intro hp.1 hpair.2)
  sec1 := by
    intro x0 x0' r1 m0 h
    cases h with
    | intro r0 hr0 =>
      have hsup := dist_indep_implies_support_indep proto.gen
        (fun x (p : Prod R0 R1) => (p.2, proto.msg0 x p.1)) proto.dist_sec1
        x0 x0' (r1, m0)
        (Exists.intro (r0, r1) (And.intro hr0.1 (by simp only [hr0.2])))
      cases hsup with
      | intro p hp =>
        cases p with
        | mk r0' r1' =>
          have hpair := hp.2
          simp only [Prod.mk.injEq] at hpair
          cases hpair.1
          exact Exists.intro r0' (And.intro hp.1 hpair.2)

/-! ## Section 4: Definition 2 (Causal Multi-Round Communication-Optimal Protocols) -/

/-- Full `T`-round message transcript assigning a message in `RoundMsg t` to each round `t`. -/
abbrev Transcript {T : Nat} (RoundMsg : Fin T -> Type) : Type :=
  (t : Fin T) -> RoundMsg t

/-- Strictly earlier prefix of messages exchanged before round `t`. -/
abbrev RoundPrefix {T : Nat} (RoundMsg : Fin T -> Type) (t : Fin T) : Type :=
  (s : Fin T) -> s.val < t.val -> RoundMsg s

/-- Messages sent by `P0` across even 0-indexed rounds (`M0 = M^1 x M^3 x ...`). -/
abbrev P0Msg {T : Nat} (RoundMsg : Fin T -> Type) : Type :=
  (t : Fin T) -> t.val % 2 = 0 -> RoundMsg t

/-- Messages sent by `P1` across odd 0-indexed rounds (`M1 = M^2 x M^4 x ...`). -/
abbrev P1Msg {T : Nat} (RoundMsg : Fin T -> Type) : Type :=
  (t : Fin T) -> t.val % 2 = 1 -> RoundMsg t

/-- Recombine `P0`'s messages and `P1`'s messages into a full `T`-round transcript. -/
def combineTranscript {T : Nat} {RoundMsg : Fin T -> Type}
    (m0 : P0Msg RoundMsg) (m1 : P1Msg RoundMsg) : Transcript RoundMsg :=
  fun t => if h : t.val % 2 = 0 then m0 t h else m1 t (by omega)

/-- Split a full `T`-round transcript into `(P0Msg, P1Msg)`. -/
def splitTranscript {T : Nat} {RoundMsg : Fin T -> Type}
    (tr : Transcript RoundMsg) : Prod (P0Msg RoundMsg) (P1Msg RoundMsg) :=
  (fun t _ => tr t, fun t _ => tr t)

/-- Splitting after combining recovers `(m0, m1)`. -/
theorem split_combineTranscript {T : Nat} {RoundMsg : Fin T -> Type}
    (m0 : P0Msg RoundMsg) (m1 : P1Msg RoundMsg) :
    splitTranscript (combineTranscript m0 m1) = (m0, m1) := by
  apply Prod.ext
  . funext t ht
    unfold splitTranscript combineTranscript
    simp only [ht, dite_true]
  . funext t ht
    unfold splitTranscript combineTranscript
    have hne : Not (t.val % 2 = 0) := by omega
    simp only [hne, dite_false]

/-- Combining after splitting recovers the original transcript. -/
theorem combine_splitTranscript {T : Nat} {RoundMsg : Fin T -> Type}
    (tr : Transcript RoundMsg) :
    combineTranscript (splitTranscript tr).1 (splitTranscript tr).2 = tr := by
  funext t
  unfold splitTranscript combineTranscript
  split <;> rfl

/-- Canonical equivalence `Transcript RoundMsg ~= Prod (P0Msg RoundMsg) (P1Msg RoundMsg)`. -/
def transcriptEquiv {T : Nat} (RoundMsg : Fin T -> Type) :
    Equiv (Transcript RoundMsg) (Prod (P0Msg RoundMsg) (P1Msg RoundMsg)) where
  toFun := splitTranscript
  invFun p := combineTranscript p.1 p.2
  left_inv := combine_splitTranscript
  right_inv p := split_combineTranscript p.1 p.2

/-- Causal round-by-round execution producing the message at round `k < T`. -/
def runRound {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 R0 R1 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) (k : Nat) (hk : k < T) :
    RoundMsg (Fin.mk k hk) :=
  let pref : RoundPrefix RoundMsg (Fin.mk k hk) :=
    fun s hs => runRound step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)
  if h : k % 2 = 0 then
    step0 (Fin.mk k hk) h x0 r0 pref
  else
    step1 (Fin.mk k hk) (by show k % 2 = 1; omega) x1 r1 pref
termination_by k

/-- Full causal transcript generated by `(step0, step1)` on `(x0, r0, x1, r1)`. -/
def runTranscript {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 R0 R1 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) : Transcript RoundMsg :=
  fun t => runRound step0 step1 x0 r0 x1 r1 t.val t.isLt

/-- Causal simulation of `P0` against fixed incoming messages `m1 : P1Msg` at round `k < T`. -/
def sim0Round {T : Nat} {RoundMsg : Fin T -> Type} {X0 R0 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (m1 : P1Msg RoundMsg) (k : Nat) (hk : k < T) :
    RoundMsg (Fin.mk k hk) :=
  if h : k % 2 = 0 then
    step0 (Fin.mk k hk) h x0 r0
      (fun s hs => sim0Round step0 x0 r0 m1 s.val (Nat.lt_trans hs hk))
  else
    m1 (Fin.mk k hk) (by show k % 2 = 1; omega)
termination_by k

/-- Causal simulation of `P1` against fixed incoming messages `m0 : P0Msg` at round `k < T`. -/
def sim1Round {T : Nat} {RoundMsg : Fin T -> Type} {X1 R1 : Type}
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x1 : X1) (r1 : R1) (m0 : P0Msg RoundMsg) (k : Nat) (hk : k < T) :
    RoundMsg (Fin.mk k hk) :=
  if h : k % 2 = 0 then
    m0 (Fin.mk k hk) h
  else
    step1 (Fin.mk k hk) (by show k % 2 = 1; omega) x1 r1
      (fun s hs => sim1Round step1 x1 r1 m0 s.val (Nat.lt_trans hs hk))
termination_by k

/-- Response map `g^0_{x0, r0} : M1 -> M0` induced by `P0`'s causal next-message functions. -/
def party0Map {T : Nat} {RoundMsg : Fin T -> Type} {X0 R0 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (m1 : P1Msg RoundMsg) : P0Msg RoundMsg :=
  fun t _ => sim0Round step0 x0 r0 m1 t.val t.isLt

/-- Response map `g^1_{x1, r1} : M0 -> M1` induced by `P1`'s causal next-message functions. -/
def party1Map {T : Nat} {RoundMsg : Fin T -> Type} {X1 R1 : Type}
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x1 : X1) (r1 : R1) (m0 : P0Msg RoundMsg) : P1Msg RoundMsg :=
  fun t _ => sim1Round step1 x1 r1 m0 t.val t.isLt

/-- Support-level `T`-round communication-optimal secure 2PC protocol (Hiwatashi-Nuida Def. 2). -/
structure CommOptimalProtocol
    (X0 X1 R0 R1 G : Type) [AbGroup G] (f : X0 -> X1 -> G) where
  T : Nat
  RoundMsg : Fin T -> Type
  n0 : Nat
  n1 : Nat
  eX0 : Equiv X0 (Fin n0)
  eM0 : Equiv (P0Msg RoundMsg) (Fin n0)
  eX1 : Equiv X1 (Fin n1)
  eM1 : Equiv (P1Msg RoundMsg) (Fin n1)
  CR : R0 -> R1 -> Prop
  cr_nonempty : exists r0 r1, CR r0 r1
  left_active : forall r0, exists r1, CR r0 r1
  right_active : forall r1, exists r0, CR r0 r1
  step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t
  step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t
  eval0 : X0 -> R0 -> Transcript RoundMsg -> G
  eval1 : X1 -> R1 -> Transcript RoundMsg -> G
  correct : forall x0 x1 r0 r1, CR r0 r1 ->
    let tr := runTranscript step0 step1 x0 r0 x1 r1
    AbGroup.add (eval0 x0 r0 tr) (eval1 x1 r1 tr) = f x0 x1
  sec0 : forall x0 x1 x1' r0 tr,
    (exists r1, CR r0 r1 /\ runTranscript step0 step1 x0 r0 x1 r1 = tr) ->
    (exists r1', CR r0 r1' /\ runTranscript step0 step1 x0 r0 x1' r1' = tr)
  sec1 : forall x0 x0' x1 r1 tr,
    (exists r0, CR r0 r1 /\ runTranscript step0 step1 x0 r0 x1 r1 = tr) ->
    (exists r0', CR r0' r1 /\ runTranscript step0 step1 x0' r0' x1 r1 = tr)

/-- Full distributional `T`-round communication-optimal protocol (exact Def. 2 with `FinitePMF`). -/
structure DistCommOptimalProtocol
    (X0 X1 R0 R1 G P : Type) [AbGroup G] [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] (f : X0 -> X1 -> G) where
  T : Nat
  RoundMsg : Fin T -> Type
  decTr : DecidableEq (Transcript RoundMsg)
  n0 : Nat
  n1 : Nat
  eX0 : Equiv X0 (Fin n0)
  eM0 : Equiv (P0Msg RoundMsg) (Fin n0)
  eX1 : Equiv X1 (Fin n1)
  eM1 : Equiv (P1Msg RoundMsg) (Fin n1)
  gen : FinitePMF (Prod R0 R1) P
  left_active : forall r0, exists r1, List.Mem (r0, r1) gen.support
  right_active : forall r1, exists r0, List.Mem (r0, r1) gen.support
  step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t
  step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t
  eval0 : X0 -> R0 -> Transcript RoundMsg -> G
  eval1 : X1 -> R1 -> Transcript RoundMsg -> G
  correct : forall x0 x1 r0 r1, List.Mem (r0, r1) gen.support ->
    let tr := runTranscript step0 step1 x0 r0 x1 r1
    AbGroup.add (eval0 x0 r0 tr) (eval1 x1 r1 tr) = f x0 x1
  dist_sec0 : forall x0 x1 x1' v,
    @FinitePMF.pushforwardWeight _ _ _ _ (@instDecidableEqProd _ _ _ decTr)
      gen (fun p => (p.1, runTranscript step0 step1 x0 p.1 x1 p.2)) v =
    @FinitePMF.pushforwardWeight _ _ _ _ (@instDecidableEqProd _ _ _ decTr)
      gen (fun p => (p.1, runTranscript step0 step1 x0 p.1 x1' p.2)) v
  dist_sec1 : forall x0 x0' x1 v,
    @FinitePMF.pushforwardWeight _ _ _ _ (@instDecidableEqProd _ _ _ decTr)
      gen (fun p => (p.2, runTranscript step0 step1 x0 p.1 x1 p.2)) v =
    @FinitePMF.pushforwardWeight _ _ _ _ (@instDecidableEqProd _ _ _ decTr)
      gen (fun p => (p.2, runTranscript step0 step1 x0' p.1 x1 p.2)) v

/-- Bridge: every distributionally secure communication-optimal protocol is support-level secure. -/
def DistCommOptimalProtocol.toSupport
    {X0 X1 R0 R1 G P : Type} [AbGroup G] [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] {f : X0 -> X1 -> G}
    (proto : DistCommOptimalProtocol X0 X1 R0 R1 G P f) :
    CommOptimalProtocol X0 X1 R0 R1 G f where
  T := proto.T
  RoundMsg := proto.RoundMsg
  n0 := proto.n0
  n1 := proto.n1
  eX0 := proto.eX0
  eM0 := proto.eM0
  eX1 := proto.eX1
  eM1 := proto.eM1
  CR r0 r1 := List.Mem (r0, r1) proto.gen.support
  cr_nonempty := by
    cases proto.gen.nonempty with
    | intro p hmem =>
      cases p with
      | mk r0 r1 => exact Exists.intro r0 (Exists.intro r1 hmem)
  left_active := proto.left_active
  right_active := proto.right_active
  step0 := proto.step0
  step1 := proto.step1
  eval0 := proto.eval0
  eval1 := proto.eval1
  correct := proto.correct
  sec0 := by
    intro x0 x1 x1' r0 tr h
    cases h with
    | intro r1 hr1 =>
      letI : DecidableEq (Transcript proto.RoundMsg) := proto.decTr
      have hsup := dist_indep_implies_support_indep proto.gen
        (fun x (p : Prod R0 R1) => (p.1, runTranscript proto.step0 proto.step1 x0 p.1 x p.2))
        (proto.dist_sec0 x0)
        x1 x1' (r0, tr) (Exists.intro (r0, r1) (And.intro hr1.1 (by simp only [hr1.2])))
      cases hsup with
      | intro p hp =>
        cases p with
        | mk r0' r1' =>
          have hpair := hp.2
          simp only [Prod.mk.injEq] at hpair
          cases hpair.1
          exact Exists.intro r1' (And.intro hp.1 hpair.2)
  sec1 := by
    intro x0 x0' x1 r1 tr h
    cases h with
    | intro r0 hr0 =>
      letI : DecidableEq (Transcript proto.RoundMsg) := proto.decTr
      have hsup := dist_indep_implies_support_indep proto.gen
        (fun x (p : Prod R0 R1) => (p.2, runTranscript proto.step0 proto.step1 x p.1 x1 p.2))
        (fun a b => proto.dist_sec1 a b x1)
        x0 x0' (r1, tr) (Exists.intro (r0, r1) (And.intro hr0.1 (by simp only [hr0.2])))
      cases hsup with
      | intro p hp =>
        cases p with
        | mk r0' r1' =>
          have hpair := hp.2
          simp only [Prod.mk.injEq] at hpair
          cases hpair.1
          exact Exists.intro r0' (And.intro hp.1 hpair.2)

/-! ## Section 5: Definition 3 (Non-Redundancy) and Section 4.2 Function `f_hn23` -/

/-- Function `f` is non-redundant for `P0` if `f(x0, .) - f(x0', .)` is non-constant for `x0 != x0'`. -/
def NonRedundantP0 {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) : Prop :=
  forall x0 x0' : X0, Ne x0 x0' ->
    Not (exists c : G, forall x1 : X1, AbGroup.sub (f x0 x1) (f x0' x1) = c)

/-- Function `f` is non-redundant for `P1` if `f(., x1) - f(., x1')` is non-constant for `x1 != x1'`. -/
def NonRedundantP1 {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) : Prop :=
  forall x1 x1' : X1, Ne x1 x1' ->
    Not (exists c : G, forall x0 : X0, AbGroup.sub (f x0 x1) (f x0 x1') = c)

/-- Function `f` is non-redundant (Def. 3) if it is non-redundant for both `P0` and `P1`. -/
def NonRedundant {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) : Prop :=
  NonRedundantP0 f /\ NonRedundantP1 f

/-- Witness characterization of `NonRedundantP0` when `X1` has a basepoint `y0`. -/
theorem nonRedundantP0_witness {X0 X1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (hnr : NonRedundantP0 f) {x0 x0' : X0} (hne : Ne x0 x0') (y0 : X1) :
    exists y1 : X1, Ne (AbGroup.sub (f x0 y0) (f x0' y0)) (AbGroup.sub (f x0 y1) (f x0' y1)) := by
  apply Classical.byContradiction
  intro hno
  apply hnr x0 x0' hne
  refine Exists.intro (AbGroup.sub (f x0 y0) (f x0' y0)) ?_
  intro y1
  apply Classical.byContradiction
  intro hdiff
  exact hno (Exists.intro y1 (fun heq => hdiff heq.symm))

/-- Witness characterization of `NonRedundantP1` when `X0` has a basepoint `x0`. -/
theorem nonRedundantP1_witness {X0 X1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (hnr : NonRedundantP1 f) {x1 x1' : X1} (hne : Ne x1 x1') (x0 : X0) :
    exists x0' : X0, Ne (AbGroup.sub (f x0 x1) (f x0 x1')) (AbGroup.sub (f x0' x1) (f x0' x1')) := by
  apply Classical.byContradiction
  intro hno
  apply hnr x1 x1' hne
  refine Exists.intro (AbGroup.sub (f x0 x1) (f x0 x1')) ?_
  intro x0'
  apply Classical.byContradiction
  intro hdiff
  exact hno (Exists.intro x0' (fun heq => hdiff heq.symm))

/-- Hiwatashi-Nuida (Section 4.2, p. 18:9) target function `f : [N] x [N] -> {0, 1}^2`. -/
def f_hn23 (N : Nat) (x0 x1 : Fin N) : Prod Bool Bool :=
  (x0.val == 0 && x1.val == 0, x0.val == x1.val)

/-- `f_hn23` matches the paper's 3-way case definition (`11`, `01`, `00`). -/
theorem f_hn23_cases (N : Nat) (x0 x1 : Fin N) :
    f_hn23 N x0 x1 =
      if x0.val == 0 && x1.val == 0 then (true, true)
      else if x0.val == x1.val then (false, true)
      else (false, false) := by
  unfold f_hn23
  cases h0 : (x0.val == 0) <;> cases h1 : (x1.val == 0) <;> cases heq : (x0.val == x1.val) <;>
    simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  . exfalso
    have hx0 : x0.val = 0 := beq_iff_eq.mp h0
    have hx1 : x1.val = 0 := beq_iff_eq.mp h1
    have hcontra : (x0.val == x1.val) = true := beq_iff_eq.mpr (hx0.trans hx1.symm)
    rw [hcontra] at heq
    cases heq

/-- `f_hn23` is symmetric in its two inputs. -/
theorem f_hn23_symm (N : Nat) (x0 x1 : Fin N) : f_hn23 N x0 x1 = f_hn23 N x1 x0 := by
  unfold f_hn23
  apply Prod.ext
  . exact Bool.and_comm _ _
  . cases h : (x0.val == x1.val)
    . symm
      exact beq_false_of_ne (fun heq => by
        have ht : (x0.val == x1.val) = true := beq_iff_eq.mpr heq.symm
        rw [ht] at h
        cases h)
    . symm
      exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm

/-- `f_hn23 N` is non-redundant for `P0` for every `N : Nat` (`N = 0/1`, `N = 2`, `N >= 3`). -/
theorem f_hn23_nonRedundantP0 (N : Nat) : NonRedundantP0 (f_hn23 N) := by
  intro x0 x0' hne hex
  cases hex with
  | intro c hc =>
    have hval_ne : Not (x0.val = x0'.val) := fun h => hne (Fin.ext h)
    by_cases hN2 : N = 2
    . subst hN2
      have h0 := congrArg Prod.fst (hc (Fin.mk 0 (by omega)))
      have h1 := congrArg Prod.fst (hc (Fin.mk 1 (by omega)))
      have heq := h0.trans h1.symm
      cases x0 with
      | mk a ha =>
        cases x0' with
        | mk b hb =>
          change xor (a == 0 && (0 : Nat) == 0) (b == 0 && (0 : Nat) == 0) =
            xor (a == 0 && (1 : Nat) == 0) (b == 0 && (1 : Nat) == 0) at heq
          match a, b with
          | 0, 1 => cases heq
          | 1, 0 => cases heq
          | 0, 0 => exact hval_ne rfl
          | 1, 1 => exact hval_ne rfl
          | _ + 2, _ => omega
          | _, _ + 2 => omega
    . have hN3 : 3 <= N := by
        have hx0 := x0.isLt
        have hx0' := x0'.isLt
        omega
      have hz_ex : exists z : Fin N, Not (x0.val = z.val) /\ Not (x0'.val = z.val) := by
        by_cases h0 : Not (x0.val = 0) /\ Not (x0'.val = 0)
        . exact Exists.intro (Fin.mk 0 (by omega)) h0
        . by_cases h1 : Not (x0.val = 1) /\ Not (x0'.val = 1)
          . exact Exists.intro (Fin.mk 1 (by omega)) h1
          . refine Exists.intro (Fin.mk 2 (by omega)) (And.intro ?_ ?_)
            . intro hx2
              change x0.val = 2 at hx2
              by_cases hx0'0 : x0'.val = 0
              . exact h1 (And.intro (by omega) (by omega))
              . exact h0 (And.intro (by omega) hx0'0)
            . intro hx'2
              change x0'.val = 2 at hx'2
              by_cases hx00 : x0.val = 0
              . exact h1 (And.intro (by omega) (by omega))
              . exact h0 (And.intro hx00 (by omega))
      cases hz_ex with
      | intro z hz =>
        have hAtX0 := congrArg Prod.snd (hc x0)
        have hAtZ := congrArg Prod.snd (hc z)
        have heq := hAtX0.trans hAtZ.symm
        change xor (x0.val == x0.val) (x0'.val == x0.val) =
          xor (x0.val == z.val) (x0'.val == z.val) at heq
        have h1 : (x0.val == x0.val) = true := beq_iff_eq.mpr rfl
        have h2 : (x0'.val == x0.val) = false := beq_false_of_ne (fun h => hval_ne h.symm)
        have h3 : (x0.val == z.val) = false := beq_false_of_ne hz.1
        have h4 : (x0'.val == z.val) = false := beq_false_of_ne hz.2
        rw [h1, h2, h3, h4] at heq
        cases heq

/-- `f_hn23 N` is non-redundant for both `P0` and `P1` for every `N : Nat`. -/
theorem f_hn23_nonRedundant (N : Nat) : NonRedundant (f_hn23 N) := by
  refine And.intro (f_hn23_nonRedundantP0 N) ?_
  intro x1 x1' hne hex
  cases hex with
  | intro c hc =>
    apply f_hn23_nonRedundantP0 N x1 x1' hne
    refine Exists.intro c ?_
    intro x0
    rw [f_hn23_symm N x1 x0, f_hn23_symm N x1' x0]
    exact hc x0

/-- Negative control: at `N = 2`, the equality coordinate alone IS redundant. -/
theorem eq_coord_redundant_at_N2 :
    Not (NonRedundantP0 (fun x0 x1 : Fin 2 => (x0.val == x1.val))) := by
  intro hnr
  apply hnr (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) (by intro h; cases h)
  refine Exists.intro true ?_
  intro y
  cases y with
  | mk v hv =>
    match v with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega

/-- Negative control: for every `N >= 3`, the `(0, 0)` indicator coordinate alone IS redundant. -/
theorem delta00_coord_redundant_of_ge3 (N : Nat) (hN : 3 <= N) :
    Not (NonRedundantP0 (fun x0 x1 : Fin N => (x0.val == 0 && x1.val == 0))) := by
  intro hnr
  apply hnr (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) (by intro h; cases h)
  refine Exists.intro false ?_
  intro _
  rfl

/-! ## Section 6: Appendix A Non-Redundant Quotient Reduction -/

/-- `P0`-redundancy equivalence relation `x0 ~_0 x0'` iff `f(x0, .) - f(x0', .)` is constant. -/
def equiv0 {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) (x0 x0' : X0) : Prop :=
  exists c : G, forall x1 : X1, AbGroup.sub (f x0 x1) (f x0' x1) = c

/-- `P1`-redundancy equivalence relation `x1 ~_1 x1'` iff `f(., x1) - f(., x1')` is constant. -/
def equiv1 {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) (x1 x1' : X1) : Prop :=
  exists c : G, forall x0 : X0, AbGroup.sub (f x0 x1) (f x0 x1') = c

/-- `equiv0 f` is reflexive. -/
theorem equiv0_refl {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) (x0 : X0) :
    equiv0 f x0 x0 :=
  Exists.intro AbGroup.zero (fun x1 => AbGroup.sub_self (f x0 x1))

/-- `equiv0 f` is symmetric. -/
theorem equiv0_symm {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) {a b : X0}
    (h : equiv0 f a b) : equiv0 f b a := by
  cases h with
  | intro c hc =>
    refine Exists.intro (AbGroup.neg c) ?_
    intro x1
    rw [<- hc x1, AbGroup.neg_sub]

/-- `equiv0 f` is transitive. -/
theorem equiv0_trans {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) {a b c : X0}
    (hab : equiv0 f a b) (hbc : equiv0 f b c) : equiv0 f a c := by
  cases hab with
  | intro d1 hd1 =>
    cases hbc with
    | intro d2 hd2 =>
      refine Exists.intro (AbGroup.add d1 d2) ?_
      intro x1
      rw [<- hd1 x1, <- hd2 x1, AbGroup.sub_add_sub]

/-- `equiv1 f` is reflexive. -/
theorem equiv1_refl {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) (x1 : X1) :
    equiv1 f x1 x1 :=
  Exists.intro AbGroup.zero (fun x0 => AbGroup.sub_self (f x0 x1))

/-- `equiv1 f` is symmetric. -/
theorem equiv1_symm {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) {a b : X1}
    (h : equiv1 f a b) : equiv1 f b a := by
  cases h with
  | intro c hc =>
    refine Exists.intro (AbGroup.neg c) ?_
    intro x0
    rw [<- hc x0, AbGroup.neg_sub]

/-- `equiv1 f` is transitive. -/
theorem equiv1_trans {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) {a b c : X1}
    (hab : equiv1 f a b) (hbc : equiv1 f b c) : equiv1 f a c := by
  cases hab with
  | intro d1 hd1 =>
    cases hbc with
    | intro d2 hd2 =>
      refine Exists.intro (AbGroup.add d1 d2) ?_
      intro x0
      rw [<- hd1 x0, <- hd2 x0, AbGroup.sub_add_sub]

/-- Complete system of representatives `(X0', X1', iota0, iota1, phi0, phi1, h0, h1)` (Appendix A). -/
structure QuotientRepSystem {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) where
  X0' : Type
  X1' : Type
  iota0 : X0' -> X0
  iota1 : X1' -> X1
  phi0 : X0 -> X0'
  phi1 : X1 -> X1'
  h0 : X0 -> G
  h1 : X1 -> G
  h0_spec : forall x0 x1, AbGroup.sub (f x0 x1) (f (iota0 (phi0 x0)) x1) = h0 x0
  h1_spec : forall x0 x1, AbGroup.sub (f x0 x1) (f x0 (iota1 (phi1 x1))) = h1 x1
  rep0_distinct : forall a b : X0', Ne a b -> Not (equiv0 f (iota0 a) (iota0 b))
  rep1_distinct : forall a b : X1', Ne a b -> Not (equiv1 f (iota1 a) (iota1 b))

/-- Restricted function `f' : X0' x X1' -> G` associated with a `QuotientRepSystem`. -/
def QuotientRepSystem.restricted {X0 X1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (Q : QuotientRepSystem f) (a : Q.X0') (b : Q.X1') : G :=
  f (Q.iota0 a) (Q.iota1 b)

/-- Canonical existence of a `QuotientRepSystem` for any function `f : X0 -> X1 -> G`. -/
noncomputable def canonicalQuotientRepSystem {X0 X1 G : Type} [AbGroup G]
    (f : X0 -> X1 -> G) : QuotientRepSystem f :=
  let s0 : Setoid X0 :=
    { r := equiv0 f
      iseqv := { refl := equiv0_refl f, symm := equiv0_symm f, trans := equiv0_trans f } }
  let s1 : Setoid X1 :=
    { r := equiv1 f
      iseqv := { refl := equiv1_refl f, symm := equiv1_symm f, trans := equiv1_trans f } }
  let X0' := Quotient s0
  let X1' := Quotient s1
  let iota0 : X0' -> X0 := fun q => Classical.choose (Quotient.exists_rep q)
  let iota1 : X1' -> X1 := fun q => Classical.choose (Quotient.exists_rep q)
  let phi0 : X0 -> X0' := Quotient.mk s0
  let phi1 : X1 -> X1' := Quotient.mk s1
  have hrep0 : forall x0, equiv0 f x0 (iota0 (phi0 x0)) := fun x0 => by
    have hq : Quotient.mk s0 (iota0 (phi0 x0)) = Quotient.mk s0 x0 :=
      Classical.choose_spec (Quotient.exists_rep (phi0 x0))
    exact equiv0_symm f (Quotient.exact hq)
  have hrep1 : forall x1, equiv1 f x1 (iota1 (phi1 x1)) := fun x1 => by
    have hq : Quotient.mk s1 (iota1 (phi1 x1)) = Quotient.mk s1 x1 :=
      Classical.choose_spec (Quotient.exists_rep (phi1 x1))
    exact equiv1_symm f (Quotient.exact hq)
  { X0' := X0'
    X1' := X1'
    iota0 := iota0
    iota1 := iota1
    phi0 := phi0
    phi1 := phi1
    h0 := fun x0 => Classical.choose (hrep0 x0)
    h1 := fun x1 => Classical.choose (hrep1 x1)
    h0_spec := fun x0 x1 => Classical.choose_spec (hrep0 x0) x1
    h1_spec := fun x0 x1 => Classical.choose_spec (hrep1 x1) x0
    rep0_distinct := fun a b hne heq => by
      have ha : Quotient.mk s0 (iota0 a) = a := Classical.choose_spec (Quotient.exists_rep a)
      have hb : Quotient.mk s0 (iota0 b) = b := Classical.choose_spec (Quotient.exists_rep b)
      exact hne (ha.symm.trans ((Quotient.sound heq).trans hb))
    rep1_distinct := fun a b hne heq => by
      have ha : Quotient.mk s1 (iota1 a) = a := Classical.choose_spec (Quotient.exists_rep a)
      have hb : Quotient.mk s1 (iota1 b) = b := Classical.choose_spec (Quotient.exists_rep b)
      exact hne (ha.symm.trans ((Quotient.sound heq).trans hb)) }

/-- Appendix A: the restricted function `f'` is strictly non-redundant (via `h0`/`h1` cancel). -/
theorem QuotientRepSystem.restricted_nonRedundant {X0 X1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (Q : QuotientRepSystem f) : NonRedundant Q.restricted := by
  constructor
  . intro a a' hne hex
    cases hex with
    | intro c hc =>
      apply Q.rep0_distinct a a' hne
      refine Exists.intro c ?_
      intro x1
      have h1a := AbGroup.eq_add_of_sub_eq (Q.h1_spec (Q.iota0 a) x1)
      have h1a' := AbGroup.eq_add_of_sub_eq (Q.h1_spec (Q.iota0 a') x1)
      rw [h1a, h1a', AbGroup.add_sub_add_right]
      exact hc (Q.phi1 x1)
  . intro b b' hne hex
    cases hex with
    | intro c hc =>
      apply Q.rep1_distinct b b' hne
      refine Exists.intro c ?_
      intro x0
      have h0b := AbGroup.eq_add_of_sub_eq (Q.h0_spec x0 (Q.iota1 b))
      have h0b' := AbGroup.eq_add_of_sub_eq (Q.h0_spec x0 (Q.iota1 b'))
      rw [h0b, h0b', AbGroup.add_sub_add_right]
      exact hc (Q.phi0 x0)

/-- Appendix A telescoping identity: `f'(phi0 x0, phi1 x1) + (h0 x0 + h1 x1) = f(x0, x1)`. -/
theorem QuotientRepSystem.telescoping {X0 X1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (Q : QuotientRepSystem f) (x0 : X0) (x1 : X1) :
    AbGroup.add (Q.restricted (Q.phi0 x0) (Q.phi1 x1)) (AbGroup.add (Q.h0 x0) (Q.h1 x1)) =
      f x0 x1 := by
  have h0eq := AbGroup.eq_add_of_sub_eq (Q.h0_spec x0 x1)
  have h1eq := AbGroup.eq_add_of_sub_eq (Q.h1_spec (Q.iota0 (Q.phi0 x0)) x1)
  unfold QuotientRepSystem.restricted
  rw [h0eq, h1eq, AbGroup.add_assoc, AbGroup.add_comm (Q.h1 x1) (Q.h0 x0)]

/-- General one-round shared-output protocol without restricting `|Mb| = |Xb|` (Appendix A target). -/
structure OneRoundProtocol
    (X0 X1 M0 M1 R0 R1 G : Type) [AbGroup G] (f : X0 -> X1 -> G) where
  CR : R0 -> R1 -> Prop
  msg0 : X0 -> R0 -> M0
  msg1 : X1 -> R1 -> M1
  eval0 : X0 -> R0 -> M1 -> G
  eval1 : X1 -> R1 -> M0 -> G
  correct : forall x0 x1 r0 r1, CR r0 r1 ->
    AbGroup.add (eval0 x0 r0 (msg1 x1 r1)) (eval1 x1 r1 (msg0 x0 r0)) = f x0 x1
  sec0 : forall x1 x1' r0 m1,
    (exists r1, CR r0 r1 /\ msg1 x1 r1 = m1) ->
    (exists r1', CR r0 r1' /\ msg1 x1' r1' = m1)
  sec1 : forall x0 x0' r1 m0,
    (exists r0, CR r0 r1 /\ msg0 x0 r0 = m0) ->
    (exists r0', CR r0' r1 /\ msg0 x0' r0' = m0)

/-- Appendix A reduction lifting a support-secure one-round protocol from `f'` to `f`. -/
def QuotientRepSystem.liftOneRound {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (Q : QuotientRepSystem f)
    (proto' : OneRoundProtocol Q.X0' Q.X1' M0 M1 R0 R1 G Q.restricted) :
    OneRoundProtocol X0 X1 M0 M1 R0 R1 G f where
  CR := proto'.CR
  msg0 x0 r0 := proto'.msg0 (Q.phi0 x0) r0
  msg1 x1 r1 := proto'.msg1 (Q.phi1 x1) r1
  eval0 x0 r0 m1 := AbGroup.add (proto'.eval0 (Q.phi0 x0) r0 m1) (Q.h0 x0)
  eval1 x1 r1 m0 := AbGroup.add (proto'.eval1 (Q.phi1 x1) r1 m0) (Q.h1 x1)
  correct := by
    intro x0 x1 r0 r1 hcr
    rw [AbGroup.add_add_add_comm, proto'.correct (Q.phi0 x0) (Q.phi1 x1) r0 r1 hcr,
      Q.telescoping x0 x1]
  sec0 := fun x1 x1' r0 m1 h => proto'.sec0 (Q.phi1 x1) (Q.phi1 x1') r0 m1 h
  sec1 := fun x0 x0' r1 m0 h => proto'.sec1 (Q.phi0 x0) (Q.phi0 x0') r1 m0 h

/-- Appendix A distributional security preservation for lifted one-round protocols. -/
theorem QuotientRepSystem.liftOneRound_dist_security
    {X0 X1 M0 M1 R0 R1 G P : Type} [AbGroup G] [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1]
    {f : X0 -> X1 -> G} (Q : QuotientRepSystem f)
    (gen : FinitePMF (Prod R0 R1) P)
    (msg0' : Q.X0' -> R0 -> M0) (msg1' : Q.X1' -> R1 -> M1)
    (hsec0 : forall a b v,
      gen.pushforwardWeight (fun p => (p.1, msg1' a p.2)) v =
      gen.pushforwardWeight (fun p => (p.1, msg1' b p.2)) v)
    (hsec1 : forall a b v,
      gen.pushforwardWeight (fun p => (p.2, msg0' a p.1)) v =
      gen.pushforwardWeight (fun p => (p.2, msg0' b p.1)) v) :
    (forall x1 x1' v,
      gen.pushforwardWeight (fun p => (p.1, msg1' (Q.phi1 x1) p.2)) v =
      gen.pushforwardWeight (fun p => (p.1, msg1' (Q.phi1 x1') p.2)) v) /\
    (forall x0 x0' v,
      gen.pushforwardWeight (fun p => (p.2, msg0' (Q.phi0 x0) p.1)) v =
      gen.pushforwardWeight (fun p => (p.2, msg0' (Q.phi0 x0') p.1)) v) :=
  And.intro (fun x1 x1' v => hsec0 (Q.phi1 x1) (Q.phi1 x1') v)
            (fun x0 x0' v => hsec1 (Q.phi0 x0) (Q.phi0 x0') v)

/-- General `T`-round shared-output protocol without restricting `|Mb| = |Xb|` (Appendix A target). -/
structure MultiRoundProtocol
    (X0 X1 R0 R1 G : Type) [AbGroup G] (f : X0 -> X1 -> G) where
  T : Nat
  RoundMsg : Fin T -> Type
  CR : R0 -> R1 -> Prop
  step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t
  step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t
  eval0 : X0 -> R0 -> Transcript RoundMsg -> G
  eval1 : X1 -> R1 -> Transcript RoundMsg -> G
  correct : forall x0 x1 r0 r1, CR r0 r1 ->
    let tr := runTranscript step0 step1 x0 r0 x1 r1
    AbGroup.add (eval0 x0 r0 tr) (eval1 x1 r1 tr) = f x0 x1
  sec0 : forall x0 x1 x1' r0 tr,
    (exists r1, CR r0 r1 /\ runTranscript step0 step1 x0 r0 x1 r1 = tr) ->
    (exists r1', CR r0 r1' /\ runTranscript step0 step1 x0 r0 x1' r1' = tr)
  sec1 : forall x0 x0' x1 r1 tr,
    (exists r0, CR r0 r1 /\ runTranscript step0 step1 x0 r0 x1 r1 = tr) ->
    (exists r0', CR r0' r1 /\ runTranscript step0 step1 x0' r0' x1 r1 = tr)

/-- Pre-composing `step0`/`step1` with `(phi0, phi1)` commutes with `runRound`. -/
theorem runRound_precomp {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 X0' X1' R0 R1 : Type}
    (phi0 : X0 -> X0') (phi1 : X1 -> X1')
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0' -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1' -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) (k : Nat) (hk : k < T) :
    runRound (fun t h x r p => step0 t h (phi0 x) r p)
             (fun t h x r p => step1 t h (phi1 x) r p) x0 r0 x1 r1 k hk =
    runRound step0 step1 (phi0 x0) r0 (phi1 x1) r1 k hk := by
  unfold runRound
  have hpref :
      (fun (s : Fin T) (hs : s.val < k) =>
        runRound (fun t h x r p => step0 t h (phi0 x) r p)
                 (fun t h x r p => step1 t h (phi1 x) r p)
                 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)) =
      (fun (s : Fin T) (hs : s.val < k) =>
        runRound step0 step1 (phi0 x0) r0 (phi1 x1) r1 s.val (Nat.lt_trans hs hk)) := by
    funext s hs
    exact runRound_precomp phi0 phi1 step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)
  split
  . rw [hpref]
  . rw [hpref]
termination_by k

/-- Appendix A reduction lifting a `T`-round protocol from `f'` to `f` without overhead. -/
def QuotientRepSystem.liftMultiRound {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (Q : QuotientRepSystem f)
    (proto' : MultiRoundProtocol Q.X0' Q.X1' R0 R1 G Q.restricted) :
    MultiRoundProtocol X0 X1 R0 R1 G f where
  T := proto'.T
  RoundMsg := proto'.RoundMsg
  CR := proto'.CR
  step0 t h x0 r0 pref := proto'.step0 t h (Q.phi0 x0) r0 pref
  step1 t h x1 r1 pref := proto'.step1 t h (Q.phi1 x1) r1 pref
  eval0 x0 r0 tr := AbGroup.add (proto'.eval0 (Q.phi0 x0) r0 tr) (Q.h0 x0)
  eval1 x1 r1 tr := AbGroup.add (proto'.eval1 (Q.phi1 x1) r1 tr) (Q.h1 x1)
  correct := by
    intro x0 x1 r0 r1 hcr
    have htr :
        runTranscript (fun t h x r p => proto'.step0 t h (Q.phi0 x) r p)
                      (fun t h x r p => proto'.step1 t h (Q.phi1 x) r p) x0 r0 x1 r1 =
        runTranscript proto'.step0 proto'.step1 (Q.phi0 x0) r0 (Q.phi1 x1) r1 :=
      funext fun t =>
        runRound_precomp Q.phi0 Q.phi1 proto'.step0 proto'.step1 x0 r0 x1 r1 t.val t.isLt
    dsimp only
    rw [htr, AbGroup.add_add_add_comm, proto'.correct (Q.phi0 x0) (Q.phi1 x1) r0 r1 hcr,
      Q.telescoping x0 x1]
  sec0 := by
    intro x0 x1 x1' r0 tr h
    cases h with
    | intro r1 hr1 =>
      have htr' : runTranscript proto'.step0 proto'.step1 (Q.phi0 x0) r0 (Q.phi1 x1) r1 = tr := by
        rw [<- hr1.2]
        exact (funext fun t =>
          runRound_precomp Q.phi0 Q.phi1 proto'.step0 proto'.step1 x0 r0 x1 r1 t.val t.isLt).symm
      cases proto'.sec0 (Q.phi0 x0) (Q.phi1 x1) (Q.phi1 x1') r0 tr
          (Exists.intro r1 (And.intro hr1.1 htr')) with
      | intro r1' hr1' =>
        refine Exists.intro r1' (And.intro hr1'.1 ?_)
        rw [<- hr1'.2]
        exact funext fun t =>
          runRound_precomp Q.phi0 Q.phi1 proto'.step0 proto'.step1 x0 r0 x1' r1' t.val t.isLt
  sec1 := by
    intro x0 x0' x1 r1 tr h
    cases h with
    | intro r0 hr0 =>
      have htr' : runTranscript proto'.step0 proto'.step1 (Q.phi0 x0) r0 (Q.phi1 x1) r1 = tr := by
        rw [<- hr0.2]
        exact (funext fun t =>
          runRound_precomp Q.phi0 Q.phi1 proto'.step0 proto'.step1 x0 r0 x1 r1 t.val t.isLt).symm
      cases proto'.sec1 (Q.phi0 x0) (Q.phi0 x0') (Q.phi1 x1) r1 tr
          (Exists.intro r0 (And.intro hr0.1 htr')) with
      | intro r0' hr0' =>
        refine Exists.intro r0' (And.intro hr0'.1 ?_)
        rw [<- hr0'.2]
        exact funext fun t =>
          runRound_precomp Q.phi0 Q.phi1 proto'.step0 proto'.step1 x0' r0' x1 r1 t.val t.isLt

end PNP.HiwatashiN23ProtocolCore
