/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hughes06CographAndKotzigCore

/-!
# Finite-Field Matrix Rank, Observation 2.1, and Sprawling Graphs (Ding & Kotlov 2006)

Pure Core Lean 4 formalization of the algebraic and structural foundations of Guoli Ding and
Andrei Kotlov, *"On minimal rank over finite fields"* (*Electronic Journal of Linear Algebra*,
Vol. 15, pp. 210-214, July 2006, `doi:10.13001/1081-3810.1231`), anchored on
`PNP.Hughes06CographAndKotzigCore`.

## Main Components

1. **Constructive Field & Finite-Field Arithmetic (`Section 1`):**
   - `FieldOps` and `FinField` structures with choice-free algebraic identities, constructive
     prime fields `GFp p` via pure-`Nat` extended Bezout modular inverses, and an explicit
     four-element extension field `GF4`.
2. **Constructive Echelon Basis, Steinitz Exchange, and Matrix Rank (`Section 2`):**
   - `Mat`, `matRank`, `colBasis`, `extendBasis_exists`, `steinitz_le`, and submatrix rank
     monotonicity `matRank_submatrix_le`.
3. **Graph Representation, Observation 2.1, and Sprawling Graphs (`Section 3`):**
   - `Represents`, `RepresentsIso`, `MatClass`, `EntryBound`, `nodup_forall2_length_le_prod`,
     `obs2_1_distinct_rows_le`, `obs2_1_distinct_rows_le_alphabet`, `IsSprawling`,
     `cor2_2_gk_sprawling`, and `cor2_2_k_critical_sprawling`.
4. **Sprawling Well-Quasi-Order and Finite Forbidden Subgraph Theorem (`Section 4`):**
   - `lem2_3_sprawling_ascending`, `cor2_4_k_critical_order_bounded`,
     `thm2_5_forbidden_subgraphs`, and `thm2_5_finite_field`.
-/

set_option autoImplicit false

namespace PNP.DingK06

open PNP.Hughes06

/-! ## Section 1: Constructive Fields, Prime Fields `GF(p)`, and `GF(4)` -/

/-- Constructive field operations and axioms on a type `F` with decidable equality. -/
structure FieldOps (F : Type) where
  decEq : DecidableEq F
  zero : F
  one : F
  add : F -> F -> F
  neg : F -> F
  mul : F -> F -> F
  inv : F -> F
  zero_ne_one : Ne zero one
  add_assoc : forall a b c, add (add a b) c = add a (add b c)
  add_comm : forall a b, add a b = add b a
  zero_add : forall a, add zero a = a
  add_neg : forall a, add a (neg a) = zero
  mul_assoc : forall a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : forall a b, mul a b = mul b a
  one_mul : forall a, mul one a = a
  mul_inv : forall a, Ne a zero -> mul a (inv a) = one
  left_distrib : forall a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace FieldOps

/-- Field subtraction `a - b := a + (-b)`. -/
def sub {F : Type} (K : FieldOps F) (a b : F) : F := K.add a (K.neg b)

/-- Field division `a / b := a * b^-1`. -/
def div {F : Type} (K : FieldOps F) (a b : F) : F := K.mul a (K.inv b)

/-- Right additive identity `a + 0 = a`. -/
theorem add_zero {F : Type} (K : FieldOps F) (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

/-- Left additive inverse `(-a) + a = 0`. -/
theorem neg_add {F : Type} (K : FieldOps F) (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

/-- Right multiplicative identity `a * 1 = a`. -/
theorem mul_one {F : Type} (K : FieldOps F) (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

/-- Left multiplicative inverse `a^-1 * a = 1` for nonzero `a`. -/
theorem inv_mul {F : Type} (K : FieldOps F) {a : F} (ha : Ne a K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

/-- Right distributivity `(a + b) * c = a * c + b * c`. -/
theorem right_distrib {F : Type} (K : FieldOps F) (a b c : F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

/-- Left cancellation for addition. -/
theorem add_left_cancel {F : Type} (K : FieldOps F) {a b c : F} (h : K.add a b = K.add a c) :
    b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [<- K.add_assoc, <- K.add_assoc, K.neg_add, K.zero_add, K.zero_add] at h1
  exact h1

/-- Left multiplication by zero yields zero. -/
theorem zero_mul {F : Type} (K : FieldOps F) (a : F) : K.mul K.zero a = K.zero := by
  have h : K.add (K.mul K.zero a) (K.mul K.zero a) = K.add (K.mul K.zero a) K.zero := by
    rw [<- K.right_distrib, K.zero_add, K.add_zero]
  exact K.add_left_cancel h

/-- Right multiplication by zero yields zero. -/
theorem mul_zero {F : Type} (K : FieldOps F) (a : F) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm, K.zero_mul]

/-- Negation distributes on the left of multiplication: `(-a) * b = -(a * b)`. -/
theorem neg_mul {F : Type} (K : FieldOps F) (a b : F) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h1 : K.add (K.mul a b) (K.mul (K.neg a) b) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [<- K.right_distrib, K.add_neg, K.zero_mul, K.add_neg]
  exact K.add_left_cancel h1

/-- Negation distributes on the right of multiplication: `a * (-b) = -(a * b)`. -/
theorem mul_neg {F : Type} (K : FieldOps F) (a b : F) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.neg_mul, K.mul_comm]

/-- Double negation `(-(-a)) = a`. -/
theorem neg_neg {F : Type} (K : FieldOps F) (a : F) : K.neg (K.neg a) = a := by
  have h1 : K.add (K.neg a) (K.neg (K.neg a)) = K.add (K.neg a) a := by
    rw [K.add_neg, K.neg_add]
  exact K.add_left_cancel h1

/-- Negation of zero is zero. -/
theorem neg_zero {F : Type} (K : FieldOps F) : K.neg K.zero = K.zero := by
  have h1 : K.add K.zero (K.neg K.zero) = K.add K.zero K.zero := by
    rw [K.add_neg, K.zero_add]
  exact K.add_left_cancel h1

/-- `a - a = 0`. -/
theorem sub_self {F : Type} (K : FieldOps F) (a : F) : K.sub a a = K.zero :=
  K.add_neg a

/-- `a - 0 = a`. -/
theorem sub_zero {F : Type} (K : FieldOps F) (a : F) : K.sub a K.zero = a := by
  dsimp only [sub]; rw [K.neg_zero, K.add_zero]

/-- `a + (b - a) = b`. -/
theorem add_sub_cancel' {F : Type} (K : FieldOps F) (a b : F) : K.add a (K.sub b a) = b := by
  dsimp only [sub]
  rw [K.add_comm b (K.neg a), <- K.add_assoc, K.add_neg, K.zero_add]

/-- `(a - b) + b = a`. -/
theorem sub_add_cancel {F : Type} (K : FieldOps F) (a b : F) : K.add (K.sub a b) b = a := by
  dsimp only [sub]
  rw [K.add_assoc, K.neg_add, K.add_zero]

/-- `a - b = 0` iff `a = b`. -/
theorem sub_eq_zero_iff {F : Type} (K : FieldOps F) (a b : F) : K.sub a b = K.zero <-> a = b := by
  constructor
  . intro h
    have h1 := congrArg (fun x => K.add x b) h
    rw [K.sub_add_cancel, K.zero_add] at h1
    exact h1
  . intro h; subst h; exact K.sub_self a

/-- Nonzero product property in a field: `a /= 0 -> b /= 0 -> a * b /= 0`. -/
theorem mul_ne_zero {F : Type} (K : FieldOps F) {a b : F} (ha : Ne a K.zero) (hb : Ne b K.zero) :
    Ne (K.mul a b) K.zero := by
  intro hab
  have h1 := congrArg (fun x => K.mul (K.inv b) (K.mul (K.inv a) x)) hab
  rw [K.mul_zero, K.mul_zero, <- K.mul_assoc (K.inv a) a b, K.inv_mul ha, K.one_mul, K.inv_mul hb] at h1
  exact K.zero_ne_one h1.symm

/-- Zero-product property in a field: `a * b = 0 <-> a = 0 \/ b = 0`. -/
theorem mul_eq_zero_iff {F : Type} (K : FieldOps F) (a b : F) :
    K.mul a b = K.zero <-> a = K.zero \/ b = K.zero := by
  constructor
  . intro hab
    by_cases ha : a = K.zero
    . exact Or.inl ha
    . by_cases hb : b = K.zero
      . exact Or.inr hb
      . exact False.elim (K.mul_ne_zero ha hb hab)
  . intro h
    rcases h with rfl | rfl
    . exact K.zero_mul b
    . exact K.mul_zero a

/-- Right division cancellation: `b /= 0 -> (a / b) * b = a`. -/
theorem div_mul_cancel {F : Type} (K : FieldOps F) (a : F) {b : F} (hb : Ne b K.zero) :
    K.mul (K.div a b) b = a := by
  dsimp only [div]
  rw [K.mul_assoc, K.inv_mul hb, K.mul_one]

/-- Left division cancellation: `b /= 0 -> b * (a / b) = a`. -/
theorem mul_div_cancel {F : Type} (K : FieldOps F) (a : F) {b : F} (hb : Ne b K.zero) :
    K.mul b (K.div a b) = a := by
  rw [K.mul_comm, K.div_mul_cancel a hb]

/-- `a - (b + c) = (a - b) - c`. -/
theorem sub_add {F : Type} (K : FieldOps F) (a b c : F) :
    K.sub a (K.add b c) = K.sub (K.sub a b) c := by
  have h1 : K.add (K.sub a (K.add b c)) (K.add b c) =
      K.add (K.sub (K.sub a b) c) (K.add b c) := by
    rw [K.sub_add_cancel]
    have h2 : K.add (K.sub (K.sub a b) c) (K.add b c) =
        K.add (K.add (K.sub (K.sub a b) c) c) b := by
      rw [K.add_comm b c, <- K.add_assoc]
    rw [h2, K.sub_add_cancel, K.sub_add_cancel]
  rw [K.add_comm (K.sub a (K.add b c)), K.add_comm (K.sub (K.sub a b) c)] at h1
  exact K.add_left_cancel h1

/-- `-(a + b) = -a + -b`. -/
theorem neg_add_eq {F : Type} (K : FieldOps F) (a b : F) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h := K.sub_add K.zero a b
  dsimp only [sub] at h
  rw [K.zero_add, K.zero_add] at h
  exact h

/-- `a * (b - c) = a * b - a * c`. -/
theorem mul_sub {F : Type} (K : FieldOps F) (a b c : F) :
    K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  dsimp only [sub]
  rw [K.left_distrib, K.mul_neg]

/-- `(a - b) * c = a * c - b * c`. -/
theorem sub_mul {F : Type} (K : FieldOps F) (a b c : F) :
    K.mul (K.sub a b) c = K.sub (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_sub, K.mul_comm c a, K.mul_comm c b]

end FieldOps

/-- A finite field on `F` equipped with a duplicate-free list `elems` of all elements. -/
structure FinField (F : Type) extends FieldOps F where
  elems : List F
  elems_nodup : elems.Nodup
  mem_elems : forall x : F, Membership.mem (elems) (x)

/-- Elementary prime predicate on `Nat`: `2 <= p` and no divisor `d` with `2 <= d < p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, 2 <= d -> d < p -> Ne (p % d) 0

-- Extended Euclidean algorithm returning `(g, x, y)` with `g = a * x + b * y`.
private def egcd (a b : Nat) : Prod Nat (Prod Int Int) :=
  match b with
  | 0 => (a, 1, 0)
  | b' + 1 =>
      let b1 := b' + 1
      let res := egcd b1 (a % b1)
      (res.1, res.2.2, res.2.1 - ((a / b1 : Nat) : Int) * res.2.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b')

private theorem egcd_spec :
    forall (a b : Nat), 0 < a \/ 0 < b ->
      let res := egcd a b
      0 < res.1 /\ a % res.1 = 0 /\ b % res.1 = 0 /\
        (a : Int) * res.2.1 + (b : Int) * res.2.2 = (res.1 : Int) := by
  intro a b hpos
  fun_induction egcd a b with
  | case1 a =>
      rcases hpos with ha | hb
      . simp [ha, Nat.mod_self]
      . exact False.elim (Nat.lt_irrefl 0 hb)
  | case2 a b' b1 res ih =>
      have hb_pos : 0 < b1 := Nat.succ_pos b'
      let (And.intro hg_pos (And.intro hbg (And.intro hmodg hbez))) := ih (Or.inl hb_pos)
      refine And.intro hg_pos (And.intro ?_ (And.intro hbg ?_))
      . have hdiv : a = (a / b1) * b1 + a % b1 := (Nat.div_add_mod' a b1).symm
        rw [hdiv]
        have hmul : ((a / b1) * b1) % res.1 = 0 := by
          rw [Nat.mul_mod, hbg, Nat.mul_zero, Nat.zero_mod]
        rw [Nat.add_mod, hmul, hmodg, Nat.zero_add, Nat.zero_mod]
      . have ha_int : (a : Int) = ((a / b1 : Nat) : Int) * ((b1 : Int) : Int) + ((a % b1 : Nat) : Int) := by
          have hdiv : a = (a / b1) * b1 + a % b1 := (Nat.div_add_mod' a b1).symm
          have hc := congrArg (fun n : Nat => (n : Int)) hdiv
          simpa [Int.natCast_add, Int.natCast_mul] using hc
        dsimp only
        have hlin : (a : Int) * res.2.2 + (b1 : Int) * (res.2.1 - ((a / b1 : Nat) : Int) * res.2.2) =
            (b1 : Int) * res.2.1 + ((a % b1 : Nat) : Int) * res.2.2 := by
          rw [ha_int, Int.add_mul, Int.mul_sub]
          have h1 : ((a / b1 : Nat) : Int) * (b1 : Int) * res.2.2 =
              (b1 : Int) * (((a / b1 : Nat) : Int) * res.2.2) := by
            rw [Int.mul_comm ((a / b1 : Nat) : Int) (b1 : Int), Int.mul_assoc]
          rw [h1]
          omega
        exact hlin.trans hbez

/-- Constructive modular inverse on `Fin p` using `egcd`. -/
def gfpInv (p : Nat) (a : Fin p) : Fin p :=
  if hp : p = 0 then a
  else
    let x := (egcd a.val p).2.1
    let m : Int := (p : Int)
    Fin.mk (((x % m + m) % m).toNat) (by
      have hm_pos : 0 < m := by omega
      have h1 : 0 <= (x % m + m) % m := Int.emod_nonneg _ (Int.ne_of_gt hm_pos)
      have h2 : (x % m + m) % m < m := Int.emod_lt_of_pos _ hm_pos
      omega)

private theorem gfpInv_spec {p : Nat} (hp : IsPrimeNat p) {a : Fin p} (ha : Ne a.val 0) :
    (a.val * (gfpInv p a).val) % p = 1 := by
  have hp0 : Ne p 0 := by have := hp.1; omega
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha
  let (And.intro hg_pos (And.intro hga (And.intro hgp hbez))) := egcd_spec a.val p (Or.inl ha_pos)
  let g := (egcd a.val p).1
  have hg_le_a : g <= a.val := Nat.le_of_dvd ha_pos (Nat.dvd_of_mod_eq_zero hga)
  have hg_lt_p : g < p := Nat.lt_of_le_of_lt hg_le_a a.isLt
  have hg_eq_1 : g = 1 := by
    by_cases hg2 : 2 <= g
    . exact False.elim (hp.2 g hg2 hg_lt_p hgp)
    . have : 0 < g := hg_pos; omega
  have hbez1 : (a.val : Int) * (egcd a.val p).2.1 + (p : Int) * (egcd a.val p).2.2 = 1 := by
    have hg1 : (g : Int) = 1 := by rw [hg_eq_1]; rfl
    exact hbez.trans hg1
  have hm_pos : (0 : Int) < (p : Int) := by omega
  have hinv_eq : ((gfpInv p a).val : Int) = ((egcd a.val p).2.1 % (p : Int) + (p : Int)) % (p : Int) := by
    dsimp only [gfpInv]
    simp only [eq_false hp0, dite_false]
    have hnn : 0 <= ((egcd a.val p).2.1 % (p : Int) + (p : Int)) % (p : Int) :=
      Int.emod_nonneg _ (Int.ne_of_gt hm_pos)
    exact Int.toNat_of_nonneg hnn
  have hmod : ((a.val : Int) * ((gfpInv p a).val : Int)) % (p : Int) = 1 % (p : Int) := by
    have haddp : ((egcd a.val p).2.1 % (p : Int) + (p : Int)) % (p : Int) = (egcd a.val p).2.1 % (p : Int) := by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, Int.emod_emod]
    rw [hinv_eq, haddp, Int.mul_emod, Int.emod_emod, <- Int.mul_emod]
    have hsub : (a.val : Int) * (egcd a.val p).2.1 = 1 - (p : Int) * (egcd a.val p).2.2 := by
      have h := congrArg (fun z : Int => z - (p : Int) * (egcd a.val p).2.2) hbez1
      simpa [Int.add_sub_cancel] using h
    rw [hsub, Int.sub_eq_add_neg, <- Int.mul_neg, Int.add_mul_emod_self_left]
  have h1_lt : 1 < p := by have := hp.1; omega
  have h1_mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1_mod] at hmod
  apply Int.ofNat.inj
  change (((a.val * (gfpInv p a).val) % p : Nat) : Int) = 1
  rw [Int.natCast_emod, Int.natCast_mul]
  exact hmod

/-- Constructive finite prime field `GF(p)` on `Fin p` for any prime `p`. -/
def GFp (p : Nat) (hp : IsPrimeNat p) : FinField (Fin p) where
  decEq := inferInstance
  zero := (Fin.mk (0) (by have := hp.1; omega))
  one := (Fin.mk (1) (by have := hp.1; omega))
  add a b := (Fin.mk ((a.val + b.val) % p) (Nat.mod_lt _ (by have := hp.1; omega)))
  neg a := (Fin.mk ((p - a.val) % p) (Nat.mod_lt _ (by have := hp.1; omega)))
  mul a b := (Fin.mk ((a.val * b.val) % p) (Nat.mod_lt _ (by have := hp.1; omega)))
  inv a := gfpInv p a
  zero_ne_one := by
    intro h
    have hv := congrArg Fin.val h
    cases hv
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod_mod]
    have hle : a.val <= p := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_cancel' hle, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_inv a ha := by
    apply Fin.ext; dsimp only
    have ha_val : Ne a.val 0 := fun hz => ha (Fin.ext hz)
    exact gfpInv_spec hp ha_val
  left_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  elems := List.finRange p
  elems_nodup := List.nodup_finRange p
  mem_elems x := List.mem_finRange x

/-- Explicit prime field witness `GF(2)` (`F_2`). -/
def gf2 : FinField (Fin 2) :=
  GFp 2 (And.intro (Nat.le_refl 2) (fun d hd1 hd2 => by omega))

/-- Explicit prime field witness `GF(3)` (`F_3`). -/
def gf3 : FinField (Fin 3) :=
  GFp 3 (And.intro (by omega) (fun d hd1 hd2 => by
    have : d = 2 := by omega
    subst this; decide))

/-- Explicit prime-power finite field `GF(4) = F_2[x] / (x^2 + x + 1)` on `Fin 4`.
Elements `0, 1, 2, 3` encode `0, 1, x, x + 1`. -/
def GF4 : FinField (Fin 4) where
  decEq := inferInstance
  zero := 0
  one := 1
  add a b := (Fin.mk ((a.val ^^^ b.val) % 4) (Nat.mod_lt _ (by omega)))
  neg a := a
  mul a b :=
    match a.val, b.val with
    | 0, _ => 0
    | _, 0 => 0
    | 1, y => (Fin.mk (y % 4) (by omega))
    | x, 1 => (Fin.mk (x % 4) (by omega))
    | 2, 2 => 3
    | 2, 3 => 1
    | 3, 2 => 1
    | 3, 3 => 2
    | _, _ => 0
  inv a :=
    match a.val with
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | _ => 0
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_inv := by decide
  left_distrib := by decide
  elems := List.finRange 4
  elems_nodup := List.nodup_finRange 4
  mem_elems x := List.mem_finRange x


/-! ## Section 2: Matrices, Linear Span, Steinitz Exchange, and Echelon Matrix Rank -/

/-- An `m x n` matrix over `F`, represented as a function `Fin m -> Fin n -> F`. -/
abbrev Mat (F : Type) (m n : Nat) := Fin m -> Fin n -> F

/-- Matrix transpose `M^T : Mat F n m`. -/
def matTranspose {F : Type} {m n : Nat} (M : Mat F m n) : Mat F n m :=
  fun j i => M i j

/-- Symmetry predicate for square matrices: `M i j = M j i`. -/
def IsSymmetric {F : Type} {n : Nat} (M : Mat F n n) : Prop :=
  forall i j : Fin n, M i j = M j i

/-- Submatrix extracted along row map `rm` and column map `cm`. -/
def submatrix {F : Type} {m n m' n' : Nat} (M : Mat F m n)
    (rm : Fin m' -> Fin m) (cm : Fin n' -> Fin n) : Mat F m' n' :=
  fun i j => M (rm i) (cm j)

/-- Sum of `f x` over a list `l` in field `K`, folding from the right. -/
def sumList {F : Type} (K : FieldOps F) {alpha_T : Type} (l : List alpha_T) (f : alpha_T -> F) : F :=
  l.foldr (fun x acc => K.add (f x) acc) K.zero

/-- `sumList` over `[]` is `0`. -/
@[simp] theorem sumList_nil {F : Type} (K : FieldOps F) {alpha_T : Type} (f : alpha_T -> F) :
    sumList K [] f = K.zero := rfl

/-- `sumList` over `x :: xs` equals `f x + sumList K xs f`. -/
@[simp] theorem sumList_cons {F : Type} (K : FieldOps F) {alpha_T : Type} (x : alpha_T) (xs : List alpha_T)
    (f : alpha_T -> F) : sumList K (x :: xs) f = K.add (f x) (sumList K xs f) := rfl

/-- `sumList` distributes over `List.append`. -/
theorem sumList_append {F : Type} (K : FieldOps F) {alpha_T : Type} (l1 l2 : List alpha_T) (f : alpha_T -> F) :
    sumList K (l1 ++ l2) f = K.add (sumList K l1 f) (sumList K l2 f) := by
  induction l1 with
  | nil => simp [K.zero_add]
  | cons x xs ih => simp [ih, K.add_assoc]

/-- Left scaling distributes over `sumList`. -/
theorem sumList_mul_left {F : Type} (K : FieldOps F) {alpha_T : Type} (c : F) (l : List alpha_T)
    (f : alpha_T -> F) : K.mul c (sumList K l f) = sumList K l (fun x => K.mul c (f x)) := by
  induction l with
  | nil => simp [K.mul_zero]
  | cons x xs ih => simp [K.left_distrib, ih]

/-- `sumList` vanishes if every term vanishes. -/
theorem sumList_eq_zero {F : Type} (K : FieldOps F) {alpha_T : Type} (l : List alpha_T) (f : alpha_T -> F)
    (hf : forall x, Membership.mem l x -> f x = K.zero) : sumList K l f = K.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumList_cons, hf x List.mem_cons_self, K.zero_add]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- Sum over `Fin n`. -/
def sumFin {F : Type} (K : FieldOps F) (n : Nat) (f : Fin n -> F) : F :=
  sumList K (List.finRange n) f

/-- Zero vector in `Fin m -> F`. -/
def vecZero {F : Type} (K : FieldOps F) (m : Nat) : Fin m -> F := fun _ => K.zero

/-- Pointwise vector addition in `Fin m -> F`. -/
def vecAdd {F : Type} (K : FieldOps F) {m : Nat} (u v : Fin m -> F) : Fin m -> F :=
  fun i => K.add (u i) (v i)

/-- Pointwise vector subtraction in `Fin m -> F`. -/
def vecSub {F : Type} (K : FieldOps F) {m : Nat} (u v : Fin m -> F) : Fin m -> F :=
  fun i => K.sub (u i) (v i)

/-- Scalar multiplication of a vector in `Fin m -> F`. -/
def vecScale {F : Type} (K : FieldOps F) {m : Nat} (a : F) (u : Fin m -> F) : Fin m -> F :=
  fun i => K.mul a (u i)

/-- Linear span membership: `InSpan K vs w` holds iff `w` is an `F`-linear combination of `vs`. -/
inductive InSpan {F : Type} (K : FieldOps F) {m : Nat} :
    List (Fin m -> F) -> (Fin m -> F) -> Prop where
  | nil : InSpan K [] (vecZero K m)
  | cons (v : Fin m -> F) (vs : List (Fin m -> F)) (a : F) (r : Fin m -> F) :
      InSpan K vs r -> InSpan K (v :: vs) (vecAdd K (vecScale K a v) r)

/-- Zero vector lies in the span of any vector list `vs`. -/
theorem inSpan_zero {F : Type} (K : FieldOps F) {m : Nat} :
    forall vs : List (Fin m -> F), InSpan K vs (vecZero K m)
  | [] => InSpan.nil
  | v :: vs => by
      have h : vecAdd K (vecScale K K.zero v) (vecZero K m) = vecZero K m := by
        funext i; dsimp only [vecAdd, vecScale, vecZero]; rw [K.zero_mul, K.zero_add]
      rw [<- h]
      exact InSpan.cons v vs K.zero (vecZero K m) (inSpan_zero K vs)

/-- `InSpan` is closed under scaling. -/
theorem inSpan_scale {F : Type} (K : FieldOps F) {m : Nat} (c : F) :
    forall {vs : List (Fin m -> F)} {w : Fin m -> F}, InSpan K vs w -> InSpan K vs (vecScale K c w)
  | _, _, .nil => by
      have h : vecScale K c (vecZero K m) = vecZero K m := by
        funext i; dsimp only [vecScale, vecZero]; exact K.mul_zero c
      rw [h]; exact InSpan.nil
  | _, _, .cons v vs a r hr => by
      have h : vecScale K c (vecAdd K (vecScale K a v) r) =
          vecAdd K (vecScale K (K.mul c a) v) (vecScale K c r) := by
        funext i; dsimp only [vecAdd, vecScale]; rw [K.left_distrib, K.mul_assoc]
      rw [h]
      exact InSpan.cons v vs (K.mul c a) (vecScale K c r) (inSpan_scale K c hr)

/-- `InSpan` is closed under vector addition. -/
theorem inSpan_add {F : Type} (K : FieldOps F) {m : Nat} :
    forall {vs : List (Fin m -> F)} {w1 w2 : Fin m -> F},
      InSpan K vs w1 -> InSpan K vs w2 -> InSpan K vs (vecAdd K w1 w2)
  | _, _, _, .nil, .nil => by
      have h : vecAdd K (vecZero K m) (vecZero K m) = vecZero K m := by
        funext i; dsimp only [vecAdd, vecZero]; exact K.zero_add K.zero
      rw [h]; exact InSpan.nil
  | _, _, _, .cons v vs a1 r1 hr1, .cons _ _ a2 r2 hr2 => by
      have h : vecAdd K (vecAdd K (vecScale K a1 v) r1) (vecAdd K (vecScale K a2 v) r2) =
          vecAdd K (vecScale K (K.add a1 a2) v) (vecAdd K r1 r2) := by
        funext i; dsimp only [vecAdd, vecScale]
        rw [K.right_distrib, K.add_assoc, <- K.add_assoc (r1 i), K.add_comm (r1 i),
          K.add_assoc, K.add_assoc]
      rw [h]
      exact InSpan.cons v vs (K.add a1 a2) (vecAdd K r1 r2) (inSpan_add K hr1 hr2)

/-- `InSpan` is closed under vector subtraction. -/
theorem inSpan_sub {F : Type} (K : FieldOps F) {m : Nat} {vs : List (Fin m -> F)}
    {w1 w2 : Fin m -> F} (h1 : InSpan K vs w1) (h2 : InSpan K vs w2) :
    InSpan K vs (vecSub K w1 w2) := by
  have h : vecSub K w1 w2 = vecAdd K w1 (vecScale K (K.neg K.one) w2) := by
    funext i; dsimp only [vecSub, vecAdd, vecScale, FieldOps.sub]
    rw [K.neg_mul, K.one_mul]
  rw [h]
  exact inSpan_add K h1 (inSpan_scale K (K.neg K.one) h2)

/-- Computable decidable equality for vectors `Fin m -> F` over `FieldOps F`. -/
def decEqVec {F : Type} (K : FieldOps F) {m : Nat} : DecidableEq (Fin m -> F) := fun u v =>
  letI := K.decEq
  if h : (List.finRange m).all (fun i => u i == v i) then
    isTrue (funext fun i => by
      have hi := List.all_eq_true.mp h i (List.mem_finRange i)
      exact beq_iff_eq.mp hi)
  else
    isFalse (fun heq => by
      apply h
      exact List.all_eq_true.mpr (fun i _ => beq_iff_eq.mpr (congrFun heq i)))

/-- Characterization of `InSpan K (v :: vs) w`. -/
theorem inSpan_cons_iff {F : Type} (K : FieldOps F) {m : Nat}
    (v : Fin m -> F) (vs : List (Fin m -> F)) (w : Fin m -> F) :
    InSpan K (v :: vs) w <-> exists a : F, exists r : Fin m -> F,
      InSpan K vs r /\ w = vecAdd K (vecScale K a v) r := by
  constructor
  . intro h
    cases h with
    | cons _ _ a r hr => exact Exists.intro a (Exists.intro r (And.intro hr rfl))
  . intro (Exists.intro a (Exists.intro r (And.intro hr hEq))) ; subst hEq
    exact InSpan.cons v vs a r hr

/-- Every vector listed in `vs` belongs to `InSpan K vs`. -/
theorem inSpan_of_mem {F : Type} (K : FieldOps F) {m : Nat} :
    forall {vs : List (Fin m -> F)} {v : Fin m -> F}, Membership.mem vs v -> InSpan K vs v
  | [], _, h => False.elim (List.not_mem_nil h)
  | u :: us, v, h => by
      rcases List.mem_cons.mp h with rfl | h'
      . have heq : vecAdd K (vecScale K K.one v) (vecZero K m) = v := by
          funext i; dsimp only [vecAdd, vecScale, vecZero]; rw [K.one_mul, K.add_zero]
        exact @Eq.ndrec (Fin m -> F) _ (fun x => InSpan K (v :: us) x)
          (InSpan.cons v us K.one (vecZero K m) (inSpan_zero K us)) v heq
      . have heq : vecAdd K (vecScale K K.zero u) v = v := by
          funext i; dsimp only [vecAdd, vecScale]; rw [K.zero_mul, K.zero_add]
        exact @Eq.ndrec (Fin m -> F) _ (fun x => InSpan K (u :: us) x)
          (InSpan.cons u us K.zero v (inSpan_of_mem K h')) v heq

/-- Monotonicity of `InSpan` under list inclusion `vs <= ws`. -/
theorem inSpan_mono {F : Type} (K : FieldOps F) {m : Nat} {vs ws : List (Fin m -> F)}
    (hsub : forall v, Membership.mem vs v -> Membership.mem ws v) :
    forall {w : Fin m -> F}, InSpan K vs w -> InSpan K ws w
  | _, .nil => inSpan_zero K ws
  | _, .cons v vs' a r hr =>
      inSpan_add K (inSpan_scale K a (inSpan_of_mem K (hsub v List.mem_cons_self)))
        (inSpan_mono K (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hr)

/-- Transitivity of span: if every vector in `vs` is in `InSpan K ws`, then `InSpan K vs <= InSpan K ws`. -/
theorem inSpan_trans {F : Type} (K : FieldOps F) {m : Nat} {vs ws : List (Fin m -> F)}
    (hsub : forall v, Membership.mem vs v -> InSpan K ws v) : forall {w : Fin m -> F}, InSpan K vs w -> InSpan K ws w
  | _, .nil => inSpan_zero K ws
  | _, .cons v vs' a r hr =>
      inSpan_add K (inSpan_scale K a (hsub v List.mem_cons_self))
        (inSpan_trans K (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hr)

/-- Removing a member `b` from `B` splits any `w  in  InSpan K B` as `a * b + r` with `r  in  InSpan K (B.erase b)`. -/
theorem inSpan_erase_split {F : Type} (K : FieldOps F) {m : Nat} :
    forall (B : List (Fin m -> F)) (b : Fin m -> F) (w : Fin m -> F),
      InSpan K B w -> exists a : F, exists r : Fin m -> F,
        letI := decEqVec K (m := m)
        InSpan K (B.erase b) r /\ w = vecAdd K (vecScale K a b) r
  | [], _, _, .nil => Exists.intro K.zero (Exists.intro (vecZero K m) (And.intro InSpan.nil (by
      funext i; dsimp only [vecAdd, vecScale, vecZero]; rw [K.zero_mul, K.zero_add])))
  | u :: us, b, _, .cons _ _ c r1 hr1 => by
      letI := decEqVec K (m := m)
      by_cases hub : u = b
      . subst hub
        have her : (u :: us).erase u = us := by simp [List.erase]
        rw [her]
        exact Exists.intro c (Exists.intro r1 (And.intro hr1 rfl))
      . have hbeq : (u == b) = false := beq_false_of_ne hub
        have her : (u :: us).erase b = u :: (us.erase b) := by
          dsimp only [List.erase]; simp [hbeq]
        let (Exists.intro a (Exists.intro r2 (And.intro hr2 hr1_eq))) := inSpan_erase_split K us b r1 hr1
        refine Exists.intro a (Exists.intro (vecAdd K (vecScale K c u) r2) (And.intro ?_ ?_))
        . rw [her]
          exact InSpan.cons u (us.erase b) c r2 hr2
        . funext i; dsimp only [vecAdd, vecScale]
          have hi := congrFun hr1_eq i
          dsimp only [vecAdd, vecScale] at hi
          rw [hi, K.add_comm (K.mul a (b i)) (r2 i), <- K.add_assoc,
            K.add_comm _ (K.mul a (b i))]

/-- Constructive linear independence: each vector is outside the span of the tail. -/
inductive LinIndep {F : Type} (K : FieldOps F) {m : Nat} : List (Fin m -> F) -> Prop where
  | nil : LinIndep K []
  | cons (v : Fin m -> F) (vs : List (Fin m -> F)) :
      Not (InSpan K vs v) -> LinIndep K vs -> LinIndep K (v :: vs)

private theorem nonzero_inSpan_witness {F : Type} (K : FieldOps F) {m : Nat} :
    forall (B : List (Fin m -> F)) (v : Fin m -> F),
      InSpan K B v -> Ne v (vecZero K m) ->
      exists b, Membership.mem B b /\ exists a : F, exists r : Fin m -> F,
        letI := decEqVec K (m := m)
        Ne a K.zero /\ InSpan K (B.erase b) r /\ v = vecAdd K (vecScale K a b) r
  | [], _, .nil, hnz => False.elim (hnz rfl)
  | b :: bs, v, hspan_v, hnz => by
      letI := decEqVec K (m := m)
      let (Exists.intro a (Exists.intro r (And.intro hr hv_eq))) := (inSpan_cons_iff K b bs v).mp hspan_v
      by_cases ha : a = K.zero
      . have hr_nz : Ne r (vecZero K m) := fun hz => hnz (by
          funext i; have hi := congrFun hv_eq i; dsimp only [vecAdd, vecScale] at hi
          rw [hi, ha, K.zero_mul, K.zero_add]; exact congrFun hz i)
        let (Exists.intro b' (And.intro hb' (Exists.intro a'
          (Exists.intro r' (And.intro ha' (And.intro hr' hreq)))))) :=
          nonzero_inSpan_witness K bs r hr hr_nz
        refine Exists.intro b' (And.intro (List.mem_cons_of_mem _ hb')
          (Exists.intro a' (Exists.intro r' (And.intro ha' (And.intro ?_ ?_)))))
        . by_cases hbb' : b = b'
          . subst hbb'
            have her : (b :: bs).erase b = bs := by simp [List.erase]
            rw [her]
            exact inSpan_mono K (fun x hx => List.mem_of_mem_erase hx) hr'
          . have hbeq : (b == b') = false := beq_false_of_ne hbb'
            have her : (b :: bs).erase b' = b :: bs.erase b' := by
              dsimp only [List.erase]; simp [hbeq]
            rw [her]
            have hzr : vecAdd K (vecScale K K.zero b) r' = r' := by
              funext i; dsimp only [vecAdd, vecScale]; rw [K.zero_mul, K.zero_add]
            exact @Eq.ndrec (Fin m -> F) _ (fun x => InSpan K (b :: bs.erase b') x)
              (InSpan.cons b (bs.erase b') K.zero r' hr') r' hzr
        . funext i; dsimp only [vecAdd, vecScale]
          have hi := congrFun hv_eq i
          have hri := congrFun hreq i
          dsimp only [vecAdd, vecScale] at hi hri
          rw [hi, ha, K.zero_mul, K.zero_add, hri]
      . refine Exists.intro b (And.intro List.mem_cons_self
          (Exists.intro a (Exists.intro r (And.intro ha (And.intro ?_ hv_eq)))))
        have her : (b :: bs).erase b = bs := by simp [List.erase]
        rw [her]
        exact hr

private theorem linIndep_tail_of_drop_head {F : Type} (K : FieldOps F) {m : Nat}
    {v u : Fin m -> F} {tail : List (Fin m -> F)} (hli : LinIndep K (v :: u :: tail)) :
    LinIndep K (v :: tail) := by
  cases hli with
  | cons _ _ hnotv hli_ut =>
      cases hli_ut with
      | cons _ _ _ hli_t =>
          refine LinIndep.cons v tail (fun hv => hnotv ?_) hli_t
          exact inSpan_mono K (fun x hx => List.mem_cons_of_mem _ hx) hv

private theorem steinitz_shift {F : Type} (K : FieldOps F) {m : Nat} (v : Fin m -> F)
    (B' : List (Fin m -> F)) :
    forall (us : List (Fin m -> F)),
      LinIndep K (v :: us) ->
      (forall x, Membership.mem us x -> InSpan K (v :: B') x) ->
      exists us' : List (Fin m -> F),
        us'.length = us.length /\
        LinIndep K us' /\
        (forall y, Membership.mem us' y -> InSpan K B' y) /\
        (forall z, InSpan K (v :: us') z -> InSpan K (v :: us) z)
  | [], _, _ => Exists.intro [] (And.intro rfl (And.intro LinIndep.nil
      (And.intro (fun _ h => False.elim (List.not_mem_nil h)) (fun _ hz => hz))))
  | u :: tail, hli, hspan => by
      have hli_vtail : LinIndep K (v :: tail) := linIndep_tail_of_drop_head K hli
      let (Exists.intro tail' (And.intro hlen' (And.intro hli' (And.intro hspan' hback')))) :=
        steinitz_shift K v B' tail hli_vtail (fun x hx => hspan x (List.mem_cons_of_mem _ hx))
      let (Exists.intro c (Exists.intro r (And.intro hr hu_eq))) :=
        (inSpan_cons_iff K v B' u).mp (hspan u List.mem_cons_self)
      have hnot_r : Not (InSpan K tail' r) := by
        intro hr_tail'
        have hu_vtail' : InSpan K (v :: tail') u :=
          (inSpan_cons_iff K v tail' u).mpr (Exists.intro c (Exists.intro r (And.intro hr_tail' hu_eq)))
        have hu_vtail : InSpan K (v :: tail) u := hback' u hu_vtail'
        let (Exists.intro alpha_T (Exists.intro t (And.intro ht hu_vt))) := (inSpan_cons_iff K v tail u).mp hu_vtail
        cases hli with
        | cons _ _ hnotv hli_ut =>
            cases hli_ut with
            | cons _ _ hnotu _ =>
                by_cases halpha_T : alpha_T = K.zero
                . apply hnotu
                  have heq : u = t := by
                    funext i
                    have hi := congrFun hu_vt i
                    dsimp only [vecAdd, vecScale] at hi
                    rw [hi, halpha_T, K.zero_mul, K.zero_add]
                  rw [heq]; exact ht
                . apply hnotv
                  have hv_eq : v = vecAdd K (vecScale K (K.inv alpha_T) u)
                      (vecScale K (K.neg (K.inv alpha_T)) t) := by
                    funext i; dsimp only [vecAdd, vecScale]
                    have hi := congrFun hu_vt i
                    dsimp only [vecAdd, vecScale] at hi
                    rw [hi, K.left_distrib, <- K.mul_assoc, K.inv_mul halpha_T, K.one_mul,
                      K.neg_mul, K.add_assoc, K.add_neg, K.add_zero]
                  exact (inSpan_cons_iff K u tail v).mpr
                    (Exists.intro (K.inv alpha_T)
                      (Exists.intro (vecScale K (K.neg (K.inv alpha_T)) t)
                        (And.intro (inSpan_scale K _ ht) hv_eq)))
      refine Exists.intro (r :: tail') (And.intro (by simp [hlen'])
        (And.intro (LinIndep.cons r tail' hnot_r hli') (And.intro ?_ ?_)))
      . intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        . exact hr
        . exact hspan' y hy'
      . intro z hz
        refine inSpan_trans K (fun y hy => ?_) hz
        rcases List.mem_cons.mp hy with rfl | hy'
        . exact inSpan_of_mem K List.mem_cons_self
        . rcases List.mem_cons.mp hy' with hyr | hy''
          . have hr_eq : r = vecSub K u (vecScale K c v) := by
              funext i; dsimp only [vecSub, vecAdd, vecScale, FieldOps.sub]
              have hi := congrFun hu_eq i
              dsimp only [vecAdd, vecScale] at hi
              rw [hi, K.add_comm (K.mul c (v i)) (r i), K.add_assoc, K.add_neg, K.add_zero]
            rw [hyr, hr_eq]
            exact inSpan_sub K (inSpan_of_mem K (List.mem_cons_of_mem _ List.mem_cons_self))
              (inSpan_scale K c (inSpan_of_mem K List.mem_cons_self))
          . exact inSpan_mono K (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              . exact List.mem_cons_self
              . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
              (hback' y (inSpan_of_mem K (List.mem_cons_of_mem _ hy'')))

private theorem steinitz_le_aux {F : Type} (K : FieldOps F) {m : Nat} :
    forall (n : Nat) (L B : List (Fin m -> F)),
      L.length <= n -> LinIndep K L -> (forall v, Membership.mem L v -> InSpan K B v) -> L.length <= B.length
  | _, [], _, _, _, _ => Nat.zero_le _
  | 0, _ :: _, _, hlen, _, _ => by simp at hlen
  | n + 1, v :: us, B, hlen, hli, hspan => by
      letI := decEqVec K (m := m)
      have hv_in_B : InSpan K B v := hspan v List.mem_cons_self
      have hv_nz : Ne v (vecZero K m) := by
        intro hvz
        cases hli with
        | cons _ _ hnotv _ => exact hnotv (by rw [hvz]; exact inSpan_zero K us)
      let (Exists.intro b (And.intro hb_mem (Exists.intro a
          (Exists.intro r (And.intro ha_nz (And.intro hr_B' hv_eq)))))) :=
        nonzero_inSpan_witness K B v hv_in_B hv_nz
      let B' := B.erase b
      have hB_len : B'.length + 1 = B.length := by
        have h1 := List.length_erase_of_mem hb_mem
        cases B with
        | nil => cases hb_mem
        | cons _ _ => simp only [B', List.length_cons] at h1 |-; omega
      have hb_in_vB' : InSpan K (v :: B') b := by
        have hb_eq : b = vecAdd K (vecScale K (K.inv a) v)
            (vecScale K (K.neg (K.inv a)) r) := by
          funext i; dsimp only [vecAdd, vecScale]
          have hi := congrFun hv_eq i
          dsimp only [vecAdd, vecScale] at hi
          rw [hi, K.left_distrib, <- K.mul_assoc, K.inv_mul ha_nz, K.one_mul,
            K.neg_mul, K.add_assoc, K.add_neg, K.add_zero]
        exact (inSpan_cons_iff K v B' b).mpr
          (Exists.intro (K.inv a)
            (Exists.intro (vecScale K (K.neg (K.inv a)) r)
              (And.intro (inSpan_scale K _ hr_B') hb_eq)))
      have hB_to_vB' : forall z, InSpan K B z -> InSpan K (v :: B') z := fun z hz => by
        let (Exists.intro alpha_T (Exists.intro r' (And.intro hr' hz_eq))) := inSpan_erase_split K B b z hz
        rw [hz_eq]
        exact inSpan_add K (inSpan_scale K alpha_T hb_in_vB')
          (inSpan_mono K (fun x hx => List.mem_cons_of_mem _ hx) hr')
      let (Exists.intro us' (And.intro hlen' (And.intro hli' (And.intro hspan' _)))) :=
        steinitz_shift K v B' us hli (fun x hx => hB_to_vB' x (hspan x (List.mem_cons_of_mem _ hx)))
      have hus'_le : us'.length <= n := by
        rw [List.length_cons] at hlen; omega
      have ih := steinitz_le_aux K n us' B' hus'_le hli' hspan'
      rw [List.length_cons, <- hB_len, <- hlen']
      exact Nat.succ_le_succ ih

/-- **Steinitz Exchange Lemma:** If `L` is linearly independent and lies in `InSpan K B`,
then `L.length <= B.length`. -/
theorem steinitz_le {F : Type} (K : FieldOps F) {m : Nat}
    (L B : List (Fin m -> F)) (hli : LinIndep K L) (hspan : forall v, Membership.mem L v -> InSpan K B v) :
    L.length <= B.length :=
  steinitz_le_aux K L.length L B (Nat.le_refl _) hli hspan


/-- Column `j` of matrix `M : Mat F m n`. -/
def colVec {F : Type} {m n : Nat} (M : Mat F m n) (j : Fin n) : Fin m -> F :=
  fun i => M i j

/-- Row `i` of matrix `M : Mat F m n`. -/
def rowVec {F : Type} {m n : Nat} (M : Mat F m n) (i : Fin m) : Fin n -> F :=
  M i

/-- Restricting a vector along `rm : Fin m' -> Fin m` preserves `InSpan`. -/
theorem inSpan_comp {F : Type} (K : FieldOps F) {m m' : Nat} (rm : Fin m' -> Fin m) :
    forall {vs : List (Fin m -> F)} {w : Fin m -> F},
      InSpan K vs w -> InSpan K (vs.map (fun v i => v (rm i))) (fun i => w (rm i))
  | _, _, .nil => inSpan_zero K _
  | _, _, .cons v vs a r hr => by
      have heq : (fun i => vecAdd K (vecScale K a v) r (rm i)) =
          vecAdd K (vecScale K a (fun i => v (rm i))) (fun i => r (rm i)) := rfl
      rw [heq]
      exact InSpan.cons _ _ a _ (inSpan_comp K rm hr)

/-- If `w  in  InSpan K (cols.map (colVec M))` and rows `i1, i2` agree on `cols`, then `w i1 = w i2`. -/
theorem inSpan_eq_at_rows_of_agree {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    {i1 i2 : Fin m} :
    forall (cols : List (Fin n)) (w : Fin m -> F),
      (forall s, Membership.mem cols s -> M i1 s = M i2 s) ->
      InSpan K (cols.map (colVec M)) w -> w i1 = w i2
  | [], _, _, .nil => rfl
  | s :: ss, _, hagree, hspan => by
      let (Exists.intro a (Exists.intro r (And.intro hr hweq))) :=
        (inSpan_cons_iff K (colVec M s) (ss.map (colVec M)) _).mp hspan
      have hi1 := congrFun hweq i1
      have hi2 := congrFun hweq i2
      dsimp only [vecAdd, vecScale, colVec] at hi1 hi2
      have hs := hagree s List.mem_cons_self
      have hr_eq := inSpan_eq_at_rows_of_agree K M ss r
        (fun t ht => hagree t (List.mem_cons_of_mem _ ht)) hr
      rw [hi1, hi2, hs, hr_eq]

/-- If every column of `M` lies in `InSpan K (cols.map (colVec M))` and rows `i1, i2` agree on
all columns in `cols`, then rows `i1` and `i2` of `M` are identical. -/
theorem rowVec_eq_of_agree_on_basis {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (cols : List (Fin n)) (hspan : forall j : Fin n, InSpan K (cols.map (colVec M)) (colVec M j))
    {i1 i2 : Fin m} (hagree : forall s, Membership.mem cols s -> M i1 s = M i2 s) :
    rowVec M i1 = rowVec M i2 := by
  funext j
  exact inSpan_eq_at_rows_of_agree K M cols (colVec M j) hagree (hspan j)

private def echelonStep {F : Type} (K : FieldOps F) {m : Nat}
    (v : Fin m -> F) (pu : Prod (Fin m) (Fin m -> F)) : Fin m -> F :=
  vecSub K v (vecScale K (v pu.1) pu.2)

private def echelonReduce {F : Type} (K : FieldOps F) {m : Nat}
    (E : List (Prod (Fin m) (Fin m -> F))) (v : Fin m -> F) : Fin m -> F :=
  E.foldl (echelonStep K) v

private theorem echelonReduce_sub_inSpan {F : Type} (K : FieldOps F) {m : Nat} :
    forall (E : List (Prod (Fin m) (Fin m -> F))) (v : Fin m -> F),
      InSpan K (E.map Prod.snd) (vecSub K v (echelonReduce K E v))
  | [], v => by
      have h : vecSub K v v = vecZero K m := by
        funext i; dsimp only [vecSub, vecZero]; exact K.sub_self (v i)
      simpa [echelonReduce, h] using InSpan.nil
  | (p, u) :: es, v => by
      dsimp only [echelonReduce, List.foldl_cons, List.map_cons]
      let v1 := echelonStep K v (p, u)
      have hdiff1 : vecSub K v v1 = vecScale K (v p) u := by
        funext i; dsimp only [vecSub, v1, echelonStep, vecScale]
        have h : K.sub (v i) (K.sub (v i) (K.mul (v p) (u i))) = K.mul (v p) (u i) := by
          have h1 : K.add (K.sub (v i) (K.mul (v p) (u i)))
              (K.sub (v i) (K.sub (v i) (K.mul (v p) (u i)))) = v i :=
            K.add_sub_cancel' _ _
          have h2 : K.add (K.sub (v i) (K.mul (v p) (u i))) (K.mul (v p) (u i)) = v i :=
            K.sub_add_cancel _ _
          exact K.add_left_cancel (h1.trans h2.symm)
        exact h
      have ih := echelonReduce_sub_inSpan K es v1
      have hcomb : vecSub K v (echelonReduce K es v1) =
          vecAdd K (vecScale K (v p) u) (vecSub K v1 (echelonReduce K es v1)) := by
        funext i; dsimp only [vecAdd]
        have hi := congrFun hdiff1 i
        dsimp only [vecSub, FieldOps.sub] at hi |-
        rw [<- hi]
        have hcancel : K.add (K.add (v i) (K.neg (v1 i)))
            (K.add (v1 i) (K.neg (echelonReduce K es v1 i))) =
            K.add (v i) (K.neg (echelonReduce K es v1 i)) := by
          rw [K.add_assoc, <- K.add_assoc (K.neg (v1 i)), K.neg_add, K.zero_add]
        exact hcancel.symm
      change InSpan K (u :: es.map Prod.snd) (vecSub K v (echelonReduce K es v1))
      rw [hcomb]
      exact InSpan.cons u (es.map Prod.snd) (v p) (vecSub K v1 (echelonReduce K es v1)) ih

private theorem echelonReduce_preserves_zero {F : Type} (K : FieldOps F) {m : Nat} (q : Fin m) :
    forall (E : List (Prod (Fin m) (Fin m -> F))) (w : Fin m -> F),
      (forall pu, Membership.mem E pu -> pu.2 q = K.zero) -> w q = K.zero -> echelonReduce K E w q = K.zero
  | [], _, _, hq => hq
  | (p, u) :: es, w, hzero, hq => by
      dsimp only [echelonReduce, List.foldl_cons]
      apply echelonReduce_preserves_zero K q es
      . intro pu hpu; exact hzero pu (List.mem_cons_of_mem _ hpu)
      . dsimp only [echelonStep, vecSub, vecScale]
        have h0 : u q = K.zero := hzero (p, u) List.mem_cons_self
        rw [hq, h0, K.mul_zero, K.sub_zero]

private theorem echelonReduce_zero_at_pivots {F : Type} (K : FieldOps F) {m : Nat} :
    forall (E : List (Prod (Fin m) (Fin m -> F))) (v : Fin m -> F),
      E.Pairwise (fun a b => b.2 a.1 = K.zero) ->
      (forall a, Membership.mem E a -> a.2 a.1 = K.one) ->
      forall a, Membership.mem E a -> echelonReduce K E v a.1 = K.zero
  | [], _, _, _, _, ha => False.elim (List.not_mem_nil ha)
  | (p, u) :: es, v, hpw, hone, a, ha => by
      rw [List.pairwise_cons] at hpw
      dsimp only [echelonReduce, List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      . refine echelonReduce_preserves_zero K p es _ hpw.1 ?_
        dsimp only [echelonStep, vecSub, vecScale]
        have h1 : u p = K.one := hone (p, u) List.mem_cons_self
        rw [h1, K.mul_one, K.sub_self]
      . exact echelonReduce_zero_at_pivots K es _ hpw.2
          (fun b hb => hone b (List.mem_cons_of_mem _ hb)) a ha'

private theorem inSpan_zero_at_coord {F : Type} (K : FieldOps F) {m : Nat} (p : Fin m)
    {vs : List (Fin m -> F)} {w : Fin m -> F}
    (hzero : forall y, Membership.mem vs y -> y p = K.zero) (hspan : InSpan K vs w) : w p = K.zero := by
  induction hspan with
  | nil => rfl
  | cons v vs a r _ ih =>
      dsimp only [vecAdd, vecScale]
      rw [hzero v List.mem_cons_self, K.mul_zero, K.zero_add]
      exact ih (fun y hy => hzero y (List.mem_cons_of_mem _ hy))

private theorem field_sub_sub_self {F : Type} (K : FieldOps F) (a b : F) :
    K.sub a (K.sub a b) = b :=
  K.add_left_cancel ((K.add_sub_cancel' (K.sub a b) a).trans (K.sub_add_cancel a b).symm)

private theorem inSpan_echelon_zero {F : Type} (K : FieldOps F) {m : Nat} :
    forall (E : List (Prod (Fin m) (Fin m -> F))) (w : Fin m -> F),
      E.Pairwise (fun a b => b.2 a.1 = K.zero) ->
      (forall a, Membership.mem E a -> a.2 a.1 = K.one) ->
      InSpan K (E.map Prod.snd) w ->
      (forall a, Membership.mem E a -> w a.1 = K.zero) ->
      w = vecZero K m
  | [], _, _, _, .nil, _ => rfl
  | (p, u) :: es, w, hpw, hone, hspan, hw => by
      rw [List.pairwise_cons] at hpw
      let (Exists.intro c (Exists.intro r (And.intro hr hweq))) := (inSpan_cons_iff K u (es.map Prod.snd) w).mp hspan
      have hrp : r p = K.zero :=
        inSpan_zero_at_coord K p (fun y hy => by
          let (Exists.intro b (And.intro hb hy_eq)) := List.mem_map.mp hy; subst hy_eq
          exact hpw.1 b hb) hr
      have hc : c = K.zero := by
        have hwp : w p = K.zero := hw (p, u) List.mem_cons_self
        have hip := congrFun hweq p
        have h1 : u p = K.one := hone (p, u) List.mem_cons_self
        dsimp only [vecAdd, vecScale] at hip
        rw [hwp, h1, K.mul_one, hrp, K.add_zero] at hip
        exact hip.symm
      have hwr : w = r := by
        funext i; have hi := congrFun hweq i; dsimp only [vecAdd, vecScale] at hi
        rw [hi, hc, K.zero_mul, K.zero_add]
      rw [hwr]
      refine inSpan_echelon_zero K es r hpw.2 (fun b hb => hone b (List.mem_cons_of_mem _ hb)) hr ?_
      intro b hb
      have hwb := hw b (List.mem_cons_of_mem _ hb)
      rw [<- hwr]
      exact hwb

private structure EchelonAcc {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) where
  accepted : List (Fin n)
  echelon : List (Prod (Fin m) (Fin m -> F))
  nodup : accepted.Nodup
  pw : echelon.Pairwise (fun a b => b.2 a.1 = K.zero)
  ones : forall a, Membership.mem echelon a -> a.2 a.1 = K.one
  indep : LinIndep K (accepted.map (colVec M))
  e_in_acc : forall u, Membership.mem (echelon.map Prod.snd) u -> InSpan K (accepted.map (colVec M)) u
  acc_in_e : forall c, Membership.mem accepted c -> InSpan K (echelon.map Prod.snd) (colVec M c)

private def echelonInit {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    EchelonAcc K M where
  accepted := []
  echelon := []
  nodup := List.nodup_nil
  pw := List.Pairwise.nil
  ones := fun _ h => False.elim (List.not_mem_nil h)
  indep := LinIndep.nil
  e_in_acc := fun _ h => False.elim (List.not_mem_nil h)
  acc_in_e := fun _ h => False.elim (List.not_mem_nil h)

private def findNonzeroIn {F : Type} (K : FieldOps F) {m : Nat} (v : Fin m -> F) :
    List (Fin m) -> Option { p : Fin m // Ne (v p) K.zero }
  | [] => none
  | p :: ps =>
      letI := K.decEq
      if hp : v p = K.zero then findNonzeroIn K v ps else some (Subtype.mk p hp)

private theorem findNonzeroIn_none {F : Type} (K : FieldOps F) {m : Nat} (v : Fin m -> F) :
    forall (ps : List (Fin m)), findNonzeroIn K v ps = none -> forall p, Membership.mem ps p -> v p = K.zero
  | [], _ => fun _ hp => False.elim (List.not_mem_nil hp)
  | p :: ps, hnone => by
      dsimp only [findNonzeroIn] at hnone
      by_cases hp : v p = K.zero
      . simp [hp] at hnone
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        . exact hp
        . exact findNonzeroIn_none K v ps hnone q hq'
      . simp only [eq_false hp, dite_false] at hnone
        cases hnone

private def echelonAddCol {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (acc : EchelonAcc K M) (j : Fin n) : EchelonAcc K M :=
  let rem := echelonReduce K acc.echelon (colVec M j)
  match findNonzeroIn K rem (List.finRange m) with
  | none => acc
  | some (Subtype.mk p hp_nz) =>
      let uNew : Fin m -> F := vecScale K (K.inv (rem p)) rem
      have hnot_j : Not (InSpan K (acc.accepted.map (colVec M)) (colVec M j)) := by
        intro hj_in
        have hj_e : InSpan K (acc.echelon.map Prod.snd) (colVec M j) :=
          inSpan_trans K (fun w hw => by
            let (Exists.intro c (And.intro hc hw_eq)) := List.mem_map.mp hw; subst hw_eq
            exact acc.acc_in_e c hc) hj_in
        have hsub_e : InSpan K (acc.echelon.map Prod.snd) (vecSub K (colVec M j) rem) :=
          echelonReduce_sub_inSpan K acc.echelon (colVec M j)
        have hrem_e : InSpan K (acc.echelon.map Prod.snd) rem := by
          have heq : rem = vecSub K (colVec M j) (vecSub K (colVec M j) rem) := by
            funext i; exact (field_sub_sub_self K (colVec M j i) (rem i)).symm
          rw [heq]
          exact inSpan_sub K hj_e hsub_e
        have hrem_zero := inSpan_echelon_zero K acc.echelon rem acc.pw acc.ones hrem_e
          (fun a ha => echelonReduce_zero_at_pivots K acc.echelon (colVec M j) acc.pw acc.ones a ha)
        exact hp_nz (congrFun hrem_zero p)
      have hj_not_mem : Not (Membership.mem acc.accepted j) := fun hj_mem =>
        hnot_j (inSpan_of_mem K (List.mem_map.mpr (Exists.intro j (And.intro hj_mem rfl))))
      have huNew_one : uNew p = K.one := by
        dsimp only [uNew, vecScale]; exact K.inv_mul hp_nz
      have hpw_new : (acc.echelon ++ [(p, uNew)]).Pairwise (fun a b => b.2 a.1 = K.zero) := by
        refine List.pairwise_append.mpr (And.intro acc.pw
          (And.intro (List.pairwise_singleton _ _) (fun a ha b hb => ?_)))
        simp only [List.mem_singleton] at hb
        subst hb
        dsimp only [uNew, vecScale, rem]
        rw [echelonReduce_zero_at_pivots K acc.echelon (colVec M j) acc.pw acc.ones a ha, K.mul_zero]
      have hrem_in_new : InSpan K ((j :: acc.accepted).map (colVec M)) rem := by
        have hsub_in : InSpan K (acc.accepted.map (colVec M)) (vecSub K (colVec M j) rem) :=
          inSpan_trans K (fun w hw => acc.e_in_acc w hw)
            (echelonReduce_sub_inSpan K acc.echelon (colVec M j))
        have heq : rem = vecSub K (colVec M j) (vecSub K (colVec M j) rem) := by
          funext i; exact (field_sub_sub_self K (colVec M j i) (rem i)).symm
        rw [heq]
        exact inSpan_sub K (inSpan_of_mem K List.mem_cons_self)
          (inSpan_mono K (fun x hx => List.mem_cons_of_mem _ hx) hsub_in)
      { accepted := j :: acc.accepted
        echelon := acc.echelon ++ [(p, uNew)]
        nodup := List.nodup_cons.mpr (And.intro hj_not_mem acc.nodup)
        pw := hpw_new
        ones := fun a ha => by
          rcases List.mem_append.mp ha with ha1 | ha2
          . exact acc.ones a ha1
          . simp only [List.mem_singleton] at ha2; subst ha2; exact huNew_one
        indep := LinIndep.cons (colVec M j) (acc.accepted.map (colVec M)) hnot_j acc.indep
        e_in_acc := fun w hw => by
          rw [List.map_append, List.map_singleton] at hw
          rcases List.mem_append.mp hw with hw1 | hw2
          . exact inSpan_mono K (fun x hx => List.mem_cons_of_mem _ hx) (acc.e_in_acc w hw1)
          . simp only [List.mem_singleton] at hw2; subst hw2
            exact inSpan_scale K (K.inv (rem p)) hrem_in_new
        acc_in_e := fun c hc => by
          have he_sub : forall x, Membership.mem (acc.echelon.map Prod.snd) x ->
              Membership.mem ((acc.echelon ++ [(p, uNew)]).map Prod.snd) x := by
            intro x hx; rw [List.map_append]; exact List.mem_append_left _ hx
          rcases List.mem_cons.mp hc with rfl | hc'
          . have hcol_eq : colVec M c =
                vecAdd K (vecScale K (rem p) uNew) (vecSub K (colVec M c) rem) := by
              funext i; dsimp only [vecAdd, vecScale, uNew, vecSub]
              rw [<- K.mul_assoc, K.mul_inv (rem p) hp_nz, K.one_mul,
                K.add_sub_cancel' (rem i) (colVec M c i)]
            rw [hcol_eq]
            have hu_mem : Membership.mem ((acc.echelon ++ [(p, uNew)]).map Prod.snd) uNew := by
              rw [List.map_append, List.map_singleton]; exact List.mem_append_right _ List.mem_cons_self
            exact inSpan_add K (inSpan_scale K (rem p) (inSpan_of_mem K hu_mem))
              (inSpan_mono K he_sub (echelonReduce_sub_inSpan K acc.echelon (colVec M c)))
          . exact inSpan_mono K he_sub (acc.acc_in_e c hc') }

private theorem echelonAddCol_rem_zero_inSpan {F : Type} (K : FieldOps F) {m n : Nat}
    (M : Mat F m n) (acc : EchelonAcc K M) (j : Fin n)
    (hfind : findNonzeroIn K (echelonReduce K acc.echelon (colVec M j)) (List.finRange m) = none) :
    InSpan K (acc.accepted.map (colVec M)) (colVec M j) := by
  let rem := echelonReduce K acc.echelon (colVec M j)
  have hrem_zero : rem = vecZero K m := by
    funext i
    exact findNonzeroIn_none K rem (List.finRange m) hfind i (List.mem_finRange i)
  have hsub := echelonReduce_sub_inSpan K acc.echelon (colVec M j)
  have hcol_eq : colVec M j = vecSub K (colVec M j) rem := by
    funext i; dsimp only [vecSub]
    have h0 : rem i = K.zero := congrFun hrem_zero i
    rw [h0]
    exact (K.sub_zero _).symm
  rw [hcol_eq]
  exact inSpan_trans K (fun w hw => acc.e_in_acc w hw) hsub

private theorem echelonAddCol_preserves_span {F : Type} (K : FieldOps F) {m n : Nat}
    (M : Mat F m n) (acc : EchelonAcc K M) (j : Fin n) :
    (forall c, Membership.mem acc.accepted c -> Membership.mem (echelonAddCol K M acc j).accepted c) /\
    InSpan K ((echelonAddCol K M acc j).accepted.map (colVec M)) (colVec M j) := by
  dsimp only [echelonAddCol]
  cases hfind : findNonzeroIn K (echelonReduce K acc.echelon (colVec M j)) (List.finRange m) with
  | none =>
      exact And.intro (fun c hc => hc) (echelonAddCol_rem_zero_inSpan K M acc j hfind)
  | some _ =>
      exact And.intro (fun c hc => List.mem_cons_of_mem _ hc) (
        inSpan_of_mem K (List.mem_map.mpr (Exists.intro j (And.intro List.mem_cons_self rfl))))

private def echelonFoldCols {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (acc : EchelonAcc K M) : List (Fin n) -> EchelonAcc K M
  | [] => acc
  | j :: js => echelonFoldCols K M (echelonAddCol K M acc j) js

private theorem echelonFoldCols_spec {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall (js : List (Fin n)) (acc : EchelonAcc K M),
      (forall c, Membership.mem acc.accepted c -> Membership.mem (echelonFoldCols K M acc js).accepted c) /\
      (forall j, Membership.mem js j -> InSpan K ((echelonFoldCols K M acc js).accepted.map (colVec M)) (colVec M j))
  | [], acc => And.intro (fun _ hc => hc) (fun _ hj => False.elim (List.not_mem_nil hj))
  | j :: js, acc => by
      dsimp only [echelonFoldCols]
      have h1 := echelonAddCol_preserves_span K M acc j
      have h2 := echelonFoldCols_spec K M js (echelonAddCol K M acc j)
      refine And.intro (fun c hc => h2.1 c (h1.1 c hc)) (fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hx'
      . exact inSpan_mono K (fun w hw => by
          let (Exists.intro c (And.intro hc hw_eq)) := List.mem_map.mp hw; subst hw_eq
          exact List.mem_map.mpr (Exists.intro c (And.intro (h2.1 c hc) rfl))) h1.2
      . exact h2.2 x hx'

private theorem echelonFoldCols_suffix {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall (js : List (Fin n)) (acc : EchelonAcc K M),
      exists extra : List (Fin n),
        (echelonFoldCols K M acc js).accepted = extra ++ acc.accepted
  | [], acc => Exists.intro [] rfl
  | j :: js, acc => by
      dsimp only [echelonFoldCols]
      let (Exists.intro extra hex) := echelonFoldCols_suffix K M js (echelonAddCol K M acc j)
      dsimp only [echelonAddCol] at hex |-
      cases hfind : findNonzeroIn K (echelonReduce K acc.echelon (colVec M j)) (List.finRange m) with
      | none => exact Exists.intro extra (by simpa [hfind] using hex)
      | some _ =>
          refine Exists.intro (extra ++ [j]) ?_
          simpa [hfind, List.append_assoc] using hex

private theorem echelonFoldIndep {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    (S0 : List (Fin n)) -> LinIndep K (S0.map (colVec M)) ->
      exists acc : EchelonAcc K M, acc.accepted = S0
  | [], _ => Exists.intro (echelonInit K M) rfl
  | s :: ss, hli => by
      cases hli with
      | cons _ _ hnot hli_ss =>
          let (Exists.intro acc hacc) := echelonFoldIndep K M ss hli_ss
          let acc' := echelonAddCol K M acc s
          have hfind_some : exists p, findNonzeroIn K
              (echelonReduce K acc.echelon (colVec M s)) (List.finRange m) = some p := by
            cases hfind : findNonzeroIn K
                (echelonReduce K acc.echelon (colVec M s)) (List.finRange m) with
            | some p => exact Exists.intro p rfl
            | none =>
                have hspan := echelonAddCol_rem_zero_inSpan K M acc s hfind
                rw [hacc] at hspan
                exact False.elim (hnot hspan)
          have hacc' : acc'.accepted = s :: ss := by
            let (Exists.intro p hp) := hfind_some
            dsimp only [acc', echelonAddCol]
            rw [hp]
            exact congrArg (fun rest => s :: rest) hacc
          exact Exists.intro acc' hacc'

/-- Constructive column basis of `M : Mat F m n` computed via echelon reduction. -/
def colBasis {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) : List (Fin n) :=
  (echelonFoldCols K M (echelonInit K M) (List.finRange n)).accepted

/-- Constructive column rank `rk_F(M)` of `M : Mat F m n`. -/
def matRank {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) : Nat :=
  (colBasis K M).length

/-- Specification of `colBasis K M`: duplicate-free, linearly independent, and spans all columns. -/
theorem colBasis_spec {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    (colBasis K M).Nodup /\
    LinIndep K ((colBasis K M).map (colVec M)) /\
    forall j : Fin n, InSpan K ((colBasis K M).map (colVec M)) (colVec M j) := by
  let acc := echelonFoldCols K M (echelonInit K M) (List.finRange n)
  exact And.intro acc.nodup (And.intro acc.indep (fun j =>
    (echelonFoldCols_spec K M (List.finRange n) (echelonInit K M)).2 j (List.mem_finRange j)))

/-- Any linearly independent list of columns of `M` has length `<= matRank K M`. -/
theorem linIndep_cols_length_le_matRank {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (L : List (Fin n)) (hli : LinIndep K (L.map (colVec M))) :
    L.length <= matRank K M := by
  have h := steinitz_le K (L.map (colVec M)) ((colBasis K M).map (colVec M)) hli
    (fun v hv => by
      let (Exists.intro j (And.intro _ hv_eq)) := List.mem_map.mp hv; subst hv_eq
      exact (colBasis_spec K M).2.2 j)
  simpa [matRank] using h

/-- Any list of columns spanning all columns of `M` has length `>= matRank K M`. -/
theorem matRank_le_spanning_length {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (B : List (Fin m -> F)) (hspan : forall j : Fin n, InSpan K B (colVec M j)) :
    matRank K M <= B.length := by
  have h := steinitz_le K ((colBasis K M).map (colVec M)) B (colBasis_spec K M).2.1
    (fun v hv => by
      let (Exists.intro j (And.intro _ hv_eq)) := List.mem_map.mp hv; subst hv_eq
      exact hspan j)
  simpa [matRank] using h

/-- Extending a linearly independent column list `S0` to a full column basis `extra ++ S0`
of total length `matRank K M`. -/
theorem extendBasis_exists {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (S0 : List (Fin n)) (hli : LinIndep K (S0.map (colVec M))) :
    exists extra : List (Fin n),
      (extra ++ S0).Nodup /\
      extra.length + S0.length = matRank K M /\
      forall j : Fin n, InSpan K ((extra ++ S0).map (colVec M)) (colVec M j) := by
  let (Exists.intro acc0 hacc0) := echelonFoldIndep K M S0 hli
  let acc1 := echelonFoldCols K M acc0 (List.finRange n)
  let (Exists.intro extra hex) := echelonFoldCols_suffix K M (List.finRange n) acc0
  rw [hacc0] at hex
  have hspan : forall j : Fin n, InSpan K ((extra ++ S0).map (colVec M)) (colVec M j) := by
    intro j
    rw [<- hex]
    exact (echelonFoldCols_spec K M (List.finRange n) acc0).2 j (List.mem_finRange j)
  have hlen_le1 : (extra ++ S0).length <= matRank K M := by
    have hli1 : LinIndep K ((extra ++ S0).map (colVec M)) := (by rw [<- hex]; exact acc1.indep)
    exact linIndep_cols_length_le_matRank K M (extra ++ S0) hli1
  have hlen_le2 : matRank K M <= (extra ++ S0).length := by
    have h := matRank_le_spanning_length K M ((extra ++ S0).map (colVec M)) hspan
    simpa using h
  refine Exists.intro extra (And.intro (by rw [<- hex]; exact acc1.nodup) (And.intro ?_ hspan))
  rw [List.length_append] at hlen_le1 hlen_le2
  omega

/-- Submatrix rank monotonicity: any submatrix of `M` has rank `<= matRank K M`. -/
theorem matRank_submatrix_le {F : Type} (K : FieldOps F) {m n m' n' : Nat}
    (M : Mat F m n) (rm : Fin m' -> Fin m) (cm : Fin n' -> Fin n) :
    matRank K (submatrix M rm cm) <= matRank K M := by
  let D := submatrix M rm cm
  let B := ((colBasis K M).map (colVec M)).map (fun v i => v (rm i))
  have hspanD : forall j : Fin n', InSpan K B (colVec D j) := fun j =>
    inSpan_comp K rm ((colBasis_spec K M).2.2 (cm j))
  have h := matRank_le_spanning_length K D B hspanD
  simpa [B, matRank] using h


/-! ## Section 3: Graph Representation, Observation 2.1, and Sprawling Graphs -/

/-- A symmetric `n x n` matrix over a field `F`. -/
structure FieldMatrix (n : Nat) where
  F : Type
  inst : FieldOps F
  M : Mat F n n
  symm : IsSymmetric M

/-- Collection `M_k` of symmetric matrices over arbitrary fields. -/
abbrev MatClass := (n : Nat) -> FieldMatrix n -> Prop

/-- `M` represents `G : FinGraph n` over field `K` iff `M` is symmetric and its off-diagonal
zeroes coincide with the non-edges of `G`. -/
def Represents {F : Type} (K : FieldOps F) {n : Nat} (M : Mat F n n) (G : FinGraph n) : Prop :=
  IsSymmetric M /\ forall i j : Fin n, Ne i j -> (M i j = K.zero <-> G.adj i j = false)

/-- `M` represents `G` up to graph isomorphism (`FinGraphIso`). -/
def RepresentsIso {F : Type} (K : FieldOps F) {n : Nat} (M : Mat F n n) (G : FinGraph n) : Prop :=
  exists H : FinGraph n, Nonempty (FinGraphIso G H) /\ Represents K M H

/-- In a `Represents` witness, off-diagonal nonzero entries match graph edges. -/
theorem represents_adj_true_iff {F : Type} {K : FieldOps F} {n : Nat} {M : Mat F n n}
    {G : FinGraph n} (hrep : Represents K M G) {i j : Fin n} (hne : Ne i j) :
    Ne (M i j) K.zero <-> G.adj i j = true := by
  have h0 := hrep.2 i j hne
  constructor
  . intro hnz
    cases hadj : G.adj i j with
    | true => rfl
    | false => exact False.elim (hnz (h0.mpr hadj))
  . intro hadj hz
    have hf := h0.mp hz
    rw [hadj] at hf
    cases hf

/-- Graph class `G_k` induced by matrix class `M_k`: graphs represented up to isomorphism
by some matrix in `M_k`. -/
def InGraphClass (Mk : MatClass) {n : Nat} (G : FinGraph n) : Prop :=
  exists e : FieldMatrix n, Mk n e /\ RepresentsIso e.inst e.M G

/-- Fixed-field matrix class `S_k(F)`: all symmetric matrices over `(F, K)` of rank `<= k`. -/
def fixedFieldClass {F : Type} (K : FieldOps F) (k : Nat) : MatClass :=
  fun n e => exists (M0 : Mat F n n) (hsym : IsSymmetric M0),
    matRank K M0 <= k /\ e = FieldMatrix.mk F K M0 hsym

/-- `G` has minimal rank `<= k` over `(F, K)` (`mr_F(G) <= k`). -/
def MinRankLe {F : Type} (K : FieldOps F) {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  exists M : Mat F n n, matRank K M <= k /\ Represents K M G

/-- `InGraphClass (fixedFieldClass K k) G` holds iff some isomorphic graph has `mr_F <= k`. -/
theorem inGraphClass_fixedField_iff {F : Type} (K : FieldOps F) (k : Nat) {n : Nat}
    (G : FinGraph n) :
    InGraphClass (fixedFieldClass K k) G <->
      exists H : FinGraph n, Nonempty (FinGraphIso G H) /\ MinRankLe K H k := by
  constructor
  . rintro h
    cases h with | intro e h1 =>
    cases h1 with | intro hmk h2 =>
    cases hmk with | intro M0 hmk1 =>
    cases hmk1 with | intro hsym hmk2 =>
    cases h2 with | intro H h21 =>
    cases hmk2 with | intro hrk he_eq =>
    subst he_eq
    exact Exists.intro H (And.intro h21.1 (Exists.intro M0 (And.intro hrk h21.2)))
  . intro (Exists.intro H (And.intro hiso (Exists.intro M0 (And.intro hrk hrep))))
    exact Exists.intro (FieldMatrix.mk F K M0 (hsym_of_rep hrep))
      (And.intro (Exists.intro M0 (Exists.intro hrep.1 (And.intro hrk rfl)))
        (Exists.intro H (And.intro hiso hrep)))
where
  hsym_of_rep {n : Nat} {M0 : Mat F n n} {H : FinGraph n} (h : Represents K M0 H) :
      IsSymmetric M0 := h.1

/-- Composition of `FinGraphIso`. -/
def finGraphIsoTrans {n1 n2 n3 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2} {G3 : FinGraph n3}
    (f : FinGraphIso G1 G2) (g : FinGraphIso G2 G3) : FinGraphIso G1 G3 where
  toFun x := g.toFun (f.toFun x)
  invFun z := f.invFun (g.invFun z)
  left_inv x := by rw [g.left_inv, f.left_inv]
  right_inv z := by rw [f.right_inv, g.right_inv]
  map_adj u v := by rw [g.map_adj, f.map_adj]

/-- Symmetry of `FinGraphIso`. -/
def finGraphIsoSymm {n1 n2 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2}
    (f : FinGraphIso G1 G2) : FinGraphIso G2 G1 where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_adj u v := by
    have h := f.map_adj (f.invFun u) (f.invFun v)
    rw [f.right_inv, f.right_inv] at h
    exact h.symm

/-- `InGraphClass` is preserved under graph isomorphism. -/
theorem inGraphClass_iso (Mk : MatClass) {n : Nat} {G1 G2 : FinGraph n}
    (hiso : Nonempty (FinGraphIso G1 G2)) (h1 : InGraphClass Mk G1) :
    InGraphClass Mk G2 := by
  let (Nonempty.intro f) := hiso
  let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro g) hrep)))) := h1
  exact Exists.intro e (And.intro he (Exists.intro H
    (And.intro (Nonempty.intro (finGraphIsoTrans (finGraphIsoSymm f) g)) hrep)))

/-- Helper insertion map `Fin n -> Fin (n + 1)` skipping index `v`. -/
def finSuccAbove {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < v.val then (Fin.mk (i.val) (by omega)) else (Fin.mk (i.val + 1) (by omega))

/-- `finSuccAbove v` is injective. -/
theorem finSuccAbove_inj {n : Nat} (v : Fin (n + 1)) {i j : Fin n}
    (h : finSuccAbove v i = finSuccAbove v j) : i = j := by
  dsimp only [finSuccAbove] at h
  by_cases hi : i.val < v.val <;> by_cases hj : j.val < v.val <;>
    simp [hi, hj, Fin.mk.injEq] at h
  . exact Fin.ext h
  . omega
  . omega
  . exact Fin.ext (by omega)

/-- `finSuccAbove v` never hits `v`. -/
theorem finSuccAbove_ne {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Ne (finSuccAbove v i) v := by
  dsimp only [finSuccAbove]
  by_cases hi : i.val < v.val <;> simp [hi] <;> intro h <;>
    have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

/-- Vertex deletion `G - v` of a `FinGraph (n + 1)` at vertex `v`. -/
def delVertex {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1)) : FinGraph n where
  adj i j := G.adj (finSuccAbove v i) (finSuccAbove v j)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

/-- Induced subgraph embedding `H -> G` via an injective vertex map. -/
def HasInducedSubgraph {n m : Nat} (G : FinGraph n) (H : FinGraph m) : Prop :=
  exists f : Fin m -> Fin n, (forall i j, f i = f j -> i = j) /\ forall i j, H.adj i j = G.adj (f i) (f j)

/-- Proper induced subgraph relation (`m < n` and induced embedding). -/
def HasProperInducedSubgraph {n m : Nat} (G : FinGraph n) (H : FinGraph m) : Prop :=
  m < n /\ HasInducedSubgraph G H

/-- `G - v` is a proper induced subgraph of `G`. -/
theorem delVertex_proper_induced {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1)) :
    HasProperInducedSubgraph G (delVertex G v) :=
  And.intro (Nat.lt_succ_self n)
    (Exists.intro (finSuccAbove v) (And.intro (fun _ _ h => finSuccAbove_inj v h) (fun _ _ => rfl)))

/-- `G` is `k`-critical w.r.t. `Mk` iff `G  not in  G_k` and every proper induced subgraph of `G` is in `G_k`. -/
def IsKCritical (Mk : MatClass) {n : Nat} (G : FinGraph n) : Prop :=
  Not (InGraphClass Mk G) /\ forall (m : Nat) (H : FinGraph m), HasProperInducedSubgraph G H -> InGraphClass Mk H

/-- Every `delVertex G v` of a `k`-critical graph `G` belongs to `G_k`. -/
theorem isKCritical_delVertex_in {Mk : MatClass} {n : Nat} {G : FinGraph (n + 1)}
    (hcrit : IsKCritical Mk G) (v : Fin (n + 1)) : InGraphClass Mk (delVertex G v) :=
  hcrit.2 n (delVertex G v) (delVertex_proper_induced G v)

/-- List of all entries of `M : Mat F m n` in row-major order. -/
def allEntries {F : Type} {m n : Nat} (M : Mat F m n) : List F :=
  (List.finRange m).flatMap (fun i => (List.finRange n).map (M i))

/-- Deduplicated list of distinct entries occurring in `M`. -/
def distinctEntries {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) : List F :=
  letI := K.decEq
  dedupList (allEntries M)

/-- Every entry `M i j` belongs to `distinctEntries K M`. -/
theorem mem_distinctEntries {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (i : Fin m) (j : Fin n) : Membership.mem (distinctEntries K M) (M i j) := by
  letI := K.decEq
  dsimp only [distinctEntries]
  rw [mem_dedupList]
  dsimp only [allEntries]
  exact List.mem_flatMap.mpr (Exists.intro i (And.intro (List.mem_finRange i)
    (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl)))))

/-- `distinctEntries K M` is duplicate-free. -/
theorem nodup_distinctEntries {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    (distinctEntries K M).Nodup := by
  letI := K.decEq
  exact nodup_dedupList _

/-- Over a finite field `K : FinField F`, every matrix uses at most `K.elems.length` distinct entries. -/
theorem distinctEntries_length_le_finField {F : Type} (K : FinField F) {m n : Nat} (M : Mat F m n) :
    (distinctEntries K.toFieldOps M).length <= K.elems.length := by
  letI := K.decEq
  exact length_le_of_nodup_subset (nodup_distinctEntries K.toFieldOps M) (fun x _ => K.mem_elems x)

/-- Uniform upper bound `c(Mk) <= c`: every matrix in `Mk` has at most `c` distinct entries. -/
def EntryBound (c : Nat) (Mk : MatClass) : Prop :=
  forall n (e : FieldMatrix n), Mk n e -> (distinctEntries e.inst e.M).length <= c

/-- Elementwise list relation `ListForall2 R xs ys`. -/
inductive ListForall2 {alpha_T beta_T : Type} (R : alpha_T -> beta_T -> Prop) :
    List alpha_T -> List beta_T -> Prop where
  | nil : ListForall2 R [] []
  | cons {x : alpha_T} {y : beta_T} {xs : List alpha_T} {ys : List beta_T} :
      R x y -> ListForall2 R xs ys -> ListForall2 R (x :: xs) (y :: ys)

private theorem list_filter_partition_len {alpha_T : Type} (p : alpha_T -> Bool) :
    forall (xs : List alpha_T), xs.length = (xs.filter p).length + (xs.filter (fun x => !(p x))).length
  | [] => rfl
  | x :: xs => by
      have ih := list_filter_partition_len p xs
      rw [List.filter_cons, List.filter_cons]
      cases hpx : p x with
      | true => simp [List.length_cons]; omega
      | false => simp [List.length_cons]; omega

private theorem list_filter_sub_len {alpha_T : Type} (p q : alpha_T -> Bool) :
    forall (xs : List alpha_T), ((xs.filter p).filter q).length <= (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := list_filter_sub_len p q xs
      rw [List.filter_cons, List.filter_cons]
      cases hp : p x with
      | true =>
          simp only [ite_true, List.filter_cons]
          cases hq : q x with
          | true => simp only [ite_true, List.length_cons]; exact Nat.succ_le_succ ih
          | false => simp only [Bool.false_eq_true, ite_false]; exact ih
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hq : q x with
          | true => simp only [ite_true, List.length_cons]; exact Nat.le_trans ih (Nat.le_succ _)
          | false => simp only [Bool.false_eq_true, ite_false]; exact ih

private theorem list_length_le_sum_buckets {alpha_T : Type} [DecidableEq alpha_T] :
    forall (alpha : List alpha_T) (rows : List (List alpha_T)),
      (forall r, Membership.mem rows r -> exists a, Membership.mem alpha a /\ exists xs, r = a :: xs) ->
      rows.length <= (alpha.map (fun a =>
        ((rows.filter (fun r => r.head? == some a)).map List.tail).length)).sum
  | [], rows, h => by
      have hnil : rows = [] := by
        cases rows with
        | nil => rfl
        | cons r _ =>
            let (Exists.intro a (And.intro ha _)) := h r List.mem_cons_self
            cases ha
      simp [hnil]
  | a :: rest, rows, h => by
      simp only [List.map_cons, List.sum_cons, List.length_map]
      let matching := rows.filter (fun r => r.head? == some a)
      let rem := rows.filter (fun r => !(r.head? == some a))
      have hpart : rows.length = matching.length + rem.length :=
        list_filter_partition_len (fun r => r.head? == some a) rows
      have hrem : forall r, Membership.mem rem r -> exists b, Membership.mem rest b /\ exists xs, r = b :: xs := by
        intro r hr
        have hrf := List.mem_filter.mp hr
        let (Exists.intro b (And.intro hb (Exists.intro xs hr_eq))) := h r hrf.1
        rcases List.mem_cons.mp hb with rfl | hb'
        . exfalso
          have h1 : (r.head? == some b) = true := by rw [hr_eq]; simp
          have h2 := hrf.2
          rw [h1] at h2
          cases h2
        . exact Exists.intro b (And.intro hb' (Exists.intro xs hr_eq))
      have ih := list_length_le_sum_buckets rest rem hrem
      have hle_tail : (rest.map (fun b =>
          ((rem.filter (fun r => r.head? == some b)).map List.tail).length)).sum <=
          (rest.map (fun b =>
            ((rows.filter (fun r => r.head? == some b)).map List.tail).length)).sum := by
        clear ih hrem hpart matching h
        induction rest with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.map_cons, List.sum_cons, List.length_map] at ihb |-
            have h1 := list_filter_sub_len (fun r : List alpha_T => !(r.head? == some a))
              (fun r : List alpha_T => r.head? == some b) rows
            exact Nat.add_le_add h1 ihb
      have hmatch : matching.length =
          ((rows.filter (fun r => r.head? == some a)).map List.tail).length :=
        (List.length_map List.tail).symm
      simp only [List.length_map] at ih hle_tail
      rw [hpart, hmatch]
      simp only [List.length_map]
      omega

private theorem nodup_bucket_tail {alpha_T : Type} [DecidableEq alpha_T] (a : alpha_T) (rows : List (List alpha_T))
    (hnd : rows.Nodup) : ((rows.filter (fun r => r.head? == some a)).map List.tail).Nodup := by
  have hflt : (rows.filter (fun r => r.head? == some a)).Nodup := nodup_filter _ hnd
  clear hnd
  induction rows with
  | nil => simp
  | cons r rs ih =>
      rw [List.filter_cons] at hflt |-
      by_cases ha : (r.head? == some a) = true
      . simp only [eq_true ha, ite_true, List.map_cons, List.nodup_cons] at hflt |-
        refine And.intro (fun hmem => hflt.1 ?_) (ih hflt.2)
        let (Exists.intro r' (And.intro hr' htail)) := List.mem_map.mp hmem
        have hr'_flt := List.mem_filter.mp hr'
        have hr_hd : r.head? = some a := beq_iff_eq.mp ha
        have hr'_hd : r'.head? = some a := beq_iff_eq.mp hr'_flt.2
        have hreq : r = r' := by
          cases r with
          | nil => cases hr_hd
          | cons x xs =>
              cases r' with
              | nil => cases hr'_hd
              | cons y ys =>
                  simp only [List.head?, Option.some.injEq] at hr_hd hr'_hd
                  simp only [List.tail] at htail
                  rw [hr_hd, hr'_hd, htail]
        rw [hreq]; exact hr'
      . simp only [ha, Bool.false_eq_true, ite_false] at hflt |-
        exact ih hflt

/-- **Uniform Coordinate-Schema Counting Lemma:** Any duplicate-free list `rows` of lists
satisfying `ListForall2 (.  in  .) r schemas` has length `<= (schemas.map List.length).prod`. -/
theorem nodup_forall2_length_le_prod {alpha_T : Type} [DecidableEq alpha_T] :
    forall (schemas : List (List alpha_T)) (rows : List (List alpha_T)),
      rows.Nodup ->
      (forall r, Membership.mem rows r -> ListForall2 (fun x xs => Membership.mem xs x) r schemas) ->
      rows.length <= (schemas.map List.length).prod
  | [], rows, hnd, hfa => by
      have hnil : forall r, Membership.mem rows r -> r = [] := fun r hr => by
        cases hfa r hr
        rfl
      cases rows with
      | nil => simp
      | cons r1 rs =>
          have hr1 : r1 = [] := hnil r1 List.mem_cons_self
          cases rs with
          | nil => simp
          | cons r2 _ =>
              have hr2 : r2 = [] := hnil r2 (List.mem_cons_of_mem _ List.mem_cons_self)
              rw [List.nodup_cons] at hnd
              exact False.elim (hnd.1 (by rw [hr1, hr2]; exact List.mem_cons_self))
  | alpha :: rest, rows, hnd, hfa => by
      have hcons : forall r, Membership.mem rows r ->
          exists a, Membership.mem alpha a /\ exists xs, r = a :: xs := fun r hr => by
        cases hfa r hr with
        | cons ha _ => exact Exists.intro _ (And.intro ha (Exists.intro _ rfl))
      have hsum := list_length_le_sum_buckets alpha rows hcons
      have hbucket : forall a, Membership.mem alpha a ->
          ((rows.filter (fun r => r.head? == some a)).map List.tail).length <=
            (rest.map List.length).prod := fun a _ => by
        refine nodup_forall2_length_le_prod rest _ (nodup_bucket_tail a rows hnd) (fun xs hxs => ?_)
        let (Exists.intro r (And.intro hr htail)) := List.mem_map.mp hxs
        have hr_flt := List.mem_filter.mp hr
        cases hfa r hr_flt.1 with
        | cons _ hrest => simpa [<- htail] using hrest
      have hmap_le : forall (al : List alpha_T),
          (forall a, Membership.mem al a ->
            ((rows.filter (fun r => r.head? == some a)).map List.tail).length <=
          (rest.map List.length).prod) ->
          (al.map (fun a => ((rows.filter (fun r => r.head? == some a)).map List.tail).length)).sum <=
            al.length * (rest.map List.length).prod := by
        intro al hal
        induction al with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h1 := hal b List.mem_cons_self
            have h2 := ihb (fun x hx => hal x (List.mem_cons_of_mem _ hx))
            omega
      have hbound := hmap_le alpha hbucket
      simp only [List.map_cons, List.prod_cons]
      omega

/-- **Observation 2.1 (Distinct-Row Bound via Schema Counting):**
Given a spanning column list `cols` of length `s` and an entry alphabet `alpha` containing all
entries of `M` on `cols`, any duplicate-free list of rows of `M` has length `<= alpha.length ^ s`. -/
theorem distinct_rows_le_of_span {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (cols : List (Fin n)) (hspan : forall j : Fin n, InSpan K (cols.map (colVec M)) (colVec M j))
    (alpha : List F) (halpha : forall i : Fin m, forall s, Membership.mem cols s -> Membership.mem (alpha) (M i s))
    (rowIdxs : List (Fin m)) (hnd : (rowIdxs.map (rowVec M)).Nodup) :
    rowIdxs.length <= alpha.length ^ cols.length := by
  letI := K.decEq
  letI := decEqVec K (m := n)
  let proj : Fin m -> List F := fun i => cols.map (fun s => M i s)
  have hinj : forall i1 i2, proj i1 = proj i2 -> rowVec M i1 = rowVec M i2 := by
    intro i1 i2 hp
    refine rowVec_eq_of_agree_on_basis K M cols hspan (fun s hs => ?_)
    clear hspan halpha hnd
    induction cols with
    | nil => cases hs
    | cons c cs ih =>
        simp only [proj, List.map_cons, List.cons.injEq] at hp
        rcases List.mem_cons.mp hs with rfl | hs'
        . exact hp.1
        . exact ih hp.2 hs'
  have hnd_proj : (rowIdxs.map proj).Nodup := by
    clear halpha
    induction rowIdxs with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd |-
        refine And.intro (fun hmem => hnd.1 ?_) (ih hnd.2)
        let (Exists.intro j (And.intro hj hp)) := List.mem_map.mp hmem
        exact List.mem_map.mpr (Exists.intro j (And.intro hj (hinj j i hp)))
  have hfa : forall r, Membership.mem (rowIdxs.map proj) r ->
      ListForall2 (fun x xs => Membership.mem xs x) r (List.replicate cols.length alpha) := by
    intro r hr
    let (Exists.intro i (And.intro _ hr_eq)) := List.mem_map.mp hr; subst hr_eq
    have hgo : forall (cs : List (Fin n)), (forall s, Membership.mem cs s -> Membership.mem (alpha) (M i s)) ->
        ListForall2 (fun x xs => Membership.mem xs x) (cs.map (fun s => M i s)) (List.replicate cs.length alpha) := by
      intro cs hcs
      induction cs with
      | nil => simp [ListForall2.nil]
      | cons c cs' ihc =>
          simp only [List.map_cons, List.length_cons, List.replicate_succ]
          exact ListForall2.cons (hcs c List.mem_cons_self)
            (ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx)))
    exact hgo cols (halpha i)
  have hle := nodup_forall2_length_le_prod (List.replicate cols.length alpha) (rowIdxs.map proj)
    hnd_proj hfa
  have hprod : ((List.replicate cols.length alpha).map List.length).prod = alpha.length ^ cols.length := by
    clear hle hfa hnd_proj hnd
    induction cols.length with
    | zero => simp
    | succ k _ => simp [List.replicate_succ, List.prod_cons, Nat.pow_succ, Nat.mul_comm]
  rw [List.length_map] at hle
  rw [hprod] at hle
  exact hle

/-- **Observation 2.1 (Ding & Kotlov 2006):**
A square `n x n` matrix `M` of rank `matRank K M <= r` has at most `(distinctEntries K M).length ^ r`
distinct rows. -/
theorem obs2_1_distinct_rows_le {F : Type} (K : FieldOps F) {n r : Nat} (M : Mat F n n)
    (hrk : matRank K M <= r) (rowIdxs : List (Fin n))
    (hnd : (rowIdxs.map (rowVec M)).Nodup) :
    rowIdxs.length <= (distinctEntries K M).length ^ r := by
  have h1 := distinct_rows_le_of_span K M (colBasis K M) (colBasis_spec K M).2.2
    (distinctEntries K M) (fun i s _ => mem_distinctEntries K M i s) rowIdxs hnd
  cases n with
  | zero =>
      cases rowIdxs with
      | nil => exact Nat.zero_le _
      | cons i _ => exact Fin.elim0 i
  | succ n' =>
      have hmem := mem_distinctEntries K M (Fin.mk (0) (Nat.succ_pos n')) (Fin.mk (0) (Nat.succ_pos n'))
      have hpos : 1 <= (distinctEntries K M).length := by
        cases hd : distinctEntries K M with
        | nil => rw [hd] at hmem; cases hmem
        | cons _ _ => simp
      have hpow : (distinctEntries K M).length ^ (colBasis K M).length <=
          (distinctEntries K M).length ^ r :=
        Nat.pow_le_pow_right hpos (by simpa [matRank] using hrk)
      exact Nat.le_trans h1 hpow

/-- **Observation 2.1 (Alphabet Bound):**
Any `m x n` matrix `M` of rank `<= r` with entries in `alpha` (`1 <= alpha.length`) has at most
`alpha.length ^ r` distinct rows. -/
theorem obs2_1_distinct_rows_le_alphabet {F : Type} (K : FieldOps F) {m n r : Nat}
    (M : Mat F m n) (hrk : matRank K M <= r) (alpha : List F)
    (halpha : forall i j, Membership.mem (alpha) (M i j)) (hpos : 1 <= alpha.length)
    (rowIdxs : List (Fin m)) (hnd : (rowIdxs.map (rowVec M)).Nodup) :
    rowIdxs.length <= alpha.length ^ r := by
  have h1 := distinct_rows_le_of_span K M (colBasis K M) (colBasis_spec K M).2.2
    alpha (fun i s _ => halpha i s) rowIdxs hnd
  have hpow : alpha.length ^ (colBasis K M).length <= alpha.length ^ r :=
    Nat.pow_le_pow_right hpos (by simpa [matRank] using hrk)
  exact Nat.le_trans h1 hpow


/-- A witness that `G : FinGraph n` is `m`-sprawling: obtained by replacing each vertex `x`
of a base graph `base` on `b <= m` vertices with a non-empty clique or independent set. -/
structure SprawlRep (m n : Nat) (G : FinGraph n) where
  b : Nat
  b_le : b <= m
  base : FinGraph b
  clique : Fin b -> Bool
  proj : Fin n -> Fin b
  surj : forall x : Fin b, exists i : Fin n, proj i = x
  adj_same : forall i j : Fin n, Ne i j -> proj i = proj j -> G.adj i j = clique (proj i)
  adj_diff : forall i j : Fin n, Ne (proj i) (proj j) -> G.adj i j = base.adj (proj i) (proj j)

/-- A graph `G : FinGraph n` is `m`-sprawling if it admits a `SprawlRep m n G`. -/
def IsSprawling (m : Nat) {n : Nat} (G : FinGraph n) : Prop :=
  Nonempty (SprawlRep m n G)

private def dedupRowIdxsAux {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    List (Fin m) -> List (Fin m)
  | [] => []
  | i :: is =>
      letI := decEqVec K (m := n)
      let rest := dedupRowIdxsAux K M is
      if Membership.mem (rest.map (rowVec M)) (rowVec M i) then rest else i :: rest

private theorem dedupRowIdxsAux_nodup {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall is : List (Fin m), ((dedupRowIdxsAux K M is).map (rowVec M)).Nodup
  | [] => List.nodup_nil
  | i :: is => by
      letI := decEqVec K (m := n)
      dsimp only [dedupRowIdxsAux]
      by_cases hmem : Membership.mem ((dedupRowIdxsAux K M is).map (rowVec M)) (rowVec M i)
      . have hif : (if Membership.mem ((dedupRowIdxsAux K M is).map (rowVec M)) (rowVec M i)
            then dedupRowIdxsAux K M is else i :: dedupRowIdxsAux K M is) =
            dedupRowIdxsAux K M is := by simp [hmem]
        rw [hif]; exact dedupRowIdxsAux_nodup K M is
      . have hif : (if Membership.mem ((dedupRowIdxsAux K M is).map (rowVec M)) (rowVec M i)
            then dedupRowIdxsAux K M is else i :: dedupRowIdxsAux K M is) =
            i :: dedupRowIdxsAux K M is := by simp [hmem]
        rw [hif, List.map_cons, List.nodup_cons]
        exact And.intro hmem (dedupRowIdxsAux_nodup K M is)

private theorem dedupRowIdxsAux_cover {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall (is : List (Fin m)) (v : Fin m), Membership.mem is v ->
      exists r, Membership.mem (dedupRowIdxsAux K M is) r /\ rowVec M v = rowVec M r
  | [], _, hv => False.elim (List.not_mem_nil hv)
  | i :: is, v, hv => by
      letI := decEqVec K (m := n)
      dsimp only [dedupRowIdxsAux]
      rcases List.mem_cons.mp hv with rfl | hv'
      . by_cases hmem : Membership.mem ((dedupRowIdxsAux K M is).map (rowVec M)) (rowVec M v)
        . simp only [eq_true hmem, ite_true]
          let (Exists.intro r (And.intro hr heq)) := List.mem_map.mp hmem
          exact Exists.intro r (And.intro hr heq.symm)
        . simp only [eq_false hmem, ite_false]
          exact Exists.intro v (And.intro List.mem_cons_self rfl)
      . let (Exists.intro r (And.intro hr heq)) := dedupRowIdxsAux_cover K M is v hv'
        by_cases hmem : Membership.mem ((dedupRowIdxsAux K M is).map (rowVec M)) (rowVec M i)
        . simp only [eq_true hmem, ite_true]; exact Exists.intro r (And.intro hr heq)
        . simp only [eq_false hmem, ite_false]; exact Exists.intro r (And.intro (List.mem_cons_of_mem _ hr) heq)

private def findRowIdx {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (v : Fin m) : (rs : List (Fin m)) -> (exists r, Membership.mem rs r /\ rowVec M v = rowVec M r) -> Fin rs.length
  | [], h => False.elim (by let (Exists.intro _ (And.intro hmem _)) := h; cases hmem)
  | r :: rs, h =>
      letI := decEqVec K (m := n)
      if heq : rowVec M v = rowVec M r then (Fin.mk (0) (Nat.succ_pos _))
      else
        let idx := findRowIdx K M v rs (by
          let (Exists.intro r' (And.intro hr' heq')) := h
          rcases List.mem_cons.mp hr' with rfl | hr''
          . exact False.elim (heq heq')
          . exact Exists.intro r' (And.intro hr'' heq'))
        (Fin.mk (idx.val + 1) (Nat.succ_lt_succ idx.isLt))

private theorem findRowIdx_spec {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (v : Fin m) : forall (rs : List (Fin m)) (h : exists r, Membership.mem rs r /\ rowVec M v = rowVec M r),
      rowVec M v = rowVec M (rs[(findRowIdx K M v rs h).val]'(findRowIdx K M v rs h).isLt)
  | [], h => False.elim (by let (Exists.intro _ (And.intro hmem _)) := h; cases hmem)
  | r :: rs, h => by
      letI := decEqVec K (m := n)
      dsimp only [findRowIdx]
      by_cases heq : rowVec M v = rowVec M r
      . simp only [eq_true heq, dite_true]; exact heq
      . simp only [eq_false heq, dite_false]; exact findRowIdx_spec K M v rs _

private theorem nodup_getElem_inj {alpha_T : Type} :
    forall {xs : List alpha_T}, xs.Nodup -> forall (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj -> i = j
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, _ + 1, _, _, heq => by
      rw [List.nodup_cons] at hnd
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hnd.1 (by rw [heq]; exact List.getElem_mem _))
  | _ :: _, hnd, _ + 1, 0, _, _, heq => by
      rw [List.nodup_cons] at hnd
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hnd.1 (by rw [<- heq]; exact List.getElem_mem _))
  | _ :: _, hnd, i + 1, j + 1, _, _, heq => by
      rw [List.nodup_cons] at hnd
      dsimp only [List.getElem_cons_succ] at heq
      exact congrArg (fun k => k + 1) (nodup_getElem_inj hnd.2 i j _ _ heq)

private theorem findRowIdx_surj {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n)
    (rs : List (Fin m)) (hAll : forall v : Fin m, exists r, Membership.mem rs r /\ rowVec M v = rowVec M r)
    (hnd : (rs.map (rowVec M)).Nodup) (x : Fin rs.length) :
    exists v : Fin m, findRowIdx K M v rs (hAll v) = x := by
  let v := rs[x.val]'x.isLt
  have hspec := findRowIdx_spec K M v rs (hAll v)
  refine Exists.intro v ?_
  apply Fin.ext
  have hmap : (rs.map (rowVec M))[(findRowIdx K M v rs (hAll v)).val]'(by
      rw [List.length_map]; exact (findRowIdx K M v rs (hAll v)).isLt) =
      (rs.map (rowVec M))[x.val]'(by rw [List.length_map]; exact x.isLt) := by
    rw [List.getElem_map, List.getElem_map]
    exact hspec.symm
  exact nodup_getElem_inj hnd _ _ _ _ hmap

private theorem dedupRowIdxsAux_subset {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n) :
    forall is : List (Fin m), forall r, Membership.mem (dedupRowIdxsAux K M is) r -> Membership.mem is r
  | [], _, hr => False.elim (List.not_mem_nil hr)
  | i :: is, r, hr => by
      letI := decEqVec K (m := n)
      dsimp only [dedupRowIdxsAux] at hr
      by_cases hmem : Membership.mem ((dedupRowIdxsAux K M is).map (rowVec M)) (rowVec M i)
      . simp only [eq_true hmem, ite_true] at hr
        exact List.mem_cons_of_mem _ (dedupRowIdxsAux_subset K M is r hr)
      . simp only [eq_false hmem, ite_false] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        . exact List.mem_cons_self
        . exact List.mem_cons_of_mem _ (dedupRowIdxsAux_subset K M is r hr')

/-- **Corollary 2.2 (Part 1, Ding & Kotlov 2006):**
If `c(Mk) <= c` and every matrix in `Mk` has rank `<= k`, then every graph `G  in  G_k` is
`c ^ k`-sprawling. -/
theorem cor2_2_gk_sprawling {c k : Nat} {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    {n : Nat} {G : FinGraph n} (hG : InGraphClass Mk G) :
    IsSprawling (c ^ k) G := by
  let (Exists.intro e (And.intro he (Exists.intro H (And.intro (Nonempty.intro iso) hrep)))) := hG
  let K := e.inst
  let M := e.M
  letI := K.decEq
  let rs := dedupRowIdxsAux K M (List.finRange n)
  have hrs_nd : (rs.map (rowVec M)).Nodup := dedupRowIdxsAux_nodup K M _
  have hobs := obs2_1_distinct_rows_le K M (hrk n e he) rs hrs_nd
  have hc_le : (distinctEntries K M).length <= c := hc n e he
  have hpow : (distinctEntries K M).length ^ k <= c ^ k := Nat.pow_le_pow_left hc_le k
  have hb_le : rs.length <= c ^ k := Nat.le_trans hobs hpow
  have hAll : forall v : Fin n, exists r, Membership.mem rs r /\ rowVec M v = rowVec M r :=
    fun v => dedupRowIdxsAux_cover K M (List.finRange n) v (List.mem_finRange v)
  let projH : Fin n -> Fin rs.length := fun v => findRowIdx K M v rs (hAll v)
  let repV : Fin rs.length -> Fin n := fun x => rs[x.val]'x.isLt
  have hrow_eq : forall v : Fin n, rowVec M v = rowVec M (repV (projH v)) :=
    fun v => findRowIdx_spec K M v rs (hAll v)
  let base : FinGraph rs.length :=
    { adj := fun x y => decide (Ne x y /\ Ne (M (repV x) (repV y)) K.zero)
      symm := fun x y => by
        by_cases hxy : x = y
        . subst hxy; simp
        . have hyx : Ne y x := Ne.symm hxy
          have hsym := e.symm (repV x) (repV y)
          change decide (Ne x y /\ Ne (M (repV x) (repV y)) K.zero) =
            decide (Ne y x /\ Ne (M (repV y) (repV x)) K.zero)
          rw [show M (repV x) (repV y) = M (repV y) (repV x) from hsym]
          simp [hxy, hyx]
      loopless := fun x => by simp }
  let clique : Fin rs.length -> Bool := fun x => decide (Ne (M (repV x) (repV x)) K.zero)
  refine Nonempty.intro {
    b := rs.length
    b_le := hb_le
    base := base
    clique := clique
    proj := fun i => projH (iso.toFun i)
    surj := fun x => by
      let (Exists.intro v hv) := findRowIdx_surj K M rs hAll hrs_nd x
      exact Exists.intro (iso.invFun v) (by rw [iso.right_inv]; exact hv)
    adj_same := fun i j hij hproj => by
      have hf_ne : Ne (iso.toFun i) (iso.toFun j) := fun heq => by
        have := congrArg iso.invFun heq
        rw [iso.left_inv, iso.left_inv] at this
        exact hij this
      have hadj : G.adj i j = H.adj (iso.toFun i) (iso.toFun j) := (iso.map_adj i j).symm
      rw [hadj]
      have hm1 : M (iso.toFun i) (iso.toFun j) = M (repV (projH (iso.toFun i))) (iso.toFun j) :=
        congrFun (hrow_eq (iso.toFun i)) (iso.toFun j)
      have hm2 : M (repV (projH (iso.toFun i))) (iso.toFun j) =
          M (iso.toFun j) (repV (projH (iso.toFun i))) := e.symm _ _
      have hm3 : M (iso.toFun j) (repV (projH (iso.toFun i))) =
          M (repV (projH (iso.toFun j))) (repV (projH (iso.toFun i))) :=
        congrFun (hrow_eq (iso.toFun j)) _
      have hM_eq : M (iso.toFun i) (iso.toFun j) =
          M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun i))) := by
        rw [hm1, hm2, hm3, <- hproj]
      have hiff := represents_adj_true_iff hrep hf_ne
      change Ne (M (iso.toFun i) (iso.toFun j)) K.zero <-> H.adj (iso.toFun i) (iso.toFun j) = true at hiff
      rw [hM_eq] at hiff
      cases hc : clique (projH (iso.toFun i)) with
      | true =>
          have hnz : Ne (M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun i)))) K.zero := by
            dsimp only [clique] at hc; exact of_decide_eq_true hc
          exact hiff.mp hnz
      | false =>
          have hz : M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun i))) = K.zero := by
            dsimp only [clique] at hc
            by_cases hnz : M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun i))) = K.zero
            . exact hnz
            . exfalso
              have ht : decide (Ne (M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun i)))) K.zero) = true :=
                decide_eq_true hnz
              rw [ht] at hc; cases hc
          cases hadjH : H.adj (iso.toFun i) (iso.toFun j) with
          | false => rfl
          | true => exact False.elim ((hiff.mpr hadjH) hz)
    adj_diff := fun i j hproj => by
      have hf_ne : Ne (iso.toFun i) (iso.toFun j) := fun heq => hproj (congrArg projH heq)
      have hadj : G.adj i j = H.adj (iso.toFun i) (iso.toFun j) := (iso.map_adj i j).symm
      rw [hadj]
      have hm1 : M (iso.toFun i) (iso.toFun j) = M (repV (projH (iso.toFun i))) (iso.toFun j) :=
        congrFun (hrow_eq (iso.toFun i)) (iso.toFun j)
      have hm2 : M (repV (projH (iso.toFun i))) (iso.toFun j) =
          M (iso.toFun j) (repV (projH (iso.toFun i))) := e.symm _ _
      have hm3 : M (iso.toFun j) (repV (projH (iso.toFun i))) =
          M (repV (projH (iso.toFun j))) (repV (projH (iso.toFun i))) :=
        congrFun (hrow_eq (iso.toFun j)) _
      have hM_eq : M (iso.toFun i) (iso.toFun j) =
          M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun j))) := by
        rw [hm1, hm2, hm3]; exact e.symm _ _
      have hiff := represents_adj_true_iff hrep hf_ne
      change Ne (M (iso.toFun i) (iso.toFun j)) K.zero <-> H.adj (iso.toFun i) (iso.toFun j) = true at hiff
      rw [hM_eq] at hiff
      cases hb : base.adj (projH (iso.toFun i)) (projH (iso.toFun j)) with
      | true =>
          have hnz : Ne (M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun j)))) K.zero := by
            dsimp only [base] at hb
            exact (of_decide_eq_true hb).2
          exact hiff.mp hnz
      | false =>
          have hz : M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun j))) = K.zero := by
            dsimp only [base] at hb
            by_cases hnz : M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun j))) = K.zero
            . exact hnz
            . exfalso
              have ht : decide (Ne (projH (iso.toFun i)) (projH (iso.toFun j)) /\
                  Ne (M (repV (projH (iso.toFun i))) (repV (projH (iso.toFun j)))) K.zero) = true :=
                decide_eq_true (And.intro hproj hnz)
              rw [ht] at hb; cases hb
          cases hadjH : H.adj (iso.toFun i) (iso.toFun j) with
          | false => rfl
          | true => exact False.elim ((hiff.mpr hadjH) hz) }

private theorem nodup_pair_flatMap {alpha_T : Type} :
    forall (xs : List alpha_T), xs.Nodup ->
      (xs.flatMap (fun x => [(x, false), (x, true)])).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr (And.intro ?_ (And.intro (nodup_pair_flatMap xs hnd.2) (fun a ha b hb => ?_)))
      . simp
      . intro heq
        subst heq
        have hb' : Membership.mem (xs) (a.1) := by
          let (Exists.intro y (And.intro hy hya)) := List.mem_flatMap.mp hb
          simp only [List.mem_cons] at hya
          rcases hya with rfl | rfl | hnil
          . exact hy
          . exact hy
          . cases hnil
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | hnil
        . exact hnd.1 hb'
        . exact hnd.1 hb'
        . cases hnil

private def findPairIdx {alpha_T : Type} [DecidableEq alpha_T] (x : alpha_T) :
    (xs : List alpha_T) -> Membership.mem xs x -> Fin xs.length
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h =>
      if heq : x = y then (Fin.mk (0) (Nat.succ_pos _))
      else
        let idx := findPairIdx x ys ((List.mem_cons.mp h).resolve_left heq)
        (Fin.mk (idx.val + 1) (Nat.succ_lt_succ idx.isLt))

private theorem findPairIdx_spec {alpha_T : Type} [DecidableEq alpha_T] (x : alpha_T) :
    forall (xs : List alpha_T) (h : Membership.mem (xs) (x)),
      xs[(findPairIdx x xs h).val]'(findPairIdx x xs h).isLt = x
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h => by
      dsimp only [findPairIdx]
      by_cases heq : x = y
      . simp only [eq_true heq, dite_true]; exact heq.symm
      . simp only [eq_false heq, dite_false]; exact findPairIdx_spec x ys _

/-- **Corollary 2.2 (Part 2, Constructive Split Bound):**
Every `k`-critical graph `G` is `(2 * c ^ k + 1)`-sprawling (refining the paper's `c ^ k + 1`
claim unconditionally, since inserting one vertex back into a `c ^ k`-sprawling subgraph can
split each existing twin class into at most two sub-classes). -/
theorem cor2_2_k_critical_sprawling {c k : Nat} {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k)
    {n : Nat} {G : FinGraph n} (hcrit : IsKCritical Mk G) :
    IsSprawling (2 * c ^ k + 1) G := by
  cases n with
  | zero =>
      exact Nonempty.intro {
        b := 0
        b_le := Nat.zero_le _
        base := FinGraph.mk (fun x _ => Fin.elim0 x) (fun x _ => Fin.elim0 x) (fun x => Fin.elim0 x)
        clique := fun x => Fin.elim0 x
        proj := fun x => Fin.elim0 x
        surj := fun x => Fin.elim0 x
        adj_same := fun x _ => Fin.elim0 x
        adj_diff := fun x _ => Fin.elim0 x }
  | succ n' =>
      let v : Fin (n' + 1) := (Fin.mk (n') (Nat.lt_succ_self n'))
      let (Nonempty.intro sp) := cor2_2_gk_sprawling hc hrk (isKCritical_delVertex_in hcrit v)
      let allPairs : List (Prod (Fin sp.b) Bool) :=
        (List.finRange sp.b).flatMap (fun x => [(x, false), (x, true)])
      let tagOf : Fin n' -> Prod (Fin sp.b) Bool :=
        fun i => (sp.proj i, G.adj (finSuccAbove v i) v)
      let activePairs : List (Prod (Fin sp.b) Bool) :=
        allPairs.filter (fun p => (List.finRange n').any (fun i => tagOf i == p))
      have hact_nd : activePairs.Nodup :=
        nodup_filter _ (nodup_pair_flatMap (List.finRange sp.b) (List.nodup_finRange sp.b))
      have hall_len : allPairs.length = 2 * sp.b := by
        dsimp only [allPairs]
        have hlen : forall xs : List (Fin sp.b),
            (xs.flatMap (fun x => [(x, false), (x, true)])).length = 2 * xs.length := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih => simp [List.flatMap_cons, ih]; omega
        rw [hlen, List.length_finRange]
      have hact_le : activePairs.length <= 2 * c ^ k := by
        have h1 : activePairs.length <= allPairs.length := List.length_filter_le _ allPairs
        rw [hall_len] at h1
        have h2 := sp.b_le
        omega
      have htag_mem : forall i : Fin n', Membership.mem (activePairs) (tagOf i) := fun i => by
        dsimp only [activePairs]
        refine List.mem_filter.mpr (And.intro ?_ ?_)
        . dsimp only [allPairs]
          refine List.mem_flatMap.mpr (Exists.intro (sp.proj i) (And.intro (List.mem_finRange _) ?_))
          cases G.adj (finSuccAbove v i) v <;> simp [tagOf]
        . exact List.any_eq_true.mpr (Exists.intro i (And.intro (List.mem_finRange i) (by simp)))
      have hact_wit : forall p, Membership.mem activePairs p -> exists i : Fin n', tagOf i = p := fun p hp => by
        have hf := List.mem_filter.mp hp
        let (Exists.intro i (And.intro _ hi)) := List.any_eq_true.mp hf.2
        exact Exists.intro i (beq_iff_eq.mp hi)
      let b' := activePairs.length + 1
      have hsucc_inv : forall (i : Fin (n' + 1)) (hi : i.val < n'),
          finSuccAbove v (Fin.mk (i.val) (hi)) = i := fun i hi => by
        apply Fin.ext; dsimp only [finSuccAbove]
        have hlt : ((Fin.mk (i.val) (hi)) : Fin n').val < v.val := hi
        simp [hlt]
      have hsucc_lt : forall i : Fin n', finSuccAbove v i = (Fin.mk (i.val) (Nat.lt_succ_of_lt i.isLt)) := fun i => by
        apply Fin.ext; dsimp only [finSuccAbove]
        have hlt : i.val < v.val := i.isLt
        simp [hlt]
      let proj' : Fin (n' + 1) -> Fin b' := fun i =>
        if hi : i.val < n' then
          let idx := findPairIdx (tagOf (Fin.mk (i.val) (hi))) activePairs (htag_mem (Fin.mk (i.val) (hi)))
          (Fin.mk (idx.val) (Nat.lt_succ_of_lt idx.isLt))
        else (Fin.mk (activePairs.length) (Nat.lt_succ_self _))
      have hproj_lt : forall (i : Fin (n' + 1)) (hi : i.val < n'), (proj' i).val < activePairs.length :=
        fun i hi => by
          dsimp only [proj']; simp only [eq_true hi, dite_true]
          exact (findPairIdx (tagOf (Fin.mk (i.val) (hi))) activePairs (htag_mem (Fin.mk (i.val) (hi)))).isLt
      have hproj_val : forall (i : Fin (n' + 1)) (hi : i.val < n'),
          activePairs[(proj' i).val]'(hproj_lt i hi) = tagOf (Fin.mk (i.val) (hi)) := fun i hi => by
        dsimp only [proj']; simp only [eq_true hi, dite_true]
        exact findPairIdx_spec (tagOf (Fin.mk (i.val) (hi))) activePairs (htag_mem (Fin.mk (i.val) (hi)))
      let clique' : Fin b' -> Bool := fun x =>
        if hx : x.val < activePairs.length then
          sp.clique (activePairs[x.val]'hx).1
        else false
      let base' : FinGraph b' :=
        { adj := fun x y =>
            if hx : x.val < activePairs.length then
              let px := activePairs[x.val]'hx
              if hy : y.val < activePairs.length then
                let py := activePairs[y.val]'hy
                if px.1 == py.1 then (if x == y then false else sp.clique px.1)
                else sp.base.adj px.1 py.1
              else px.2
            else
              if hy : y.val < activePairs.length then (activePairs[y.val]'hy).2
              else false
          symm := fun x y => by
            by_cases hx : x.val < activePairs.length
            . by_cases hy : y.val < activePairs.length
              . simp only [eq_true hx, eq_true hy, dite_true]
                let px := activePairs[x.val]'hx
                let py := activePairs[y.val]'hy
                change (if px.1 == py.1 then (if x == y then false else sp.clique px.1)
                    else sp.base.adj px.1 py.1) =
                  (if py.1 == px.1 then (if y == x then false else sp.clique py.1)
                    else sp.base.adj py.1 px.1)
                by_cases h1 : px.1 = py.1
                . have h1t : (px.1 == py.1) = true := beq_iff_eq.mpr h1
                  have h2t : (py.1 == px.1) = true := beq_iff_eq.mpr h1.symm
                  simp only [h1t, h2t, ite_true]
                  by_cases hxy : x = y
                  . subst hxy; simp
                  . have hne1 : (x == y) = false := beq_false_of_ne hxy
                    have hne2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
                    simp only [hne1, hne2, Bool.false_eq_true, ite_false, h1]
                . have h1f : (px.1 == py.1) = false := beq_false_of_ne h1
                  have h2f : (py.1 == px.1) = false := beq_false_of_ne (Ne.symm h1)
                  simp only [h1f, h2f, Bool.false_eq_true, ite_false]
                  exact sp.base.symm _ _
              . simp only [eq_true hx, eq_false hy, dite_true, dite_false]
            . by_cases hy : y.val < activePairs.length
              . simp only [eq_false hx, eq_true hy, dite_true, dite_false]
              . simp only [eq_false hx, eq_false hy, dite_false]
          loopless := fun x => by
            by_cases hx : x.val < activePairs.length
            . simp only [eq_true hx, dite_true]
              have heq : (activePairs[x.val].1 == activePairs[x.val].1) = true := beq_self_eq_true _
              simp only [heq, ite_true, beq_self_eq_true]
            . simp only [eq_false hx, dite_false] }
      refine Nonempty.intro {
        b := b'
        b_le := by dsimp only [b']; omega
        base := base'
        clique := clique'
        proj := proj'
        surj := fun x => by
          by_cases hx : x.val < activePairs.length
          . let (Exists.intro i hi) := hact_wit (activePairs[x.val]'hx) (List.getElem_mem _)
            refine Exists.intro (finSuccAbove v i) ?_
            rw [hsucc_lt i]
            have hlt : ((Fin.mk (i.val) (Nat.lt_succ_of_lt i.isLt)) : Fin (n' + 1)).val < n' := i.isLt
            have hv := hproj_val (Fin.mk (i.val) (Nat.lt_succ_of_lt i.isLt)) hlt
            rw [hi] at hv
            apply Fin.ext
            exact nodup_getElem_inj hact_nd _ _ _ _ hv
          . refine Exists.intro v ?_
            dsimp only [proj']
            have hnot : Not (v.val < n') := Nat.lt_irrefl n'
            simp only [eq_false hnot, dite_false]
            apply Fin.ext; dsimp only; omega
        adj_same := fun i j hij hproj => by
          by_cases hi : i.val < n'
          . by_cases hj : j.val < n'
            . have hpi := hproj_val i hi
              have hpj := hproj_val j hj
              have htag_eq : tagOf (Fin.mk (i.val) (hi)) = tagOf (Fin.mk (j.val) (hj)) := by
                rw [<- hpi, <- hpj]; simp only [hproj]
              have hsp_eq : sp.proj (Fin.mk (i.val) (hi)) = sp.proj (Fin.mk (j.val) (hj)) :=
                congrArg Prod.fst htag_eq
              have hij' : Ne ((Fin.mk i.val hi) : Fin n') (Fin.mk j.val hj) := fun heq =>
                hij (Fin.ext (@congrArg (Fin n') Nat _ _ Fin.val heq))
              have hadj : G.adj i j = (delVertex G v).adj (Fin.mk (i.val) (hi)) (Fin.mk (j.val) (hj)) := by
                dsimp only [delVertex]; rw [hsucc_inv i hi, hsucc_inv j hj]
              rw [hadj, sp.adj_same _ _ hij' hsp_eq]
              dsimp only [clique']
              simp only [eq_true (hproj_lt i hi), dite_true]
              rw [hpi]
            . exfalso
              have hlt := hproj_lt i hi
              rw [hproj] at hlt
              dsimp only [proj'] at hlt
              simp only [eq_false hj, dite_false] at hlt
              exact Nat.lt_irrefl _ hlt
          . have hiv : i = v := Fin.ext (by have := i.isLt; dsimp only [v]; omega)
            by_cases hj : j.val < n'
            . exfalso
              have hlt := hproj_lt j hj
              rw [<- hproj] at hlt
              dsimp only [proj'] at hlt
              simp only [eq_false hi, dite_false] at hlt
              exact Nat.lt_irrefl _ hlt
            . exact False.elim (hij (hiv.trans (Fin.ext (by have := j.isLt; dsimp only [v]; omega))))
        adj_diff := fun i j hproj => by
          by_cases hi : i.val < n'
          . by_cases hj : j.val < n'
            . have hpi := hproj_val i hi
              have hpj := hproj_val j hj
              have hij' : Ne ((Fin.mk i.val hi) : Fin n') (Fin.mk j.val hj) := fun heq =>
                hproj (congrArg proj' (Fin.ext (@congrArg (Fin n') Nat _ _ Fin.val heq)))
              have hadj : G.adj i j = (delVertex G v).adj (Fin.mk (i.val) (hi)) (Fin.mk (j.val) (hj)) := by
                dsimp only [delVertex]; rw [hsucc_inv i hi, hsucc_inv j hj]
              dsimp only [base']
              simp only [eq_true (hproj_lt i hi), eq_true (hproj_lt j hj), dite_true]
              rw [hpi, hpj]
              dsimp only [tagOf]
              by_cases hsp_eq : sp.proj (Fin.mk (i.val) (hi)) = sp.proj (Fin.mk (j.val) (hj))
              . have ht : (sp.proj (Fin.mk (i.val) (hi)) == sp.proj (Fin.mk (j.val) (hj))) = true :=
                  beq_iff_eq.mpr hsp_eq
                have hne : (proj' i == proj' j) = false := beq_false_of_ne hproj
                simp only [ht, hne, Bool.false_eq_true, ite_true, ite_false]
                rw [hadj, sp.adj_same _ _ hij' hsp_eq]
              . have hf : (sp.proj (Fin.mk (i.val) (hi)) == sp.proj (Fin.mk (j.val) (hj))) = false :=
                  beq_false_of_ne hsp_eq
                simp only [hf, Bool.false_eq_true, ite_false]
                rw [hadj, sp.adj_diff _ _ hsp_eq]
            . have hjv : j = v := Fin.ext (by have := j.isLt; dsimp only [v]; omega)
              have hnot_j : Not ((proj' j).val < activePairs.length) := by
                dsimp only [proj']; simp only [eq_false hj, dite_false]; exact Nat.lt_irrefl _
              dsimp only [base']
              simp only [eq_true (hproj_lt i hi), eq_false hnot_j, dite_true, dite_false]
              rw [hproj_val i hi]
              dsimp only [tagOf]
              rw [hsucc_inv i hi, hjv]
          . have hiv : i = v := Fin.ext (by have := i.isLt; dsimp only [v]; omega)
            by_cases hj : j.val < n'
            . have hnot_i : Not ((proj' i).val < activePairs.length) := by
                dsimp only [proj']; simp only [eq_false hi, dite_false]; exact Nat.lt_irrefl _
              dsimp only [base']
              simp only [eq_false hnot_i, eq_true (hproj_lt j hj), dite_true, dite_false]
              rw [hproj_val j hj]
              dsimp only [tagOf]
              rw [hsucc_inv j hj, hiv, G.symm v j]
            . exfalso; exact hproj (congrArg proj' (hiv.trans (Fin.ext (by have := j.isLt; dsimp only [v]; omega)))) }


/-! ## Section 4: Monotone Subsequences, Lemma 2.3, Corollary 2.4, and Theorem 2.5 -/

/-- Elementary `Nat` subsequence theorem: every sequence `s : Nat -> Nat` admits a monotone
non-decreasing infinite subsequence. -/
theorem nat_monotone_subseq (s : Nat -> Nat) :
    exists sub : Nat -> Nat, (forall i j : Nat, i < j -> sub i < sub j) /\
      forall i j : Nat, i <= j -> s (sub i) <= s (sub j) := by
  by_cases hterm : forall N : Nat, exists i : Nat, N <= i /\ forall j : Nat, i < j -> s j < s i
  . exfalso
    let Peak := { i : Nat // forall j : Nat, i < j -> s j < s i }
    let nextPeak : Nat -> Peak := fun N =>
      let h := hterm N
      Subtype.mk (Classical.choose h) (Classical.choose_spec h).2
    let p : Nat -> Peak := Nat.rec (nextPeak 0) (fun _ prev => nextPeak (prev.1 + 1))
    have hp_inc : forall k : Nat, (p k).1 < (p (k + 1)).1 := fun k =>
      (Classical.choose_spec (hterm ((p k).1 + 1))).1
    have hp_dec : forall k : Nat, s (p (k + 1)).1 < s (p k).1 := fun k =>
      (p k).2 (p (k + 1)).1 (hp_inc k)
    have hbound : forall k : Nat, s (p k).1 + k <= s (p 0).1 := by
      intro k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => have := hp_dec k; omega
    have hbad := hbound (s (p 0).1 + 1)
    omega
  . have hgood : exists N : Nat, forall i : Nat, N <= i -> exists j : Nat, i < j /\ s i <= s j :=
      Classical.byContradiction fun hneg => hterm fun N =>
        Classical.byContradiction fun hno => hneg (Exists.intro N (fun i hi =>
          Classical.byContradiction fun hbad => hno (Exists.intro i (And.intro hi (fun j hj =>
            Classical.byContradiction fun hge => hbad (Exists.intro j (And.intro hj (Nat.le_of_not_lt hge))))))))
    let (Exists.intro N hN) := hgood
    let step : { i : Nat // N <= i } -> { j : Nat // N <= j } := fun (Subtype.mk i hi) =>
      let h := hN i hi
      let j := Classical.choose h
      have hj := Classical.choose_spec h
      Subtype.mk j (Nat.le_trans hi (Nat.le_of_lt hj.1))
    let seq : Nat -> { i : Nat // N <= i } :=
      Nat.rec (Subtype.mk N (Nat.le_refl N)) (fun _ cur => step cur)
    let sub : Nat -> Nat := fun k => (seq k).1
    have hstep_lt : forall k : Nat, sub k < sub (k + 1) := fun k =>
      (Classical.choose_spec (hN (seq k).1 (seq k).2)).1
    have hstep_le : forall k : Nat, s (sub k) <= s (sub (k + 1)) := fun k =>
      (Classical.choose_spec (hN (seq k).1 (seq k).2)).2
    refine Exists.intro sub (And.intro (fun i j hij => ?_) (fun i j hij => ?_))
    . have hadd : forall d : Nat, sub i < sub (i + d + 1) := by
        intro d
        induction d with
        | zero => exact hstep_lt i
        | succ d ih => exact Nat.lt_trans ih (hstep_lt (i + d + 1))
      have hsub := hadd (j - i - 1)
      rwa [show i + (j - i - 1) + 1 = j from by omega] at hsub
    . have hadd : forall d : Nat, s (sub i) <= s (sub (i + d)) := by
        intro d
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih => exact Nat.le_trans ih (hstep_le (i + d))
      have hsub := hadd (j - i)
      rwa [show i + (j - i) = j from by omega] at hsub

/-- Every bounded sequence `s : Nat -> Nat` admits an infinite constant subsequence. -/
theorem eventually_const_of_bounded (s : Nat -> Nat) (B : Nat) (hb : forall i : Nat, s i <= B) :
    exists sub : Nat -> Nat, (forall i j : Nat, i < j -> sub i < sub j) /\
      forall k : Nat, s (sub k) = s (sub 0) := by
  let (Exists.intro sub0 (And.intro hinc0 hmono0)) := nat_monotone_subseq s
  have hconst_idx : exists i0 : Nat, forall k : Nat, s (sub0 (i0 + k)) = s (sub0 i0) := by
    refine Classical.byContradiction fun hno => ?_
    have hjump : forall i : Nat, exists k : Nat, s (sub0 i) < s (sub0 (i + k)) := by
      intro i
      refine Classical.byContradiction fun hle => ?_
      apply hno
      refine Exists.intro i (fun k => ?_)
      have h1 := hmono0 i (i + k) (Nat.le_add_right i k)
      have h2 : Not (s (sub0 i) < s (sub0 (i + k))) := fun hlt => hle (Exists.intro k hlt)
      omega
    let jump : Nat -> Nat :=
      Nat.rec 0 (fun _ cur => cur + Classical.choose (hjump cur))
    have hjump_val : forall r : Nat, r <= s (sub0 (jump r)) := by
      intro r
      induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
          have hspec := Classical.choose_spec (hjump (jump r))
          have hdef : jump (r + 1) = jump r + Classical.choose (hjump (jump r)) := rfl
          rw [hdef]
          omega
    have hbad := hjump_val (B + 1)
    have hbd := hb (sub0 (jump (B + 1)))
    omega
  let (Exists.intro i0 hi0) := hconst_idx
  refine Exists.intro (fun k => sub0 (i0 + k)) (And.intro (fun i j hij => hinc0 _ _ (by omega)) (fun k => by
    simpa using hi0 k))

/-- Multi-coordinate monotone subsequence lemma for finite tuples `Nat -> Fin b -> Nat`. -/
theorem tuple_monotone_subseq :
    forall (b : Nat) (f : Nat -> Fin b -> Nat),
      exists sub : Nat -> Nat, (forall i j : Nat, i < j -> sub i < sub j) /\
        forall i j : Nat, i <= j -> forall x : Fin b, f (sub i) x <= f (sub j) x
  | 0, _ => Exists.intro id (And.intro (fun _ _ h => h) (fun _ _ _ x => Fin.elim0 x))
  | b + 1, f => by
      let (Exists.intro sub1 (And.intro hinc1 hmono1)) :=
        tuple_monotone_subseq b (fun t (x : Fin b) => f t (Fin.mk (x.val) (Nat.lt_succ_of_lt x.isLt)))
      let (Exists.intro sub2 (And.intro hinc2 hmono2)) :=
        nat_monotone_subseq (fun t => f (sub1 t) (Fin.mk (b) (Nat.lt_succ_self b)))
      refine Exists.intro (fun k => sub1 (sub2 k)) (And.intro (fun i j hij => hinc1 _ _ (hinc2 _ _ hij))
        (fun i j hij x => ?_))
      by_cases hx : x.val < b
      . have hle : sub2 i <= sub2 j := by
          by_cases heq : i = j
          . subst heq; exact Nat.le_refl _
          . exact Nat.le_of_lt (hinc2 i j (by omega))
        exact hmono1 (sub2 i) (sub2 j) hle (Fin.mk (x.val) (hx))
      . have hxb : x = (Fin.mk (b) (Nat.lt_succ_self b)) :=
          Fin.ext (by have hlt := x.isLt; dsimp only; omega)
        rw [hxb]
        exact hmono2 i j hij

private def encodeBools : List Bool -> Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * encodeBools bs

private theorem encodeBools_bound : forall bs : List Bool, encodeBools bs < 2 ^ bs.length
  | [] => by simp [encodeBools]
  | b :: bs => by
      have ih := encodeBools_bound bs
      dsimp only [encodeBools]
      rw [List.length_cons, Nat.pow_succ]
      cases b
      . simp [Bool.false_eq_true]; omega
      . simp; omega

private theorem encodeBools_inj :
    forall {bs1 bs2 : List Bool}, bs1.length = bs2.length ->
      encodeBools bs1 = encodeBools bs2 -> bs1 = bs2
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | b1 :: bs1, b2 :: bs2, hlen, heq => by
      dsimp only [encodeBools] at heq
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp at heq |- <;> omega
      subst hb
      have hrest : encodeBools bs1 = encodeBools bs2 := by
        cases b1 <;> simp [Bool.false_eq_true] at heq <;> omega
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact congrArg (fun rest => b1 :: rest) (encodeBools_inj hlen hrest)

private theorem list_append_inj {alpha_T : Type} :
    forall {l1 l2 r1 r2 : List alpha_T}, l1 ++ r1 = l2 ++ r2 -> l1.length = l2.length -> l1 = l2 /\ r1 = r2
  | [], [], _, _, h, _ => And.intro rfl h
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | a :: l1, b :: l2, r1, r2, h, hlen => by
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih := list_append_inj h.2 hlen
      rw [h.1, ih.1]
      exact And.intro rfl ih.2

private theorem list_flatMap_eq_same_len {alpha_T beta_T : Type} (f g : alpha_T -> List beta_T) (L : Nat)
    (hf : forall x, (f x).length = L) (hg : forall x, (g x).length = L) :
    forall (xs : List alpha_T), xs.flatMap f = xs.flatMap g -> forall x, Membership.mem xs x -> f x = g x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: xs, heq, x, hx => by
      simp only [List.flatMap_cons] at heq
      have hlen : (f a).length = (g a).length := (hf a).trans (hg a).symm
      have hsplit := list_append_inj heq hlen
      rcases List.mem_cons.mp hx with rfl | hx'
      . exact hsplit.1
      . exact list_flatMap_eq_same_len f g L hf hg xs hsplit.2 x hx'

private theorem list_map_eq_mem {alpha_T beta_T : Type} (f g : alpha_T -> beta_T) :
    forall (xs : List alpha_T), xs.map f = xs.map g -> forall x, Membership.mem xs x -> f x = g x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: xs, heq, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at heq
      rcases List.mem_cons.mp hx with rfl | hx'
      . exact heq.1
      . exact list_map_eq_mem f g xs heq.2 x hx'

private def sprawlRowBools (m n : Nat) {G : FinGraph n} (sp : SprawlRep m n G) (i : Fin m) :
    List Bool :=
  (if hi : i.val < sp.b then sp.clique (Fin.mk (i.val) (hi)) else false) ::
  (List.finRange m).map (fun j =>
    if hi : i.val < sp.b then
      if hj : j.val < sp.b then sp.base.adj (Fin.mk (i.val) (hi)) (Fin.mk (j.val) (hj)) else false
    else false)

private theorem sprawlRowBools_len (m n : Nat) {G : FinGraph n} (sp : SprawlRep m n G)
    (i : Fin m) : (sprawlRowBools m n sp i).length = m + 1 := by
  simp [sprawlRowBools]

private def sprawlTemplateBools (m n : Nat) {G : FinGraph n} (sp : SprawlRep m n G) :
    List Bool :=
  (List.finRange m).flatMap (sprawlRowBools m n sp)

private theorem sprawlTemplateBools_len (m n : Nat) {G : FinGraph n} (sp : SprawlRep m n G) :
    (sprawlTemplateBools m n sp).length = m * (m + 1) := by
  dsimp only [sprawlTemplateBools]
  have hgo : forall xs : List (Fin m),
      (xs.flatMap (sprawlRowBools m n sp)).length = xs.length * (m + 1) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          sprawlRowBools_len, ih, Nat.succ_mul]
        omega
  rw [hgo, List.length_finRange]

private def encodeSprawlTemplate (m n : Nat) {G : FinGraph n} (sp : SprawlRep m n G) : Nat :=
  sp.b * (2 ^ (m * (m + 1))) + encodeBools (sprawlTemplateBools m n sp)

private theorem encodeSprawlTemplate_bound (m n : Nat) {G : FinGraph n} (sp : SprawlRep m n G) :
    encodeSprawlTemplate m n sp < (m + 1) * 2 ^ (m * (m + 1)) := by
  dsimp only [encodeSprawlTemplate]
  have hb := encodeBools_bound (sprawlTemplateBools m n sp)
  rw [sprawlTemplateBools_len] at hb
  have hmul : sp.b * 2 ^ (m * (m + 1)) <= m * 2 ^ (m * (m + 1)) :=
    Nat.mul_le_mul_right _ sp.b_le
  rw [Nat.succ_mul]
  omega

private theorem encodeSprawlTemplate_inj {m n1 n2 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2}
    {sp1 : SprawlRep m n1 G1} {sp2 : SprawlRep m n2 G2}
    (heq : encodeSprawlTemplate m n1 sp1 = encodeSprawlTemplate m n2 sp2) :
    exists hbeq : sp1.b = sp2.b,
      (forall x : Fin sp1.b, sp1.clique x = sp2.clique (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hbeq))) /\
      (forall x y : Fin sp1.b,
        sp1.base.adj x y = sp2.base.adj
          (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hbeq))
          (Fin.mk (y.val) (Nat.lt_of_lt_of_eq y.isLt hbeq))) := by
  dsimp only [encodeSprawlTemplate] at heq
  let P := 2 ^ (m * (m + 1))
  have hb1 : encodeBools (sprawlTemplateBools m n1 sp1) < P := by
    simpa [P, sprawlTemplateBools_len] using encodeBools_bound (sprawlTemplateBools m n1 sp1)
  have hb2 : encodeBools (sprawlTemplateBools m n2 sp2) < P := by
    simpa [P, sprawlTemplateBools_len] using encodeBools_bound (sprawlTemplateBools m n2 sp2)
  have hP : 0 < P := Nat.pow_pos (by omega)
  have hdiv : (sp1.b * P + encodeBools (sprawlTemplateBools m n1 sp1)) / P = sp1.b := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hb1, Nat.add_zero]
  have hdiv2 : (sp2.b * P + encodeBools (sprawlTemplateBools m n2 sp2)) / P = sp2.b := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hb2, Nat.add_zero]
  have hbeq : sp1.b = sp2.b := by rw [<- hdiv, heq, hdiv2]
  have hmod1 : (sp1.b * P + encodeBools (sprawlTemplateBools m n1 sp1)) % P =
      encodeBools (sprawlTemplateBools m n1 sp1) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1]
  have hmod2 : (sp2.b * P + encodeBools (sprawlTemplateBools m n2 sp2)) % P =
      encodeBools (sprawlTemplateBools m n2 sp2) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
  have hcode : encodeBools (sprawlTemplateBools m n1 sp1) =
      encodeBools (sprawlTemplateBools m n2 sp2) := by
    rw [<- hmod1, heq, hmod2]
  have hbools : sprawlTemplateBools m n1 sp1 = sprawlTemplateBools m n2 sp2 :=
    encodeBools_inj (by rw [sprawlTemplateBools_len, sprawlTemplateBools_len]) hcode
  have hrow : forall i : Fin m, sprawlRowBools m n1 sp1 i = sprawlRowBools m n2 sp2 i :=
    fun i => list_flatMap_eq_same_len (sprawlRowBools m n1 sp1) (sprawlRowBools m n2 sp2) (m + 1)
      (sprawlRowBools_len m n1 sp1) (sprawlRowBools_len m n2 sp2)
      (List.finRange m) hbools i (List.mem_finRange i)
  refine Exists.intro hbeq (And.intro (fun x => ?_) (fun x y => ?_))
  . have hx2 : x.val < sp2.b := by rw [<- hbeq]; exact x.isLt
    have hri := hrow (Fin.mk (x.val) (Nat.lt_of_lt_of_le x.isLt sp1.b_le))
    dsimp only [sprawlRowBools] at hri
    rw [List.cons.injEq] at hri
    have hc := hri.1
    simp [x.isLt, hx2] at hc
    exact hc
  . have hx2 : x.val < sp2.b := by rw [<- hbeq]; exact x.isLt
    have hy2 : y.val < sp2.b := by rw [<- hbeq]; exact y.isLt
    have hri := hrow (Fin.mk (x.val) (Nat.lt_of_lt_of_le x.isLt sp1.b_le))
    dsimp only [sprawlRowBools] at hri
    rw [List.cons.injEq] at hri
    have hcell := list_map_eq_mem _ _ (List.finRange m) hri.2
      (Fin.mk (y.val) (Nat.lt_of_lt_of_le y.isLt sp1.b_le)) (List.mem_finRange _)
    simp [x.isLt, y.isLt, hx2, hy2] at hcell
    exact hcell

private def sprawlFiber {m n : Nat} {G : FinGraph n} (sp : SprawlRep m n G) (x : Fin sp.b) :
    List (Fin n) :=
  (List.finRange n).filter (fun i => decide (sp.proj i = x))

private theorem mem_sprawlFiber {m n : Nat} {G : FinGraph n} (sp : SprawlRep m n G)
    (x : Fin sp.b) (i : Fin n) : Membership.mem (sprawlFiber sp x) i <-> sp.proj i = x := by
  simp [sprawlFiber]

private theorem nodup_sprawlFiber {m n : Nat} {G : FinGraph n} (sp : SprawlRep m n G)
    (x : Fin sp.b) : (sprawlFiber sp x).Nodup :=
  nodup_filter _ (List.nodup_finRange n)

private def memPos {alpha_T : Type} [DecidableEq alpha_T] (a : alpha_T) :
    (xs : List alpha_T) -> Membership.mem xs a -> Fin xs.length
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h =>
      if heq : a = x then (Fin.mk (0) (Nat.succ_pos _))
      else
        let r := memPos a xs ((List.mem_cons.mp h).resolve_left heq)
        (Fin.mk (r.val + 1) (Nat.succ_lt_succ r.isLt))

private theorem memPos_getElem {alpha_T : Type} [DecidableEq alpha_T] (a : alpha_T) :
    forall (xs : List alpha_T) (h : Membership.mem xs a), xs[(memPos a xs h).val]'(memPos a xs h).isLt = a
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
      dsimp only [memPos]
      by_cases heq : a = x
      . simp [heq, List.getElem_cons_zero]
      . simp [heq, List.getElem_cons_succ]
        exact memPos_getElem a xs _

private theorem getElem_fin_congr {alpha_T : Type} {xs ys : List alpha_T} (hxy : xs = ys)
    (i j : Nat) (hi : i < xs.length) (hj : j < ys.length)
    (hval : xs[i]'hi = ys[j]'hj) (hnd : xs.Nodup) : i = j := by
  subst hxy
  exact nodup_getElem_inj hnd i j hi hj hval

private theorem sprawl_induced_of_template_le {m n1 n2 : Nat}
    {G1 : FinGraph n1} {G2 : FinGraph n2} (sp1 : SprawlRep m n1 G1) (sp2 : SprawlRep m n2 G2)
    (hb : sp1.b = sp2.b)
    (hcq : forall x : Fin sp1.b, sp1.clique x = sp2.clique (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hb)))
    (hadj : forall x y : Fin sp1.b,
      sp1.base.adj x y = sp2.base.adj
        (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hb))
        (Fin.mk (y.val) (Nat.lt_of_lt_of_eq y.isLt hb)))
    (hcard : forall x : Fin sp1.b,
      (sprawlFiber sp1 x).length <= (sprawlFiber sp2 (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hb))).length) :
    HasInducedSubgraph G2 G1 := by
  let yOf : Fin sp1.b -> Fin sp2.b := fun x => (Fin.mk (x.val) (by rw [<- hb]; exact x.isLt))
  let pos : forall i : Fin n1, Fin (sprawlFiber sp1 (sp1.proj i)).length :=
    fun i => memPos i (sprawlFiber sp1 (sp1.proj i)) ((mem_sprawlFiber sp1 _ _).mpr rfl)
  let emb : Fin n1 -> Fin n2 := fun i =>
    (sprawlFiber sp2 (yOf (sp1.proj i)))[(pos i).val]'(
      Nat.lt_of_lt_of_le (pos i).isLt (hcard (sp1.proj i)))
  have hproj_emb : forall i : Fin n1, sp2.proj (emb i) = yOf (sp1.proj i) := fun i =>
    (mem_sprawlFiber sp2 _ _).mp (List.getElem_mem _)
  have hemb_inj : forall i j : Fin n1, emb i = emb j -> i = j := by
    intro i j heq
    have hy : yOf (sp1.proj i) = yOf (sp1.proj j) := by
      rw [<- hproj_emb i, <- hproj_emb j, heq]
    have hx : sp1.proj i = sp1.proj j := Fin.ext (@congrArg (Fin sp2.b) Nat _ _ Fin.val hy)
    have hL2 : sprawlFiber sp2 (yOf (sp1.proj i)) = sprawlFiber sp2 (yOf (sp1.proj j)) :=
      congrArg (sprawlFiber sp2) hy
    have hpos_eq : (pos i).val = (pos j).val :=
      getElem_fin_congr hL2 _ _ _ _ heq (nodup_sprawlFiber sp2 _)
    have hL1 : sprawlFiber sp1 (sp1.proj i) = sprawlFiber sp1 (sp1.proj j) :=
      congrArg (sprawlFiber sp1) hx
    have hi_el : (sprawlFiber sp1 (sp1.proj i))[(pos i).val]'(pos i).isLt = i :=
      memPos_getElem i _ _
    have hj_el : (sprawlFiber sp1 (sp1.proj j))[(pos j).val]'(pos j).isLt = j :=
      memPos_getElem j _ _
    rw [<- hi_el, <- hj_el]
    have hcast : forall {L1 L2 : List (Fin n1)} (hL : L1 = L2) (a b : Nat)
        (ha : a < L1.length) (hb' : b < L2.length), a = b -> L1[a]'ha = L2[b]'hb' := by
      intro L1 L2 hL a b ha hb' hab; subst hL; subst hab; rfl
    exact hcast hL1 _ _ _ _ hpos_eq
  refine Exists.intro emb (And.intro hemb_inj (fun i j => ?_))
  by_cases hij : i = j
  . subst hij; rw [G1.loopless, G2.loopless]
  . have hemb_ne : Ne (emb i) (emb j) := fun heq => hij (hemb_inj i j heq)
    by_cases hpx : sp1.proj i = sp1.proj j
    . have hpy : sp2.proj (emb i) = sp2.proj (emb j) := by
        rw [hproj_emb i, hproj_emb j, hpx]
      rw [sp1.adj_same i j hij hpx, sp2.adj_same (emb i) (emb j) hemb_ne hpy, hproj_emb i]
      exact hcq (sp1.proj i)
    . have hpy : Ne (sp2.proj (emb i)) (sp2.proj (emb j)) := by
        intro heq
        rw [hproj_emb i, hproj_emb j] at heq
        exact hpx (Fin.ext (@congrArg (Fin sp2.b) Nat _ _ Fin.val heq))
      rw [sp1.adj_diff i j hpx, sp2.adj_diff (emb i) (emb j) hpy, hproj_emb i, hproj_emb j]
      exact hadj (sp1.proj i) (sp1.proj j)

/-- **Lemma 2.3 (Ding & Kotlov 2006):**
Every infinite sequence of `m`-sprawling graphs contains an infinite ascending induced-subgraph
subsequence `G_{sub 0} <=_i G_{sub 1} <=_i ...`. -/
theorem lem2_3_sprawling_ascending (m : Nat) (seq : Nat -> Sigma (fun n : Nat => FinGraph n))
    (hsp : forall t : Nat, IsSprawling m (seq t).2) :
    exists sub : Nat -> Nat, (forall i j : Nat, i < j -> sub i < sub j) /\
      forall i j : Nat, i <= j -> HasInducedSubgraph (seq (sub j)).2 (seq (sub i)).2 := by
  let sp : forall t : Nat, SprawlRep m (seq t).1 (seq t).2 := fun t => Classical.choice (hsp t)
  let B := (m + 1) * 2 ^ (m * (m + 1))
  let (Exists.intro sub1 (And.intro hinc1 hconst1)) := eventually_const_of_bounded
    (fun t => encodeSprawlTemplate m (seq t).1 (sp t)) B
    (fun t => Nat.le_of_lt (encodeSprawlTemplate_bound m (seq t).1 (sp t)))
  let b0 := (sp (sub1 0)).b
  have htpl : forall k : Nat, exists hb : b0 = (sp (sub1 k)).b,
      (forall x : Fin b0, (sp (sub1 0)).clique x =
        (sp (sub1 k)).clique (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hb))) /\
      (forall x y : Fin b0,
        (sp (sub1 0)).base.adj x y =
          (sp (sub1 k)).base.adj
            (Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hb))
            (Fin.mk (y.val) (Nat.lt_of_lt_of_eq y.isLt hb))) :=
    fun k => encodeSprawlTemplate_inj (hconst1 k).symm
  let sizes : Nat -> Fin b0 -> Nat := fun k x =>
    (sprawlFiber (sp (sub1 k)) (Fin.mk (x.val) (by rw [<- (htpl k).1]; exact x.isLt))).length
  let (Exists.intro sub2 (And.intro hinc2 hmono2)) := tuple_monotone_subseq b0 sizes
  refine Exists.intro (fun k => sub1 (sub2 k))
    (And.intro (fun i j hij => hinc1 _ _ (hinc2 _ _ hij)) (fun i j hij => ?_))
  let (Exists.intro hbi (And.intro hcqi hadji)) := htpl (sub2 i)
  let (Exists.intro hbj (And.intro hcqj hadjj)) := htpl (sub2 j)
  have hbij : (sp (sub1 (sub2 i))).b = (sp (sub1 (sub2 j))).b := hbi.symm.trans hbj
  refine sprawl_induced_of_template_le (sp (sub1 (sub2 i))) (sp (sub1 (sub2 j))) hbij
    (fun x => ?_) (fun x y => ?_) (fun x => ?_)
  . let x0 : Fin b0 := (Fin.mk (x.val) (by rw [hbi]; exact x.isLt))
    have hx1 : x = (Fin.mk (x0.val) (by rw [<- hbi]; exact x0.isLt)) := Fin.ext rfl
    have hx2 : ((Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hbij)) : Fin (sp (sub1 (sub2 j))).b) =
        (Fin.mk (x0.val) (by rw [<- hbj]; exact x0.isLt)) := Fin.ext rfl
    rw [hx1, hx2]
    exact (hcqi x0).symm.trans (hcqj x0)
  . let x0 : Fin b0 := (Fin.mk (x.val) (by rw [hbi]; exact x.isLt))
    let y0 : Fin b0 := (Fin.mk (y.val) (by rw [hbi]; exact y.isLt))
    have hx1 : x = (Fin.mk (x0.val) (by rw [<- hbi]; exact x0.isLt)) := Fin.ext rfl
    have hy1 : y = (Fin.mk (y0.val) (by rw [<- hbi]; exact y0.isLt)) := Fin.ext rfl
    have hx2 : ((Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hbij)) : Fin (sp (sub1 (sub2 j))).b) =
        (Fin.mk (x0.val) (by rw [<- hbj]; exact x0.isLt)) := Fin.ext rfl
    have hy2 : ((Fin.mk (y.val) (Nat.lt_of_lt_of_eq y.isLt hbij)) : Fin (sp (sub1 (sub2 j))).b) =
        (Fin.mk (y0.val) (by rw [<- hbj]; exact y0.isLt)) := Fin.ext rfl
    rw [hx1, hy1, hx2, hy2]
    exact (hadji x0 y0).symm.trans (hadjj x0 y0)
  . let x0 : Fin b0 := (Fin.mk (x.val) (by rw [hbi]; exact x.isLt))
    have hx1 : x = (Fin.mk (x0.val) (by rw [<- (htpl (sub2 i)).1]; exact x0.isLt)) := Fin.ext rfl
    have hx2 : ((Fin.mk (x.val) (Nat.lt_of_lt_of_eq x.isLt hbij)) : Fin (sp (sub1 (sub2 j))).b) =
        (Fin.mk (x0.val) (by rw [<- (htpl (sub2 j)).1]; exact x0.isLt)) := Fin.ext rfl
    rw [hx1, hx2]
    exact hmono2 i j hij x0

/-- **Corollary 2.4 (Ding & Kotlov 2006):**
If `c(Mk) <= c` and every matrix in `Mk` has rank `<= k`, then every `k`-critical graph
with respect to `Mk` has order bounded by a uniform constant `N` (hence there are only
finitely many `k`-critical graphs). -/
theorem cor2_4_k_critical_order_bounded {c k : Nat} {Mk : MatClass}
    (hc : EntryBound c Mk) (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k) :
    exists N : Nat, forall (n : Nat) (G : FinGraph n), IsKCritical Mk G -> n <= N := by
  refine Classical.byContradiction fun hno => ?_
  have hunb : forall N : Nat, exists n : Nat, N < n /\ exists G : FinGraph n, IsKCritical Mk G :=
    fun N => Classical.byContradiction fun hle =>
      hno (Exists.intro N (fun n G hg => Classical.byContradiction fun hlt =>
        hle (Exists.intro n (And.intro (Nat.lt_of_not_le hlt) (Exists.intro G hg)))))
  let Step := Sigma (fun n : Nat => { G : FinGraph n // IsKCritical Mk G })
  let nextGraph : Nat -> Step := fun N =>
    let h := hunb N
    Sigma.mk (Classical.choose h) (Subtype.mk (Classical.choose (Classical.choose_spec h).2)
      (Classical.choose_spec (Classical.choose_spec h).2))
  let seq : Nat -> Step := Nat.rec (nextGraph 0) (fun _ cur => nextGraph cur.1)
  have hlt_step : forall t : Nat, (seq t).1 < (seq (t + 1)).1 := fun t =>
    (Classical.choose_spec (hunb (seq t).1)).1
  have hlt : forall i j : Nat, i < j -> (seq i).1 < (seq j).1 := by
    intro i j hij
    have hadd : forall d : Nat, (seq i).1 < (seq (i + d + 1)).1 := by
      intro d
      induction d with
      | zero => exact hlt_step i
      | succ d ih => exact Nat.lt_trans ih (hlt_step (i + d + 1))
    have hsub := hadd (j - i - 1)
    rwa [show i + (j - i - 1) + 1 = j from by omega] at hsub
  have hsp : forall t : Nat, IsSprawling (2 * c ^ k + 1) (seq t).2.1 :=
    fun t => cor2_2_k_critical_sprawling hc hrk (seq t).2.2
  let (Exists.intro sub (And.intro hsub_inc hsub_ind)) :=
    lem2_3_sprawling_ascending (2 * c ^ k + 1) (fun t => Sigma.mk (seq t).1 (seq t).2.1) hsp
  have hord : (seq (sub 0)).1 < (seq (sub 1)).1 := hlt _ _ (hsub_inc 0 1 Nat.zero_lt_one)
  have hind : HasInducedSubgraph (seq (sub 1)).2.1 (seq (sub 0)).2.1 :=
    hsub_ind 0 1 (Nat.zero_le 1)
  have hin : InGraphClass Mk (seq (sub 0)).2.1 :=
    (seq (sub 1)).2.2.2 (seq (sub 0)).1 (seq (sub 0)).2.1 (And.intro hord hind)
  exact (seq (sub 0)).2.2.1 hin

/-- Transitivity of induced subgraph embeddings: if `H1 <=_i H2` and `H2 <=_i H3`
then `H1 <=_i H3`. -/
theorem hasInducedSubgraph_trans {n1 n2 n3 : Nat}
    {G1 : FinGraph n1} {G2 : FinGraph n2} {G3 : FinGraph n3}
    (h12 : HasInducedSubgraph G2 G1) (h23 : HasInducedSubgraph G3 G2) :
    HasInducedSubgraph G3 G1 := by
  let (Exists.intro f12 (And.intro hinj12 hadj12)) := h12
  let (Exists.intro f23 (And.intro hinj23 hadj23)) := h23
  refine Exists.intro (fun i => f23 (f12 i)) (And.intro (fun i j hij => hinj12 i j (hinj23 _ _ hij)) (fun i j => ?_))
  rw [hadj12 i j, hadj23]

/-- A matrix class `Mk` is hereditary if `InGraphClass Mk` is closed under taking
induced subgraphs. -/
def HereditaryClass (Mk : MatClass) : Prop :=
  forall {n m : Nat} {G : FinGraph n} {H : FinGraph m},
    HasInducedSubgraph G H -> InGraphClass Mk G -> InGraphClass Mk H

/-- `fixedFieldClass K k` is hereditary for every field `(F, K)` and rank bound `k`. -/
theorem fixedFieldClass_hereditary {F : Type} (K : FieldOps F) (k : Nat) :
    HereditaryClass (fixedFieldClass K k) := by
  intro n m G H (Exists.intro f (And.intro hinj hadj)) hG
  let (Exists.intro G' (And.intro (Nonempty.intro iso) (Exists.intro M (And.intro hrk hrep)))) :=
    (inGraphClass_fixedField_iff K k G).mp hG
  let g : Fin m -> Fin n := fun i => iso.toFun (f i)
  let M' : Mat F m m := submatrix M g g
  have hsym' : IsSymmetric M' := fun i j => hrep.1 (g i) (g j)
  have hrk' : matRank K M' <= k := Nat.le_trans (matRank_submatrix_le K M g g) hrk
  have hrep' : Represents K M' H := by
    refine And.intro hsym' (fun i j hij => ?_)
    have hg_ne : Ne (g i) (g j) := fun heq => by
      have hf_eq : f i = f j := by
        have h := congrArg iso.invFun heq
        rw [iso.left_inv, iso.left_inv] at h
        exact h
      exact hij (hinj i j hf_eq)
    have hadj' : H.adj i j = G'.adj (g i) (g j) := by rw [hadj i j, iso.map_adj]
    rw [hadj']
    exact hrep.2 (g i) (g j) hg_ne
  exact (inGraphClass_fixedField_iff K k H).mpr
    (Exists.intro H (And.intro (Nonempty.intro
      (FinGraphIso.mk id id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)))
      (Exists.intro M' (And.intro hrk' hrep'))))

private theorem hereditary_min_critical (Mk : MatClass) :
    forall (m : Nat) (n : Nat) (G : FinGraph n) (H : FinGraph m),
      HasInducedSubgraph G H -> Not (InGraphClass Mk H) ->
      exists (m0 : Nat) (H0 : FinGraph m0),
        m0 <= m /\ HasInducedSubgraph G H0 /\ IsKCritical Mk H0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro n G H hGH hnot
      by_cases hprop : exists (p : Nat) (P : FinGraph p),
          HasProperInducedSubgraph H P /\ Not (InGraphClass Mk P)
      . cases hprop with | intro p hprop1 =>
        cases hprop1 with | intro P hprop2 =>
        let (And.intro (And.intro hpm hHP) hPnot) := hprop2
        cases ih p hpm n G P (hasInducedSubgraph_trans hHP hGH) hPnot with | intro m0 hm0 =>
        cases hm0 with | intro H0 hH0 =>
        exact Exists.intro m0 (Exists.intro H0 (And.intro (Nat.le_trans hH0.1 (Nat.le_of_lt hpm)) hH0.2))
      . refine Exists.intro m (Exists.intro H (And.intro (Nat.le_refl m)
          (And.intro hGH (And.intro hnot (fun p P hHP => ?_)))))
        exact Classical.byContradiction fun hno => hprop (Exists.intro p (Exists.intro P (And.intro hHP hno)))

/-- **Theorem 2.5 (Ding & Kotlov 2006):**
If `Mk` is hereditary with `c(Mk) <= c` and every matrix in `Mk` has rank `<= k`, then
`InGraphClass Mk` is characterized by finitely many forbidden induced subgraphs (specifically,
every `k`-critical obstruction has order `<= N`). -/
theorem thm2_5_forbidden_subgraphs {c k : Nat} {Mk : MatClass}
    (hher : HereditaryClass Mk) (hc : EntryBound c Mk)
    (hrk : forall n e, Mk n e -> matRank e.inst e.M <= k) :
    exists N : Nat, forall (n : Nat) (G : FinGraph n),
      InGraphClass Mk G <->
        forall (m : Nat) (H : FinGraph m), IsKCritical Mk H -> m <= N -> Not (HasInducedSubgraph G H) := by
  let (Exists.intro N hN) := cor2_4_k_critical_order_bounded hc hrk
  refine Exists.intro N (fun n G => Iff.intro (fun hG m H hcrit _ hGH => hcrit.1 (hher hGH hG)) (fun hno => ?_))
  exact Classical.byContradiction fun hGnot => by
    have hself : HasInducedSubgraph G G := Exists.intro id (And.intro (fun _ _ h => h) (fun _ _ => rfl))
    cases hereditary_min_critical Mk n n G G hself hGnot with | intro m0 hm0 =>
    cases hm0 with | intro H0 hH0 =>
    exact hno m0 H0 hH0.2.2 (hN m0 H0 hH0.2.2) hH0.2.1

/-- **Theorem 2.5 (Finite Field Specialization):**
For any finite field `K : FinField F` and rank bound `k : Nat`, the class of graphs of
minimal rank `<= k` over `K` has finitely many forbidden induced subgraphs (all critical
obstructions have order `<= N`). -/
theorem thm2_5_finite_field {F : Type} (K : FinField F) (k : Nat) :
    exists N : Nat, forall (n : Nat) (G : FinGraph n),
      InGraphClass (fixedFieldClass K.toFieldOps k) G <->
        forall (m : Nat) (H : FinGraph m),
          IsKCritical (fixedFieldClass K.toFieldOps k) H -> m <= N -> Not (HasInducedSubgraph G H) := by
  have hc : EntryBound K.elems.length (fixedFieldClass K.toFieldOps k) := by
    intro n e he
    cases he with | intro M0 h1 =>
    cases h1 with | intro hsym h2 =>
    cases h2 with | intro hrk heq =>
    subst heq
    exact distinctEntries_length_le_finField K M0
  have hrk : forall n e, fixedFieldClass K.toFieldOps k n e -> matRank e.inst e.M <= k := by
    intro n e he
    cases he with | intro M0 h1 =>
    cases h1 with | intro hsym h2 =>
    cases h2 with | intro hrk heq =>
    subst heq
    exact hrk
  exact thm2_5_forbidden_subgraphs (fixedFieldClass_hereditary K.toFieldOps k) hc hrk

end PNP.DingK06
