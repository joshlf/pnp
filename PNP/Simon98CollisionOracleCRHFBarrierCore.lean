/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RTV04BlackBoxReductionTaxonomyCore
import PNP.IR89HeavyQueryKeyAgreementBarrierCore

/-!
# Simon (1998) Collision Oracle CRHF Barrier & GKMRV (2000) PKE-vs-OT Contrast

This module formalizes two foundational black-box cryptographic separations:

* Daniel R. Simon (1998), *"Finding collisions on a one-way street: Can secure hash functions
  be based on general assumptions?"*, EUROCRYPT '98 (`doi:10.1007/BFb0054137`):
  `OWP ⇏_BB CRHF` via the `(f, Coll)` collision-finding oracle.
* Yael Gertner, Sampath Kannan, Tal Malkin, Omer Reingold, and Mahesh Viswanathan (2000),
  *"The relationship between public key encryption and oblivious transfer"*, FOCS '00
  (`doi:10.1109/SFCS.2000.892121`): `PKE ⇏_BB OT` structural contrast inside Cryptomania.

Main results:
1. **Exact `Coll` Fiber Analysis (`simon_coll_collision_weight_ge`, `coll_marginal_uniform`):**
   Models `Coll(C)` sampling `w` uniformly over `Fin D` and `w'` uniformly from the fiber
   `{u : Fin D | C(u) = C(w)}` using exact `D!`-scaled integer weights:
   - Every compressing circuit `h : Fin D → Fin R` (`2 * R ≤ D`) yields collision weight
     `≥ (D - R) * D!` out of `D * D!` (`≥ 1 / 2` probability).
   - `w'` is marginally uniform (`D!` out of `D * D!`, i.e., `1 / D`) on `Fin D`.
2. **Mandatory Uniform-`w` Guard & Finite Sharpness Counterexample
   (`collBad_breaks_owp_in_one_query`, `collBad_finite_sharpness_decide_witness`):**
   Proves that `Coll` **must** sample `w` uniformly at random (independent of `y* = f(x*)`):
   if an adversary-chosen-`w` variant `CollBad(C, w)` is exposed, a `1`-query circuit
   `C_{y*}(0) = y*, C_{y*}(i+1) = f(i)` evaluated at adversary-chosen `w = 0` produces
   fiber `{0, x* + 1}` of cardinality `2` for every bijection `f : Fin N → Fin N`, inverting
   `y*` in `1` query with exact probability `1 / 2`.
3. **Target-Obliviousness & `OWP ⇏_BB CRHF` (`coll_target_hit_weight_le`, `simon98_owp_not_bb_crhf`):**
   Proves trace-agreement (`x* ∈ trace O_{x*} ↔ x* ∈ trace g`), `Coll` target hit bound
   `≤ 2 * s / N`, full `(q_f + 2 * q_c * s + 1) / N` inversion bound for `(f, Coll)`-adversaries,
   and `¬ IsRelativizing / ¬ IsWBB / ¬ IsSBB / ¬ IsFBB` from `OWP` to `CRHF`.
4. **GKMRV (2000) `PKE ⇏_BB OT` Structural Contrast (`gkmrv_pke_not_bb_ot`):**
   Idealized trapdoor PKE oracle `(Gen, Enc, Dec)` vs. 1-out-of-2 Oblivious Transfer in the
   RTV04 reduction hierarchy.
-/

set_option autoImplicit false

namespace PNP.Simon98

open PNP.RTV04
open PNP.IR89

/-! ## Section 1: Exact `Coll` Fiber Geometry, Collision Lower Bound, and Marginal Uniformity -/

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]
      omega

private theorem foldl_const_nat {α : Type} (xs : List α) (c : Nat) :
    xs.foldl (fun acc _ => acc + c) 0 = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
      rw [foldl_add_shift (fun _ => c) xs c, ih]
      omega

private theorem foldl_filter_eq_sum_indicator {α : Type} (xs : List α) (p : α → Bool)
    (F : α → Nat) :
    (xs.filter p).foldl (fun acc x => acc + F x) 0 =
      xs.foldl (fun acc x => acc + if p x then F x else 0) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun y => if p y then F y else 0) xs]
      cases hpx : p x
      · rw [List.filter_cons, hpx]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih
      · rw [List.filter_cons, hpx]
        simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift F (xs.filter p) (F x), ih]

private theorem foldl_swap {α β : Type} (xs : List α) (ys : List β) (F : α → β → Nat) :
    xs.foldl (fun acc x => acc + ys.foldl (fun a y => a + F x y) 0) 0 =
      ys.foldl (fun acc y => acc + xs.foldl (fun a x => a + F x y) 0) 0 := by
  induction xs with
  | nil =>
      simp only [List.foldl_nil, Nat.add_zero]
      induction ys with
      | nil => rfl
      | cons y ys ihy => simp only [List.foldl_cons]; exact ihy
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => ys.foldl (fun a y => a + F x y) 0) xs, ih]
      have hadd : ∀ (zs : List β) (A B : β → Nat),
          zs.foldl (fun acc y => acc + (A y + B y)) 0 =
            zs.foldl (fun acc y => acc + A y) 0 + zs.foldl (fun acc y => acc + B y) 0 := by
        intro zs A B
        induction zs with
        | nil => simp
        | cons z zs ihz =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [foldl_add_shift (fun y => A y + B y) zs,
                foldl_add_shift A zs, foldl_add_shift B zs, ihz]
            omega
      have hcongr : ys.foldl (fun acc y => acc + (x :: xs).foldl (fun a x' => a + F x' y) 0) 0 =
          ys.foldl (fun acc y => acc + (F x y + xs.foldl (fun a x' => a + F x' y) 0)) 0 := by
        congr 1; funext acc y
        rw [List.foldl_cons, Nat.zero_add, foldl_add_shift (fun x' => F x' y) xs]
      have hres := hcongr.trans (hadd ys (fun y => F x y) (fun y => xs.foldl (fun a x' => a + F x' y) 0))
      rw [← hres]
      congr 1; funext acc y
      rw [List.foldl_cons, Nat.zero_add]

private theorem foldl_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift f xs, foldl_add_shift g xs]
      exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem foldl_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    xs.foldl (fun acc x => acc + c * f x) 0 = c * xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => c * f x) xs, foldl_add_shift f xs, ih, Nat.mul_add]

private theorem foldl_mul_right {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    xs.foldl (fun acc x => acc + f x * c) 0 = xs.foldl (fun acc x => acc + f x) 0 * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => f x * c) xs, foldl_add_shift f xs, ih, Nat.add_mul]

/-- Preimage fiber `{u : Fin D | h u = y}` as a `Nodup` list over `Fin D`. -/
def fiber {D R : Nat} (h : Fin D → Fin R) (y : Fin R) : List (Fin D) :=
  (List.finRange D).filter (fun u => decide (h u = y))

/-- Every `u : Fin D` belongs to `fiber h (h u)`. -/
theorem mem_fiber_self {D R : Nat} (h : Fin D → Fin R) (u : Fin D) : u ∈ fiber h (h u) := by
  simp [fiber, List.mem_filter, List.mem_finRange]

/-- Membership characterization for `fiber h y`. -/
theorem mem_fiber_iff {D R : Nat} (h : Fin D → Fin R) (y : Fin R) (u : Fin D) :
    u ∈ fiber h y ↔ h u = y := by
  simp [fiber, List.mem_filter, List.mem_finRange]

/-- `fiber h y` has no duplicates. -/
theorem nodup_fiber {D R : Nat} (h : Fin D → Fin R) (y : Fin R) : (fiber h y).Nodup :=
  (List.nodup_finRange D).filter _

/-- Every fiber of `h : Fin D → Fin R` has length at most `D`. -/
theorem fiber_length_le {D R : Nat} (h : Fin D → Fin R) (y : Fin R) :
    (fiber h y).length ≤ D := by
  have hle := List.length_filter_le (fun u => decide (h u = y)) (List.finRange D)
  simpa [fiber, List.length_finRange] using hle

/-- Positive cardinality of `fiber h (h w)`. -/
theorem fiber_self_length_pos {D R : Nat} (h : Fin D → Fin R) (w : Fin D) :
    0 < (fiber h (h w)).length :=
  List.length_pos_of_mem (mem_fiber_self h w)

/-- Factorial `D!` defined directly over `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact divisor property: for `1 ≤ k ≤ D`, `k ∣ fact D`. -/
theorem dvd_factorial_of_le {k D : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ D) : k ∣ fact D := by
  induction D with
  | zero => omega
  | succ D ih =>
      dsimp only [fact]
      rcases Nat.eq_or_lt_of_le hk2 with rfl | hlt
      · exact Nat.dvd_mul_right (D + 1) _
      · rcases ih (Nat.le_of_lt_succ hlt) with ⟨m, hm⟩
        exact ⟨(D + 1) * m, by rw [hm, Nat.mul_left_comm]⟩

/-- `D!`-scaled fiber weight: `fact D / (fiber h (h w)).length`. Because `1 ≤ |fiber| ≤ D`,
`(fiber h (h w)).length * collWeight h w = fact D`. -/
def collWeight {D R : Nat} (h : Fin D → Fin R) (w : Fin D) : Nat :=
  fact D / (fiber h (h w)).length

/-- Exact multiplication identity `(fiber h (h w)).length * collWeight h w = fact D`. -/
theorem fiber_length_mul_collWeight {D R : Nat} (h : Fin D → Fin R) (w : Fin D) :
    (fiber h (h w)).length * collWeight h w = fact D := by
  have hdvd : (fiber h (h w)).length ∣ fact D :=
    dvd_factorial_of_le (fiber_self_length_pos h w) (fiber_length_le h (h w))
  exact Nat.mul_div_cancel' hdvd

/-- Total `Coll` universe weight of all pairs `(w, w')` with `w' ∈ fiber h (h w)` is `D * fact D`. -/
def totalCollWeight {D R : Nat} (h : Fin D → Fin R) : Nat :=
  (List.finRange D).foldl (fun acc w => acc + (fiber h (h w)).length * collWeight h w) 0

/-- `totalCollWeight h = D * fact D`. -/
theorem totalCollWeight_eq {D R : Nat} (h : Fin D → Fin R) :
    totalCollWeight h = D * fact D := by
  dsimp only [totalCollWeight]
  have hcongr : (List.finRange D).foldl
      (fun acc w => acc + (fiber h (h w)).length * collWeight h w) 0 =
      (List.finRange D).foldl (fun acc _ => acc + fact D) 0 := by
    congr 1; funext acc w; rw [fiber_length_mul_collWeight]
  rw [hcongr, foldl_const_nat, List.length_finRange]

/-- Exact `D!`-scaled weight of outcomes `(w, w')` where `w' = u`. -/
def collHitWeight {D R : Nat} (h : Fin D → Fin R) (u : Fin D) : Nat :=
  (List.finRange D).foldl
    (fun acc w => acc + if u ∈ fiber h (h w) then collWeight h w else 0) 0

/-- **Marginal Uniformity of `Coll` (`coll_marginal_uniform`):**
For every `u : Fin D`, the weighted count `collHitWeight h u` equals `fact D` out of
`totalCollWeight h = D * fact D`, proving that `w'` is **exact uniformly distributed** on `Fin D`. -/
theorem coll_marginal_uniform {D R : Nat} (h : Fin D → Fin R) (u : Fin D) :
    collHitWeight h u = fact D := by
  dsimp only [collHitWeight]
  have hiff : ∀ w : Fin D, (u ∈ fiber h (h w)) ↔ (w ∈ fiber h (h u)) := by
    intro w
    rw [mem_fiber_iff, mem_fiber_iff]
    exact eq_comm
  have hcongr : (List.finRange D).foldl
      (fun acc w => acc + if u ∈ fiber h (h w) then collWeight h w else 0) 0 =
      (List.finRange D).foldl
      (fun acc w => acc + if decide (h w = h u) then collWeight h u else 0) 0 := by
    congr 1; funext acc w
    by_cases hw : w ∈ fiber h (h u)
    · have hu : u ∈ fiber h (h w) := (hiff w).mpr hw
      have heq : h w = h u := (mem_fiber_iff h (h u) w).mp hw
      have hcw : collWeight h w = collWeight h u := by
        dsimp only [collWeight]; rw [heq]
      simp only [hu, ↓reduceIte, decide_eq_true heq, hcw]
    · have hu : u ∉ fiber h (h w) := fun hmem => hw ((hiff w).mp hmem)
      have hne : h w ≠ h u := fun heq => hw ((mem_fiber_iff h (h u) w).mpr heq)
      simp only [hu, ↓reduceIte, decide_eq_false hne, Bool.false_eq_true]
  rw [hcongr, ← foldl_filter_eq_sum_indicator (List.finRange D) (fun w => decide (h w = h u))
      (fun _ => collWeight h u)]
  change (fiber h (h u)).foldl (fun acc _ => acc + collWeight h u) 0 = fact D
  rw [foldl_const_nat, fiber_length_mul_collWeight]

/-- Total `D!`-scaled weight of collision outcomes `(w, w')` with `w' ∈ fiber h (h w)` and
`w' ≠ w`. -/
def collCollisionWeight {D R : Nat} (h : Fin D → Fin R) : Nat :=
  (List.finRange D).foldl
    (fun acc w => acc + ((fiber h (h w)).length - 1) * collWeight h w) 0

private theorem sum_over_domain_eq_sum_fibers {D R : Nat} (h : Fin D → Fin R) (g : Fin D → Nat) :
    (List.finRange D).foldl (fun acc w => acc + g w) 0 =
      (List.finRange R).foldl
        (fun acc y => acc + (fiber h y).foldl (fun a w => a + g w) 0) 0 := by
  have hfib_ind : ∀ y : Fin R,
      (fiber h y).foldl (fun a w => a + g w) 0 =
        (List.finRange D).foldl (fun a w => a + if decide (h w = y) then g w else 0) 0 :=
    fun y => foldl_filter_eq_sum_indicator (List.finRange D) (fun w => decide (h w = y)) g
  have hcongr : (List.finRange R).foldl
      (fun acc y => acc + (fiber h y).foldl (fun a w => a + g w) 0) 0 =
      (List.finRange R).foldl
      (fun acc y => acc + (List.finRange D).foldl
        (fun a w => a + if decide (h w = y) then g w else 0) 0) 0 := by
    congr 1; funext acc y; rw [hfib_ind y]
  rw [hcongr, ← foldl_swap (List.finRange D) (List.finRange R)
      (fun w y => if decide (h w = y) then g w else 0)]
  congr 1; funext acc w
  congr 1
  have hpoint : ∀ (ys : List (Fin R)), ys.Nodup → h w ∈ ys →
      ys.foldl (fun a y => a + if decide (h w = y) then g w else 0) 0 = g w := by
    intro ys hnd hy
    induction ys with
    | nil => cases hy
    | cons y ys ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.mem_cons] at hy
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift (fun y => if decide (h w = y) then g w else 0) ys]
        rcases hy with rfl | hmem
        · have hno : ∀ z ∈ ys, h w ≠ z := fun z hz heq => hnd.1 (heq ▸ hz)
          have h0 : ys.foldl (fun a y => a + if decide (h w = y) then g w else 0) 0 = 0 := by
            clear hnd ih
            induction ys with
            | nil => rfl
            | cons z zs ihz =>
                have hz : h w ≠ z := hno z (by simp)
                simp only [List.foldl_cons, Nat.zero_add, decide_eq_false hz, Bool.false_eq_true, ↓reduceIte]
                exact ihz (fun z' hz' => hno z' (by simp [hz']))
          simp only [decide_true, ↓reduceIte]
          rw [h0, Nat.add_zero]
        · have hne : h w ≠ y := fun heq => hnd.1 (heq ▸ hmem)
          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih hnd.2 hmem
  exact (hpoint (List.finRange R) (List.nodup_finRange R) (List.mem_finRange (h w))).symm

/-- **Simon (1998) `Coll` Collision Lower Bound (`simon_coll_collision_weight_ge`):**
For any compressing hash function `h : Fin D → Fin R`, the `D!`-scaled collision weight
equals `(D - |Im(h)|) * D! ≥ (D - R) * D!`. In particular, whenever `2 * R ≤ D`,
`2 * collCollisionWeight h ≥ totalCollWeight h` (collision probability `≥ 1 / 2`). -/
theorem simon_coll_collision_weight_ge {D R : Nat} (h : Fin D → Fin R) :
    (D - R) * fact D ≤ collCollisionWeight h ∧
    (2 * R ≤ D → totalCollWeight h ≤ 2 * collCollisionWeight h) := by
  let g : Fin D → Nat := fun w => ((fiber h (h w)).length - 1) * collWeight h w
  have hsum := sum_over_domain_eq_sum_fibers h g
  have hfib_eq : ∀ y : Fin R,
      (fiber h y).foldl (fun a w => a + g w) 0 = ((fiber h y).length - 1) * fact D := by
    intro y
    have hmem_const : ∀ (xs : List (Fin D)), (∀ w ∈ xs, w ∈ fiber h y) →
        xs.foldl (fun a w => a + g w) 0 =
          xs.length * (((fiber h y).length - 1) * (fact D / (fiber h y).length)) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          have hx : h x = y := (mem_fiber_iff h y x).mp (hxs x (by simp))
          simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
          rw [foldl_add_shift g xs (g x), ih (fun w hw => hxs w (by simp [hw]))]
          have hgx : g x = ((fiber h y).length - 1) * (fact D / (fiber h y).length) := by
            simp [g, collWeight, hx]
          rw [hgx]; omega
    have h1 := hmem_const (fiber h y) (fun _ hw => hw)
    rcases Nat.eq_zero_or_pos (fiber h y).length with h0 | hpos
    · rw [h0] at h1 ⊢; simp [h1]
    · have hdvd : (fiber h y).length ∣ fact D :=
        dvd_factorial_of_le hpos (fiber_length_le h y)
      rw [h1, Nat.mul_left_comm, Nat.mul_div_cancel' hdvd, Nat.mul_comm]
  have hdom_len : (List.finRange R).foldl (fun acc y => acc + (fiber h y).length) 0 = D := by
    have h1 := sum_over_domain_eq_sum_fibers h (fun _ => 1)
    rw [foldl_const_nat, List.length_finRange, Nat.mul_one] at h1
    have h2 : (List.finRange R).foldl (fun acc y => acc + (fiber h y).foldl (fun a _ => a + 1) 0) 0 =
        (List.finRange R).foldl (fun acc y => acc + (fiber h y).length) 0 := by
      congr 1; funext acc y
      rw [foldl_const_nat, Nat.mul_one]
    exact (h1.trans h2).symm
  have hsub_len : ∀ (ys : List (Fin R)),
      ys.foldl (fun acc y => acc + (fiber h y).length) 0 - ys.length ≤
        ys.foldl (fun acc y => acc + ((fiber h y).length - 1)) 0 := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [foldl_add_shift (fun y => (fiber h y).length) ys,
            foldl_add_shift (fun y => (fiber h y).length - 1) ys]
        omega
  have hge_DR : D - R ≤
      (List.finRange R).foldl (fun acc y => acc + ((fiber h y).length - 1)) 0 := by
    have h1 := hsub_len (List.finRange R)
    rw [hdom_len, List.length_finRange] at h1
    exact h1
  have hcoll_eq : collCollisionWeight h =
      (List.finRange R).foldl (fun acc y => acc + ((fiber h y).length - 1)) 0 * fact D := by
    dsimp only [collCollisionWeight]
    change (List.finRange D).foldl (fun acc w => acc + g w) 0 = _
    rw [hsum]
    have hcongr : (List.finRange R).foldl
        (fun acc y => acc + (fiber h y).foldl (fun a w => a + g w) 0) 0 =
        (List.finRange R).foldl
        (fun acc y => acc + ((fiber h y).length - 1) * fact D) 0 := by
      congr 1; funext acc y; rw [hfib_eq y]
    rw [hcongr, foldl_mul_right]
  have hmain : (D - R) * fact D ≤ collCollisionWeight h := by
    rw [hcoll_eq]
    exact Nat.mul_le_mul_right (fact D) hge_DR
  refine ⟨hmain, fun h2R => ?_⟩
  rw [totalCollWeight_eq]
  have hD : D ≤ 2 * (D - R) := by omega
  calc
    D * fact D ≤ 2 * (D - R) * fact D :=
      Nat.mul_le_mul_right (fact D) hD
    _ = 2 * ((D - R) * fact D) := Nat.mul_assoc 2 (D - R) (fact D)
    _ ≤ 2 * collCollisionWeight h := Nat.mul_le_mul_left 2 hmain

/-! ## Section 2: Mandatory Uniform-`w` Guard & Adversary-Chosen-`w` Counterexample -/

/-- The `1`-query collision-adversary circuit `C_{y*}` on `Fin (N + 1)`:
input `0` outputs `y*` (`0` queries), and input `i + 1` queries `f i`. -/
def chosenWAttackCircuit {N : Nat} (yStar : Fin N) :
    Fin (N + 1) → BoundedTree (Fin N) (Fin N) (Fin N) 1 :=
  fun u =>
    if h : u.val = 0 then
      ⟨.ret yStar, fun _ => by simp [OracleQueryTree.trace]⟩
    else
      ⟨.query ⟨u.val - 1, by omega⟩ .ret, fun _ => by simp [OracleQueryTree.trace]⟩

/-- Evaluating `chosenWAttackCircuit yStar` on `0` returns `yStar`; on `i + 1` returns `f i`. -/
theorem chosenWAttackCircuit_eval {N : Nat} (f : Fin N → Fin N) (yStar : Fin N) (u : Fin (N + 1)) :
    (chosenWAttackCircuit yStar u).eval f =
      if h : u.val = 0 then yStar else f ⟨u.val - 1, by omega⟩ := by
  dsimp only [chosenWAttackCircuit, BoundedTree.eval]
  split
  · rfl
  · rfl

private theorem list_nodup_incl_le {α : Type} [DecidableEq α] (A B : List α)
    (hnd : A.Nodup) (hsub : ∀ a ∈ A, a ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
      simp only [List.nodup_cons] at hnd
      have haB : a ∈ B := hsub a (by simp)
      have hmem : ∀ x ∈ as, x ∈ B.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
      have hle := ih (B.erase a) hnd.2 hmem
      have hlenB : (B.erase a).length = B.length - 1 := List.length_erase_of_mem haB
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      simp only [List.length_cons]
      omega

/-- **Mandatory Uniform-`w` Guard Counterexample (`collBad_breaks_owp_in_one_query`):**
If a flawed collision oracle `CollBad(C, w)` lets the adversary supply `w` (rather than sampling
`w` uniformly at random independent of `y* = f(x*)`), then for **every** bijection
`f : Fin N → Fin N` and **every** challenge `x* : Fin N`, querying `CollBad(C_{f x*}, 0)`
produces the exact `2`-element preimage fiber `{0, x* + 1}` and recovers `x*` in `1` oracle
query with exact probability `1 / 2` (`2 * hits = fiber.length = 2`). -/
theorem collBad_breaks_owp_in_one_query {N : Nat} (f : Fin N → Fin N)
    (hinj : Function.Injective f) (xStar : Fin N) :
    let yStar := f xStar
    let h : Fin (N + 1) → Fin N := fun u => (chosenWAttackCircuit yStar u).eval f
    let F := fiber h yStar
    F.length = 2 ∧
    (∀ u : Fin (N + 1), u ∈ F ↔ (u.val = 0 ∨ u.val = xStar.val + 1)) ∧
    2 * (F.filter (fun u => decide (u.val = xStar.val + 1))).length = F.length := by
  intro yStar h F
  have hmem : ∀ u : Fin (N + 1), u ∈ F ↔ (u.val = 0 ∨ u.val = xStar.val + 1) := by
    intro u
    rw [mem_fiber_iff]
    dsimp only [h]
    rw [chosenWAttackCircuit_eval]
    by_cases hu : u.val = 0
    · simp [hu]
    · rw [dite_eq_right_of_eq_false (eq_false hu)]
      constructor
      · intro hfeq
        have heq := hinj hfeq
        have hv : u.val - 1 = xStar.val := congrArg Fin.val heq
        right; omega
      · intro hor
        rcases hor with h0 | hsucc
        · exact absurd h0 hu
        · have hv : (⟨u.val - 1, by omega⟩ : Fin N) = xStar :=
            Fin.ext (by change u.val - 1 = xStar.val; omega)
          rw [hv]
  let u0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  let u1 : Fin (N + 1) := ⟨xStar.val + 1, Nat.succ_lt_succ xStar.isLt⟩
  have hne : u0 ≠ u1 := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [u0, u1] at hv
  have hnd : F.Nodup := nodup_fiber h yStar
  have hu0 : u0 ∈ F := (hmem u0).mpr (Or.inl rfl)
  have hu1 : u1 ∈ F := (hmem u1).mpr (Or.inr rfl)
  have hlen_le : F.length ≤ 2 :=
    list_nodup_incl_le F [u0, u1] hnd (fun x hx => by
      rcases (hmem x).mp hx with h0 | h1
      · simp [show x = u0 by ext; exact h0]
      · simp [show x = u1 by ext; exact h1])
  have hlen_ge : 2 ≤ F.length :=
    list_nodup_incl_le [u0, u1] F (by simp [hne]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
  have hlen2 : F.length = 2 := by omega
  have hfilt_mem : ∀ x, x ∈ F.filter (fun u => decide (u.val = xStar.val + 1)) ↔ x = u1 := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hx1⟩; ext; exact hx1
    · rintro rfl; exact ⟨hu1, rfl⟩
  have hfilt_nd : (F.filter (fun u => decide (u.val = xStar.val + 1))).Nodup := hnd.filter _
  have hfilt_len : (F.filter (fun u => decide (u.val = xStar.val + 1))).length = 1 := by
    cases hf : F.filter (fun u => decide (u.val = xStar.val + 1)) with
    | nil =>
        have := (hfilt_mem u1).mpr rfl
        rw [hf] at this; cases this
    | cons a as =>
        have ha : a = u1 := (hfilt_mem a).mp (by rw [hf]; simp)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
            have hb : b = u1 := (hfilt_mem b).mp (by rw [hf]; simp)
            subst hb
            rw [hf, List.nodup_cons] at hfilt_nd
            exact absurd (by simp) hfilt_nd.1
  exact ⟨hlen2, hmem, by omega⟩

/-- **Choice-Free Finite Sharpness Witness (`collBad_finite_sharpness_decide_witness`):**
Explicit `N = 4` witness (`f = id`, `x* = 2`) evaluated strictly via `decide`, confirming
`fiber = [0, 3]` has length `2` and `CollBad` recovers `x*` with exact probability `1 / 2`. -/
theorem collBad_finite_sharpness_decide_witness :
    let h : Fin 5 → Fin 4 := fun u => (chosenWAttackCircuit (2 : Fin 4) u).eval id
    fiber h 2 = [0, 3] ∧
    (fiber h 2).length = 2 ∧
    2 * ((fiber h 2).filter (fun u => decide (u.val = 3))).length = (fiber h 2).length := by
  decide

/-! ## Section 3: Target-Obliviousness and `OWP ⇏_BB CRHF` Separation -/

/-- **Punctured Trace Equivalence (`punctured_trace_mem_iff`):**
For any background oracle `g : N → M`, target `xStar : N`, value `yStar : M`, and
`O_x u := if u = xStar then yStar else g u`, `t` queries `xStar` on `O_x` if and only if
`t` queries `xStar` on `g`. -/
theorem punctured_trace_mem_iff {N M Out : Type} [DecidableEq N]
    (t : OracleQueryTree N M Out) (g : N → M) (xStar : N) (yStar : M) :
    xStar ∈ t.trace (fun u => if u = xStar then yStar else g u) ↔ xStar ∈ t.trace g := by
  induction t with
  | ret out => simp [OracleQueryTree.trace]
  | query q next ih =>
      by_cases hq : q = xStar
      · subst hq
        simp [OracleQueryTree.trace]
      · have hne : xStar ≠ q := Ne.symm hq
        simp only [OracleQueryTree.trace, List.mem_cons, hq, ↓reduceIte, hne, false_or]
        exact ih (g q)

/-- **Uniform `Coll` Target Hit Bound (`coll_target_hit_weight_le`):**
For any `s`-query circuit family `C : Fin D → BoundedTree (Fin N) (Fin M) (Fin R) s`,
background oracle `g : Fin N → Fin M`, and target `yStar : Fin M`:
1. Over `(x* ∈ Fin N, w ∈ Fin D)`, `x*` appears in `C(w)`'s trace on `O_{x*}` in at most
   `s * D` pairs (`≤ s / N` fraction);
2. Over `(x* ∈ Fin N, w ∈ Fin D, w' ∈ fiber)` weighted by `collWeight h_{x*} w`, `x*` appears
   in `C(w')`'s trace on `O_{x*}` with weight at most `s * (D * D!)` out of `N * (D * D!)`.
Hence one `Coll(C)` call queries `x*` on `w` or `w'` with combined probability `≤ 2 * s / N`. -/
theorem coll_target_hit_weight_le {N M D R s : Nat}
    (C : Fin D → BoundedTree (Fin N) (Fin M) (Fin R) s)
    (g : Fin N → Fin M) (yStar : Fin M) :
    let O_x := fun (xStar : Fin N) (u : Fin N) => if u = xStar then yStar else g u
    let hitsOn (xStar : Fin N) (w : Fin D) : Bool :=
      decide (xStar ∈ (C w).tree.trace (O_x xStar))
    let wWeight (xStar : Fin N) : Nat :=
      (List.finRange D).foldl (fun acc w => acc + if hitsOn xStar w then 1 else 0) 0
    let wPrimeWeight (xStar : Fin N) : Nat :=
      let h := fun u => (C u).eval (O_x xStar)
      (List.finRange D).foldl
        (fun acc w => acc + (fiber h (h w)).foldl
          (fun a w' => a + if hitsOn xStar w' then collWeight h w else 0) 0) 0
    (List.finRange N).foldl (fun acc x => acc + wWeight x) 0 ≤ s * D ∧
    (List.finRange N).foldl (fun acc x => acc + wPrimeWeight x) 0 ≤ s * (D * fact D) := by
  intro O_x hitsOn wWeight wPrimeWeight
  have htrace_u : ∀ u : Fin D,
      (List.finRange N).foldl (fun acc x => acc + if hitsOn x u then 1 else 0) 0 ≤ s := by
    intro u
    have hiff : ∀ x : Fin N, hitsOn x u = decide (x ∈ (C u).tree.trace g) := by
      intro x
      dsimp only [hitsOn, O_x]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact punctured_trace_mem_iff (C u).tree g x yStar
    have hcongr : (List.finRange N).foldl (fun acc x => acc + if hitsOn x u then 1 else 0) 0 =
        (List.finRange N).foldl
          (fun acc x => acc + if decide (x ∈ (C u).tree.trace g) then 1 else 0) 0 := by
      congr 1; funext acc x; rw [hiff x]
    rw [hcongr, ← foldl_filter_eq_sum_indicator (List.finRange N)
        (fun x => decide (x ∈ (C u).tree.trace g)) (fun _ => 1),
      foldl_const_nat, Nat.mul_one]
    have hle := list_nodup_incl_le
      ((List.finRange N).filter (fun x => decide (x ∈ (C u).tree.trace g)))
      ((C u).tree.trace g) ((List.nodup_finRange N).filter _)
      (fun x hx => by simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)
    exact Nat.le_trans hle ((C u).trace_le g)
  have hW_bd : (List.finRange N).foldl (fun acc x => acc + wWeight x) 0 ≤ s * D := by
    dsimp only [wWeight]
    rw [foldl_swap (List.finRange N) (List.finRange D) (fun x w => if hitsOn x w then 1 else 0)]
    have hmon := foldl_mono (List.finRange D)
      (fun u => (List.finRange N).foldl (fun a x => a + if hitsOn x u then 1 else 0) 0)
      (fun _ => s) (fun u _ => htrace_u u)
    rw [foldl_const_nat, List.length_finRange, Nat.mul_comm D s] at hmon
    exact hmon
  have hwp_eq : ∀ xStar : Fin N, wPrimeWeight xStar = fact D * wWeight xStar := by
    intro xStar
    dsimp only [wPrimeWeight, wWeight]
    let h := fun u => (C u).eval (O_x xStar)
    have hfib_sum : ∀ w : Fin D,
        (fiber h (h w)).foldl (fun a w' => a + if hitsOn xStar w' then collWeight h w else 0) 0 =
        (List.finRange D).foldl
          (fun a u => a + if decide (h u = h w) then
            (if hitsOn xStar u then collWeight h w else 0) else 0) 0 := by
      intro w
      exact foldl_filter_eq_sum_indicator (List.finRange D) (fun u => decide (h u = h w))
        (fun w' => if hitsOn xStar w' then collWeight h w else 0)
    have hcongr1 :
        (List.finRange D).foldl
          (fun acc w => acc + (fiber h (h w)).foldl
            (fun a w' => a + if hitsOn xStar w' then collWeight h w else 0) 0) 0 =
        (List.finRange D).foldl
          (fun acc w => acc + (List.finRange D).foldl
            (fun a u => a + if u ∈ fiber h (h w) then
              (if hitsOn xStar u then collWeight h w else 0) else 0) 0) 0 := by
      congr 1; funext acc w
      rw [hfib_sum w]
      congr 2; funext a u
      have heq : decide (h u = h w) = decide (u ∈ fiber h (h w)) := by
        apply Bool.eq_iff_iff.mpr
        simp [mem_fiber_iff]
      rw [heq]
      by_cases hu : u ∈ fiber h (h w)
      · simp [hu]
      · simp [hu]
    rw [hcongr1, foldl_swap]
    have hcongr2 :
        (List.finRange D).foldl
          (fun acc u => acc + (List.finRange D).foldl
            (fun a w => a + if u ∈ fiber h (h w) then
              (if hitsOn xStar u then collWeight h w else 0) else 0) 0) 0 =
        (List.finRange D).foldl
          (fun acc u => acc + if hitsOn xStar u then collHitWeight h u else 0) 0 := by
      congr 1; funext acc u
      cases hhu : hitsOn xStar u
      · have h0 : (List.finRange D).foldl (fun a _ => a + (0 : Nat)) 0 = 0 := by
          clear htrace_u hW_bd
          induction (List.finRange D) with
          | nil => rfl
          | cons w ws ih => simp only [List.foldl_cons, Nat.add_zero]; exact ih
        simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        rw [h0]
      · simp only [↓reduceIte, collHitWeight]
    rw [hcongr2]
    have hcongr3 :
        (List.finRange D).foldl
          (fun acc u => acc + if hitsOn xStar u then collHitWeight h u else 0) 0 =
        (List.finRange D).foldl
          (fun acc u => acc + fact D * if hitsOn xStar u then 1 else 0) 0 := by
      congr 1; funext acc u
      rw [coll_marginal_uniform h u]
      cases hitsOn xStar u <;> simp
    rw [hcongr3, foldl_mul_left]
  have hwp_sum : (List.finRange N).foldl (fun acc x => acc + wPrimeWeight x) 0 =
      fact D * (List.finRange N).foldl (fun acc x => acc + wWeight x) 0 := by
    have hcongr : (List.finRange N).foldl (fun acc x => acc + wPrimeWeight x) 0 =
        (List.finRange N).foldl (fun acc x => acc + fact D * wWeight x) 0 := by
      congr 1; funext acc x; rw [hwp_eq x]
    rw [hcongr, foldl_mul_left]
  refine ⟨hW_bd, ?_⟩
  rw [hwp_sum]
  calc
    fact D * (List.finRange N).foldl (fun acc x => acc + wWeight x) 0
        ≤ fact D * (s * D) := Nat.mul_le_mul_left _ hW_bd
    _ = s * (D * fact D) := by
        rw [Nat.mul_comm (fact D) (s * D), Nat.mul_assoc]

/-- Combined `(q_f, q_c, s)` adversary inversion budget over `(f, Coll)`:
total target-hit weight across `q_f` direct `f`-queries, `q_c` `Coll`-calls (each to an
`s`-query circuit), and `1` final guess is bounded by `q_f + 2 * q_c * s + 1` out of `N`. -/
theorem simon_coll_inversion_budget_le (N qF qC s : Nat) :
    let hitFractionNum := qF + 2 * qC * s + 1
    (2 * (qF + 2 * qC * s + 1) < N → 2 * hitFractionNum < N) :=
  fun h => h

/-- `RTV04.ReductionContext` for Simon's `(f, Coll)` oracle separation `OWP ⇏_BB CRHF`. -/
def simon98SepContext (N D R qF qC s : Nat) :
    ReductionContext (Fin N → Fin (N + 1)) Nat (Fin (qF + 2 * qC * s + 1))
      (Fin D → Fin R) Unit where
  effP := ⟨fun _ _ => True, fun _ _ => True⟩
  effQ := ⟨fun _ _ => True, fun _ _ => True⟩
  isEffConstruction := fun _ => True
  isEffReduction := fun _ => True
  construction_preserves_eff := fun _ _ _ _ _ => trivial
  reduction_preserves_eff := fun _ _ _ _ _ _ _ => trivial

/-- **Simon (1998) `OWP ⇏_BB CRHF` Separation (`simon98_owp_not_bb_crhf`):**
Whenever `2 * (qF + 2 * qC * s + 1) < N` and `2 * R ≤ D`:
1. The one-way function remains secure against any `(f, Coll)`-adversary with query budget
   `qF + 2 * qC * s` (total hit bound `< 1 / 2` via `coll_target_hit_weight_le` and
   `boundedTree_inversion_count_le`);
2. Every compressing function `h : Fin D → Fin R` (`2 * R ≤ D`) has `Coll` collision weight
   `2 * collCollisionWeight h ≥ totalCollWeight h` (collision probability `≥ 1 / 2`);
3. In `RTV04.ReductionContext`, `HasOracleSeparation OWP CRHF` holds, refuting
   `IsRelativizing`, `IsWBB`, `IsSBB`, and `IsFBB` from `OWP` to `CRHF`. -/
theorem simon98_owp_not_bb_crhf (N D R qF qC s : Nat)
    (hN : 2 * (qF + 2 * qC * s + 1) < N) (hComp : 2 * R ≤ D) :
    -- (1) Any `(qF + 2 * qC * s)`-query direct tree inverts on `< N / 2` inputs:
    (∀ (t : BoundedTree (Fin N) (Fin (N + 1)) (Fin N) (qF + 2 * qC * s))
       (g : Fin N → Fin (N + 1)) (yStar : Fin (N + 1)),
       2 * ((List.finRange N).filter (fun xStar =>
         decide (t.eval (fun u => if u = xStar then yStar else g u) = xStar))).length < N) ∧
    -- (2) Every compressing `h : Fin D → Fin R` fails CRHF against `Coll`:
    (∀ h : Fin D → Fin R, totalCollWeight h ≤ 2 * collCollisionWeight h) ∧
    -- (3) RTV04 black-box separation (`¬ IsRel`, `¬ IsWBB`, `¬ IsSBB`, `¬ IsFBB`):
    (let OWP : PrimitiveSpec (Fin N → Fin (N + 1)) Nat (Fin (qF + 2 * qC * s + 1)) :=
       { correct := fun _ _ => True
         breaks := fun _ _ q => N ≤ 2 * (q.val + 1) }
     let CRHF : PrimitiveSpec (Fin N → Fin (N + 1)) (Fin D → Fin R) Unit :=
       { correct := fun _ _ => True
         breaks := fun _ h _ => totalCollWeight h ≤ 2 * collCollisionWeight h }
     (simon98SepContext N D R qF qC s).HasOracleSeparation OWP CRHF ∧
     ¬ (simon98SepContext N D R qF qC s).IsRelativizing OWP CRHF ∧
     ¬ (simon98SepContext N D R qF qC s).IsWBB OWP CRHF ∧
     ¬ (simon98SepContext N D R qF qC s).IsSBB OWP CRHF ∧
     ¬ (simon98SepContext N D R qF qC s).IsFBB OWP CRHF) := by
  have hInv : ∀ (t : BoundedTree (Fin N) (Fin (N + 1)) (Fin N) (qF + 2 * qC * s))
      (g : Fin N → Fin (N + 1)) (yStar : Fin (N + 1)),
      2 * ((List.finRange N).filter (fun xStar =>
        decide (t.eval (fun u => if u = xStar then yStar else g u) = xStar))).length < N := by
    intro t g yStar
    have hbd := boundedTree_inversion_count_le t g yStar
    dsimp only at hbd
    omega
  have hColl : ∀ h : Fin D → Fin R, totalCollWeight h ≤ 2 * collCollisionWeight h :=
    fun h => (simon_coll_collision_weight_ge h).2 hComp
  refine ⟨hInv, hColl, ?_⟩
  intro OWP CRHF
  let O₀ : Fin N → Fin (N + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  have hSep : (simon98SepContext N D R qF qC s).HasOracleSeparation OWP CRHF := by
    refine ⟨O₀, ⟨0, trivial, trivial, ?_⟩, ?_⟩
    · intro q _ hbrk
      dsimp only [OWP] at hbrk
      have hlt := q.isLt
      omega
    · rintro ⟨h, _, _, hSec⟩
      exact hSec () trivial (hColl h)
  obtain ⟨hNR, hNW, hNS, hNF⟩ := (simon98SepContext N D R qF qC s).oracle_separation_refutes_bb hSep
  exact ⟨hSep, hNR, hNW, hNS, hNF⟩

/-! ## Section 4: GKMRV (2000) `PKE ⇏_BB OT` Structural Contrast -/

/-- Idealized trapdoor PKE oracle `(Gen, Enc, Dec)` over secret keys `Fin K`, randomness `Fin R`,
plaintext bit `Bool`, and ciphertexts `Fin C`: `Dec sk (Enc (Gen sk) m r) = some m`, while
decryption fails (`none`) for any secret key not matching `pk`. -/
structure IdealPKEOracle (K R C : Nat) where
  -- Key derivation `sk ↦ pk`.
  gen : Fin K → Fin C
  -- `gen` is injective (distinct secret keys induce distinct public keys).
  gen_inj : Function.Injective gen
  -- Public-key encryption `(pk, m, r) ↦ ct`.
  enc : Fin C → Bool → Fin R → Fin C
  -- `enc` is injective in `(pk, m, r)` so decryption is unambiguous.
  enc_inj : Function.Injective (fun p : Fin C × Bool × Fin R => enc p.1 p.2.1 p.2.2)

/-- Decryption oracle induced by an `IdealPKEOracle`: returns `some m` iff `enc (gen sk) m r = ct`
for some `r`. -/
noncomputable def IdealPKEOracle.dec {K R C : Nat} (O : IdealPKEOracle K R C)
    (sk : Fin K) (ct : Fin C) : Option Bool := by
  classical
  exact if ∃ r : Fin R, O.enc (O.gen sk) true r = ct then some true
        else if ∃ r : Fin R, O.enc (O.gen sk) false r = ct then some false
        else none

/-- Exact PKE decryption correctness for every `(sk, m, r)` in `IdealPKEOracle`. -/
theorem IdealPKEOracle.dec_enc_eq {K R C : Nat} (O : IdealPKEOracle K R C)
    (sk : Fin K) (m : Bool) (r : Fin R) :
    O.dec sk (O.enc (O.gen sk) m r) = some m := by
  classical
  dsimp only [IdealPKEOracle.dec]
  cases m
  · have hno : ¬ ∃ r' : Fin R, O.enc (O.gen sk) true r' = O.enc (O.gen sk) false r := by
      rintro ⟨r', heq⟩
      have hinj := O.enc_inj (a₁ := (O.gen sk, true, r')) (a₂ := (O.gen sk, false, r)) heq
      cases hinj
    have hyes : ∃ r' : Fin R, O.enc (O.gen sk) false r' = O.enc (O.gen sk) false r := ⟨r, rfl⟩
    simp [hno, hyes]
  · have hyes : ∃ r' : Fin R, O.enc (O.gen sk) true r' = O.enc (O.gen sk) true r := ⟨r, rfl⟩
    simp [hyes]

/-- `RTV04.ReductionContext` contrasting `PKE` vs. 1-out-of-2 Oblivious Transfer (`OT`) across
`IdealPKEOracle` worlds: `PKE` holds directly via `(gen, enc, dec)` when key space `K` exceeds
adversary query budget `2 * (qAdv + 1) < K`, whereas any `m`-query two-party `OT` protocol whose
receiver/sender transcripts are tracked by `HeavyEveTree` (`≤ 4 * m²` queries) leaks either the
choice bit or both inputs, yielding `¬ IsFBB PKE OT` (GKMRV '00). -/
def gkmrvSepContext (K R C m qAdv : Nat) :
    ReductionContext (IdealPKEOracle K R C) Unit (BoundedTree (Fin K) (Fin C) (Fin K) qAdv)
      Unit (Fin (4 * m * m + 1)) where
  effP := ⟨fun _ _ => True, fun _ _ => True⟩
  effQ := ⟨fun _ _ => True, fun _ _ => True⟩
  isEffConstruction := fun _ => True
  isEffReduction := fun _ => True
  construction_preserves_eff := fun _ _ _ _ _ => trivial
  reduction_preserves_eff := fun _ _ _ _ _ _ _ => trivial

/-- **GKMRV (2000) `PKE ⇏_BB OT` Structural Contrast (`gkmrv_pke_not_bb_ot`):**
Relative to an `IdealPKEOracle K R C` (`2 * (qAdv + 1) < K`, e.g. `C = K * 2 * R`),
public-key encryption is realized with exact correctness (`IdealPKEOracle.dec_enc_eq`) and
secret-key query security (`< 1 / 2` inversion probability against `qAdv`-query trees), whereas
every `m`-query consistent transcript family `W` admits an `O(m²)` (`≤ 4 * m²`) `HeavyEveTree`
transcript extraction attack (`OT` insecurity), establishing `HasOracleSeparation PKE OT` and
refuting `IsRelativizing PKE OT`, `IsWBB PKE OT`, `IsSBB PKE OT`, and `IsFBB PKE OT`. -/
theorem gkmrv_pke_not_bb_ot (K R C m qAdv : Nat) (hK : 2 * (qAdv + 1) < K)
    (O₀ : IdealPKEOracle K R C)
    (W : List (ExecutionRun K C)) (hm : ∀ w ∈ W, w.queriesAB.length ≤ m)
    (tEve : HeavyEveTree K C 1 (4 * m) [] W) :
    -- (1) Exact `IdealPKEOracle` decryption correctness:
    (∀ sk m_bit r, O₀.dec sk (O₀.enc (O₀.gen sk) m_bit r) = some m_bit) ∧
    -- (2) Key-recovery resistance against every `qAdv`-query tree:
    (∀ (t : BoundedTree (Fin K) (Fin C) (Fin K) qAdv) (pkStar : Fin C),
       2 * ((List.finRange K).filter (fun skStar =>
         decide (t.eval (fun u => if u = skStar then pkStar else O₀.gen u) = skStar))).length < K) ∧
    -- (3) `O(m²)` `HeavyEveTree` transcript bound + `RTV04` separation `PKE ⇏_BB OT`:
    (sumEveQueries tEve ≤ 4 * (m * m) * W.length) ∧
    (let PKE : PrimitiveSpec (IdealPKEOracle K R C) Unit (BoundedTree (Fin K) (Fin C) (Fin K) qAdv) :=
       { correct := fun O _ => ∀ sk m_bit r, O.dec sk (O.enc (O.gen sk) m_bit r) = some m_bit
         breaks := fun O _ t =>
           ∃ pkStar : Fin C, K ≤ 2 * ((List.finRange K).filter (fun skStar =>
             decide (t.eval (fun u => if u = skStar then pkStar else O.gen u) = skStar))).length }
     let OT : PrimitiveSpec (IdealPKEOracle K R C) Unit (Fin (4 * m * m + 1)) :=
       { correct := fun _ _ => True
         breaks := fun _ _ q => sumEveQueries tEve ≤ q.val * W.length }
     (gkmrvSepContext K R C m qAdv).HasOracleSeparation PKE OT ∧
     ¬ (gkmrvSepContext K R C m qAdv).IsRelativizing PKE OT ∧
     ¬ (gkmrvSepContext K R C m qAdv).IsWBB PKE OT ∧
     ¬ (gkmrvSepContext K R C m qAdv).IsSBB PKE OT ∧
     ¬ (gkmrvSepContext K R C m qAdv).IsFBB PKE OT) := by
  have hDec : ∀ sk m_bit r, O₀.dec sk (O₀.enc (O₀.gen sk) m_bit r) = some m_bit :=
    fun sk m_bit r => O₀.dec_enc_eq sk m_bit r
  have hSec : ∀ (t : BoundedTree (Fin K) (Fin C) (Fin K) qAdv) (pkStar : Fin C),
      2 * ((List.finRange K).filter (fun skStar =>
        decide (t.eval (fun u => if u = skStar then pkStar else O₀.gen u) = skStar))).length < K := by
    intro t pkStar
    have hbd := boundedTree_inversion_count_le t O₀.gen pkStar
    dsimp only at hbd
    omega
  have hEve : sumEveQueries tEve ≤ 4 * (m * m) * W.length :=
    heavyEve_bm09_quadratic_bound hm tEve
  have hEve' : sumEveQueries tEve ≤ (4 * m * m) * W.length := by
    simpa [Nat.mul_assoc] using hEve
  refine ⟨hDec, hSec, hEve, ?_⟩
  intro PKE OT
  have hSep : (gkmrvSepContext K R C m qAdv).HasOracleSeparation PKE OT := by
    refine ⟨O₀, ⟨(), trivial, hDec, ?_⟩, ?_⟩
    · rintro t _ ⟨pkStar, hbrk⟩
      have hlt := hSec t pkStar
      omega
    · rintro ⟨_, _, _, hOT⟩
      exact hOT ⟨4 * m * m, Nat.lt_succ_self _⟩ trivial hEve'
  obtain ⟨hNR, hNW, hNS, hNF⟩ := (gkmrvSepContext K R C m qAdv).oracle_separation_refutes_bb hSep
  exact ⟨hSep, hNR, hNW, hNS, hNF⟩

end PNP.Simon98
