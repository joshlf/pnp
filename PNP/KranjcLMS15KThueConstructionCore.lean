/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KranjcLMS15TernarySquareFreeCore

/-!
# Constructive 2k-Symbol k-Thue Sequences and Linear 2-Thue Construction (Kranjc et al. 2015)

This module formalizes Section 2 (`k`-Thue sequences on `2k` symbols for `k >= 3`) and the linear
`2`-Thue sequence `tau_2` of Section 3 from:
- Jaka Kranjc, Borut Luzar, Martina Mockovciakova, and Roman Sotak,
  *"On a generalization of Thue sequences"*,
  *The Electronic Journal of Combinatorics*, Vol. 22(2) (2015), Paper P2.33,
  `doi:10.37236/4817`.

## Main Components

1. **Section 2 Construction (`tau_k`), Claims 4-6, Theorem 3, and NC1 (Section 1):**
   - `Sym2k k` (`a_s` and `b_t` symbols with bijection `sym2kToFin` onto `Fin (2 * k)`).
   - `tauKOf w k hk` replacing `alpha`, `beta`, `gamma` by cyclic shifts `0, 1, 2 (mod k)` of
     `b_1 ... b_k` preceded by `a_1 ... a_k`.
   - **Claim 4** (`claim4_ab_determines_block`, `claim4_ba_determines_block`): adjacent `(a, b)`
     and `(b, a)` transitions in any `j`-subsequence (`1 <= j <= k`) uniquely identify the
     replacement block for `k >= 3`.
   - Guarded **Claim 5** (`tauKOf_rep_len_ge_two`, `claim5_shift_left_a`, `claim5_reduce_a_start`):
     establishes `r >= 2` before left-shifting an `a`-started repetition.
   - **Claim 6** (`claim6_b_to_a_start`): every `b`-started repetition yields an `a`-started
     repetition.
   - **Theorem 3** (`theorem3_kThue_2k_inf`, `theorem3_kThue_2k_fin`): for every `k >= 3`,
     `tauK k` is an infinite `k`-Thue sequence on `2k` symbols (yielding finite `k`-Thue words of
     every length `L`).
   - **Negative Control NC1** (`nc1_theorem3_k2_fails`): sharpness of `k >= 3`, certifying that
     the `k = 2` construction collapses `alpha` and `gamma` blocks and contains a repetition.
2. **Section 3 Linear 2-Thue Sequence `tau_2`, Properties 1-2, Claims 11-12, Theorem 10, NC2 (Section 2):**
   - `Sym4` (`a, b, c, d`), `block4`, `tau2Of`, `tau2 := tau2Of tau1`, and Klein-4 symmetries
     preserving `{a, b}` and `{c, d}` (`Klein4`, `applyKlein4`).
   - **Property 1** (`property1_tau2Of`, `tau2Of_pair_partner`) and guarded **Property 2**
     (`property2_tau2Of_guarded`, requiring `tau_1[0] in {alpha, gamma}`), together with
     **Negative Control NC2** (`nc2_property2_fails_for_beta_start`) showing Property 2 fails when
     `tau_1[0] = beta`.
   - **Claim 11** (`claim11_no_rep_le_eight`), **Claim 12** (`claim12_no_odd_block_rep`), and
     **Theorem 10** (`theorem10_tau2Of_twoThue`, `theorem10_tau2_twoThue`) proved for all `k >= 0`
     with the direct `sym4Partner` bijection for `tau_odd`/`tau_even`.
-/

set_option autoImplicit false

namespace PNP.KranjcLMS15KThueConstructionCore

open PNP.KranjcLMS15TernarySquareFreeCore

/-! ## Section 1: Theorem 3 (2k-Symbol k-Thue Sequences for k >= 3) and NC1 -/

/-- The `2k`-symbol alphabet `{a_0, ..., a_{k-1}, b_0, ..., b_{k-1}}` used in Section 2. -/
inductive Sym2k (k : Nat) where
  -- An `a`-symbol `a_s` (`0 <= s < k`).
  | a (idx : Fin k)
  -- A `b`-symbol `b_t` (`0 <= t < k`).
  | b (idx : Fin k)
  deriving DecidableEq, Repr

/-- Bijection from `Sym2k k` to `Fin (2 * k)`. -/
def sym2kToFin {k : Nat} : Sym2k k -> Fin (2 * k)
  | Sym2k.a idx => Fin.mk idx.val (by have := idx.isLt; omega)
  | Sym2k.b idx => Fin.mk (k + idx.val) (by have := idx.isLt; omega)

/-- Inverse bijection from `Fin (2 * k)` to `Sym2k k`. -/
def finToSym2k {k : Nat} (x : Fin (2 * k)) : Sym2k k :=
  if h : x.val < k then
    Sym2k.a (Fin.mk x.val h)
  else
    Sym2k.b (Fin.mk (x.val - k) (by have := x.isLt; omega))

/-- `sym2kToFin` is injective. -/
theorem sym2kToFin_inj {k : Nat} (x y : Sym2k k) (h : sym2kToFin x = sym2kToFin y) : x = y := by
  have hval := Fin.val_eq_of_eq h
  cases x with
  | a ix =>
    cases y with
    | a iy =>
      simp only [sym2kToFin] at hval
      exact congrArg Sym2k.a (Fin.ext hval)
    | b iy =>
      simp only [sym2kToFin] at hval
      have hx := ix.isLt
      omega
  | b ix =>
    cases y with
    | a iy =>
      simp only [sym2kToFin] at hval
      have hy := iy.isLt
      omega
    | b iy =>
      simp only [sym2kToFin] at hval
      exact congrArg Sym2k.b (Fin.ext (by omega))

/-- Left inverse identity `finToSym2k (sym2kToFin x) = x`. -/
theorem finToSym2k_sym2kToFin {k : Nat} (x : Sym2k k) : finToSym2k (sym2kToFin x) = x := by
  cases x with
  | a ix =>
    simp [sym2kToFin, finToSym2k, ix.isLt]
  | b ix =>
    have hnot : Not (k + ix.val < k) := by omega
    simp [sym2kToFin, finToSym2k, hnot]

/-- Cyclic shift of the `b`-block associated with each ternary symbol (`alpha -> 0`, `beta -> 1`,
`gamma -> 2`). -/
def triShift : Tri -> Nat
  | Tri.alpha => 0
  | Tri.beta => 1
  | Tri.gamma => 2

/-- For `k >= 3`, the shifts `0, 1, 2` are pairwise distinct modulo `k`. -/
theorem triShift_mod_inj {k : Nat} (hk : 3 <= k) {x y : Tri}
    (h : triShift x % k = triShift y % k) : x = y := by
  cases x <;> cases y <;> simp only [triShift] at h
  all_goals try rfl
  all_goals
    have h0 : 0 % k = 0 := Nat.mod_eq_of_lt (by omega)
    have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 % k = 2 := Nat.mod_eq_of_lt (by omega)
    omega

/-- Construct `tau_k` from an arbitrary infinite ternary word `w : Nat -> Tri` for `k > 0`. -/
def tauKOf (w : Nat -> Tri) (k : Nat) (hk : 0 < k) (p : Nat) : Sym2k k :=
  let q := p / (2 * k)
  let r := p % (2 * k)
  if hr : r < k then
    Sym2k.a (Fin.mk r hr)
  else
    Sym2k.b (Fin.mk ((r - k + triShift (w q)) % k) (Nat.mod_lt _ hk))

/-- Canonical Section 2 infinite `k`-Thue sequence `tauK k hk := tauKOf triWord k hk`. -/
def tauK (k : Nat) (hk : 0 < k) : Nat -> Sym2k k :=
  tauKOf triWord k hk

/-- Check whether a `Sym2k k` symbol is an `a`-symbol. -/
def isASym {k : Nat} : Sym2k k -> Bool
  | Sym2k.a _ => true
  | Sym2k.b _ => false

/-- `tauKOf w k hk p` is an `a`-symbol iff `p % (2 * k) < k`. -/
theorem tauKOf_isASym (w : Nat -> Tri) (k : Nat) (hk : 0 < k) (p : Nat) :
    isASym (tauKOf w k hk p) = decide (p % (2 * k) < k) := by
  simp only [tauKOf]
  by_cases hr : p % (2 * k) < k
  . simp [hr, isASym]
  . simp [hr, isASym]

/-- Modulo cancellation helper: `(c + x) % k = (c + y) % k -> x % k = y % k`. -/
private theorem mod_cancel_left {k c x y : Nat} (hk : 0 < k)
    (h : (c + x) % k = (c + y) % k) : x % k = y % k := by
  have h1 := Nat.add_mod c x k
  have h2 := Nat.add_mod c y k
  rw [h] at h1
  have h3 : (c % k + x % k) % k = (c % k + y % k) % k := by rw [<- h1, h2]
  have hc := Nat.mod_lt c hk
  have hx := Nat.mod_lt x hk
  have hy := Nat.mod_lt y hk
  have hred : forall a b, a < k -> b < k ->
      (a + b) % k = (if a + b < k then a + b else a + b - k) := by
    intro a b ha hb
    by_cases hlt : a + b < k
    . simp only [hlt, ite_true]; exact Nat.mod_eq_of_lt hlt
    . simp only [hlt, ite_false]
      have heq : a + b = k + (a + b - k) := by omega
      conv => lhs; rw [heq]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hred (c % k) (x % k) hc hx, hred (c % k) (y % k) hc hy] at h3
  by_cases hcx : c % k + x % k < k <;> by_cases hcy : c % k + y % k < k <;>
    simp only [hcx, hcy, ite_true, ite_false] at h3 <;> omega

/-- Equal `a`-symbols in `tauKOf` have identical offsets modulo `2 * k`. -/
private theorem tauKOf_a_eq_mod {w : Nat -> Tri} {k : Nat} (hk : 0 < k) {p1 p2 : Nat}
    (ha1 : p1 % (2 * k) < k) (heq : tauKOf w k hk p1 = tauKOf w k hk p2) :
    p1 % (2 * k) = p2 % (2 * k) := by
  have ha2 : p2 % (2 * k) < k := by
    have h1 := congrArg isASym heq
    rw [tauKOf_isASym, tauKOf_isASym] at h1
    have ht : decide (p1 % (2 * k) < k) = true := decide_eq_true ha1
    rw [ht] at h1
    exact of_decide_eq_true h1.symm
  simp only [tauKOf, ha1, ha2, dite_true] at heq
  injection heq with hfin
  exact Fin.val_eq_of_eq hfin

/-- **Claim 4 (a-then-b case):** if `p1` is an `a`-symbol followed at step `j` (`1 <= j <= k`) by
a `b`-symbol, and `p2` matches both symbols, then `p1` and `p2` share offset modulo `2 * k`,
lie in the same replacement block as `p1 + j` and `p2 + j`, and have identical ternary blocks
`w (p1 / (2 * k)) = w (p2 / (2 * k))`. -/
theorem claim4_ab_determines_block {w : Nat -> Tri} {k j p1 p2 : Nat}
    (hk : 3 <= k) (_hj1 : 1 <= j) (hjk : j <= k)
    (ha1 : isASym (tauKOf w k (by omega) p1) = true)
    (hb1 : isASym (tauKOf w k (by omega) (p1 + j)) = false)
    (heq1 : tauKOf w k (by omega) p1 = tauKOf w k (by omega) p2)
    (heq2 : tauKOf w k (by omega) (p1 + j) = tauKOf w k (by omega) (p2 + j)) :
    p1 % (2 * k) = p2 % (2 * k) /\
    (p1 + j) / (2 * k) = p1 / (2 * k) /\
    (p2 + j) / (2 * k) = p2 / (2 * k) /\
    w (p1 / (2 * k)) = w (p2 / (2 * k)) := by
  have hk_pos : 0 < k := by omega
  have hr1_lt : p1 % (2 * k) < k := by
    rw [tauKOf_isASym] at ha1; exact of_decide_eq_true ha1
  have hr_eq : p1 % (2 * k) = p2 % (2 * k) := tauKOf_a_eq_mod hk_pos hr1_lt heq1
  have hr2_lt : p2 % (2 * k) < k := by omega
  have h1j_ge : Not ((p1 + j) % (2 * k) < k) := by
    rw [tauKOf_isASym] at hb1; exact of_decide_eq_false hb1
  have h2j_ge : Not ((p2 + j) % (2 * k) < k) := by
    have h2b : isASym (tauKOf w k hk_pos (p2 + j)) = false := by rw [<- heq2]; exact hb1
    rw [tauKOf_isASym] at h2b; exact of_decide_eq_false h2b
  have hq1_eq : (p1 + j) / (2 * k) = p1 / (2 * k) := by
    have hd := Nat.div_add_mod p1 (2 * k)
    have heq : p1 + j = 2 * k * (p1 / (2 * k)) + (p1 % (2 * k) + j) := by omega
    have hdiv0 : (p1 % (2 * k) + j) / (2 * k) = 0 := Nat.div_eq_of_lt (by omega)
    conv => lhs; rw [heq]
    rw [Nat.mul_add_div (by omega), hdiv0, Nat.add_zero]
  have hq2_eq : (p2 + j) / (2 * k) = p2 / (2 * k) := by
    have hd := Nat.div_add_mod p2 (2 * k)
    have heq : p2 + j = 2 * k * (p2 / (2 * k)) + (p2 % (2 * k) + j) := by omega
    have hdiv0 : (p2 % (2 * k) + j) / (2 * k) = 0 := Nat.div_eq_of_lt (by omega)
    conv => lhs; rw [heq]
    rw [Nat.mul_add_div (by omega), hdiv0, Nat.add_zero]
  have hm1 : (p1 + j) % (2 * k) = p1 % (2 * k) + j := by
    have hd1 := Nat.div_add_mod p1 (2 * k)
    have hd2 := Nat.div_add_mod (p1 + j) (2 * k)
    rw [hq1_eq] at hd2
    omega
  have hm2 : (p2 + j) % (2 * k) = p2 % (2 * k) + j := by
    have hd1 := Nat.div_add_mod p2 (2 * k)
    have hd2 := Nat.div_add_mod (p2 + j) (2 * k)
    rw [hq2_eq] at hd2
    omega
  simp only [tauKOf, h1j_ge, h2j_ge, dite_false] at heq2
  injection heq2 with hbfin
  have hbval := Fin.val_eq_of_eq hbfin
  simp only [hm1, hm2, hq1_eq, hq2_eq, hr_eq] at hbval
  have hsh := mod_cancel_left hk_pos hbval
  exact And.intro hr_eq (And.intro hq1_eq (And.intro hq2_eq (triShift_mod_inj hk hsh)))

/-- **Claim 4 (b-then-a case):** if `p1` is a `b`-symbol followed at step `j` (`1 <= j <= k`) by
an `a`-symbol, and `p2` matches both symbols, then `p1` and `p2` share offset modulo `2 * k` and
belong to identical ternary replacement blocks `w (p1 / (2 * k)) = w (p2 / (2 * k))`. -/
theorem claim4_ba_determines_block {w : Nat -> Tri} {k j p1 p2 : Nat}
    (hk : 3 <= k) (hj1 : 1 <= j) (hjk : j <= k)
    (hb1 : isASym (tauKOf w k (by omega) p1) = false)
    (ha1 : isASym (tauKOf w k (by omega) (p1 + j)) = true)
    (heq1 : tauKOf w k (by omega) p1 = tauKOf w k (by omega) p2)
    (heq2 : tauKOf w k (by omega) (p1 + j) = tauKOf w k (by omega) (p2 + j)) :
    p1 % (2 * k) = p2 % (2 * k) /\ w (p1 / (2 * k)) = w (p2 / (2 * k)) := by
  have hk_pos : 0 < k := by omega
  have h1_ge : Not (p1 % (2 * k) < k) := by
    rw [tauKOf_isASym] at hb1; exact of_decide_eq_false hb1
  have h2_ge : Not (p2 % (2 * k) < k) := by
    have hb2 : isASym (tauKOf w k hk_pos p2) = false := by rw [<- heq1]; exact hb1
    rw [tauKOf_isASym] at hb2; exact of_decide_eq_false hb2
  have h1j_lt : (p1 + j) % (2 * k) < k := by
    rw [tauKOf_isASym] at ha1; exact of_decide_eq_true ha1
  have hj_mod_eq : (p1 + j) % (2 * k) = (p2 + j) % (2 * k) :=
    tauKOf_a_eq_mod hk_pos h1j_lt heq2
  have h2j_lt : (p2 + j) % (2 * k) < k := by omega
  have hr1_lt : p1 % (2 * k) < 2 * k := Nat.mod_lt p1 (by omega)
  have hr2_lt : p2 % (2 * k) < 2 * k := Nat.mod_lt p2 (by omega)
  have hwrap : forall p, Not (p % (2 * k) < k) -> (p + j) % (2 * k) < k ->
      p % (2 * k) + j = 2 * k + (p + j) % (2 * k) := by
    intro p hge hlt
    have hlt2k : p % (2 * k) < 2 * k := Nat.mod_lt p (by omega)
    have hm := Nat.add_mod p j (2 * k)
    have hjm : j % (2 * k) = j := Nat.mod_eq_of_lt (by omega)
    rw [hjm] at hm
    cases Nat.lt_or_ge (p % (2 * k) + j) (2 * k) with
    | inl hno =>
      rw [Nat.mod_eq_of_lt hno] at hm
      omega
    | inr hyes =>
      have heq : p % (2 * k) + j = 2 * k + (p % (2 * k) + j - 2 * k) := by omega
      have hlt_sub : p % (2 * k) + j - 2 * k < 2 * k := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub] at hm
      omega
  have hwrap1 := hwrap p1 h1_ge h1j_lt
  have hwrap2 := hwrap p2 h2_ge h2j_lt
  have hr_eq : p1 % (2 * k) = p2 % (2 * k) := by omega
  simp only [tauKOf, h1_ge, h2_ge, dite_false] at heq1
  injection heq1 with hbfin
  have hbval := Fin.val_eq_of_eq hbfin
  simp only [hr_eq] at hbval
  have hsh := mod_cancel_left hk_pos hbval
  exact And.intro hr_eq (triShift_mod_inj hk hsh)

/-- Two distinct indices in the same replacement block at distance `r * j` (`1 <= j <= k`, `r > 0`)
cannot carry the same symbol in `tauKOf`: hence any repetition endpoint `i + r * j` lies in a
strictly later replacement block (`i / (2 * k) < (i + r * j) / (2 * k)`). -/
theorem tauKOf_eq_imp_diff_block {w : Nat -> Tri} {k j i r : Nat}
    (hk : 0 < k) (hj1 : 1 <= j) (_hjk : j <= k) (hr : 0 < r)
    (heq : tauKOf w k hk i = tauKOf w k hk (i + r * j)) :
    i / (2 * k) < (i + r * j) / (2 * k) := by
  have hrj_pos : 0 < r * j := Nat.mul_pos hr (by omega)
  have hle : i / (2 * k) <= (i + r * j) / (2 * k) := Nat.div_le_div_right (by omega)
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr hqeq =>
    exfalso
    have hdi := Nat.div_add_mod i (2 * k)
    have hdj := Nat.div_add_mod (i + r * j) (2 * k)
    rw [<- hqeq] at hdj
    have hmod : (i + r * j) % (2 * k) = i % (2 * k) + r * j := by omega
    have hlt2k : (i + r * j) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    by_cases ha : i % (2 * k) < k
    . have hmod_eq := tauKOf_a_eq_mod hk ha heq
      omega
    . have h2_ge : Not ((i + r * j) % (2 * k) < k) := by omega
      simp only [tauKOf, ha, h2_ge, dite_false] at heq
      injection heq with hbfin
      have hbval := Fin.val_eq_of_eq hbfin
      simp only [<- hqeq, hmod] at hbval
      have hsub1 : i % (2 * k) + r * j - k + triShift (w (i / (2 * k))) =
          (i % (2 * k) - k + triShift (w (i / (2 * k)))) + r * j := by omega
      rw [hsub1] at hbval
      have h0 : (i % (2 * k) - k + triShift (w (i / (2 * k))) + 0) % k =
          (i % (2 * k) - k + triShift (w (i / (2 * k))) + r * j) % k := by
        simpa [Nat.add_zero] using hbval
      have hrj_mod : 0 % k = (r * j) % k := mod_cancel_left hk h0
      have hrj_lt : r * j < k := by omega
      have hrm : (r * j) % k = r * j := Nat.mod_eq_of_lt hrj_lt
      have h0m : 0 % k = 0 := Nat.zero_mod k
      omega

/-- Guard for Claim 5: every `j`-subsequence repetition (`1 <= j <= k`) in `tauKOf` has block
length `r >= 2` (adjacent `j`-spaced symbols are never equal). -/
theorem tauKOf_rep_len_ge_two {w : Nat -> Tri} {k j i r : Nat}
    (hk : 0 < k) (hj1 : 1 <= j) (hjk : j <= k) (hr : 0 < r)
    (heq : tauKOf w k hk i = tauKOf w k hk (i + r * j)) : 2 <= r := by
  have hdiff := tauKOf_eq_imp_diff_block hk hj1 hjk hr heq
  cases Nat.lt_or_ge r 2 with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have hr1 : r = 1 := by omega
    subst hr1
    simp only [Nat.one_mul] at heq hdiff
    have hdi := Nat.div_add_mod i (2 * k)
    have hdj := Nat.div_add_mod (i + j) (2 * k)
    have hlt_i : i % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hlt_j : (i + j) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hle_div : i / (2 * k) + 1 <= (i + j) / (2 * k) := hdiff
    have hmul := Nat.mul_le_mul_left (2 * k) hle_div
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hwrap : i % (2 * k) + j >= 2 * k := by omega
    have ha_i : Not (i % (2 * k) < k) := by omega
    have ha_j : (i + j) % (2 * k) < k := by omega
    have hsym := congrArg isASym heq
    rw [tauKOf_isASym, tauKOf_isASym] at hsym
    have h1 : decide (i % (2 * k) < k) = false := decide_eq_false ha_i
    have h2 : decide ((i + j) % (2 * k) < k) = true := decide_eq_true ha_j
    rw [h1, h2] at hsym
    cases hsym

/-- **Claim 5** (guarded with `r >= 2`): a `j`-subsequence repetition in `tauKOf` starting with
`a_s` (`j <= s < k`) shifts left by `j` to a repetition starting with `a_{s - j}`. -/
theorem claim5_shift_left_a {w : Nat -> Tri} {k j i r : Nat} {s : Fin k}
    (hk : 0 < k) (hj1 : 1 <= j) (hjk : j <= k) (hr : 0 < r)
    (hstart : tauKOf w k hk i = Sym2k.a s) (hs : j <= s.val)
    (hrep : forall m, m < r -> tauKOf w k hk (i + m * j) = tauKOf w k hk (i + (r + m) * j)) :
    2 <= r /\ j <= i /\
    tauKOf w k hk (i - j) = Sym2k.a (Fin.mk (s.val - j) (by have := s.isLt; omega)) /\
    forall m, m < r ->
      tauKOf w k hk (i - j + m * j) = tauKOf w k hk (i - j + (r + m) * j) := by
  have h0 : tauKOf w k hk i = tauKOf w k hk (i + r * j) := by
    simpa [Nat.zero_mul, Nat.add_zero] using hrep 0 hr
  have hr2 : 2 <= r := tauKOf_rep_len_ge_two hk hj1 hjk hr h0
  have ha_i : i % (2 * k) < k := by
    have h1 := congrArg isASym hstart
    rw [tauKOf_isASym] at h1
    exact of_decide_eq_true h1
  have hmod_i : i % (2 * k) = s.val := by
    simp only [tauKOf, ha_i, dite_true] at hstart
    injection hstart with hfin
    exact Fin.val_eq_of_eq hfin
  have hi_ge : j <= i := by
    have hd := Nat.div_add_mod i (2 * k)
    omega
  have hmod_rj : (i + r * j) % (2 * k) = s.val := by
    rw [<- hmod_i]
    exact (tauKOf_a_eq_mod hk ha_i h0).symm
  have hsub_mod1 : (i - j) % (2 * k) = s.val - j := by
    have hd := Nat.div_add_mod i (2 * k)
    have hsub : i - j = 2 * k * (i / (2 * k)) + (s.val - j) := by omega
    have hs_lt := s.isLt
    rw [hsub, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub_mod2 : (i - j + r * j) % (2 * k) = s.val - j := by
    have hd := Nat.div_add_mod (i + r * j) (2 * k)
    have hsub : i - j + r * j = 2 * k * ((i + r * j) / (2 * k)) + (s.val - j) := by omega
    have hs_lt := s.isLt
    rw [hsub, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt_sub : s.val - j < k := by have := s.isLt; omega
  have hleft_a : tauKOf w k hk (i - j) = Sym2k.a (Fin.mk (s.val - j) hlt_sub) := by
    have hlt1 : (i - j) % (2 * k) < k := by omega
    simp only [tauKOf, hlt1, dite_true]
    congr 1; apply Fin.ext; exact hsub_mod1
  have hright_a : tauKOf w k hk (i - j + r * j) = Sym2k.a (Fin.mk (s.val - j) hlt_sub) := by
    have hlt2 : (i - j + r * j) % (2 * k) < k := by omega
    simp only [tauKOf, hlt2, dite_true]
    congr 1; apply Fin.ext; exact hsub_mod2
  refine And.intro hr2 (And.intro hi_ge (And.intro hleft_a ?_))
  intro m hm
  cases m with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [hleft_a, hright_a]
  | succ m' =>
    have heq1 : i - j + (m' + 1) * j = i + m' * j := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have heq2 : i - j + (r + (m' + 1)) * j = i + (r + m') * j := by
      have hmul : (r + (m' + 1)) * j = (r + m') * j + j := by
        have ha : r + (m' + 1) = (r + m') + 1 := by omega
        rw [ha, Nat.add_mul, Nat.one_mul]
      omega
    rw [heq1, heq2]
    exact hrep m' (by omega)

/-- Iterated Claim 5: any `a`-started `j`-subsequence repetition yields one starting with
`a_s` where `s.val < j`. -/
theorem claim5_reduce_a_start {w : Nat -> Tri} {k j r : Nat}
    (hk : 0 < k) (hj1 : 1 <= j) (hjk : j <= k) (hr : 0 < r) :
    forall (n : Nat) (i : Nat) (s : Fin k),
      s.val <= n ->
      tauKOf w k hk i = Sym2k.a s ->
      (forall m, m < r -> tauKOf w k hk (i + m * j) = tauKOf w k hk (i + (r + m) * j)) ->
      Exists fun i' => Exists fun s' : Fin k =>
        s'.val < j /\ tauKOf w k hk i' = Sym2k.a s' /\
        forall m, m < r -> tauKOf w k hk (i' + m * j) = tauKOf w k hk (i' + (r + m) * j) := by
  intro n
  induction n with
  | zero =>
    intro i s hle hstart hrep
    exact Exists.intro i (Exists.intro s (And.intro (by omega) (And.intro hstart hrep)))
  | succ n ih =>
    intro i s hle hstart hrep
    cases Nat.lt_or_ge s.val j with
    | inl hlt =>
      exact Exists.intro i (Exists.intro s (And.intro hlt (And.intro hstart hrep)))
    | inr hge =>
      have hsh := claim5_shift_left_a hk hj1 hjk hr hstart hge hrep
      exact ih (i - j) (Fin.mk (s.val - j) (by have := s.isLt; omega))
        (by dsimp; omega) hsh.2.2.1 hsh.2.2.2

/-- Helper: clean well-founded least index satisfying `P : Nat -> Bool`. -/
private theorem exists_least_bool (P : Nat -> Bool) :
    forall N, P N = true ->
      Exists fun p => p <= N /\ P p = true /\ forall m, m < p -> P m = false := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    by_cases hex : Exists fun m => m < N /\ P m = true
    . cases hex with
      | intro m hm =>
        cases ih m hm.1 hm.2 with
        | intro p hp =>
          exact Exists.intro p (And.intro (by omega) hp.2)
    . refine Exists.intro N (And.intro (Nat.le_refl N) (And.intro hN ?_))
      intro m hm
      cases hpm : P m with
      | false => rfl
      | true => exfalso; exact hex (Exists.intro m (And.intro hm hpm))

/-- A contiguous run of `b`-symbols at stride `j` (`1 <= j <= k`) stays inside a single
replacement block. -/
private theorem b_run_same_block {w : Nat -> Tri} {k j x : Nat}
    (hk : 0 < k) (_hj1 : 1 <= j) (hjk : j <= k) :
    forall M,
      (forall d, d <= M -> isASym (tauKOf w k hk (x + d * j)) = false) ->
      (x + M * j) / (2 * k) = x / (2 * k) /\
      (x + M * j) % (2 * k) = x % (2 * k) + M * j := by
  intro M
  induction M with
  | zero =>
    intro _; simp
  | succ m ih =>
    intro hall
    have hprev := ih (fun d hd => hall d (by omega))
    have hbm := hall m (by omega)
    have hbm1 := hall (m + 1) (Nat.le_refl _)
    rw [tauKOf_isASym] at hbm hbm1
    have hge_m : Not ((x + m * j) % (2 * k) < k) := of_decide_eq_false hbm
    have hge_m1 : Not ((x + (m + 1) * j) % (2 * k) < k) := of_decide_eq_false hbm1
    have hstep : x + (m + 1) * j = (x + m * j) + j := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hstep] at hge_m1 |-
    have hlt_m : (x + m * j) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hno_wrap : (x + m * j) % (2 * k) + j < 2 * k := by
      cases Nat.lt_or_ge ((x + m * j) % (2 * k) + j) (2 * k) with
      | inl hlt => exact hlt
      | inr hge =>
        exfalso
        have hmod : ((x + m * j) + j) % (2 * k) = (x + m * j) % (2 * k) + j - 2 * k := by
          have hd := Nat.div_add_mod (x + m * j) (2 * k)
          have hm1 : 2 * k * ((x + m * j) / (2 * k) + 1) =
              2 * k * ((x + m * j) / (2 * k)) + 2 * k := by
            rw [Nat.mul_add, Nat.mul_one]
          have heq : (x + m * j) + j =
              2 * k * ((x + m * j) / (2 * k) + 1) + ((x + m * j) % (2 * k) + j - 2 * k) := by
            omega
          rw [heq, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    have hdm := Nat.div_add_mod (x + m * j) (2 * k)
    have heq_next : (x + m * j) + j =
        2 * k * ((x + m * j) / (2 * k)) + ((x + m * j) % (2 * k) + j) := by omega
    have hdiv_next : ((x + m * j) + j) / (2 * k) = (x + m * j) / (2 * k) := by
      rw [heq_next, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hno_wrap, Nat.add_zero]
    have hmod_next : ((x + m * j) + j) % (2 * k) = (x + m * j) % (2 * k) + j := by
      rw [heq_next, Nat.mul_add_mod, Nat.mod_eq_of_lt hno_wrap]
    have hmul_step : (m + 1) * j = m * j + j := by rw [Nat.add_mul, Nat.one_mul]
    rw [hdiv_next, hmod_next, hprev.1, hprev.2]
    exact And.intro rfl (by omega)

/-- Stepping from a `b`-symbol to a `b`-symbol in a strictly later block in steps of `j <= k`
must hit an `a`-symbol strictly before reaching the endpoint. -/
private theorem exists_a_before_endpoint {w : Nat -> Tri} {k j i r : Nat}
    (hk : 0 < k) (hj1 : 1 <= j) (hjk : j <= k) (_hr : 0 < r)
    (hdiff : i / (2 * k) < (i + r * j) / (2 * k))
    (hb0 : isASym (tauKOf w k hk i) = false)
    (hb_end : isASym (tauKOf w k hk (i + r * j)) = false) :
    Exists fun m => 1 <= m /\ m < r /\ isASym (tauKOf w k hk (i + m * j)) = true := by
  by_cases hex : Exists fun m => m < r /\ isASym (tauKOf w k hk (i + m * j)) = true
  . cases hex with
    | intro m hm =>
      have hm_pos : 1 <= m := by
        cases m with
        | zero =>
          exfalso
          simp only [Nat.zero_mul, Nat.add_zero] at hm
          rw [hb0] at hm
          cases hm.2
        | succ _ => omega
      exact Exists.intro m (And.intro hm_pos hm)
  . exfalso
    have hall : forall d, d <= r -> isASym (tauKOf w k hk (i + d * j)) = false := by
      intro d hd
      cases Nat.lt_or_eq_of_le hd with
      | inr heq => rw [heq]; exact hb_end
      | inl hlt =>
        cases hv : isASym (tauKOf w k hk (i + d * j)) with
        | false => rfl
        | true => exfalso; exact hex (Exists.intro d (And.intro hlt hv))
    have hrun := b_run_same_block hk hj1 hjk r hall
    omega

/-- **Claim 6:** if there is a `j`-subsequence repetition (`1 <= j <= k`) in `tauKOf` starting
with a `b`-symbol (for `k >= 3`), then there is also a `j`-subsequence repetition starting with
an `a`-symbol. -/
theorem claim6_b_to_a_start {w : Nat -> Tri} {k j i r : Nat}
    (hk : 3 <= k) (hj1 : 1 <= j) (hjk : j <= k) (hr : 0 < r)
    (hb0 : isASym (tauKOf w k (by omega) i) = false)
    (hrep : forall m, m < r ->
      tauKOf w k (by omega) (i + m * j) = tauKOf w k (by omega) (i + (r + m) * j)) :
    Exists fun i' =>
      isASym (tauKOf w k (by omega) i') = true /\
      forall m, m < r ->
        tauKOf w k (by omega) (i' + m * j) = tauKOf w k (by omega) (i' + (r + m) * j) := by
  have hk_pos : 0 < k := by omega
  have h0 : tauKOf w k hk_pos i = tauKOf w k hk_pos (i + r * j) := by
    simpa [Nat.zero_mul, Nat.add_zero] using hrep 0 hr
  have hr2 : 2 <= r := tauKOf_rep_len_ge_two hk_pos hj1 hjk hr h0
  have hdiff : i / (2 * k) < (i + r * j) / (2 * k) :=
    tauKOf_eq_imp_diff_block hk_pos hj1 hjk hr h0
  have hb_end : isASym (tauKOf w k hk_pos (i + r * j)) = false := by rw [<- h0]; exact hb0
  cases exists_a_before_endpoint hk_pos hj1 hjk hr hdiff hb0 hb_end with
  | intro m0 hm0 =>
    cases exists_least_bool (fun m => isASym (tauKOf w k hk_pos (i + m * j))) m0 hm0.2.2 with
    | intro p hp =>
      have hp_pos : 1 <= p := by
        cases p with
        | zero =>
          exfalso
          simp only [Nat.zero_mul, Nat.add_zero] at hp
          rw [hb0] at hp
          cases hp.2.1
        | succ _ => omega
      have hp_lt : p < r := by omega
      cases hlast : isASym (tauKOf w k hk_pos (i + (r - 1) * j)) with
      | true =>
        -- Subcase 6A: `i + (r - 1) * j` is an `a`-symbol -> shift left by `j`.
        have hba := claim4_ba_determines_block hk hj1 hjk
          (p1 := i + (p - 1) * j) (p2 := i + (r + (p - 1)) * j)
          (hp.2.2 (p - 1) (by omega))
          (by
            have heq : i + (p - 1) * j + j = i + p * j := by
              have h1 : p = (p - 1) + 1 := by omega
              conv => rhs; rw [h1]
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            rw [heq]; exact hp.2.1)
          (hrep (p - 1) (by omega))
          (by
            have heq1 : i + (p - 1) * j + j = i + p * j := by
              have h1 : p = (p - 1) + 1 := by omega
              conv => rhs; rw [h1]
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            have heq2 : i + (r + (p - 1)) * j + j = i + (r + p) * j := by
              have h1 : r + p = (r + (p - 1)) + 1 := by omega
              rw [h1, Nat.add_mul (r + (p - 1)) 1 j, Nat.one_mul, Nat.add_assoc]
            rw [heq1, heq2]; exact hrep p hp_lt)
        have hrun1 := b_run_same_block (w := w) hk_pos hj1 hjk (x := i) (p - 1)
          (fun d hd => hp.2.2 d (by omega))
        have hrun2 := b_run_same_block (w := w) hk_pos hj1 hjk (x := i + r * j) (p - 1)
          (fun d hd => by
            have heq : i + r * j + d * j = i + (r + d) * j := by
              rw [Nat.add_mul, Nat.add_assoc]
            rw [heq, <- hrep d (by omega)]
            exact hp.2.2 d (by omega))
        have hmod_add : (i + r * j + (p - 1) * j) % (2 * k) =
            (i + (r + (p - 1)) * j) % (2 * k) := by
          congr 1; rw [Nat.add_mul, Nat.add_assoc]
        have hi_mod_eq : i % (2 * k) = (i + r * j) % (2 * k) := by
          have h1 := hba.1
          rw [<- hmod_add, hrun1.2, hrun2.2] at h1
          omega
        have hi_ge_k : k <= i % (2 * k) := by
          rw [tauKOf_isASym] at hb0
          have hnot := of_decide_eq_false hb0
          omega
        have hi_ge_j : j <= i := by
          have hd := Nat.div_add_mod i (2 * k)
          omega
        have hlast_lt : (i + (r - 1) * j) % (2 * k) < k := by
          rw [tauKOf_isASym] at hlast
          exact of_decide_eq_true hlast
        have hstep_rj : i + r * j = (i + (r - 1) * j) + j := by
          have h1 : r = (r - 1) + 1 := by omega
          conv => lhs; rw [h1]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        have hsub_mod : (i - j) % (2 * k) = (i + (r - 1) * j) % (2 * k) := by
          have hdi := Nat.div_add_mod i (2 * k)
          have hdr := Nat.div_add_mod (i + (r - 1) * j) (2 * k)
          have hmod_rj : (i + r * j) % (2 * k) = (i + (r - 1) * j) % (2 * k) + j := by
            rw [hstep_rj]
            have heq : (i + (r - 1) * j) + j =
                2 * k * ((i + (r - 1) * j) / (2 * k)) + ((i + (r - 1) * j) % (2 * k) + j) := by
              omega
            rw [heq, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          have heq_sub : i - j = 2 * k * (i / (2 * k)) + (i % (2 * k) - j) := by omega
          have hlt_sub : i % (2 * k) - j < 2 * k := by
            have hlt_i := Nat.mod_lt i (by omega : 0 < 2 * k); omega
          rw [heq_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_sub]
          omega
        have hleft_eq : tauKOf w k hk_pos (i - j) = tauKOf w k hk_pos (i + (r - 1) * j) := by
          have hlt1 : (i - j) % (2 * k) < k := by omega
          simp only [tauKOf, hlt1, hlast_lt, dite_true]
          congr 1; apply Fin.ext; exact hsub_mod
        refine Exists.intro (i - j) (And.intro ?_ ?_)
        . rw [hleft_eq]; exact hlast
        . intro m hm
          cases m with
          | zero =>
            simp only [Nat.zero_mul, Nat.add_zero]
            have heq : i - j + r * j = i + (r - 1) * j := by omega
            rw [heq]; exact hleft_eq
          | succ m' =>
            have heq1 : i - j + (m' + 1) * j = i + m' * j := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have heq2 : i - j + (r + (m' + 1)) * j = i + (r + m') * j := by
              have h1 : r + (m' + 1) = (r + m') + 1 := by omega
              rw [h1, Nat.add_mul, Nat.one_mul]; omega
            rw [heq1, heq2]
            exact hrep m' (by omega)
      | false =>
        -- Subcase 6B: `i + (r - 1) * j` is a `b`-symbol -> shift right by `p * j`.
        have hp_le : p <= r - 2 := by
          cases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hp_lt) with
          | inl hlt => omega
          | inr heq =>
            exfalso
            rw [heq] at hp
            rw [hlast] at hp
            cases hp.2.1
        have hex_q : isASym (tauKOf w k hk_pos (i + (r - 1 - (r - 1 - p)) * j)) = true := by
          have heq : r - 1 - (r - 1 - p) = p := by omega
          rw [heq]; exact hp.2.1
        cases exists_least_bool
            (fun q => isASym (tauKOf w k hk_pos (i + (r - 1 - q) * j))) (r - 1 - p) hex_q with
        | intro q hq =>
          have hq_pos : 1 <= q := by
            cases q with
            | zero =>
              exfalso
              simp only [Nat.sub_zero] at hq
              rw [hlast] at hq
              cases hq.2.1
            | succ _ => omega
          have hq_le : q <= r - 1 - p := hq.1
          have hab := claim4_ab_determines_block hk hj1 hjk
            (p1 := i + (r - 1 - q) * j) (p2 := i + (r + (r - 1 - q)) * j)
            hq.2.1
            (by
              have heq : i + (r - 1 - q) * j + j = i + (r - 1 - (q - 1)) * j := by
                have h1 : r - 1 - (q - 1) = (r - 1 - q) + 1 := by omega
                rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              rw [heq]; exact hq.2.2 (q - 1) (by omega))
            (hrep (r - 1 - q) (by omega))
            (by
              have heq1 : i + (r - 1 - q) * j + j = i + (r - q) * j := by
                have h1 : r - q = (r - 1 - q) + 1 := by omega
                rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              have heq2 : i + (r + (r - 1 - q)) * j + j = i + (r + (r - q)) * j := by
                have h1 : r + (r - q) = (r + (r - 1 - q)) + 1 := by omega
                rw [h1, Nat.add_mul (r + (r - 1 - q)) 1 j, Nat.one_mul, Nat.add_assoc]
              rw [heq1, heq2]; exact hrep (r - q) (by omega))
          let x1 := i + (r - q) * j
          let x2 := i + (r + (r - q)) * j
          have hx1_step : x1 = i + (r - 1 - q) * j + j := by
            simp only [x1]
            have h1 : r - q = (r - 1 - q) + 1 := by omega
            rw [h1, Nat.add_mul (r - 1 - q) 1 j, Nat.one_mul, Nat.add_assoc]
          have hx2_step : x2 = i + (r + (r - 1 - q)) * j + j := by
            simp only [x2]
            have h1 : r + (r - q) = (r + (r - 1 - q)) + 1 := by omega
            rw [h1, Nat.add_mul (r + (r - 1 - q)) 1 j, Nat.one_mul, Nat.add_assoc]
          have hwx : w (x1 / (2 * k)) = w (x2 / (2 * k)) := by
            rw [hx1_step, hx2_step, hab.2.1, hab.2.2.1]
            exact hab.2.2.2
          have hmx : x1 % (2 * k) = x2 % (2 * k) := by
            have hd1 := Nat.div_add_mod (i + (r - 1 - q) * j) (2 * k)
            have hd1' := Nat.div_add_mod x1 (2 * k)
            have hd2 := Nat.div_add_mod (i + (r + (r - 1 - q)) * j) (2 * k)
            have hd2' := Nat.div_add_mod x2 (2 * k)
            have hq1 : x1 / (2 * k) = (i + (r - 1 - q) * j) / (2 * k) := by
              rw [hx1_step]; exact hab.2.1
            have hq2 : x2 / (2 * k) = (i + (r + (r - 1 - q)) * j) / (2 * k) := by
              rw [hx2_step]; exact hab.2.2.1
            rw [hq1] at hd1'
            rw [hq2] at hd2'
            have hm0 := hab.1
            omega
          have hall_b : forall d, d <= q + p - 1 ->
              isASym (tauKOf w k hk_pos (x1 + d * j)) = false := by
            intro d hd
            cases Nat.lt_or_ge d q with
            | inl hlt =>
              have heq : x1 + d * j = i + (r - 1 - (q - 1 - d)) * j := by
                simp only [x1]
                have h1 : (r - q) + d = r - 1 - (q - 1 - d) := by omega
                rw [Nat.add_assoc, <- Nat.add_mul, h1]
              rw [heq]
              exact hq.2.2 (q - 1 - d) (by omega)
            | inr hge =>
              have heq : x1 + d * j = i + (r + (d - q)) * j := by
                simp only [x1]
                have h1 : (r - q) + d = r + (d - q) := by omega
                rw [Nat.add_assoc, <- Nat.add_mul, h1]
              rw [heq, <- hrep (d - q) (by omega)]
              exact hp.2.2 (d - q) (by omega)
          have hrun_full := b_run_same_block hk_pos hj1 hjk (q + p - 1) hall_b
          have htail_eq : forall u, u < p ->
              tauKOf w k hk_pos (i + (r + u) * j) = tauKOf w k hk_pos (i + (r + (r + u)) * j) := by
            intro u hu
            let d := q + u
            have hd_le : d <= q + p - 1 := by omega
            have hrun_d := b_run_same_block hk_pos hj1 hjk d
              (fun e he => hall_b e (by omega))
            have hlt2k : x1 % (2 * k) + d * j < 2 * k := by
              rw [<- hrun_d.2]; exact Nat.mod_lt _ (by omega)
            have hge_k : k <= x1 % (2 * k) + d * j := by
              have hbd := hall_b d hd_le
              rw [tauKOf_isASym, hrun_d.2] at hbd
              have hnot := of_decide_eq_false hbd
              omega
            have hlt_x2 : x2 % (2 * k) + d * j < 2 * k := by omega
            have hdiv2 : (x2 + d * j) / (2 * k) = x2 / (2 * k) := by
              have hdx2 := Nat.div_add_mod x2 (2 * k)
              have heq : x2 + d * j = 2 * k * (x2 / (2 * k)) + (x2 % (2 * k) + d * j) := by omega
              conv => lhs; rw [heq]
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_x2, Nat.add_zero]
            have hmod2 : (x2 + d * j) % (2 * k) = x2 % (2 * k) + d * j := by
              have hdx2 := Nat.div_add_mod x2 (2 * k)
              have heq : x2 + d * j = 2 * k * (x2 / (2 * k)) + (x2 % (2 * k) + d * j) := by omega
              conv => lhs; rw [heq]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_x2]
            have h1eq : i + (r + u) * j = x1 + d * j := by
              simp only [x1, d]
              have h1 : (r - q) + (q + u) = r + u := by omega
              rw [Nat.add_assoc, <- Nat.add_mul, h1]
            have h2eq : i + (r + (r + u)) * j = x2 + d * j := by
              simp only [x2, d]
              have h1 : (r + (r - q)) + (q + u) = r + (r + u) := by omega
              rw [Nat.add_assoc, <- Nat.add_mul, h1]
            rw [h1eq, h2eq]
            have hn1 : Not ((x1 + d * j) % (2 * k) < k) := by rw [hrun_d.2]; omega
            have hn2 : Not ((x2 + d * j) % (2 * k) < k) := by rw [hmod2, <- hmx]; omega
            simp only [tauKOf, hn1, hn2, dite_false]
            congr 1
            apply Fin.ext
            simp only [hrun_d.1, hrun_d.2, hdiv2, hmod2, hwx, hmx]
          refine Exists.intro (i + p * j) (And.intro hp.2.1 ?_)
          intro m hm
          cases Nat.lt_or_ge (p + m) r with
          | inl hlt =>
            have heq1 : i + p * j + m * j = i + (p + m) * j := by
              rw [Nat.add_mul, Nat.add_assoc]
            have heq2 : i + p * j + (r + m) * j = i + (r + (p + m)) * j := by
              have h1 : p + (r + m) = r + (p + m) := by omega
              rw [Nat.add_assoc, <- Nat.add_mul, h1]
            rw [heq1, heq2]
            exact hrep (p + m) hlt
          | inr hge =>
            let u := p + m - r
            have hu_lt : u < p := by omega
            have heq1 : i + p * j + m * j = i + (r + u) * j := by
              have h1 : p + m = r + u := by omega
              rw [Nat.add_assoc, <- Nat.add_mul, h1]
            have heq2 : i + p * j + (r + m) * j = i + (r + (r + u)) * j := by
              have h1 : p + (r + m) = r + (r + u) := by omega
              rw [Nat.add_assoc, <- Nat.add_mul, h1]
            rw [heq1, heq2]
            exact htail_eq u hu_lt

/-- **Theorem 3** (general form): for every `k >= 3` and every infinite ternary Thue word `w`,
the `2k`-symbol sequence `tauKOf w k` is infinite `k`-Thue. -/
theorem theorem3_tauKOf_kThue {w : Nat -> Tri} (hw : IsThueInf w)
    {k : Nat} (hk : 3 <= k) : IsKThueInf k (tauKOf w k (by omega)) := by
  have hk_pos : 0 < k := by omega
  rw [isKThueInf_iff]
  intro j hj1 hjk i0 r hr hrep0
  -- First obtain an `a`-started repetition via Claim 6 if needed.
  have ha_rep : Exists fun i1 =>
      isASym (tauKOf w k hk_pos i1) = true /\
      forall m, m < r ->
        tauKOf w k hk_pos (i1 + m * j) = tauKOf w k hk_pos (i1 + (r + m) * j) := by
    cases ha0 : isASym (tauKOf w k hk_pos i0) with
    | true => exact Exists.intro i0 (And.intro ha0 hrep0)
    | false => exact claim6_b_to_a_start hk hj1 hjk hr ha0 hrep0
  cases ha_rep with
  | intro i1 hi1 =>
    have hlt1 : i1 % (2 * k) < k := by
      have h := hi1.1; rw [tauKOf_isASym] at h; exact of_decide_eq_true h
    let s1 : Fin k := Fin.mk (i1 % (2 * k)) hlt1
    have hstart1 : tauKOf w k hk_pos i1 = Sym2k.a s1 := by
      simp only [tauKOf, hlt1, dite_true, s1]
    -- Reduce starting `a`-symbol index below `j` via Claim 5.
    cases claim5_reduce_a_start hk_pos hj1 hjk hr s1.val i1 s1 (Nat.le_refl _) hstart1 hi1.2 with
    | intro i hi =>
      cases hi with
      | intro s hs =>
        have hlt_i : i % (2 * k) < k := by
          have h := congrArg isASym hs.2.1
          rw [tauKOf_isASym] at h
          exact of_decide_eq_true h
        have hmod_i : i % (2 * k) = s.val := by
          have h := hs.2.1
          simp only [tauKOf, hlt_i, dite_true] at h
          injection h with hfin
          exact Fin.val_eq_of_eq hfin
        have h0 : tauKOf w k hk_pos i = tauKOf w k hk_pos (i + r * j) := by
          simpa [Nat.zero_mul, Nat.add_zero] using hs.2.2 0 hr
        have hmod_rj : (i + r * j) % (2 * k) = i % (2 * k) :=
          (tauKOf_a_eq_mod hk_pos hlt_i h0).symm
        have hdiff : i / (2 * k) < (i + r * j) / (2 * k) :=
          tauKOf_eq_imp_diff_block hk_pos hj1 hjk hr h0
        let q0 := i / (2 * k)
        let d := (i + r * j) / (2 * k) - q0
        have hd_pos : 0 < d := by omega
        have hrj_eq : r * j = d * (2 * k) := by
          have hdi := Nat.div_add_mod i (2 * k)
          have hdj := Nat.div_add_mod (i + r * j) (2 * k)
          have hmul : 2 * k * (q0 + d) = 2 * k * q0 + d * (2 * k) := by
            rw [Nat.mul_add, Nat.mul_comm (2 * k) d]
          have hq : (i + r * j) / (2 * k) = q0 + d := by omega
          rw [hq, hmul] at hdj
          have hdi' : 2 * k * q0 + i % (2 * k) = i := hdi
          omega
        -- Produce a repetition of block length `d` starting at `q0` in `w`.
        apply hw
        refine Exists.intro q0 (Exists.intro d (And.intro hd_pos ?_))
        intro u hu
        -- Choose `m` as the largest integer with `i + m * j < (q0 + u) * (2 * k) + k`.
        let target := (q0 + u) * (2 * k) + k
        have hdi := Nat.div_add_mod i (2 * k)
        have hi_lt_target : i < target := by
          have hle : 2 * k * (i / (2 * k)) <= (q0 + u) * (2 * k) := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_right (2 * k) (by omega)
          omega
        let m := (target - 1 - i) / j
        have hm_le : i + m * j < target := by
          have hmul : m * j <= target - 1 - i := Nat.div_mul_le_self (target - 1 - i) j
          omega
        have hm1_ge : target <= i + (m + 1) * j := by
          have hdiv : j * m + (target - 1 - i) % j = target - 1 - i :=
            Nat.div_add_mod (target - 1 - i) j
          have hmod_lt := Nat.mod_lt (target - 1 - i) (by omega : 0 < j)
          have hmul : (m + 1) * j = j * m + j := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        have hm_ge_blk : (q0 + u) * (2 * k) <= i + m * j := by
          have hmul : (m + 1) * j = m * j + j := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hm1_lt_next : i + (m + 1) * j < (q0 + u + 1) * (2 * k) := by
          have h1 : (q0 + u + 1) * (2 * k) = (q0 + u) * (2 * k) + 2 * k := by
            rw [Nat.add_mul, Nat.one_mul]
          have hmul : (m + 1) * j = m * j + j := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hm1_lt_r : m + 1 < r := by
          have hle : (q0 + u + 1) * (2 * k) <= (q0 + d) * (2 * k) :=
            Nat.mul_le_mul_right _ (by omega)
          have htot : i + r * j = (q0 + d) * (2 * k) + s.val := by
            have h1 : (q0 + d) * (2 * k) = q0 * (2 * k) + d * (2 * k) := Nat.add_mul q0 d (2 * k)
            have hc : 2 * k * q0 = q0 * (2 * k) := Nat.mul_comm (2 * k) q0
            have hdi' : q0 * (2 * k) + s.val = i := by
              rw [<- hc, <- hmod_i]; exact hdi
            rw [hrj_eq, h1]
            omega
          have hlt_mul : (m + 1) * j < r * j := by omega
          exact Nat.lt_of_mul_lt_mul_right hlt_mul
        have hlt_rem1 : i + m * j - (q0 + u) * (2 * k) < 2 * k := by omega
        have hm_div : (i + m * j) / (2 * k) = q0 + u := by
          have hrem : i + m * j = 2 * k * (q0 + u) + (i + m * j - (q0 + u) * (2 * k)) := by
            have hc := Nat.mul_comm (2 * k) (q0 + u); omega
          conv => lhs; rw [hrem]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_rem1, Nat.add_zero]
        have hm_mod : (i + m * j) % (2 * k) < k := by
          have hrem : i + m * j = 2 * k * (q0 + u) + (i + m * j - (q0 + u) * (2 * k)) := by
            have hc := Nat.mul_comm (2 * k) (q0 + u); omega
          conv => lhs; rw [hrem]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem1]
          omega
        have hm1_mod : Not ((i + m * j + j) % (2 * k) < k) := by
          have hstep : i + m * j + j = i + (m + 1) * j := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [hstep]
          have h1 : (q0 + u + 1) * (2 * k) = (q0 + u) * (2 * k) + 2 * k := by
            rw [Nat.add_mul, Nat.one_mul]
          have hlt_rem2 : i + (m + 1) * j - (q0 + u) * (2 * k) < 2 * k := by omega
          have hrem : i + (m + 1) * j =
              2 * k * (q0 + u) + (i + (m + 1) * j - (q0 + u) * (2 * k)) := by
            have hc := Nat.mul_comm (2 * k) (q0 + u); omega
          rw [hrem, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem2]
          omega
        have hab := claim4_ab_determines_block hk hj1 hjk
          (p1 := i + m * j) (p2 := i + (r + m) * j)
          (by rw [tauKOf_isASym]; exact decide_eq_true hm_mod)
          (by rw [tauKOf_isASym]; exact decide_eq_false hm1_mod)
          (hs.2.2 m (by omega))
          (by
            have h1 : i + m * j + j = i + (m + 1) * j := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            have h2 : i + (r + m) * j + j = i + (r + (m + 1)) * j := by
              have ha : r + (m + 1) = (r + m) + 1 := by omega
              rw [ha, Nat.add_mul (r + m) 1 j, Nat.one_mul, Nat.add_assoc]
            rw [h1, h2]; exact hs.2.2 (m + 1) hm1_lt_r)
        have hdiv_rm : (i + (r + m) * j) / (2 * k) = q0 + d + u := by
          have h1 : i + (r + m) * j = (i + m * j) + 2 * k * d := by
            rw [Nat.add_mul, hrj_eq, Nat.mul_comm d (2 * k)]; omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), hm_div]
          omega
        have hres := hab.2.2.2
        rw [hm_div, hdiv_rm] at hres
        exact hres

/-- **Theorem 3** (infinite `Fin (2 * k)` form): for every `k >= 3`, there is an explicit
infinite `k`-Thue sequence on `2k` symbols. -/
theorem theorem3_kThue_2k_inf (k : Nat) (hk : 3 <= k) :
    IsKThueInf k (fun p => sym2kToFin (tauK k (by omega) p)) :=
  isKThueInf_comp_inj sym2kToFin_inj (theorem3_tauKOf_kThue triWord_isThueInf hk)

/-- **Theorem 3** (finite arbitrary-length form): for every `k >= 3` and every length `L`,
there exists a `k`-Thue sequence of length `L` using `2k` symbols. -/
theorem theorem3_kThue_2k_fin (k L : Nat) (hk : 3 <= k) :
    Exists fun w : Fin L -> Fin (2 * k) => IsKThueFin k w :=
  Exists.intro (fun i => sym2kToFin (tauK k (by omega) i.val))
    (isKThueFin_prefix_of_inf (theorem3_kThue_2k_inf k hk) L)

/-- **Negative Control NC1 (Sharpness of `k >= 3` in Theorem 3):** at `k = 2`, the Section 2
block substitution collapses `alpha` and `gamma` (`triShift alpha % 2 = 0 = triShift gamma % 2`),
and `tauK 2` fails to be `2`-Thue (already failing `1`-Thue at indices `8..15` where
`triWord 2 = gamma` and `triWord 3 = alpha` produce identical length-`4` blocks). -/
theorem nc1_theorem3_k2_fails :
    triShift Tri.alpha % 2 = triShift Tri.gamma % 2 /\
    Not (IsKThueInf 2 (tauK 2 (by omega))) := by
  constructor
  . rfl
  . intro h2
    have htm : thueMorse 0 = false /\ thueMorse 1 = true /\ thueMorse 2 = true /\
        thueMorse 3 = false /\ thueMorse 4 = true := by
      have h0 : thueMorse 0 = false := by rw [thueMorse]; simp
      have h1 : thueMorse 1 = true := by
        simpa [h0] using thueMorse_two_mul_add_one 0
      have h2' : thueMorse 2 = true := by
        simpa [h1] using thueMorse_two_mul 1
      have h3 : thueMorse 3 = false := by
        simpa [h1] using thueMorse_two_mul_add_one 1
      have h4 : thueMorse 4 = true := by
        simpa [h2'] using thueMorse_two_mul 2
      exact And.intro h0 (And.intro h1 (And.intro h2' (And.intro h3 h4)))
    have htw2 : triWord 2 = Tri.gamma := by
      simp [triWord, tmZeroPos, htm.2.2.1, htm.2.2.2.1]
    have htw3 : triWord 3 = Tri.alpha := by
      simp [triWord, tmZeroPos, htm.2.2.2.1, htm.2.2.2.2]
    rw [isKThueInf_iff] at h2
    apply h2 1 (by omega) (by omega) 8 4 (by omega)
    intro m hm
    have hm_cases : m = 0 \/ m = 1 \/ m = 2 \/ m = 3 := by omega
    rcases hm_cases with h | h | h | h <;>
      subst h <;>
      simp [tauK, tauKOf, htw2, htw3, triShift]

/-! ## Section 2: Linear 2-Thue Sequence `tau_2`, Properties 1-2, Theorem 10, and NC2 -/

/-- Four-symbol alphabet `{a, b, c, d}` used for `tau_2` and cyclic `2`-Thue sequences. -/
inductive Sym4 where
  -- Symbol `a`.
  | a
  -- Symbol `b`.
  | b
  -- Symbol `c`.
  | c
  -- Symbol `d`.
  | d
  deriving DecidableEq, Repr

/-- Bijection from `Sym4` to `Fin 4`. -/
def sym4ToFin : Sym4 -> Fin 4
  | Sym4.a => Fin.mk 0 (by omega)
  | Sym4.b => Fin.mk 1 (by omega)
  | Sym4.c => Fin.mk 2 (by omega)
  | Sym4.d => Fin.mk 3 (by omega)

/-- `sym4ToFin` is injective. -/
theorem sym4ToFin_inj (x y : Sym4) (h : sym4ToFin x = sym4ToFin y) : x = y := by
  cases x <;> cases y <;> simp [sym4ToFin] at h |-

/-- Check whether a `Sym4` symbol belongs to `{a, b}` (vs. `{c, d}`). -/
def sym4IsAB : Sym4 -> Bool
  | Sym4.a => true
  | Sym4.b => true
  | Sym4.c => false
  | Sym4.d => false

/-- Involution pairing `a <-> b` and `c <-> d` (used for `tau_odd`/`tau_even` in Theorem 10). -/
def sym4Partner : Sym4 -> Sym4
  | Sym4.a => Sym4.b
  | Sym4.b => Sym4.a
  | Sym4.c => Sym4.d
  | Sym4.d => Sym4.c

/-- `sym4Partner` is an involution. -/
theorem sym4Partner_invol (x : Sym4) : sym4Partner (sym4Partner x) = x := by
  cases x <;> rfl

/-- `sym4Partner` has no fixed points. -/
theorem sym4Partner_ne (x : Sym4) : Not (sym4Partner x = x) := by
  cases x <;> decide

/-- Four-symbol replacement block mapping `Quad` (`alpha, beta, gamma, delta`) to
`abcd, abdc, bacd, badc`. -/
def block4 : Quad -> Fin 4 -> Sym4
  | Quad.alpha, Fin.mk 0 _ => Sym4.a
  | Quad.alpha, Fin.mk 1 _ => Sym4.b
  | Quad.alpha, Fin.mk 2 _ => Sym4.c
  | Quad.alpha, Fin.mk 3 _ => Sym4.d
  | Quad.beta,  Fin.mk 0 _ => Sym4.a
  | Quad.beta,  Fin.mk 1 _ => Sym4.b
  | Quad.beta,  Fin.mk 2 _ => Sym4.d
  | Quad.beta,  Fin.mk 3 _ => Sym4.c
  | Quad.gamma, Fin.mk 0 _ => Sym4.b
  | Quad.gamma, Fin.mk 1 _ => Sym4.a
  | Quad.gamma, Fin.mk 2 _ => Sym4.c
  | Quad.gamma, Fin.mk 3 _ => Sym4.d
  | Quad.delta, Fin.mk 0 _ => Sym4.b
  | Quad.delta, Fin.mk 1 _ => Sym4.a
  | Quad.delta, Fin.mk 2 _ => Sym4.d
  | Quad.delta, Fin.mk 3 _ => Sym4.c

/-- `block4` is injective: two `Quad` symbols with the same 4-symbol block are equal. -/
theorem block4_inj {q1 q2 : Quad}
    (h0 : block4 q1 (Fin.mk 0 (by omega)) = block4 q2 (Fin.mk 0 (by omega)))
    (h2 : block4 q1 (Fin.mk 2 (by omega)) = block4 q2 (Fin.mk 2 (by omega))) : q1 = q2 := by
  cases q1 <;> cases q2 <;> simp [block4] at h0 h2 |-

/-- Infinite 4-symbol sequence `tau2Of u : Nat -> Sym4` obtained by expanding each `Quad` symbol
of `u` via `block4`. -/
def tau2Of (u : Nat -> Quad) (p : Nat) : Sym4 :=
  block4 (u (p / 4)) (Fin.mk (p % 4) (Nat.mod_lt _ (by omega)))

/-- Canonical Section 3 sequence `tau2 := tau2Of tau1`. -/
def tau2 : Nat -> Sym4 :=
  tau2Of tau1

/-- **Property 1:** in `tau2Of u`, symbols `a` and `b` appear at 0-indexed positions `0, 1 (mod 4)`
(1-indexed `1, 2 (mod 4)`) and `c, d` at 0-indexed `2, 3 (mod 4)` (1-indexed `3, 0 (mod 4)`). -/
theorem property1_tau2Of (u : Nat -> Quad) (p : Nat) :
    sym4IsAB (tau2Of u p) = decide (p % 4 < 2) := by
  simp only [tau2Of]
  have hlt : p % 4 < 4 := Nat.mod_lt p (by omega)
  have hcases : p % 4 = 0 \/ p % 4 = 1 \/ p % 4 = 2 \/ p % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;>
    (cases u (p / 4) <;> simp [h, block4, sym4IsAB])

/-- Adjacent even/odd partner identity in `tau2Of u` (`2*q + 1` is always `sym4Partner` of `2*q`). -/
theorem tau2Of_pair_partner (u : Nat -> Quad) (q : Nat) :
    tau2Of u (2 * q + 1) = sym4Partner (tau2Of u (2 * q)) := by
  simp only [tau2Of]
  have hdiv : (2 * q + 1) / 4 = (2 * q) / 4 := by omega
  have hcases : (2 * q) % 4 = 0 \/ (2 * q) % 4 = 2 := by omega
  rcases hcases with h | h
  . have h1 : (2 * q + 1) % 4 = 1 := by omega
    rw [hdiv]
    cases u ((2 * q) / 4) <;> simp [h, h1, block4, sym4Partner]
  . have h1 : (2 * q + 1) % 4 = 3 := by omega
    rw [hdiv]
    cases u ((2 * q) / 4) <;> simp [h, h1, block4, sym4Partner]

/-- Symmetric partner identity (`2*q` is `sym4Partner` of `2*q + 1`). -/
theorem tau2Of_pair_partner_rev (u : Nat -> Quad) (q : Nat) :
    tau2Of u (2 * q) = sym4Partner (tau2Of u (2 * q + 1)) := by
  rw [tau2Of_pair_partner, sym4Partner_invol]

/-- Block `(c, d)` vs `(d, c)` positions in `tau2Of u` depend solely on `isAG (u q)`. -/
theorem tau2Of_cd_of_isAG (u : Nat -> Quad) (q : Nat) :
    (isAG (u q) = true ->
      tau2Of u (4 * q + 2) = Sym4.c /\ tau2Of u (4 * q + 3) = Sym4.d) /\
    (isAG (u q) = false ->
      tau2Of u (4 * q + 2) = Sym4.d /\ tau2Of u (4 * q + 3) = Sym4.c) := by
  have hd2 : (4 * q + 2) / 4 = q := by omega
  have hd3 : (4 * q + 3) / 4 = q := by omega
  have hm2 : (4 * q + 2) % 4 = 2 := by omega
  have hm3 : (4 * q + 3) % 4 = 3 := by omega
  constructor
  . intro h; cases hu : u q <;> simp [isAG, hu] at h
    all_goals simp [tau2Of, hd2, hd3, hm2, hm3, hu, block4]
  . intro h; cases hu : u q <;> simp [isAG, hu] at h
    all_goals simp [tau2Of, hd2, hd3, hm2, hm3, hu, block4]

/-- **Property 2** (guarded with explicit `isAG (u 0) = true`, i.e., `tau_1[0] in {alpha, gamma}`):
in `tau2Of u`, the pairs `cd` and `dc` strictly alternate every four symbols, with `cd` at
0-indexed `p % 8 = 2` (1-indexed `i = 3 (mod 8)`) and `dc` at 0-indexed `p % 8 = 6`
(1-indexed `i = 7 (mod 8)`). -/
theorem property2_tau2Of_guarded {u : Nat -> Quad}
    (halt : forall i, isAG (u (i + 1)) = !(isAG (u i)))
    (hstart : isAG (u 0) = true) (p : Nat) :
    (p % 8 = 2 -> tau2Of u p = Sym4.c /\ tau2Of u (p + 1) = Sym4.d) /\
    (p % 8 = 6 -> tau2Of u p = Sym4.d /\ tau2Of u (p + 1) = Sym4.c) := by
  constructor
  . intro hp
    let q := p / 4
    have hq_even : q % 2 = 0 := by omega
    have hp_eq : p = 4 * q + 2 := by omega
    have hp1_eq : p + 1 = 4 * q + 3 := by omega
    have hag : isAG (u q) = true := by
      have h := quad_alt_class halt 0 q
      simp only [Nat.zero_add, hq_even, ite_true, hstart] at h
      exact h
    rw [hp1_eq, hp_eq]
    exact (tau2Of_cd_of_isAG u q).1 hag
  . intro hp
    let q := p / 4
    have hq_odd : Not (q % 2 = 0) := by omega
    have hp_eq : p = 4 * q + 2 := by omega
    have hp1_eq : p + 1 = 4 * q + 3 := by omega
    have hag : isAG (u q) = false := by
      have h := quad_alt_class halt 0 q
      simp only [Nat.zero_add, hq_odd, ite_false, hstart] at h
      exact h
    rw [hp1_eq, hp_eq]
    exact (tau2Of_cd_of_isAG u q).2 hag

/-- Guarded Property 2 instantiated on canonical `tau2`. -/
theorem property2_tau2 (p : Nat) :
    (p % 8 = 2 -> tau2 p = Sym4.c /\ tau2 (p + 1) = Sym4.d) /\
    (p % 8 = 6 -> tau2 p = Sym4.d /\ tau2 (p + 1) = Sym4.c) :=
  property2_tau2Of_guarded tau1_strict_alternation (by rw [tau1_zero]; rfl) p

/-- **Negative Control NC2 (Property 2 guard necessity):** shifting `tau1` by 1 produces an
infinite strictly alternating Thue sequence `u` starting at `u 0 = Quad.beta`, for which
`tau2Of u 2 = Sym4.d` and `tau2Of u 3 = Sym4.c`, falsifying unguarded Property 2. -/
theorem nc2_property2_fails_for_beta_start :
    let u : Nat -> Quad := fun n => tau1 (n + 1)
    IsThueInf u /\
    (forall i, isAG (u (i + 1)) = !(isAG (u i))) /\
    u 0 = Quad.beta /\
    tau2Of u 2 = Sym4.d /\ tau2Of u 3 = Sym4.c := by
  intro u
  have htm0 : thueMorse 0 = false := by rw [thueMorse]; simp
  have htm1 : thueMorse 1 = true := by simpa [htm0] using thueMorse_two_mul_add_one 0
  have htm2 : thueMorse 2 = true := by simpa [htm1] using thueMorse_two_mul 1
  have htw0 : triWord 0 = Tri.alpha := triWord_zero
  have htw1 : triWord 1 = Tri.beta := by
    simp [triWord, tmZeroPos, htm1, htm2]
  have hu0 : u 0 = Quad.beta := by
    have hnd : needsDelta (triWord 0) (triWord 1) = false := by
      simp [needsDelta, htw0, htw1]
    have hpos1 : tau1Pos triWord 1 = 1 := by
      simp [tau1Pos, hnd]
    have h := tau1Of_at_pos triWord 1
    rw [hpos1, htw1] at h
    exact h
  refine And.intro ?_ (And.intro ?_ (And.intro hu0 ?_))
  . rw [<- isKThueInf_one_iff]
    have h1 : IsKThueInf 1 tau1 := (isKThueInf_one_iff tau1).mpr tau1_isThueInf
    have hsh := isKThueInf_shift 1 h1
    have heq : (fun n => tau1 (1 + n)) = u := by
      funext n; simp only [u, Nat.add_comm]
    rw [<- heq]; exact hsh
  . intro i
    exact tau1_strict_alternation (i + 1)
  . simp [tau2Of, hu0, block4]

/-- Any `1`-subsequence repetition of block length `t > 0` in `tau2Of u` must satisfy `t % 4 = 0`
(simultaneously proving **Claim 12** and ruling out `t = 1, 2, 3`). -/
theorem tau2Of_rep_block_mod4_zero {u : Nat -> Quad} {k t : Nat} (ht : 0 < t)
    (hrep : forall i, i < t -> tau2Of u (k + i) = tau2Of u (k + t + i)) :
    t % 4 = 0 := by
  have hpar_eq : forall i, i < t -> decide ((k + i) % 4 < 2) = decide ((k + t + i) % 4 < 2) := by
    intro i hi
    have h := congrArg sym4IsAB (hrep i hi)
    rw [property1_tau2Of, property1_tau2Of] at h
    exact h
  have ht_ne1 : Not (t = 1) := by
    intro ht1
    subst ht1
    have h0 := hrep 0 (by omega)
    simp only [Nat.add_zero] at h0
    cases Nat.mod_two_eq_zero_or_one k with
    | inl hev =>
      have hk2 : k = 2 * (k / 2) := by omega
      rw [hk2, tau2Of_pair_partner] at h0
      exact sym4Partner_ne _ h0.symm
    | inr hodd =>
      have hp0 := hpar_eq 0 (by omega)
      have hcases : k % 4 = 1 \/ k % 4 = 3 := by omega
      rcases hcases with hk1 | hk3
      . have h1 : (k + 0) % 4 = 1 := by omega
        have h2 : (k + 1 + 0) % 4 = 2 := by omega
        rw [h1, h2] at hp0; cases hp0
      . have h1 : (k + 0) % 4 = 3 := by omega
        have h2 : (k + 1 + 0) % 4 = 0 := by omega
        rw [h1, h2] at hp0; cases hp0
  have hmod_cases : t % 4 = 0 \/ t % 4 = 1 \/ t % 4 = 2 \/ t % 4 = 3 := by omega
  rcases hmod_cases with hm | hm | hm | hm
  . exact hm
  . exfalso
    have ht_ge2 : 2 <= t := by omega
    have h0 := hpar_eq 0 (by omega)
    have h1 := hpar_eq 1 (by omega)
    have hk_cases : k % 4 = 0 \/ k % 4 = 1 \/ k % 4 = 2 \/ k % 4 = 3 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3
    . have ha : (k + 1) % 4 = 1 := by omega
      have hb : (k + t + 1) % 4 = 2 := by omega
      rw [ha, hb] at h1; cases h1
    . have ha : (k + 0) % 4 = 1 := by omega
      have hb : (k + t + 0) % 4 = 2 := by omega
      rw [ha, hb] at h0; cases h0
    . have ha : (k + 1) % 4 = 3 := by omega
      have hb : (k + t + 1) % 4 = 0 := by omega
      rw [ha, hb] at h1; cases h1
    . have ha : (k + 0) % 4 = 3 := by omega
      have hb : (k + t + 0) % 4 = 0 := by omega
      rw [ha, hb] at h0; cases h0
  . exfalso
    have h0 := hpar_eq 0 (by omega)
    have hk_cases : k % 4 = 0 \/ k % 4 = 1 \/ k % 4 = 2 \/ k % 4 = 3 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3
    . have ha : (k + 0) % 4 = 0 := by omega
      have hb : (k + t + 0) % 4 = 2 := by omega
      rw [ha, hb] at h0; cases h0
    . have ha : (k + 0) % 4 = 1 := by omega
      have hb : (k + t + 0) % 4 = 3 := by omega
      rw [ha, hb] at h0; cases h0
    . have ha : (k + 0) % 4 = 2 := by omega
      have hb : (k + t + 0) % 4 = 0 := by omega
      rw [ha, hb] at h0; cases h0
    . have ha : (k + 0) % 4 = 3 := by omega
      have hb : (k + t + 0) % 4 = 1 := by omega
      rw [ha, hb] at h0; cases h0
  . exfalso
    have ht_ge2 : 2 <= t := by omega
    have h0 := hpar_eq 0 (by omega)
    have h1 := hpar_eq 1 (by omega)
    have hk_cases : k % 4 = 0 \/ k % 4 = 1 \/ k % 4 = 2 \/ k % 4 = 3 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3
    . have ha : (k + 0) % 4 = 0 := by omega
      have hb : (k + t + 0) % 4 = 3 := by omega
      rw [ha, hb] at h0; cases h0
    . have ha : (k + 1) % 4 = 2 := by omega
      have hb : (k + t + 1) % 4 = 1 := by omega
      rw [ha, hb] at h1; cases h1
    . have ha : (k + 0) % 4 = 2 := by omega
      have hb : (k + t + 0) % 4 = 1 := by omega
      rw [ha, hb] at h0; cases h0
    . have ha : (k + 1) % 4 = 0 := by omega
      have hb : (k + t + 1) % 4 = 3 := by omega
      rw [ha, hb] at h1; cases h1

/-- **Claim 12:** there is no repetition of odd block length `t` (total length `2 * t = 2 (mod 4)`)
in `tau2Of u`. -/
theorem claim12_no_odd_block_rep {u : Nat -> Quad} {k t : Nat} (ht_odd : t % 2 = 1) :
    Not (forall i, i < t -> tau2Of u (k + i) = tau2Of u (k + t + i)) := by
  intro hrep
  have hm := tau2Of_rep_block_mod4_zero (by omega) hrep
  omega

/-- Any `1`-subsequence repetition of block length `t > 0` in `tau2Of u` (for strictly alternating
`u`) satisfies `t % 8 = 0` (simultaneously proving **Claim 11**: no repetition of length `<= 8`). -/
theorem tau2Of_rep_block_mod8_zero {u : Nat -> Quad}
    (halt : forall i, isAG (u (i + 1)) = !(isAG (u i)))
    {k t : Nat} (ht : 0 < t)
    (hrep : forall i, i < t -> tau2Of u (k + i) = tau2Of u (k + t + i)) :
    t % 8 = 0 := by
  have hm4 := tau2Of_rep_block_mod4_zero ht hrep
  let d := t / 4
  have ht_eq : t = 4 * d := by omega
  have hd_pos : 0 < d := by omega
  cases Nat.mod_two_eq_zero_or_one d with
  | inl hev => omega
  | inr hodd =>
    exfalso
    -- Pick `i < 4 <= t` such that `(k + i) % 4 = 2`.
    let i := (6 - k % 4) % 4
    have hi_lt : i < t := by omega
    have himod : (k + i) % 4 = 2 := by omega
    let q := (k + i) / 4
    have hki_eq : k + i = 4 * q + 2 := by omega
    have hkti_eq : k + t + i = 4 * (q + d) + 2 := by omega
    have hsym := hrep i hi_lt
    rw [hki_eq, hkti_eq] at hsym
    have hcls := quad_alt_class halt q d
    have hnot : Not (d % 2 = 0) := by omega
    simp only [hnot, ite_false] at hcls
    cases hag : isAG (u q) with
    | true =>
      rw [hag] at hcls
      have h1 := ((tau2Of_cd_of_isAG u q).1 hag).1
      have h2 := ((tau2Of_cd_of_isAG u (q + d)).2 hcls).1
      rw [h1, h2] at hsym
      cases hsym
    | false =>
      rw [hag] at hcls
      have h1 := ((tau2Of_cd_of_isAG u q).2 hag).1
      have h2 := ((tau2Of_cd_of_isAG u (q + d)).1 hcls).1
      rw [h1, h2] at hsym
      cases hsym

/-- **Claim 11:** there is no repetition of length at most `8` (`t <= 4`) in `tau2Of u` for any
strictly alternating `u : Nat -> Quad`. -/
theorem claim11_no_rep_le_eight {u : Nat -> Quad}
    (halt : forall i, isAG (u (i + 1)) = !(isAG (u i)))
    {k t : Nat} (ht_pos : 0 < t) (ht_le : t <= 4) :
    Not (forall i, i < t -> tau2Of u (k + i) = tau2Of u (k + t + i)) := by
  intro hrep
  have hm8 := tau2Of_rep_block_mod8_zero halt ht_pos hrep
  omega

/-- Helper: a `1`-subsequence repetition starting at a multiple of `4` (`k = 4 * q`) of block
length `t = 4 * d` contradicts `IsThueInf u`. -/
private theorem tau2Of_no_rep_mod4_zero {u : Nat -> Quad} (hu : IsThueInf u)
    {q d : Nat} (hd : 0 < d) :
    Not (forall i, i < 4 * d -> tau2Of u (4 * q + i) = tau2Of u (4 * q + 4 * d + i)) := by
  intro hrep
  apply hu
  refine Exists.intro q (Exists.intro d (And.intro hd ?_))
  intro r hr
  have h0 := hrep (4 * r) (by omega)
  have h2 := hrep (4 * r + 2) (by omega)
  have ha0 : 4 * q + 4 * r = 4 * (q + r) := by omega
  have hb0 : 4 * q + 4 * d + 4 * r = 4 * (q + d + r) := by omega
  have ha2 : 4 * q + (4 * r + 2) = 4 * (q + r) + 2 := by omega
  have hb2 : 4 * q + 4 * d + (4 * r + 2) = 4 * (q + d + r) + 2 := by omega
  rw [ha0, hb0] at h0
  rw [ha2, hb2] at h2
  simp only [tau2Of] at h0 h2
  have hd0a : (4 * (q + r)) / 4 = q + r := by omega
  have hd0b : (4 * (q + d + r)) / 4 = q + d + r := by omega
  have hm0a : (4 * (q + r)) % 4 = 0 := by omega
  have hm0b : (4 * (q + d + r)) % 4 = 0 := by omega
  have hd2a : (4 * (q + r) + 2) / 4 = q + r := by omega
  have hd2b : (4 * (q + d + r) + 2) / 4 = q + d + r := by omega
  have hm2a : (4 * (q + r) + 2) % 4 = 2 := by omega
  have hm2b : (4 * (q + d + r) + 2) % 4 = 2 := by omega
  simp only [hd0a, hd0b, hm0a, hm0b] at h0
  simp only [hd2a, hd2b, hm2a, hm2b] at h2
  exact block4_inj h0 h2

/-- First half of Theorem 10: `tau2Of u` is `1`-Thue (for all starting indices `k >= 0`). -/
theorem tau2Of_isThueInf {u : Nat -> Quad}
    (hu : IsThueInf u) (halt : forall i, isAG (u (i + 1)) = !(isAG (u i))) :
    IsThueInf (tau2Of u) := by
  intro hrep
  cases hrep with
  | intro k hk =>
    cases hk with
    | intro t ht =>
      have hm8 := tau2Of_rep_block_mod8_zero halt ht.1 ht.2
      let d := t / 4
      have ht_eq : t = 4 * d := by omega
      have hd_pos : 0 < d := by omega
      have hd_even : d % 2 = 0 := by omega
      let q := k / 4
      have hk_cases : k % 4 = 0 \/ k % 4 = 1 \/ k % 4 = 2 \/ k % 4 = 3 := by omega
      rcases hk_cases with hkm | hkm | hkm | hkm
      . -- Case `k = 0 (mod 4)` (all `k >= 0`)
        have hk_eq : k = 4 * q := by omega
        apply tau2Of_no_rep_mod4_zero hu (q := q) (d := d) hd_pos
        intro i hi
        rw [<- hk_eq, <- ht_eq]
        exact ht.2 i (by omega)
      . -- Case `k = 1 (mod 4)`: shift left by 1 using `sym4Partner`
        have hk_eq : k = 4 * q + 1 := by omega
        apply tau2Of_no_rep_mod4_zero hu (q := q) (d := d) hd_pos
        intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero]
          have h0 := ht.2 0 ht.1
          have heq1 : 4 * q = 2 * (2 * q) := by omega
          have heq2 : 4 * q + 4 * d = 2 * (2 * (q + d)) := by omega
          rw [heq2, heq1, tau2Of_pair_partner_rev, tau2Of_pair_partner_rev]
          have ha : 2 * (2 * q) + 1 = k + 0 := by omega
          have hb : 2 * (2 * (q + d)) + 1 = k + t + 0 := by omega
          rw [ha, hb, h0]
        | succ i' =>
          have ha : 4 * q + (i' + 1) = k + i' := by omega
          have hb : 4 * q + 4 * d + (i' + 1) = k + t + i' := by omega
          rw [ha, hb]
          exact ht.2 i' (by omega)
      . -- Case `k = 2 (mod 4)`: shift right by 2 using alternating `cd`/`dc` (`d` even)
        have hk_eq : k = 4 * q + 2 := by omega
        apply tau2Of_no_rep_mod4_zero hu (q := q + 1) (d := d) hd_pos
        intro i hi
        cases Nat.lt_or_ge i (4 * d - 2) with
        | inl hlt =>
          have ha : 4 * (q + 1) + i = k + (i + 2) := by omega
          have hb : 4 * (q + 1) + 4 * d + i = k + t + (i + 2) := by omega
          rw [ha, hb]
          exact ht.2 (i + 2) (by omega)
        | inr hge =>
          have hcls : isAG (u (q + d)) = isAG (u (q + d + d)) := by
            have h := quad_alt_class halt (q + d) d
            simp only [hd_even, ite_true] at h
            exact h.symm
          have hi_cases : i = 4 * d - 2 \/ i = 4 * d - 1 := by omega
          rcases hi_cases with hi2 | hi3
          . have ha : 4 * (q + 1) + i = 4 * (q + d) + 2 := by omega
            have hb : 4 * (q + 1) + 4 * d + i = 4 * (q + d + d) + 2 := by omega
            rw [ha, hb]
            cases hag : isAG (u (q + d)) with
            | true =>
              rw [hag] at hcls
              rw [((tau2Of_cd_of_isAG u (q + d)).1 hag).1,
                  ((tau2Of_cd_of_isAG u (q + d + d)).1 hcls.symm).1]
            | false =>
              rw [hag] at hcls
              rw [((tau2Of_cd_of_isAG u (q + d)).2 hag).1,
                  ((tau2Of_cd_of_isAG u (q + d + d)).2 hcls.symm).1]
          . have ha : 4 * (q + 1) + i = 4 * (q + d) + 3 := by omega
            have hb : 4 * (q + 1) + 4 * d + i = 4 * (q + d + d) + 3 := by omega
            rw [ha, hb]
            cases hag : isAG (u (q + d)) with
            | true =>
              rw [hag] at hcls
              rw [((tau2Of_cd_of_isAG u (q + d)).1 hag).2,
                  ((tau2Of_cd_of_isAG u (q + d + d)).1 hcls.symm).2]
            | false =>
              rw [hag] at hcls
              rw [((tau2Of_cd_of_isAG u (q + d)).2 hag).2,
                  ((tau2Of_cd_of_isAG u (q + d + d)).2 hcls.symm).2]
      . -- Case `k = 3 (mod 4)`: shift right by 1 using alternating `cd`/`dc` (`d` even)
        have hk_eq : k = 4 * q + 3 := by omega
        apply tau2Of_no_rep_mod4_zero hu (q := q + 1) (d := d) hd_pos
        intro i hi
        cases Nat.lt_or_ge i (4 * d - 1) with
        | inl hlt =>
          have ha : 4 * (q + 1) + i = k + (i + 1) := by omega
          have hb : 4 * (q + 1) + 4 * d + i = k + t + (i + 1) := by omega
          rw [ha, hb]
          exact ht.2 (i + 1) (by omega)
        | inr hge =>
          have hcls : isAG (u (q + d)) = isAG (u (q + d + d)) := by
            have h := quad_alt_class halt (q + d) d
            simp only [hd_even, ite_true] at h
            exact h.symm
          have ha : 4 * (q + 1) + i = 4 * (q + d) + 3 := by omega
          have hb : 4 * (q + 1) + 4 * d + i = 4 * (q + d + d) + 3 := by omega
          rw [ha, hb]
          cases hag : isAG (u (q + d)) with
          | true =>
            rw [hag] at hcls
            rw [((tau2Of_cd_of_isAG u (q + d)).1 hag).2,
                ((tau2Of_cd_of_isAG u (q + d + d)).1 hcls.symm).2]
          | false =>
            rw [hag] at hcls
            rw [((tau2Of_cd_of_isAG u (q + d)).2 hag).2,
                ((tau2Of_cd_of_isAG u (q + d + d)).2 hcls.symm).2]

/-- **Theorem 10** (general form): for any strictly alternating infinite Thue sequence
`u : Nat -> Quad`, `tau2Of u` is infinite `2`-Thue (using the direct `sym4Partner` bijection to
lift any `tau_odd`/`tau_even` repetition to a `1`-subsequence repetition of double length). -/
theorem theorem10_tau2Of_twoThue {u : Nat -> Quad}
    (hu : IsThueInf u) (halt : forall i, isAG (u (i + 1)) = !(isAG (u i))) :
    IsKThueInf 2 (tau2Of u) := by
  have h1 := tau2Of_isThueInf hu halt
  rw [isKThueInf_iff]
  intro j hj1 hj2 i t ht hrep
  have hj_cases : j = 1 \/ j = 2 := by omega
  rcases hj_cases with hj | hj
  . subst hj
    apply h1
    refine Exists.intro i (Exists.intro t (And.intro ht ?_))
    intro m hm
    simpa [Nat.mul_one, Nat.add_assoc] using hrep m hm
  . subst hj
    -- Lift a `2`-subsequence repetition of block length `t` to a `1`-subsequence repetition of
    -- block length `2 * t` starting at `2 * (i / 2)` via `sym4Partner`.
    apply h1
    let a := i / 2
    refine Exists.intro (2 * a) (Exists.intro (2 * t) (And.intro (by omega) ?_))
    intro r hr
    let m := r / 2
    have hm_lt : m < t := by omega
    cases Nat.mod_two_eq_zero_or_one i with
    | inl hi_ev =>
      have hrep_m : tau2Of u (2 * (a + m)) = tau2Of u (2 * (a + t + m)) := by
        have h := hrep m hm_lt
        have heq1 : i + m * 2 = 2 * (a + m) := by omega
        have heq2 : i + (t + m) * 2 = 2 * (a + t + m) := by omega
        rw [heq1, heq2] at h
        exact h
      cases Nat.mod_two_eq_zero_or_one r with
      | inl hr_ev =>
        have ha : 2 * a + r = 2 * (a + m) := by omega
        have hb : 2 * a + 2 * t + r = 2 * (a + t + m) := by omega
        rw [ha, hb]; exact hrep_m
      | inr hr_odd =>
        have ha : 2 * a + r = 2 * (a + m) + 1 := by omega
        have hb : 2 * a + 2 * t + r = 2 * (a + t + m) + 1 := by omega
        rw [ha, hb, tau2Of_pair_partner, tau2Of_pair_partner, hrep_m]
    | inr hi_odd =>
      have hrep_m : tau2Of u (2 * (a + m) + 1) = tau2Of u (2 * (a + t + m) + 1) := by
        have h := hrep m hm_lt
        have heq1 : i + m * 2 = 2 * (a + m) + 1 := by omega
        have heq2 : i + (t + m) * 2 = 2 * (a + t + m) + 1 := by omega
        rw [heq1, heq2] at h
        exact h
      cases Nat.mod_two_eq_zero_or_one r with
      | inl hr_ev =>
        have ha : 2 * a + r = 2 * (a + m) := by omega
        have hb : 2 * a + 2 * t + r = 2 * (a + t + m) := by omega
        rw [ha, hb, tau2Of_pair_partner_rev, tau2Of_pair_partner_rev, hrep_m]
      | inr hr_odd =>
        have ha : 2 * a + r = 2 * (a + m) + 1 := by omega
        have hb : 2 * a + 2 * t + r = 2 * (a + t + m) + 1 := by omega
        rw [ha, hb]; exact hrep_m

/-- **Theorem 10** instantiated on canonical `tau2`. -/
theorem theorem10_tau2_twoThue : IsKThueInf 2 tau2 :=
  theorem10_tau2Of_twoThue tau1_isThueInf tau1_strict_alternation

/-- Klein-4 symmetries on `Sym4` preserving `{a, b}` and `{c, d}` (used in Theorem 13 to normalize
any equal-endpoint block from Lemma 9 to `abdc` without unproved assumptions). -/
inductive Klein4 where
  -- Identity bijection (`beta -> abdc`).
  | id
  -- Swap `a <-> b` (`delta -> abdc`).
  | swapAB
  -- Swap `c <-> d` (`alpha -> abdc`).
  | swapCD
  -- Swap both `a <-> b` and `c <-> d` (`gamma -> abdc`).
  | swapABCD
  deriving DecidableEq, Repr

/-- Apply a Klein-4 symmetry to `Sym4`. -/
def applyKlein4 : Klein4 -> Sym4 -> Sym4
  | Klein4.id, x => x
  | Klein4.swapAB, Sym4.a => Sym4.b
  | Klein4.swapAB, Sym4.b => Sym4.a
  | Klein4.swapAB, x => x
  | Klein4.swapCD, Sym4.c => Sym4.d
  | Klein4.swapCD, Sym4.d => Sym4.c
  | Klein4.swapCD, x => x
  | Klein4.swapABCD, x => sym4Partner x

/-- Every Klein-4 symmetry is an involution. -/
theorem applyKlein4_invol (g : Klein4) (x : Sym4) :
    applyKlein4 g (applyKlein4 g x) = x := by
  cases g <;> cases x <;> rfl

/-- Every Klein-4 symmetry is injective. -/
theorem applyKlein4_inj (g : Klein4) (x y : Sym4)
    (h : applyKlein4 g x = applyKlein4 g y) : x = y := by
  have h2 := congrArg (applyKlein4 g) h
  rw [applyKlein4_invol, applyKlein4_invol] at h2
  exact h2

/-- Every Klein-4 symmetry preserves `sym4IsAB`. -/
theorem sym4IsAB_applyKlein4 (g : Klein4) (x : Sym4) :
    sym4IsAB (applyKlein4 g x) = sym4IsAB x := by
  cases g <;> cases x <;> rfl

/-- Choose the Klein-4 symmetry mapping `block4 q` to `block4 Quad.beta` (`abdc`). -/
def klein4ToBeta : Quad -> Klein4
  | Quad.alpha => Klein4.swapCD
  | Quad.beta => Klein4.id
  | Quad.gamma => Klein4.swapABCD
  | Quad.delta => Klein4.swapAB

/-- Applying `klein4ToBeta q` maps `block4 q` identically to `block4 Quad.beta` (`abdc`). -/
theorem applyKlein4_klein4ToBeta_self (q : Quad) (r : Fin 4) :
    applyKlein4 (klein4ToBeta q) (block4 q r) = block4 Quad.beta r := by
  match q, r with
  | Quad.alpha, Fin.mk 0 _ => rfl
  | Quad.alpha, Fin.mk 1 _ => rfl
  | Quad.alpha, Fin.mk 2 _ => rfl
  | Quad.alpha, Fin.mk 3 _ => rfl
  | Quad.beta,  Fin.mk 0 _ => rfl
  | Quad.beta,  Fin.mk 1 _ => rfl
  | Quad.beta,  Fin.mk 2 _ => rfl
  | Quad.beta,  Fin.mk 3 _ => rfl
  | Quad.gamma, Fin.mk 0 _ => rfl
  | Quad.gamma, Fin.mk 1 _ => rfl
  | Quad.gamma, Fin.mk 2 _ => rfl
  | Quad.gamma, Fin.mk 3 _ => rfl
  | Quad.delta, Fin.mk 0 _ => rfl
  | Quad.delta, Fin.mk 1 _ => rfl
  | Quad.delta, Fin.mk 2 _ => rfl
  | Quad.delta, Fin.mk 3 _ => rfl

/-- Applying `klein4ToBeta q` to any symbol `q'` in the opposite alternation class (`isAG q' != isAG q`)
maps `block4 q'` into `{abcd, bacd}` (`block4 Quad.alpha` or `block4 Quad.gamma`). -/
theorem applyKlein4_klein4ToBeta_opp {q q' : Quad} (hopp : isAG q' = !(isAG q)) :
    (forall r, applyKlein4 (klein4ToBeta q) (block4 q' r) = block4 Quad.alpha r) \/
    (forall r, applyKlein4 (klein4ToBeta q) (block4 q' r) = block4 Quad.gamma r) := by
  cases q <;> cases q' <;> simp [isAG] at hopp
  all_goals first
    | (left; intro r; match r with
       | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl | Fin.mk 3 _ => rfl)
    | (right; intro r; match r with
       | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl | Fin.mk 3 _ => rfl)

/-- Applying `klein4ToBeta q` to any symbol `q'` in the same alternation class (`isAG q' = isAG q`)
maps `block4 q'` into `{abdc, badc}` (`block4 Quad.beta` or `block4 Quad.delta`). -/
theorem applyKlein4_klein4ToBeta_same {q q' : Quad} (hsame : isAG q' = isAG q) :
    (forall r, applyKlein4 (klein4ToBeta q) (block4 q' r) = block4 Quad.beta r) \/
    (forall r, applyKlein4 (klein4ToBeta q) (block4 q' r) = block4 Quad.delta r) := by
  cases q <;> cases q' <;> simp [isAG] at hsame
  all_goals first
    | (left; intro r; match r with
       | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl | Fin.mk 3 _ => rfl)
    | (right; intro r; match r with
       | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk 2 _ => rfl | Fin.mk 3 _ => rfl)

end PNP.KranjcLMS15KThueConstructionCore
