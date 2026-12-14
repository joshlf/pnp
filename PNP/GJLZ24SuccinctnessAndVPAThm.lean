/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import PNP.CS63DyckAndCFGCore
import PNP.Ogden68ParseTreeBranchCore
import PNP.Ogden68OgdensLemmaCore
import PNP.RS59FiniteAutomataCore
import PNP.GJLZ24HDPDAAndExpressivenessCore
import PNP.GJLZ24AmbiguityAndClosureCore

/-!
# Succinctness of History-Deterministic Pushdown Automata (GJLZ24, Section 5)

This module formalizes the exponential and doubly-exponential succinctness separations for
history-deterministic pushdown automata (Section 5: `Theorem 5.1`, `Lemmas 5.2–5.6`, `Claim 5.4`)
of Shibashis Guha, Ismaël Jecker, Karoliina Lehtinen, and Martin Zimmermann,
*"A Bit of Nondeterminism Makes Pushdown Automata Expressive and Succinct"*
(*Logical Methods in Computer Science*, Vol. 20, Issue 1, Art. 3, pp. 3:1–3:39, 2024,
`https://doi.org/10.46298/lmcs-20(1:3)2024`; preliminary version in *MFCS 2021*, LIPIcs Vol. 202,
Art. 53, `https://doi.org/10.4230/LIPIcs.MFCS.2021.53`; `https://arxiv.org/abs/2105.02611`).
-/

set_option autoImplicit false

namespace PNP.GJLZ24

open PNP.Ogden68
open PNP.CS63DyckAndCFGCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Binary Counter Words, `Lemma 5.2`, `Claim 5.4`, and `Lemma 5.3` -/

/-- Four-letter alphabet `{0, 1, $, #}` for the bad-counter languages `C_n` and `C'_n`
(Sections 5 and 6.1). -/
inductive CounterSym where
  -- Bit `0`.
  | b0 : CounterSym
  -- Bit `1`.
  | b1 : CounterSym
  -- Counter-value delimiter `$`.
  | dollar : CounterSym
  -- End-of-counter marker `#`.
  | hash : CounterSym
deriving DecidableEq, Repr

/-- Equivalence `CounterSym ≃ Fin 4`, supplying `Fintype CounterSym`. -/
def CounterSym.equivFin4 : CounterSym ≃ Fin 4 where
  toFun | .b0 => 0 | .b1 => 1 | .dollar => 2 | .hash => 3
  invFun | ⟨0, _⟩ => .b0 | ⟨1, _⟩ => .b1 | ⟨2, _⟩ => .dollar | ⟨3, _⟩ => .hash
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Finite-type instance for `CounterSym`. -/
instance CounterSym.instFintype : Fintype CounterSym := Fintype.ofEquiv _ CounterSym.equivFin4.symm

/-- MSB-first `n`-bit binary representation of `x : ℕ` over `{b0, b1}`. -/
def bitsOf : ℕ → ℕ → List CounterSym
  | 0, _ => []
  | n + 1, x => bitsOf n (x / 2) ++ [if x % 2 = 0 then .b0 else .b1]

/-- Length of `bitsOf n x` is `n`. -/
@[simp] theorem bitsOf_length (n x : ℕ) : (bitsOf n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [bitsOf, ih]

/-- Every element of `bitsOf n x` is a bit (`.b0` or `.b1`). -/
theorem mem_bitsOf_isBit {n x : ℕ} {s : CounterSym} (h : s ∈ bitsOf n x) :
    s = .b0 ∨ s = .b1 := by
  induction n generalizing x with
  | zero => simp [bitsOf] at h
  | succ n ih =>
      simp only [bitsOf, List.mem_append, List.mem_singleton] at h; rcases h with h1 | rfl
      · exact ih h1
      · split_ifs <;> simp

/-- `bitsOf n 0` is `0^n`. -/
theorem bitsOf_zero (n : ℕ) : bitsOf n 0 = List.replicate n .b0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsOf, ih, List.replicate_succ']

/-- `bitsOf n (2^n - 1)` is `1^n`. -/
theorem bitsOf_allOnes (n : ℕ) : bitsOf n (2 ^ n - 1) = List.replicate n .b1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [Nat.pow_succ]; omega
      have hmod : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      simp [bitsOf, hdiv, hmod, ih, List.replicate_succ']

/-- Binary value of an MSB-first bit string over `{b0, b1}`. -/
def bitsVal : List CounterSym → ℕ
  | [] => 0
  | s :: xs => (if s = .b1 then 1 else 0) * 2 ^ xs.length + bitsVal xs

/-- `bitsVal` on `xs ++ [b]`. -/
theorem bitsVal_append_singleton (xs : List CounterSym) (b : CounterSym) :
    bitsVal (xs ++ [b]) = 2 * bitsVal xs + (if b = .b1 then 1 else 0) := by
  induction xs with
  | nil => simp [bitsVal]
  | cons x xs ih =>
      simp only [List.cons_append, bitsVal, List.length_append, List.length_singleton, ih, Nat.pow_succ]
      by_cases hx : x = .b1
      · simp [hx]; omega
      · simp [hx]

/-- `bitsVal (bitsOf n x) = x % 2 ^ n`. -/
theorem bitsVal_bitsOf (n x : ℕ) : bitsVal (bitsOf n x) = x % 2 ^ n := by
  induction n generalizing x with
  | zero => simp [bitsOf, bitsVal, Nat.mod_one]
  | succ n ih =>
      rw [bitsOf, bitsVal_append_singleton, ih (x / 2)]
      have hbit : (if (if x % 2 = 0 then CounterSym.b0 else CounterSym.b1) = CounterSym.b1
          then 1 else 0) = x % 2 := by
        have hlt : x % 2 < 2 := Nat.mod_lt x (by decide); by_cases h0 : x % 2 = 0
        · simp [h0]
        · simp [h0]; omega
      rw [hbit, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]; have hdiv := Nat.div_add_mod x 2
      have hmod_div : x / 2 % 2 ^ n * 2 + x % 2 = x % (2 * 2 ^ n) := by
        have h1 := Nat.div_add_mod (x / 2) (2 ^ n)
        have hx : x = (2 * 2 ^ n) * (x / 2 / 2 ^ n) + (x / 2 % 2 ^ n * 2 + x % 2) := by
          have : 2 * (2 ^ n * (x / 2 / 2 ^ n)) = (2 * 2 ^ n) * (x / 2 / 2 ^ n) := by rw [Nat.mul_assoc]
          omega
        have hlt : x / 2 % 2 ^ n * 2 + x % 2 < 2 * 2 ^ n := by
          have hlt1 : x / 2 % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
          have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide); omega
        conv_rhs => rw [hx, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      omega

/-- `bitsOf n` is injective on `{0, ..., 2^n - 1}`. -/
theorem bitsOf_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (heq : bitsOf n x = bitsOf n y) : x = y := by
  have hv := congrArg bitsVal heq; rw [bitsVal_bitsOf, bitsVal_bitsOf, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
  exact hv

/-- Every pure `{b0, b1}` word of length `n` is `bitsOf n (bitsVal d)` with `bitsVal d < 2^n`. -/
theorem bitsOf_bitsVal_eq {d : List CounterSym} (hbit : ∀ s ∈ d, s = .b0 ∨ s = .b1) :
    bitsVal d < 2 ^ d.length ∧ bitsOf d.length (bitsVal d) = d := by
  induction d using List.reverseRecOn with
  | nil => exact ⟨by simp [bitsVal], rfl⟩
  | append_singleton xs b ih =>
      have hxs : ∀ s ∈ xs, s = .b0 ∨ s = .b1 := fun s hs => hbit s (List.mem_append_left _ hs)
      have hb : b = .b0 ∨ b = .b1 := hbit b (List.mem_append_right _ List.mem_cons_self); rcases ih hxs with ⟨hlt, heq⟩
      rw [List.length_append, List.length_singleton, bitsVal_append_singleton]
      have hbval : (if b = .b1 then 1 else 0) < 2 := by rcases hb with rfl | rfl <;> decide
      have hlt' : 2 * bitsVal xs + (if b = .b1 then 1 else 0) < 2 ^ (xs.length + 1) := by rw [Nat.pow_succ]; omega
      have hdiv : (2 * bitsVal xs + (if b = .b1 then 1 else 0)) / 2 = bitsVal xs := by omega
      have hmod : (if (2 * bitsVal xs + (if b = .b1 then 1 else 0)) % 2 = 0
          then CounterSym.b0 else CounterSym.b1) = b := by
        rcases hb with rfl | rfl <;> simp
      exact ⟨hlt', by rw [bitsOf, hdiv, heq, hmod]⟩

/-- The `n`-bit binary counter word `c_n = $ d_0 $ d_1 ... $ d_{2^n - 1}` (Section 5). -/
def counterWord (n : ℕ) : List CounterSym :=
  ((List.range (2 ^ n)).map (fun i => .dollar :: bitsOf n i)).flatten

/-- Length of `counterWord n` is `2 ^ n * (n + 1)`. -/
theorem counterWord_length (n : ℕ) : (counterWord n).length = 2 ^ n * (n + 1) := by
  have haux : ∀ k : ℕ, (((List.range k).map (fun i => CounterSym.dollar :: bitsOf n i)).flatten).length =
      k * (n + 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]; simp [Nat.succ_mul]
  exact haux (2 ^ n)

/-- Prefix-suffix decomposition of `counterWord n` around the `i`-th counter value `d_i`. -/
theorem counterWord_split_at (n i : ℕ) (hi : i < 2 ^ n) :
    ∃ pre post,
      pre.length = i * (n + 1) + 1 ∧
      counterWord n = pre ++ bitsOf n i ++ post := by
  have hrange_gen : ∀ N : ℕ, i < N →
      List.range N = List.range i ++ [i] ++ (List.range (N - i - 1)).map (· + (i + 1)) := by
    intro N; induction N with
    | zero => intro h; omega
    | succ N ih =>
        intro h; by_cases hiN : i = N
        · subst hiN; simp [List.range_succ]
        · have hlt : i < N := by omega
          have hsub : N + 1 - i - 1 = (N - i - 1) + 1 := by omega
          rw [List.range_succ, ih hlt, hsub, List.range_succ, List.map_append, List.map_singleton,
            show N - i - 1 + (i + 1) = N by omega, List.append_assoc, List.append_assoc]
  have hrange := hrange_gen (2 ^ n) hi; let f : ℕ → List CounterSym := fun j => .dollar :: bitsOf n j
  have hpre_len : (((List.range i).map f).flatten ++ [CounterSym.dollar]).length = i * (n + 1) + 1 := by
    have haux : ∀ k, (((List.range k).map f).flatten).length = k * (n + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]; simp [f, Nat.succ_mul]
    simp [haux i]
  refine ⟨((List.range i).map f).flatten ++ [CounterSym.dollar],
    (((List.range (2 ^ n - i - 1)).map (· + (i + 1))).map f).flatten, hpre_len, ?_⟩
  unfold counterWord; rw [hrange]; simp [f, List.append_assoc]

/-- Unique-occurrence property: any pure `{b0, b1}` substring of `counterWord n ++ suf` of length
`n` (where `suf` contains no bits) must start at `pos = i * (n + 1) + 1` for a unique `i < 2^n`,
and equals `bitsOf n i`. -/
theorem counterWord_unique_bit_infix {n : ℕ} (hn : 1 ≤ n) {suf : List CounterSym}
    (hsuf : ∀ s ∈ suf, s ≠ .b0 ∧ s ≠ .b1)
    {pre mid post : List CounterSym}
    (heq : pre ++ mid ++ post = counterWord n ++ suf)
    (hlen : mid.length = n) (hbit : ∀ s ∈ mid, s = .b0 ∨ s = .b1) :
    ∃ i < 2 ^ n, pre.length = i * (n + 1) + 1 ∧ mid = bitsOf n i := by
  have hcw_at : ∀ (idx : ℕ) (hidx : idx < (counterWord n).length),
      (idx % (n + 1) = 0 → (counterWord n)[idx]'hidx = .dollar) ∧
      (idx % (n + 1) ≠ 0 →
        ∃ (i : ℕ) (hi : i < 2 ^ n),
          i = idx / (n + 1) ∧
          (counterWord n)[idx]'hidx = (bitsOf n i)[idx % (n + 1) - 1]'(by
            rw [bitsOf_length]; have hlt : idx % (n + 1) < n + 1 := Nat.mod_lt idx (by omega); omega)) := by
    intro idx hidx
    have hq_lt : idx / (n + 1) < 2 ^ n := by
      rw [counterWord_length] at hidx; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hidx
    rcases counterWord_split_at n (idx / (n + 1)) hq_lt with ⟨p1, p2, hp1, hcw⟩
    have hdiv_mod : (idx / (n + 1)) * (n + 1) + idx % (n + 1) = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx (n + 1)
    constructor
    · intro hmod0; clear p1 p2 hp1 hcw
      have hdol : ∀ k (j : ℕ)
          (hj : j < (((List.range k).map (fun x => CounterSym.dollar :: bitsOf n x)).flatten).length),
          j % (n + 1) = 0 →
          (((List.range k).map (fun x => CounterSym.dollar :: bitsOf n x)).flatten)[j]'hj = .dollar := by
        intro k; induction k with
        | zero => intro j hj; simp at hj
        | succ k ih =>
            intro j hj hm0; let L1 := ((List.range k).map (fun x => CounterSym.dollar :: bitsOf n x)).flatten
            have hL1 : L1.length = k * (n + 1) := by
              clear ih j hj hm0; induction k with
              | zero => simp [L1]
              | succ m ihm =>
                  simp only [L1, List.range_succ, List.map_append, List.flatten_append, List.length_append] at ihm ⊢
                  rw [ihm]; simp [Nat.succ_mul]
            have hsp : ((List.range (k + 1)).map (fun x => CounterSym.dollar :: bitsOf n x)).flatten =
                L1 ++ (.dollar :: bitsOf n k) := by simp [L1, List.range_succ]
            by_cases hlt : j < L1.length
            · have h1 := ih j hlt hm0; simpa [hsp, List.getElem_append_left hlt] using h1
            · have hge : L1.length ≤ j := Nat.le_of_not_lt hlt
              have hlt2 : j < L1.length + (n + 1) := by
                have hlen_sp := congrArg List.length hsp
                simp only [List.length_append, List.length_cons, bitsOf_length] at hlen_sp; omega
              have hjeq : j = L1.length := by
                have hrem : (j - L1.length) % (n + 1) = 0 := by
                  have hsub : L1.length + (j - L1.length) = j := by omega
                  have : (k * (n + 1) + (j - L1.length)) % (n + 1) = 0 := by rwa [← hL1, hsub]
                  rwa [Nat.mul_add_mod_self_right] at this
                have hlt_n1 : j - L1.length < n + 1 := by omega
                have : j - L1.length = 0 := by rwa [Nat.mod_eq_of_lt hlt_n1] at hrem
                omega
              subst hjeq; simp [hsp, List.getElem_append_right (le_refl _)]
      exact hdol (2 ^ n) idx hidx hmod0
    · intro hmod_ne; refine ⟨idx / (n + 1), hq_lt, rfl, ?_⟩
      have hmod_lt : idx % (n + 1) < n + 1 := Nat.mod_lt idx (by omega); have hge1 : p1.length ≤ idx := by omega
      have hlt_b : idx - p1.length < (bitsOf n (idx / (n + 1))).length := by rw [bitsOf_length]; omega
      have hidx_sub : idx - p1.length = idx % (n + 1) - 1 := by omega
      have hget_opt : (counterWord n)[idx]? =
          some ((bitsOf n (idx / (n + 1)))[idx % (n + 1) - 1]'(by rw [bitsOf_length]; omega)) := by
        rw [hcw, List.append_assoc, List.getElem?_append_right hge1,
          List.getElem?_append_left hlt_b, List.getElem?_eq_getElem hlt_b]
        simp [hidx_sub]
      rw [List.getElem?_eq_getElem hidx] at hget_opt; exact Option.some.inj hget_opt
  have hle_cw : pre.length + n ≤ (counterWord n).length := by
    by_contra hgt
    by_cases hpre_ge : (counterWord n).length ≤ pre.length
    · have h0 : 0 < mid.length := by omega
      have hmem_m : mid[0]'h0 ∈ mid := List.getElem_mem h0; have h1 := congrArg (fun l => l[pre.length]?) heq
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_append_left h0, List.getElem?_eq_getElem h0,
        List.getElem?_append_right hpre_ge] at h1
      have hlt_s : pre.length - (counterWord n).length < suf.length := by
        have hl := congrArg List.length heq; simp at hl; omega
      rw [List.getElem?_eq_getElem hlt_s] at h1; have hns := hsuf _ (Option.some.inj h1 ▸ List.getElem_mem hlt_s)
      rcases hbit _ hmem_m with h | h <;> simp [h] at hns
    · let k := (counterWord n).length - pre.length; have hk : k < mid.length := by omega
      have hmem_m : mid[k]'hk ∈ mid := List.getElem_mem hk; have h1 := congrArg (fun l => l[pre.length + k]?) heq
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
        List.getElem?_append_right (by omega), show pre.length + k - (counterWord n).length = 0 by omega] at h1
      have hlt_s : 0 < suf.length := by have hl := congrArg List.length heq; simp at hl; omega
      rw [List.getElem?_eq_getElem hlt_s] at h1; have hns := hsuf _ (Option.some.inj h1 ▸ List.getElem_mem hlt_s)
      rcases hbit _ hmem_m with h | h <;> simp [h] at hns
  have hmod1 : pre.length % (n + 1) = 1 := by
    by_contra hne1
    let r := pre.length % (n + 1); have hr_lt : r < n + 1 := Nat.mod_lt pre.length (Nat.succ_pos n)
    let k := if r = 0 then 0 else (n + 1) - r
    have hk_lt : k < n := by
      by_cases hr0 : r = 0
      · simp [k, hr0]; omega
      · simp [k, hr0]; omega
    have hdiv0 : (pre.length + k) % (n + 1) = 0 := by
      by_cases hr0 : r = 0
      · simp [k, hr0]; exact hr0
      · simp only [k, hr0, ↓reduceIte]
        have hdm : (pre.length / (n + 1)) * (n + 1) + r = pre.length := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod pre.length (n + 1)
        have : pre.length + (n + 1 - r) = (pre.length / (n + 1) + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
        rw [this, Nat.mul_mod_left]
    have hidx_lt : pre.length + k < (counterWord n).length := by omega
    have hdol : (counterWord n)[pre.length + k]'hidx_lt = .dollar := (hcw_at _ hidx_lt).1 hdiv0
    have h1 := congrArg (fun l => l[pre.length + k]?) heq
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_append_left hidx_lt,
      List.getElem?_eq_getElem hidx_lt] at h1
    have hm_dol : mid[k]'(by omega) = .dollar := (Option.some.inj h1).trans hdol
    rcases hbit _ (hm_dol ▸ List.getElem_mem (by omega)) with h | h <;> cases h
  let i := pre.length / (n + 1)
  have hpre_eq : pre.length = i * (n + 1) + 1 := by
    have hdm : i * (n + 1) + pre.length % (n + 1) = pre.length := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod pre.length (n + 1)
    omega
  have hi_lt : i < 2 ^ n := by
    rw [counterWord_length] at hle_cw
    have : (i + 1) * (n + 1) ≤ 2 ^ n * (n + 1) := by
      have : (i + 1) * (n + 1) = i * (n + 1) + 1 + n := by rw [Nat.succ_mul]; omega
      omega
    have := Nat.le_of_mul_le_mul_right this (Nat.succ_pos n); omega
  refine ⟨i, hi_lt, hpre_eq, ?_⟩
  apply List.ext_getElem (by rw [hlen, bitsOf_length])
  intro k hk1 hk2; have hidx_lt : pre.length + k < (counterWord n).length := by omega
  have hmod_k : (pre.length + k) % (n + 1) = k + 1 := by
    have : pre.length + k = i * (n + 1) + (k + 1) := by omega
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv_k : (pre.length + k) / (n + 1) = i := by
    have : pre.length + k = (n + 1) * i + (k + 1) := by rw [Nat.mul_comm]; omega
    rw [this, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rcases (hcw_at (pre.length + k) hidx_lt).2 (by omega) with ⟨i', _, hi'eq, hbit_eq⟩
  have hi'_eq : i' = i := hi'eq.trans hdiv_k; subst hi'_eq; have h1 := congrArg (fun l => l[pre.length + k]?) heq
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1,
    List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt] at h1
  rw [Option.some.inj h1, hbit_eq]; simp [hmod_k]

/-- **`Claim 5.4` (Generic Singleton Counter-Infix PDA Lower Bound, `[GJLZ24-E1, E2]`):**
For any `n ≥ 1` and any suffix `suf` containing no bits (`0`, `1`), every PDA recognizing the
singleton language `{c_n ++ suf}` satisfies
`(|Q| + |Γ| + 1)^3 ≥ (|Q| + 1)^2 * (|Γ| + 1) ≥ 2 ^ (n - 1)`. -/
theorem gjlz24_claim_5_4 {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {n : ℕ} (hn : 1 ≤ n) {suf : List CounterSym} (hsuf : ∀ s ∈ suf, s ≠ .b0 ∧ s ≠ .b1)
    (P : PDA Q CounterSym Γ) (hacc : ∀ w, P.Accepts w ↔ w = counterWord n ++ suf) :
    2 ^ (n - 1) ≤ (Fintype.card Q + 1) ^ 2 * (Fintype.card Γ + 1) ∧
    (Fintype.card Q + 1) ^ 2 * (Fintype.card Γ + 1) ≤
      (Fintype.card Q + Fintype.card Γ + 1) ^ 3 := by
  have hcube : (Fintype.card Q + 1) ^ 2 * (Fintype.card Γ + 1) ≤
      (Fintype.card Q + Fintype.card Γ + 1) ^ 3 := by
    have h1 : Fintype.card Q + 1 ≤ Fintype.card Q + Fintype.card Γ + 1 := by omega
    have h2 : Fintype.card Γ + 1 ≤ Fintype.card Q + Fintype.card Γ + 1 := by omega
    have hsq : (Fintype.card Q + 1) ^ 2 ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 2 := Nat.pow_le_pow_left h1 2
    calc (Fintype.card Q + 1) ^ 2 * (Fintype.card Γ + 1)
        ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 2 * (Fintype.card Q + Fintype.card Γ + 1) :=
          Nat.mul_le_mul hsq h2
      _ = (Fintype.card Q + Fintype.card Γ + 1) ^ 3 :=
          (Nat.pow_succ (Fintype.card Q + Fintype.card Γ + 1) 2).symm
  refine ⟨?_, hcube⟩
  by_cases hn1 : n = 1
  · subst hn1; simp; exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  have hn2 : 2 ≤ n := by omega
  let G := pdaToOgdenCFG P
  have hGlang : ∀ w, Ogden68.Lang G w ↔ w = counterWord n ++ suf := fun w =>
    (pdaToOgdenCFG_lang P w).trans (hacc w)
  rcases (hGlang (counterWord n ++ suf)).mpr rfl with ⟨T, hTy⟩
  -- Helper: if two contexts in the same tree cover the exact same span `[lo, lo + len)` (`len ≥ 1`)
  -- and neither subtree has a child covering a sub-interval `[a, b) ⊆ [lo, lo + len)`, then both
  -- contexts and subtrees coincide!
  have hctx_eq_of_span : ∀ {t : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym}
      {ctx₁ ctx₂ : Ogden68.RawCtx (PDACFGVar Q Γ) CounterSym}
      {sub₁ sub₂ : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym} {A₁ A₂ cs₁ cs₂ a₁ b₁ a₂ b₂},
      ctx₁.plug sub₁ = t → ctx₂.plug sub₂ = t →
      sub₁ = .node A₁ cs₁ → sub₂ = .node A₂ cs₂ →
      ctx₁.leftYield.length = ctx₂.leftYield.length →
      sub₁.yield.length = sub₂.yield.length →
      1 ≤ sub₁.yield.length →
      ctx₁.leftYield.length ≤ a₁ → b₁ ≤ ctx₁.leftYield.length + sub₁.yield.length →
      ctx₂.leftYield.length ≤ a₂ → b₂ ≤ ctx₂.leftYield.length + sub₂.yield.length →
      (∀ l c r, cs₁ = l ++ c :: r →
        ¬ (ctx₁.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ a₁ ∧
           b₁ ≤ ctx₁.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) →
      (∀ l c r, cs₂ = l ++ c :: r →
        ¬ (ctx₂.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ a₂ ∧
           b₂ ≤ ctx₂.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) →
      ctx₁ = ctx₂ ∧ sub₁ = sub₂ := by
    have haux : ∀ (ctx₁ ctx₂ : Ogden68.RawCtx (PDACFGVar Q Γ) CounterSym)
        (sub₁ sub₂ : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym) (A₁ A₂ cs₁ cs₂ a₁ b₁ a₂ b₂),
        ctx₁.plug sub₁ = ctx₂.plug sub₂ →
        sub₁ = .node A₁ cs₁ → sub₂ = .node A₂ cs₂ →
        ctx₁.leftYield.length = ctx₂.leftYield.length →
        sub₁.yield.length = sub₂.yield.length →
        1 ≤ sub₁.yield.length →
        ctx₁.leftYield.length ≤ a₁ → b₁ ≤ ctx₁.leftYield.length + sub₁.yield.length →
        ctx₂.leftYield.length ≤ a₂ → b₂ ≤ ctx₂.leftYield.length + sub₂.yield.length →
        (∀ l c r, cs₁ = l ++ c :: r →
          ¬ (ctx₁.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ a₁ ∧
             b₁ ≤ ctx₁.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) →
        (∀ l c r, cs₂ = l ++ c :: r →
          ¬ (ctx₂.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ a₂ ∧
             b₂ ≤ ctx₂.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) →
        ctx₁ = ctx₂ ∧ sub₁ = sub₂ := by
      intro ctx₁; induction ctx₁ with
      | hole =>
          intro ctx₂ sub₁ sub₂ A₁ A₂ cs₁ cs₂ a₁ b₁ a₂ b₂ hplug hsub₁ hsub₂ hlo hlen hpos
            ha₁ hb₁ _ _ hnc₁ _
          cases ctx₂ with
          | hole => exact ⟨rfl, hplug⟩
          | step B l sub₂' r =>
              exfalso
              simp only [Ogden68.RawCtx.plug, hsub₁, Ogden68.RawTree.node.injEq] at hplug
              simp only [Ogden68.RawCtx.leftYield, List.length_nil, List.length_append] at hlo ha₁ hb₁ hnc₁
              have hly0 : (l.map Ogden68.RawTree.yield).flatten.length = 0 := by omega
              have hsub2'_len : sub₂.yield.length ≤ (sub₂'.plug sub₂).yield.length := by
                rw [Ogden68.RawCtx.plug_yield]; simp; omega
              exact hnc₁ l (sub₂'.plug sub₂) r hplug.2 ⟨by omega, by omega⟩
      | step A l₁ ctx₁' r₁ ih =>
          intro ctx₂ sub₁ sub₂ A₁ A₂ cs₁ cs₂ a₁ b₁ a₂ b₂ hplug hsub₁ hsub₂ hlo hlen hpos
            ha₁ hb₁ ha₂ hb₂ hnc₁ hnc₂
          cases ctx₂ with
          | hole =>
              exfalso
              simp only [Ogden68.RawCtx.plug, hsub₂, Ogden68.RawTree.node.injEq] at hplug
              simp only [Ogden68.RawCtx.leftYield, List.length_nil, List.length_append] at hlo ha₂ hb₂ hnc₂
              have hly0 : (l₁.map Ogden68.RawTree.yield).flatten.length = 0 := by omega
              have hsub1'_len : sub₁.yield.length ≤ (ctx₁'.plug sub₁).yield.length := by
                rw [Ogden68.RawCtx.plug_yield]; simp; omega
              exact hnc₂ l₁ (ctx₁'.plug sub₁) r₁ hplug.2.symm ⟨by omega, by omega⟩
          | step B l₂ ctx₂' r₂ =>
              simp only [Ogden68.RawCtx.plug, Ogden68.RawTree.node.injEq] at hplug; rcases hplug with ⟨rfl, hcs⟩
              have hlen_l : l₁.length = l₂.length := by
                by_contra hne
                have hlt_contra : ∀ (la lb : List (Ogden68.RawTree (PDACFGVar Q Γ) CounterSym))
                    (ca cb : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym) (ra rb : List _),
                    la ++ ca :: ra = lb ++ cb :: rb → la.length < lb.length →
                    (la.map Ogden68.RawTree.yield).flatten.length + ca.yield.length ≤
                      (lb.map Ogden68.RawTree.yield).flatten.length := by
                  intro la lb ca cb ra rb heq hlt
                  have hpref : la ++ [ca] <+: lb := by
                    have h1 := congrArg (List.take (la.length + 1)) heq
                    rw [show la ++ ca :: ra = (la ++ [ca]) ++ ra by simp,
                      List.take_append_of_le_length (show la.length + 1 ≤ (la ++ [ca]).length by simp),
                      List.take_append_of_le_length (show la.length + 1 ≤ lb.length by omega)] at h1
                    have h1' : la ++ [ca] = lb.take (la.length + 1) := by
                      simpa [List.take_of_length_le (show (la ++ [ca]).length ≤ la.length + 1 by simp)] using h1
                    exact ⟨lb.drop (la.length + 1), by rw [h1', List.take_append_drop]⟩
                  rcases hpref with ⟨rem, hrem⟩; rw [← hrem]; simp
                have h1_ge : sub₁.yield.length ≤ (ctx₁'.plug sub₁).yield.length := by
                  rw [Ogden68.RawCtx.plug_yield]; simp; omega
                have h2_ge : sub₂.yield.length ≤ (ctx₂'.plug sub₂).yield.length := by
                  rw [Ogden68.RawCtx.plug_yield]; simp; omega
                simp only [Ogden68.RawCtx.leftYield, List.length_append] at hlo; by_cases h12 : l₁.length < l₂.length
                · have hle := hlt_contra l₁ l₂ (ctx₁'.plug sub₁) (ctx₂'.plug sub₂) r₁ r₂ hcs h12
                  have hle1 : ctx₁'.leftYield.length + sub₁.yield.length ≤ (ctx₁'.plug sub₁).yield.length := by
                    rw [Ogden68.RawCtx.plug_yield]; simp
                  omega
                · have h21 : l₂.length < l₁.length := by omega
                  have hle := hlt_contra l₂ l₁ (ctx₂'.plug sub₂) (ctx₁'.plug sub₁) r₂ r₁ hcs.symm h21
                  have hle2 : ctx₂'.leftYield.length + sub₂.yield.length ≤ (ctx₂'.plug sub₂).yield.length := by
                    rw [Ogden68.RawCtx.plug_yield]; simp
                  omega
              have hl_eq : l₁ = l₂ := by have h1 := congrArg (List.take l₁.length) hcs; simpa [hlen_l] using h1
              subst hl_eq; have htail : ctx₁'.plug sub₁ :: r₁ = ctx₂'.plug sub₂ :: r₂ := List.append_cancel_left hcs
              rcases List.cons.inj htail with ⟨hplug', rfl⟩
              simp only [Ogden68.RawCtx.leftYield, List.length_append] at hlo ha₁ hb₁ ha₂ hb₂ hnc₁ hnc₂
              let L := (l₁.map Ogden68.RawTree.yield).flatten.length
              have hlo' : ctx₁'.leftYield.length = ctx₂'.leftYield.length := by omega
              rcases ih ctx₂' sub₁ sub₂ A₁ A₂ cs₁ cs₂ (a₁ - L) (b₁ - L) (a₂ - L) (b₂ - L)
                  hplug' hsub₁ hsub₂ hlo' hlen hpos (by omega) (by omega) (by omega) (by omega)
                  (fun l c r hcs1 hcov => hnc₁ l c r hcs1 ⟨by omega, by omega⟩)
                  (fun l c r hcs2 hcov => hnc₂ l c r hcs2 ⟨by omega, by omega⟩) with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩
    intro _ ctx₁ ctx₂ sub₁ sub₂ A₁ A₂ cs₁ cs₂ a₁ b₁ a₂ b₂ h1 h2
    exact haux ctx₁ ctx₂ sub₁ sub₂ A₁ A₂ cs₁ cs₂ a₁ b₁ a₂ b₂ (h1.trans h2.symm)
  -- For any valid tree `t` with `G`-rules (`rhs.length ≤ 3`) covering `[lo, lo + t.yield.length)`
  -- and any sub-interval `[a, b)` with `b - a ≥ 2`, find a splitting context/subtree where
  -- no child covers `[a, b)` and one of the `≤ 2` internal child boundaries lies strictly in `(a, b)`.
  have hsplit_node : ∀ (t : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym) (lo a b : ℕ),
      t.Valid G → 2 ≤ b - a → lo ≤ a → b ≤ lo + t.yield.length →
      ∃ (ctx : Ogden68.RawCtx (PDACFGVar Q Γ) CounterSym)
        (sub : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym) (A : PDACFGVar Q Γ)
        (cs : List (Ogden68.RawTree (PDACFGVar Q Γ) CounterSym)),
        ctx.plug sub = t ∧ sub = .node A cs ∧ cs.length ≤ 3 ∧
        lo + ctx.leftYield.length ≤ a ∧ b ≤ lo + ctx.leftYield.length + sub.yield.length ∧
        (∃ (bd : ℕ), (bd = lo + ctx.leftYield.length + (cs.take 1 |>.map Ogden68.RawTree.yield).flatten.length ∨
          bd = lo + ctx.leftYield.length + (cs.take 2 |>.map Ogden68.RawTree.yield).flatten.length) ∧
          a < bd ∧ bd < b) ∧
        (∀ l c r, cs = l ++ c :: r →
          ¬ (lo + ctx.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ a ∧
             b ≤ lo + ctx.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) := by
    intro t
    refine Ogden68.RawTree.ind (P := fun t => ∀ lo a b, t.Valid G → 2 ≤ b - a → lo ≤ a →
        b ≤ lo + t.yield.length →
        ∃ (ctx : Ogden68.RawCtx (PDACFGVar Q Γ) CounterSym)
          (sub : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym) (A : PDACFGVar Q Γ)
          (cs : List (Ogden68.RawTree (PDACFGVar Q Γ) CounterSym)),
          ctx.plug sub = t ∧ sub = .node A cs ∧ cs.length ≤ 3 ∧
          lo + ctx.leftYield.length ≤ a ∧ b ≤ lo + ctx.leftYield.length + sub.yield.length ∧
          (∃ (bd : ℕ), (bd = lo + ctx.leftYield.length + (cs.take 1 |>.map Ogden68.RawTree.yield).flatten.length ∨
            bd = lo + ctx.leftYield.length + (cs.take 2 |>.map Ogden68.RawTree.yield).flatten.length) ∧
            a < bd ∧ bd < b) ∧
          (∀ l c r, cs = l ++ c :: r →
            ¬ (lo + ctx.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ a ∧
               b ≤ lo + ctx.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)))
      ?_ ?_ t
    · intro x lo a b _ h2 hloa hbhi; simp [Ogden68.RawTree.yield] at hbhi; omega
    · intro A cs ih lo a b hv h2 hloa hbhi; simp only [Ogden68.RawTree.Valid] at hv
      have hlen3 : cs.length ≤ 3 := by have := pdaToOgdenCFG_rhs_len_le_three P hv.1; simpa using this
      by_cases hcov : ∃ l c r, cs = l ++ c :: r ∧
          lo + (l.map Ogden68.RawTree.yield).flatten.length ≤ a ∧
          b ≤ lo + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length
      · rcases hcov with ⟨l, c, r, hcs_eq, hc_lo, hc_hi⟩; have hc_mem : c ∈ cs := by rw [hcs_eq]; simp
        rcases ih c hc_mem (lo + (l.map Ogden68.RawTree.yield).flatten.length) a b
            (hv.2 c hc_mem) h2 hc_lo hc_hi with
          ⟨ctx', sub, B, bs, hplug, hsub, hbs3, hlo', hhi', hbd, hnocov⟩
        refine ⟨.step A l ctx' r, sub, B, bs,
          by simp [Ogden68.RawCtx.plug, hplug, hcs_eq], hsub, hbs3,
          by simp only [Ogden68.RawCtx.leftYield, List.length_append]; omega,
          by simp only [Ogden68.RawCtx.leftYield, List.length_append]; omega, ?_, ?_⟩
        · rcases hbd with ⟨bd, hbd_eq, ha_bd, bd_b⟩; refine ⟨bd, ?_, ha_bd, bd_b⟩; rcases hbd_eq with rfl | rfl
          · left; simp only [Ogden68.RawCtx.leftYield, List.length_append]; omega
          · right; simp only [Ogden68.RawCtx.leftYield, List.length_append]; omega
        · intro l' ch r' hbs_eq ⟨h1, h2'⟩; simp only [Ogden68.RawCtx.leftYield, List.length_append] at h1 h2'
          exact hnocov l' ch r' hbs_eq ⟨by omega, by omega⟩
      · refine ⟨.hole, .node A cs, A, cs, rfl, rfl, hlen3,
          by simpa [Ogden68.RawCtx.leftYield] using hloa,
          by simpa [Ogden68.RawCtx.leftYield] using hbhi, ?_, ?_⟩
        · simp only [Ogden68.RawCtx.leftYield, List.length_nil, Nat.add_zero]
          rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩
          · simp [Ogden68.RawTree.yield] at hbhi; omega
          · exfalso; apply hcov; refine ⟨[], c0, [], rfl, by simpa using hloa, ?_⟩
            simpa [Ogden68.RawTree.yield] using hbhi
          · let bd1 := lo + c0.yield.length
            have h1 : a < bd1 := by
              by_contra hle; apply hcov; refine ⟨[c0], c1, [], rfl, by simpa [bd1] using hle, ?_⟩
              simpa [Ogden68.RawTree.yield, Nat.add_assoc] using hbhi
            have h2' : bd1 < b := by
              by_contra hle; apply hcov; refine ⟨[], c0, [c1], rfl, by simpa using hloa, by simpa [bd1] using hle⟩
            exact ⟨bd1, Or.inl (by simp [bd1]), h1, h2'⟩
          · let bd1 := lo + c0.yield.length; let bd2 := lo + (c0.yield.length + c1.yield.length)
            by_cases h1 : a < bd1 ∧ bd1 < b
            · exact ⟨bd1, Or.inl (by simp [bd1]), h1.1, h1.2⟩
            · have h2' : a < bd2 ∧ bd2 < b := by
                by_contra hnot
                by_cases ha1 : a < bd1
                · have hble1 : b ≤ bd1 := by omega
                  apply hcov; exact ⟨[], c0, [c1, c2], rfl, by simpa using hloa, by simpa [bd1] using hble1⟩
                · by_cases ha2 : a < bd2
                  · have hble2 : b ≤ bd2 := by omega
                    apply hcov; refine ⟨[c0], c1, [c2], rfl, by simp; omega, by simp [bd2] at hble2 ⊢; omega⟩
                  · apply hcov; refine ⟨[c0, c1], c2, [], rfl, by simp [bd2] at ha2 ⊢; omega, ?_⟩
                    simp [Ogden68.RawTree.yield] at hbhi ⊢; omega
              exact ⟨bd2, Or.inr (by simp [bd2]), h2'.1, h2'.2⟩
          · simp at hlen3
        · intro l c r hcs_eq ⟨h1, h2'⟩
          exact hcov ⟨l, c, r, hcs_eq, by simpa [Ogden68.RawCtx.leftYield] using h1,
            by simpa [Ogden68.RawCtx.leftYield] using h2'⟩
  -- For each `i : Fin (2 ^ n)`, extract the splitting node for `[pos i, pos i + n)` in `T.tree`.
  let pos : Fin (2 ^ n) → ℕ := fun i => i.1 * (n + 1) + 1
  have hT_len : T.tree.yield.length = (counterWord n ++ suf).length := by change T.yield.length = _; rw [hTy]
  have hpick : ∀ i : Fin (2 ^ n),
      ∃ (ctx : Ogden68.RawCtx (PDACFGVar Q Γ) CounterSym)
        (sub : Ogden68.RawTree (PDACFGVar Q Γ) CounterSym) (A : PDACFGVar Q Γ)
        (cs : List (Ogden68.RawTree (PDACFGVar Q Γ) CounterSym)),
        ctx.plug sub = T.tree ∧ sub = .node A cs ∧ cs.length ≤ 3 ∧
        ctx.leftYield.length ≤ pos i ∧ pos i + n ≤ ctx.leftYield.length + sub.yield.length ∧
        (∃ (bd : ℕ), (bd = ctx.leftYield.length + (cs.take 1 |>.map Ogden68.RawTree.yield).flatten.length ∨
          bd = ctx.leftYield.length + (cs.take 2 |>.map Ogden68.RawTree.yield).flatten.length) ∧
          pos i < bd ∧ bd < pos i + n) ∧
        (∀ l c r, cs = l ++ c :: r →
          ¬ (ctx.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ pos i ∧
             pos i + n ≤ ctx.leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) := by
    intro i
    have hhi : pos i + n ≤ 0 + T.tree.yield.length := by
      rw [hT_len, List.length_append, counterWord_length]
      have h1 : (i.1 + 1) * (n + 1) ≤ 2 ^ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt i.2)
      have h2 : (i.1 + 1) * (n + 1) = pos i + n := by simp [pos, Nat.succ_mul]; omega
      omega
    simpa using hsplit_node T.tree 0 (pos i) (pos i + n) T.valid (by omega) (Nat.zero_le _) hhi
  classical
  let ctxOf (i : Fin (2 ^ n)) := (hpick i).choose; let subOf (i : Fin (2 ^ n)) := (hpick i).choose_spec.choose
  let ntOf (i : Fin (2 ^ n)) := (hpick i).choose_spec.choose_spec.choose
  let csOf (i : Fin (2 ^ n)) := (hpick i).choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ i : Fin (2 ^ n),
      (ctxOf i).plug (subOf i) = T.tree ∧ subOf i = .node (ntOf i) (csOf i) ∧ (csOf i).length ≤ 3 ∧
      (ctxOf i).leftYield.length ≤ pos i ∧
      pos i + n ≤ (ctxOf i).leftYield.length + (subOf i).yield.length ∧
      (∃ bd, (bd = (ctxOf i).leftYield.length + ((csOf i).take 1 |>.map Ogden68.RawTree.yield).flatten.length ∨
        bd = (ctxOf i).leftYield.length + ((csOf i).take 2 |>.map Ogden68.RawTree.yield).flatten.length) ∧
        pos i < bd ∧ bd < pos i + n) ∧
      (∀ l c r, csOf i = l ++ c :: r →
        ¬ ((ctxOf i).leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length ≤ pos i ∧
           pos i + n ≤ (ctxOf i).leftYield.length + (l.map Ogden68.RawTree.yield).flatten.length + c.yield.length)) :=
    fun i => (hpick i).choose_spec.choose_spec.choose_spec.choose_spec
  -- Key swap lemma: if `ntOf i = ntOf j`, then `ctxOf i = ctxOf j` and `subOf i = subOf j`!
  have hsame_node : ∀ i j : Fin (2 ^ n), ntOf i = ntOf j → ctxOf i = ctxOf j ∧ subOf i = subOf j := by
    intro i j hnt; have hi := hspec i; have hj := hspec j
    have hvi := Ogden68.RawCtx.valid_of_plug_valid (hi.1.symm ▸ T.valid)
    have hvj := Ogden68.RawCtx.valid_of_plug_valid (hj.1.symm ▸ T.valid)
    have hri : (subOf i).rootSym = .nt (ntOf i) := by rw [hi.2.1]; rfl
    have hrj : (subOf j).rootSym = .nt (ntOf i) := by rw [hj.2.1, hnt]; rfl
    have hswap_v : ((ctxOf i).plug (subOf j)).Valid G := Ogden68.RawCtx.plug_valid (hrj.symm ▸ hri ▸ hvi.1) hvj.2 rfl
    have hswap_r : ((ctxOf i).plug (subOf j)).rootSym = .nt G.start := by
      rw [Ogden68.RawCtx.plug_rootSym, hrj, ← hri, ← Ogden68.RawCtx.plug_rootSym, hi.1, T.root_eq]
    have hswap_y : ((ctxOf i).plug (subOf j)).yield = counterWord n ++ suf :=
      (hGlang _).mp ⟨⟨(ctxOf i).plug (subOf j), hswap_r, hswap_v⟩, rfl⟩
    have hTi_y : ((ctxOf i).plug (subOf i)).yield = counterWord n ++ suf := by rw [hi.1]; exact hTy
    rw [Ogden68.RawCtx.plug_yield] at hswap_y hTi_y
    have hy_eq : (subOf j).yield = (subOf i).yield := by
      have hcomb : (ctxOf i).leftYield ++ ((subOf j).yield ++ (ctxOf i).rightYield) =
          (ctxOf i).leftYield ++ ((subOf i).yield ++ (ctxOf i).rightYield) := by
        simpa only [List.append_assoc] using hswap_y.trans hTi_y.symm
      exact List.append_cancel_right (List.append_cancel_left hcomb)
    -- `bitsOf n i.1` is an infix of `(subOf i).yield = (subOf j).yield`, which forces `lo_i = lo_j`!
    have hbits_in_i : ∃ pre1 post1, pre1.length = pos i - (ctxOf i).leftYield.length ∧
        (subOf i).yield = pre1 ++ bitsOf n i.1 ++ post1 := by
      rcases counterWord_split_at n i.1 i.2 with ⟨pre_cw, post_cw, hpre_cw, hcw_eq⟩
      have hfull : (ctxOf i).leftYield ++ (subOf i).yield ++ (ctxOf i).rightYield =
          pre_cw ++ bitsOf n i.1 ++ (post_cw ++ suf) := by
        rw [hTi_y, hcw_eq]; simp [List.append_assoc]
      let off := pos i - (ctxOf i).leftYield.length
      refine ⟨(subOf i).yield.take off, (subOf i).yield.drop (off + n),
        List.length_take_of_le (by omega), ?_⟩
      have hmid_eq : ((subOf i).yield.drop off).take n = bitsOf n i.1 := by
        have h1 := congrArg (fun l => (l.drop (pos i)).take n) hfull
        have hL : (((ctxOf i).leftYield ++ (subOf i).yield ++ (ctxOf i).rightYield).drop (pos i)).take n =
            ((subOf i).yield.drop off).take n := by
          rw [List.append_assoc, List.drop_append,
            List.drop_eq_nil_of_le hi.2.2.2.1, List.nil_append,
            List.drop_append, List.take_append_of_le_length (by simp; omega)]
        have hR : ((pre_cw ++ bitsOf n i.1 ++ (post_cw ++ suf)).drop (pos i)).take n = bitsOf n i.1 := by
          have hp_eq : pre_cw.length = pos i := hpre_cw
          rw [List.append_assoc, ← hp_eq, List.drop_left,
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        exact hL.symm.trans (h1.trans hR)
      calc (subOf i).yield
          = (subOf i).yield.take off ++ (subOf i).yield.drop off := (List.take_append_drop _ _).symm
        _ = (subOf i).yield.take off ++
            (((subOf i).yield.drop off).take n ++ ((subOf i).yield.drop off).drop n) := by
              congr 1; exact (List.take_append_drop n _).symm
        _ = (subOf i).yield.take off ++ bitsOf n i.1 ++ (subOf i).yield.drop (off + n) := by
              rw [hmid_eq, List.drop_drop, List.append_assoc]
    rcases hbits_in_i with ⟨pre1, post1, hpre1_len, hsubi_eq⟩
    have hTj_y : (ctxOf j).leftYield ++ (subOf j).yield ++ (ctxOf j).rightYield = counterWord n ++ suf := by
      rw [← Ogden68.RawCtx.plug_yield, hj.1]; exact hTy
    rw [hy_eq, hsubi_eq] at hTj_y
    have huniq := counterWord_unique_bit_infix hn hsuf
      (pre := (ctxOf j).leftYield ++ pre1) (mid := bitsOf n i.1)
      (post := post1 ++ (ctxOf j).rightYield)
      (by simpa [List.append_assoc] using hTj_y) (bitsOf_length n i.1) (fun _ hm => mem_bitsOf_isBit hm)
    rcases huniq with ⟨k, hk_lt, hk_pos, hk_bits⟩; have hki : k = i.1 := (bitsOf_inj i.2 hk_lt hk_bits).symm; subst hki
    have hlo_eq : (ctxOf i).leftYield.length = (ctxOf j).leftYield.length := by
      simp only [List.length_append, hpre1_len] at hk_pos; have := hi.2.2.2.1; simp [pos] at hk_pos this ⊢; omega
    exact hctx_eq_of_span hi.1 hj.1 hi.2.1 hj.2.1 hlo_eq (congrArg List.length hy_eq.symm)
      (by omega) hi.2.2.2.1 hi.2.2.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hi.2.2.2.2.2.2 hj.2.2.2.2.2.2
  -- Every fiber of `ntOf : Fin (2 ^ n) → PDACFGVar Q Γ` has cardinality `≤ 2`!
  have hfiber_le : ∀ A : PDACFGVar Q Γ, (Finset.univ.filter (fun i : Fin (2 ^ n) => ntOf i = A)).card ≤ 2 := by
    intro A; by_cases hne : (Finset.univ.filter (fun i : Fin (2 ^ n) => ntOf i = A)).Nonempty
    · rcases hne with ⟨i₀, hi₀⟩; have hnt₀ : ntOf i₀ = A := (Finset.mem_filter.mp hi₀).2
      let bd1 := (ctxOf i₀).leftYield.length + ((csOf i₀).take 1 |>.map Ogden68.RawTree.yield).flatten.length
      let bd2 := (ctxOf i₀).leftYield.length + ((csOf i₀).take 2 |>.map Ogden68.RawTree.yield).flatten.length
      let toBool : Fin (2 ^ n) → Bool := fun i => decide (pos i < bd1 ∧ bd1 < pos i + n)
      have hinj : Set.InjOn toBool (Finset.univ.filter (fun i : Fin (2 ^ n) => ntOf i = A)) := by
        intro i hi j hj hbeq; have hnti : ntOf i = A := (Finset.mem_filter.mp hi).2
        have hntj : ntOf j = A := (Finset.mem_filter.mp hj).2; have hnode_i := hsame_node i i₀ (hnti.trans hnt₀.symm)
        have hnode_j := hsame_node j i₀ (hntj.trans hnt₀.symm)
        have hcs_i : csOf i = csOf i₀ := by
          have h1 := (hspec i).2.1; have h2 := (hspec i₀).2.1
          rw [hnode_i.2, h2, Ogden68.RawTree.node.injEq] at h1; exact h1.2.symm
        have hcs_j : csOf j = csOf i₀ := by
          have h1 := (hspec j).2.1; have h2 := (hspec i₀).2.1
          rw [hnode_j.2, h2, Ogden68.RawTree.node.injEq] at h1; exact h1.2.symm
        rcases (hspec i).2.2.2.2.2.1 with ⟨bdi, hbdi_eq, hpi_lt, hbdi_lt⟩
        rcases (hspec j).2.2.2.2.2.1 with ⟨bdj, hbdj_eq, hpj_lt, hbdj_lt⟩; rw [hnode_i.1, hcs_i] at hbdi_eq
        rw [hnode_j.1, hcs_j] at hbdj_eq
        have hdisj : ∀ (bd : ℕ), pos i < bd → bd < pos i + n → pos j < bd → bd < pos j + n → i = j := by
          intro bd h1 h2 h3 h4; apply Fin.ext; by_contra hne_ij
          by_cases hlt : i.1 < j.1
          · have hstep : (i.1 + 1) * (n + 1) ≤ j.1 * (n + 1) :=
              Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hlt)
            simp only [pos, Nat.succ_mul] at h1 h2 h3 h4 hstep; omega
          · have hlt2 : j.1 < i.1 := by omega
            have hstep : (j.1 + 1) * (n + 1) ≤ i.1 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hlt2)
            simp only [pos, Nat.succ_mul] at h1 h2 h3 h4 hstep; omega
        by_cases hb1 : pos i < bd1 ∧ bd1 < pos i + n
        · have hb1j : pos j < bd1 ∧ bd1 < pos j + n := by
            have h1 : toBool i = true := by simp [toBool, hb1]
            rw [hbeq] at h1; simpa [toBool] using h1
          exact hdisj bd1 hb1.1 hb1.2 hb1j.1 hb1j.2
        · have hb1j : ¬ (pos j < bd1 ∧ bd1 < pos j + n) := by
            have h1 : toBool i = false := by simp only [toBool, decide_eq_false_iff_not]; exact hb1
            rw [hbeq] at h1; simpa only [toBool, decide_eq_false_iff_not] using h1
          have hbdi2 : bdi = bd2 := by
            rcases hbdi_eq with rfl | rfl
            · exact absurd ⟨hpi_lt, hbdi_lt⟩ hb1
            · rfl
          have hbdj2 : bdj = bd2 := by
            rcases hbdj_eq with rfl | rfl
            · exact absurd ⟨hpj_lt, hbdj_lt⟩ hb1j
            · rfl
          rw [hbdi2] at hpi_lt hbdi_lt; rw [hbdj2] at hpj_lt hbdj_lt; exact hdisj bd2 hpi_lt hbdi_lt hpj_lt hbdj_lt
      calc (Finset.univ.filter (fun i : Fin (2 ^ n) => ntOf i = A)).card
          = ((Finset.univ.filter (fun i : Fin (2 ^ n) => ntOf i = A)).image toBool).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by decide
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum : 2 ^ n ≤ 2 * Fintype.card (PDACFGVar Q Γ) := by
    calc 2 ^ n
        = (Finset.univ : Finset (Fin (2 ^ n))).card := by simp
      _ = ∑ A : PDACFGVar Q Γ, (Finset.univ.filter (fun i : Fin (2 ^ n) => ntOf i = A)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := ntOf) (fun _ _ => Finset.mem_univ _)]
      _ ≤ ∑ _A : PDACFGVar Q Γ, 2 := Finset.sum_le_sum (fun A _ => hfiber_le A)
      _ = 2 * Fintype.card (PDACFGVar Q Γ) := by simp [Nat.mul_comm]
  rw [card_pdaCFGVar Q Γ] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- The bad-counter language `C_n = {w ∈ {0, 1, $, #}* | w ≠ c_n #}` (Section 5). -/
def langCn (n : ℕ) (w : List CounterSym) : Prop :=
  w ≠ counterWord n ++ [.hash]

/-- **`Lemma 5.3` (Exponential DPDA Lower Bound for `C_n`, GJLZ24, `[GJLZ24-P2-3]`):**
Every DPDA recognizing `C_n` (`n ≥ 1`) satisfies
`2 ^ (n - 1) ≤ (3 * |Q| + 7) ^ 2 * (|Γ| + 1) ≤ (3 * |Q| + |Γ| + 7) ^ 3`,
via `ε`-loop-safe DPDA complementation (`dpdaComplement`) and `Claim 5.4`. -/
theorem gjlz24_lemma_5_3 {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {n : ℕ} (hn : 1 ≤ n) (P : PDA Q CounterSym Γ) (hdet : P.IsDeterministic)
    (hacc : ∀ w, P.Accepts w ↔ langCn n w) :
    2 ^ (n - 1) ≤ (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1) ∧
    (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1) ≤
      (3 * Fintype.card Q + Fintype.card Γ + 7) ^ 3 := by
  have hcomp := dpdaComplement_spec hdet
  have hsing : ∀ w, (dpdaComplement P).Accepts w ↔ w = counterWord n ++ [.hash] := by
    intro w; rw [hcomp.2 w, hacc w, langCn, Classical.not_not]
  have hcl := gjlz24_claim_5_4 hn (suf := [.hash]) (fun s hs => by simp at hs; subst hs; simp)
    (dpdaComplement P) hsing
  rw [dpdaComplement_card] at hcl; have h1 : 3 * (Fintype.card Q + 2) + 1 = 3 * Fintype.card Q + 7 := by omega
  have h2 : 3 * (Fintype.card Q + 2) + Fintype.card Γ + 1 = 3 * Fintype.card Q + Fintype.card Γ + 7 := by omega
  rw [h1, h2] at hcl; exact hcl

/-- A valid `n`-bit binary counter segment `d ∈ {b0, b1}^n`. -/
def IsCounterSegment (n : ℕ) (d : List CounterSym) : Prop :=
  d.length = n ∧ ∀ s ∈ d, s = .b0 ∨ s = .b1

/-- Exact bit-by-bit characterization of binary increment `bitsVal d_cur = bitsVal d_prev + 1`
for `n`-bit segments with `d_prev ≠ 1^n` (used in `Lemmas 5.2` and `6.2`). -/
theorem bitsVal_succ_iff {n : ℕ} {d_prev d_cur : List CounterSym}
    (hp : IsCounterSegment n d_prev) (hc : IsCounterSegment n d_cur)
    (hne1 : d_prev ≠ List.replicate n .b1) :
    bitsVal d_cur = bitsVal d_prev + 1 ↔
      ∀ (j : ℕ) (hj : j < n),
        if CounterSym.b0 ∈ d_prev.drop (j + 1) then
          d_cur[j]'(by rw [hc.1]; exact hj) = d_prev[j]'(by rw [hp.1]; exact hj)
        else
          d_cur[j]'(by rw [hc.1]; exact hj) ≠ d_prev[j]'(by rw [hp.1]; exact hj) := by
  induction n generalizing d_prev d_cur with
  | zero => have h0 : d_prev = [] := List.eq_nil_of_length_eq_zero hp.1; exact absurd h0 hne1
  | succ n ih =>
      have hp_ne : d_prev ≠ [] := by intro h; have h1 := hp.1; rw [h] at h1; simp at h1
      have hc_ne : d_cur ≠ [] := by intro h; have h1 := hc.1; rw [h] at h1; simp at h1
      have hdp : d_prev = d_prev.dropLast ++ [d_prev.getLast hp_ne] := (List.dropLast_append_getLast hp_ne).symm
      have hdc : d_cur = d_cur.dropLast ++ [d_cur.getLast hc_ne] := (List.dropLast_append_getLast hc_ne).symm
      generalize d_prev.dropLast = p, d_prev.getLast hp_ne = bp at hdp
      generalize d_cur.dropLast = c, d_cur.getLast hc_ne = bc at hdc
      subst hdp; subst hdc; have hplen : p.length = n := by have := hp.1; simp at this; omega
      have hclen : c.length = n := by have := hc.1; simp at this; omega
      have hpb : ∀ s ∈ p, s = .b0 ∨ s = .b1 := fun s hs => hp.2 s (List.mem_append_left _ hs)
      have hcb : ∀ s ∈ c, s = .b0 ∨ s = .b1 := fun s hs => hc.2 s (List.mem_append_left _ hs)
      have hbp : bp = .b0 ∨ bp = .b1 := hp.2 bp (List.mem_append_right _ List.mem_cons_self)
      have hbc : bc = .b0 ∨ bc = .b1 := hc.2 bc (List.mem_append_right _ List.mem_cons_self); rcases hbp with rfl | rfl
      · -- `bp = .b0`: increment simply flips LSB to `.b1` and keeps `c = p`!
        constructor
        · intro hv j hj; rw [bitsVal_append_singleton, bitsVal_append_singleton] at hv
          have hbc1 : bc = .b1 := by
            rcases hbc with rfl | rfl
            · simp at hv; omega
            · rfl
          subst hbc1; have hval_eq : bitsVal c = bitsVal p := by simp at hv; omega
          have hcp : c = p := by
            have h1 := bitsOf_bitsVal_eq hpb; have h2 := bitsOf_bitsVal_eq hcb
            rw [← h2.2, ← h1.2, hclen, hplen, hval_eq]
          subst c; by_cases hjn : j < n
          · have hmem0 : CounterSym.b0 ∈ (p ++ [CounterSym.b0]).drop (j + 1) := by
              rw [List.drop_append_of_le_length (by omega)]; simp
            simp only [hmem0, ↓reduceIte]; rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          · have hjeq : j = n := by omega
            subst j; have hdrop : (p ++ [CounterSym.b0]).drop (n + 1) = [] := List.drop_eq_nil_of_le (by simp [hplen])
            simp only [hdrop, List.not_mem_nil, ↓reduceIte]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simp [hplen]
        · intro hall; have hn_case := hall n (Nat.lt_succ_self n)
          have hdrop : (p ++ [CounterSym.b0]).drop (n + 1) = [] := List.drop_eq_nil_of_le (by simp [hplen])
          simp only [hdrop, List.not_mem_nil, ↓reduceIte] at hn_case
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hn_case
          simp only [hplen, hclen, Nat.sub_self, List.getElem_cons_zero] at hn_case
          have hbc1 : bc = .b1 := by rcases hbc with rfl | rfl <;> simp_all
          subst hbc1
          have hcp : c = p := by
            apply List.ext_getElem (by omega)
            intro j hj1 hj2; have hj_case := hall j (by omega)
            have hmem0 : CounterSym.b0 ∈ (p ++ [CounterSym.b0]).drop (j + 1) := by
              rw [List.drop_append_of_le_length (by omega)]; simp
            simp only [hmem0, ↓reduceIte] at hj_case
            rw [List.getElem_append_left hj1, List.getElem_append_left hj2] at hj_case; exact hj_case
          subst c; simp [bitsVal_append_singleton]
      · -- `bp = .b1`: carry propagates into `p` (with `p ≠ 1^n`), and LSB flips to `.b0`!
        have hp_ne1 : p ≠ List.replicate n .b1 := by intro heq; apply hne1; rw [heq, List.replicate_succ']
        have hih := ih ⟨hplen, hpb⟩ ⟨hclen, hcb⟩ hp_ne1; constructor
        · intro hv j hj; rw [bitsVal_append_singleton, bitsVal_append_singleton] at hv
          have hbc0 : bc = .b0 := by
            rcases hbc with rfl | rfl
            · rfl
            · simp at hv; omega
          subst hbc0; have hv' : bitsVal c = bitsVal p + 1 := by simp at hv; omega
          by_cases hjn : j < n
          · have hmem_iff : CounterSym.b0 ∈ (p ++ [CounterSym.b1]).drop (j + 1) ↔
                CounterSym.b0 ∈ p.drop (j + 1) := by
              rw [List.drop_append_of_le_length (by omega)]; simp
            have hj_ih := hih.mp hv' j hjn
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            by_cases h0 : CounterSym.b0 ∈ p.drop (j + 1)
            · simp only [hmem_iff.mpr h0, ↓reduceIte]; simp only [h0, ↓reduceIte] at hj_ih; exact hj_ih
            · simp only [hmem_iff.not.mpr h0, ↓reduceIte]; simp only [h0, ↓reduceIte] at hj_ih; exact hj_ih
          · have hjeq : j = n := by omega
            subst j; have hdrop : (p ++ [CounterSym.b1]).drop (n + 1) = [] := List.drop_eq_nil_of_le (by simp [hplen])
            simp only [hdrop, List.not_mem_nil, ↓reduceIte]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simp [hplen, hclen]
        · intro hall; have hn_case := hall n (Nat.lt_succ_self n)
          have hdrop : (p ++ [CounterSym.b1]).drop (n + 1) = [] := List.drop_eq_nil_of_le (by simp [hplen])
          simp only [hdrop, List.not_mem_nil, ↓reduceIte] at hn_case
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hn_case
          simp only [hplen, hclen, Nat.sub_self, List.getElem_cons_zero] at hn_case
          have hbc0 : bc = .b0 := by rcases hbc with rfl | rfl <;> simp_all
          subst hbc0
          have hv' : bitsVal c = bitsVal p + 1 := by
            apply hih.mpr
            intro j hjn; have hj_case := hall j (by omega)
            have hmem_iff : CounterSym.b0 ∈ (p ++ [CounterSym.b1]).drop (j + 1) ↔ CounterSym.b0 ∈ p.drop (j + 1) := by
              rw [List.drop_append_of_le_length (by omega)]; simp
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hj_case
            by_cases h0 : CounterSym.b0 ∈ p.drop (j + 1)
            · simp only [h0, ↓reduceIte]; simp only [hmem_iff.mpr h0, ↓reduceIte] at hj_case; exact hj_case
            · simp only [h0, ↓reduceIte]; simp only [hmem_iff.not.mpr h0, ↓reduceIte] at hj_case; exact hj_case
          rw [bitsVal_append_singleton, bitsVal_append_singleton, hv']; simp; omega

/-- Three-symbol stack alphabet `{s0, s1, sd}` for the bad-counter HD-PDA `pdaCn` (`Lemma 5.2`). -/
inductive CounterStack where
  -- Stored bit `0`.
  | s0 : CounterStack
  -- Stored bit `1`.
  | s1 : CounterStack
  -- Stored delimiter `$`.
  | sd : CounterStack
deriving DecidableEq, Repr

/-- Equivalence `CounterStack ≃ Fin 3`, supplying `Fintype CounterStack`. -/
def CounterStack.equivFin3 : CounterStack ≃ Fin 3 where
  toFun | .s0 => 0 | .s1 => 1 | .sd => 2
  invFun | ⟨0, _⟩ => .s0 | ⟨1, _⟩ => .s1 | ⟨2, _⟩ => .sd
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- Finite-type instance for `CounterStack`. -/
instance CounterStack.instFintype : Fintype CounterStack :=
  Fintype.ofEquiv _ CounterStack.equivFin3.symm

/-- Maps an input symbol of `CounterSym` to its pushed stack symbol (`b0 ↦ s0, b1 ↦ s1, $ ↦ sd`). -/
def symToStack : CounterSym → CounterStack
  | .b0 => .s0
  | .b1 => .s1
  | .dollar => .sd
  | .hash => .sd

/-- Syntactically well-formed counter prefix language
`L_c = {$ d_0 $ d_1 ... $ d_m | d_0 = 0^n, d_i = 1^n ↔ i = m, d_i ∈ {0, 1}^n}` (Section 5). -/
def InLc (n : ℕ) (w : List CounterSym) : Prop :=
  ∃ ds : List (List CounterSym),
    1 ≤ ds.length ∧
    (∀ d ∈ ds, IsCounterSegment n d) ∧
    ds.head? = some (List.replicate n .b0) ∧
    (∀ (k : ℕ) (hk : k < ds.length), ds[k]'hk = List.replicate n .b1 ↔ k + 1 = ds.length) ∧
    w = (ds.map (CounterSym.dollar :: ·)).flatten

/-- `counterWord n` lies in `InLc n` for every `n`. -/
theorem counterWord_inLc (n : ℕ) : InLc n (counterWord n) := by
  refine ⟨(List.range (2 ^ n)).map (bitsOf n), ?_, ?_, ?_, ?_, ?_⟩
  · simp; exact Nat.one_le_two_pow
  · intro d hd; rcases List.mem_map.mp hd with ⟨i, _, rfl⟩; exact ⟨bitsOf_length n i, fun _ hm => mem_bitsOf_isBit hm⟩
  · have hpos : 0 < 2 ^ n := Nat.two_pow_pos n; cases h : 2 ^ n with
    | zero => omega
    | succ m => rw [List.range_eq_range', List.range'_succ]; simp [bitsOf_zero]
  · intro k hk; simp only [List.length_map, List.length_range] at hk ⊢; rw [List.getElem_map, List.getElem_range]
    constructor
    · intro h1; have h2 := bitsOf_allOnes n; have hlt1 : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) (by decide)
      have heq := bitsOf_inj hk hlt1 (h1.trans h2.symm); omega
    · intro hlast; have hk_eq : k = 2 ^ n - 1 := by omega
      rw [hk_eq, bitsOf_allOnes]
  · simp [counterWord, List.map_map, Function.comp_def]

/-- Phase update of the 3-phase binary-increment verifier (`0 = noDol`, `1 = dolNoZero`,
`2 = dolHasZero`). -/
def verifyStepPhase (x : CounterStack) (phase : Fin 3) : Fin 3 :=
  match phase with
  | ⟨0, _⟩ => if x = .sd then 1 else 0
  | ⟨1, _⟩ => if x = .s0 then 2 else 1
  | ⟨2, _⟩ => 2

/-- Iterated `verifyStepPhase` across a popped sequence of stack symbols. -/
def verifyRunPhase : List CounterStack → Fin 3 → Fin 3
  | [], p => p
  | x :: xs, p => verifyRunPhase xs (verifyStepPhase x p)

/-- `verifyRunPhase` splits over list concatenation. -/
theorem verifyRunPhase_append (xs ys : List CounterStack) (p : Fin 3) :
    verifyRunPhase (xs ++ ys) p = verifyRunPhase ys (verifyRunPhase xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [verifyRunPhase, ih]

/-- Increment-mismatch predicate checked after popping `n` intermediate symbols. -/
def isIncMismatch (bit : Bool) (phase : Fin 3) (x : CounterStack) : Prop :=
  (phase = 1 ∧ ((bit = true ∧ x = .s1) ∨ (bit = false ∧ x = .s0))) ∨
  (phase = 2 ∧ ((bit = true ∧ x = .s0) ∨ (bit = false ∧ x = .s1)))

instance instDecidableIsIncMismatch (bit : Bool) (phase : Fin 3) (x : CounterStack) :
    Decidable (isIncMismatch bit phase x) := by
  unfold isIncMismatch; infer_instance

/-- Stack `s` witnesses a binary increment error right at its top symbol. -/
def StackBadAt (n : ℕ) (s : List CounterStack) : Prop :=
  ∃ (b : Bool) (mid : List CounterStack) (x : CounterStack) (rest : List CounterStack),
    s = (if b then .s1 else .s0) :: mid ++ x :: rest ∧
    mid.length = n ∧
    isIncMismatch b (verifyRunPhase mid 0) x

/-- Pure bit-stack invariant for `verifyRunPhase` across `b_cur ++ [.sd] ++ b_prev`. -/
theorem verifyRunPhase_bits_dol_bits {xs ys : List CounterStack}
    (hxs : ∀ s ∈ xs, s = .s0 ∨ s = .s1) (hys : ∀ s ∈ ys, s = .s0 ∨ s = .s1) :
    verifyRunPhase (xs ++ .sd :: ys) 0 = if CounterStack.s0 ∈ ys then 2 else 1 := by
  have h0 : ∀ zs : List CounterStack, (∀ s ∈ zs, s = .s0 ∨ s = .s1) → verifyRunPhase zs 0 = 0 := by
    intro zs; induction zs with
    | nil => intro _; rfl
    | cons z zs ih =>
        intro h; have hz : z ≠ .sd := by rcases h z List.mem_cons_self with rfl | rfl <;> decide
        simp [verifyRunPhase, verifyStepPhase, hz, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
  have h2 : ∀ zs : List CounterStack, verifyRunPhase zs 2 = 2 := by
    intro zs; induction zs with
    | nil => rfl
    | cons z zs ih => simp [verifyRunPhase, verifyStepPhase, ih]
  have h1 : ∀ zs : List CounterStack, (∀ s ∈ zs, s = .s0 ∨ s = .s1) →
      verifyRunPhase zs 1 = if CounterStack.s0 ∈ zs then 2 else 1 := by
    intro zs; induction zs with
    | nil => intro _; rfl
    | cons z zs ih =>
        intro h; rcases h z List.mem_cons_self with rfl | rfl
        · simp [verifyRunPhase, verifyStepPhase, h2]
        · have hne : (CounterStack.s1 = CounterStack.s0) = False := by decide
          simp [verifyRunPhase, verifyStepPhase, hne, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
  rw [verifyRunPhase_append, h0 xs hxs]; simp only [verifyRunPhase, verifyStepPhase, ↓reduceIte]; exact h1 ys hys

/-- Exact stack-witness equivalence for `InLc n`: the reversed stack `w.reverse.map symToStack`
contains a suffix satisfying `StackBadAt n` iff `w ≠ counterWord n`. -/
theorem inLc_stack_bad_iff {n : ℕ} (hn : 1 ≤ n) {w : List CounterSym} (hw : InLc n w) :
    (∃ pref suf, w.reverse.map symToStack = pref ++ suf ∧ StackBadAt n suf) ↔
      w ≠ counterWord n := by
  rcases hw with ⟨ds, hds1, hseg, hhead, hlast, rfl⟩
  -- Express `w.reverse.map symToStack` segment-by-segment!
  have hflat_len : ((ds.map (CounterSym.dollar :: ·)).flatten).length = ds.length * (n + 1) := by
    clear hds1 hhead hlast; induction ds with
    | nil => simp
    | cons d ds ih =>
        have hd := hseg d List.mem_cons_self; have htl := ih (fun x hx => hseg x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          hd.1, htl, Nat.succ_mul]; omega
  -- Helper: element at index `idx` in `w` (`(ds.map (.dollar :: ·)).flatten`)
  have hget_w : ∀ (r : ℕ) (hr : r < ds.length) (k : ℕ) (hk : k < n + 1),
      ((ds.map (CounterSym.dollar :: ·)).flatten)[r * (n + 1) + k]'(by
        rw [hflat_len]
        have : (r + 1) * (n + 1) ≤ ds.length * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at this; omega) =
      (if hk0 : k = 0 then .dollar else (ds[r]'hr)[k - 1]'(by rw [(hseg _ (List.getElem_mem hr)).1]; omega)) := by
    intro r hr k hk
    have hsplit_ds : ds = ds.take r ++ [ds[r]'hr] ++ ds.drop (r + 1) := by
      have h1 := List.take_append_drop r ds; rw [List.drop_eq_getElem_cons hr] at h1; exact h1.symm.trans (by simp)
    have hlen_pre : (((ds.take r).map (CounterSym.dollar :: ·)).flatten).length = r * (n + 1) := by
      have haux : ∀ ts : List (List CounterSym), (∀ d ∈ ts, IsCounterSegment n d) →
          ((ts.map (CounterSym.dollar :: ·)).flatten).length = ts.length * (n + 1) := by
        intro ts; induction ts with
        | nil => intro _; simp
        | cons d ts ih =>
            intro hts; have hd := hts d List.mem_cons_self
            have htl := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
              hd.1, htl, Nat.succ_mul]; omega
      rw [haux (ds.take r) (fun d hd => hseg d (List.mem_of_mem_take hd)), List.length_take_of_le (le_of_lt hr)]
    have hlt_w : r * (n + 1) + k < ((ds.map (CounterSym.dollar :: ·)).flatten).length := by
      rw [hflat_len]
      have : (r + 1) * (n + 1) ≤ ds.length * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this; omega
    have hopt : ((ds.map (CounterSym.dollar :: ·)).flatten)[r * (n + 1) + k]? =
        some (if hk0 : k = 0 then .dollar
          else (ds[r]'hr)[k - 1]'(by rw [(hseg _ (List.getElem_mem hr)).1]; omega)) := by
      conv_lhs => rw [hsplit_ds]
      simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton, List.append_assoc]
      rw [List.getElem?_append_right (by rw [hlen_pre]; exact Nat.le_add_right _ _), hlen_pre, Nat.add_sub_cancel_left]
      have hlt_cur : k < (CounterSym.dollar :: ds[r]'hr).length := by simp [(hseg _ (List.getElem_mem hr)).1, hk]
      rw [List.getElem?_append_left hlt_cur, List.getElem?_eq_getElem hlt_cur]; by_cases hk0 : k = 0
      · subst hk0; simp
      · cases k with | zero => exact absurd rfl hk0 | succ k' => simp
    rw [List.getElem?_eq_getElem hlt_w] at hopt; exact Option.some.inj hopt
  -- Characterize `w = counterWord n` via `∀ r, r + 1 < ds.length → bitsVal ds[r+1] = bitsVal ds[r] + 1`!
  have heq_cw_iff : (ds.map (CounterSym.dollar :: ·)).flatten = counterWord n ↔
      ∀ (r : ℕ) (hr : r + 1 < ds.length),
        bitsVal (ds[r + 1]'hr) = bitsVal (ds[r]'(by omega)) + 1 := by
    constructor
    · intro hcw r hr
      have hlen_ds : ds.length = 2 ^ n := by
        have := congrArg List.length hcw; rw [hflat_len, counterWord_length] at this
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) this
      have hds_at : ∀ (idx : ℕ) (hidx : idx < ds.length), ds[idx]'hidx = bitsOf n idx := by
        intro idx hidx; apply List.ext_getElem (by rw [(hseg _ (List.getElem_mem hidx)).1, bitsOf_length])
        intro j hj1 hj2; have h1 := hget_w idx hidx (j + 1) (by rw [bitsOf_length] at hj2; omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h1
        rcases counterWord_split_at n idx (by omega) with ⟨p1, p2, hp1, hcw_sp⟩
        have hlt_idx : idx * (n + 1) + (j + 1) < ((ds.map (CounterSym.dollar :: ·)).flatten).length := by
          rw [hflat_len]
          have : (idx + 1) * (n + 1) ≤ ds.length * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hidx)
          rw [Nat.succ_mul] at this; rw [bitsOf_length] at hj2; omega
        have hopt : (counterWord n)[idx * (n + 1) + (j + 1)]? = some ((bitsOf n idx)[j]'hj2) := by
          rw [hcw_sp, List.append_assoc,
            List.getElem?_append_right (by omega),
            show idx * (n + 1) + (j + 1) - p1.length = j by omega,
            List.getElem?_append_left hj2, List.getElem?_eq_getElem hj2]
        rw [← hcw, List.getElem?_eq_getElem hlt_idx] at hopt; exact h1.symm.trans (Option.some.inj hopt)
      rw [hds_at (r + 1) hr, hds_at r (by omega), bitsVal_bitsOf, bitsVal_bitsOf,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · intro hall_inc
      have hval : ∀ (r : ℕ) (hr : r < ds.length), bitsVal (ds[r]'hr) = r := by
        intro r; induction r with
        | zero =>
            intro hr
            have h0 : ds[0]'hr = List.replicate n .b0 := by
              have h1 := List.head?_eq_getElem? (l := ds); rw [hhead, List.getElem?_eq_getElem hr] at h1
              exact Option.some.inj h1.symm
            rw [h0, ← bitsOf_zero, bitsVal_bitsOf]; simp
        | succ r ih => intro hr; rw [hall_inc r hr, ih (by omega)]
      have hds_le : ds.length ≤ 2 ^ n := by
        by_contra hgt
        have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow; have hlt1 : 2 ^ n - 1 < ds.length := by omega
        have hbits : ds[2 ^ n - 1]'hlt1 = List.replicate n .b1 := by
          have hb := bitsOf_bitsVal_eq (hseg _ (List.getElem_mem hlt1)).2
          rw [(hseg _ (List.getElem_mem hlt1)).1, hval _ hlt1, bitsOf_allOnes] at hb; exact hb.2.symm
        have := (hlast (2 ^ n - 1) hlt1).mp hbits; omega
      have hds_eq : ds.length = 2 ^ n := by
        have hlast_idx : ds.length - 1 < ds.length := by omega
        have hlast_eq : ds[ds.length - 1]'hlast_idx = List.replicate n .b1 :=
          (hlast (ds.length - 1) hlast_idx).mpr (by omega)
        have hv1 : bitsVal (ds[ds.length - 1]'hlast_idx) = 2 ^ n - 1 := by
          rw [hlast_eq, ← bitsOf_allOnes, bitsVal_bitsOf, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos n) (by decide))]
        have hv2 := hval (ds.length - 1) hlast_idx; have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      have hds_map : ds = (List.range (2 ^ n)).map (bitsOf n) := by
        apply List.ext_getElem (by simp [hds_eq])
        intro r hr1 hr2; rw [List.getElem_map, List.getElem_range]
        have hb := bitsOf_bitsVal_eq (hseg _ (List.getElem_mem hr1)).2
        rw [(hseg _ (List.getElem_mem hr1)).1, hval r hr1] at hb; exact hb.2.symm
      rw [hds_map]; simp [counterWord, List.map_map, Function.comp_def]
  -- Now relate `StackBadAt n` on a suffix of `w.reverse.map symToStack` to a bad increment in `ds`!
  let w := (ds.map (CounterSym.dollar :: ·)).flatten; let st := w.reverse.map symToStack
  have hst_len : st.length = w.length := by simp [st]
  have hst_at : ∀ (p : ℕ) (hp : p < w.length),
      st[p]'(by rw [hst_len]; exact hp) = symToStack (w[w.length - 1 - p]'(by omega)) := by
    intro p hp; simp [st, List.getElem_reverse]
  constructor
  · rintro ⟨pref, suf, hsp, b, mid, x, rest, hsuf, hmid_len, hmis⟩ heq_cw; have hall_inc := heq_cw_iff.mp heq_cw
    let p := pref.length
    have hlt_st : p + n + 1 < w.length := by
      have hlen_sp : st.length = (pref ++ suf).length := congrArg List.length hsp; rw [hst_len, hsuf] at hlen_sp
      simp only [List.length_append, List.length_cons, hmid_len] at hlen_sp; omega
    let idx := w.length - 1 - p; have hidx_ge : n + 1 ≤ idx := by omega
    have hidx_lt : idx < w.length := by omega
    let r := idx / (n + 1); let k := idx % (n + 1)
    have hdm : r * (n + 1) + k = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx (n + 1)
    have hk_lt : k < n + 1 := Nat.mod_lt idx (by omega)
    have hr_pos : 1 ≤ r := by
      have : 1 * (n + 1) ≤ idx := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hr_lt : r < ds.length := by rw [hflat_len] at hidx_lt; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hidx_lt
    have hstp : st[p]'(by rw [hst_len]; omega) = if b then .s1 else .s0 := by
      have h1 : st[p]? = (pref ++ suf)[p]? := congrArg (fun l => l[p]?) hsp
      rw [hsuf, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_eq_getElem (by rw [hst_len]; omega)] at h1
      simp only [List.cons_append, List.getElem?_cons_zero] at h1; exact Option.some.inj h1
    have hwk : w[idx]'hidx_lt = if hk0 : k = 0 then .dollar
        else (ds[r]'hr_lt)[k - 1]'(by rw [(hseg _ (List.getElem_mem hr_lt)).1]; omega) := by
      have h1 := hget_w r hr_lt k hk_lt; simpa [hdm] using h1
    have hk_ne0 : k ≠ 0 := by
      intro hk0; rw [hst_at p (by omega)] at hstp; have hw_dol : w[idx]'hidx_lt = .dollar := by simpa [hk0] using hwk
      rw [hw_dol, symToStack] at hstp; cases b <;> cases hstp
    let j := k - 1; have hj_lt : j < n := by omega
    have hrm1_lt : r - 1 < ds.length := by omega
    have hinc_r : bitsVal (ds[r]'hr_lt) = bitsVal (ds[r - 1]'hrm1_lt) + 1 := by
      have h := hall_inc (r - 1) (by omega); have heq_r : r - 1 + 1 = r := by omega
      simpa [heq_r] using h
    have hprev_ne1 : ds[r - 1]'hrm1_lt ≠ List.replicate n .b1 := by
      intro h1; have := (hlast (r - 1) hrm1_lt).mp h1; omega
    have hbit_law := (bitsVal_succ_iff (hseg _ (List.getElem_mem hrm1_lt))
      (hseg _ (List.getElem_mem hr_lt)) hprev_ne1).mp hinc_r j hj_lt
    let xs_sym := ((ds[r]'hr_lt).take j).reverse; let ys_sym := ((ds[r - 1]'hrm1_lt).drop (j + 1)).reverse
    have hmid_eq : mid = (xs_sym.map symToStack) ++ .sd :: (ys_sym.map symToStack) := by
      apply List.ext_getElem
      · simp [hmid_len, xs_sym, ys_sym, (hseg _ (List.getElem_mem hr_lt)).1,
          (hseg _ (List.getElem_mem hrm1_lt)).1]; omega
      · intro t ht1 ht2
        have hmid_t : mid[t]'ht1 = st[p + 1 + t]'(by rw [hst_len]; omega) := by
          have h1 : st[p + 1 + t]? = (pref ++ suf)[p + 1 + t]? := congrArg (fun l => l[p + 1 + t]?) hsp
          rw [hsuf, List.getElem?_append_right (by omega),
            show p + 1 + t - p = t + 1 by omega,
            List.getElem?_eq_getElem (by rw [hst_len]; omega)] at h1
          simp only [List.cons_append, List.getElem?_cons_succ] at h1
          rw [List.getElem?_append_left ht1, List.getElem?_eq_getElem ht1] at h1; exact (Option.some.inj h1).symm
        rw [hmid_t, hst_at (p + 1 + t) (by omega)]; by_cases ht_j : t < j
        · have hwt : w[w.length - 1 - (p + 1 + t)]'(by omega) =
              (ds[r]'hr_lt)[j - 1 - t]'(by rw [(hseg _ (List.getElem_mem hr_lt)).1]; omega) := by
            have h1 := hget_w r hr_lt (j - t) (by omega); have hne : j - t ≠ 0 := by omega
            simp only [hne, ↓reduceDIte] at h1
            have hidx_fin : r * (n + 1) + (j - t) = w.length - 1 - (p + 1 + t) := by omega
            have hopt : w[w.length - 1 - (p + 1 + t)]? =
                some ((ds[r]'hr_lt)[j - 1 - t]'(by rw [(hseg _ (List.getElem_mem hr_lt)).1]; omega)) := by
              rw [← hidx_fin, List.getElem?_eq_getElem (by omega)]
              exact congrArg some (by simpa [show j - t - 1 = j - 1 - t by omega] using h1)
            rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
          rw [hwt, List.getElem_append_left (by simp [xs_sym, (hseg _ (List.getElem_mem hr_lt)).1]; omega),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
          congr 2; simp [(hseg _ (List.getElem_mem hr_lt)).1]; omega
        · by_cases ht_eq : t = j
          · have hwt : w[w.length - 1 - (p + 1 + t)]'(by omega) = .dollar := by
              have h1 := hget_w r hr_lt 0 (by omega); simp only [↓reduceDIte] at h1
              have hidx_fin : r * (n + 1) + 0 = w.length - 1 - (p + 1 + t) := by omega
              have hopt : w[w.length - 1 - (p + 1 + t)]? = some .dollar := by
                rw [← hidx_fin, List.getElem?_eq_getElem (by omega)]; exact congrArg some h1
              rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
            rw [hwt, List.getElem_append_right (by simp [xs_sym, (hseg _ (List.getElem_mem hr_lt)).1]; omega)]
            simp [xs_sym, (hseg _ (List.getElem_mem hr_lt)).1, le_of_lt hj_lt, ht_eq, symToStack]
          · have hgt_j : j < t := by omega
            have hwt : w[w.length - 1 - (p + 1 + t)]'(by omega) =
                (ds[r - 1]'hrm1_lt)[n - 1 - (t - j - 1)]'(by
                  rw [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega) := by
              have h1 := hget_w (r - 1) hrm1_lt (n - (t - j - 1)) (by omega); have hne : n - (t - j - 1) ≠ 0 := by omega
              simp only [hne, ↓reduceDIte] at h1
              have hidx_fin : (r - 1) * (n + 1) + (n - (t - j - 1)) = w.length - 1 - (p + 1 + t) := by
                have : r * (n + 1) = (r - 1) * (n + 1) + (n + 1) := by
                  conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.succ_mul]
                omega
              have hopt : w[w.length - 1 - (p + 1 + t)]? =
                  some ((ds[r - 1]'hrm1_lt)[n - 1 - (t - j - 1)]'(by
                    rw [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega)) := by
                rw [← hidx_fin, List.getElem?_eq_getElem (by omega)]
                exact congrArg some (by simpa [show n - (t - j - 1) - 1 = n - 1 - (t - j - 1) by omega] using h1)
              rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
            have hxs_l : (xs_sym.map symToStack).length = j := by
              simp [xs_sym, (hseg _ (List.getElem_mem hr_lt)).1, le_of_lt hj_lt]
            have hrhs_opt : ((xs_sym.map symToStack) ++ .sd :: (ys_sym.map symToStack))[t]? =
                some (symToStack ((ds[r - 1]'hrm1_lt)[n - 1 - (t - j - 1)]'(by
                  rw [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega))) := by
              rw [List.getElem?_append_right (by omega), hxs_l]; conv_lhs => rw [show t - j = (t - j - 1) + 1 by omega]
              rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem (by
                  simp [ys_sym, (hseg _ (List.getElem_mem hrm1_lt)).1]; omega),
                Option.map_some, List.getElem_reverse, List.getElem_drop]
              congr 3; simp [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega
            rw [List.getElem?_eq_getElem ht2] at hrhs_opt; rw [hwt, Option.some.inj hrhs_opt]
    have hx_eq : x = symToStack ((ds[r - 1]'hrm1_lt)[j]'(by rw [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega)) := by
      have hx_st : x = st[p + 1 + n]'(by rw [hst_len]; omega) := by
        have h1 : st[p + 1 + n]? = (pref ++ suf)[p + 1 + n]? := congrArg (fun l => l[p + 1 + n]?) hsp
        rw [hsuf, List.getElem?_append_right (by omega),
          show p + 1 + n - p = n + 1 by omega,
          List.getElem?_eq_getElem (by rw [hst_len]; omega)] at h1
        simp only [List.cons_append, List.getElem?_cons_succ] at h1
        rw [List.getElem?_append_right (by omega), hmid_len, Nat.sub_self, List.getElem?_cons_zero] at h1
        exact (Option.some.inj h1).symm
      rw [hx_st, hst_at (p + 1 + n) (by omega)]
      have hidx_x : (r - 1) * (n + 1) + (j + 1) = w.length - 1 - (p + 1 + n) := by
        have : r * (n + 1) = (r - 1) * (n + 1) + (n + 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.succ_mul]
        omega
      have h1 := hget_w (r - 1) hrm1_lt (j + 1) (by omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h1
      have hopt : w[w.length - 1 - (p + 1 + n)]? =
          some ((ds[r - 1]'hrm1_lt)[j]'(by rw [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega)) := by
        rw [← hidx_x, List.getElem?_eq_getElem (by omega)]; exact congrArg some h1
      rw [List.getElem?_eq_getElem (by omega)] at hopt; exact congrArg symToStack (Option.some.inj hopt)
    -- Compute `verifyRunPhase mid 0` using `verifyRunPhase_bits_dol_bits`!
    have hxs_bits : ∀ s ∈ xs_sym.map symToStack, s = .s0 ∨ s = .s1 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨a, ha, rfl⟩
      rcases (hseg _ (List.getElem_mem hr_lt)).2 a (List.mem_of_mem_take (List.mem_reverse.mp ha)) with
        rfl | rfl <;> simp [symToStack]
    have hys_bits : ∀ s ∈ ys_sym.map symToStack, s = .s0 ∨ s = .s1 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨a, ha, rfl⟩
      rcases (hseg _ (List.getElem_mem hrm1_lt)).2 a (List.mem_of_mem_drop (List.mem_reverse.mp ha)) with
        rfl | rfl <;> simp [symToStack]
    have hphase := verifyRunPhase_bits_dol_bits hxs_bits hys_bits; rw [← hmid_eq] at hphase
    have hs0_iff : CounterStack.s0 ∈ ys_sym.map symToStack ↔ CounterSym.b0 ∈ (ds[r - 1]'hrm1_lt).drop (j + 1) := by
      constructor
      · intro h; rcases List.mem_map.mp h with ⟨a, ha, hsym⟩
        have ha_mem := List.mem_of_mem_drop (List.mem_reverse.mp ha)
        rcases (hseg _ (List.getElem_mem hrm1_lt)).2 a ha_mem with rfl | rfl
        · exact List.mem_reverse.mp ha
        · cases hsym
      · intro h; exact List.mem_map.mpr ⟨.b0, List.mem_reverse.mpr h, rfl⟩
    -- Derive contradiction between `hmis` and `hbit_law`!
    have hcur_eq : (if b then CounterStack.s1 else .s0) =
        symToStack ((ds[r]'hr_lt)[j]'(by rw [(hseg _ (List.getElem_mem hr_lt)).1]; omega)) := by
      rw [← hstp, hst_at p (by omega)]
      have h1 : w[idx]'hidx_lt = (ds[r]'hr_lt)[j]'(by rw [(hseg _ (List.getElem_mem hr_lt)).1]; omega) := by
        simpa [hk_ne0, j] using hwk
      exact congrArg symToStack h1
    have hj_cur : j < (ds[r]'hr_lt).length := by rw [(hseg _ (List.getElem_mem hr_lt)).1]; omega
    have hj_prev : j < (ds[r - 1]'hrm1_lt).length := by rw [(hseg _ (List.getElem_mem hrm1_lt)).1]; omega
    have hb_cur := (hseg _ (List.getElem_mem hr_lt)).2 _ (List.getElem_mem hj_cur)
    have hb_prev := (hseg _ (List.getElem_mem hrm1_lt)).2 _ (List.getElem_mem hj_prev); rw [hphase] at hmis
    by_cases h0 : CounterSym.b0 ∈ (ds[r - 1]'hrm1_lt).drop (j + 1)
    · simp only [h0, ↓reduceIte] at hbit_law; simp only [hs0_iff.mpr h0, ↓reduceIte, isIncMismatch] at hmis
      rcases hmis with ⟨h12, _⟩ | ⟨_, hflip⟩
      · cases h12
      · rw [hx_eq, ← hbit_law] at hflip; rcases hb_cur with hc0 | hc1
        · rw [hc0, symToStack] at hcur_eq hflip; cases b <;> simp at hcur_eq hflip
        · rw [hc1, symToStack] at hcur_eq hflip; cases b <;> simp at hcur_eq hflip
    · simp only [h0, ↓reduceIte] at hbit_law; simp only [hs0_iff.not.mpr h0, ↓reduceIte, isIncMismatch] at hmis
      rcases hmis with ⟨_, hsame⟩ | ⟨h12, _⟩
      · rw [hx_eq] at hsame; rcases hb_cur with hc0 | hc1 <;> rcases hb_prev with hp0 | hp1
        · exact hbit_law (hc0.trans hp0.symm)
        · rw [hc0] at hcur_eq; rw [hp1] at hsame; simp only [symToStack] at hcur_eq hsame
          cases b <;> simp at hcur_eq hsame
        · rw [hc1] at hcur_eq; rw [hp0] at hsame; simp only [symToStack] at hcur_eq hsame
          cases b <;> simp at hcur_eq hsame
        · exact hbit_law (hc1.trans hp1.symm)
      · cases h12
  · -- Converse: `w ≠ counterWord n` implies some adjacent pair fails `bitsVal_succ_iff`, yielding `StackBadAt n`!
    intro hne_cw
    have hex_bad : ∃ (r : ℕ) (hr : r + 1 < ds.length), bitsVal (ds[r + 1]'hr) ≠ bitsVal (ds[r]'(by omega)) + 1 := by
      by_contra hall; push Not at hall; exact hne_cw (heq_cw_iff.mpr hall)
    rcases hex_bad with ⟨r, hr, hbad_inc⟩; have hr0 : r < ds.length := by omega
    have hprev_ne1 : ds[r]'hr0 ≠ List.replicate n .b1 := by intro h1; have := (hlast r hr0).mp h1; omega
    have hex_j : ∃ (j : ℕ) (hj : j < n),
        ¬ (if CounterSym.b0 ∈ (ds[r]'hr0).drop (j + 1) then
            (ds[r + 1]'hr)[j]'(by rw [(hseg _ (List.getElem_mem hr)).1]; exact hj) =
              (ds[r]'hr0)[j]'(by rw [(hseg _ (List.getElem_mem hr0)).1]; exact hj)
          else
            (ds[r + 1]'hr)[j]'(by rw [(hseg _ (List.getElem_mem hr)).1]; exact hj) ≠
              (ds[r]'hr0)[j]'(by rw [(hseg _ (List.getElem_mem hr0)).1]; exact hj)) := by
      by_contra hall; push Not at hall
      exact hbad_inc ((bitsVal_succ_iff (hseg _ (List.getElem_mem hr0))
        (hseg _ (List.getElem_mem hr)) hprev_ne1).mpr hall)
    rcases hex_j with ⟨j, hj, hbad_j⟩; let idx := (r + 1) * (n + 1) + (j + 1)
    have hidx_lt : idx < w.length := by
      rw [hflat_len]
      have : (r + 1 + 1) * (n + 1) ≤ ds.length * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this; omega
    let p := w.length - 1 - idx
    have hp_lt : p + n + 1 < w.length := by
      have : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.succ_mul r (n + 1); omega
    refine ⟨st.take p, st.drop p, (List.take_append_drop p st).symm, ?_⟩
    let curSym := (ds[r + 1]'hr)[j]'(by rw [(hseg _ (List.getElem_mem hr)).1]; exact hj)
    let prevSym := (ds[r]'hr0)[j]'(by rw [(hseg _ (List.getElem_mem hr0)).1]; exact hj)
    let b : Bool := decide (curSym = .b1); let mid := (st.drop (p + 1)).take n; let rest := st.drop (p + n + 2)
    have hst_drop : st.drop p = (if b then .s1 else .s0) :: mid ++ symToStack prevSym :: rest := by
      have h1 : st.drop p = st[p]'(by rw [hst_len]; omega) :: st.drop (p + 1) :=
        List.drop_eq_getElem_cons (by rw [hst_len]; omega)
      have h2 : st.drop (p + 1) = mid ++ st.drop (p + 1 + n) := by
        rw [← List.take_append_drop n (st.drop (p + 1)), List.drop_drop]
      have h3 : st.drop (p + 1 + n) = st[p + 1 + n]'(by rw [hst_len]; omega) :: rest := by
        simpa [rest, show p + 1 + n + 1 = p + n + 2 by omega] using
          List.drop_eq_getElem_cons (l := st) (i := p + 1 + n) (by rw [hst_len]; omega)
      have hstp : st[p]'(by rw [hst_len]; omega) = if b then .s1 else .s0 := by
        rw [hst_at p (by omega)]
        have hw_cur : w[w.length - 1 - p]'(by omega) = curSym := by
          have h := hget_w (r + 1) hr (j + 1) (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h
          have he : (r + 1) * (n + 1) + (j + 1) = w.length - 1 - p := by omega
          have hopt : w[w.length - 1 - p]? = some curSym := by
            rw [← he, List.getElem?_eq_getElem (by omega)]; exact congrArg some h
          rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
        rw [hw_cur]
        rcases (hseg _ (List.getElem_mem hr)).2 curSym (List.getElem_mem _) with h | h <;>
          simp [b, h, symToStack]
      have hstx : st[p + 1 + n]'(by rw [hst_len]; omega) = symToStack prevSym := by
        rw [hst_at (p + 1 + n) (by omega)]
        have hw_prev : w[w.length - 1 - (p + 1 + n)]'(by omega) = prevSym := by
          have h := hget_w r hr0 (j + 1) (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h
          have he : r * (n + 1) + (j + 1) = w.length - 1 - (p + 1 + n) := by
            have : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.succ_mul r (n + 1); omega
          have hopt : w[w.length - 1 - (p + 1 + n)]? = some prevSym := by
            rw [← he, List.getElem?_eq_getElem (by omega)]; exact congrArg some h
          rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
        rw [hw_prev]
      rw [h1, h2, h3, hstp, hstx]; simp
    have hmid_len : mid.length = n := by simp [mid, hst_len]; omega
    let xs_sym := ((ds[r + 1]'hr).take j).reverse; let ys_sym := ((ds[r]'hr0).drop (j + 1)).reverse
    have hmid_eq : mid = (xs_sym.map symToStack) ++ .sd :: (ys_sym.map symToStack) := by
      apply List.ext_getElem
      · simp [hmid_len, xs_sym, ys_sym, (hseg _ (List.getElem_mem hr)).1,
          (hseg _ (List.getElem_mem hr0)).1]; omega
      · intro t ht1 ht2
        have hmid_t : mid[t]'ht1 = st[p + 1 + t]'(by rw [hst_len]; omega) := by
          simp [mid, List.getElem_take, List.getElem_drop]
        rw [hmid_t, hst_at (p + 1 + t) (by omega)]; by_cases ht_j : t < j
        · have hwt : w[w.length - 1 - (p + 1 + t)]'(by omega) =
              (ds[r + 1]'hr)[j - 1 - t]'(by rw [(hseg _ (List.getElem_mem hr)).1]; omega) := by
            have h1 := hget_w (r + 1) hr (j - t) (by omega); have hne : j - t ≠ 0 := by omega
            simp only [hne, ↓reduceDIte] at h1
            have he : (r + 1) * (n + 1) + (j - t) = w.length - 1 - (p + 1 + t) := by omega
            have hopt : w[w.length - 1 - (p + 1 + t)]? =
                some ((ds[r + 1]'hr)[j - 1 - t]'(by rw [(hseg _ (List.getElem_mem hr)).1]; omega)) := by
              rw [← he, List.getElem?_eq_getElem (by omega)]
              exact congrArg some (by simpa [show j - t - 1 = j - 1 - t by omega] using h1)
            rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
          rw [hwt, List.getElem_append_left (by simp [xs_sym, (hseg _ (List.getElem_mem hr)).1]; omega),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
          congr 2; simp [(hseg _ (List.getElem_mem hr)).1]; omega
        · by_cases ht_eq : t = j
          · have hwt : w[w.length - 1 - (p + 1 + t)]'(by omega) = .dollar := by
              have h1 := hget_w (r + 1) hr 0 (by omega); simp only [↓reduceDIte] at h1
              have he : (r + 1) * (n + 1) + 0 = w.length - 1 - (p + 1 + t) := by omega
              have hopt : w[w.length - 1 - (p + 1 + t)]? = some .dollar := by
                rw [← he, List.getElem?_eq_getElem (by omega)]; exact congrArg some h1
              rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
            rw [hwt, List.getElem_append_right (by simp [xs_sym, (hseg _ (List.getElem_mem hr)).1]; omega)]
            simp [xs_sym, (hseg _ (List.getElem_mem hr)).1, le_of_lt hj, ht_eq, symToStack]
          · have hgt_j : j < t := by omega
            have hwt : w[w.length - 1 - (p + 1 + t)]'(by omega) =
                (ds[r]'hr0)[n - 1 - (t - j - 1)]'(by rw [(hseg _ (List.getElem_mem hr0)).1]; omega) := by
              have h1 := hget_w r hr0 (n - (t - j - 1)) (by omega); have hne : n - (t - j - 1) ≠ 0 := by omega
              simp only [hne, ↓reduceDIte] at h1
              have he : r * (n + 1) + (n - (t - j - 1)) = w.length - 1 - (p + 1 + t) := by
                have : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.succ_mul r (n + 1); omega
              have hopt : w[w.length - 1 - (p + 1 + t)]? =
                  some ((ds[r]'hr0)[n - 1 - (t - j - 1)]'(by rw [(hseg _ (List.getElem_mem hr0)).1]; omega)) := by
                rw [← he, List.getElem?_eq_getElem (by omega)]
                exact congrArg some (by simpa [show n - (t - j - 1) - 1 = n - 1 - (t - j - 1) by omega] using h1)
              rw [List.getElem?_eq_getElem (by omega)] at hopt; exact Option.some.inj hopt
            have hxs_l : (xs_sym.map symToStack).length = j := by
              simp [xs_sym, (hseg _ (List.getElem_mem hr)).1, le_of_lt hj]
            have hrhs_opt : ((xs_sym.map symToStack) ++ .sd :: (ys_sym.map symToStack))[t]? =
                some (symToStack ((ds[r]'hr0)[n - 1 - (t - j - 1)]'(by
                  rw [(hseg _ (List.getElem_mem hr0)).1]; omega))) := by
              rw [List.getElem?_append_right (by omega), hxs_l]; conv_lhs => rw [show t - j = (t - j - 1) + 1 by omega]
              rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem (by
                  simp [ys_sym, (hseg _ (List.getElem_mem hr0)).1]; omega),
                Option.map_some, List.getElem_reverse, List.getElem_drop]
              congr 3; simp [(hseg _ (List.getElem_mem hr0)).1]; omega
            rw [List.getElem?_eq_getElem ht2] at hrhs_opt; rw [hwt, Option.some.inj hrhs_opt]
    have hxs_bits : ∀ s ∈ xs_sym.map symToStack, s = .s0 ∨ s = .s1 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨a, ha, rfl⟩
      rcases (hseg _ (List.getElem_mem hr)).2 a (List.mem_of_mem_take (List.mem_reverse.mp ha)) with
        rfl | rfl <;> simp [symToStack]
    have hys_bits : ∀ s ∈ ys_sym.map symToStack, s = .s0 ∨ s = .s1 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨a, ha, rfl⟩
      rcases (hseg _ (List.getElem_mem hr0)).2 a (List.mem_of_mem_drop (List.mem_reverse.mp ha)) with
        rfl | rfl <;> simp [symToStack]
    have hphase := verifyRunPhase_bits_dol_bits hxs_bits hys_bits; rw [← hmid_eq] at hphase
    have hs0_iff : CounterStack.s0 ∈ ys_sym.map symToStack ↔ CounterSym.b0 ∈ (ds[r]'hr0).drop (j + 1) := by
      constructor
      · intro h; rcases List.mem_map.mp h with ⟨a, ha, hsym⟩
        rcases (hseg _ (List.getElem_mem hr0)).2 a (List.mem_of_mem_drop (List.mem_reverse.mp ha)) with rfl | rfl
        · exact List.mem_reverse.mp ha
        · cases hsym
      · intro h; exact List.mem_map.mpr ⟨.b0, List.mem_reverse.mpr h, rfl⟩
    refine ⟨b, mid, symToStack prevSym, rest, hst_drop, hmid_len, ?_⟩
    rw [hphase]; unfold isIncMismatch; have hcb := (hseg _ (List.getElem_mem hr)).2 curSym (List.getElem_mem _)
    have hpb := (hseg _ (List.getElem_mem hr0)).2 prevSym (List.getElem_mem _)
    by_cases h0 : CounterSym.b0 ∈ (ds[r]'hr0).drop (j + 1)
    · simp only [h0, ↓reduceIte] at hbad_j; simp only [hs0_iff.mpr h0, ↓reduceIte]; right; refine ⟨trivial, ?_⟩
      rcases hcb with hc0 | hc1 <;> rcases hpb with hp0 | hp1
      · exact absurd (hc0.trans hp0.symm) hbad_j
      · right; exact ⟨by simp [b, hc0], by simp [hp1, symToStack]⟩
      · left; exact ⟨by simp [b, hc1], by simp [hp0, symToStack]⟩
      · exact absurd (hc1.trans hp1.symm) hbad_j
    · simp only [h0, ↓reduceIte] at hbad_j; simp only [hs0_iff.not.mpr h0, ↓reduceIte]; left; refine ⟨trivial, ?_⟩
      rcases hcb with hc0 | hc1 <;> rcases hpb with hp0 | hp1
      · right; exact ⟨by simp [b, hc0], by simp [hp0, symToStack]⟩
      · exfalso; apply hbad_j; change curSym ≠ prevSym; rw [hc0, hp1]; decide
      · exfalso; apply hbad_j; change curSym ≠ prevSym; rw [hc1, hp0]; decide
      · left; exact ⟨by simp [b, hc1], by simp [hp1, symToStack]⟩

/-- Push-phase states shared between `pdaCn` (`Lemma 5.2`) and `pdaC'n` (`Lemma 6.2`),
of cardinality `3 * n + 2`. -/
inductive PushPhaseState (n : ℕ) where
  -- Expecting initial `$` of `$0^n`.
  | initDol : PushPhaseState n
  -- Expecting `k`-th `0` of initial `$0^n`.
  | initZero (k : Fin n) : PushPhaseState n
  -- Expecting `$` starting a subsequent `n`-bit segment.
  | segDol : PushPhaseState n
  -- Reading `k`-th bit of a segment where all bits seen so far are `1`.
  | segAllOne (k : Fin n) : PushPhaseState n
  -- Reading `k`-th bit of a segment where at least one `0` has been seen.
  | segHasZero (k : Fin n) : PushPhaseState n
deriving DecidableEq, Repr

/-- Equivalence establishing `Fintype.card (PushPhaseState n) = 3 * n + 2`. -/
def PushPhaseState.equiv (n : ℕ) :
    PushPhaseState n ≃ Unit ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .initDol => Sum.inl ()
    | .initZero k => Sum.inr (Sum.inl k)
    | .segDol => Sum.inr (Sum.inr (Sum.inl ()))
    | .segAllOne k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .segHasZero k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun
    | Sum.inl () => .initDol
    | Sum.inr (Sum.inl k) => .initZero k
    | Sum.inr (Sum.inr (Sum.inl ())) => .segDol
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .segAllOne k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .segHasZero k
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with ⟨⟩ | k | ⟨⟩ | k | k <;> rfl

/-- Finite-type instance for `PushPhaseState n`. -/
instance PushPhaseState.instFintype (n : ℕ) : Fintype (PushPhaseState n) :=
  Fintype.ofEquiv _ (PushPhaseState.equiv n).symm

/-- Cardinality of `PushPhaseState n` is `3 * n + 2`. -/
theorem card_pushPhaseState (n : ℕ) : Fintype.card (PushPhaseState n) = 3 * n + 2 := by
  rw [Fintype.card_congr (PushPhaseState.equiv n)]; simp [Fintype.card_sum]; omega

/-- Outcome of a single deterministic push-phase transition. -/
inductive PushRes (n : ℕ) where
  -- Remain in push phase at state `q`.
  | cont (q : PushPhaseState n) : PushRes n
  -- Completed an `InLc n` prefix; transition to the check loop.
  | enterCheck : PushRes n
  -- Input deviated from `Pref(L_c)`; jump directly to the accepting sink.
  | toAcc : PushRes n
deriving DecidableEq, Repr

/-- Deterministic push-phase transition function shared by `pdaCn` and `pdaC'n`. -/
def pushStep {n : ℕ} (hn : 1 ≤ n) : PushPhaseState n → CounterSym → PushRes n
  | .initDol, .dollar => .cont (.initZero ⟨0, hn⟩)
  | .initDol, _ => .toAcc
  | .initZero k, .b0 => if h : k.1 + 1 < n then .cont (.initZero ⟨k.1 + 1, h⟩) else .cont .segDol
  | .initZero _, _ => .toAcc
  | .segDol, .dollar => .cont (.segAllOne ⟨0, hn⟩)
  | .segDol, _ => .toAcc
  | .segAllOne k, .b1 => if h : k.1 + 1 < n then .cont (.segAllOne ⟨k.1 + 1, h⟩) else .enterCheck
  | .segAllOne k, .b0 => if h : k.1 + 1 < n then .cont (.segHasZero ⟨k.1 + 1, h⟩) else .cont .segDol
  | .segAllOne _, _ => .toAcc
  | .segHasZero k, .b0 => if h : k.1 + 1 < n then .cont (.segHasZero ⟨k.1 + 1, h⟩) else .cont .segDol
  | .segHasZero k, .b1 => if h : k.1 + 1 < n then .cont (.segHasZero ⟨k.1 + 1, h⟩) else .cont .segDol
  | .segHasZero _, _ => .toAcc

/-- Splits `w` at the unique point where `pushStep` transitions to `.enterCheck` (returning `none`
if `w` never enters check). -/
def splitLc {n : ℕ} (hn : 1 ≤ n) :
    PushPhaseState n → List CounterSym → Option (List CounterSym × List CounterSym)
  | _, [] => none
  | q, a :: w =>
      match pushStep hn q a with
      | .cont q' => (splitLc hn q' w).map fun p => (a :: p.1, p.2)
      | .enterCheck => some ([a], w)
      | .toAcc => none

/-- Exact characterization of `splitLc hn .initDol`: it returns `some (u, v)` iff `w = u ++ v`
and `InLc n u`. -/
theorem splitLc_initDol_iff {n : ℕ} (hn : 1 ≤ n) (w u v : List CounterSym) :
    splitLc hn .initDol w = some (u, v) ↔ w = u ++ v ∧ InLc n u := by
  have hsegHasZero : ∀ (rem : ℕ) (k : Fin n) (hrem : n - k.1 = rem) (w u v : List CounterSym),
      splitLc hn (.segHasZero k) w = some (u, v) ↔
        ∃ d w' u', d.length = rem ∧ (∀ s ∈ d, s = .b0 ∨ s = .b1) ∧
          w = d ++ w' ∧ u = d ++ u' ∧ splitLc hn .segDol w' = some (u', v) := by
    intro rem; induction rem with
    | zero => intro k hrem; omega
    | succ rem ih =>
        intro k hrem w u v; cases w with
        | nil =>
            simp only [splitLc, reduceCtorEq, false_iff]; rintro ⟨d, _, _, hdl, _, hw, _, _⟩
            have := congrArg List.length hw; simp [hdl] at this; omega
        | cons a w =>
            cases a with
            | dollar =>
                simp only [splitLc, pushStep, reduceCtorEq, false_iff]; rintro ⟨d, _, _, hdl, hdb, hw, _, _⟩
                cases d with
                | nil => simp at hdl
                | cons x _ =>
                    have hdx : x = .dollar := (List.cons.inj hw).1.symm
                    rcases hdb x List.mem_cons_self with h | h <;> rw [hdx] at h <;> cases h
            | hash =>
                simp only [splitLc, pushStep, reduceCtorEq, false_iff]; rintro ⟨d, _, _, hdl, hdb, hw, _, _⟩
                cases d with
                | nil => simp at hdl
                | cons x _ =>
                    have hdx : x = .hash := (List.cons.inj hw).1.symm
                    rcases hdb x List.mem_cons_self with h | h <;> rw [hdx] at h <;> cases h
            | b0 =>
                by_cases hlt : k.1 + 1 < n
                · simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    rcases (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) w u₁ v₁).mp hsp with
                      ⟨d, w', u', hdl, hdb, rfl, rfl, hdol⟩
                    exact ⟨.b0 :: d, w', u', by simp [hdl],
                      fun s hs => by rcases List.mem_cons.mp hs with rfl | hs'; exacts [Or.inl rfl, hdb s hs'],
                      rfl, rfl, hdol⟩
                  · rintro ⟨d, w', u', hdl, hdb, hw, hu, hdol⟩; cases d with
                    | nil => simp at hdl
                    | cons x ds =>
                        rcases List.cons.inj hw with ⟨rfl, rfl⟩
                        refine ⟨(ds ++ u', v), (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) _ _ _).mpr
                          ⟨ds, w', u', by simp at hdl; omega,
                            fun s hs => hdb s (List.mem_cons_of_mem _ hs), rfl, rfl, hdol⟩, ?_⟩
                        simp [hu]
                · have hrem0 : rem = 0 := by omega
                  subst hrem0; simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hdol, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    exact ⟨[.b0], w, u₁, rfl, fun s hs => by simp at hs; exact Or.inl hs, rfl, rfl, hdol⟩
                  · rintro ⟨d, w', u', hdl, _, hw, hu, hdol⟩; rcases d with _ | ⟨x, _ | _⟩ <;> simp at hdl
                    rcases List.cons.inj hw with ⟨rfl, rfl⟩; exact ⟨(u', v), hdol, by simp [hu]⟩
            | b1 =>
                by_cases hlt : k.1 + 1 < n
                · simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    rcases (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) w u₁ v₁).mp hsp with
                      ⟨d, w', u', hdl, hdb, rfl, rfl, hdol⟩
                    exact ⟨.b1 :: d, w', u', by simp [hdl],
                      fun s hs => by rcases List.mem_cons.mp hs with rfl | hs'; exacts [Or.inr rfl, hdb s hs'],
                      rfl, rfl, hdol⟩
                  · rintro ⟨d, w', u', hdl, hdb, hw, hu, hdol⟩; cases d with
                    | nil => simp at hdl
                    | cons x ds =>
                        rcases List.cons.inj hw with ⟨rfl, rfl⟩
                        refine ⟨(ds ++ u', v), (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) _ _ _).mpr
                          ⟨ds, w', u', by simp at hdl; omega,
                            fun s hs => hdb s (List.mem_cons_of_mem _ hs), rfl, rfl, hdol⟩, ?_⟩
                        simp [hu]
                · have hrem0 : rem = 0 := by omega
                  subst hrem0; simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hdol, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    exact ⟨[.b1], w, u₁, rfl, fun s hs => by simp at hs; exact Or.inr hs, rfl, rfl, hdol⟩
                  · rintro ⟨d, w', u', hdl, _, hw, hu, hdol⟩; rcases d with _ | ⟨x, _ | _⟩ <;> simp at hdl
                    rcases List.cons.inj hw with ⟨rfl, rfl⟩; exact ⟨(u', v), hdol, by simp [hu]⟩
  have hsegAllOne : ∀ (rem : ℕ) (k : Fin n) (hrem : n - k.1 = rem) (w u v : List CounterSym),
      splitLc hn (.segAllOne k) w = some (u, v) ↔
        (w = List.replicate rem .b1 ++ v ∧ u = List.replicate rem .b1) ∨
        (∃ d w' u', d.length = rem ∧ (∀ s ∈ d, s = .b0 ∨ s = .b1) ∧
          d ≠ List.replicate rem .b1 ∧ w = d ++ w' ∧ u = d ++ u' ∧
          splitLc hn .segDol w' = some (u', v)) := by
    intro rem; induction rem with
    | zero => intro k hrem; omega
    | succ rem ih =>
        intro k hrem w u v; cases w with
        | nil =>
            simp only [splitLc, reduceCtorEq, false_iff, not_or]
            refine ⟨fun ⟨hw, _⟩ => by simp [List.replicate_succ] at hw, ?_⟩
            rintro ⟨d, _, _, hdl, _, _, hw, _, _⟩; have := congrArg List.length hw; simp [hdl] at this; omega
        | cons a w =>
            cases a with
            | dollar =>
                simp only [splitLc, pushStep, reduceCtorEq, false_iff, not_or]
                refine ⟨fun ⟨hw, _⟩ => by simp [List.replicate_succ] at hw, ?_⟩
                rintro ⟨d, _, _, hdl, hdb, _, hw, _, _⟩
                cases d with | nil => simp at hdl | cons x _ =>
                  have hx := (List.cons.inj hw).1.symm
                  rcases hdb x List.mem_cons_self with h | h <;> rw [hx] at h <;> cases h
            | hash =>
                simp only [splitLc, pushStep, reduceCtorEq, false_iff, not_or]
                refine ⟨fun ⟨hw, _⟩ => by simp [List.replicate_succ] at hw, ?_⟩
                rintro ⟨d, _, _, hdl, hdb, _, hw, _, _⟩
                cases d with | nil => simp at hdl | cons x _ =>
                  have hx := (List.cons.inj hw).1.symm
                  rcases hdb x List.mem_cons_self with h | h <;> rw [hx] at h <;> cases h
            | b0 =>
                by_cases hlt : k.1 + 1 < n
                · simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    rcases (hsegHasZero rem ⟨k.1 + 1, hlt⟩ (by dsimp; omega) w u₁ v₁).mp hsp with
                      ⟨d, w', u', hdl, hdb, rfl, rfl, hdol⟩
                    right
                    exact ⟨.b0 :: d, w', u', by simp [hdl],
                      fun s hs => by rcases List.mem_cons.mp hs with rfl | hs'; exacts [Or.inl rfl, hdb s hs'],
                      by simp [List.replicate_succ], rfl, rfl, hdol⟩
                  · rintro (⟨hw, _⟩ | ⟨d, w', u', hdl, hdb, _, hw, hu, hdol⟩)
                    · simp [List.replicate_succ] at hw
                    · cases d with | nil => simp at hdl | cons x ds =>
                        rcases List.cons.inj hw with ⟨rfl, rfl⟩
                        refine ⟨(ds ++ u', v), (hsegHasZero rem ⟨k.1 + 1, hlt⟩ (by dsimp; omega) _ _ _).mpr
                          ⟨ds, w', u', by simp at hdl; omega,
                            fun s hs => hdb s (List.mem_cons_of_mem _ hs), rfl, rfl, hdol⟩, ?_⟩
                        simp [hu]
                · have hrem0 : rem = 0 := by omega
                  subst hrem0; simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hdol, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; right
                    exact ⟨[.b0], w, u₁, rfl, fun s hs => by simp at hs; exact Or.inl hs, by decide, rfl, rfl, hdol⟩
                  · rintro (⟨hw, _⟩ | ⟨d, w', u', hdl, _, _, hw, hu, hdol⟩)
                    · simp [List.replicate_succ] at hw
                    · rcases d with _ | ⟨x, _ | _⟩ <;> simp at hdl
                      rcases List.cons.inj hw with ⟨rfl, rfl⟩; exact ⟨(u', v), hdol, by simp [hu]⟩
            | b1 =>
                by_cases hlt : k.1 + 1 < n
                · simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    rcases (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) w u₁ v₁).mp hsp with
                      ⟨rfl, rfl⟩ | ⟨d, w', u', hdl, hdb, hne, rfl, rfl, hdol⟩
                    · left; exact ⟨by simp [List.replicate_succ], by simp [List.replicate_succ]⟩
                    · right
                      exact ⟨.b1 :: d, w', u', by simp [hdl],
                        fun s hs => by rcases List.mem_cons.mp hs with rfl | hs'; exacts [Or.inr rfl, hdb s hs'],
                        by intro h; apply hne; simp [List.replicate_succ] at h; exact h, rfl, rfl, hdol⟩
                  · rintro (⟨hw, hu⟩ | ⟨d, w', u', hdl, hdb, hne, hw, hu, hdol⟩)
                    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw hu
                      exact ⟨(List.replicate rem .b1, v),
                        (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) _ _ _).mpr (Or.inl ⟨hw, rfl⟩),
                        by simp [hu]⟩
                    · cases d with | nil => simp at hdl | cons x ds =>
                        rcases List.cons.inj hw with ⟨rfl, rfl⟩
                        have hne' : ds ≠ List.replicate rem .b1 := by intro h; apply hne; simp [List.replicate_succ, h]
                        refine ⟨(ds ++ u', v), (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) _ _ _).mpr
                          (Or.inr ⟨ds, w', u', by simp at hdl; omega,
                            fun s hs => hdb s (List.mem_cons_of_mem _ hs), hne', rfl, rfl, hdol⟩), ?_⟩
                        simp [hu]
                · have hrem0 : rem = 0 := by omega
                  subst hrem0; simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩
                  · rintro (⟨hw, hu⟩ | ⟨d, _, _, hdl, _, hne, hw, _, _⟩)
                    · simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
                        List.nil_append, List.cons.injEq, true_and] at hw hu
                      exact ⟨hu.symm, hw⟩
                    · rcases d with _ | ⟨x, _ | _⟩ <;> simp at hdl
                      rcases List.cons.inj hw with ⟨rfl, _⟩; exact absurd rfl hne
  have hsegDol : ∀ (len : ℕ) (w u v : List CounterSym), w.length ≤ len →
      (splitLc hn .segDol w = some (u, v) ↔
        w = u ++ v ∧ ∃ ds : List (List CounterSym), 1 ≤ ds.length ∧
          (∀ d ∈ ds, IsCounterSegment n d) ∧
          (∀ (k : ℕ) (hk : k < ds.length), ds[k]'hk = List.replicate n .b1 ↔ k + 1 = ds.length) ∧
          u = (ds.map (CounterSym.dollar :: ·)).flatten) := by
    intro len; induction len with
    | zero =>
        intro w u v hle; have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw; simp only [splitLc, reduceCtorEq, false_iff]; rintro ⟨heq, ds, hds1, _, _, rfl⟩
        cases ds with | nil => simp at hds1 | cons d _ => simp at heq
    | succ len ih =>
        intro w u v hle; cases w with
        | nil =>
            simp only [splitLc, reduceCtorEq, false_iff]; rintro ⟨heq, ds, hds1, _, _, rfl⟩
            cases ds with | nil => simp at hds1 | cons d _ => simp at heq
        | cons a w =>
            cases a with
            | b0 | b1 | hash =>
                simp only [splitLc, pushStep, reduceCtorEq, false_iff]; rintro ⟨heq, ds, hds1, _, _, rfl⟩
                cases ds with | nil => simp at hds1 | cons d _ => simp at heq
            | dollar =>
                simp only [splitLc, pushStep, Option.map_eq_some_iff]; constructor
                · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  rcases (hsegAllOne n ⟨0, hn⟩ (by simp) w u₁ v₁).mp hsp with
                    ⟨rfl, rfl⟩ | ⟨d, w', u', hdl, hdb, hne, rfl, rfl, hdol⟩
                  · refine ⟨rfl, [List.replicate n .b1], by simp,
                      fun d hd => by
                        simp at hd; subst hd; exact ⟨by simp, fun s hs => by simp at hs; exact Or.inr hs.2⟩,
                      fun k hk => by have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0; simp, by simp⟩
                  · have hle' : w'.length ≤ len := by simp at hle; omega
                    rcases (ih w' u' v₁ hle').mp hdol with ⟨rfl, ds, hds1, hseg, hlast, rfl⟩
                    refine ⟨by simp [List.append_assoc], d :: ds, by simp,
                      fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exacts [⟨hdl, hdb⟩, hseg x hx'],
                      fun k hk => ?_, by simp⟩
                    cases k with
                    | zero => simp only [List.getElem_cons_zero, List.length_cons, hne, false_iff]; omega
                    | succ k' =>
                        simp only [List.getElem_cons_succ, List.length_cons]
                        have h1 := hlast k' (by simp only [List.length_cons] at hk; omega)
                        exact ⟨fun h => by have := h1.mp h; omega, fun h => h1.mpr (by omega)⟩
                · rintro ⟨hw, ds, hds1, hseg, hlast, rfl⟩; cases ds with
                  | nil => simp at hds1
                  | cons d ds =>
                      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq, true_and] at hw
                      cases ds with
                      | nil =>
                          have hd1 : d = List.replicate n .b1 := (hlast 0 (by simp)).mpr rfl; subst hd1
                          refine ⟨(List.replicate n .b1, v), (hsegAllOne n ⟨0, hn⟩ (by simp) w _ v).mpr
                            (Or.inl ⟨by simpa using hw, rfl⟩), by simp⟩
                      | cons d2 ds' =>
                          have hd_ne : d ≠ List.replicate n .b1 := by
                            intro h; have := (hlast 0 (by simp)).mp h; simp at this
                          have hd_seg := hseg d List.mem_cons_self
                          let w' := ((d2 :: ds').map (CounterSym.dollar :: ·)).flatten ++ v
                          have hle' : w'.length ≤ len := by
                            have h1 := congrArg List.length hw
                            simp only [List.length_append, List.length_cons, hd_seg.1] at hle h1
                            have : w'.length = ((d2 :: ds').map (CounterSym.dollar :: ·)).flatten.length + v.length :=
                              List.length_append
                            omega
                          have hdol : splitLc hn .segDol w' =
                              some (((d2 :: ds').map (CounterSym.dollar :: ·)).flatten, v) :=
                            (ih w' _ v hle').mpr ⟨rfl, d2 :: ds', by simp,
                              fun x hx => hseg x (List.mem_cons_of_mem _ hx),
                              fun k hk => by
                                have h1 := hlast (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
                                simp only [List.getElem_cons_succ, List.length_cons] at h1 ⊢
                                exact ⟨fun h => by have := h1.mp h; omega, fun h => h1.mpr (by omega)⟩, rfl⟩
                          refine ⟨(d ++ ((d2 :: ds').map (CounterSym.dollar :: ·)).flatten, v),
                            (hsegAllOne n ⟨0, hn⟩ (by simp) w _ v).mpr
                              (Or.inr ⟨d, w', _, hd_seg.1, hd_seg.2, hd_ne,
                                by simpa [w', List.append_assoc] using hw, rfl, hdol⟩),
                            by simp⟩
  have hinitZero : ∀ (rem : ℕ) (k : Fin n) (hrem : n - k.1 = rem) (w u v : List CounterSym),
      splitLc hn (.initZero k) w = some (u, v) ↔
        ∃ w' u', w = List.replicate rem .b0 ++ w' ∧ u = List.replicate rem .b0 ++ u' ∧
          splitLc hn .segDol w' = some (u', v) := by
    intro rem; induction rem with
    | zero => intro k hrem; omega
    | succ rem ih =>
        intro k hrem w u v; cases w with
        | nil => simp only [splitLc, reduceCtorEq, false_iff]; rintro ⟨_, _, hw, _, _⟩; simp [List.replicate_succ] at hw
        | cons a w =>
            cases a with
            | b1 | dollar | hash =>
                simp only [splitLc, pushStep, reduceCtorEq, false_iff]
                rintro ⟨_, _, hw, _, _⟩; simp [List.replicate_succ] at hw
            | b0 =>
                by_cases hlt : k.1 + 1 < n
                · simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    rcases (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) w u₁ v₁).mp hsp with ⟨w', u', rfl, rfl, hdol⟩
                    exact ⟨w', u', by simp [List.replicate_succ], by simp [List.replicate_succ], hdol⟩
                  · rintro ⟨w', u', hw, hu, hdol⟩
                    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw hu
                    exact ⟨(List.replicate rem .b0 ++ u', v),
                      (ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega) _ _ _).mpr ⟨w', u', hw, rfl, hdol⟩, by simp [hu]⟩
                · have hrem0 : rem = 0 := by omega
                  subst hrem0; simp only [splitLc, pushStep, hlt, ↓reduceDIte, Option.map_eq_some_iff]; constructor
                  · rintro ⟨⟨u₁, v₁⟩, hdol, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨w, u₁, rfl, rfl, hdol⟩
                  · rintro ⟨w', u', hw, hu, hdol⟩
                    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
                      List.nil_append, List.cons.injEq, true_and] at hw hu
                    exact ⟨(u', v), hw ▸ hdol, by simp [hu]⟩
  have h0_ne_1 : List.replicate n CounterSym.b0 ≠ List.replicate n CounterSym.b1 := by
    intro h; have h0 := congrArg (fun l => l[0]?) h
    cases n with | zero => omega | succ m => simp [List.replicate_succ] at h0
  cases w with
  | nil =>
      simp only [splitLc, reduceCtorEq, false_iff]; rintro ⟨heq, ds, hds1, _, _, _, rfl⟩
      cases ds with | nil => simp at hds1 | cons _ _ => simp at heq
  | cons a w =>
      cases a with
      | b0 | b1 | hash =>
          simp only [splitLc, pushStep, reduceCtorEq, false_iff]; rintro ⟨heq, ds, hds1, _, _, _, rfl⟩
          cases ds with | nil => simp at hds1 | cons _ _ => simp at heq
      | dollar =>
          simp only [splitLc, pushStep, Option.map_eq_some_iff]; constructor
          · rintro ⟨⟨u₁, v₁⟩, hsp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rcases (hinitZero n ⟨0, hn⟩ (by simp) w u₁ v₁).mp hsp with ⟨w', u', rfl, rfl, hdol⟩
            rcases (hsegDol w'.length w' u' v₁ (le_refl _)).mp hdol with ⟨rfl, ds', hds1, hseg, hlast, rfl⟩
            refine ⟨by simp [List.append_assoc], List.replicate n .b0 :: ds', by simp,
              fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · exact ⟨by simp, fun s hs => by simp at hs; exact Or.inl hs.2⟩
                · exact hseg d hd',
              rfl, fun k hk => ?_, by simp⟩
            cases k with
            | zero => simp only [List.getElem_cons_zero, List.length_cons, h0_ne_1, false_iff]; omega
            | succ k' =>
                simp only [List.getElem_cons_succ, List.length_cons]
                have h1 := hlast k' (by simp only [List.length_cons] at hk; omega)
                exact ⟨fun h => by have := h1.mp h; omega, fun h => h1.mpr (by omega)⟩
          · rintro ⟨hw, ds, hds1, hseg, hhead, hlast, rfl⟩; cases ds with
            | nil => simp at hds1
            | cons d0 ds' =>
                simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; cases ds' with
                | nil => have h1 := (hlast 0 (by simp)).mpr rfl; exact absurd h1 h0_ne_1
                | cons d1 rest =>
                    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq, true_and] at hw
                    let w' := ((d1 :: rest).map (CounterSym.dollar :: ·)).flatten ++ v
                    have hdol : splitLc hn .segDol w' =
                        some (((d1 :: rest).map (CounterSym.dollar :: ·)).flatten, v) :=
                      (hsegDol w'.length w' _ v (le_refl _)).mpr ⟨rfl, d1 :: rest, by simp,
                        fun x hx => hseg x (List.mem_cons_of_mem _ hx),
                        fun k hk => by
                          have h1 := hlast (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
                          simp only [List.getElem_cons_succ, List.length_cons] at h1 ⊢
                          exact ⟨fun h => by have := h1.mp h; omega, fun h => h1.mpr (by omega)⟩, rfl⟩
                    refine ⟨(List.replicate n .b0 ++ ((d1 :: rest).map (CounterSym.dollar :: ·)).flatten, v),
                      (hinitZero n ⟨0, hn⟩ (by simp) w _ v).mpr
                        ⟨w', _, by simpa [w', List.append_assoc] using hw, rfl, hdol⟩,
                      by simp⟩

/-- Control states of the `O(n)` HD-PDA `pdaCn` recognizing `C_n = {w | w ≠ c_n #}` (`Lemma 5.2`). -/
inductive CnState (n : ℕ) where
  -- Deterministic push-phase state (`3n + 2` states).
  | push (q : PushPhaseState n) : CnState n
  -- Final check-loop state (`[GJLZ24-P2-4]`: accepts `w' ∈ L_c` with zero trailing `ε`).
  | checkLoop : CnState n
  -- 3-phase binary-increment verifier (`6(n + 1)` states).
  | verify (bit : Bool) (step : Fin (n + 1)) (phase : Fin 3) : CnState n
  -- Non-final state holding a verified increment error until consuming the next letter.
  | errHold : CnState n
  -- Non-final state after reading a single `#` without an error.
  | seenHash : CnState n
  -- Final absorbing sink accepting all remaining suffixes.
  | accSink : CnState n
deriving DecidableEq, Repr

/-- Equivalence establishing `Fintype.card (CnState n) = 9 * n + 12`. -/
def CnState.equiv (n : ℕ) :
    CnState n ≃ PushPhaseState n ⊕ Unit ⊕ (Bool × Fin (n + 1) × Fin 3) ⊕ Fin 3 where
  toFun
    | .push q => Sum.inl q
    | .checkLoop => Sum.inr (Sum.inl ())
    | .verify b s p => Sum.inr (Sum.inr (Sum.inl (b, s, p)))
    | .errHold => Sum.inr (Sum.inr (Sum.inr 0))
    | .seenHash => Sum.inr (Sum.inr (Sum.inr 1))
    | .accSink => Sum.inr (Sum.inr (Sum.inr 2))
  invFun
    | Sum.inl q => .push q
    | Sum.inr (Sum.inl ()) => .checkLoop
    | Sum.inr (Sum.inr (Sum.inl (b, s, p))) => .verify b s p
    | Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩)) => .errHold
    | Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩)) => .seenHash
    | Sum.inr (Sum.inr (Sum.inr ⟨2, _⟩)) => .accSink
  left_inv q := by cases q <;> rfl
  right_inv q := by
    rcases q with q | ⟨⟩ | ⟨b, s, p⟩ | ⟨i, hi⟩
    · rfl
    · rfl
    · rfl
    · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

/-- Finite-type instance for `CnState n`. -/
instance CnState.instFintype (n : ℕ) : Fintype (CnState n) :=
  Fintype.ofEquiv _ (CnState.equiv n).symm

/-- Exact state count of `CnState n`: `9 * n + 12`. -/
theorem card_cnState (n : ℕ) : Fintype.card (CnState n) = 9 * n + 12 := by
  rw [Fintype.card_congr (CnState.equiv n)]; simp [Fintype.card_sum, Fintype.card_prod, card_pushPhaseState]; omega

/-- Explicit `(9n + 12)`-state, 3-stack-symbol HD-PDA recognizing `C_n = {w | w ≠ c_n #}`
(`Lemma 5.2`, `[GJLZ24-P2-4]`). -/
def pdaCn (n : ℕ) (hn : 1 ≤ n) : PDA (CnState n) CounterSym CounterStack where
  qI := .push .initDol
  trans τ :=
    (∃ (q : PushPhaseState n) (top : Option CounterStack) (a : CounterSym) (q' : PushPhaseState n),
      pushStep hn q a = .cont q' ∧
      τ = ⟨.push q, top, some a, .push q', StackOp.pushOn top (symToStack a)⟩) ∨
    (∃ (q : PushPhaseState n) (top : Option CounterStack) (a : CounterSym),
      pushStep hn q a = .enterCheck ∧
      τ = ⟨.push q, top, some a, .checkLoop, StackOp.pushOn top (symToStack a)⟩) ∨
    (∃ (q : PushPhaseState n) (top : Option CounterStack) (a : CounterSym),
      pushStep hn q a = .toAcc ∧
      τ = ⟨.push q, top, some a, .accSink, StackOp.stay top⟩) ∨
    (∃ x : CounterStack, τ = ⟨.checkLoop, some x, none, .checkLoop, .pop⟩) ∨
    (τ = ⟨.checkLoop, some .s0, none, .verify false ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩) ∨
    (τ = ⟨.checkLoop, some .s1, none, .verify true ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩) ∨
    (∃ (top : Option CounterStack) (a : CounterSym), a ≠ .hash ∧
      τ = ⟨.checkLoop, top, some a, .accSink, StackOp.stay top⟩) ∨
    (∃ (top : Option CounterStack), τ = ⟨.checkLoop, top, some .hash, .seenHash, StackOp.stay top⟩) ∨
    (∃ (b : Bool) (step : Fin (n + 1)) (hstep : step.1 < n) (phase : Fin 3) (x : CounterStack),
      τ = ⟨.verify b step phase, some x, none,
        .verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x phase), .pop⟩) ∨
    (∃ (b : Bool) (phase : Fin 3) (x : CounterStack), isIncMismatch b phase x ∧
      τ = ⟨.verify b ⟨n, Nat.lt_succ_self n⟩ phase, some x, none, .errHold, .pop⟩) ∨
    (∃ (top : Option CounterStack) (a : CounterSym),
      τ = ⟨.errHold, top, some a, .accSink, StackOp.stay top⟩) ∨
    (∃ (top : Option CounterStack) (a : CounterSym),
      τ = ⟨.seenHash, top, some a, .accSink, StackOp.stay top⟩) ∨
    (∃ (top : Option CounterStack) (a : CounterSym),
      τ = ⟨.accSink, top, some a, .accSink, StackOp.stay top⟩)
  wf := by
    intro τ hτ
    rcases hτ with ⟨_, top, a, _, _, rfl⟩ | ⟨_, top, a, _, rfl⟩ | ⟨_, top, _, _, rfl⟩ |
      ⟨_, rfl⟩ | rfl | rfl | ⟨top, _, _, rfl⟩ | ⟨top, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨top, _, rfl⟩ | ⟨top, _, rfl⟩ | ⟨top, _, rfl⟩
    all_goals first | exact trivial | exact StackOp.compat_pushOn top _ | exact StackOp.compat_stay top
  final
    | .push _ => True
    | .checkLoop => True
    | .accSink => True
    | .verify _ _ _ => False
    | .errHold => False
    | .seenHash => False

/-- Stack-positional resolver for `pdaCn n hn`: at `checkLoop` on next letter `#`, inspects only
the current stack `c.2` to decide whether to start `verify` right now, `ε`-pop toward a deeper
error, or consume `#` into `seenHash`. -/
noncomputable def pdaCnResolver (n : ℕ) (hn : 1 ≤ n) :
    Resolver (CnState n) CounterSym CounterStack := fun ρ next => by
  classical
  let c := evalRunConfig (pdaCn n hn).initConfig ρ; exact match c.1 with
  | .push q =>
      match pushStep hn q next with
      | .cont q' => ⟨.push q, c.2.head?, some next, .push q', StackOp.pushOn c.2.head? (symToStack next)⟩
      | .enterCheck => ⟨.push q, c.2.head?, some next, .checkLoop, StackOp.pushOn c.2.head? (symToStack next)⟩
      | .toAcc => ⟨.push q, c.2.head?, some next, .accSink, StackOp.stay c.2.head?⟩
  | .checkLoop =>
      if next ≠ .hash then ⟨.checkLoop, c.2.head?, some next, .accSink, StackOp.stay c.2.head?⟩
      else if StackBadAt n c.2 then
        match c.2.head? with
        | some .s0 => ⟨.checkLoop, some .s0, none, .verify false ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩
        | some .s1 => ⟨.checkLoop, some .s1, none, .verify true ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩
        | _ => ⟨.checkLoop, c.2.head?, some .hash, .seenHash, StackOp.stay c.2.head?⟩
      else if ∃ pref suf, c.2 = pref ++ suf ∧ StackBadAt n suf then
        match c.2.head? with
        | some x => ⟨.checkLoop, some x, none, .checkLoop, .pop⟩
        | none => ⟨.checkLoop, none, some .hash, .seenHash, StackOp.stay none⟩
      else ⟨.checkLoop, c.2.head?, some .hash, .seenHash, StackOp.stay c.2.head?⟩
  | .verify b step phase =>
      if h : step.1 < n then
        match c.2.head? with
        | some x => ⟨.verify b step phase, some x, none,
            .verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x phase), .pop⟩
        | none => defaultPDATrans (.push .initDol)
      else
        match c.2.head? with
        | some x => ⟨.verify b ⟨n, Nat.lt_succ_self n⟩ phase, some x, none, .errHold, .pop⟩
        | none => defaultPDATrans (.push .initDol)
  | .errHold => ⟨.errHold, c.2.head?, some next, .accSink, StackOp.stay c.2.head?⟩
  | .seenHash => ⟨.seenHash, c.2.head?, some next, .accSink, StackOp.stay c.2.head?⟩
  | .accSink => ⟨.accSink, c.2.head?, some next, .accSink, StackOp.stay c.2.head?⟩

/-- Exact specification of `pdaCn n hn`: `pdaCnResolver n hn` is a valid resolver and `pdaCn n hn`
recognizes `langCn n` (including zero-trailing-`ε` acceptance of `w' ∈ L_c`, `[GJLZ24-P2-4]`). -/
theorem pdaCn_spec {n : ℕ} (hn : 1 ≤ n) :
    IsResolver (pdaCn n hn) (pdaCnResolver n hn) ∧
    ∀ w, (pdaCn n hn).Accepts w ↔ langCn n w := by
  classical
  let P := pdaCn n hn; let r := pdaCnResolver n hn
  -- Soundness from `verify`: reaching `errHold` requires `s` to have `n - step.1` symbols + mismatch!
  have hverify_sound : ∀ (ρ : List (PDATransition (CnState n) CounterSym CounterStack))
      (b : Bool) (step : Fin (n + 1)) (phase : Fin 3) (s : List CounterStack)
      (c_end : Config (CnState n) CounterStack),
      P.IsRunFrom (.verify b step phase, s) ρ c_end → P.final c_end.1 →
      ∃ mid x rest, s = mid ++ x :: rest ∧ mid.length = n - step.1 ∧
        isIncMismatch b (verifyRunPhase mid phase) x := by
    intro ρ; induction ρ with
    | nil => intro b step phase s c_end hr hf; simp only [PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact False.elim hf
    | cons τ ρ ih =>
        intro b step phase s c_end ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ |
          ⟨b', step', hlt', ph', x, rfl⟩ | ⟨b', ph', x, hmis, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        all_goals try (have h := hst.2.1; cases h)
        · have hsrc := hst.2.1; cases hsrc; cases s with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys =>
              have hxy : x = y := Option.some.inj hst.2.2.1; subst hxy
              have hc1 : c₁ = (.verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x phase), ys) := by
                simpa [StackOp.toPush] using hst.2.2.2
              rcases ih b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x phase) ys c_end
                (hc1 ▸ htl) hf with ⟨mid, xm, rest, rfl, hml, hm⟩
              exact ⟨x :: mid, xm, rest, rfl, by simp [hml]; omega, hm⟩
        · have hsrc := hst.2.1; cases hsrc; cases s with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys => have hxy : x = y := Option.some.inj hst.2.2.1; subst hxy; exact ⟨[], x, ys, rfl, by simp, hmis⟩
  -- Soundness from `checkLoop`: accepting `[.hash]` requires `∃ pref suf, s = pref ++ suf ∧ StackBadAt n suf`.
  have hcheck_hash_sound : ∀ (ρ : List (PDATransition (CnState n) CounterSym CounterStack))
      (s : List CounterStack) (c_end : Config (CnState n) CounterStack),
      P.IsRunFrom (.checkLoop, s) ρ c_end → runLabel ρ = [.hash] → P.final c_end.1 →
      ∃ pref suf, s = pref ++ suf ∧ StackBadAt n suf := by
    intro ρ; induction ρ with
    | nil => intro s c_end _ hl _; simp at hl
    | cons τ ρ ih =>
        intro s c_end ⟨c₁, hst, htl⟩ hl hf
        rcases hst.1 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨x, rfl⟩ | rfl | rfl | ⟨_, a, hne, rfl⟩ | ⟨top, rfl⟩ |
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        all_goals try (have h := hst.2.1; cases h)
        · cases s with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys =>
              have hxy : x = y := Option.some.inj hst.2.2.1; subst hxy
              have hc1 : c₁ = (.checkLoop, ys) := by simpa [StackOp.toPush] using hst.2.2.2
              rcases ih ys c_end (hc1 ▸ htl) (by simpa [runLabel] using hl) hf with ⟨pref, suf, rfl, hbad⟩
              exact ⟨x :: pref, suf, rfl, hbad⟩
        · cases s with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys =>
              have hxy : CounterStack.s0 = y := Option.some.inj hst.2.2.1; subst hxy
              have hc1 : c₁ = (.verify false ⟨0, Nat.zero_lt_succ n⟩ 0, ys) := by simpa [StackOp.toPush] using hst.2.2.2
              rcases hverify_sound ρ false ⟨0, Nat.zero_lt_succ n⟩ 0 ys c_end (hc1 ▸ htl) hf with
                ⟨mid, xm, rest, rfl, hml, hmis⟩
              exact ⟨[], .s0 :: mid ++ xm :: rest, rfl, false, mid, xm, rest, rfl, by simpa using hml, hmis⟩
        · cases s with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys =>
              have hxy : CounterStack.s1 = y := Option.some.inj hst.2.2.1; subst hxy
              have hc1 : c₁ = (.verify true ⟨0, Nat.zero_lt_succ n⟩ 0, ys) := by simpa [StackOp.toPush] using hst.2.2.2
              rcases hverify_sound ρ true ⟨0, Nat.zero_lt_succ n⟩ 0 ys c_end (hc1 ▸ htl) hf with
                ⟨mid, xm, rest, rfl, hml, hmis⟩
              exact ⟨[], .s1 :: mid ++ xm :: rest, rfl, true, mid, xm, rest, rfl, by simpa using hml, hmis⟩
        · rw [runLabel_cons_some _ _ a rfl] at hl; exact absurd (List.cons.inj hl).1 hne
        · rw [runLabel_cons_some _ _ .hash rfl] at hl; have hl_nil : runLabel ρ = [] := (List.cons.inj hl).2
          have htop : top = s.head? := hst.2.2.1; subst htop
          have hc1 : c₁ = (.seenHash, s) := by
            have h1 := hst.2.2.2; simp only [StackOp.toPush_stay_append_tail] at h1; exact h1
          cases ρ with
          | nil => simp only [PDA.isRunFrom_nil] at htl; rw [← htl, hc1] at hf; exact False.elim hf
          | cons τ' _ =>
              rcases htl with ⟨_, hst', _⟩; have hsh : τ'.src = .seenHash := by rw [hst'.2.1, hc1]
              rcases hst'.1 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
                ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ |
                ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
                ⟨_, _, rfl⟩ | ⟨_, a', rfl⟩ | ⟨_, _, rfl⟩
              all_goals try (cases hsh)
              simp at hl_nil
  -- Soundness of push phase: deterministic run from `(.push q, s)` on `w` when `splitLc hn q w = some (u, v)`!
  have hpush_sound : ∀ (ρ : List (PDATransition (CnState n) CounterSym CounterStack))
      (q : PushPhaseState n) (s : List CounterStack) (c_end : Config (CnState n) CounterStack)
      (u v : List CounterSym),
      P.IsRunFrom (.push q, s) ρ c_end →
      splitLc hn q (runLabel ρ) = some (u, v) →
      ∃ ρ_v, P.IsRunFrom (.checkLoop, u.reverse.map symToStack ++ s) ρ_v c_end ∧ runLabel ρ_v = v := by
    intro ρ; induction ρ with
    | nil => intro q s c_end u v _ hsp; simp [splitLc] at hsp
    | cons τ ρ ih =>
        intro q s c_end u v ⟨c₁, hst, htl⟩ hsp
        rcases hst.1 with ⟨q₀, top, a, q', hstep, rfl⟩ | ⟨q₀, top, a, hstep, rfl⟩ |
          ⟨q₀, top, a, hstep, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        all_goals try (have h := hst.2.1; cases h)
        · have hqq := hst.2.1; cases hqq; have htop : top = s.head? := hst.2.2.1; subst htop
          have hc1 : c₁ = (.push q', symToStack a :: s) := by
            have h1 := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h1; exact h1
          rw [runLabel_cons_some _ _ a rfl] at hsp; simp only [splitLc, hstep, Option.map_eq_some_iff] at hsp
          rcases hsp with ⟨⟨u₁, v₁⟩, hsp1, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases ih q' (symToStack a :: s) c_end u₁ v₁ (hc1 ▸ htl) hsp1 with ⟨ρ_v, hrv, hlv⟩
          exact ⟨ρ_v, by simpa [List.append_assoc] using hrv, hlv⟩
        · have hqq := hst.2.1; cases hqq; have htop : top = s.head? := hst.2.2.1; subst htop
          have hc1 : c₁ = (.checkLoop, symToStack a :: s) := by
            have h1 := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h1; exact h1
          rw [runLabel_cons_some _ _ a rfl] at hsp; simp only [splitLc, hstep, Option.some.injEq, Prod.mk.injEq] at hsp
          rcases hsp with ⟨rfl, rfl⟩; exact ⟨ρ, by simpa using (hc1 ▸ htl), rfl⟩
        · have hqq := hst.2.1; cases hqq; rw [runLabel_cons_some _ _ a rfl] at hsp; simp [splitLc, hstep] at hsp
  -- Helper: resolver-following run from `(.accSink, s)` on any suffix `u`!
  have hacc_run : ∀ (u : List CounterSym) (s : List CounterStack)
      (ρ_pre : List (PDATransition (CnState n) CounterSym CounterStack)),
      evalRunConfig P.initConfig ρ_pre = (.accSink, s) →
      ∃ ρ_a, P.IsRunFrom (.accSink, s) ρ_a (.accSink, s) ∧
        NoTrailingEps ρ_a ∧ runLabel ρ_a = u ∧
        ∀ (k : ℕ) (hk : k < ρ_a.length) (ch : CounterSym),
          u[(runLabel (ρ_a.take k)).length]? = some ch →
          ρ_a[k]'hk = r (ρ_pre ++ ρ_a.take k) ch := by
    intro u; induction u with
    | nil => intro s _ _; exact ⟨[], rfl, noTrailingEps_nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons a u ih =>
        intro s ρ_pre hpre
        let τ : PDATransition (CnState n) CounterSym CounterStack :=
          ⟨.accSink, s.head?, some a, .accSink, StackOp.stay s.head?⟩
        have hst : P.step (.accSink, s) τ (.accSink, s) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr ⟨s.head?, a, rfl⟩))))))))))),
            rfl, rfl, by simp only [τ, StackOp.toPush_stay_append_tail]⟩
        have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, s) := by
          rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp only [τ, StackOp.toPush_stay_append_tail]
        rcases ih s (ρ_pre ++ [τ]) hpre' with ⟨ρ_a, hra, hntea, hla, hresa⟩
        have hnte' : NoTrailingEps (τ :: ρ_a) := by
          cases h : ρ_a with
          | nil => exact noTrailingEps_singleton_some rfl
          | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (h ▸ hntea)
        refine ⟨τ :: ρ_a, ⟨_, hst, hra⟩, hnte', by simp [τ, hla], ?_⟩
        intro k hk ch hch; cases k with
        | zero =>
            simp at hch; subst hch; simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
            unfold r pdaCnResolver; dsimp only; rw [hpre]
        | succ k' =>
            have hch' : u[(runLabel (ρ_a.take k')).length]? = some ch := by simpa [τ] using hch
            simpa [List.append_assoc] using hresa k' (Nat.lt_of_succ_lt_succ hk) ch hch'
  -- Helper: resolver-following run from `(.push q, s)` on `w`!
  have hpush_complete : ∀ (w : List CounterSym) (q : PushPhaseState n) (s : List CounterStack)
      (ρ_pre : List (PDATransition (CnState n) CounterSym CounterStack)),
      evalRunConfig P.initConfig ρ_pre = (.push q, s) →
      (splitLc hn q w = none →
        ∃ ρ_p c_end, P.IsRunFrom (.push q, s) ρ_p c_end ∧ P.final c_end.1 ∧
          NoTrailingEps ρ_p ∧ runLabel ρ_p = w ∧
          ∀ (k : ℕ) (hk : k < ρ_p.length) (ch : CounterSym),
            w[(runLabel (ρ_p.take k)).length]? = some ch →
            ρ_p[k]'hk = r (ρ_pre ++ ρ_p.take k) ch) ∧
      (∀ u v, splitLc hn q w = some (u, v) →
        ∃ ρ_u, P.IsRunFrom (.push q, s) ρ_u (.checkLoop, u.reverse.map symToStack ++ s) ∧
          NoTrailingEps ρ_u ∧ runLabel ρ_u = u ∧
          ∀ (k : ℕ) (hk : k < ρ_u.length) (ch : CounterSym),
            u[(runLabel (ρ_u.take k)).length]? = some ch →
            ρ_u[k]'hk = r (ρ_pre ++ ρ_u.take k) ch) := by
    intro w; induction w with
    | nil =>
        intro q s ρ_pre _
        exact ⟨fun _ => ⟨[], (.push q, s), rfl, trivial, noTrailingEps_nil, rfl,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩,
          fun _ _ h => by simp [splitLc] at h⟩
    | cons a w ih =>
        intro q s ρ_pre hpre; cases hstep : pushStep hn q a with
        | cont q' =>
            let τ : PDATransition (CnState n) CounterSym CounterStack :=
              ⟨.push q, s.head?, some a, .push q', StackOp.pushOn s.head? (symToStack a)⟩
            have hst : P.step (.push q, s) τ (.push q', symToStack a :: s) :=
              ⟨Or.inl ⟨q, s.head?, a, q', hstep, rfl⟩, rfl, rfl,
                by simp only [τ, StackOp.toPush_pushOn_append_tail]⟩
            have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.push q', symToStack a :: s) := by
              rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
              simp only [τ, StackOp.toPush_pushOn_append_tail]
            have hih := ih q' (symToStack a :: s) (ρ_pre ++ [τ]) hpre'; constructor
            · intro hnone
              have hnone' : splitLc hn q' w = none := by
                simp only [splitLc, hstep, Option.map_eq_none_iff] at hnone; exact hnone
              rcases hih.1 hnone' with ⟨ρ_p, c_end, hrp, hfp, hntep, hlp, hresp⟩
              have hnte' : NoTrailingEps (τ :: ρ_p) := by
                cases h : ρ_p with
                | nil => exact noTrailingEps_singleton_some rfl
                | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (h ▸ hntep)
              refine ⟨τ :: ρ_p, c_end, ⟨_, hst, hrp⟩, hfp, hnte', by simp [τ, hlp], ?_⟩
              intro k hk ch hch; cases k with
              | zero =>
                  simp at hch; subst hch; simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
                  unfold r pdaCnResolver; dsimp only; rw [hpre]; simp [hstep, τ]
              | succ k' =>
                  have hch' : w[(runLabel (ρ_p.take k')).length]? = some ch := by simpa [τ] using hch
                  simpa [List.append_assoc] using hresp k' (Nat.lt_of_succ_lt_succ hk) ch hch'
            · intro u v hsome; simp only [splitLc, hstep, Option.map_eq_some_iff] at hsome
              rcases hsome with ⟨⟨u₁, v₁⟩, hsp1, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              rcases hih.2 u₁ v₁ hsp1 with ⟨ρ_u, hru, hnteu, hlu, hresu⟩
              have hnte' : NoTrailingEps (τ :: ρ_u) := by
                cases h : ρ_u with
                | nil => exact noTrailingEps_singleton_some rfl
                | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (h ▸ hnteu)
              refine ⟨τ :: ρ_u, ⟨_, hst, by simpa [List.append_assoc] using hru⟩,
                hnte', by simp [τ, hlu], ?_⟩
              intro k hk ch hch; cases k with
              | zero =>
                  simp at hch; subst hch; simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
                  unfold r pdaCnResolver; dsimp only; rw [hpre]; simp [hstep, τ]
              | succ k' =>
                  have hch' : u₁[(runLabel (ρ_u.take k')).length]? = some ch := by simpa [τ] using hch
                  simpa [List.append_assoc] using hresu k' (Nat.lt_of_succ_lt_succ hk) ch hch'
        | enterCheck =>
            let τ : PDATransition (CnState n) CounterSym CounterStack :=
              ⟨.push q, s.head?, some a, .checkLoop, StackOp.pushOn s.head? (symToStack a)⟩
            have hst : P.step (.push q, s) τ (.checkLoop, symToStack a :: s) :=
              ⟨Or.inr (Or.inl ⟨q, s.head?, a, hstep, rfl⟩), rfl, rfl,
                by simp only [τ, StackOp.toPush_pushOn_append_tail]⟩
            constructor
            · intro hnone; simp [splitLc, hstep] at hnone
            · intro u v hsome; simp only [splitLc, hstep, Option.some.injEq, Prod.mk.injEq] at hsome
              rcases hsome with ⟨rfl, rfl⟩
              refine ⟨[τ], (PDA.isRunFrom_singleton _ _ _ _).mpr hst,
                noTrailingEps_singleton_some rfl, by simp [τ], ?_⟩
              intro k hk ch hch; have h0 : k = 0 := Nat.lt_one_iff.mp hk; subst h0; simp at hch; subst hch
              simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
              unfold r pdaCnResolver; dsimp only; rw [hpre]; simp [hstep, τ]
        | toAcc =>
            let τ : PDATransition (CnState n) CounterSym CounterStack :=
              ⟨.push q, s.head?, some a, .accSink, StackOp.stay s.head?⟩
            have hst : P.step (.push q, s) τ (.accSink, s) :=
              ⟨Or.inr (Or.inr (Or.inl ⟨q, s.head?, a, hstep, rfl⟩)), rfl, rfl,
                by simp only [τ, StackOp.toPush_stay_append_tail]⟩
            have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, s) := by
              rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
              simp only [τ, StackOp.toPush_stay_append_tail]
            constructor
            · intro _; rcases hacc_run w s (ρ_pre ++ [τ]) hpre' with ⟨ρ_a, hra, hntea, hla, hresa⟩
              have hnte' : NoTrailingEps (τ :: ρ_a) := by
                cases h : ρ_a with
                | nil => exact noTrailingEps_singleton_some rfl
                | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (h ▸ hntea)
              refine ⟨τ :: ρ_a, (.accSink, s), ⟨_, hst, hra⟩, trivial, hnte', by simp [τ, hla], ?_⟩
              intro k hk ch hch; cases k with
              | zero =>
                  simp at hch; subst hch; simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
                  unfold r pdaCnResolver; dsimp only; rw [hpre]; simp [hstep, τ]
              | succ k' =>
                  have hch' : w[(runLabel (ρ_a.take k')).length]? = some ch := by simpa [τ] using hch
                  simpa [List.append_assoc] using hresa k' (Nat.lt_of_succ_lt_succ hk) ch hch'
            · intro _ _ hsome; simp [splitLc, hstep] at hsome
  -- Helper: resolver-following `ε`-verify run from `verify b step phase` to `errHold`!
  have hverify_complete : ∀ (mid : List CounterStack) (b : Bool) (step : Fin (n + 1))
      (phase : Fin 3) (x : CounterStack) (rest : List CounterStack)
      (ρ_pre : List (PDATransition (CnState n) CounterSym CounterStack)),
      mid.length = n - step.1 → isIncMismatch b (verifyRunPhase mid phase) x →
      evalRunConfig P.initConfig ρ_pre = (.verify b step phase, mid ++ x :: rest) →
      ∃ ρ_v, P.IsRunFrom (.verify b step phase, mid ++ x :: rest) ρ_v (.errHold, rest) ∧
        runLabel ρ_v = [] ∧
        ∀ (k : ℕ) (hk : k < ρ_v.length),
          ρ_v[k]'hk = r (ρ_pre ++ ρ_v.take k) .hash := by
    intro mid; induction mid with
    | nil =>
        intro b step phase x rest ρ_pre hlen hmis hpre; have hsn : step.1 = n := by simp at hlen; omega
        have hst_fin : step = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hsn; subst hst_fin
        let τ : PDATransition (CnState n) CounterSym CounterStack :=
          ⟨.verify b ⟨n, Nat.lt_succ_self n⟩ phase, some x, none, .errHold, .pop⟩
        have hst : P.step (.verify b ⟨n, Nat.lt_succ_self n⟩ phase, x :: rest) τ (.errHold, rest) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨b, phase, x, hmis, rfl⟩))))))))), rfl, rfl, rfl⟩
        refine ⟨[τ], (PDA.isRunFrom_singleton _ _ _ _).mpr hst, rfl, ?_⟩
        intro k hk; have h0 : k = 0 := Nat.lt_one_iff.mp hk; subst h0
        simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
        unfold r pdaCnResolver; dsimp only; rw [hpre]; simp [τ]
    | cons y mid ih =>
        intro b step phase x rest ρ_pre hlen hmis hpre
        have hlt : step.1 < n := by simp only [List.length_cons] at hlen; omega
        let τ : PDATransition (CnState n) CounterSym CounterStack :=
          ⟨.verify b step phase, some y, none,
            .verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y phase), .pop⟩
        have hst : P.step (.verify b step phase, y :: (mid ++ x :: rest)) τ
            (.verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y phase), mid ++ x :: rest) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨b, step, hlt, phase, y, rfl⟩)))))))), rfl, rfl, rfl⟩
        have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) =
            (.verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y phase), mid ++ x :: rest) := by
          rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; rfl
        rcases ih b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y phase) x rest (ρ_pre ++ [τ])
          (by dsimp; simp only [List.length_cons] at hlen; omega) hmis hpre' with ⟨ρ_v, hrv, hlv, hresv⟩
        refine ⟨τ :: ρ_v, ⟨_, hst, hrv⟩, by simpa [τ] using hlv, ?_⟩
        intro k hk; cases k with
        | zero =>
            simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
            unfold r pdaCnResolver; dsimp only; rw [hpre]; simp [hlt, τ]
        | succ k' => simpa [List.append_assoc] using hresv k' (Nat.lt_of_succ_lt_succ hk)
  -- Helper: resolver-following `ε`-pop + `verify` from `(.checkLoop, s)` to `(.errHold, _)` when error exists!
  have hcheck_err_complete : ∀ (s : List CounterStack)
      (ρ_pre : List (PDATransition (CnState n) CounterSym CounterStack)),
      (∃ pref suf, s = pref ++ suf ∧ StackBadAt n suf) →
      evalRunConfig P.initConfig ρ_pre = (.checkLoop, s) →
      ∃ ρ_e rest, P.IsRunFrom (.checkLoop, s) ρ_e (.errHold, rest) ∧
        runLabel ρ_e = [] ∧
        ∀ (k : ℕ) (hk : k < ρ_e.length),
          ρ_e[k]'hk = r (ρ_pre ++ ρ_e.take k) .hash := by
    intro s; induction s with
    | nil => intro _ ⟨pref, suf, hsp, b, mid, x, rest, hsuf, _, _⟩ _; rw [hsuf] at hsp; cases pref <;> simp at hsp
    | cons y ys ih =>
        intro ρ_pre hex hpre; by_cases hbad : StackBadAt n (y :: ys)
        · rcases hbad with ⟨b, mid, x, rest, hsuf, hml, hmis⟩
          have hy : y = if b then .s1 else .s0 := (List.cons.inj hsuf).1
          have hys : ys = mid ++ x :: rest := (List.cons.inj hsuf).2
          let τ : PDATransition (CnState n) CounterSym CounterStack :=
            ⟨.checkLoop, some y, none, .verify b ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩
          have hst : P.step (.checkLoop, y :: ys) τ (.verify b ⟨0, Nat.zero_lt_succ n⟩ 0, ys) := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy; subst hy
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl, rfl, rfl⟩
            · simp only [↓reduceIte] at hy; subst hy
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl, rfl, rfl⟩
          have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) =
              (.verify b ⟨0, Nat.zero_lt_succ n⟩ 0, mid ++ x :: rest) := by
            rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp [τ, StackOp.toPush, hys]
          rcases hverify_complete mid b ⟨0, Nat.zero_lt_succ n⟩ 0 x rest (ρ_pre ++ [τ])
            (by simpa using hml) hmis hpre' with ⟨ρ_v, hrv, hlv, hresv⟩
          refine ⟨τ :: ρ_v, rest, ⟨_, hst, hys ▸ hrv⟩, by simpa [τ] using hlv, ?_⟩
          intro k hk; cases k with
          | zero =>
              simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
              unfold r pdaCnResolver; dsimp only; rw [hpre]; dsimp only
              have hbad' : StackBadAt n (y :: ys) := ⟨b, mid, x, rest, hsuf, hml, hmis⟩; cases b
              · simp only [Bool.false_eq_true, ↓reduceIte] at hy; subst hy; simp [hbad', τ]
              · simp only [↓reduceIte] at hy; subst hy; simp [hbad', τ]
          | succ k' => simpa [List.append_assoc] using hresv k' (Nat.lt_of_succ_lt_succ hk)
        · have hex_ys : ∃ pref suf, ys = pref ++ suf ∧ StackBadAt n suf := by
            rcases hex with ⟨pref, suf, hsp, hsb⟩; cases pref with
            | nil => simp at hsp; exact absurd (hsp ▸ hsb) hbad
            | cons _ pref' => exact ⟨pref', suf, (List.cons.inj hsp).2, hsb⟩
          let τ : PDATransition (CnState n) CounterSym CounterStack := ⟨.checkLoop, some y, none, .checkLoop, .pop⟩
          have hst : P.step (.checkLoop, y :: ys) τ (.checkLoop, ys) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨y, rfl⟩))), rfl, rfl, rfl⟩
          have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.checkLoop, ys) := by
            rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; rfl
          rcases ih (ρ_pre ++ [τ]) hex_ys hpre' with ⟨ρ_e, rest, hre, hle, hrese⟩
          refine ⟨τ :: ρ_e, rest, ⟨_, hst, hre⟩, by simpa [τ] using hle, ?_⟩
          intro k hk; cases k with
          | zero =>
              simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
              unfold r pdaCnResolver; dsimp only; rw [hpre]; dsimp only; simp [hbad, hex, τ]
          | succ k' => simpa [List.append_assoc] using hrese k' (Nat.lt_of_succ_lt_succ hk)
  -- Master completeness: every `w ∈ langCn n` has an accepting resolver-following run of `P`!
  have hcomplete : ∀ w, langCn n w → ∃ ρ c_end, P.IsRun ρ c_end ∧ P.final c_end.1 ∧ FollowsResolver r w ρ := by
    intro w hne_cw; cases hsp : splitLc hn .initDol w with
    | none =>
        rcases (hpush_complete w .initDol [] [] rfl).1 hsp with ⟨ρ_p, c_end, hrp, hfp, hntep, hlp, hresp⟩
        exact ⟨ρ_p, c_end, hrp, hfp, hntep, hlp, fun k hk ch hch => by simpa using hresp k hk ch hch⟩
    | some uv =>
        rcases uv with ⟨u, v⟩; rcases (splitLc_initDol_iff hn w u v).mp hsp with ⟨rfl, hu_lc⟩
        rcases (hpush_complete (u ++ v) .initDol [] [] rfl).2 u v hsp with ⟨ρ_u, hru, hnteu, hlu, hresu⟩
        let st := u.reverse.map symToStack
        have hru' : P.IsRun ρ_u (.checkLoop, st) := by
          change P.IsRunFrom (.push .initDol, []) ρ_u (.checkLoop, st); simpa only [st, List.append_nil] using hru
        have he_u : evalRunConfig P.initConfig ρ_u = (.checkLoop, st) := evalRunConfig_eq_of_isRunFrom hru'
        cases v with
        | nil =>
            refine ⟨ρ_u, (.checkLoop, st), hru', trivial, hnteu, by simpa using hlu, ?_⟩
            intro k hk ch hch; simpa using hresu k hk ch (by simpa using hch)
        | cons a v' =>
            by_cases ha_h : a ≠ .hash
            · let τ_a : PDATransition (CnState n) CounterSym CounterStack :=
                ⟨.checkLoop, st.head?, some a, .accSink, StackOp.stay st.head?⟩
              have hst_a : P.step (.checkLoop, st) τ_a (.accSink, st) :=
                ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨st.head?, a, ha_h, rfl⟩)))))),
                  rfl, rfl, by simp only [τ_a, StackOp.toPush_stay_append_tail]⟩
              have he_ua : evalRunConfig P.initConfig (ρ_u ++ [τ_a]) = (.accSink, st) := by
                rw [evalRunConfig_append, he_u, evalRunConfig, evalRunConfig]
                simp only [τ_a, StackOp.toPush_stay_append_tail]
              rcases hacc_run v' st (ρ_u ++ [τ_a]) he_ua with ⟨ρ_a, hra, hntea, hla, hresa⟩
              have hres_ua : ∀ (k : ℕ) (hk : k < [τ_a].length) (ch : CounterSym),
                  ([a])[(runLabel ([τ_a].take k)).length]? = some ch →
                  [τ_a][k]'hk = r ([] ++ ρ_u ++ [τ_a].take k) ch := by
                intro k hk ch hch; have h0 : k = 0 := Nat.lt_one_iff.mp hk; subst h0; simp at hch; subst hch
                simp only [List.nil_append, List.take_zero, List.append_nil, List.getElem_cons_zero]
                unfold r pdaCnResolver; dsimp only; rw [he_u]; simp [ha_h, τ_a]
              have h1 := followsResolver_append hnteu hlu hresu hres_ua
              have hnte1 : NoTrailingEps (ρ_u ++ [τ_a]) :=
                noTrailingEps_append_of_ne_nil (by simp) (noTrailingEps_singleton_some rfl)
              have h2 := followsResolver_append hnte1 (by simp [hlu, τ_a]) h1
                (by simpa only [List.nil_append] using hresa)
              have hnte_all : NoTrailingEps (ρ_u ++ [τ_a] ++ ρ_a) := by
                cases h : ρ_a with
                | nil => simpa [h] using hnte1
                | cons _ _ => exact noTrailingEps_append_of_ne_nil (by simp) (h ▸ hntea)
              refine ⟨ρ_u ++ [τ_a] ++ ρ_a, (.accSink, st),
                (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
                  (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hru',
                    (PDA.isRunFrom_singleton _ _ _ _).mpr hst_a⟩, hra⟩,
                trivial, hnte_all, by simp [hlu, τ_a, hla], ?_⟩
              intro k hk ch hch; simpa [List.append_assoc] using h2 k hk ch (by simpa [List.append_assoc] using hch)
            · push Not at ha_h; subst ha_h
              by_cases hu_cw : u = counterWord n
              · -- `u = counterWord n`, so `v'` MUST be non-empty (`b :: v''`) since `u ++ (.hash :: v') ≠ c_n #`!
                cases v' with
                | nil => exact absurd (by simp [hu_cw]) hne_cw
                | cons b v'' =>
                    have hno_err : ¬ ∃ pref suf, st = pref ++ suf ∧ StackBadAt n suf :=
                      (inLc_stack_bad_iff hn hu_lc).not.mpr (not_not.mpr hu_cw)
                    have hno_top : ¬ StackBadAt n st := fun h => hno_err ⟨[], st, rfl, h⟩
                    let τ_h : PDATransition (CnState n) CounterSym CounterStack :=
                      ⟨.checkLoop, st.head?, some .hash, .seenHash, StackOp.stay st.head?⟩
                    let τ_b : PDATransition (CnState n) CounterSym CounterStack :=
                      ⟨.seenHash, st.head?, some b, .accSink, StackOp.stay st.head?⟩
                    have hst_h : P.step (.checkLoop, st) τ_h (.seenHash, st) :=
                      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨st.head?, rfl⟩))))))),
                        rfl, rfl, by simp only [τ_h, StackOp.toPush_stay_append_tail]⟩
                    have hst_b : P.step (.seenHash, st) τ_b (.accSink, st) :=
                      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl ⟨st.head?, b, rfl⟩))))))))))),
                        rfl, rfl, by simp only [τ_b, StackOp.toPush_stay_append_tail]⟩
                    have he_uh : evalRunConfig P.initConfig (ρ_u ++ [τ_h]) = (.seenHash, st) := by
                      rw [evalRunConfig_append, he_u, evalRunConfig, evalRunConfig]
                      simp only [τ_h, StackOp.toPush_stay_append_tail]
                    have he_uhb : evalRunConfig P.initConfig (ρ_u ++ [τ_h] ++ [τ_b]) = (.accSink, st) := by
                      rw [evalRunConfig_append, he_uh, evalRunConfig, evalRunConfig]
                      simp only [τ_b, StackOp.toPush_stay_append_tail]
                    rcases hacc_run v'' st (ρ_u ++ [τ_h] ++ [τ_b]) he_uhb with ⟨ρ_a, hra, hntea, hla, hresa⟩
                    have hres_h : ∀ (k : ℕ) (hk : k < [τ_h].length) (ch : CounterSym),
                        ([CounterSym.hash])[(runLabel ([τ_h].take k)).length]? = some ch →
                        [τ_h][k]'hk = r ([] ++ ρ_u ++ [τ_h].take k) ch := by
                      intro k hk ch hch; have h0 : k = 0 := Nat.lt_one_iff.mp hk; subst h0; simp at hch; subst hch
                      simp only [List.nil_append, List.take_zero, List.append_nil, List.getElem_cons_zero]
                      unfold r pdaCnResolver; dsimp only; rw [he_u]; simp [hno_top, hno_err, τ_h]
                    have hres_b : ∀ (k : ℕ) (hk : k < [τ_b].length) (ch : CounterSym),
                        ([b])[(runLabel ([τ_b].take k)).length]? = some ch →
                        [τ_b][k]'hk = r ([] ++ (ρ_u ++ [τ_h]) ++ [τ_b].take k) ch := by
                      intro k hk ch hch; have h0 : k = 0 := Nat.lt_one_iff.mp hk; subst h0; simp at hch; subst hch
                      simp only [List.nil_append, List.take_zero, List.append_nil, List.getElem_cons_zero]
                      unfold r pdaCnResolver; dsimp only; rw [he_uh]
                    have h1 := followsResolver_append hnteu hlu hresu hres_h
                    have hnte1 : NoTrailingEps (ρ_u ++ [τ_h]) :=
                      noTrailingEps_append_of_ne_nil (by simp) (noTrailingEps_singleton_some rfl)
                    have h2 := followsResolver_append hnte1 (by simp [hlu, τ_h]) h1 hres_b
                    have hnte2 : NoTrailingEps (ρ_u ++ [τ_h] ++ [τ_b]) :=
                      noTrailingEps_append_of_ne_nil (by simp) (noTrailingEps_singleton_some rfl)
                    have h3 := followsResolver_append hnte2 (by simp [hlu, τ_h, τ_b]) h2
                      (by simpa only [List.nil_append] using hresa)
                    have hnte_all : NoTrailingEps (ρ_u ++ [τ_h] ++ [τ_b] ++ ρ_a) := by
                      cases h : ρ_a with
                      | nil => simpa [h] using hnte2
                      | cons _ _ => exact noTrailingEps_append_of_ne_nil (by simp) (h ▸ hntea)
                    refine ⟨ρ_u ++ [τ_h] ++ [τ_b] ++ ρ_a, (.accSink, st),
                      (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
                        (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
                          (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hru',
                            (PDA.isRunFrom_singleton _ _ _ _).mpr hst_h⟩,
                          (PDA.isRunFrom_singleton _ _ _ _).mpr hst_b⟩, hra⟩,
                      trivial, hnte_all, by simp [hlu, τ_h, τ_b, hla], ?_⟩
                    intro k hk ch hch
                    simpa [List.append_assoc] using h3 k hk ch (by simpa [List.append_assoc] using hch)
              · -- `u ≠ counterWord n`: find error in `st` via `hcheck_err_complete`, then read `#` to `accSink`!
                have hex_err : ∃ pref suf, st = pref ++ suf ∧ StackBadAt n suf :=
                  (inLc_stack_bad_iff hn hu_lc).mpr hu_cw
                rcases hcheck_err_complete st ρ_u hex_err he_u with ⟨ρ_e, rest, hre, hle, hrese⟩
                have he_ue : evalRunConfig P.initConfig (ρ_u ++ ρ_e) = (.errHold, rest) :=
                  evalRunConfig_eq_of_isRunFrom ((PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hru', hre⟩)
                let τ_h : PDATransition (CnState n) CounterSym CounterStack :=
                  ⟨.errHold, rest.head?, some .hash, .accSink, StackOp.stay rest.head?⟩
                have hst_h : P.step (.errHold, rest) τ_h (.accSink, rest) :=
                  ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨rest.head?, .hash, rfl⟩)))))))))),
                    rfl, rfl, by simp only [τ_h, StackOp.toPush_stay_append_tail]⟩
                have he_ueh : evalRunConfig P.initConfig (ρ_u ++ (ρ_e ++ [τ_h])) = (.accSink, rest) := by
                  rw [← List.append_assoc, evalRunConfig_append, he_ue, evalRunConfig, evalRunConfig]
                  simp only [τ_h, StackOp.toPush_stay_append_tail]
                rcases hacc_run v' rest (ρ_u ++ (ρ_e ++ [τ_h])) he_ueh with ⟨ρ_a, hra, hntea, hla, hresa⟩
                have hres_eh : ∀ (k : ℕ) (hk : k < (ρ_e ++ [τ_h]).length) (ch : CounterSym),
                    ([CounterSym.hash])[(runLabel ((ρ_e ++ [τ_h]).take k)).length]? = some ch →
                    (ρ_e ++ [τ_h])[k]'hk = r ([] ++ ρ_u ++ (ρ_e ++ [τ_h]).take k) ch := by
                  intro k hk ch hch; by_cases hlt : k < ρ_e.length
                  · have htk : (ρ_e ++ [τ_h]).take k = ρ_e.take k := List.take_append_of_le_length (le_of_lt hlt)
                    have hlab0 : runLabel (ρ_e.take k) = [] := by
                      have h1 : runLabel (ρ_e.take k) ++ runLabel (ρ_e.drop k) = [] := by
                        rw [← runLabel_append, List.take_append_drop, hle]
                      exact (List.append_eq_nil_iff.mp h1).1
                    rw [htk, hlab0] at hch; simp at hch; subst hch
                    rw [List.getElem_append_left hlt, htk, List.nil_append]; exact hrese k hlt
                  · have hk_eq : k = ρ_e.length := by simp at hk; omega
                    subst hk_eq; have htk : (ρ_e ++ [τ_h]).take ρ_e.length = ρ_e := List.take_left
                    rw [htk, hle] at hch; simp at hch; subst hch
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_cons_zero, htk, List.nil_append]
                    unfold r pdaCnResolver; dsimp only; rw [he_ue]
                have h1 := followsResolver_append hnteu hlu hresu hres_eh
                have hnte1 : NoTrailingEps (ρ_u ++ (ρ_e ++ [τ_h])) :=
                  noTrailingEps_append_of_ne_nil (by simp)
                    (noTrailingEps_append_of_ne_nil (by simp) (noTrailingEps_singleton_some rfl))
                have h2 := followsResolver_append hnte1 (by simp [hlu, hle, τ_h]) h1
                  (by simpa only [List.nil_append] using hresa)
                have hnte_all : NoTrailingEps (ρ_u ++ (ρ_e ++ [τ_h]) ++ ρ_a) := by
                  cases h : ρ_a with
                  | nil => simpa [h] using hnte1
                  | cons _ _ => exact noTrailingEps_append_of_ne_nil (by simp) (h ▸ hntea)
                refine ⟨ρ_u ++ (ρ_e ++ [τ_h]) ++ ρ_a, (.accSink, rest),
                  (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
                    (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hru',
                      (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hre,
                        (PDA.isRunFrom_singleton _ _ _ _).mpr hst_h⟩⟩, hra⟩,
                  trivial, hnte_all, by simp [hlu, hle, τ_h, hla], ?_⟩
                intro k hk ch hch; simpa [List.append_assoc] using h2 k hk ch (by simpa [List.append_assoc] using hch)
  have hiff : ∀ w, P.Accepts w ↔ langCn n w := by
    intro w; constructor
    · rintro ⟨ρ, c_end, hr, rfl, hf⟩ heq_cw
      have hsp : splitLc hn .initDol (runLabel ρ) = some (counterWord n, [.hash]) :=
        (splitLc_initDol_iff hn _ _ _).mpr ⟨heq_cw, counterWord_inLc n⟩
      rcases hpush_sound ρ .initDol [] c_end (counterWord n) [.hash] hr hsp with ⟨ρ_v, hrv, hlv⟩
      have hex := hcheck_hash_sound ρ_v ((counterWord n).reverse.map symToStack) c_end
        (by simpa using hrv) hlv hf
      exact (inLc_stack_bad_iff hn (counterWord_inLc n)).mp hex rfl
    · intro hw; rcases hcomplete w hw with ⟨ρ, c_end, hr, hf, hfol⟩; exact ⟨ρ, c_end, hr, hfol.2.1, hf⟩
  exact ⟨fun w hw => hcomplete w ((hiff w).mp hw), hiff⟩

/-- **`Lemma 5.2` (`O(n)` HD-PDA Upper Bound for `C_n`, GJLZ24, `[GJLZ24-P2-4]`):**
For every `n ≥ 1`, `C_n` is recognized by an HD-PDA with `9n + 12` control states and `3` stack
symbols (`size = 9n + 15 = O(n)`). -/
theorem gjlz24_lemma_5_2 {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q CounterSym Γ),
      (∃ r : Resolver Q CounterSym Γ, IsResolver P r) ∧ (∀ w, P.Accepts w ↔ langCn n w) ∧
      Fintype.card Q = 9 * n + 12 ∧ Fintype.card Γ = 3 := by
  have hs := pdaCn_spec hn
  exact ⟨CnState n, CounterStack, inferInstance, inferInstance, inferInstance, inferInstance,
    pdaCn n hn, ⟨pdaCnResolver n hn, hs.1⟩, hs.2, card_cnState n,
    by rw [Fintype.card_congr CounterStack.equivFin3]; simp⟩

/-! ## Section 2: `O(log n)` PDA Upper Bound (`Lemma 5.5`), Exponential HD-PDA LB (`Lemma 5.6`), and `Theorem 5.1` -/

/-- The language `L_n = (0 + 1)^* 1 (0 + 1)^{n - 1}` of binary words whose `n`-th letter from the
end is `1` (`true`) (Section 5, Lemmas 5.5–5.6). -/
def langLn (n : ℕ) (w : List Bool) : Prop :=
  n ≤ w.length ∧ w[w.length - n]? = some true

/-- Characterization `langLn n w ↔ ∃ u v, w = u ++ [true] ++ v ∧ v.length = n - 1` for `n ≥ 1`. -/
theorem langLn_iff {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    langLn n w ↔ ∃ u v : List Bool, w = u ++ [true] ++ v ∧ v.length = n - 1 := by
  constructor
  · rintro ⟨hlen, hget⟩; have hlt : w.length - n < w.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    refine ⟨w.take (w.length - n), w.drop (w.length - n + 1), ?_, by simp; omega⟩
    have h1 := List.take_append_drop (w.length - n) w; rw [List.drop_eq_getElem_cons hlt, hget] at h1
    exact h1.symm.trans (by simp)
  · rintro ⟨u, v, rfl, hv⟩; refine ⟨by simp [hv]; omega, ?_⟩
    have hidx : (u ++ [true] ++ v).length - n = u.length := by simp [hv]; omega
    rw [hidx, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl

/-- Non-all-zero binary words of length `m` (`[GJLZ24-P2-2]`: excludes `0^m`, which has no prefix
in `L_n`). -/
abbrev NonZeroWords (m : ℕ) := { w : Fin m → Bool // ∃ i : Fin m, w i = true }

/-- Exact cardinality `Fintype.card (Fin m → Bool) = 2 ^ m`. -/
theorem card_fin_to_bool (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  induction m with
  | zero =>
      have heq : (Fin 0 → Bool) ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ i => Fin.elim0 i,
          left_inv := fun f => funext fun i => Fin.elim0 i, right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq]; simp
  | succ m ih =>
      have heq : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

/-- Exact cardinality `Fintype.card (NonZeroWords m) = 2 ^ m - 1`. -/
theorem card_nonZeroWords (m : ℕ) : Fintype.card (NonZeroWords m) = 2 ^ m - 1 := by
  classical
  have heq : NonZeroWords m ≃ { w : Fin m → Bool // w ≠ fun _ => false } :=
    { toFun := fun ⟨w, hex⟩ => ⟨w, fun h => by rcases hex with ⟨i, hi⟩; have := congrFun h i; simp [hi] at this⟩
      invFun := fun ⟨w, hne⟩ => ⟨w, by
        by_contra hall; push Not at hall
        exact hne (funext fun i => Bool.eq_false_iff.mpr (hall i))⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, card_fin_to_bool, Fintype.card_subtype_eq]

/-- Cyclic repetition of a period-`m` word `w` truncated to length `len`. -/
def repWord {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Bool) (len : ℕ) : List Bool :=
  List.ofFn fun i : Fin len => w ⟨i.1 % m, Nat.mod_lt _ hm⟩

/-- Length of `repWord hm w len` is `len`. -/
@[simp] theorem repWord_length {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Bool) (len : ℕ) :
    (repWord hm w len).length = len := by
  simp [repWord]

/-- Prefix property: `(repWord hm w len₂).take len₁ = repWord hm w len₁` for `len₁ ≤ len₂`. -/
theorem repWord_take {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Bool) {len₁ len₂ : ℕ} (hle : len₁ ≤ len₂) :
    (repWord hm w len₂).take len₁ = repWord hm w len₁ := by
  apply List.ext_getElem (by simp [hle])
  intro i hi _; simp [repWord]

/-- Rotational shift of `w : Fin m → Bool` by `shift : ℕ`. -/
def rotWord {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Bool) (shift : ℕ) : Fin m → Bool :=
  fun i => w ⟨(i.1 + shift) % m, Nat.mod_lt _ hm⟩

/-- **`Lemma 5.6` (Exponential HD-PDA Lower Bound for `L_n`, GJLZ24, `[GJLZ24-E3, P2-2]`):**
Every HD-PDA `P = (Q, Bool, Γ, ...)` recognizing `L_n` (`n ≥ 1`) satisfies
`2 ^ (n - 1) ≤ n * (|Q| * (|Γ| + 1))` (with `(n - 1) * |Q| * (|Γ| + 1) ≥ 2 ^ (n - 1)` for `n ≥ 3`
by step-splicing on the `2^(n-1) - 1` non-all-zero words of period `n - 1`, cleanly handling
post-letter `ε`-blocks). -/
theorem gjlz24_lemma_5_6 {n : ℕ} (hn : 1 ≤ n)
    {Q Γ : Type} [Fintype Q] [Fintype Γ] (P : PDA Q Bool Γ)
    (hHD : ∃ r : Resolver Q Bool Γ, IsResolver P r)
    (hL : ∀ w, P.Accepts w ↔ langLn n w) :
    2 ^ (n - 1) ≤ n * (Fintype.card Q * (Fintype.card Γ + 1)) := by
  classical
  -- Small cases `n = 1, 2`: `ε ∉ L_n` while `[true] ++ replicate (n - 1) false ∈ L_n`, so `|Q| ≥ 2`!
  have hQ_ge2 : 2 ≤ Fintype.card Q := by
    have hnot : ¬ P.Accepts [] := by rw [hL]; intro h; have h0 := h.1; simp at h0; omega
    have hacc : P.Accepts (true :: List.replicate (n - 1) false) := by
      rw [hL, langLn_iff hn]; exact ⟨[], List.replicate (n - 1) false, rfl, by simp⟩
    rcases hacc with ⟨ρ, c, hr, _, hf⟩
    have hne : c.1 ≠ P.qI := by intro h; apply hnot; exact ⟨[], P.initConfig, rfl, rfl, show P.final P.qI from h ▸ hf⟩
    have h2 : 2 ≤ ({P.qI, c.1} : Finset Q).card := by rw [Finset.card_pair hne.symm]
    exact h2.trans (Finset.card_le_univ _)
  by_cases hn3 : n < 3
  · have h1 : 1 ≤ Fintype.card Γ + 1 := Nat.succ_pos _
    have h2 : 2 ^ (n - 1) ≤ 2 := by
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
    have h3 : 2 ≤ n * (Fintype.card Q * (Fintype.card Γ + 1)) := by
      calc 2 = 1 * (2 * 1) := rfl
        _ ≤ n * (Fintype.card Q * (Fintype.card Γ + 1)) := Nat.mul_le_mul hn (Nat.mul_le_mul hQ_ge2 h1)
    omega
  have hm2 : 2 ≤ n - 1 := by omega
  let m := n - 1; have hm1 : 1 ≤ m := by omega
  rcases hHD with ⟨r, hr⟩
  -- Every prefix `repWord hm1 w.1 len` of `w : NonZeroWords m` extends to a word in `L_n`!
  have hpref_run : ∀ (w : NonZeroWords m) (len : ℕ),
      ∃ ρ c, P.IsRun ρ c ∧ FollowsResolver r (repWord hm1 w.1 len) ρ := by
    intro ⟨w, i₀, hi₀⟩ len; let M := (len / m + 3) * m + i₀.1 + 1
    have hle : len ≤ M := by
      have : len < (len / m + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hm1
      have : (len / m + 1) * m ≤ (len / m + 3) * m := Nat.mul_le_mul_right m (by omega); omega
    have h3m : 3 * m ≤ (len / m + 3) * m := Nat.mul_le_mul_right m (Nat.le_add_left 3 (len / m))
    have hmn : m + 1 = n := by dsimp only [m]; omega
    have haccM : P.Accepts (repWord hm1 w M) := by
      rw [hL]; refine ⟨by simp only [repWord_length, M]; omega, ?_⟩
      have hidx_lt : M - n < (repWord hm1 w M).length := by simp only [repWord_length, M]; omega
      rw [repWord_length, List.getElem?_eq_getElem hidx_lt, Option.some.injEq]; simp only [repWord, List.getElem_ofFn]
      have hmod : (M - n) % m = i₀.1 := by
        have hsub : M - n = i₀.1 + (len / m + 2) * m := by
          have hstep : (len / m + 3) * m = (len / m + 2) * m + m := by rw [Nat.succ_mul]
          dsimp only [M]; omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₀.2]
      exact congrArg w (Fin.ext hmod) |>.trans hi₀
    rcases hr (repWord hm1 w M) haccM with ⟨ρM, cM, hrM, _, hfolM⟩
    have hspM : repWord hm1 w M = repWord hm1 w len ++ (repWord hm1 w M).drop len := by
      rw [← repWord_take hm1 w hle, List.take_append_drop]
    rcases followsResolver_take_prefix (hspM ▸ hfolM) with ⟨k, _, hfol_k⟩
    rcases P.isRunFrom_take hrM k with ⟨c_k, hr_k, _⟩; exact ⟨ρM.take k, c_k, hr_k, hfol_k⟩
  -- Canonical resolver run on `repWord hm1 w.1 len` (unique by `followsResolver_unique`)!
  let runOf (w : NonZeroWords m) (len : ℕ) : List (PDATransition Q Bool Γ) := Classical.choose (hpref_run w len)
  have hrunOf_spec : ∀ w len,
      P.IsRun (runOf w len) (evalRunConfig P.initConfig (runOf w len)) ∧
      FollowsResolver r (repWord hm1 w.1 len) (runOf w len) := by
    intro w len; rcases Classical.choose_spec (hpref_run w len) with ⟨c, hrc, hfol⟩
    have heq := evalRunConfig_eq_of_isRunFrom hrc; exact ⟨heq ▸ hrc, hfol⟩
  have hrunOf_prefix : ∀ (w : NonZeroWords m) {a b : ℕ}, a ≤ b →
      runOf w a = (runOf w b).take (runOf w a).length ∧ (runOf w a).length ≤ (runOf w b).length := by
    intro w a b hab
    have hspb : repWord hm1 w.1 b = repWord hm1 w.1 a ++ (repWord hm1 w.1 b).drop a := by
      rw [← repWord_take hm1 w.1 hab, List.take_append_drop]
    rcases followsResolver_take_prefix (hspb ▸ (hrunOf_spec w b).2) with ⟨k, hkb, hfolk⟩
    have heq : runOf w a = (runOf w b).take k := followsResolver_unique (hrunOf_spec w a).2 hfolk
    have hlen : (runOf w a).length = k := by rw [heq, List.length_take_of_le hkb]
    exact ⟨hlen ▸ heq, hlen ▸ hkb⟩
  -- For each `w : NonZeroWords m`, pick a global-minimum-stack-height step after `≥ m` letters!
  have hstep_ex : ∀ w : NonZeroWords m, ∃ h : ℕ, ∃ len k, m ≤ len ∧ k ≤ (runOf w len).length ∧
      m ≤ (runLabel ((runOf w len).take k)).length ∧
      (evalRunConfig P.initConfig ((runOf w len).take k)).2.length = h := by
    intro w
    refine ⟨(evalRunConfig P.initConfig (runOf w m)).2.length, m, (runOf w m).length,
      le_refl m, le_refl _, ?_, by simp⟩
    simp [(hrunOf_spec w m).2.2.1]
  let hmin (w : NonZeroWords m) : ℕ := Nat.find (hstep_ex w)
  let mW (w : NonZeroWords m) : ℕ := Classical.choose (Nat.find_spec (hstep_ex w))
  let kW (w : NonZeroWords m) : ℕ := Classical.choose (Classical.choose_spec (Nat.find_spec (hstep_ex w)))
  have hstep_spec : ∀ w : NonZeroWords m,
      m ≤ mW w ∧ kW w ≤ (runOf w (mW w)).length ∧
      m ≤ (runLabel ((runOf w (mW w)).take (kW w))).length ∧
      (evalRunConfig P.initConfig ((runOf w (mW w)).take (kW w))).2.length = hmin w :=
    fun w => Classical.choose_spec (Classical.choose_spec (Nat.find_spec (hstep_ex w)))
  let ρStep (w : NonZeroWords m) := (runOf w (mW w)).take (kW w)
  let cStep (w : NonZeroWords m) := evalRunConfig P.initConfig (ρStep w)
  let lenStep (w : NonZeroWords m) := (runLabel (ρStep w)).length
  let modeOf (w : NonZeroWords m) : Q × Option Γ := ((cStep w).1, (cStep w).2.head?)
  let rotOf (w : NonZeroWords m) : Fin m → Bool := rotWord hm1 w.1 (lenStep w - m)
  -- Key splicing lemma: two words with the same step mode MUST be rotationally equivalent!
  have hmode_rot : ∀ w₀ w₁ : NonZeroWords m, modeOf w₀ = modeOf w₁ →
      ∃ shift : Fin m, w₁.1 = rotWord hm1 w₀.1 shift.1 := by
    intro w₀ w₁ hmode; by_contra hnotrot
    have hrot_ne : rotOf w₀ ≠ rotOf w₁ := by
      intro heq; apply hnotrot
      -- `rotOf w₀ = rotOf w₁` implies `w₁` is a rotation of `w₀`!
      let sh := (lenStep w₀ - m + (m - (lenStep w₁ - m) % m)) % m; refine ⟨⟨sh, Nat.mod_lt _ hm1⟩, funext fun i => ?_⟩
      have hi := congrFun heq ⟨(i.1 + (m - (lenStep w₁ - m) % m)) % m, Nat.mod_lt _ hm1⟩
      simp only [rotOf, rotWord] at hi ⊢
      have hL : ((i.1 + (m - (lenStep w₁ - m) % m)) % m + (lenStep w₁ - m)) % m = i.1 := by
        have hlt := Nat.mod_lt (lenStep w₁ - m) hm1
        calc ((i.1 + (m - (lenStep w₁ - m) % m)) % m + (lenStep w₁ - m)) % m
            = (i.1 + (m - (lenStep w₁ - m) % m) + (lenStep w₁ - m)) % m := Nat.mod_add_mod _ _ _
          _ = ((i.1 + (m - (lenStep w₁ - m) % m)) % m + (lenStep w₁ - m) % m) % m := Nat.add_mod _ _ _
          _ = (i.1 + (m - (lenStep w₁ - m) % m) + (lenStep w₁ - m) % m) % m := Nat.mod_add_mod _ _ _
          _ = (i.1 + m) % m := by congr 1; omega
          _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hR : ((i.1 + (m - (lenStep w₁ - m) % m)) % m + (lenStep w₀ - m)) % m = (i.1 + sh) % m := by
        simp only [sh]
        calc ((i.1 + (m - (lenStep w₁ - m) % m)) % m + (lenStep w₀ - m)) % m
            = (i.1 + (m - (lenStep w₁ - m) % m) + (lenStep w₀ - m)) % m := Nat.mod_add_mod _ _ _
          _ = (i.1 + (lenStep w₀ - m + (m - (lenStep w₁ - m) % m))) % m := by congr 1; omega
          _ = (i.1 + (lenStep w₀ - m + (m - (lenStep w₁ - m) % m)) % m) % m := (Nat.add_mod_mod _ _ _).symm
      rw [show (⟨_, _⟩ : Fin m) = i from Fin.ext hL] at hi; rw [← hi]; exact congrArg w₀.1 (Fin.ext hR)
    have hex_j : ∃ j : Fin m, rotOf w₀ j ≠ rotOf w₁ j := by
      by_contra hall; push Not at hall; exact hrot_ne (funext hall)
    rcases hex_j with ⟨j, hj⟩
    -- WLOG `rotOf w₀ j = false` and `rotOf w₁ j = true` (symmetric in `w₀, w₁`)!
    have hcontra : ∀ (u₀ u₁ : NonZeroWords m), modeOf u₀ = modeOf u₁ →
        rotOf u₀ j = false → rotOf u₁ j = true → False := by
      intro u₀ u₁ hmu hu0 hu1; let M₁ := lenStep u₁ + j.1 + 1; have hlen1_ge : m ≤ lenStep u₁ := (hstep_spec u₁).2.2.1
      have hlen0_ge : m ≤ lenStep u₀ := (hstep_spec u₀).2.2.1; have hM1_ge_m : m ≤ M₁ := by dsimp only [M₁]; omega
      have hρ1_pre : ρStep u₁ = (runOf u₁ M₁).take (kW u₁) ∧ kW u₁ ≤ (runOf u₁ M₁).length := by
        by_cases hle : mW u₁ ≤ M₁
        · rcases hrunOf_prefix u₁ hle with ⟨hp, hplen⟩
          have hk_le : kW u₁ ≤ (runOf u₁ M₁).length := (hstep_spec u₁).2.1.trans hplen
          exact ⟨by simp only [ρStep]; rw [hp, List.take_take, Nat.min_eq_left (hstep_spec u₁).2.1], hk_le⟩
        · have hle' : M₁ ≤ mW u₁ := by omega
          rcases hrunOf_prefix u₁ hle' with ⟨hp, hplen⟩
          have hlab_mono : ∀ (ρ : List (PDATransition Q Bool Γ)) {a b : ℕ}, a ≤ b →
              (runLabel (ρ.take a)).length ≤ (runLabel (ρ.take b)).length := by
            intro ρ a b hab; have htk : ρ.take a = (ρ.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
            rw [htk]; have hsp := List.take_append_drop a (ρ.take b)
            have h1 := congrArg (fun x => (runLabel x).length) hsp
            rw [runLabel_append, List.length_append] at h1; omega
          have hk_le : kW u₁ ≤ (runOf u₁ M₁).length := by
            by_contra hgt
            have h1 := hlab_mono (runOf u₁ (mW u₁)) (le_of_lt (Nat.lt_of_not_le hgt))
            rw [← hp, (hrunOf_spec u₁ M₁).2.2.1, repWord_length] at h1
            change M₁ ≤ lenStep u₁ at h1; dsimp only [M₁] at h1; omega
          exact ⟨by simp only [ρStep]; rw [hp, List.take_take, Nat.min_eq_left hk_le], hk_le⟩
      -- `repWord hm1 u₁.1 M₁ ∈ langLn n`, so `runOf u₁ M₁` ends in a final state!
      have hacc1 : P.Accepts (repWord hm1 u₁.1 M₁) := by
        rw [hL]; refine ⟨by simp only [repWord_length, M₁]; dsimp only [m] at hlen1_ge; omega, ?_⟩
        have hlt : M₁ - n < (repWord hm1 u₁.1 M₁).length := by
          simp only [repWord_length, M₁]; dsimp only [m] at hlen1_ge; omega
        rw [repWord_length, List.getElem?_eq_getElem hlt, Option.some.injEq]; simp only [repWord, List.getElem_ofFn]
        have hsub : M₁ - n = j.1 + (lenStep u₁ - m) := by dsimp only [M₁, m] at hlen1_ge ⊢; omega
        simpa [rotOf, rotWord, hsub] using hu1
      rcases hr (repWord hm1 u₁.1 M₁) hacc1 with ⟨ρacc, c_acc, hr_acc, hf_acc, hfol_acc⟩
      have hrun_eq : runOf u₁ M₁ = ρacc := followsResolver_unique (hrunOf_spec u₁ M₁).2 hfol_acc
      have hc_eq : evalRunConfig P.initConfig (runOf u₁ M₁) = c_acc := by
        rw [hrun_eq]; exact evalRunConfig_eq_of_isRunFrom hr_acc
      let ρ_suf := (runOf u₁ M₁).drop (kW u₁)
      have hsplit : runOf u₁ M₁ = ρStep u₁ ++ ρ_suf := by
        rw [hρ1_pre.1]; exact (List.take_append_drop (kW u₁) (runOf u₁ M₁)).symm
      have hrun_split := (PDA.isRunFrom_append _ _ _ _ _).mp (hsplit ▸ (hrunOf_spec u₁ M₁).1)
      rcases hrun_split with ⟨c_mid, hr_pre, hr_suf⟩
      have hcmid : c_mid = cStep u₁ := (evalRunConfig_eq_of_isRunFrom hr_pre).symm; subst hcmid
      -- Every prefix of `ρ_suf` has stack height `≥ (cStep u₁).2.length = hmin u₁`!
      have hmin_suf : ∀ t, t ≤ ρ_suf.length → ∀ c_t,
          P.IsRunFrom (cStep u₁) (ρ_suf.take t) c_t → (cStep u₁).2.length ≤ c_t.2.length := by
        intro t ht c_t hct
        have hfull : P.IsRun (ρStep u₁ ++ ρ_suf.take t) c_t :=
          (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨cStep u₁, hr_pre, hct⟩
        have htk : ρStep u₁ ++ ρ_suf.take t = (runOf u₁ M₁).take (kW u₁ + t) := by
          rw [hρ1_pre.1]; simp only [ρ_suf, List.take_add]
        have hkt_le : kW u₁ + t ≤ (runOf u₁ M₁).length := by simp only [ρ_suf, List.length_drop] at ht; omega
        have hlab_ge : m ≤ (runLabel ((runOf u₁ M₁).take (kW u₁ + t))).length := by
          rw [← htk, runLabel_append, List.length_append]
          change m ≤ lenStep u₁ + (runLabel (ρ_suf.take t)).length; omega
        have hct_eq : c_t = evalRunConfig P.initConfig ((runOf u₁ M₁).take (kW u₁ + t)) := by
          rw [← htk]; exact (evalRunConfig_eq_of_isRunFrom hfull).symm
        rw [hct_eq, (hstep_spec u₁).2.2.2]
        exact Nat.find_min' (hstep_ex u₁) ⟨M₁, kW u₁ + t, hM1_ge_m, hkt_le, hlab_ge, rfl⟩
      -- Splice `ρ_suf` onto `ρStep u₀` via `Remark 5.7` (`PDA.isRunFrom_step_splice`)!
      have hmu' : ((cStep u₀).1, (cStep u₀).2.head?) = ((cStep u₁).1, (cStep u₁).2.head?) := hmu
      rcases Prod.mk.inj hmu' with ⟨hmode_q, hmode_top⟩
      have hrun_suf' : P.IsRunFrom ((cStep u₀).1, (cStep u₁).2) ρ_suf
          (c_acc.1, (evalRunConfig P.initConfig (runOf u₁ M₁)).2) := by
        rw [hmode_q, ← hc_eq]; rw [← hsplit] at hr_suf; exact hr_suf
      rcases P.isRunFrom_step_splice hmode_top hrun_suf'
        (by simpa [hmode_q] using hmin_suf) with ⟨s₀', hr_spl⟩
      have hr0_pre : P.IsRun (ρStep u₀) (cStep u₀) := by
        rcases P.isRunFrom_take (hrunOf_spec u₀ (mW u₀)).1 (kW u₀) with ⟨c_k, hr_k, _⟩
        have heq : evalRunConfig P.initConfig (ρStep u₀) = c_k := evalRunConfig_eq_of_isRunFrom hr_k
        change P.IsRun (ρStep u₀) (evalRunConfig P.initConfig (ρStep u₀)); rw [heq]; exact hr_k
      have hr_comb : P.IsRun (ρStep u₀ ++ ρ_suf) (c_acc.1, s₀') :=
        (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨cStep u₀, hr0_pre, hr_spl⟩
      have hacc_bad : P.Accepts (runLabel (ρStep u₀ ++ ρ_suf)) := ⟨_, _, hr_comb, rfl, hf_acc⟩; rw [hL] at hacc_bad
      -- Compute the `n`-th bit from the end of `runLabel (ρStep u₀ ++ ρ_suf)`: it is `rotOf u₀ j = false`!
      have hlab0 : runLabel (ρStep u₀) = repWord hm1 u₀.1 (lenStep u₀) := by
        have hsp := List.take_append_drop (kW u₀) (runOf u₀ (mW u₀)); have h1 := congrArg runLabel hsp
        rw [runLabel_append, (hrunOf_spec u₀ (mW u₀)).2.2.1] at h1
        have hlen_le : lenStep u₀ ≤ mW u₀ := by
          have h2 := congrArg List.length h1; rw [List.length_append, repWord_length] at h2
          change lenStep u₀ + _ = mW u₀ at h2; omega
        have htk := congrArg (List.take (lenStep u₀)) h1
        rw [List.take_left, repWord_take hm1 u₀.1 hlen_le] at htk; exact htk
      have hlab_suf_len : (runLabel ρ_suf).length = j.1 + 1 := by
        have h1 := congrArg (fun x => (runLabel x).length) hsplit
        rw [runLabel_append, List.length_append, (hrunOf_spec u₁ M₁).2.2.1, repWord_length] at h1
        change M₁ = lenStep u₁ + (runLabel ρ_suf).length at h1; dsimp only [M₁] at h1; omega
      have hbad_get := hacc_bad.2
      rw [runLabel_append, List.length_append, hlab0, repWord_length, hlab_suf_len] at hbad_get
      have hidx_eq : lenStep u₀ + (j.1 + 1) - n = lenStep u₀ - m + j.1 := by dsimp only [m] at hlen0_ge ⊢; omega
      have hidx_lt : lenStep u₀ - m + j.1 < (repWord hm1 u₀.1 (lenStep u₀)).length := by
        rw [repWord_length]; have := j.2; omega
      rw [hidx_eq, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, Option.some.injEq] at hbad_get
      simp only [repWord, List.getElem_ofFn] at hbad_get
      have hcomm : (lenStep u₀ - m + j.1) % m = (j.1 + (lenStep u₀ - m)) % m := by congr 1; omega
      have hEq : rotOf u₀ j = true := by
        simp only [rotOf, rotWord]; exact (congrArg u₀.1 (Fin.ext hcomm.symm)).trans hbad_get
      rw [hu0] at hEq; exact Bool.noConfusion hEq
    cases h0 : rotOf w₀ j <;> cases h1 : rotOf w₁ j
    · exact absurd (h0.trans h1.symm) hj
    · exact hcontra w₀ w₁ hmode h0 h1
    · exact hcontra w₁ w₀ hmode.symm h1 h0
    · exact absurd (h0.trans h1.symm) hj
  -- Pigeonhole over fibers of `modeOf` (`{1^m}` has fiber size `≤ 1`, all other modes `≤ m`)!
  let all1 : NonZeroWords m := ⟨fun _ => true, ⟨⟨0, hm1⟩, rfl⟩⟩
  let fib (μ : Q × Option Γ) : Finset (NonZeroWords m) := Finset.univ.filter fun w => modeOf w = μ
  have hfib_all1 : (fib (modeOf all1)).card ≤ 1 := by
    have hsub : fib (modeOf all1) ⊆ {all1} := by
      intro w hw; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hmode_rot all1 w hw.symm with ⟨sh, hsh⟩; simp only [Finset.mem_singleton]
      exact Subtype.ext (funext fun i => by rw [hsh]; rfl)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hfib_other : ∀ μ : Q × Option Γ, (fib μ).card ≤ m := by
    intro μ; by_cases hne : (fib μ).Nonempty
    · rcases hne with ⟨w₀, hw₀⟩; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
      have hsub : (fib μ).image Subtype.val ⊆ Finset.univ.image (fun sh : Fin m => rotWord hm1 w₀.1 sh.1) := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hmode_rot w₀ w (hw₀.trans hw.symm) with ⟨sh, hsh⟩
        exact Finset.mem_image.mpr ⟨sh, Finset.mem_univ _, hsh.symm⟩
      calc (fib μ).card = ((fib μ).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.univ.image (fun sh : Fin m => rotWord hm1 w₀.1 sh.1)).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum : Fintype.card (NonZeroWords m) = ∑ μ : Q × Option Γ, (fib μ).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext w; simp [fib]
    · intro μ₁ _ μ₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hsum_le : ∑ μ : Q × Option Γ, (fib μ).card ≤
      1 + (Fintype.card (Q × Option Γ) - 1) * m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (modeOf all1))]
    have hrest : ∑ μ ∈ Finset.univ.erase (modeOf all1), (fib μ).card ≤
        (Finset.univ.erase (modeOf all1)).card * m := by
      calc ∑ μ ∈ Finset.univ.erase (modeOf all1), (fib μ).card
          ≤ ∑ _μ ∈ Finset.univ.erase (modeOf all1), m := Finset.sum_le_sum fun μ _ => hfib_other μ
        _ = (Finset.univ.erase (modeOf all1)).card * m := by simp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hrest; omega
  rw [card_nonZeroWords] at hsum; rw [Fintype.card_prod, Fintype.card_option] at hsum_le
  have hM_pos : 1 ≤ Fintype.card Q * (Fintype.card Γ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hm_bound : 2 ^ m ≤ m * (Fintype.card Q * (Fintype.card Γ + 1)) := by
    have h1 : (Fintype.card Q * (Fintype.card Γ + 1) - 1) * m + m = Fintype.card Q * (Fintype.card Γ + 1) * m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hM_pos]
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [Nat.mul_comm m]; omega
  exact hm_bound.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1))

/-! ## Section 3: Visibly Pushdown Automata and Self-Contained HD-NFA Myhill–Nerode Lower Bound -/

/-- Partition of a visibly pushdown alphabet into calls, returns, and internals (Section 6). -/
inductive VPASymKind where
  -- Call symbol: must push one stack symbol.
  | call : VPASymKind
  -- Return symbol: must pop one stack symbol (or leave `⊥` unchanged).
  | ret : VPASymKind
  -- Internal symbol: must leave the stack unchanged.
  | internal : VPASymKind
deriving DecidableEq, Repr

/-- A PDA `P` is a visibly pushdown automaton (`VPA`, Section 6) with respect to partition `part`
if it has no `ε`-transitions, pushes on calls, pops (or keeps `⊥`) on returns, and preserves the
stack on internals. -/
def PDA.IsVPA {Q α Γ : Type} (part : α → VPASymKind) (P : PDA Q α Γ) : Prop :=
  ∀ τ, P.trans τ → ∃ a : α, τ.lbl = some a ∧
    match part a with
    | .call => (∃ Z, τ.top = none ∧ τ.op = .pushBot Z) ∨ (∃ X Z, τ.top = some X ∧ τ.op = .push Z X)
    | .ret => (τ.top = none ∧ τ.op = .keepBot) ∨ (∃ X, τ.top = some X ∧ τ.op = .pop)
    | .internal => (τ.top = none ∧ τ.op = .keepBot) ∨ (∃ X, τ.top = some X ∧ τ.op = .rep X)

/-- A deterministic visibly pushdown automaton (`DVPA`). -/
def PDA.IsDVPA {Q α Γ : Type} (part : α → VPASymKind) (P : PDA Q α Γ) : Prop :=
  P.IsVPA part ∧ P.IsDeterministic

/-- A history-deterministic visibly pushdown automaton (`HD-VPA`). -/
def PDA.IsHDVPA {Q α Γ : Type} (part : α → VPASymKind) (P : PDA Q α Γ) : Prop :=
  P.IsVPA part ∧ ∃ r : Resolver Q α Γ, IsResolver P r

/-- Nondeterministic finite automaton (`ε`-free) over state type `S` and alphabet `α`. -/
structure HDNFA (S α : Type) where
  -- Initial control state.
  init : S
  -- Transition relation `trans s a s'`.
  trans : S → α → S → Prop
  -- Acceptance predicate.
  accept : S → Prop

/-- Reachability of `s'` from `s` on word `w` in an `HDNFA`. -/
def HDNFA.RunFrom {S α : Type} (A : HDNFA S α) : S → List α → S → Prop
  | s, [], s' => s = s'
  | s, a :: w, s' => ∃ s₁, A.trans s a s₁ ∧ A.RunFrom s₁ w s'

/-- Concatenation of `HDNFA.RunFrom` runs. -/
theorem HDNFA.runFrom_append {S α : Type} (A : HDNFA S α) {s s₁ s₂ : S} {u v : List α}
    (h1 : A.RunFrom s u s₁) (h2 : A.RunFrom s₁ v s₂) : A.RunFrom s (u ++ v) s₂ := by
  induction u generalizing s with
  | nil => subst h1; exact h2
  | cons a u ih => rcases h1 with ⟨s', hst, hr⟩; exact ⟨s', hst, ih hr⟩

/-- Language acceptance for `HDNFA`. -/
def HDNFA.Accepts {S α : Type} (A : HDNFA S α) (w : List α) : Prop :=
  ∃ s, A.RunFrom A.init w s ∧ A.accept s

/-- History-determinism of an `HDNFA` via a prefix-state resolver `f : List α → S` producing valid
accepting runs on all accepted words. -/
def HDNFA.IsHD {S α : Type} (A : HDNFA S α) : Prop :=
  ∃ f : List α → S, f [] = A.init ∧
    (∀ u a v, A.Accepts (u ++ a :: v) → A.trans (f u) a (f (u ++ [a]))) ∧
    (∀ w, A.Accepts w → A.accept (f w))

/-- Along any accepted word `u ++ w ++ suf`, an HD-NFA resolver `f` induces a valid run from `f u`
to `f (u ++ w)`. -/
theorem HDNFA.runFrom_prefix_of_isHD {S α : Type} {A : HDNFA S α} {f : List α → S}
    (hstep : ∀ u a v, A.Accepts (u ++ a :: v) → A.trans (f u) a (f (u ++ [a])))
    (u w suf : List α) (hacc : A.Accepts (u ++ w ++ suf)) : A.RunFrom (f u) w (f (u ++ w)) := by
  induction w generalizing u with
  | nil => simp [HDNFA.RunFrom]
  | cons a w ih =>
      have hacc' : A.Accepts (u ++ a :: (w ++ suf)) := by simpa [List.append_assoc] using hacc
      have hst : A.trans (f u) a (f (u ++ [a])) := hstep u a (w ++ suf) hacc'
      have htail : A.RunFrom (f (u ++ [a])) w (f (u ++ [a] ++ w)) :=
        ih (u ++ [a]) (by simpa [List.append_assoc] using hacc)
      exact ⟨f (u ++ [a]), hst, by simpa [List.append_assoc] using htail⟩

/-- **Self-Contained HD-NFA Myhill–Nerode Lower Bound (`[GJLZ24-E5]`, `0` `[BKS17]` black-box):**
If an `I`-indexed family of prefixes `pref : I → List α` are all extendable into `L(A)` and
pairwise Myhill–Nerode inequivalent for an HD-NFA `A`, then `Fintype.card I ≤ Fintype.card S`. -/
theorem hdNFA_myhill_nerode_lb {S α I : Type} [Fintype S] [Fintype I]
    (A : HDNFA S α) (hHD : A.IsHD) (pref : I → List α)
    (hext : ∀ i : I, ∃ suf, A.Accepts (pref i ++ suf))
    (hsep : ∀ i j : I, i ≠ j → ∃ suf,
      (A.Accepts (pref i ++ suf) ∧ ¬ A.Accepts (pref j ++ suf)) ∨
      (¬ A.Accepts (pref i ++ suf) ∧ A.Accepts (pref j ++ suf))) :
    Fintype.card I ≤ Fintype.card S := by
  rcases hHD with ⟨f, hinit, hstep, hacc⟩; refine Fintype.card_le_of_injective (fun i => f (pref i)) ?_
  intro i j hij; by_contra hne
  have hvalid : ∀ k : I, A.RunFrom A.init (pref k) (f (pref k)) := fun k => by
    rcases hext k with ⟨suf, hsuf⟩; have h1 := HDNFA.runFrom_prefix_of_isHD hstep [] (pref k) suf (by simpa using hsuf)
    simpa [hinit] using h1
  have hcontra : ∀ a b : I, f (pref a) = f (pref b) →
      ∀ suf, A.Accepts (pref a ++ suf) → ¬ A.Accepts (pref b ++ suf) → False := by
    intro a b hab suf ha hb
    have hr_suf : A.RunFrom (f (pref a)) suf (f (pref a ++ suf)) := by
      simpa using HDNFA.runFrom_prefix_of_isHD hstep (pref a) suf [] (by simpa using ha)
    exact hb ⟨f (pref a ++ suf), A.runFrom_append (hvalid b) (hab ▸ hr_suf), hacc _ ha⟩
  rcases hsep i j hne with ⟨suf, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
  · exact hcontra i j hij suf hi hj
  · exact hcontra j i hij.symm suf hj hi


/-! ## Section 2: `O(log n)` PDA Upper Bound (`Lemma 5.5`) and `Theorem 5.1` -/

/-- Value of an LSB-first binary bit-list (head = least significant bit). -/
def lsbVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbVal bs

/-- LSB-first `k`-bit representation of `m : ℕ`. -/
def lsbBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m => decide (m % 2 = 1) :: lsbBits k (m / 2)

/-- Length of `lsbBits k m` is `k`. -/
@[simp] theorem lsbBits_length (k m : ℕ) : (lsbBits k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [lsbBits, ih]

/-- `lsbVal (lsbBits k m) = m` whenever `m < 2 ^ k`. -/
theorem lsbVal_lsbBits (k m : ℕ) (hm : m < 2 ^ k) : lsbVal (lsbBits k m) = m := by
  induction k generalizing m with
  | zero => simp at hm; simp [hm, lsbBits, lsbVal]
  | succ k ih =>
      have hdiv : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
      simp only [lsbBits, lsbVal, ih (m / 2) hdiv]; by_cases hodd : m % 2 = 1 <;> simp [hodd] <;> omega

/-- Binary decrement identity: replacing `r` leading `0`s and a `1` by `r` `1`s and a `0`
decreases `lsbVal` by exactly `1`. -/
theorem lsbVal_dec (r : ℕ) (rest : List Bool) :
    lsbVal (List.replicate r true ++ false :: rest) + 1 =
    lsbVal (List.replicate r false ++ true :: rest) := by
  induction r with
  | zero => simp [lsbVal]; omega
  | succ r ih => simp [List.replicate_succ, lsbVal]; omega

/-- A bit-list has `lsbVal s = 0` iff every bit in `s` is `false`. -/
theorem lsbVal_eq_zero_iff (s : List Bool) : lsbVal s = 0 ↔ ∀ b ∈ s, b = false := by
  induction s with
  | nil => simp [lsbVal]
  | cons b bs ih => cases b <;> simp [lsbVal, ih]

/-- Any bit-list with `lsbVal s > 0` decomposes as `List.replicate r false ++ true :: rest`. -/
theorem lsbVal_pos_split {s : List Bool} (hpos : 0 < lsbVal s) :
    ∃ r rest, s = List.replicate r false ++ true :: rest := by
  induction s with
  | nil => simp [lsbVal] at hpos
  | cons b bs ih =>
      cases b with
      | true => exact ⟨0, bs, rfl⟩
      | false =>
          have hpos' : 0 < lsbVal bs := by simp [lsbVal] at hpos; omega
          rcases ih hpos' with ⟨r, rest, rfl⟩; exact ⟨r + 1, rest, by simp [List.replicate_succ]⟩

/-- Control states of the `O(log n)` PDA recognizing `L_n` for `n ≥ 2` (`k = log₂(n - 2) + 1`,
`3k + 3` states). -/
inductive LnState (k : ℕ) where
  -- Nondeterministically scan the prefix until guessing the `n`-th bit from the end.
  | guess : LnState k
  -- Push the `k`-bit binary representation of `n - 2` (MSB first so LSB sits on top).
  | pushInit (i : Fin k) : LnState k
  -- Ready to consume the next input bit and decrement the stack counter by `1`.
  | decReady : LnState k
  -- Popping trailing `0`-bits (`t + 1` zeros popped so far) to locate the lowest `1`-bit.
  | popZero (t : Fin k) : LnState k
  -- Pushing `t + 1` `1`-bits back after flipping the lowest `1`-bit to `0`.
  | pushOnes (t : Fin k) : LnState k
  -- Unique final state with no outgoing transitions (counter reached `0` on the final bit).
  | doneFinal : LnState k
deriving DecidableEq, Repr

/-- Equivalence `LnState k ≃ Fin 3 ⊕ Fin k ⊕ Fin k ⊕ Fin k`, proving `|LnState k| = 3k + 3`. -/
def LnState.equivSum (k : ℕ) : LnState k ≃ Fin 3 ⊕ Fin k ⊕ Fin k ⊕ Fin k where
  toFun
    | .guess => .inl 0 | .decReady => .inl 1 | .doneFinal => .inl 2
    | .pushInit i => .inr (.inl i) | .popZero t => .inr (.inr (.inl t))
    | .pushOnes t => .inr (.inr (.inr t))
  invFun
    | .inl ⟨0, _⟩ => .guess | .inl ⟨1, _⟩ => .decReady | .inl ⟨2, _⟩ => .doneFinal
    | .inr (.inl i) => .pushInit i | .inr (.inr (.inl t)) => .popZero t
    | .inr (.inr (.inr t)) => .pushOnes t
  left_inv q := by cases q <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | i | t | t
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    all_goals rfl

/-- Finite-type instance for `LnState k`. -/
instance LnState.instFintype (k : ℕ) : Fintype (LnState k) :=
  Fintype.ofEquiv _ (LnState.equivSum k).symm

/-- Exact state count `Fintype.card (LnState k) = 3 * k + 3`. -/
theorem card_lnState (k : ℕ) : Fintype.card (LnState k) = 3 * k + 3 := by
  rw [Fintype.card_congr (LnState.equivSum k)]; simp; omega

/-- Explicit `O(log n)` PDA recognizing `L_n` for `n ≥ 2` (`k = Nat.log 2 (n - 2) + 1`, `m = n - 2`,
stack alphabet `Bool` of size `2`, `3k + 3` states). -/
def pdaLnGe2 (n : ℕ) : PDA (LnState (Nat.log 2 (n - 2) + 1)) Bool Bool :=
  let k := Nat.log 2 (n - 2) + 1; let bits := lsbBits k (n - 2)
  { qI := .guess
    trans := fun τ =>
      (∃ b : Bool, τ = ⟨.guess, none, some b, .guess, .keepBot⟩) ∨
      (τ = ⟨.guess, none, some true, .pushInit ⟨0, Nat.zero_lt_succ _⟩, .keepBot⟩) ∨
      (∃ (i : Fin k) (top : Option Bool),
        let b := bits.getD (k - 1 - i.1) false
        let dst : LnState k := if h : i.1 + 1 < k then .pushInit ⟨i.1 + 1, h⟩ else .decReady
        τ = ⟨.pushInit i, top, none, dst, StackOp.pushOn top b⟩) ∨
      (∃ b : Bool, τ = ⟨.decReady, none, some b, .doneFinal, .keepBot⟩) ∨
      (∃ b : Bool, τ = ⟨.decReady, some true, some b, .decReady, .rep false⟩) ∨
      (∃ b : Bool, τ = ⟨.decReady, some false, some b, .popZero ⟨0, Nat.zero_lt_succ _⟩, .pop⟩) ∨
      (∃ t : Fin k, τ = ⟨.popZero t, none, none, .doneFinal, .keepBot⟩) ∨
      (∃ (t : Fin k) (ht : t.1 + 1 < k),
        τ = ⟨.popZero t, some false, none, .popZero ⟨t.1 + 1, ht⟩, .pop⟩) ∨
      (∃ t : Fin k, τ = ⟨.popZero t, some true, none, .pushOnes t, .rep false⟩) ∨
      (∃ (t : Fin k) (top : Option Bool),
        let dst : LnState k := if h : 0 < t.1 then .pushOnes ⟨t.1 - 1, by omega⟩ else .decReady
        τ = ⟨.pushOnes t, top, none, dst, StackOp.pushOn top true⟩)
    wf := by
      intro τ hτ
      rcases hτ with ⟨_, rfl⟩ | rfl | ⟨_, top, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, top, rfl⟩
      all_goals first | exact trivial | exact StackOp.compat_pushOn top _
    final | .doneFinal => True | _ => False }

/-- Correctness of `pdaLnGe2 n` for all `n ≥ 2`. -/
theorem pdaLnGe2_accepts {n : ℕ} (hn : 2 ≤ n) (w : List Bool) :
    (pdaLnGe2 n).Accepts w ↔ langLn n w := by
  let k := Nat.log 2 (n - 2) + 1; let bits := lsbBits k (n - 2); let P := pdaLnGe2 n
  have hbits_len : bits.length = k := lsbBits_length k (n - 2)
  have hbits_val : lsbVal bits = n - 2 := lsbVal_lsbBits k (n - 2) (Nat.lt_pow_succ_log_self (by omega) _)
  -- Generic 1-step equivalence for deterministic `ε`-steps from non-final configurations.
  have hdet_eps : ∀ {c c₁ : Config (LnState k) Bool} {τ : PDATransition (LnState k) Bool Bool}
      (hst : P.step c τ c₁) (hlbl : τ.lbl = none) (hnotf : ¬ P.final c.1)
      (huniq : ∀ τ' c₁', P.step c τ' c₁' → τ'.lbl = none ∧ c₁' = c₁) (v : List Bool),
      (∃ ρ c', P.IsRunFrom c ρ c' ∧ runLabel ρ = v ∧ P.final c'.1) ↔
      (∃ ρ c', P.IsRunFrom c₁ ρ c' ∧ runLabel ρ = v ∧ P.final c'.1) := by
    intro c c₁ τ hst hlbl hnotf huniq v; constructor
    · rintro ⟨ρ, c', hr, hl, hf⟩; cases ρ with
      | nil => simp only [PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact False.elim (hnotf hf)
      | cons τ' ρ' =>
          rcases hr with ⟨c₁', hst', htl⟩; rcases huniq τ' c₁' hst' with ⟨hl', rfl⟩
          exact ⟨ρ', c', htl, by simpa [runLabel, hl'] using hl, hf⟩
    · rintro ⟨ρ, c', hr, hl, hf⟩; exact ⟨τ :: ρ, c', ⟨_, hst, hr⟩, by simpa [runLabel, hlbl] using hl, hf⟩
  -- Unified transition-uniqueness dispatcher for all deterministic non-`guess` states of `pdaLnGe2`.
  have hno_step_done : ∀ s τ c₁, ¬ P.step (.doneFinal, s) τ c₁ := fun s τ c₁ h => by
    rcases h.1 with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    all_goals (have h0 := h.2.1; cases h0)
  have hdone : ∀ (s v : List Bool),
      (∃ ρ c, P.IsRunFrom (.doneFinal, s) ρ c ∧ runLabel ρ = v ∧ P.final c.1) ↔ v = [] := by
    intro s v; constructor
    · rintro ⟨ρ, c, hr, hl, _⟩
      cases ρ with
      | nil => exact hl.symm
      | cons τ' _ => rcases hr with ⟨_, hst', _⟩; exact absurd hst' (hno_step_done _ _ _)
    · rintro rfl; exact ⟨[], (.doneFinal, s), rfl, rfl, trivial⟩
  have huniq_pushOnes : ∀ (t : Fin k) (s : List Bool) (τ' c₁'), P.step (.pushOnes t, s) τ' c₁' →
      τ'.lbl = none ∧ c₁' = (if h : 0 < t.1 then .pushOnes ⟨t.1 - 1, by omega⟩ else .decReady, true :: s) := by
    intro t s τ' c₁' hst'
    rcases hst'.1 with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, top', rfl⟩
    all_goals try (have h0 := hst'.2.1; cases h0)
    have h0 := hst'.2.1; cases h0; have htop : top' = s.head? := hst'.2.2.1
    exact ⟨rfl, by simpa [htop] using hst'.2.2.2⟩
  have hpushOnes : ∀ (tval : ℕ) (ht : tval < k) (s v : List Bool),
      (∃ ρ c, P.IsRunFrom (.pushOnes ⟨tval, ht⟩, s) ρ c ∧ runLabel ρ = v ∧ P.final c.1) ↔
      (∃ ρ c, P.IsRunFrom (.decReady, List.replicate (tval + 1) true ++ s) ρ c ∧
        runLabel ρ = v ∧ P.final c.1) := by
    intro tval; induction tval with
    | zero =>
        intro ht s v
        let τ : PDATransition (LnState k) Bool Bool :=
          ⟨.pushOnes ⟨0, ht⟩, s.head?, none, .decReady, StackOp.pushOn s.head? true⟩
        have hst : P.step (.pushOnes ⟨0, ht⟩, s) τ (.decReady, true :: s) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨⟨0, ht⟩, s.head?, by simp [τ]⟩)))))))), rfl, rfl, by simp [τ]⟩
        exact hdet_eps hst rfl (fun h => h) (fun τ' c₁' h => by simpa using huniq_pushOnes ⟨0, ht⟩ s τ' c₁' h) v
    | succ tval ih =>
        intro ht s v
        let τ : PDATransition (LnState k) Bool Bool :=
          ⟨.pushOnes ⟨tval + 1, ht⟩, s.head?, none, .pushOnes ⟨tval, by omega⟩, StackOp.pushOn s.head? true⟩
        have hst : P.step (.pushOnes ⟨tval + 1, ht⟩, s) τ (.pushOnes ⟨tval, by omega⟩, true :: s) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨⟨tval + 1, ht⟩, s.head?, by simp [τ]⟩)))))))), rfl, rfl, by simp [τ]⟩
        rw [hdet_eps hst rfl (fun h => h) (fun τ' c₁' h => by simpa using huniq_pushOnes ⟨tval + 1, ht⟩ s τ' c₁' h) v,
          ih (by omega) (true :: s) v]
        simp [List.replicate_succ']
  have huniq_popZero : ∀ (t : Fin k) (s : List Bool) (τ' c₁'), P.step (.popZero t, s) τ' c₁' →
      τ'.lbl = none ∧
      (s = [] → c₁' = (.doneFinal, [])) ∧
      (∀ s', s = false :: s' → ∃ ht : t.1 + 1 < k, c₁' = (.popZero ⟨t.1 + 1, ht⟩, s')) ∧
      (∀ s', s = true :: s' → c₁' = (.pushOnes t, false :: s')) := by
    intro t s τ' c₁' hst'
    rcases hst'.1 with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, ht, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    all_goals try (have h0 := hst'.2.1; cases h0)
    · have h0 := hst'.2.1; cases h0
      exact ⟨rfl, fun hs => by simpa [hs, StackOp.toPush] using hst'.2.2.2,
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h),
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h)⟩
    · have h0 := hst'.2.1; cases h0
      exact ⟨rfl, fun hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h),
        fun s' hs => ⟨ht, by simpa [hs, StackOp.toPush] using hst'.2.2.2⟩,
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; simp at h)⟩
    · have h0 := hst'.2.1; cases h0
      exact ⟨rfl, fun hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h),
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; simp at h),
        fun s' hs => by simpa [hs, StackOp.toPush] using hst'.2.2.2⟩
  have hpop_all0 : ∀ (r : ℕ) (t : Fin k), r + t.1 < k → ∀ v : List Bool,
      (∃ ρ c, P.IsRunFrom (.popZero t, List.replicate r false) ρ c ∧ runLabel ρ = v ∧ P.final c.1) ↔
      v = [] := by
    intro r; induction r with
    | zero =>
        intro t _ v
        have hst : P.step (.popZero t, []) ⟨.popZero t, none, none, .doneFinal, .keepBot⟩ (.doneFinal, []) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))), rfl, rfl, rfl⟩
        rw [List.replicate_zero, hdet_eps hst rfl (fun h => h)
          (fun τ' c₁' h => let u := huniq_popZero t [] τ' c₁' h; ⟨u.1, u.2.1 rfl⟩) v, hdone]
    | succ r ih =>
        intro t hrt v; have ht1 : t.1 + 1 < k := by omega
        have hst : P.step (.popZero t, false :: List.replicate r false)
            ⟨.popZero t, some false, none, .popZero ⟨t.1 + 1, ht1⟩, .pop⟩
            (.popZero ⟨t.1 + 1, ht1⟩, List.replicate r false) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, rfl⟩))))))), rfl, rfl, rfl⟩
        rw [List.replicate_succ, hdet_eps hst rfl (fun h => h)
          (fun τ' c₁' h => let u := huniq_popZero t _ τ' c₁' h; ⟨u.1, (u.2.2.1 _ rfl).2⟩) v,
          ih ⟨t.1 + 1, ht1⟩ (by dsimp; omega) v]
  have hpop_pos : ∀ (r : ℕ) (t : Fin k), r + t.1 < k → ∀ (rest v : List Bool),
      (∃ ρ c, P.IsRunFrom (.popZero t, List.replicate r false ++ true :: rest) ρ c ∧
        runLabel ρ = v ∧ P.final c.1) ↔
      (∃ ρ c, P.IsRunFrom (.decReady, List.replicate (r + t.1 + 1) true ++ false :: rest) ρ c ∧
        runLabel ρ = v ∧ P.final c.1) := by
    intro r; induction r with
    | zero =>
        intro t _ rest v
        have hst : P.step (.popZero t, true :: rest)
            ⟨.popZero t, some true, none, .pushOnes t, .rep false⟩ (.pushOnes t, false :: rest) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))))), rfl, rfl, rfl⟩
        rw [List.replicate_zero, List.nil_append, hdet_eps hst rfl (fun h => h)
          (fun τ' c₁' h => let u := huniq_popZero t _ τ' c₁' h; ⟨u.1, u.2.2.2 _ rfl⟩) v,
          hpushOnes t.1 t.2 (false :: rest) v]
        simp
    | succ r ih =>
        intro t hrt rest v; have ht1 : t.1 + 1 < k := by omega
        have hst : P.step (.popZero t, false :: (List.replicate r false ++ true :: rest))
            ⟨.popZero t, some false, none, .popZero ⟨t.1 + 1, ht1⟩, .pop⟩
            (.popZero ⟨t.1 + 1, ht1⟩, List.replicate r false ++ true :: rest) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, rfl⟩))))))), rfl, rfl, rfl⟩
        rw [List.replicate_succ, List.cons_append, hdet_eps hst rfl (fun h => h)
          (fun τ' c₁' h => let u := huniq_popZero t _ τ' c₁' h; ⟨u.1, (u.2.2.1 _ rfl).2⟩) v,
          ih ⟨t.1 + 1, ht1⟩ (by dsimp; omega) rest v]
        simp only [Nat.add_assoc, Nat.add_comm 1 t.1]
  have huniq_decReady : ∀ (s : List Bool) (τ' c₁'), P.step (.decReady, s) τ' c₁' →
      (∃ b', τ'.lbl = some b') ∧
      (s = [] → c₁' = (.doneFinal, [])) ∧
      (∀ s', s = true :: s' → c₁' = (.decReady, false :: s')) ∧
      (∀ s', s = false :: s' → c₁' = (.popZero ⟨0, Nat.zero_lt_succ _⟩, s')) := by
    intro s τ' c₁' hst'
    rcases hst'.1 with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨b', rfl⟩ | ⟨b', rfl⟩ | ⟨b', rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    all_goals try (have h0 := hst'.2.1; cases h0)
    · exact ⟨⟨b', rfl⟩, fun hs => by simpa [hs, StackOp.toPush] using hst'.2.2.2,
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h),
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h)⟩
    · exact ⟨⟨b', rfl⟩, fun hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h),
        fun s' hs => by simpa [hs, StackOp.toPush] using hst'.2.2.2,
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; simp at h)⟩
    · exact ⟨⟨b', rfl⟩, fun hs => (by have h := hst'.2.2.1; rw [hs] at h; cases h),
        fun s' hs => (by have h := hst'.2.2.1; rw [hs] at h; simp at h),
        fun s' hs => by simpa [hs, StackOp.toPush] using hst'.2.2.2⟩
  have hdec_step : ∀ {s s₁ : List Bool} {q₁ : LnState k} {b : Bool} {τ : PDATransition (LnState k) Bool Bool}
      (hst : P.step (.decReady, s) τ (q₁, s₁)) (hlbl : τ.lbl = some b)
      (huniq : ∀ τ' c₁', P.step (.decReady, s) τ' c₁' → (∃ b', τ'.lbl = some b') ∧ c₁' = (q₁, s₁))
      (v' : List Bool),
      (∃ ρ c, P.IsRunFrom (.decReady, s) ρ c ∧ runLabel ρ = b :: v' ∧ P.final c.1) ↔
      (∃ ρ c, P.IsRunFrom (q₁, s₁) ρ c ∧ runLabel ρ = v' ∧ P.final c.1) := by
    intro s s₁ q₁ b τ hst hlbl huniq v'; constructor
    · rintro ⟨ρ, c, hr, hl, hf⟩; cases ρ with
      | nil => simp only [PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact False.elim hf
      | cons τ' ρ' =>
          rcases hr with ⟨c₁', hst', htl⟩; rcases huniq τ' c₁' hst' with ⟨⟨b', hb'⟩, rfl⟩
          rw [runLabel_cons_some _ _ b' hb'] at hl; exact ⟨ρ', c, htl, (List.cons.inj hl).2, hf⟩
    · rintro ⟨ρ, c, hr, hl, hf⟩; exact ⟨τ :: ρ, c, ⟨_, hst, hr⟩, by rw [runLabel_cons_some _ _ b hlbl, hl], hf⟩
  have hdec_nil : ∀ s : List Bool, ¬ ∃ ρ c, P.IsRunFrom (.decReady, s) ρ c ∧ runLabel ρ = [] ∧ P.final c.1 := by
    intro s ⟨ρ, c, hr, hl, hf⟩; cases ρ with
    | nil => simp only [PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact False.elim hf
    | cons τ' _ =>
        rcases hr with ⟨_, hst', _⟩; rcases (huniq_decReady s τ' _ hst').1 with ⟨b', hb'⟩; simp [runLabel, hb'] at hl
  have hdec : ∀ (cval : ℕ) (s v : List Bool), s.length ≤ k → lsbVal s = cval →
      ((∃ ρ c, P.IsRunFrom (.decReady, s) ρ c ∧ runLabel ρ = v ∧ P.final c.1) ↔
        v.length = cval + 1) := by
    intro cval; induction cval with
    | zero =>
        intro s v hsl hval; cases v with
        | nil => simp only [List.length_nil, Nat.zero_ne_add_one, iff_false]; exact hdec_nil _
        | cons b v' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff]; cases hs : s with
            | nil =>
                have hst : P.step (.decReady, []) ⟨.decReady, none, some b, .doneFinal, .keepBot⟩ (.doneFinal, []) :=
                  ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))), rfl, rfl, rfl⟩
                rw [hdec_step hst rfl (fun τ' c₁' h => let u := huniq_decReady [] τ' c₁' h; ⟨u.1, u.2.1 rfl⟩) v', hdone]
            | cons x s' =>
                have hx : x = false := (lsbVal_eq_zero_iff (x :: s')).mp (hs ▸ hval) x List.mem_cons_self; subst hx
                have hs'0 : s' = List.replicate s'.length false := by
                  apply List.ext_getElem (by simp)
                  intro i hi _; simp [(lsbVal_eq_zero_iff (false :: s')).mp (hs ▸ hval) _
                    (List.mem_cons_of_mem _ (List.getElem_mem hi))]
                have hs'lt : s'.length + 0 < k := by rw [hs] at hsl; simp at hsl; omega
                have hst : P.step (.decReady, false :: s')
                    ⟨.decReady, some false, some b, .popZero ⟨0, Nat.zero_lt_succ _⟩, .pop⟩
                    (.popZero ⟨0, Nat.zero_lt_succ _⟩, s') :=
                  ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))))), rfl, rfl, rfl⟩
                rw [hdec_step hst rfl
                  (fun τ' c₁' h => let u := huniq_decReady _ τ' c₁' h; ⟨u.1, u.2.2.2 _ rfl⟩) v', hs'0]
                exact hpop_all0 s'.length ⟨0, Nat.zero_lt_succ _⟩ hs'lt v'
    | succ cval ih =>
        intro s v hsl hval; rcases lsbVal_pos_split (by omega : 0 < lsbVal s) with ⟨r, rest, rfl⟩; cases v with
        | nil => simp only [List.length_nil, Nat.zero_ne_add_one, iff_false]; exact hdec_nil _
        | cons b v' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff]
            have hdec_val : lsbVal (List.replicate r true ++ false :: rest) = cval := by
              have := lsbVal_dec r rest; omega
            have hdec_len : (List.replicate r true ++ false :: rest).length ≤ k := by
              simp only [List.length_append, List.length_replicate, List.length_cons] at hsl ⊢; omega
            cases r with
            | zero =>
                have hst : P.step (.decReady, true :: rest)
                    ⟨.decReady, some true, some b, .decReady, .rep false⟩ (.decReady, false :: rest) :=
                  ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))), rfl, rfl, rfl⟩
                rw [List.replicate_zero, List.nil_append, hdec_step hst rfl
                  (fun τ' c₁' h => let u := huniq_decReady _ τ' c₁' h; ⟨u.1, u.2.2.1 _ rfl⟩) v']
                exact ih (false :: rest) v' hdec_len hdec_val
            | succ r' =>
                have hr'k : r' + 0 < k := by simp at hsl; omega
                have hst : P.step (.decReady, false :: (List.replicate r' false ++ true :: rest))
                    ⟨.decReady, some false, some b, .popZero ⟨0, Nat.zero_lt_succ _⟩, .pop⟩
                    (.popZero ⟨0, Nat.zero_lt_succ _⟩, List.replicate r' false ++ true :: rest) :=
                  ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))))), rfl, rfl, rfl⟩
                rw [List.replicate_succ, List.cons_append, hdec_step hst rfl
                  (fun τ' c₁' h => let u := huniq_decReady _ τ' c₁' h; ⟨u.1, u.2.2.2 _ rfl⟩) v',
                  hpop_pos r' ⟨0, Nat.zero_lt_succ _⟩ hr'k rest v']
                simpa using ih (List.replicate (r' + 1) true ++ false :: rest) v' hdec_len hdec_val
  have huniq_pushInit : ∀ (i : Fin k) (s : List Bool) (τ' c₁'), P.step (.pushInit i, s) τ' c₁' →
      τ'.lbl = none ∧
      c₁' = (if h : i.1 + 1 < k then .pushInit ⟨i.1 + 1, h⟩ else .decReady,
        bits.getD (k - 1 - i.1) false :: s) := by
    intro i s τ' c₁' hst'
    rcases hst'.1 with ⟨_, rfl⟩ | rfl | ⟨_, top', rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    all_goals try (have h0 := hst'.2.1; cases h0)
    have h0 := hst'.2.1; cases h0; have htop : top' = s.head? := hst'.2.2.1
    exact ⟨rfl, by dsimp only [k, bits]; simpa [htop] using hst'.2.2.2⟩
  have hpushInit : ∀ (rem : ℕ) (i : Fin k), k - i.1 = rem → ∀ v : List Bool,
      (∃ ρ c, P.IsRunFrom (.pushInit i, bits.drop (k - i.1)) ρ c ∧ runLabel ρ = v ∧ P.final c.1) ↔
      (∃ ρ c, P.IsRunFrom (.decReady, bits) ρ c ∧ runLabel ρ = v ∧ P.final c.1) := by
    intro rem; induction rem with
    | zero => intro i hrem; omega
    | succ rem ih =>
        intro i hrem v; have hidx : k - 1 - i.1 < bits.length := by rw [hbits_len]; omega
        have hcons : bits.getD (k - 1 - i.1) false :: bits.drop (k - i.1) = bits.drop (k - (i.1 + 1)) := by
          have hgd : bits.getD (k - 1 - i.1) false = bits[k - 1 - i.1]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          have hidx' : k - (i.1 + 1) < bits.length := by rw [hbits_len]; omega
          have hge : bits[k - 1 - i.1]'hidx = bits[k - (i.1 + 1)]'hidx' := by congr 1; omega
          have heq2 : k - i.1 = k - (i.1 + 1) + 1 := by omega
          rw [hgd, hge, heq2, ← List.drop_eq_getElem_cons hidx']
        by_cases hlt : i.1 + 1 < k
        · let τ : PDATransition (LnState k) Bool Bool :=
            ⟨.pushInit i, (bits.drop (k - i.1)).head?, none, .pushInit ⟨i.1 + 1, hlt⟩,
              StackOp.pushOn (bits.drop (k - i.1)).head? (bits.getD (k - 1 - i.1) false)⟩
          have hst : P.step (.pushInit i, bits.drop (k - i.1)) τ
              (.pushInit ⟨i.1 + 1, hlt⟩, bits.drop (k - (i.1 + 1))) :=
            ⟨Or.inr (Or.inr (Or.inl ⟨i, (bits.drop (k - i.1)).head?, by
              have hlt' : i.1 + 1 < Nat.log 2 (n - 2) + 1 := hlt
              dsimp only [τ, k, bits]; simp only [hlt', ↓reduceDIte]⟩)),
              rfl, rfl, by simp only [τ, StackOp.toPush_pushOn_append_tail, hcons]⟩
          rw [hdet_eps hst rfl (fun h => h) (fun τ' c₁' h => by
            have hu := huniq_pushInit i (bits.drop (k - i.1)) τ' c₁' h
            simp only [hlt, ↓reduceDIte, hcons] at hu; exact hu) v,
            ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega) v]
        · have h0 : k - (i.1 + 1) = 0 := by omega
          let τ : PDATransition (LnState k) Bool Bool :=
            ⟨.pushInit i, (bits.drop (k - i.1)).head?, none, .decReady,
              StackOp.pushOn (bits.drop (k - i.1)).head? (bits.getD (k - 1 - i.1) false)⟩
          have hst : P.step (.pushInit i, bits.drop (k - i.1)) τ (.decReady, bits) :=
            ⟨Or.inr (Or.inr (Or.inl ⟨i, (bits.drop (k - i.1)).head?, by
              have hlt' : ¬ i.1 + 1 < Nat.log 2 (n - 2) + 1 := hlt
              dsimp only [τ, k, bits]; simp only [hlt', ↓reduceDIte]⟩)),
              rfl, rfl, by simp only [τ, StackOp.toPush_pushOn_append_tail, hcons, h0, List.drop_zero]⟩
          exact hdet_eps hst rfl (fun h => h) (fun τ' c₁' h => by
            have hu := huniq_pushInit i (bits.drop (k - i.1)) τ' c₁' h
            simp only [hlt, ↓reduceDIte, hcons, h0, List.drop_zero] at hu; exact hu) v
  -- Step 5: Combine with `guess` phase!
  rw [langLn_iff (by omega)]
  have hguess : ∀ (u : List Bool),
      (∃ ρ c, P.IsRunFrom (.guess, []) ρ c ∧ runLabel ρ = u ∧ P.final c.1) ↔
      (∃ u₁ v, u = u₁ ++ [true] ++ v ∧ v.length = n - 1) := by
    intro u; induction u with
    | nil =>
        constructor
        · rintro ⟨ρ, c, hr, hl, hf⟩; cases ρ with
          | nil => simp only [PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact False.elim hf
          | cons τ' _ =>
              rcases hr with ⟨_, hst', _⟩
              rcases hst'.1 with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
              all_goals try (have h := hst'.2.1; cases h)
              all_goals (simp [runLabel] at hl)
        · rintro ⟨u₁, _, h, _⟩; cases u₁ <;> simp at h
    | cons a u' ih =>
        constructor
        · rintro ⟨ρ, c, hr, hl, hf⟩; cases ρ with
          | nil => simp only [PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact False.elim hf
          | cons τ' ρ' =>
              rcases hr with ⟨c₁, hst', htl⟩
              rcases hst'.1 with ⟨b', rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
              all_goals try (have h := hst'.2.1; cases h)
              · have hc1 : c₁ = (.guess, []) := hst'.2.2.2; rw [runLabel_cons_some _ _ b' rfl] at hl
                rcases List.cons.inj hl with ⟨_, hl2⟩; rcases ih.mp ⟨ρ', c, hc1 ▸ htl, hl2, hf⟩ with ⟨u₁, v, hu', hv⟩
                exact ⟨a :: u₁, v, by simp [hu'], hv⟩
              · have hc1 : c₁ = (.pushInit ⟨0, Nat.zero_lt_succ _⟩, []) := hst'.2.2.2
                rw [runLabel_cons_some _ _ true rfl] at hl; rcases List.cons.inj hl with ⟨hl1, hl2⟩
                have hdrop0 : bits.drop (k - 0) = [] := by simp [hbits_len]
                have h1 := (hpushInit k ⟨0, Nat.zero_lt_succ _⟩ (Nat.sub_zero k) u').mp
                  ⟨ρ', c, hdrop0.symm ▸ hc1 ▸ htl, hl2, hf⟩
                have hlen := (hdec (n - 2) bits u' (le_of_eq hbits_len) hbits_val).mp h1
                have hn21 : n - 2 + 1 = n - 1 := by
                  have := Nat.sub_add_cancel hn; have := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hn); omega
                exact ⟨[], u', by simp [hl1], hlen.trans hn21⟩
        · rintro ⟨u₁, v, heq, hv⟩; cases u₁ with
          | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨ha, hu'⟩; subst ha; subst hu'
              have hn21 : n - 1 = n - 2 + 1 := by
                have := Nat.sub_add_cancel hn; have := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hn); omega
              have h1 := (hdec (n - 2) bits u' (le_of_eq hbits_len) hbits_val).mpr (hv.trans hn21)
              have hdrop0 : bits.drop (k - 0) = [] := by simp [hbits_len]
              rcases (hpushInit k ⟨0, Nat.zero_lt_succ _⟩ (Nat.sub_zero k) u').mpr h1 with ⟨ρ, c, hr, hl, hf⟩
              have hr0 : P.IsRunFrom (.pushInit ⟨0, Nat.zero_lt_succ _⟩, []) ρ c := by rwa [hdrop0] at hr
              have hst0 : P.step (.guess, [])
                  ⟨.guess, none, some true, .pushInit ⟨0, Nat.zero_lt_succ _⟩, .keepBot⟩
                  (.pushInit ⟨0, Nat.zero_lt_succ _⟩, []) :=
                ⟨Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
              exact ⟨⟨.guess, none, some true, .pushInit ⟨0, Nat.zero_lt_succ _⟩, .keepBot⟩ :: ρ, c,
                ⟨_, hst0, hr0⟩, by rw [runLabel_cons_some _ _ true rfl, hl], hf⟩
          | cons x u₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨ha, hu'⟩; subst ha; subst hu'
              rcases ih.mpr ⟨u₁', v, rfl, hv⟩ with ⟨ρ, c, hr, hl, hf⟩
              exact ⟨⟨.guess, none, some a, .guess, .keepBot⟩ :: ρ, c,
                ⟨_, ⟨Or.inl ⟨a, rfl⟩, rfl, rfl, rfl⟩, hr⟩,
                by rw [runLabel_cons_some _ _ a rfl, hl], hf⟩
  exact hguess w

end PNP.GJLZ24
