/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.FST05SemanticPromiseModelCore
import PNP.FST05LengthIndexedDelayedDiagCore

/-!
# Five-Class Semantic Time Hierarchies and Sharpness Theorems

This module builds on the concrete clocked advice-machine model (`PNP.FST05SemanticPromiseModelCore`)
and the unified `K`-ary length-indexed delayed diagonalization engine
(`PNP.FST05LengthIndexedDelayedDiagCore`) to prove unconditional polynomial-time hierarchies across
all five semantic complexity classes studied by Lance Fortnow, Rahul Santhanam, and Luca Trevisan,
*"Hierarchies for Semantic Classes"*, *37th Annual ACM Symposium on Theory of Computing (STOC '05)*,
pp. 348–355 (`doi:10.1145/1060590.1060642`):

- `RTIME` (one-sided error randomized time `RP`),
- `ZPTIME` (zero-error randomized time `ZPP`),
- `BPTIME` (two-sided bounded-error randomized time `BPP`),
- `MATIME` (Merlin–Arthur time `MA`), and
- `NTIME ∩ co-NTIME` (symmetric nondeterministic time).

## Main Results

1. **Pure-Integer Polynomial Padding (`poly_pad_translation`):** Using an exact binary-search
   integer `b`-th root (`floorRootStmt`) inside the clocked `AdvProg` model, any collapse
   `𝒞_S(n^b)/k ⊆ 𝒞_S(n^a)/k` for `1 ≤ a < b` translates inductively to every polynomial exponent
   `E : Nat`.
2. **Tight Arbitrary-Polynomial Hierarchies (`fst05_tight_semantic_hierarchy_one_bit`,
   `fst05_tight_semantic_hierarchy_zero_vs_one`, `fst05_tight_semantic_hierarchy_k_bit`):** For
   every `SemanticSpec S` and every strict polynomial step `1 ≤ a < b`, we obtain strict
   separations `𝒞_S(n^a)/1 ⊊ 𝒞_S(n^b)/1`, `𝒞_S(n^a)/0 ⊊ 𝒞_S(n^b)/1`, and (for all `k ≥ 1`)
   `𝒞_S(n^a)/k ⊊ 𝒞_S(n^b)/k`.
3. **Inter-Class Inclusions and Flagship Five-Class Theorem
   (`fst05_rtime_zptime_bptime_matime_npconp_hierarchies`):** Proves deterministic inclusion into
   all five classes, `ZPTIME ⊆ RTIME`, `ZPTIME ⊆ NTIME ∩ co-NTIME`, `BPTIME ⊆ MATIME`, and
   `NTIME ∩ co-NTIME ⊆ MATIME` with matching polynomial exponents, and instantiates both the tight
   `1 ≤ a < b` hierarchies and the direct `/k` vs. `/1` advice-reduction hierarchies (`treeTargetExp
   k a ≤ b`) simultaneously across all five classes.
4. **Sharpness Theorems and Executable `decide` Witnesses:**
   - `unary_lang_in_dtime_one_bit_advice`: every unary language collapses into `DTIME(O(n))/1`,
     showing non-unary inputs are indispensable.
   - `invalid_promise_breaks_direct_sim`: a concrete `3/8`-acceptance machine violates the `RTIME`,
     `ZPTIME`, `BPTIME`, and `MATIME` promises simultaneously (and a concrete witness machine
     violates `NTIME ∩ co-NTIME`), showing why the `1`-bit promise guard is indispensable.
   - `two_bit_advice_not_contained_in_one_bit`: no fixed `1`-bit-advice machine decides all four
     functions on `{[false], [true]}`, whereas a single `2`-bit-advice deterministic machine does.
-/

set_option autoImplicit false

namespace PNP.FST05FiveClassHierarchiesAndSharpnessTheorem

open PNP.FST05SemanticPromiseModelCore
open PNP.FST05LengthIndexedDelayedDiagCore

/-!
## 1. Pure-Integer Polynomial Padding and Tight Hierarchy Corollaries
-/

section PaddingAndClockedHelpers

/-! ### Binary-Search Integer `p`-th Root (`floorRoot` / `floorRootStmt`) -/

/-- Exact integer `p`-th root `⌊t^{1/p}⌋` computed by `steps` halving iterations on `[lo, hi)`. -/
def floorRootLoop (p target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | steps + 1, lo, hi =>
      let mid := (lo + hi) / 2
      if mid ^ p ≤ target then floorRootLoop p target steps mid hi
      else floorRootLoop p target steps lo mid

/-- Exact invariant for `floorRootLoop`. -/
theorem floorRootLoop_spec (p target : Nat) :
    ∀ (steps lo hi : Nat),
      lo < hi → lo ^ p ≤ target → target < hi ^ p → hi - lo ≤ 2 ^ steps →
      let r := floorRootLoop p target steps lo hi
      r ^ p ≤ target ∧ target < (r + 1) ^ p := by
  intro steps
  induction steps with
  | zero =>
      intro lo hi hlt hlo hhi hgap
      have heq : hi = lo + 1 := by simp at hgap; omega
      subst heq
      exact ⟨hlo, hhi⟩
  | succ s ih =>
      intro lo hi hlt hlo hhi hgap
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      simp only [floorRootLoop]
      set mid := (lo + hi) / 2
      by_cases hgap1 : hi - lo = 1
      · have hmid : mid = lo := by omega
        rw [hmid]
        simp only [hlo, ↓reduceIte]
        have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
        exact ih lo hi hlt hlo hhi (by omega)
      · have hlo_lt_mid : lo < mid := by omega
        have hmid_lt_hi : mid < hi := by omega
        by_cases hm : mid ^ p ≤ target
        · simp only [hm, ↓reduceIte]
          exact ih mid hi hmid_lt_hi hm hhi (by omega)
        · simp only [hm, ↓reduceIte]
          exact ih lo mid hlo_lt_mid hlo (by omega) (by omega)

/-- Integer `p`-th root `⌊target^{1/p}⌋` for `1 ≤ p`, bounded above by `hi` whenever
`target < hi ^ p`. -/
def floorRoot (p target hi : Nat) : Nat :=
  floorRootLoop p target (Nat.size hi) 0 hi

/-- Exact bracket characterization of `floorRoot p target hi` whenever `1 ≤ p`, `0 < hi`,
and `target < hi ^ p`. -/
theorem floorRoot_spec {p target hi : Nat} (hp : 1 ≤ p) (hhi : 0 < hi) (hlt : target < hi ^ p) :
    (floorRoot p target hi) ^ p ≤ target ∧ target < (floorRoot p target hi + 1) ^ p := by
  have h0 : 0 ^ p = 0 := Nat.zero_pow (by omega)
  have hsz : hi ≤ 2 ^ Nat.size hi := Nat.le_of_lt (Nat.lt_size_self hi)
  exact floorRootLoop_spec p target (Nat.size hi) 0 hi hhi (by omega) hlt (by omega)

/-- Uniqueness of the integer `p`-th root for `1 ≤ p`. -/
theorem pow_bracket_unique {p t a b : Nat} (_hp : 1 ≤ p)
    (ha₁ : a ^ p ≤ t) (ha₂ : t < (a + 1) ^ p) (hb₁ : b ^ p ≤ t) (hb₂ : t < (b + 1) ^ p) :
    a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (a + 1) ^ p ≤ b ^ p := Nat.pow_le_pow_left (by omega) p
    omega
  · have hle : (b + 1) ^ p ≤ a ^ p := Nat.pow_le_pow_left (by omega) p
    omega

/-- Fixed-register clocked binary search computing `floorRoot p (regs 20) (regs 21)` into
register `22`. Uses registers `22..27` as scratch and preserves registers `< 22`. -/
def floorRootStmt (p : Nat) : Stmt :=
  .seq (.assign 22 (.const 0))
    (.seq (.assign 23 (.reg 21))
      (.loop (.bitLen (.reg 21)) 24
        (.seq (.assign 25 (.bin .div (.bin .add (.reg 22) (.reg 23)) (.const 2)))
          (.seq (powConstStmt p 25 26 27)
            (.ite (.bin .le (.reg 26) (.reg 20))
              (.assign 22 (.reg 25))
              (.assign 23 (.reg 25)))))))

/-- Step cost bound for `floorRootStmt p` given upper bracket `hi = regs 21`. -/
def floorRootCost (p hi : Nat) : Nat :=
  (Nat.size hi + 1) * (5 * p + 20) + 10

/-- Exact specification and logarithmic step bound for `floorRootStmt p`. -/
theorem floorRootStmt_spec (p : Nat) (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hp : 1 ≤ p) (hhi : 0 < regs 21) (hlt : regs 20 < (regs 21) ^ p)
    (hb : floorRootCost p (regs 21) ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (floorRootStmt p) x α w r regs budget regs' (floorRootCost p (regs 21)) ∧
      regs' 22 = floorRoot p (regs 20) (regs 21) ∧
      (∀ u, u < 22 → regs' u = regs u) := by
  set tgt := regs 20
  set hi0 := regs 21
  set L := Nat.size hi0
  have hcost : 1 + 1 + (2 + L * (5 * p + 17 + 1)) ≤ floorRootCost p hi0 := by
    unfold floorRootCost
    have hmul : L * (5 * p + 18) ≤ L * (5 * p + 20) := Nat.mul_le_mul_left L (by omega)
    nlinarith
  rcases runsTo_assign_const 22 0 x α w r regs budget (by omega) with
    ⟨_, rem1, hle1, hex1, hrem1⟩
  rcases runsTo_assign 23 (.reg 21) x α w r (Function.update regs 22 0) rem1
    (by simp [Expr.cost]; omega) with ⟨_, rem2, hle2, hex2, hrem2⟩
  have hrem2' : rem1 - 1 ≤ rem2 := by simpa [Expr.cost] using hrem2
  set regs0 := Function.update (Function.update regs 22 0) 23 hi0
  have hev23 : evalExpr x α w r (Function.update regs 22 0) (.reg 21) = hi0 := by
    simp [evalExpr, hi0]
  have hex2' : execStmt rem1 (.assign 23 (.reg 21)) x α w r (Function.update regs 22 0) =
      some (regs0, ⟨rem2, hle2⟩) := by
    simpa [regs0, hev23] using hex2
  have hbl : evalExpr x α w r regs0 (.bitLen (.reg 21)) = L := by
    simp [evalExpr, regs0, L, hi0]
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg 22 < rg 23 ∧ (rg 22) ^ p ≤ tgt ∧ tgt < (rg 23) ^ p ∧
    rg 23 - rg 22 ≤ 2 ^ (L - j) ∧
    (∀ u, u < 22 → rg u = regs u)
  have h0pow : 0 ^ p = 0 := Nat.zero_pow (by omega)
  have hhi0_le : hi0 ≤ 2 ^ L := Nat.le_of_lt (Nat.lt_size_self hi0)
  have hinit : Inv 0 regs0 := by
    refine ⟨by simp [regs0, hhi], by simp [regs0, h0pow], by simpa [regs0] using hlt,
      by simp [regs0, hhi0_le], fun u hu => by
        simp [regs0, Function.update_of_ne (show u ≠ 23 by omega),
              Function.update_of_ne (show u ≠ 22 by omega)]⟩
  rcases runsTo_loop_inv (Inv := Inv) (regs₀ := regs0) (bound := .bitLen (.reg 21)) (idxReg := 24)
    (body := .seq (.assign 25 (.bin .div (.bin .add (.reg 22) (.reg 23)) (.const 2)))
      (.seq (powConstStmt p 25 26 27)
        (.ite (.bin .le (.reg 26) (.reg 20))
          (.assign 22 (.reg 25))
          (.assign 23 (.reg 25)))))
    (x := x) (α := α) (w := w) (r := r) (budget := rem2) (stepCost := 5 * p + 17)
    hinit
    (by simp only [Expr.cost, hbl]; omega)
    (by
      intro idx b' rg hidx ⟨hlo_lt_hi, hlo_le, hlt_hi, hgap, hfr⟩ hb' _
      have hidxL : idx < L := by rwa [hbl] at hidx
      set rgI := Function.update rg 24 idx
      have hi20 : rgI 20 = tgt := by simp [rgI, hfr 20 (by omega), tgt]
      have hi22 : rgI 22 = rg 22 := by simp [rgI]
      have hi23 : rgI 23 = rg 23 := by simp [rgI]
      set mid := (rg 22 + rg 23) / 2
      rcases runsTo_assign 25 (.bin .div (.bin .add (.reg 22) (.reg 23)) (.const 2))
        x α w r rgI b' (by simp [Expr.cost]; omega) with ⟨_, b1, hleB1, hexB1, hremB1⟩
      have hremB1' : b' - 5 ≤ b1 := by simpa [Expr.cost] using hremB1
      set rg1 := Function.update rgI 25 mid
      have hevMid : evalExpr x α w r rgI (.bin .div (.bin .add (.reg 22) (.reg 23)) (.const 2)) =
          mid := by simp [evalExpr, evalBinOp, hi22, hi23, mid]
      have hexB1' : execStmt b'
          (.assign 25 (.bin .div (.bin .add (.reg 22) (.reg 23)) (.const 2)))
          x α w r rgI = some (rg1, ⟨b1, hleB1⟩) := by
        simpa [rg1, hevMid] using hexB1
      rcases powConstStmt_spec p 25 26 27 (by decide) (by decide) (by decide)
        x α w r rg1 b1 (by omega) with ⟨rg2, ⟨_, b2, hleB2, hexB2, hremB2⟩, hpow26, hfr2⟩
      have h26 : rg2 26 = mid ^ p := by simpa [rg1] using hpow26
      have h20 : rg2 20 = tgt := by rw [hfr2 20 (by decide) (by decide)]; simp [rg1, hi20]
      have h22 : rg2 22 = rg 22 := by rw [hfr2 22 (by decide) (by decide)]; simp [rg1, hi22]
      have h23 : rg2 23 = rg 23 := by rw [hfr2 23 (by decide) (by decide)]; simp [rg1, hi23]
      have h25 : rg2 25 = mid := by rw [hfr2 25 (by decide) (by decide)]; simp [rg1]
      have hfr2_lt : ∀ u, u < 22 → rg2 u = regs u := by
        intro u hu
        rw [hfr2 u (by omega) (by omega)]
        simp [rg1, rgI, Function.update_of_ne (show u ≠ 25 by omega),
              Function.update_of_ne (show u ≠ 24 by omega), hfr u hu]
      have hgapSub : L - idx = (L - (idx + 1)) + 1 := by omega
      have hpowStep : 2 ^ (L - idx) = 2 * 2 ^ (L - (idx + 1)) := by rw [hgapSub, pow_succ']
      have hpowPos : 1 ≤ 2 ^ (L - (idx + 1)) := Nat.one_le_pow _ 2 (by omega)
      by_cases hm : mid ^ p ≤ tgt
      · have hcnd : evalExpr x α w r rg2 (.bin .le (.reg 26) (.reg 20)) ≠ 0 := by
          simp [evalExpr, evalBinOp, h26, h20, hm]
        have haT : RunsTo (.assign 22 (.reg 25)) x α w r rg2 (b2 - 3)
            (Function.update rg2 22 (evalExpr x α w r rg2 (.reg 25))) 1 := by
          simpa [Expr.cost] using
            runsTo_assign 22 (.reg 25) x α w r rg2 (b2 - 3) (by simp [Expr.cost]; omega)
        have hite := (runsTo_ite_true (sE := .assign 23 (.reg 25)) hcnd
          (by simp [Expr.cost]; omega) haT).weaken
          (cost' := 5) (Nat.le_refl b2) (by simp [Expr.cost]) (by omega)
        rcases hite with ⟨_, b3, hleB3, hexB3, hremB3⟩
        refine ⟨Function.update rg2 22 (evalExpr x α w r rg2 (.reg 25)),
          ⟨hb', b3, Nat.le_trans hleB3 (Nat.le_trans hleB2 hleB1), ?_, by omega⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [execStmt, hexB1']; dsimp only
          rw [execStmt, hexB2]; dsimp only
          rw [hexB3]
        · simp [evalExpr, h25, h23]; omega
        · simp [evalExpr, h25, hm]
        · simp [h23, hlt_hi]
        · simp [evalExpr, h25, h23]; omega
        · intro u hu; simp [Function.update_of_ne (show u ≠ 22 by omega), hfr2_lt u hu]
      · have hcnd : evalExpr x α w r rg2 (.bin .le (.reg 26) (.reg 20)) = 0 := by
          simp [evalExpr, evalBinOp, h26, h20, hm]
        have haE : RunsTo (.assign 23 (.reg 25)) x α w r rg2 (b2 - 3)
            (Function.update rg2 23 (evalExpr x α w r rg2 (.reg 25))) 1 := by
          simpa [Expr.cost] using
            runsTo_assign 23 (.reg 25) x α w r rg2 (b2 - 3) (by simp [Expr.cost]; omega)
        have hite := (runsTo_ite_false (sT := .assign 22 (.reg 25)) hcnd
          (by simp [Expr.cost]; omega) haE).weaken
          (cost' := 5) (Nat.le_refl b2) (by simp [Expr.cost]) (by omega)
        rcases hite with ⟨_, b3, hleB3, hexB3, hremB3⟩
        have hgap2 : 2 ≤ rg 23 - rg 22 := by
          by_contra h1
          have hmid_eq : mid = rg 22 := by omega
          exact hm (hmid_eq ▸ hlo_le)
        refine ⟨Function.update rg2 23 (evalExpr x α w r rg2 (.reg 25)),
          ⟨hb', b3, Nat.le_trans hleB3 (Nat.le_trans hleB2 hleB1), ?_, by omega⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [execStmt, hexB1']; dsimp only
          rw [execStmt, hexB2]; dsimp only
          rw [hexB3]
        · simp [evalExpr, h25, h22]; omega
        · simp [h22, hlo_le]
        · simp [evalExpr, h25]; omega
        · simp [evalExpr, h25, h22]; omega
        · intro u hu; simp [Function.update_of_ne (show u ≠ 23 by omega), hfr2_lt u hu]
    ) with ⟨regsF, ⟨_, rem3, hle3, hex3, hrem3⟩, hloF_lt, hloF_le, hlt_hiF, hgapF, hfrF⟩
  have hhiF_eq : regsF 23 = regsF 22 + 1 := by
    rw [hbl, Nat.sub_self] at hgapF; simp at hgapF; omega
  have hfrSpec := floorRoot_spec hp hhi hlt
  have hEq : regsF 22 = floorRoot p tgt hi0 :=
    pow_bracket_unique hp hloF_le (hhiF_eq ▸ hlt_hiF) hfrSpec.1 hfrSpec.2
  refine ⟨regsF, ⟨hb, rem3, Nat.le_trans hle3 (Nat.le_trans hle2 hle1), ?_, ?_⟩, hEq, hfrF⟩
  · unfold floorRootStmt
    rw [execStmt, hex1]; dsimp only
    rw [execStmt, hex2']; dsimp only
    rw [hex3]
  · simp only [Expr.cost, hbl] at hrem3; omega

/-! ### Injective Polynomial Padding (`unpadLen` / `padLen`) and Translational Collapse -/

/-- Largest `n` with `n ^ p ≤ N ^ q` (for `1 ≤ q < p`), computable via `floorRoot`. -/
def unpadLen (p q N : Nat) : Nat :=
  floorRoot p (N ^ q) (N + 1)

/-- Smallest `N` with `n ^ p ≤ N ^ q` (for `n ≥ 1`, and `0` for `n = 0`). -/
def padLen (p q n : Nat) : Nat :=
  if n = 0 then 0 else floorRoot q (n ^ p - 1) (n ^ p + 1) + 1

/-- Exact bracket for `unpadLen p q N` when `1 ≤ q < p`. -/
theorem unpadLen_spec {p q : Nat} (N : Nat) (hq : 1 ≤ q) (hqp : q < p) :
    (unpadLen p q N) ^ p ≤ N ^ q ∧ N ^ q < (unpadLen p q N + 1) ^ p := by
  have hlt : N ^ q < (N + 1) ^ p := by
    have h1 : N ^ q < (N + 1) ^ q := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by omega)
    have h2 : (N + 1) ^ q ≤ (N + 1) ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  exact floorRoot_spec (by omega) (Nat.succ_pos N) hlt

/-- Exact bracket for `padLen p q n` when `1 ≤ q < p` and `1 ≤ n`. -/
theorem padLen_spec {p q n : Nat} (hq : 1 ≤ q) (_hqp : q < p) (hn : 1 ≤ n) :
    (padLen p q n - 1) ^ q < n ^ p ∧ n ^ p ≤ (padLen p q n) ^ q := by
  have hne : n ≠ 0 := by omega
  have hpos : 1 ≤ n ^ p := Nat.one_le_pow p n (by omega)
  have hlt : n ^ p - 1 < (n ^ p + 1) ^ q := by
    have h1 : n ^ p + 1 ≤ (n ^ p + 1) ^ q := Nat.le_self_pow (by omega) (n ^ p + 1)
    omega
  have hfr := floorRoot_spec hq (show 0 < n ^ p + 1 by omega) hlt
  unfold padLen; simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact ⟨by omega, by omega⟩

/-- Lower bound `n ≤ padLen p q n` whenever `1 ≤ q < p`. -/
theorem le_padLen {p q n : Nat} (hq : 1 ≤ q) (hqp : q < p) : n ≤ padLen p q n := by
  cases n with
  | zero => simp [padLen]
  | succ m =>
      have hsp := padLen_spec hq hqp (Nat.succ_pos m)
      have h1 : (m + 1) ^ q ≤ (m + 1) ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (m + 1) ^ q ≤ (padLen p q (m + 1)) ^ q := Nat.le_trans h1 hsp.2
      by_contra hlt
      have hlt' : padLen p q (m + 1) < m + 1 := by omega
      have := Nat.pow_lt_pow_left hlt' (by omega : q ≠ 0)
      omega

/-- Strict upper bound `(padLen p q n) ^ q < (n + 1) ^ p` whenever `1 ≤ q < p` and `1 ≤ n`. -/
theorem padLen_pow_lt {p q n : Nat} (hq : 1 ≤ q) (hqp : q < p) (hn : 1 ≤ n) :
    (padLen p q n) ^ q < (n + 1) ^ p := by
  set N := padLen p q n
  have hsp : (N - 1) ^ q < n ^ p ∧ n ^ p ≤ N ^ q := padLen_spec hq hqp hn
  have hNge : n ≤ N := le_padLen hq hqp
  by_cases hN1 : N ≤ 1
  · have hNeq : N = 1 := by omega
    rw [hNeq, one_pow]
    have h2 : 2 ^ p ≤ (n + 1) ^ p := Nat.pow_le_pow_left (by omega) p
    have h1lt : 1 < 2 ^ p := Nat.one_lt_pow (by omega) (by omega)
    omega
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      have hsp1 := hsp.1
      rw [hn1, one_pow] at hsp1
      have hge1 : 1 ≤ (N - 1) ^ q := Nat.one_le_pow q (N - 1) (by omega)
      omega
    have hNgt : n < N := by
      by_contra hle
      have hEq : N = n := by omega
      have h2 := hsp.2
      rw [hEq] at h2
      have hlt : n ^ q < n ^ p := Nat.pow_lt_pow_right (by omega) hqp
      omega
    have hcross : N * n ≤ (N - 1) * (n + 1) := by
      have h1 : (N - 1) * (n + 1) = (N - 1) * n + (N - 1) := by ring
      have h2 : N * n = (N - 1) * n + n := by
        have : N = (N - 1) + 1 := by omega
        calc N * n = ((N - 1) + 1) * n := by rw [← this]
          _ = (N - 1) * n + n := by ring
      omega
    have hpowCross : N ^ q * n ^ q ≤ (N - 1) ^ q * (n + 1) ^ q := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hcross q
    have hstrict : (N - 1) ^ q * (n + 1) ^ q < n ^ p * (n + 1) ^ q :=
      Nat.mul_lt_mul_of_pos_right hsp.1 (Nat.pos_of_ne_zero (by positivity))
    have hsplit : n ^ p = n ^ q * n ^ (p - q) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : N ^ q < n ^ (p - q) * (n + 1) ^ q := by
      have hcomb : N ^ q * n ^ q < n ^ q * (n ^ (p - q) * (n + 1) ^ q) := by
        calc N ^ q * n ^ q ≤ (N - 1) ^ q * (n + 1) ^ q := hpowCross
          _ < n ^ p * (n + 1) ^ q := hstrict
          _ = n ^ q * (n ^ (p - q) * (n + 1) ^ q) := by rw [hsplit, Nat.mul_assoc]
      exact Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_comm] using hcomb)
    have hmono : n ^ (p - q) * (n + 1) ^ q ≤ (n + 1) ^ p := by
      have hle1 : n ^ (p - q) ≤ (n + 1) ^ (p - q) := Nat.pow_le_pow_left (Nat.le_succ n) _
      calc n ^ (p - q) * (n + 1) ^ q ≤ (n + 1) ^ (p - q) * (n + 1) ^ q :=
            Nat.mul_le_mul_right _ hle1
        _ = (n + 1) ^ ((p - q) + q) := by rw [pow_add]
        _ = (n + 1) ^ p := by rw [Nat.sub_add_cancel (by omega)]
    exact Nat.lt_of_lt_of_le hdiv hmono

/-- Exact left-inverse identity `unpadLen p q (padLen p q n) = n` for all `1 ≤ q < p` and `1 ≤ n`. -/
theorem unpadLen_padLen {p q n : Nat} (hq : 1 ≤ q) (hqp : q < p) (hn : 1 ≤ n) :
    unpadLen p q (padLen p q n) = n := by
  have hu := unpadLen_spec (padLen p q n) hq hqp
  have hp1 := (padLen_spec hq hqp hn).2
  have hp2 := padLen_pow_lt hq hqp hn
  exact pow_bracket_unique (by omega) hu.1 hu.2 hp1 hp2

/-- Concrete clocked wrapper program deciding the padded language `padLang E b L` in `O(N^b)` time
with the same advice width `k`. -/
def padWrapperProg (code E b c k : Nat) : AdvProg where
  body :=
    .seq (.assign 0 .lenX)
      (.seq (powConstStmt b 0 20 1)
        (.seq (.assign 21 (.bin .add (.reg 0) (.const 1)))
          (.seq (floorRootStmt E)
            (.seq (polyEvalStmt E c 22 2 3)
              (.sim (.const code)
                (.sliceX (.const 0) (.reg 22))
                (.sliceA (.const 0) (.const k))
                (.sliceW (.reg 2))
                (.sliceR (.reg 2))
                (.reg 2) 4)))))
  outReg := 4

/-- Exact evaluation of `padWrapperProg` within budget `O(N^b)`. -/
theorem evalProg_padWrapperProg (M : AdvProg) (E b c k : Nat) (x α w r : Word) (budget : Nat)
    (hb1 : 1 ≤ b) (hbE : b < E)
    (hbudget : 5 * b + 30 + floorRootCost E (x.length + 1) + 6 * E +
      simStepBound (encodeProg M) (c * (unpadLen E b x.length + 1) ^ E + c) ≤ budget) :
    evalProg (padWrapperProg (encodeProg M) E b c k) x α w r budget =
      evalProg M (x.take (unpadLen E b x.length)) (α.take k)
        (w.take (c * (unpadLen E b x.length + 1) ^ E + c))
        (r.take (c * (unpadLen E b x.length + 1) ^ E + c))
        (c * (unpadLen E b x.length + 1) ^ E + c) := by
  set N := x.length
  set n := unpadLen E b N
  set tVal := c * (n + 1) ^ E + c
  rcases runsTo_assign 0 .lenX x α w r (fun _ => 0) budget (by simp [Expr.cost]; omega) with
    ⟨_, rem1, hle1, hex1, hrem1⟩
  have hrem1' : budget - 1 ≤ rem1 := by simpa [Expr.cost] using hrem1
  set r1 := Function.update (fun _ => 0) 0 N
  have hex1' : execStmt budget (.assign 0 .lenX) x α w r (fun _ => 0) =
      some (r1, ⟨rem1, hle1⟩) := by simpa [r1, evalExpr, N] using hex1
  rcases powConstStmt_spec b 0 20 1 (by decide) (by decide) (by decide)
    x α w r r1 rem1 (by omega) with ⟨r2, ⟨_, rem2, hle2, hex2, hrem2⟩, hr2_20, hfr2⟩
  have hr2_0 : r2 0 = N := by rw [hfr2 0 (by decide) (by decide)]; simp [r1]
  have hr2_20' : r2 20 = N ^ b := by simpa [r1] using hr2_20
  rcases runsTo_assign 21 (.bin .add (.reg 0) (.const 1)) x α w r r2 rem2
    (by simp [Expr.cost]; omega) with ⟨_, rem3, hle3, hex3, hrem3⟩
  have hrem3' : rem2 - 3 ≤ rem3 := by simpa [Expr.cost] using hrem3
  set r3 := Function.update r2 21 (N + 1)
  have hev21 : evalExpr x α w r r2 (.bin .add (.reg 0) (.const 1)) = N + 1 := by
    simp [evalExpr, evalBinOp, hr2_0]
  have hex3' : execStmt rem2 (.assign 21 (.bin .add (.reg 0) (.const 1))) x α w r r2 =
      some (r3, ⟨rem3, hle3⟩) := by simpa [r3, hev21] using hex3
  have hr3_20 : r3 20 = N ^ b := by simp [r3, hr2_20']
  have hr3_21 : r3 21 = N + 1 := by simp [r3]
  have hltN : r3 20 < (r3 21) ^ E := by
    rw [hr3_20, hr3_21]
    have h1 : N ^ b < (N + 1) ^ b := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by omega)
    have h2 : (N + 1) ^ b ≤ (N + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  rcases floorRootStmt_spec E x α w r r3 rem3 (by omega) (by rw [hr3_21]; omega) hltN
    (by rw [hr3_21]; omega) with ⟨r4, ⟨_, rem4, hle4, hex4, hrem4⟩, hr4_22, _⟩
  have hr4_22' : r4 22 = n := by simpa [hr3_20, hr3_21, unpadLen, n] using hr4_22
  have hrem4' : rem3 - floorRootCost E (N + 1) ≤ rem4 := by simpa [hr3_21] using hrem4
  rcases polyEvalStmt_spec E c 22 2 3 (by decide) (by decide) (by decide)
    x α w r r4 rem4 (by omega) with ⟨r5, ⟨_, rem5, hle5, hex5, hrem5⟩, hr5_2, hfr5⟩
  have hr5_22 : r5 22 = n := by rw [hfr5 22 (by decide) (by decide), hr4_22']
  have hr5_2' : r5 2 = tVal := by simpa [hr4_22', tVal] using hr5_2
  rcases runsTo_sim (.const (encodeProg M))
    (.sliceX (.const 0) (.reg 22)) (.sliceA (.const 0) (.const k))
    (.sliceW (.reg 2)) (.sliceR (.reg 2)) (.reg 2) 4
    x α w r r5 rem5 (by simp [Expr.cost, TapeSpec.cost, evalExpr, hr5_2']; omega) with
    ⟨_, rem6, hle6, hex6, hrem6⟩
  have hrun : RunsTo (padWrapperProg (encodeProg M) E b c k).body x α w r (fun _ => 0) budget
      (Function.update r5 4 (encodeTri (evalProg M (x.take n) (α.take k)
        (w.take tVal) (r.take tVal) tVal))) budget := by
    refine ⟨Nat.le_refl budget, rem6,
      Nat.le_trans hle6 (Nat.le_trans hle5 (Nat.le_trans hle4 (Nat.le_trans hle3
        (Nat.le_trans hle2 hle1)))), ?_, by omega⟩
    have hex6' : execStmt rem5
        (.sim (.const (encodeProg M))
          (.sliceX (.const 0) (.reg 22)) (.sliceA (.const 0) (.const k))
          (.sliceW (.reg 2)) (.sliceR (.reg 2)) (.reg 2) 4)
        x α w r r5 =
        some (Function.update r5 4 (encodeTri (evalProg M (x.take n) (α.take k)
          (w.take tVal) (r.take tVal) tVal)), ⟨rem6, hle6⟩) := by
      simpa [evalTape, evalExpr, hr5_22, hr5_2', runUniv] using hex6
    unfold padWrapperProg
    rw [execStmt, hex1']; dsimp only
    rw [execStmt, hex2]; dsimp only
    rw [execStmt, hex3']; dsimp only
    rw [execStmt, hex4]; dsimp only
    rw [execStmt, hex5]; dsimp only
    rw [hex6']
  rw [evalProg_of_runsTo hrun]
  simp [padWrapperProg]

/-- Concrete clocked unpadding program deciding `L` from a machine `M'` deciding `padLang E b L`
in time `c' * (N + 1) ^ a + c'` with `k`-bit advice. Hardcodes `l0 := L []` for `|x| = 0`. -/
def unpadWrapperProg (code E b a c' k : Nat) (l0 : Bool) : AdvProg where
  body :=
    .ite (.bin .eq .lenX (.const 0))
      (.assign 4 (.const (if l0 then 2 else 1)))
      (.seq (.assign 0 .lenX)
        (.seq (powConstStmt E 0 1 2)
          (.seq (.assign 20 (.bin .sub (.reg 1) (.const 1)))
            (.seq (.assign 21 (.bin .add (.reg 1) (.const 1)))
              (.seq (floorRootStmt b)
                (.seq (.assign 5 (.bin .add (.reg 22) (.const 1)))
                  (.seq (.assign 6 (.const 0))
                    (.seq (bitsValSliceStmt 6 0 7 8)
                      (.seq (polyEvalStmt a c' 5 9 10)
                        (.sim (.const code)
                          (.bitsNat (.reg 5) (.reg 7))
                          (.sliceA (.const 0) (.const k))
                          (.sliceW (.reg 9))
                          (.sliceR (.reg 9))
                          (.reg 9) 4))))))))))
  outReg := 4

/-- Exact evaluation of `unpadWrapperProg` on every input `x`. -/
theorem evalProg_unpadWrapperProg (M' : AdvProg) (E b a c' k : Nat) (l0 : Bool)
    (x α w r : Word) (budget : Nat) (hb1 : 1 ≤ b) (hbE : b < E)
    (hbudget :
      5 * E + 45 + floorRootCost b (x.length ^ E + 1) + 15 * x.length + 6 * a +
      simStepBound (encodeProg M') (c' * (padLen E b x.length + 1) ^ a + c') ≤ budget) :
    evalProg (unpadWrapperProg (encodeProg M') E b a c' k l0) x α w r budget =
      if x.length = 0 then some l0
      else evalProg M' (x ++ List.replicate (padLen E b x.length - x.length) false) (α.take k)
        (w.take (c' * (padLen E b x.length + 1) ^ a + c'))
        (r.take (c' * (padLen E b x.length + 1) ^ a + c'))
        (c' * (padLen E b x.length + 1) ^ a + c') := by
  by_cases hx0 : x.length = 0
  · simp only [hx0, ↓reduceIte]
    have hcnd : evalExpr x α w r (fun _ => 0) (.bin .eq .lenX (.const 0)) ≠ 0 := by
      simp [evalExpr, evalBinOp, hx0]
    have hr := runsTo_ite_true
      (sE := .seq (.assign 0 .lenX) (.seq (powConstStmt E 0 1 2)
        (.seq (.assign 20 (.bin .sub (.reg 1) (.const 1)))
          (.seq (.assign 21 (.bin .add (.reg 1) (.const 1)))
            (.seq (floorRootStmt b) (.seq (.assign 5 (.bin .add (.reg 22) (.const 1)))
              (.seq (.assign 6 (.const 0)) (.seq (bitsValSliceStmt 6 0 7 8)
                (.seq (polyEvalStmt a c' 5 9 10)
                  (.sim (.const (encodeProg M')) (.bitsNat (.reg 5) (.reg 7))
                    (.sliceA (.const 0) (.const k)) (.sliceW (.reg 9))
                    (.sliceR (.reg 9)) (.reg 9) 4))))))))))
      hcnd (by simp [Expr.cost]; omega)
      (runsTo_assign_const 4 (if l0 then 2 else 1) x α w r (fun _ => 0) (budget - 3) (by omega))
    rw [evalProg_of_runsTo hr]
    cases l0 <;> simp [unpadWrapperProg, decodeTri]
  · simp only [hx0, ↓reduceIte]
    set n := x.length
    have hn1 : 1 ≤ n := by omega
    set N := padLen E b n
    set tVal := c' * (N + 1) ^ a + c'
    have hcnd : evalExpr x α w r (fun _ => 0) (.bin .eq .lenX (.const 0)) = 0 := by
      simp [evalExpr, evalBinOp, show x.length ≠ 0 from hx0]
    set b0 := budget - 3
    rcases runsTo_assign 0 .lenX x α w r (fun _ => 0) b0 (by simp [Expr.cost]; omega) with
      ⟨_, rem1, hle1, hex1, hrem1⟩
    have hrem1' : b0 - 1 ≤ rem1 := by simpa [Expr.cost] using hrem1
    set r1 := Function.update (fun _ => 0) 0 n
    have hex1' : execStmt b0 (.assign 0 .lenX) x α w r (fun _ => 0) =
        some (r1, ⟨rem1, hle1⟩) := by simpa [r1, evalExpr, n] using hex1
    rcases powConstStmt_spec E 0 1 2 (by decide) (by decide) (by decide)
      x α w r r1 rem1 (by omega) with ⟨r2, ⟨_, rem2, hle2, hex2, hrem2⟩, hr2_1, hfr2⟩
    have hr2_0 : r2 0 = n := by rw [hfr2 0 (by decide) (by decide)]; simp [r1]
    have hr2_1' : r2 1 = n ^ E := by simpa [r1] using hr2_1
    rcases runsTo_assign 20 (.bin .sub (.reg 1) (.const 1)) x α w r r2 rem2
      (by simp [Expr.cost]; omega) with ⟨_, rem3, hle3, hex3, hrem3⟩
    have hrem3' : rem2 - 3 ≤ rem3 := by simpa [Expr.cost] using hrem3
    set r3 := Function.update r2 20 (n ^ E - 1)
    have hex3' : execStmt rem2 (.assign 20 (.bin .sub (.reg 1) (.const 1))) x α w r r2 =
        some (r3, ⟨rem3, hle3⟩) := by
      simpa [r3, evalExpr, evalBinOp, hr2_1'] using hex3
    rcases runsTo_assign 21 (.bin .add (.reg 1) (.const 1)) x α w r r3 rem3
      (by simp [Expr.cost]; omega) with ⟨_, rem4, hle4, hex4, hrem4⟩
    have hrem4' : rem3 - 3 ≤ rem4 := by simpa [Expr.cost] using hrem4
    set r4 := Function.update r3 21 (n ^ E + 1)
    have hr3_1 : r3 1 = n ^ E := by simp [r3, hr2_1']
    have hex4' : execStmt rem3 (.assign 21 (.bin .add (.reg 1) (.const 1))) x α w r r3 =
        some (r4, ⟨rem4, hle4⟩) := by
      simpa [r4, evalExpr, evalBinOp, hr3_1] using hex4
    have hr4_0 : r4 0 = n := by simp [r4, r3, hr2_0]
    have hr4_20 : r4 20 = n ^ E - 1 := by simp [r4, r3]
    have hr4_21 : r4 21 = n ^ E + 1 := by simp [r4]
    have hltE : r4 20 < (r4 21) ^ b := by
      rw [hr4_20, hr4_21]
      have h1 : n ^ E + 1 ≤ (n ^ E + 1) ^ b := Nat.le_self_pow (by omega) _
      omega
    rcases floorRootStmt_spec b x α w r r4 rem4 hb1 (by rw [hr4_21]; omega) hltE
      (by rw [hr4_21]; omega) with ⟨r5, ⟨_, rem5, hle5, hex5, hrem5⟩, hr5_22, hfr5⟩
    have hr5_0 : r5 0 = n := by rw [hfr5 0 (by omega), hr4_0]
    have hrem5' : rem4 - floorRootCost b (n ^ E + 1) ≤ rem5 := by simpa [hr4_21] using hrem5
    have hNeq : r5 22 + 1 = N := by
      rw [hr5_22, hr4_20, hr4_21]
      unfold N padLen; simp [hx0, n]
    rcases runsTo_assign 5 (.bin .add (.reg 22) (.const 1)) x α w r r5 rem5
      (by simp [Expr.cost]; omega) with ⟨_, rem6, hle6, hex6, hrem6⟩
    have hrem6' : rem5 - 3 ≤ rem6 := by simpa [Expr.cost] using hrem6
    set r6 := Function.update r5 5 N
    have hex6' : execStmt rem5 (.assign 5 (.bin .add (.reg 22) (.const 1))) x α w r r5 =
        some (r6, ⟨rem6, hle6⟩) := by
      simpa [r6, evalExpr, evalBinOp, hNeq] using hex6
    rcases runsTo_assign_const 6 0 x α w r r6 rem6 (by omega) with
      ⟨_, rem7, hle7, hex7, hrem7⟩
    set r7 := Function.update r6 6 0
    have hr7_0 : r7 0 = n := by simp [r7, r6, hr5_0]
    have hr7_5 : r7 5 = N := by simp [r7, r6]
    have hr7_6 : r7 6 = 0 := by simp [r7]
    rcases bitsValSliceStmt_spec 6 0 7 8 (by decide) x α w r r7 rem7
      (by rw [hr7_6, hr7_0]; omega) (by rw [hr7_0]; omega) with
      ⟨r8, ⟨_, rem8, hle8, hex8, hrem8⟩, hr8_7, hfr8⟩
    have hrem8' : rem7 - (15 * n + 2) ≤ rem8 := by simpa [hr7_0] using hrem8
    have hr8_5 : r8 5 = N := by rw [hfr8 5 (by decide) (by decide), hr7_5]
    have hr8_7' : r8 7 = bitsVal x := by
      rw [hr8_7, hr7_6, hr7_0]; simp [n]
    rcases polyEvalStmt_spec a c' 5 9 10 (by decide) (by decide) (by decide)
      x α w r r8 rem8 (by omega) with ⟨r9, ⟨_, rem9, hle9, hex9, hrem9⟩, hr9_9, hfr9⟩
    have hr9_5 : r9 5 = N := by rw [hfr9 5 (by decide) (by decide), hr8_5]
    have hr9_7 : r9 7 = bitsVal x := by rw [hfr9 7 (by decide) (by decide), hr8_7']
    have hr9_9' : r9 9 = tVal := by simpa [hr8_5, tVal] using hr9_9
    rcases runsTo_sim (.const (encodeProg M'))
      (.bitsNat (.reg 5) (.reg 7)) (.sliceA (.const 0) (.const k))
      (.sliceW (.reg 9)) (.sliceR (.reg 9)) (.reg 9) 4
      x α w r r9 rem9 (by simp [Expr.cost, TapeSpec.cost, evalExpr, hr9_9']; omega) with
      ⟨_, rem10, hle10, hex10, hrem10⟩
    have hNge : n ≤ N := le_padLen hb1 hbE
    have hbitsEq : bitsOf N (bitsVal x) = x ++ List.replicate (N - n) false := by
      have hlen : x.length + (N - n) = N := by omega
      have h := bitsOf_bitsVal_add x (N - n)
      rwa [hlen] at h
    have hbody : RunsTo
        (.seq (.assign 0 .lenX) (.seq (powConstStmt E 0 1 2)
          (.seq (.assign 20 (.bin .sub (.reg 1) (.const 1)))
            (.seq (.assign 21 (.bin .add (.reg 1) (.const 1)))
              (.seq (floorRootStmt b) (.seq (.assign 5 (.bin .add (.reg 22) (.const 1)))
                (.seq (.assign 6 (.const 0)) (.seq (bitsValSliceStmt 6 0 7 8)
                  (.seq (polyEvalStmt a c' 5 9 10)
                    (.sim (.const (encodeProg M')) (.bitsNat (.reg 5) (.reg 7))
                      (.sliceA (.const 0) (.const k)) (.sliceW (.reg 9))
                      (.sliceR (.reg 9)) (.reg 9) 4))))))))))
        x α w r (fun _ => 0) b0
        (Function.update r9 4 (encodeTri (evalProg M' (x ++ List.replicate (N - n) false)
          (α.take k) (w.take tVal) (r.take tVal) tVal))) b0 := by
      refine ⟨Nat.le_refl b0, rem10,
        Nat.le_trans hle10 (Nat.le_trans hle9 (Nat.le_trans hle8 (Nat.le_trans hle7
          (Nat.le_trans hle6 (Nat.le_trans hle5 (Nat.le_trans hle4 (Nat.le_trans hle3
            (Nat.le_trans hle2 hle1)))))))), ?_, by omega⟩
      have hex10' : execStmt rem9
          (.sim (.const (encodeProg M')) (.bitsNat (.reg 5) (.reg 7))
            (.sliceA (.const 0) (.const k)) (.sliceW (.reg 9))
            (.sliceR (.reg 9)) (.reg 9) 4)
          x α w r r9 =
          some (Function.update r9 4 (encodeTri (evalProg M' (x ++ List.replicate (N - n) false)
            (α.take k) (w.take tVal) (r.take tVal) tVal)), ⟨rem10, hle10⟩) := by
        simpa [evalTape, evalExpr, hr9_5, hr9_7, hr9_9', hbitsEq, runUniv] using hex10
      rw [execStmt, hex1']; dsimp only
      rw [execStmt, hex2]; dsimp only
      rw [execStmt, hex3']; dsimp only
      rw [execStmt, hex4']; dsimp only
      rw [execStmt, hex5]; dsimp only
      rw [execStmt, hex6']; dsimp only
      rw [execStmt, hex7]; dsimp only
      rw [execStmt, hex8]; dsimp only
      rw [execStmt, hex9]; dsimp only
      rw [hex10']
    have hite := runsTo_ite_false (sT := .assign 4 (.const (if l0 then 2 else 1)))
      hcnd (by simp [Expr.cost]; omega) hbody
    rw [evalProg_of_runsTo hite]
    simp [unpadWrapperProg]

/-- Single step of pure-integer polynomial padding translation: if `𝒞_S(n^b)/k ⊆ 𝒞_S(n^a)/k`
(`1 ≤ a < b`), then for any `E > b`, `𝒞_S(n^E)/k ⊆ 𝒞_S(n^⌈E·a/b⌉)/k`. -/
theorem poly_pad_step {S : SemanticSpec} {a b k E : Nat} (ha : 1 ≤ a) (hab : a < b) (hbE : b < E)
    (hcol : ∀ L, InSemanticPolyClass S b k L → InSemanticPolyClass S a k L) :
    ∀ L, InSemanticPolyClass S E k L → InSemanticPolyClass S ((E * a + b - 1) / b) k L := by
  intro L ⟨c, hc, M, α, hαlen, hdec⟩
  have hb1 : 1 ≤ b := by omega
  let Lpad : Word → Bool := fun y => L (y.take (unpadLen E b y.length))
  have hLpad_in_b : InSemanticPolyClass S b k Lpad := by
    set K0 := 5 * b + 30 + (5 * E + 20) + 10 + 6 * E + 4
    set C1 := 4 * (Nat.size (encodeProg M) + 1) * (2 * c * 2 ^ E + c + 1) + K0 + (5 * E + 20) * 2
    refine ⟨C1, by omega, padWrapperProg (encodeProg M) E b c k,
      fun N => α (unpadLen E b N), fun N => hαlen _, fun N => ?_⟩
    set n := unpadLen E b N
    set t := c * (n + 1) ^ E + c
    set T := C1 * (N + 1) ^ b + C1
    have hnpow : n ^ E ≤ N ^ b := (unpadLen_spec N hb1 hbE).1
    have hn1pow : (n + 1) ^ E ≤ 2 ^ E * (N ^ b + 1) := by
      by_cases hn0 : n = 0
      · rw [hn0]; simp only [Nat.zero_add, one_pow]
        have h1 : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
        have h2 : 1 ≤ N ^ b + 1 := by omega
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
      · have h2n : n + 1 ≤ 2 * n := by omega
        calc (n + 1) ^ E ≤ (2 * n) ^ E := Nat.pow_le_pow_left h2n E
          _ = 2 ^ E * n ^ E := Nat.mul_pow 2 n E
          _ ≤ 2 ^ E * (N ^ b + 1) := Nat.mul_le_mul_left _ (by omega)
    have hNpow : N ^ b + 1 ≤ 2 * (N + 1) ^ b := by
      have hle : N ^ b ≤ (N + 1) ^ b := Nat.pow_le_pow_left (Nat.le_succ N) b
      have h1 : 1 ≤ (N + 1) ^ b := Nat.one_le_pow b (N + 1) (by omega)
      omega
    have ht1 : t + 1 ≤ (2 * c * 2 ^ E + c + 1) * (N + 1) ^ b := by
      have h1 : 1 ≤ (N + 1) ^ b := Nat.one_le_pow b (N + 1) (by omega)
      have hc1 : c * (n + 1) ^ E ≤ 2 * c * 2 ^ E * (N + 1) ^ b := by
        calc c * (n + 1) ^ E ≤ c * (2 ^ E * (N ^ b + 1)) := Nat.mul_le_mul_left c hn1pow
          _ ≤ c * (2 ^ E * (2 * (N + 1) ^ b)) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ hNpow)
          _ = 2 * c * 2 ^ E * (N + 1) ^ b := by ring
      have hc2 : c + 1 ≤ (c + 1) * (N + 1) ^ b := Nat.le_mul_of_pos_right (c + 1) h1
      dsimp only [t]
      calc c * (n + 1) ^ E + c + 1 = c * (n + 1) ^ E + (c + 1) := by omega
        _ ≤ 2 * c * 2 ^ E * (N + 1) ^ b + (c + 1) * (N + 1) ^ b := Nat.add_le_add hc1 hc2
        _ = (2 * c * 2 ^ E + c + 1) * (N + 1) ^ b := by ring
    have hszN : Nat.size (N + 1) ≤ N + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hN1b : N + 1 ≤ (N + 1) ^ b := Nat.le_self_pow (by omega) (N + 1)
    have hfrC : floorRootCost E (N + 1) ≤ (5 * E + 20) * (N + 1) ^ b + (5 * E + 20) + 10 := by
      unfold floorRootCost
      have : (Nat.size (N + 1) + 1) * (5 * E + 20) =
          Nat.size (N + 1) * (5 * E + 20) + (5 * E + 20) := by ring
      rw [this]
      have hmul : Nat.size (N + 1) * (5 * E + 20) ≤ (N + 1) ^ b * (5 * E + 20) :=
        Nat.mul_le_mul_right _ (Nat.le_trans hszN hN1b)
      nlinarith
    have hsimB : simStepBound (encodeProg M) t ≤
        4 * (Nat.size (encodeProg M) + 1) * (2 * c * 2 ^ E + c + 1) * (N + 1) ^ b + 4 := by
      unfold simStepBound
      have hmul := Nat.mul_le_mul_left (4 * (Nat.size (encodeProg M) + 1)) ht1
      calc 4 * (Nat.size (encodeProg M) + 1) * (t + 1) + 4
          ≤ 4 * (Nat.size (encodeProg M) + 1) * ((2 * c * 2 ^ E + c + 1) * (N + 1) ^ b) + 4 := by
            omega
        _ = 4 * (Nat.size (encodeProg M) + 1) * (2 * c * 2 ^ E + c + 1) * (N + 1) ^ b + 4 := by ring
    have hbudget : 5 * b + 30 + floorRootCost E (N + 1) + 6 * E +
        simStepBound (encodeProg M) t ≤ T := by
      have h1 : 1 ≤ (N + 1) ^ b := Nat.one_le_pow b (N + 1) (by omega)
      dsimp only [T, C1, K0]
      have hconst : (5 * b + 30 + (5 * E + 20) + 10 + 6 * E + 4) ≤
          (5 * b + 30 + (5 * E + 20) + 10 + 6 * E + 4) * (N + 1) ^ b :=
        Nat.le_mul_of_pos_right _ h1
      nlinarith
    have ht_le : t ≤ T := by
      have h1 : 1 ≤ (N + 1) ^ b := Nat.one_le_pow b (N + 1) (by omega)
      have : t + 1 ≤ 4 * (Nat.size (encodeProg M) + 1) * (t + 1) := by
        have hpos : 1 ≤ 4 * (Nat.size (encodeProg M) + 1) := by omega
        exact Nat.le_mul_of_pos_left _ hpos
      unfold simStepBound at hbudget; omega
    have hnlN : n ≤ N := by
      by_contra hgt
      have h1 : (N + 1) ^ E ≤ n ^ E := Nat.pow_le_pow_left (by omega) E
      have h2 : N ^ b < (N + 1) ^ b := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by omega)
      have h3 : (N + 1) ^ b ≤ (N + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases hdec n with ⟨hprom, hval⟩
    have htr := S.sim_transfer (padWrapperProg (encodeProg M) E b c k) M n N
      (fun y => y.take n) (α n) (α n) t T ht_le (fun y hy => by simp [hy, hnlN]) hprom
      (by
        intro y hy w r
        rw [evalProg_padWrapperProg M E b c k y (α n) _ _ T hb1 hbE (by simpa [hy] using hbudget)]
        have htakeA : (α n).take k = α n := List.take_of_length_le (by rw [hαlen n])
        rw [hy, htakeA, show unpadLen E b N = n from rfl,
            show c * (n + 1) ^ E + c = t from rfl,
            vecToWord_take_eq_prefixVec ht_le w, vecToWord_take_eq_prefixVec ht_le r])
    refine ⟨htr.1, fun y hy => ?_⟩
    rw [htr.2 y hy, hval (y.take n) (by simp [hy, hnlN])]
    simp [Lpad, hy, n]
  rcases hcol Lpad hLpad_in_b with ⟨c', hc', M', α', hα'len, hdec'⟩
  set E' := (E * a + b - 1) / b
  have hEa_le : E * a ≤ E' * b := by
    have hdiv := Nat.div_add_mod (E * a + b - 1) b
    have hmod : (E * a + b - 1) % b < b := Nat.mod_lt _ (by omega)
    have hadd : E * a + b - 1 + 1 = E * a + b := by omega
    dsimp only [E']
    rw [Nat.mul_comm] at hdiv
    omega
  have hE'pos : 1 ≤ E' := by
    have h1 : b ≤ E * a + b - 1 := by
      have : 1 ≤ E * a := Nat.mul_pos (by omega) ha
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  set C2 := 5 * E + 60 + 25 + 6 * a + (5 * b + 20) * (E + 3) +
    4 * (Nat.size (encodeProg M') + 1) * (c' * 2 ^ a + c' + 1)
  refine ⟨C2, by omega, unpadWrapperProg (encodeProg M') E b a c' k (L []),
    fun n => α' (padLen E b n), fun n => hα'len _, fun n => ?_⟩
  set T' := C2 * (n + 1) ^ E' + C2
  by_cases hn0 : n = 0
  · subst hn0
    have hdet : ∀ (x : Word), x.length = 0 → ∀ (w r : Fin T' → Bool),
        evalProg (unpadWrapperProg (encodeProg M') E b a c' k (L [])) x
          (α' (padLen E b 0)) (vecToWord w) (vecToWord r) T' = some (L x) := by
      intro x hx w r
      have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx
      subst hxnil
      have hbudget0 : 5 * E + 45 + floorRootCost b (0 ^ E + 1) + 15 * 0 + 6 * a +
          simStepBound (encodeProg M') (c' * (padLen E b 0 + 1) ^ a + c') ≤ T' := by
        have h0E : 0 ^ E = 0 := Nat.zero_pow (by omega)
        have hpad0 : padLen E b 0 = 0 := by simp [padLen]
        have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
        have hfr0 : floorRootCost b (0 ^ E + 1) ≤ (5 * b + 20) * (E + 3) + 10 := by
          unfold floorRootCost; rw [h0E]; simp; nlinarith
        have hsim0 : simStepBound (encodeProg M') (c' * (padLen E b 0 + 1) ^ a + c') ≤
            4 * (Nat.size (encodeProg M') + 1) * (c' * 2 ^ a + c' + 1) + 4 := by
          unfold simStepBound; rw [hpad0]; simp only [Nat.zero_add, one_pow, Nat.mul_one]
          have hle : c' + c' + 1 ≤ c' * 2 ^ a + c' + 1 := by
            have := Nat.le_mul_of_pos_right c' h2; omega
          have := Nat.mul_le_mul_left (4 * (Nat.size (encodeProg M') + 1)) hle
          omega
        dsimp only [T', C2]; simp only [Nat.zero_add, one_pow, Nat.mul_one]; omega
      rw [evalProg_unpadWrapperProg M' E b a c' k (L []) [] _ _ _ T' hb1 hbE hbudget0]
      simp
    exact S.det_closure _ 0 _ T' L hdet
  · have hn1 : 1 ≤ n := by omega
    set N := padLen E b n
    set t' := c' * (N + 1) ^ a + c'
    have hNpowLt : N ^ b < (n + 1) ^ E := padLen_pow_lt hb1 hbE hn1
    have hNa_lt : N ^ a < (n + 1) ^ E' := by
      have h1 : (N ^ a) ^ b < ((n + 1) ^ E') ^ b := by
        calc (N ^ a) ^ b = (N ^ b) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ < ((n + 1) ^ E) ^ a := Nat.pow_lt_pow_left hNpowLt (by omega)
          _ = (n + 1) ^ (E * a) := by rw [← pow_mul]
          _ ≤ (n + 1) ^ (E' * b) := Nat.pow_le_pow_right (by omega) hEa_le
          _ = ((n + 1) ^ E') ^ b := by rw [pow_mul]
      by_contra hge
      have := Nat.pow_le_pow_left (show (n + 1) ^ E' ≤ N ^ a by omega) b
      omega
    have hN1a : (N + 1) ^ a ≤ 2 ^ a * (n + 1) ^ E' := by
      have hNpos : 1 ≤ N := Nat.le_trans hn1 (le_padLen hb1 hbE)
      have h2N : N + 1 ≤ 2 * N := by omega
      calc (N + 1) ^ a ≤ (2 * N) ^ a := Nat.pow_le_pow_left h2N a
        _ = 2 ^ a * N ^ a := Nat.mul_pow 2 N a
        _ ≤ 2 ^ a * (n + 1) ^ E' := Nat.mul_le_mul_left _ (Nat.le_of_lt hNa_lt)
    have ht'1 : t' + 1 ≤ (c' * 2 ^ a + c' + 1) * (n + 1) ^ E' := by
      have h1 : 1 ≤ (n + 1) ^ E' := Nat.one_le_pow _ _ (by omega)
      have hc1 : c' * (N + 1) ^ a ≤ c' * 2 ^ a * (n + 1) ^ E' := by
        calc c' * (N + 1) ^ a ≤ c' * (2 ^ a * (n + 1) ^ E') := Nat.mul_le_mul_left c' hN1a
          _ = c' * 2 ^ a * (n + 1) ^ E' := by ring
      have hc2 : c' + 1 ≤ (c' + 1) * (n + 1) ^ E' := Nat.le_mul_of_pos_right (c' + 1) h1
      dsimp only [t']
      calc c' * (N + 1) ^ a + c' + 1 = c' * (N + 1) ^ a + (c' + 1) := by omega
        _ ≤ c' * 2 ^ a * (n + 1) ^ E' + (c' + 1) * (n + 1) ^ E' := Nat.add_le_add hc1 hc2
        _ = (c' * 2 ^ a + c' + 1) * (n + 1) ^ E' := by ring
    have hszE : Nat.size (n ^ E + 1) ≤ E * (n + 1) + 2 := by
      have hle : n ^ E + 1 ≤ 2 ^ (E * (n + 1) + 1) := by
        have h2n : n ≤ 2 ^ n := nat_le_two_pow n
        have hpow : n ^ E ≤ 2 ^ (E * n) := by
          calc n ^ E ≤ (2 ^ n) ^ E := Nat.pow_le_pow_left h2n E
            _ = 2 ^ (n * E) := by rw [← pow_mul]
            _ = 2 ^ (E * n) := by rw [Nat.mul_comm]
        have hEn : E * n + 1 ≤ E * (n + 1) + 1 := by nlinarith
        have h1 : 2 ^ (E * n) + 1 ≤ 2 ^ (E * n + 1) := by
          rw [pow_succ']; have := Nat.one_le_pow (E * n) 2 (by omega); omega
        exact Nat.le_trans (by omega) (Nat.pow_le_pow_right (by omega) hEn)
      have hlt : n ^ E + 1 < 2 ^ (E * (n + 1) + 2) := by
        rw [pow_succ']; have := Nat.one_le_pow (E * (n + 1) + 1) 2 (by omega); omega
      exact Nat.size_le.mpr hlt
    have hnE' : n + 1 ≤ (n + 1) ^ E' := Nat.le_self_pow (by omega) (n + 1)
    have hfrB : floorRootCost b (n ^ E + 1) ≤ (5 * b + 20) * (E + 3) * (n + 1) ^ E' + 10 := by
      unfold floorRootCost
      have h1 : 1 ≤ (n + 1) ^ E' := Nat.one_le_pow _ _ (by omega)
      have hsz2 : Nat.size (n ^ E + 1) + 1 ≤ (E + 3) * (n + 1) ^ E' := by nlinarith
      have := Nat.mul_le_mul_right (5 * b + 20) hsz2
      nlinarith
    have hsimB' : simStepBound (encodeProg M') t' ≤
        4 * (Nat.size (encodeProg M') + 1) * (c' * 2 ^ a + c' + 1) * (n + 1) ^ E' + 4 := by
      unfold simStepBound
      have hmul := Nat.mul_le_mul_left (4 * (Nat.size (encodeProg M') + 1)) ht'1
      calc 4 * (Nat.size (encodeProg M') + 1) * (t' + 1) + 4
          ≤ 4 * (Nat.size (encodeProg M') + 1) * ((c' * 2 ^ a + c' + 1) * (n + 1) ^ E') + 4 := by
            omega
        _ = 4 * (Nat.size (encodeProg M') + 1) * (c' * 2 ^ a + c' + 1) * (n + 1) ^ E' + 4 := by ring
    have hbudget : 5 * E + 45 + floorRootCost b (n ^ E + 1) + 15 * n + 6 * a +
        simStepBound (encodeProg M') t' ≤ T' := by
      have h1 : 1 ≤ (n + 1) ^ E' := Nat.one_le_pow _ _ (by omega)
      have hn15 : 15 * n ≤ 25 * (n + 1) ^ E' := by nlinarith
      have hconst : (5 * E + 45 + 10 + 6 * a + 4) ≤ (5 * E + 60 + 6 * a) * (n + 1) ^ E' := by
        have hle : 5 * E + 45 + 10 + 6 * a + 4 ≤ 5 * E + 60 + 6 * a := by omega
        exact Nat.le_trans hle (Nat.le_mul_of_pos_right _ h1)
      dsimp only [T', C2]
      nlinarith
    have ht'_le : t' ≤ T' := by
      unfold simStepBound at hbudget
      have hpos : 1 ≤ 4 * (Nat.size (encodeProg M') + 1) := by omega
      have : t' + 1 ≤ 4 * (Nat.size (encodeProg M') + 1) * (t' + 1) := Nat.le_mul_of_pos_left _ hpos
      omega
    rcases hdec' N with ⟨hprom', hval'⟩
    have hNge : n ≤ N := le_padLen hb1 hbE
    let φ : Word → Word := fun x => x ++ List.replicate (N - n) false
    have hφlen : ∀ x : Word, x.length = n → (φ x).length = N := by
      intro x hx; simp [φ, hx]; omega
    have htr := S.sim_transfer (unpadWrapperProg (encodeProg M') E b a c' k (L [])) M' N n
      φ (α' N) (α' N) t' T' ht'_le hφlen hprom'
      (by
        intro x hx w r
        rw [evalProg_unpadWrapperProg M' E b a c' k (L []) x (α' N) _ _ T' hb1 hbE
              (by simpa [hx] using hbudget)]
        have htakeA : (α' N).take k = α' N := List.take_of_length_le (by rw [hα'len N])
        simp only [hx, hn0, ↓reduceIte, htakeA]
        rw [show padLen E b n = N from rfl, show c' * (N + 1) ^ a + c' = t' from rfl,
            vecToWord_take_eq_prefixVec ht'_le w, vecToWord_take_eq_prefixVec ht'_le r])
    refine ⟨htr.1, fun x hx => ?_⟩
    rw [htr.2 x hx, hval' (φ x) (hφlen x hx)]
    have hunp : unpadLen E b (φ x).length = n := by
      rw [hφlen x hx]; exact unpadLen_padLen hb1 hbE hn1
    have htake : (φ x).take n = x := by
      have h1 : n ≤ x.length := by omega
      have h2 : x.length ≤ n := by omega
      simp [φ, List.take_append_of_le_length h1, List.take_of_length_le h2]
    simp [Lpad, hunp, htake]

/-- Full pure-integer translational collapse lemma: if `𝒞_S(n^b)/k ⊆ 𝒞_S(n^a)/k` for some
`1 ≤ a < b`, then `𝒞_S(n^E)/k ⊆ 𝒞_S(n^a)/k` for every polynomial exponent `E : Nat`. -/
theorem poly_pad_translation {S : SemanticSpec} {a b k : Nat} (ha : 1 ≤ a) (hab : a < b)
    (hcol : ∀ L, InSemanticPolyClass S b k L → InSemanticPolyClass S a k L) :
    ∀ E L, InSemanticPolyClass S E k L → InSemanticPolyClass S a k L := by
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ih =>
      intro L hL
      by_cases hle : E ≤ b
      · exact hcol L (inSemanticPolyClass_mono hle (Nat.le_refl k) hL)
      · have hbE : b < E := by omega
        have hstep := poly_pad_step ha hab hbE hcol L hL
        have hlt : (E * a + b - 1) / b < E := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have h1 : E * a + E ≤ E * b := by
            have : a + 1 ≤ b := by omega
            calc E * a + E = E * (a + 1) := by ring
              _ ≤ E * b := Nat.mul_le_mul_left E this
          omega
        exact ih _ hlt L hstep

end PaddingAndClockedHelpers


/-!
### Tight Arbitrary-Polynomial Hierarchy Corollaries

Combining `poly_pad_translation` with `fst05_unified_semantic_hierarchy_k_vs_1` sharpens the
arbitrary-exponent separation to every strict polynomial step `1 ≤ a < b` for `/1` vs. `/1`,
`/0` vs. `/1`, and `/k` vs. `/k` (`k ≥ 1`), uniformly across every `SemanticSpec`.
-/

/-- **Tight `/1` vs. `/1` semantic time hierarchy:** for every `SemanticSpec S` and every
`1 ≤ a < b`, there exists a language in `𝒞_S(n^b)/1 \ 𝒞_S(n^a)/1`. -/
theorem fst05_tight_semantic_hierarchy_one_bit (S : SemanticSpec) (a b : Nat)
    (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InSemanticPolyClass S b 1 L ∧ ¬ InSemanticPolyClass S a 1 L := by
  by_contra h
  push Not at h
  have hcol := poly_pad_translation ha hab h (treeTargetExp 1 a)
  rcases fst05_unified_semantic_hierarchy_k_vs_1 S 1 a (treeTargetExp 1 a) ha (Nat.le_refl _) with
    ⟨L, hLb, hLna⟩
  exact hLna (hcol L hLb)

/-- **Tight `/0` vs. `/1` semantic time hierarchy:** for every `SemanticSpec S` and every
`1 ≤ a < b`, there exists a language in `𝒞_S(n^b)/1 \ 𝒞_S(n^a)/0`. -/
theorem fst05_tight_semantic_hierarchy_zero_vs_one (S : SemanticSpec) (a b : Nat)
    (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InSemanticPolyClass S b 1 L ∧ ¬ InSemanticPolyClass S a 0 L := by
  rcases fst05_tight_semantic_hierarchy_one_bit S a b ha hab with ⟨L, hLb, hLna⟩
  exact ⟨L, hLb, fun h0 => hLna (inSemanticPolyClass_mono (Nat.le_refl a) (Nat.zero_le 1) h0)⟩

/-- **Tight `/k` vs. `/k` semantic time hierarchy:** for every `SemanticSpec S`, every advice width
`k ≥ 1`, and every `1 ≤ a < b`, there exists a language in `𝒞_S(n^b)/k \ 𝒞_S(n^a)/k`. -/
theorem fst05_tight_semantic_hierarchy_k_bit (S : SemanticSpec) (k a b : Nat)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InSemanticPolyClass S b k L ∧ ¬ InSemanticPolyClass S a k L := by
  by_contra h
  push Not at h
  have hcol := poly_pad_translation ha hab h (treeTargetExp k a)
  rcases fst05_unified_semantic_hierarchy_k_vs_1 S k a (treeTargetExp k a) ha (Nat.le_refl _) with
    ⟨L, hL1, hLna⟩
  exact hLna (hcol L (inSemanticPolyClass_mono (Nat.le_refl _) hk hL1))

/-!
## 2. All Five Concrete Semantic Classes, Inclusions, and Flagship Hierarchy Theorem
-/

section ConcreteFiveClasses

/-- Polynomial-time deterministic complexity class `DTIME(O(n^a))/k`. -/
def InDTIME (a k : Nat) (L : Word → Bool) : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ InDTimeClass (fun n => c * (n + 1) ^ a + c) (fun _ => k) L

/-- Polynomial-time one-sided randomized complexity class `RTIME(O(n^a))/k` (`RP`). -/
def InRTIME (a k : Nat) (L : Word → Bool) : Prop :=
  InSemanticPolyClass rtimeSpec a k L

/-- Polynomial-time zero-error randomized complexity class `ZPTIME(O(n^a))/k` (`ZPP`). -/
def InZPTIME (a k : Nat) (L : Word → Bool) : Prop :=
  InSemanticPolyClass zptimeSpec a k L

/-- Polynomial-time two-sided bounded-error randomized complexity class `BPTIME(O(n^a))/k` (`BPP`). -/
def InBPTIME (a k : Nat) (L : Word → Bool) : Prop :=
  InSemanticPolyClass bptimeSpec a k L

/-- Polynomial-time Merlin–Arthur complexity class `MATIME(O(n^a))/k` (`MA`). -/
def InMATIME (a k : Nat) (L : Word → Bool) : Prop :=
  InSemanticPolyClass matimeSpec a k L

/-- Polynomial-time symmetric nondeterministic class `(NTIME ∩ co-NTIME)(O(n^a))/k`. -/
def InNPInterCoNP (a k : Nat) (L : Word → Bool) : Prop :=
  InSemanticPolyClass npInterCoNPSpec a k L

/-- Every language in `InDTIME a k L` belongs to `InSemanticPolyClass S a k L` for every
`SemanticSpec S`. -/
theorem inDTIME_sub_semantic (S : SemanticSpec) {a k : Nat} {L : Word → Bool}
    (h : InDTIME a k L) : InSemanticPolyClass S a k L := by
  rcases h with ⟨c, hc, hdet⟩
  exact ⟨c, hc, inDTimeClass_subset_semantic S hdet⟩

/-- Deterministic inclusion into `RTIME`: `DTIME(O(n^a))/k ⊆ RTIME(O(n^a))/k`. -/
theorem inDTIME_sub_inRTIME {a k : Nat} {L : Word → Bool} (h : InDTIME a k L) :
    InRTIME a k L := inDTIME_sub_semantic rtimeSpec h

/-- Deterministic inclusion into `ZPTIME`: `DTIME(O(n^a))/k ⊆ ZPTIME(O(n^a))/k`. -/
theorem inDTIME_sub_inZPTIME {a k : Nat} {L : Word → Bool} (h : InDTIME a k L) :
    InZPTIME a k L := inDTIME_sub_semantic zptimeSpec h

/-- Deterministic inclusion into `BPTIME`: `DTIME(O(n^a))/k ⊆ BPTIME(O(n^a))/k`. -/
theorem inDTIME_sub_inBPTIME {a k : Nat} {L : Word → Bool} (h : InDTIME a k L) :
    InBPTIME a k L := inDTIME_sub_semantic bptimeSpec h

/-- Deterministic inclusion into `MATIME`: `DTIME(O(n^a))/k ⊆ MATIME(O(n^a))/k`. -/
theorem inDTIME_sub_inMATIME {a k : Nat} {L : Word → Bool} (h : InDTIME a k L) :
    InMATIME a k L := inDTIME_sub_semantic matimeSpec h

/-- Deterministic inclusion into `NTIME ∩ co-NTIME`: `DTIME(O(n^a))/k ⊆ (NTIME ∩ co-NTIME)(O(n^a))/k`. -/
theorem inDTIME_sub_inNPInterCoNP {a k : Nat} {L : Word → Bool} (h : InDTIME a k L) :
    InNPInterCoNP a k L := inDTIME_sub_semantic npInterCoNPSpec h

/-- Zero-error randomized time is contained in one-sided error randomized time:
`ZPTIME(O(n^a))/k ⊆ RTIME(O(n^a))/k`. -/
theorem inZPTIME_sub_inRTIME {a k : Nat} {L : Word → Bool} (h : InZPTIME a k L) :
    InRTIME a k L := by
  rcases h with ⟨c, hc, M, α, hlen, hdec⟩
  refine ⟨c, hc, M, α, hlen, fun n => ?_⟩
  rcases hdec n with ⟨hprom, hval⟩
  refine ⟨fun x hx => ?_, hval⟩
  rcases hprom x hx with ⟨h0, _⟩ | ⟨_, hhi⟩
  · exact Or.inl h0
  · exact Or.inr hhi

/-- Parameterized single-simulation polynomial wrapper computing `t = c * (|x| + 1)^a + c` into
register `3` and universally simulating `decodeProg code` with configurable witness/coin tape specs
`wSrc`, `rSrc`. -/
def polySimWrapperProg (code a c k : Nat) (wSrc rSrc : TapeSpec) : AdvProg where
  body :=
    .seq (.assign 1 (.bin .add .lenX (.const 1)))
      (.seq (powConstStmt a 1 2 4)
        (.seq (.assign 3 (.bin .add (.bin .mul (.const c) (.reg 2)) (.const c)))
          (.sim (.const code) (.sliceX (.const 0) .lenX) (.sliceA (.const 0) (.const k))
            wSrc rSrc (.reg 3) 0)))
  outReg := 0

/-- Exact evaluation of `polySimWrapperProg` whenever `wSrc`, `rSrc` have cost `≤ 4` and depend
only on register `3` (`t`). -/
theorem evalProg_polySimWrapperProg (M : AdvProg) (a c k : Nat) (wSrc rSrc : TapeSpec)
    (wVal rVal : Word) (hwc : wSrc.cost ≤ 4) (hrc : rSrc.cost ≤ 4)
    (x α w r : Word) (budget : Nat)
    (hwEq : ∀ rg : Nat → Nat, rg 3 = c * (x.length + 1) ^ a + c →
      evalTape x α w r rg wSrc = wVal)
    (hrEq : ∀ rg : Nat → Nat, rg 3 = c * (x.length + 1) ^ a + c →
      evalTape x α w r rg rSrc = rVal)
    (ht : 5 * a + 28 + simStepBound (encodeProg M) (c * (x.length + 1) ^ a + c) ≤ budget) :
    evalProg (polySimWrapperProg (encodeProg M) a c k wSrc rSrc) x α w r budget =
      evalProg M x (α.take k) wVal rVal (c * (x.length + 1) ^ a + c) := by
  set t := c * (x.length + 1) ^ a + c
  have h1 : RunsTo (.assign 1 (.bin .add .lenX (.const 1))) x α w r (fun _ => 0) budget
      (Function.update (fun _ => 0) 1 (x.length + 1)) 3 := by
    simpa [Expr.cost, evalExpr, evalBinOp] using
      runsTo_assign 1 (.bin .add .lenX (.const 1)) x α w r (fun _ => 0) budget
        (by simp [Expr.cost]; omega)
  set s1 := Function.update (fun _ => 0) 1 (x.length + 1)
  have h1_1 : s1 1 = x.length + 1 := by simp [s1]
  have hrest : ∀ b1, budget - 3 ≤ b1 → b1 ≤ budget →
      ∃ sF, RunsTo
        (.seq (powConstStmt a 1 2 4)
          (.seq (.assign 3 (.bin .add (.bin .mul (.const c) (.reg 2)) (.const c)))
            (.sim (.const (encodeProg M)) (.sliceX (.const 0) .lenX) (.sliceA (.const 0) (.const k))
              wSrc rSrc (.reg 3) 0)))
        x α w r s1 b1 sF (5 * a + 25 + simStepBound (encodeProg M) t) ∧
        decodeTri (sF 0) = evalProg M x (α.take k) wVal rVal t := by
    intro b1 hb1 _
    rcases powConstStmt_spec a 1 2 4 (by decide) (by decide) (by decide)
      x α w r s1 b1 (by omega) with ⟨s2, h2, hs2_2, _⟩
    have hs2_2' : s2 2 = (x.length + 1) ^ a := by rw [hs2_2, h1_1]
    have hrest2 : ∀ b2, b1 - (5 * a + 2) ≤ b2 → b2 ≤ b1 →
        ∃ sF, RunsTo
          (.seq (.assign 3 (.bin .add (.bin .mul (.const c) (.reg 2)) (.const c)))
            (.sim (.const (encodeProg M)) (.sliceX (.const 0) .lenX) (.sliceA (.const 0) (.const k))
              wSrc rSrc (.reg 3) 0))
          x α w r s2 b2 sF (23 + simStepBound (encodeProg M) t) ∧
          decodeTri (sF 0) = evalProg M x (α.take k) wVal rVal t := by
      intro b2 hb2 _
      have h3 : RunsTo (.assign 3 (.bin .add (.bin .mul (.const c) (.reg 2)) (.const c)))
          x α w r s2 b2 (Function.update s2 3 t) 5 := by
        simpa [Expr.cost, evalExpr, evalBinOp, hs2_2', t] using
          runsTo_assign 3 (.bin .add (.bin .mul (.const c) (.reg 2)) (.const c))
            x α w r s2 b2 (by simp [Expr.cost]; omega)
      set s3 := Function.update s2 3 t
      have hs3_3 : s3 3 = t := by simp [s3]
      have hrest3 : ∀ b3, b2 - 5 ≤ b3 → b3 ≤ b2 →
          ∃ sF, RunsTo
            (.sim (.const (encodeProg M)) (.sliceX (.const 0) .lenX) (.sliceA (.const 0) (.const k))
              wSrc rSrc (.reg 3) 0)
            x α w r s3 b3 sF (18 + simStepBound (encodeProg M) t) ∧
            decodeTri (sF 0) = evalProg M x (α.take k) wVal rVal t := by
        intro b3 hb3 _
        have hcsX : (TapeSpec.sliceX (.const 0) .lenX).cost = 3 := rfl
        have hcsA : (TapeSpec.sliceA (.const 0) (.const k)).cost = 3 := rfl
        have hsim := (runsTo_sim (.const (encodeProg M)) (.sliceX (.const 0) .lenX)
          (.sliceA (.const 0) (.const k)) wSrc rSrc (.reg 3) 0 x α w r s3 b3
          (by simp only [Expr.cost, hcsX, hcsA, evalExpr, hs3_3]; omega)).weaken
          (cost' := 18 + simStepBound (encodeProg M) t) (Nat.le_refl b3)
          (by simp only [Expr.cost, hcsX, hcsA, evalExpr, hs3_3]; omega) (by omega)
        refine ⟨_, hsim, ?_⟩
        have hdrop0 : (x.drop 0).take x.length = x := by simp
        have hadv0 : (α.drop 0).take k = α.take k := by simp
        rw [Function.update_self, decodeTri_encodeTri, runUniv]
        simp only [evalExpr, hs3_3]
        rw [decodeProg_encodeProg, hwEq s3 hs3_3, hrEq s3 hs3_3]
        simp only [evalTape, evalExpr, hdrop0, hadv0]
      rcases runsTo_seq_exists h3 hrest3 (by omega) with ⟨sF, hrun, hres⟩
      exact ⟨sF, hrun.weaken (Nat.le_refl b2) (by omega) (by omega), hres⟩
    rcases runsTo_seq_exists h2 hrest2 (by omega) with ⟨sF, hrun, hres⟩
    exact ⟨sF, hrun.weaken (Nat.le_refl b1) (by omega) (by omega), hres⟩
  rcases runsTo_seq_exists h1 hrest (by omega) with ⟨sF, hrun, hres⟩
  rw [evalProg_of_runsTo hrun]
  exact hres

/-- Helper linear domination bound for `polySimWrapperProg` runtime. -/
private theorem polySimWrapper_budget_le (code a c n : Nat) :
    let C := 5 * a + 36 + 4 * (Nat.size code + 1) * (c + 1)
    let t := c * (n + 1) ^ a + c
    let T := C * (n + 1) ^ a + C
    t ≤ T ∧ 5 * a + 28 + simStepBound code t ≤ T := by
  intro C t T
  have hpow : 1 ≤ (n + 1) ^ a := Nat.one_le_pow a (n + 1) (by omega)
  have h1 : 1 ≤ Nat.size code + 1 := by omega
  have hsim : simStepBound code t ≤ 4 * (Nat.size code + 1) * (c + 1) * (n + 1) ^ a +
      4 * (Nat.size code + 1) * (c + 1) + 4 := by
    unfold simStepBound
    have ht1 : t + 1 ≤ (c + 1) * (n + 1) ^ a + (c + 1) := by
      dsimp only [t]
      have : c * (n + 1) ^ a ≤ (c + 1) * (n + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
      omega
    calc 4 * (Nat.size code + 1) * (t + 1) + 4
        ≤ 4 * (Nat.size code + 1) * ((c + 1) * (n + 1) ^ a + (c + 1)) + 4 := by
          have := Nat.mul_le_mul_left (4 * (Nat.size code + 1)) ht1; omega
      _ = 4 * (Nat.size code + 1) * (c + 1) * (n + 1) ^ a +
            4 * (Nat.size code + 1) * (c + 1) + 4 := by ring
  have h2 : 4 * (Nat.size code + 1) * (c + 1) * (n + 1) ^ a +
      4 * (Nat.size code + 1) * (c + 1) + (5 * a + 32) ≤ T := by
    have hmul : (5 * a + 36) * 1 ≤ (5 * a + 36) * (n + 1) ^ a := Nat.mul_le_mul_left _ hpow
    have hexp : T =
        (5 * a + 36) * (n + 1) ^ a + 4 * (Nat.size code + 1) * (c + 1) * (n + 1) ^ a +
        (5 * a + 36) + 4 * (Nat.size code + 1) * (c + 1) := by dsimp only [T, C]; ring
    rw [hexp]; omega
  have ht_le : t ≤ T := by
    unfold simStepBound at hsim
    have hmul1 : t + 1 ≤ 4 * (Nat.size code + 1) * (t + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact ⟨ht_le, by omega⟩

/-- Two-sided bounded-error randomized time is contained in Merlin–Arthur time with identical
polynomial exponent and advice width: `BPTIME(O(n^a))/k ⊆ MATIME(O(n^a))/k`. -/
theorem inBPTIME_sub_inMATIME {a k : Nat} {L : Word → Bool} (h : InBPTIME a k L) :
    InMATIME a k L := by
  rcases h with ⟨c, _, M, α, hlen, hdec⟩
  let M' := polySimWrapperProg (encodeProg M) a c k (.bitsNat (.reg 3) (.const 0)) (.sliceR (.reg 3))
  let C := 5 * a + 36 + 4 * (Nat.size (encodeProg M) + 1) * (c + 1)
  refine ⟨C, by dsimp only [C]; omega, M', α, hlen, fun n => ?_⟩
  rcases hdec n with ⟨hprom, hval⟩
  set t := c * (n + 1) ^ a + c
  set T := C * (n + 1) ^ a + C
  have hdom := polySimWrapper_budget_le (encodeProg M) a c n
  have ht_le : t ≤ T := hdom.1
  have hbud : 5 * a + 28 + simStepBound (encodeProg M) t ≤ T := hdom.2
  have hcnt : ∀ (x : Word), x.length = n → ∀ (w : Fin T → Bool),
      accCountMA M' x (α n) w = 2 ^ (T - t) * accCountR M x (α n) t := by
    intro x hx w
    have htakeA : (α n).take k = α n := List.take_of_length_le (by rw [hlen n])
    have hstep : ∀ (r : Fin T → Bool),
        evalProg M' x (α n) (vecToWord w) (vecToWord r) T =
          evalProg M x (α n) (bitsOf t 0) (vecToWord (prefixVec ht_le r)) t := by
      intro r
      have hev := evalProg_polySimWrapperProg M a c k
        (.bitsNat (.reg 3) (.const 0)) (.sliceR (.reg 3))
        (bitsOf t 0) ((vecToWord r).take t) (by simp [TapeSpec.cost, Expr.cost])
        (by simp [TapeSpec.cost, Expr.cost]) x (α n) (vecToWord w) (vecToWord r) T
        (fun rg h3 => by simp [evalTape, evalExpr, h3, hx, t])
        (fun rg h3 => by simp [evalTape, evalExpr, h3, hx, t])
        (by simpa [hx, t] using hbud)
      simpa [M', htakeA, hx, t, vecToWord_take_eq_prefixVec ht_le r] using hev
    have hcard :
        (Finset.univ.filter (fun r : Fin T → Bool =>
            evalProg M' x (α n) (vecToWord w) (vecToWord r) T = some true)).card =
          2 ^ (T - t) * accCountR M x (α n) t := by
      have hfilt : Finset.univ.filter (fun r : Fin T → Bool =>
            evalProg M' x (α n) (vecToWord w) (vecToWord r) T = some true) =
          Finset.univ.filter (fun r : Fin T → Bool =>
            evalProg M x (α n) (bitsOf t 0) (vecToWord (prefixVec ht_le r)) t = some true) := by
        ext r; simp [hstep r]
      rw [hfilt]
      simpa [accCountR] using
        card_prefix_lift ht_le (fun rv : Fin t → Bool =>
          evalProg M x (α n) (bitsOf t 0) (vecToWord rv) t = some true)
    simpa [accCountMA] using hcard
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hprom x hx with hlo | hhi
    · refine Or.inr (fun w => ?_)
      rw [hcnt x hx w]
      simpa using (pow2_scale_ge_iff (p := 1) (q := 3) ht_le).mpr (by simpa using hlo)
    · refine Or.inl ⟨fun _ => false, ?_⟩
      rw [hcnt x hx]
      simpa using (pow2_scale_le_iff (p := 2) (q := 3) ht_le).mpr (by simpa using hhi)
  · rw [← hval x hx]
    unfold matimeSpec bptimeSpec matimeVal bptimeVal
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨w, hw⟩
      rw [hcnt x hx w] at hw
      exact (pow2_scale_le_iff (p := 2) (q := 3) ht_le).mp hw
    · intro hhi
      refine ⟨fun _ => false, ?_⟩
      rw [hcnt x hx]
      exact (pow2_scale_le_iff (p := 2) (q := 3) ht_le).mpr hhi

/-- Zero-error randomized time is contained in `NTIME ∩ co-NTIME` with identical polynomial
exponent and advice width: `ZPTIME(O(n^a))/k ⊆ (NTIME ∩ co-NTIME)(O(n^a))/k`. -/
theorem inZPTIME_sub_inNPInterCoNP {a k : Nat} {L : Word → Bool} (h : InZPTIME a k L) :
    InNPInterCoNP a k L := by
  rcases h with ⟨c, _, M, α, hlen, hdec⟩
  let M' := polySimWrapperProg (encodeProg M) a c k (.bitsNat (.reg 3) (.const 0)) (.sliceW (.reg 3))
  let C := 5 * a + 36 + 4 * (Nat.size (encodeProg M) + 1) * (c + 1)
  refine ⟨C, by dsimp only [C]; omega, M', α, hlen, fun n => ?_⟩
  rcases hdec n with ⟨hprom, hval⟩
  dsimp only at hprom hval
  set t := c * (n + 1) ^ a + c
  set T := C * (n + 1) ^ a + C
  have hdom := polySimWrapper_budget_le (encodeProg M) a c n
  have ht_le : t ≤ T := hdom.1
  have hbud : 5 * a + 28 + simStepBound (encodeProg M) t ≤ T := hdom.2
  have hstep : ∀ (x : Word), x.length = n → ∀ (w : Fin T → Bool),
      evalProg M' x (α n) (vecToWord w) (bitsOf T 0) T =
        evalProg M x (α n) (bitsOf t 0) (vecToWord (prefixVec ht_le w)) t := by
    intro x hx w
    have htakeA : (α n).take k = α n := List.take_of_length_le (by rw [hlen n])
    have hev := evalProg_polySimWrapperProg M a c k
      (.bitsNat (.reg 3) (.const 0)) (.sliceW (.reg 3))
      (bitsOf t 0) ((vecToWord w).take t) (by simp [TapeSpec.cost, Expr.cost])
      (by simp [TapeSpec.cost, Expr.cost]) x (α n) (vecToWord w) (bitsOf T 0) T
      (fun rg h3 => by simp [evalTape, evalExpr, h3, hx, t])
      (fun rg h3 => by simp [evalTape, evalExpr, h3, hx, t])
      (by simpa [hx, t] using hbud)
    simpa [M', htakeA, hx, t, vecToWord_take_eq_prefixVec ht_le w] using hev
  have hyIff : ∀ x, x.length = n → (hasYesWitness M' x (α n) T ↔ 0 < accCountR M x (α n) t) := by
    intro x hx
    constructor
    · rintro ⟨w, hw⟩
      rw [hstep x hx w] at hw
      unfold accCountR
      exact Finset.card_pos.mpr
        ⟨prefixVec ht_le w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw⟩
    · intro hpos
      unfold accCountR at hpos
      rcases Finset.card_pos.mp hpos with ⟨rv, hrv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrv
      let w : Fin T → Bool := fun j => if hj : j.val < t then rv ⟨j.val, hj⟩ else false
      have hpfx : prefixVec ht_le w = rv := by
        ext j; simp [prefixVec, w, j.isLt]
      refine ⟨w, ?_⟩
      rw [hstep x hx w, hpfx]
      exact hrv
  have hnIff : ∀ x, x.length = n → (hasNoWitness M' x (α n) T ↔ 0 < rejCountR M x (α n) t) := by
    intro x hx
    constructor
    · rintro ⟨w, hw⟩
      rw [hstep x hx w] at hw
      unfold rejCountR
      exact Finset.card_pos.mpr
        ⟨prefixVec ht_le w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw⟩
    · intro hpos
      unfold rejCountR at hpos
      rcases Finset.card_pos.mp hpos with ⟨rv, hrv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrv
      let w : Fin T → Bool := fun j => if hj : j.val < t then rv ⟨j.val, hj⟩ else false
      have hpfx : prefixVec ht_le w = rv := by
        ext j; simp [prefixVec, w, j.isLt]
      refine ⟨w, ?_⟩
      rw [hstep x hx w, hpfx]
      exact hrv
  have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · show hasYesWitness M' x (α n) T ↔ ¬ hasNoWitness M' x (α n) T
    rw [hyIff x hx, hnIff x hx]
    rcases hprom x hx with ⟨h0, hr⟩ | ⟨h0, ha⟩ <;> constructor <;> intro h <;> omega
  · rw [← hval x hx]
    dsimp only [npInterCoNPSpec, zptimeSpec, npInterCoNPVal, zptimeVal]
    rw [decide_eq_decide]
    change hasYesWitness M' x (α n) T ↔ 2 ^ t ≤ 2 * accCountR M x (α n) t
    rw [hyIff x hx]
    rcases hprom x hx with ⟨h0, _⟩ | ⟨_, ha⟩ <;> constructor <;> intro h <;> omega

/-- `NTIME ∩ co-NTIME` is contained in `MATIME` with identical polynomial exponent and advice
width: `(NTIME ∩ co-NTIME)(O(n^a))/k ⊆ MATIME(O(n^a))/k`. -/
theorem inNPInterCoNP_sub_inMATIME {a k : Nat} {L : Word → Bool} (h : InNPInterCoNP a k L) :
    InMATIME a k L := by
  rcases h with ⟨c, _, M, α, hlen, hdec⟩
  let M' := polySimWrapperProg (encodeProg M) a c k (.sliceW (.reg 3)) (.bitsNat (.reg 3) (.const 0))
  let C := 5 * a + 36 + 4 * (Nat.size (encodeProg M) + 1) * (c + 1)
  refine ⟨C, by dsimp only [C]; omega, M', α, hlen, fun n => ?_⟩
  rcases hdec n with ⟨hprom, hval⟩
  set t := c * (n + 1) ^ a + c
  set T := C * (n + 1) ^ a + C
  have hdom := polySimWrapper_budget_le (encodeProg M) a c n
  have ht_le : t ≤ T := hdom.1
  have hbud : 5 * a + 28 + simStepBound (encodeProg M) t ≤ T := hdom.2
  have hstep : ∀ (x : Word), x.length = n → ∀ (w r : Fin T → Bool),
      evalProg M' x (α n) (vecToWord w) (vecToWord r) T =
        evalProg M x (α n) (vecToWord (prefixVec ht_le w)) (bitsOf t 0) t := by
    intro x hx w r
    have htakeA : (α n).take k = α n := List.take_of_length_le (by rw [hlen n])
    have hev := evalProg_polySimWrapperProg M a c k
      (.sliceW (.reg 3)) (.bitsNat (.reg 3) (.const 0))
      ((vecToWord w).take t) (bitsOf t 0) (by simp [TapeSpec.cost, Expr.cost])
      (by simp [TapeSpec.cost, Expr.cost]) x (α n) (vecToWord w) (vecToWord r) T
      (fun rg h3 => by simp [evalTape, evalExpr, h3, hx, t])
      (fun rg h3 => by simp [evalTape, evalExpr, h3, hx, t])
      (by simpa [hx, t] using hbud)
    simpa [M', htakeA, hx, t, vecToWord_take_eq_prefixVec ht_le w] using hev
  have hcnt : ∀ (x : Word), x.length = n → ∀ (w : Fin T → Bool),
      accCountMA M' x (α n) w =
        if evalProg M x (α n) (vecToWord (prefixVec ht_le w)) (bitsOf t 0) t = some true
        then 2 ^ T else 0 := by
    intro x hx w
    unfold accCountMA
    split_ifs with hev
    · have hfilt : Finset.univ.filter (fun r : Fin T → Bool =>
          evalProg M' x (α n) (vecToWord w) (vecToWord r) T = some true) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep x hx w r, hev]
      simp [hfilt]
    · have hfilt : Finset.univ.filter (fun r : Fin T → Bool =>
          evalProg M' x (α n) (vecToWord w) (vecToWord r) T = some true) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep x hx w r, hev,
          Finset.notMem_empty]
      simp [hfilt]
  have h2T : 0 < 2 ^ T := Nat.two_pow_pos T
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · show (∃ w : Fin T → Bool, 2 * 2 ^ T ≤ 3 * accCountMA M' x (α n) w) ∨
        (∀ w : Fin T → Bool, 3 * accCountMA M' x (α n) w ≤ 2 ^ T)
    by_cases hy : hasYesWitness M x (α n) t
    · rcases hy with ⟨wv, hwv⟩
      let w : Fin T → Bool := fun j => if hj : j.val < t then wv ⟨j.val, hj⟩ else false
      have hpfx : prefixVec ht_le w = wv := by ext j; simp [prefixVec, w, j.isLt]
      refine Or.inl ⟨w, ?_⟩
      rw [hcnt x hx w, hpfx]
      simp only [hwv, ↓reduceIte]; omega
    · refine Or.inr (fun w => ?_)
      have hne : evalProg M x (α n) (vecToWord (prefixVec ht_le w)) (bitsOf t 0) t ≠ some true :=
        fun hev => hy ⟨prefixVec ht_le w, hev⟩
      rw [hcnt x hx w]
      simp only [hne, ↓reduceIte]; omega
  · rw [← hval x hx]
    dsimp only [matimeSpec, npInterCoNPSpec, matimeVal, npInterCoNPVal]
    rw [decide_eq_decide]
    change (∃ w : Fin T → Bool, 2 * 2 ^ T ≤ 3 * accCountMA M' x (α n) w) ↔
        hasYesWitness M x (α n) t
    constructor
    · rintro ⟨w, hw⟩
      rw [hcnt x hx w] at hw
      by_cases hev : evalProg M x (α n) (vecToWord (prefixVec ht_le w)) (bitsOf t 0) t = some true
      · exact ⟨prefixVec ht_le w, hev⟩
      · simp only [hev, ↓reduceIte] at hw; omega
    · rintro ⟨wv, hwv⟩
      let w : Fin T → Bool := fun j => if hj : j.val < t then wv ⟨j.val, hj⟩ else false
      have hpfx : prefixVec ht_le w = wv := by ext j; simp [prefixVec, w, j.isLt]
      refine ⟨w, ?_⟩
      rw [hcnt x hx w, hpfx]
      simp only [hwv, ↓reduceIte]; omega

/-! ### Individual Named Hierarchy Theorems Across All Five Semantic Classes -/

/-- Tight `/1` vs. `/1` hierarchy for `RTIME`: `∀ 1 ≤ a < b, RTIME(n^a)/1 ⊊ RTIME(n^b)/1`. -/
theorem rtime_hierarchy_one_bit {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InRTIME b 1 L ∧ ¬ InRTIME a 1 L :=
  fst05_tight_semantic_hierarchy_one_bit rtimeSpec a b ha hab

/-- Tight `/0` vs. `/1` hierarchy for `RTIME`: `∀ 1 ≤ a < b, RTIME(n^a)/0 ⊊ RTIME(n^b)/1`. -/
theorem rtime_hierarchy_zero_vs_one {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InRTIME b 1 L ∧ ¬ InRTIME a 0 L :=
  fst05_tight_semantic_hierarchy_zero_vs_one rtimeSpec a b ha hab

/-- Tight `/k` vs. `/k` hierarchy for `RTIME`: `∀ k ≥ 1, 1 ≤ a < b, RTIME(n^a)/k ⊊ RTIME(n^b)/k`. -/
theorem rtime_hierarchy_k_bit {k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InRTIME b k L ∧ ¬ InRTIME a k L :=
  fst05_tight_semantic_hierarchy_k_bit rtimeSpec k a b hk ha hab

/-- Direct `/k` vs. `/1` hierarchy for `RTIME` at `b ≥ treeTargetExp k a`. -/
theorem rtime_hierarchy_k_vs_1 {k a b : Nat} (ha : 1 ≤ a) (hb : treeTargetExp k a ≤ b) :
    ∃ L : Word → Bool, InRTIME b 1 L ∧ ¬ InRTIME a k L :=
  fst05_unified_semantic_hierarchy_k_vs_1 rtimeSpec k a b ha hb

/-- Tight `/1` vs. `/1` hierarchy for `ZPTIME`: `∀ 1 ≤ a < b, ZPTIME(n^a)/1 ⊊ ZPTIME(n^b)/1`. -/
theorem zptime_hierarchy_one_bit {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InZPTIME b 1 L ∧ ¬ InZPTIME a 1 L :=
  fst05_tight_semantic_hierarchy_one_bit zptimeSpec a b ha hab

/-- Tight `/0` vs. `/1` hierarchy for `ZPTIME`: `∀ 1 ≤ a < b, ZPTIME(n^a)/0 ⊊ ZPTIME(n^b)/1`. -/
theorem zptime_hierarchy_zero_vs_one {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InZPTIME b 1 L ∧ ¬ InZPTIME a 0 L :=
  fst05_tight_semantic_hierarchy_zero_vs_one zptimeSpec a b ha hab

/-- Tight `/k` vs. `/k` hierarchy for `ZPTIME`: `∀ k ≥ 1, 1 ≤ a < b, ZPTIME(n^a)/k ⊊ ZPTIME(n^b)/k`. -/
theorem zptime_hierarchy_k_bit {k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InZPTIME b k L ∧ ¬ InZPTIME a k L :=
  fst05_tight_semantic_hierarchy_k_bit zptimeSpec k a b hk ha hab

/-- Direct `/k` vs. `/1` hierarchy for `ZPTIME` at `b ≥ treeTargetExp k a`. -/
theorem zptime_hierarchy_k_vs_1 {k a b : Nat} (ha : 1 ≤ a) (hb : treeTargetExp k a ≤ b) :
    ∃ L : Word → Bool, InZPTIME b 1 L ∧ ¬ InZPTIME a k L :=
  fst05_unified_semantic_hierarchy_k_vs_1 zptimeSpec k a b ha hb

/-- Tight `/1` vs. `/1` hierarchy for `BPTIME`: `∀ 1 ≤ a < b, BPTIME(n^a)/1 ⊊ BPTIME(n^b)/1`. -/
theorem bptime_hierarchy_one_bit {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InBPTIME b 1 L ∧ ¬ InBPTIME a 1 L :=
  fst05_tight_semantic_hierarchy_one_bit bptimeSpec a b ha hab

/-- Tight `/0` vs. `/1` hierarchy for `BPTIME`: `∀ 1 ≤ a < b, BPTIME(n^a)/0 ⊊ BPTIME(n^b)/1`. -/
theorem bptime_hierarchy_zero_vs_one {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InBPTIME b 1 L ∧ ¬ InBPTIME a 0 L :=
  fst05_tight_semantic_hierarchy_zero_vs_one bptimeSpec a b ha hab

/-- Tight `/k` vs. `/k` hierarchy for `BPTIME`: `∀ k ≥ 1, 1 ≤ a < b, BPTIME(n^a)/k ⊊ BPTIME(n^b)/k`. -/
theorem bptime_hierarchy_k_bit {k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InBPTIME b k L ∧ ¬ InBPTIME a k L :=
  fst05_tight_semantic_hierarchy_k_bit bptimeSpec k a b hk ha hab

/-- Direct `/k` vs. `/1` hierarchy for `BPTIME` at `b ≥ treeTargetExp k a`. -/
theorem bptime_hierarchy_k_vs_1 {k a b : Nat} (ha : 1 ≤ a) (hb : treeTargetExp k a ≤ b) :
    ∃ L : Word → Bool, InBPTIME b 1 L ∧ ¬ InBPTIME a k L :=
  fst05_unified_semantic_hierarchy_k_vs_1 bptimeSpec k a b ha hb

/-- Tight `/1` vs. `/1` hierarchy for `MATIME`: `∀ 1 ≤ a < b, MATIME(n^a)/1 ⊊ MATIME(n^b)/1`. -/
theorem matime_hierarchy_one_bit {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InMATIME b 1 L ∧ ¬ InMATIME a 1 L :=
  fst05_tight_semantic_hierarchy_one_bit matimeSpec a b ha hab

/-- Tight `/0` vs. `/1` hierarchy for `MATIME`: `∀ 1 ≤ a < b, MATIME(n^a)/0 ⊊ MATIME(n^b)/1`. -/
theorem matime_hierarchy_zero_vs_one {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InMATIME b 1 L ∧ ¬ InMATIME a 0 L :=
  fst05_tight_semantic_hierarchy_zero_vs_one matimeSpec a b ha hab

/-- Tight `/k` vs. `/k` hierarchy for `MATIME`: `∀ k ≥ 1, 1 ≤ a < b, MATIME(n^a)/k ⊊ MATIME(n^b)/k`. -/
theorem matime_hierarchy_k_bit {k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InMATIME b k L ∧ ¬ InMATIME a k L :=
  fst05_tight_semantic_hierarchy_k_bit matimeSpec k a b hk ha hab

/-- Direct `/k` vs. `/1` hierarchy for `MATIME` at `b ≥ treeTargetExp k a`. -/
theorem matime_hierarchy_k_vs_1 {k a b : Nat} (ha : 1 ≤ a) (hb : treeTargetExp k a ≤ b) :
    ∃ L : Word → Bool, InMATIME b 1 L ∧ ¬ InMATIME a k L :=
  fst05_unified_semantic_hierarchy_k_vs_1 matimeSpec k a b ha hb

/-- Tight `/1` vs. `/1` hierarchy for `NTIME ∩ co-NTIME`. -/
theorem npInterCoNP_hierarchy_one_bit {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 1 L :=
  fst05_tight_semantic_hierarchy_one_bit npInterCoNPSpec a b ha hab

/-- Tight `/0` vs. `/1` hierarchy for `NTIME ∩ co-NTIME`. -/
theorem npInterCoNP_hierarchy_zero_vs_one {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 0 L :=
  fst05_tight_semantic_hierarchy_zero_vs_one npInterCoNPSpec a b ha hab

/-- Tight `/k` vs. `/k` hierarchy for `NTIME ∩ co-NTIME`. -/
theorem npInterCoNP_hierarchy_k_bit {k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Word → Bool, InNPInterCoNP b k L ∧ ¬ InNPInterCoNP a k L :=
  fst05_tight_semantic_hierarchy_k_bit npInterCoNPSpec k a b hk ha hab

/-- Direct `/k` vs. `/1` hierarchy for `NTIME ∩ co-NTIME` at `b ≥ treeTargetExp k a`. -/
theorem npInterCoNP_hierarchy_k_vs_1 {k a b : Nat} (ha : 1 ≤ a) (hb : treeTargetExp k a ≤ b) :
    ∃ L : Word → Bool, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a k L :=
  fst05_unified_semantic_hierarchy_k_vs_1 npInterCoNPSpec k a b ha hb

/-- **Flagship Five-Class Semantic Time Hierarchy Theorem (Fortnow–Santhanam–Trevisan 2005):**
uniformly across all five semantic complexity classes (`RTIME`, `ZPTIME`, `BPTIME`, `MATIME`, and
`NTIME ∩ co-NTIME`), we simultaneously obtain:
1. Tight `/1` vs. `/1` and `/0` vs. `/1` hierarchies for every strict polynomial step `1 ≤ a < b`,
2. Tight `/k` vs. `/k` hierarchies for every `k ≥ 1` and every `1 ≤ a < b`, and
3. Direct `/k` vs. `/1` advice-reduction hierarchies for every `k : Nat`, `1 ≤ a`, and
   `treeTargetExp k a ≤ b`. -/
theorem fst05_rtime_zptime_bptime_matime_npconp_hierarchies :
    (∀ a b, 1 ≤ a → a < b →
      (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a 1 L) ∧
      (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a 1 L) ∧
      (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a 1 L) ∧
      (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a 1 L) ∧
      (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 1 L)) ∧
    (∀ a b, 1 ≤ a → a < b →
      (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a 0 L) ∧
      (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a 0 L) ∧
      (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a 0 L) ∧
      (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a 0 L) ∧
      (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 0 L)) ∧
    (∀ k a b, 1 ≤ k → 1 ≤ a → a < b →
      (∃ L, InRTIME b k L ∧ ¬ InRTIME a k L) ∧
      (∃ L, InZPTIME b k L ∧ ¬ InZPTIME a k L) ∧
      (∃ L, InBPTIME b k L ∧ ¬ InBPTIME a k L) ∧
      (∃ L, InMATIME b k L ∧ ¬ InMATIME a k L) ∧
      (∃ L, InNPInterCoNP b k L ∧ ¬ InNPInterCoNP a k L)) ∧
    (∀ k a b, 1 ≤ a → treeTargetExp k a ≤ b →
      (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a k L) ∧
      (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a k L) ∧
      (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a k L) ∧
      (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a k L) ∧
      (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a k L)) := by
  refine ⟨fun a b ha hab =>
      ⟨rtime_hierarchy_one_bit ha hab, zptime_hierarchy_one_bit ha hab,
       bptime_hierarchy_one_bit ha hab, matime_hierarchy_one_bit ha hab,
       npInterCoNP_hierarchy_one_bit ha hab⟩,
    fun a b ha hab =>
      ⟨rtime_hierarchy_zero_vs_one ha hab, zptime_hierarchy_zero_vs_one ha hab,
       bptime_hierarchy_zero_vs_one ha hab, matime_hierarchy_zero_vs_one ha hab,
       npInterCoNP_hierarchy_zero_vs_one ha hab⟩,
    fun k a b hk ha hab =>
      ⟨rtime_hierarchy_k_bit hk ha hab, zptime_hierarchy_k_bit hk ha hab,
       bptime_hierarchy_k_bit hk ha hab, matime_hierarchy_k_bit hk ha hab,
       npInterCoNP_hierarchy_k_bit hk ha hab⟩,
    fun k a b ha hb =>
      ⟨rtime_hierarchy_k_vs_1 ha hb, zptime_hierarchy_k_vs_1 ha hb,
       bptime_hierarchy_k_vs_1 ha hb, matime_hierarchy_k_vs_1 ha hb,
       npInterCoNP_hierarchy_k_vs_1 ha hb⟩⟩

end ConcreteFiveClasses

/-!
## 3. Sharpness Theorems and Executable `decide` Witnesses

We establish three sharpness results demonstrating that the structural hypotheses of the
Fortnow–Santhanam–Trevisan diagonalization cannot be dropped:
1. **Unary Language Trap (`unary_lang_in_dtime_one_bit_advice`):** Every length-invariant (unary)
   language collapses into `DTIME(O(n))/1`, and hence into all five semantic classes at `(1, 1)`.
   Non-unary inputs carrying index bits are therefore indispensable.
2. **Promise-Guard Necessity (`invalid_promise_breaks_direct_sim`):** A concrete `3/8`-acceptance
   machine simultaneously violates the `RTIME`, `ZPTIME`, `BPTIME`, and `MATIME` promises at every
   input length and step budget `t ≥ 16`, while a concrete `1`-bit witness machine violates the
   `NTIME ∩ co-NTIME` promise at every `t ≥ 4`. Without the `1`-bit promise guard, direct
   universal simulation of an unpromised machine breaks semantic validity.
3. **Advice-Width Obstruction (`two_bit_advice_not_contained_in_one_bit`):** For a fixed
   `SemanticSpec`, no single `1`-bit-advice machine can decide all four functions on `{[false],
   [true]}`, whereas a single `2`-bit-advice deterministic machine decides all four in linear time.
-/

section SharpnessAndWitnesses

/-- A language is length-invariant (unary) when its value depends solely on input length `x.length`. -/
def IsUnaryLanguage (L : Word → Bool) : Prop :=
  ∀ x y : Word, x.length = y.length → L x = L y

/-- Constant-time deterministic program reading advice bit `0` and outputting `some (α[0])`. -/
def unaryAdviceProg : AdvProg where
  body := .assign 0 (.bin .add (.const 1) (.bitA (.const 0)))
  outReg := 0

/-- Exact evaluation of `unaryAdviceProg` at any budget `b ≥ 4`. -/
theorem evalProg_unaryAdviceProg (x α w r : Word) (b : Nat) (hb : 4 ≤ b) :
    evalProg unaryAdviceProg x α w r b = some ((α[0]?).getD false) := by
  have h := runsTo_assign 0 (.bin .add (.const 1) (.bitA (.const 0))) x α w r (fun _ => 0) b
    (by simp [Expr.cost]; omega)
  rw [evalProg_of_runsTo h]
  simp only [unaryAdviceProg, Function.update_self, evalExpr, evalBinOp]
  cases (α[0]?).getD false <;> rfl

/-- **Unary Language Trap Sharpness:** every length-invariant (unary) language `L` lies in
`DTIME(O(n))/1`, and therefore simultaneously in `RTIME(n)/1`, `ZPTIME(n)/1`, `BPTIME(n)/1`,
`MATIME(n)/1`, and `(NTIME ∩ co-NTIME)(n)/1`. No semantic hierarchy with `/1` advice can be
witnessed by a unary language. -/
theorem unary_lang_in_dtime_one_bit_advice {L : Word → Bool} (hun : IsUnaryLanguage L) :
    InDTIME 1 1 L ∧
    (∀ S : SemanticSpec, InSemanticPolyClass S 1 1 L) := by
  have hd : InDTIME 1 1 L := by
    refine ⟨4, by omega, unaryAdviceProg, fun n => [L (List.replicate n false)], fun _ => rfl,
      fun n x hx w r => ?_⟩
    have hbud : 4 ≤ 4 * (n + 1) ^ 1 + 4 := by omega
    rw [evalProg_unaryAdviceProg x [L (List.replicate n false)] (vecToWord w) (vecToWord r) _ hbud]
    have heq : L (List.replicate n false) = L x := hun _ _ (by simp [hx])
    simp [heq]
  exact ⟨hd, fun S => inDTIME_sub_semantic S hd⟩

/-- Concrete randomized program outputting `some true` iff `r[0] = true ∧ (r[1] = true ∨ r[2] = true)`,
giving exact acceptance probability `3/8` (strictly inside the forbidden gap `(1/3, 1/2)` of
`RTIME`, `ZPTIME`, `BPTIME`, and `MATIME` simultaneously). -/
def threeEighthsCoinProg : AdvProg where
  body := .assign 0
    (.bin .add (.const 1)
      (.bin .mul (.bitR (.const 0))
        (.bin .sub (.const 1)
          (.bin .mul (.bin .sub (.const 1) (.bitR (.const 1)))
            (.bin .sub (.const 1) (.bitR (.const 2)))))))
  outReg := 0

/-- Exact evaluation of `threeEighthsCoinProg` for every budget `b ≥ 16`. -/
theorem evalProg_threeEighthsCoinProg (x α w r : Word) (b : Nat) (hb : 16 ≤ b) :
    evalProg threeEighthsCoinProg x α w r b =
      some ((r[0]?).getD false && ((r[1]?).getD false || (r[2]?).getD false)) := by
  have h := runsTo_assign 0
    (.bin .add (.const 1)
      (.bin .mul (.bitR (.const 0))
        (.bin .sub (.const 1)
          (.bin .mul (.bin .sub (.const 1) (.bitR (.const 1)))
            (.bin .sub (.const 1) (.bitR (.const 2)))))))
    x α w r (fun _ => 0) b (by simp [Expr.cost]; omega)
  rw [evalProg_of_runsTo h]
  simp only [threeEighthsCoinProg, Function.update_self, evalExpr, evalBinOp]
  cases (r[0]?).getD false <;> cases (r[1]?).getD false <;> cases (r[2]?).getD false <;> rfl

/-- Splitting a bit-vector of length `t ≥ 3` into its first `3` bits and remaining `t - 3` bits. -/
private def splitHead3 {t : Nat} (ht : 3 ≤ t) :
    (Fin t → Bool) ≃ (Fin 3 → Bool) × (Fin (t - 3) → Bool) where
  toFun v := (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨j.val + 3, by omega⟩)
  invFun p k := if hk : k.val < 3 then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - 3, by omega⟩
  left_inv v := by
    funext k
    by_cases hk : k.val < 3
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have hge : ¬ j.val + 3 < 3 := by omega
      simp [hge]

/-- Cardinality of the `3`-bit predicate `u 0 && (u 1 || u 2)` equals `3`. -/
private theorem card_threeEighths_head :
    (Finset.univ.filter (fun u : Fin 3 → Bool => u 0 && (u 1 || u 2))).card = 3 := by
  decide

/-- Cardinality of the negated `3`-bit predicate `!(u 0 && (u 1 || u 2))` equals `5`. -/
private theorem card_fiveEighths_head :
    (Finset.univ.filter (fun u : Fin 3 → Bool => !(u 0 && (u 1 || u 2)))).card = 5 := by
  decide

/-- Lookup helper for `vecToWord`: reading index `i < t` returns `some (v ⟨i, hi⟩)`. -/
private theorem vecToWord_getElem?_eq {t : Nat} (v : Fin t → Bool) {i : Nat} (hi : i < t) :
    (vecToWord v)[i]? = some (v ⟨i, hi⟩) := by
  simp [vecToWord, hi]

/-- Exact acceptance count of `threeEighthsCoinProg` at any budget `t ≥ 16`: `3 * 2 ^ (t - 3)`. -/
theorem accCountR_threeEighthsCoinProg (x α : Word) (t : Nat) (ht : 16 ≤ t) :
    accCountR threeEighthsCoinProg x α t = 3 * 2 ^ (t - 3) := by
  have ht3 : 3 ≤ t := by omega
  unfold accCountR
  have hstep : ∀ v : Fin t → Bool,
      evalProg threeEighthsCoinProg x α (bitsOf t 0) (vecToWord v) t = some true ↔
        (v ⟨0, by omega⟩ && (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)) = true := by
    intro v
    rw [evalProg_threeEighthsCoinProg x α _ (vecToWord v) t ht]
    simp [vecToWord_getElem?_eq v (show 0 < t by omega),
      vecToWord_getElem?_eq v (show 1 < t by omega),
      vecToWord_getElem?_eq v (show 2 < t by omega)]
  have hfilt : Finset.univ.filter (fun v : Fin t → Bool =>
        evalProg threeEighthsCoinProg x α (bitsOf t 0) (vecToWord v) t = some true) =
      Finset.univ.filter (fun v : Fin t → Bool =>
        (v ⟨0, by omega⟩ && (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)) = true) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep v]
  rw [hfilt]
  let S : Finset ((Fin 3 → Bool) × (Fin (t - 3) → Bool)) :=
    (Finset.univ.filter (fun u : Fin 3 → Bool => u 0 && (u 1 || u 2))) ×ˢ Finset.univ
  have hbij : (Finset.univ.filter (fun v : Fin t → Bool =>
        (v ⟨0, by omega⟩ && (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)) = true)).card = S.card := by
    refine Finset.card_bij (fun v _ => splitHead3 ht3 v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        splitHead3, Equiv.coe_fn_mk]
      simpa using hv
    · intro v₁ _ v₂ _ heq; exact (splitHead3 ht3).injective heq
    · intro p hp
      refine ⟨(splitHead3 ht3).symm p, ?_, (splitHead3 ht3).apply_symm_apply p⟩
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitHead3, Equiv.coe_fn_symm_mk]
      simpa using hp
  rw [hbij]
  simp only [S, Finset.card_product, card_threeEighths_head, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Exact rejection count of `threeEighthsCoinProg` at any budget `t ≥ 16`: `5 * 2 ^ (t - 3)`. -/
theorem rejCountR_threeEighthsCoinProg (x α : Word) (t : Nat) (ht : 16 ≤ t) :
    rejCountR threeEighthsCoinProg x α t = 5 * 2 ^ (t - 3) := by
  have ht3 : 3 ≤ t := by omega
  unfold rejCountR
  have hstep : ∀ v : Fin t → Bool,
      evalProg threeEighthsCoinProg x α (bitsOf t 0) (vecToWord v) t = some false ↔
        !(v ⟨0, by omega⟩ && (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)) = true := by
    intro v
    rw [evalProg_threeEighthsCoinProg x α _ (vecToWord v) t ht,
        vecToWord_getElem?_eq v (show 0 < t by omega),
        vecToWord_getElem?_eq v (show 1 < t by omega),
        vecToWord_getElem?_eq v (show 2 < t by omega)]
    simp only [Option.getD_some, Option.some.injEq]
    cases v ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ <;> cases v ⟨2, by omega⟩ <;> decide
  have hfilt : Finset.univ.filter (fun v : Fin t → Bool =>
        evalProg threeEighthsCoinProg x α (bitsOf t 0) (vecToWord v) t = some false) =
      Finset.univ.filter (fun v : Fin t → Bool =>
        !(v ⟨0, by omega⟩ && (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)) = true) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep v]
  rw [hfilt]
  let S : Finset ((Fin 3 → Bool) × (Fin (t - 3) → Bool)) :=
    (Finset.univ.filter (fun u : Fin 3 → Bool => !(u 0 && (u 1 || u 2)))) ×ˢ Finset.univ
  have hbij : (Finset.univ.filter (fun v : Fin t → Bool =>
        !(v ⟨0, by omega⟩ && (v ⟨1, by omega⟩ || v ⟨2, by omega⟩)) = true)).card = S.card := by
    refine Finset.card_bij (fun v _ => splitHead3 ht3 v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        splitHead3, Equiv.coe_fn_mk]
      simpa using hv
    · intro v₁ _ v₂ _ heq; exact (splitHead3 ht3).injective heq
    · intro p hp
      refine ⟨(splitHead3 ht3).symm p, ?_, (splitHead3 ht3).apply_symm_apply p⟩
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitHead3, Equiv.coe_fn_symm_mk]
      simpa using hp
  rw [hbij]
  simp only [S, Finset.card_product, card_fiveEighths_head, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Exact `MA` acceptance count of `threeEighthsCoinProg` for every witness `w`: `3 * 2 ^ (t - 3)`. -/
theorem accCountMA_threeEighthsCoinProg (x α : Word) {t : Nat} (ht : 16 ≤ t) (w : Fin t → Bool) :
    accCountMA threeEighthsCoinProg x α w = 3 * 2 ^ (t - 3) := by
  have heq : accCountMA threeEighthsCoinProg x α w = accCountR threeEighthsCoinProg x α t := by
    unfold accCountMA accCountR
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [evalProg_threeEighthsCoinProg x α (vecToWord w) (vecToWord r) t ht,
        evalProg_threeEighthsCoinProg x α (bitsOf t 0) (vecToWord r) t ht]
  rw [heq, accCountR_threeEighthsCoinProg x α t ht]

/-- Concrete witness-reading program returning `some (w[0])`, exhibiting both a `yes` witness and
a `no` witness on every input when `t ≥ 4`. -/
def bothWitnessProg : AdvProg where
  body := .assign 0 (.bin .add (.const 1) (.bitW (.const 0)))
  outReg := 0

/-- Exact evaluation of `bothWitnessProg` at any budget `b ≥ 4`. -/
theorem evalProg_bothWitnessProg (x α w r : Word) (b : Nat) (hb : 4 ≤ b) :
    evalProg bothWitnessProg x α w r b = some ((w[0]?).getD false) := by
  have h := runsTo_assign 0 (.bin .add (.const 1) (.bitW (.const 0))) x α w r (fun _ => 0) b
    (by simp [Expr.cost]; omega)
  rw [evalProg_of_runsTo h]
  simp only [bothWitnessProg, Function.update_self, evalExpr, evalBinOp]
  cases (w[0]?).getD false <;> rfl

/-- **Promise-Guard Necessity Sharpness:** for every input length `n`, every advice word `α`, and
every step budget `t ≥ 16`:
- `threeEighthsCoinProg` simultaneously violates `rtimeSpec.PromiseAt`, `zptimeSpec.PromiseAt`,
  `bptimeSpec.PromiseAt`, and `matimeSpec.PromiseAt`; and
- `bothWitnessProg` violates `npInterCoNPSpec.PromiseAt`.
Thus direct unguarded simulation of an arbitrary enumerated machine destroys semantic validity
across all five classes, demonstrating why the `1`-bit promise guard `h(N)` is essential. -/
theorem invalid_promise_breaks_direct_sim (n : Nat) (α : Word) (t : Nat) (ht : 16 ≤ t) :
    ¬ rtimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
    ¬ zptimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
    ¬ bptimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
    ¬ matimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
    ¬ npInterCoNPSpec.PromiseAt bothWitnessProg n α t := by
  let x0 : Word := List.replicate n false
  have hx0 : x0.length = n := List.length_replicate
  have hpow : 2 ^ t = 8 * 2 ^ (t - 3) := by
    have hsplit : t = (t - 3) + 3 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have hpos : 0 < 2 ^ (t - 3) := Nat.two_pow_pos (t - 3)
  have hacc := accCountR_threeEighthsCoinProg x0 α t ht
  have hrej := rejCountR_threeEighthsCoinProg x0 α t ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hprom
    rcases hprom x0 hx0 with h0 | hhi <;> rw [hacc] at * <;> omega
  · intro hprom
    rcases hprom x0 hx0 with ⟨h0, _⟩ | ⟨h0, _⟩
    · rw [hacc] at h0; omega
    · rw [hrej] at h0; omega
  · intro hprom
    rcases hprom x0 hx0 with hlo | hhi <;> rw [hacc] at * <;> omega
  · intro hprom
    rcases hprom x0 hx0 with ⟨w, hhi⟩ | hlo
    · rw [accCountMA_threeEighthsCoinProg x0 α ht w] at hhi; omega
    · have h0 := hlo (fun _ => false)
      rw [accCountMA_threeEighthsCoinProg x0 α ht] at h0; omega
  · intro hprom
    have hiff := hprom x0 hx0
    have hy : hasYesWitness bothWitnessProg x0 α t := by
      refine ⟨fun _ => true, ?_⟩
      rw [evalProg_bothWitnessProg x0 α _ (bitsOf t 0) t (by omega)]
      simp [vecToWord_getElem?_eq (fun _ : Fin t => true) (show 0 < t by omega)]
    have hn : hasNoWitness bothWitnessProg x0 α t := by
      refine ⟨fun _ => false, ?_⟩
      rw [evalProg_bothWitnessProg x0 α _ (bitsOf t 0) t (by omega)]
      simp [vecToWord_getElem?_eq (fun _ : Fin t => false) (show 0 < t by omega)]
    exact (hiff.mp hy) hn

/-- Four-language family on `{[false], [true]}` parameterized by `(b₀, b₁) : Bool × Bool`. -/
def pairBitLang (b₀ b₁ : Bool) (x : Word) : Bool :=
  if x = [false] then b₀ else if x = [true] then b₁ else false

/-- Single deterministic `2`-bit-advice program deciding `pairBitLang b₀ b₁` for every `(b₀, b₁)`
using advice `[b₀, b₁]` at length `1`. -/
def twoBitSelectorProg : AdvProg where
  body :=
    .ite (.bin .eq .lenX (.const 1))
      (.ite (.bitX (.const 0))
        (.assign 0 (.bin .add (.const 1) (.bitA (.const 1))))
        (.assign 0 (.bin .add (.const 1) (.bitA (.const 0)))))
      (.assign 0 (.const 1))
  outReg := 0

/-- Every language `pairBitLang b₀ b₁` is decided deterministically in linear time with `2` bits of
advice (`InDTIME 1 2`). -/
theorem pairBitLang_in_dtime_two_bits (b₀ b₁ : Bool) :
    InDTIME 1 2 (pairBitLang b₀ b₁) := by
  refine ⟨12, by omega, twoBitSelectorProg, fun _ => [b₀, b₁], fun _ => rfl, fun n x hx w r => ?_⟩
  set B := 12 * (n + 1) ^ 1 + 12
  have hB : 12 ≤ B := by omega
  by_cases hn1 : n = 1
  · subst hn1
    have hc1 : evalExpr x [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0)
        (.bin .eq .lenX (.const 1)) ≠ 0 := by simp [evalExpr, evalBinOp, hx]
    cases x with
    | nil => simp at hx
    | cons bit rest =>
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
        subst hrest
        cases bit with
        | false =>
            have hc2 : evalExpr [false] [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0)
                (.bitX (.const 0)) = 0 := by simp [evalExpr]
            have hA := runsTo_assign 0 (.bin .add (.const 1) (.bitA (.const 0)))
              [false] [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0) (B - 3 - 2)
              (by simp [Expr.cost]; omega)
            have hI2 := runsTo_ite_false
              (sT := .assign 0 (.bin .add (.const 1) (.bitA (.const 1))))
              (budget := B - 3) (c := 4) hc2
              (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hA)
            have hI1 := runsTo_ite_true (sE := .assign 0 (.const 1)) (budget := B) (c := 6) hc1
              (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hI2)
            rw [evalProg_of_runsTo hI1]
            simp only [twoBitSelectorProg, Function.update_self, evalExpr, evalBinOp, pairBitLang,
              ↓reduceIte, List.getElem?_cons_zero, Option.getD_some]
            cases b₀ <;> rfl
        | true =>
            have hc2 : evalExpr [true] [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0)
                (.bitX (.const 0)) ≠ 0 := by simp [evalExpr]
            have hA := runsTo_assign 0 (.bin .add (.const 1) (.bitA (.const 1)))
              [true] [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0) (B - 3 - 2)
              (by simp [Expr.cost]; omega)
            have hI2 := runsTo_ite_true
              (sE := .assign 0 (.bin .add (.const 1) (.bitA (.const 0))))
              (budget := B - 3) (c := 4) hc2
              (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hA)
            have hI1 := runsTo_ite_true (sE := .assign 0 (.const 1)) (budget := B) (c := 6) hc1
              (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hI2)
            rw [evalProg_of_runsTo hI1]
            simp only [twoBitSelectorProg, Function.update_self, evalExpr, evalBinOp, pairBitLang]
            cases b₁ <;> rfl
  · have hc1 : evalExpr x [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0)
        (.bin .eq .lenX (.const 1)) = 0 := by simp [evalExpr, evalBinOp, hx, hn1]
    have hA := runsTo_assign_const 0 1 x [b₀, b₁] (vecToWord w) (vecToWord r) (fun _ => 0) (B - 3)
      (by omega)
    have hI1 := runsTo_ite_false
      (sT := .ite (.bitX (.const 0))
        (.assign 0 (.bin .add (.const 1) (.bitA (.const 1))))
        (.assign 0 (.bin .add (.const 1) (.bitA (.const 0)))))
      (budget := B) (c := 1) hc1 (by simp [Expr.cost]; omega)
      (by simpa [Expr.cost] using hA)
    rw [evalProg_of_runsTo hI1]
    have hneF : x ≠ [false] := fun h => hn1 (by rw [← hx, h]; rfl)
    have hneT : x ≠ [true] := fun h => hn1 (by rw [← hx, h]; rfl)
    simp [twoBitSelectorProg, decodeTri, pairBitLang, hneF, hneT]

/-- **Advice-Width Obstruction Sharpness:** for any `SemanticSpec S`, any fixed program `M`, and
any step budget `t`, there exists `(b₀, b₁) : Bool × Bool` such that NO `1`-bit advice word
`α : Word` (`α.length = 1`) enables `M` to decide `pairBitLang b₀ b₁` at length `1`. Meanwhile,
`pairBitLang b₀ b₁ ∈ InDTIME 1 2`. -/
theorem two_bit_advice_not_contained_in_one_bit (S : SemanticSpec) (M : AdvProg) (t : Nat) :
    ∃ b₀ b₁ : Bool,
      InDTIME 1 2 (pairBitLang b₀ b₁) ∧
      ∀ α : Word, α.length = 1 → ¬ DecidesAt S M 1 α t (pairBitLang b₀ b₁) := by
  let p0 : Bool × Bool := (S.semanticVal M [false] [false] t, S.semanticVal M [true] [false] t)
  let p1 : Bool × Bool := (S.semanticVal M [false] [true] t, S.semanticVal M [true] [true] t)
  have hex : ∃ b₀ b₁ : Bool, (b₀, b₁) ≠ p0 ∧ (b₀, b₁) ≠ p1 := by
    cases h0 : p0 with
    | mk x0 y0 =>
      cases h1 : p1 with
      | mk x1 y1 =>
        cases x0 <;> cases y0 <;> cases x1 <;> cases y1
        all_goals first
          | exact ⟨false, false, by decide, by decide⟩
          | exact ⟨false, true, by decide, by decide⟩
          | exact ⟨true, false, by decide, by decide⟩
  rcases hex with ⟨b₀, b₁, hne0, hne1⟩
  refine ⟨b₀, b₁, pairBitLang_in_dtime_two_bits b₀ b₁, fun α hlen hdec => ?_⟩
  have hvalF := hdec.2 [false] rfl
  have hvalT := hdec.2 [true] rfl
  simp only [pairBitLang, ↓reduceIte] at hvalF
  simp only [pairBitLang, show ([true] : Word) ≠ [false] by decide, ↓reduceIte] at hvalT
  cases α with
  | nil => simp at hlen
  | cons bit rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hr
      cases bit with
      | false =>
          apply hne0
          exact Prod.ext hvalF.symm hvalT.symm
      | true =>
          apply hne1
          exact Prod.ext hvalF.symm hvalT.symm

/-! ### Executable `decide` Witnesses -/

/-- Executable `decide` witness verifying `padLen`/`unpadLen` round-trip and `floorRoot` accuracy. -/
theorem witness_padding_roundtrip_decide :
    floorRoot 2 100 101 = 10 ∧
    padLen 5 2 3 = 16 ∧
    unpadLen 5 2 (padLen 5 2 3) = 3 ∧
    padLen 7 3 2 = 6 ∧
    unpadLen 7 3 (padLen 7 3 2) = 2 := by
  decide

/-- Executable `decide` witness verifying `K`-ary stage geometry (`k = 1`, `K = 2` and `k = 2`,
`K = 4`) and explicit `advBase`, `treeJump`, `stageLevelWidth`, and `treeTargetExp` values. -/
theorem witness_stage_geometry_decide :
    advBase 0 = 2 ∧
    advBase 1 = 2 ∧
    advBase 2 = 4 ∧
    treeJump 1 1 = 4 ∧
    treeJump 2 1 = 8 ∧
    treeTargetExp 1 1 = 5 ∧
    treeTargetExp 2 1 = 9 ∧
    stageLevelWidth 1 1 0 (stageR 1 1 0) = 1 ∧
    stageLevelWidth 2 1 0 (stageR 2 1 0) = 1 := by
  decide

/-- Executable `decide` witness verifying the `bitsVal`/`bitsOf` and `triPair`/`triUnpair` codecs. -/
theorem witness_codec_roundtrip_decide :
    bitsVal (bitsOf 5 19) = 19 ∧
    bitsVal (bitsOf 4 11) = 11 ∧
    triUnpair (triPair 7 4) = (7, 4) ∧
    triUnpair (triPair 12 5) = (12, 5) := by
  decide

/-- Concrete evaluation witness verifying `evalProg` outputs of `unaryAdviceProg`,
`threeEighthsCoinProg`, and `bothWitnessProg` together with `decodeProg_encodeProg` round-trip. -/
theorem witness_sharpness_eval_concrete :
    evalProg unaryAdviceProg [false, true] [true] [] [] 10 = some true ∧
    evalProg unaryAdviceProg [false, true] [false] [] [] 10 = some false ∧
    evalProg threeEighthsCoinProg [] [] [] [true, true, false] 20 = some true ∧
    evalProg threeEighthsCoinProg [] [] [] [true, false, false] 20 = some false ∧
    evalProg bothWitnessProg [] [] [true] [] 10 = some true ∧
    evalProg bothWitnessProg [] [] [false] [] 10 = some false ∧
    decodeProg (encodeProg unaryAdviceProg) = unaryAdviceProg ∧
    decodeProg (encodeProg bothWitnessProg) = bothWitnessProg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, decodeProg_encodeProg _, decodeProg_encodeProg _⟩
  · rw [evalProg_unaryAdviceProg _ _ _ _ _ (by omega)]; rfl
  · rw [evalProg_unaryAdviceProg _ _ _ _ _ (by omega)]; rfl
  · rw [evalProg_threeEighthsCoinProg _ _ _ _ _ (by omega)]; rfl
  · rw [evalProg_threeEighthsCoinProg _ _ _ _ _ (by omega)]; rfl
  · rw [evalProg_bothWitnessProg _ _ _ _ _ (by omega)]; rfl
  · rw [evalProg_bothWitnessProg _ _ _ _ _ (by omega)]; rfl

/-- Executable `decide` witness verifying the `3/8` promise-gap obstruction on `t = 3` coin strings:
`3/8` violates the `RTIME`, `ZPTIME`, and `BPTIME` counting inequalities, while `0/8` and `8/8`
satisfy all three. -/
theorem witness_promise_thresholds_decide :
    ¬ (3 = 0 ∨ 2 ^ 3 ≤ 2 * 3) ∧
    ¬ ((3 = 0 ∧ 2 ^ 3 ≤ 2 * 5) ∨ (5 = 0 ∧ 2 ^ 3 ≤ 2 * 3)) ∧
    ¬ (3 * 3 ≤ 2 ^ 3 ∨ 2 * 2 ^ 3 ≤ 3 * 3) ∧
    (3 * 0 ≤ 2 ^ 3 ∧ 2 * 2 ^ 3 ≤ 3 * 8) := by
  decide

end SharpnessAndWitnesses

end PNP.FST05FiveClassHierarchiesAndSharpnessTheorem
