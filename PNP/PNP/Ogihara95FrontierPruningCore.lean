/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ogihara95MembershipCompCore

/-!
# Ogihara (1995) `2^k`-Frontier Binary-Disjunction Pruning and Polynomial-Time `SAT` Decider

This module formalizes the core combinatorial pruning engine, exact `N = n^{1 / (1 - c)}` padding
arithmetic, and concrete clocked `WordProg` polynomial-time `SAT` decider of Mitsunori Ogihara,
*"Polynomial-Time Membership Comparable Sets"*, *SIAM Journal on Computing* **24**(5):1068–1081
(1995), `doi:10.1137/s0097539793258131`:

1. **Exact `2^k`-Frontier Binary-Disjunction Pruning (`ogihara95_binary_disjunction_prune`):**
   Given `k ≥ 1`, any `2 ^ k` CNF formulas `F : Fin (2 ^ k) → CNFFormula`, and any forbidden
   bit-vector `b : Fin k → Bool` for the `k` binary-indexed disjunctions
   `ψ_j := ⋁ {F i | testBit i j = true}`:
   - if `b = 0^k`, then `∃ i, isSat (F i)` (an immediate `SAT` certificate);
   - otherwise, for the unique `i* : Fin (2 ^ k)` whose binary expansion is `b`,
     `(∃ i, isSat (F i)) ↔ (∃ i ≠ i*, isSat (F i))`, so `F i*` can be dropped losslessly.
2. **Iterated Frontier Pruning & Disjunctive Self-Reducibility Decider:**
   Defines `pruneFrontier` and `ogihara95_sat_decider`, proving exact satisfiability invariance
   (`ogihara95_sat_decider_correct`) while maintaining frontier size `< 2 ^ k`.
3. **Exact `N = n^{1 / (1 - c)}` Polynomial Padding Arithmetic (`ogihara95_padding_poly_bound`):**
   Proves `encodeCNF_disjunctiveOrList_length_le` and shows that for EVERY rational `c = a / b`
   with `0 < a < b`, the polynomial padding `N(n) = ogiharaPadN a b n` yields
   `k = (a * Nat.log 2 N) / b` satisfying `1 ≤ k`, `2 ^ k ≤ N`, and
   `(encodeCNF (binaryDisj k F j)).length ≤ N`.
4. **Clocked `WordProg` Compilation (`ogihara95_sat_inP_of_pmc_clog`, `satLang_inNP`):**
   Compiles the entire frontier-pruning self-reducibility algorithm into a concrete polynomial-time
   `WordProg`, establishing `InPMc (fun N => a * Nat.log 2 N / b) satLang → InP satLang` and
   proving `InNP satLang`.
-/

set_option autoImplicit false

namespace PNP.Ogihara95FrontierPruningCore

open PNP.Ogihara95MembershipCompCore

/-! ## Section 1: Exact `2^k`-Frontier Binary-Disjunction Pruning Lemma -/

/-- Natural number encoded in binary (LSB-first) by `b : Fin k → Bool`. -/
def bitsToNat : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, b =>
      bitsToNat k (fun j => b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
        if b ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0

/-- `bitsToNat k b` lies strictly below `2 ^ k`. -/
theorem bitsToNat_lt : ∀ (k : Nat) (b : Fin k → Bool), bitsToNat k b < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, b => by
      have ih := bitsToNat_lt k (fun j => b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      simp only [bitsToNat, Nat.pow_succ]
      cases b ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega

/-- `Fin (2 ^ k)` index whose binary expansion equals `b : Fin k → Bool`. -/
def bitsToNatFin (k : Nat) (b : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨bitsToNat k b, bitsToNat_lt k b⟩

/-- Underlying natural number of `bitsToNatFin k b`. -/
@[simp] theorem bitsToNatFin_val (k : Nat) (b : Fin k → Bool) :
    (bitsToNatFin k b).val = bitsToNat k b := rfl

/-- Bit `j` of `bitsToNat k b` equals `b j` for every `j : Fin k`. -/
theorem bitsToNat_testBit :
    ∀ (k : Nat) (b : Fin k → Bool) (j : Fin k), (bitsToNat k b).testBit j.val = b j
  | 0, _, j => Fin.elim0 j
  | k + 1, b, ⟨j, hj⟩ => by
      simp only [bitsToNat]
      have hlt := bitsToNat_lt k (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      by_cases hjk : j < k
      · have ih := bitsToNat_testBit k (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ⟨j, hjk⟩
        cases hb : b ⟨k, Nat.lt_succ_self k⟩
        · simp [ih]
        · simp only [↓reduceIte]
          have hdiv :
              (bitsToNat k (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) + 2 ^ k) / 2 ^ j =
                bitsToNat k (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) / 2 ^ j + 2 ^ (k - j) := by
            have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
          have heven : 2 ^ (k - j) % 2 = 0 := by
            obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
            rw [hd, Nat.pow_succ]
            omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at ih
          have hmod :
              (bitsToNat k (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) / 2 ^ j + 2 ^ (k - j)) % 2 =
                bitsToNat k (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) / 2 ^ j % 2 := by
            omega
          rw [Nat.and_comm 1, Nat.and_one_is_mod, hmod, ← Nat.and_one_is_mod, Nat.and_comm _ 1]
          exact ih
      · have heq : j = k := by omega
        subst heq
        cases hb : b ⟨j, hj⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          rfl
        · simp only [↓reduceIte]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv :
              (bitsToNat j (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) + 2 ^ j) / 2 ^ j = 1 := by
            have h1 := Nat.add_mul_div_right
              (bitsToNat j (fun r => b ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) 1 (Nat.two_pow_pos j)
            rw [Nat.one_mul, Nat.div_eq_of_lt hlt] at h1
            exact h1
          rw [hdiv]
          rfl

/-- Uniqueness of binary expansion below `2 ^ k`: agreeing on all `k` bits forces equality. -/
theorem nat_eq_of_testBit_eq :
    ∀ {k x y : Nat}, x < 2 ^ k → y < 2 ^ k →
      (∀ j : Fin k, x.testBit j.val = y.testBit j.val) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | k + 1, x, y, hx, hy, hbits => by
      have hdiv_x : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
      have hdiv_y : y / 2 < 2 ^ k := by rw [Nat.pow_succ] at hy; omega
      have hdiv_eq : x / 2 = y / 2 := by
        apply nat_eq_of_testBit_eq hdiv_x hdiv_y
        intro ⟨j, hj⟩
        have h := hbits ⟨j + 1, Nat.succ_lt_succ hj⟩
        simpa [Nat.testBit_succ] using h
      have h0 := hbits ⟨0, Nat.zero_lt_succ k⟩
      simp only [Nat.testBit_zero] at h0
      have hmod : x % 2 = y % 2 := by
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1 <;> simp_all
      omega

/-- Uniqueness of `bitsToNatFin k b`: it is the unique `i : Fin (2 ^ k)` whose bits equal `b`. -/
theorem eq_bitsToNatFin_of_testBit {k : Nat} {b : Fin k → Bool} {i : Fin (2 ^ k)}
    (h : ∀ j : Fin k, i.val.testBit j.val = b j) : i = bitsToNatFin k b := by
  apply Fin.ext
  exact nat_eq_of_testBit_eq i.isLt (bitsToNat_lt k b) fun j => by
    rw [h j, bitsToNatFin_val, bitsToNat_testBit]

/-- `bitsToNat k b = 0` iff `b` is the all-`false` vector. -/
theorem bitsToNat_eq_zero_iff {k : Nat} {b : Fin k → Bool} :
    bitsToNat k b = 0 ↔ ∀ j : Fin k, b j = false := by
  constructor
  · intro h0 j
    rw [← bitsToNat_testBit k b j, h0]
    simp
  · intro hall
    have h := eq_bitsToNatFin_of_testBit (k := k) (b := b) (i := ⟨0, Nat.two_pow_pos k⟩) (fun j => by
      simp [hall j])
    exact (congrArg Fin.val h).symm

/-- Sublist of formulas in `F : Fin (2 ^ k) → CNFFormula` whose index has bit `j` set. -/
def binarySlice (k : Nat) (F : Fin (2 ^ k) → CNFFormula) (j : Fin k) : List CNFFormula :=
  ((List.finRange (2 ^ k)).filter (fun i => i.val.testBit j.val)).map F

/-- The `j`-th binary-indexed Tseitin disjunction `ψ_j := ⋁ {F i | testBit i j = true}`. -/
def binaryDisj (k : Nat) (F : Fin (2 ^ k) → CNFFormula) (j : Fin k) : CNFFormula :=
  disjunctiveOrList (binarySlice k F j)

/-- `binarySlice k F j` has length at most `2 ^ k`. -/
theorem binarySlice_length_le (k : Nat) (F : Fin (2 ^ k) → CNFFormula) (j : Fin k) :
    (binarySlice k F j).length ≤ 2 ^ k := by
  simp only [binarySlice, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Every formula in `binarySlice k F j` is `F i` for some `i` with `testBit i j = true`. -/
theorem mem_binarySlice_iff (k : Nat) (F : Fin (2 ^ k) → CNFFormula) (j : Fin k) (φ : CNFFormula) :
    φ ∈ binarySlice k F j ↔ ∃ i : Fin (2 ^ k), i.val.testBit j.val = true ∧ F i = φ := by
  simp only [binarySlice, List.mem_map, List.mem_filter, List.mem_finRange, true_and]

/-- Exact satisfiability characterization of `binaryDisj k F j`. -/
theorem isSat_binaryDisj_iff (k : Nat) (F : Fin (2 ^ k) → CNFFormula) (j : Fin k) :
    isSat (binaryDisj k F j) ↔ ∃ i : Fin (2 ^ k), i.val.testBit j.val = true ∧ isSat (F i) := by
  rw [binaryDisj, isSat_disjunctiveOrList]
  constructor
  · rintro ⟨φ, hφ, hsat⟩
    obtain ⟨i, hbit, rfl⟩ := (mem_binarySlice_iff k F j φ).mp hφ
    exact ⟨i, hbit, hsat⟩
  · rintro ⟨i, hbit, hsat⟩
    exact ⟨F i, (mem_binarySlice_iff k F j (F i)).mpr ⟨i, hbit, rfl⟩, hsat⟩

/-- `binaryDisj k F j` preserves well-formedness. -/
theorem binaryDisj_wellFormed {k : Nat} {F : Fin (2 ^ k) → CNFFormula}
    (hwf : ∀ i : Fin (2 ^ k), (F i).WellFormed = true) (j : Fin k) :
    (binaryDisj k F j).WellFormed = true := by
  apply disjunctiveOrList_wellFormed
  intro φ hφ
  obtain ⟨i, _, rfl⟩ := (mem_binarySlice_iff k F j φ).mp hφ
  exact hwf i

/-- **Core Combinatorial Engine (`ogihara95_binary_disjunction_prune`):**
Given `k ≥ 1`, any `2 ^ k` CNF formulas `F : Fin (2 ^ k) → CNFFormula`, and any forbidden
bit-vector `b : Fin k → Bool` disagreeing with `fun j => isSat (binaryDisj k F j)` on at least one
coordinate `j`:
1. If `∀ j, b j = false`, then `∃ i : Fin (2 ^ k), isSat (F i)` (immediate `SAT` witness).
2. If `∃ j, b j = true`, then for `i* = bitsToNatFin k b`,
   `(∃ i, isSat (F i)) ↔ (∃ i, i ≠ i* ∧ isSat (F i))` (dropping `F i*` preserves satisfiability). -/
theorem ogihara95_binary_disjunction_prune {k : Nat}
    (F : Fin (2 ^ k) → CNFFormula) (b : Fin k → Bool)
    (hforbid : ∃ j : Fin k, ¬ (isSat (binaryDisj k F j) ↔ b j = true)) :
    ((∀ j : Fin k, b j = false) → ∃ i : Fin (2 ^ k), isSat (F i)) ∧
    ((∃ j : Fin k, b j = true) →
      ((∃ i : Fin (2 ^ k), isSat (F i)) ↔
        ∃ i : Fin (2 ^ k), i ≠ bitsToNatFin k b ∧ isSat (F i))) := by
  constructor
  · intro hall
    rcases hforbid with ⟨j, hj⟩
    have hbj : b j = false := hall j
    have hsat : isSat (binaryDisj k F j) := by
      by_contra hnsat
      apply hj
      simp [hnsat, hbj]
    obtain ⟨i, _, hi⟩ := (isSat_binaryDisj_iff k F j).mp hsat
    exact ⟨i, hi⟩
  · intro _
    constructor
    · rintro ⟨i0, hi0⟩
      by_contra hnone
      have huniq : ∀ i : Fin (2 ^ k), isSat (F i) → i = bitsToNatFin k b := by
        intro i hi
        by_contra hne
        exact hnone ⟨i, hne, hi⟩
      have hi0_eq : i0 = bitsToNatFin k b := huniq i0 hi0
      subst hi0_eq
      rcases hforbid with ⟨j, hj⟩
      apply hj
      rw [isSat_binaryDisj_iff]
      constructor
      · rintro ⟨i, hbit, hi⟩
        have heq := huniq i hi
        subst heq
        rwa [bitsToNatFin_val, bitsToNat_testBit] at hbit
      · intro hbj
        refine ⟨bitsToNatFin k b, ?_, hi0⟩
        rw [bitsToNatFin_val, bitsToNat_testBit]
        exact hbj
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩

/-- Boolean-disagreement formulation of `ogihara95_binary_disjunction_prune` directly matching
`satLang` / `isSatBool` outputs from an `InPMc` comparator. -/
theorem ogihara95_binary_disjunction_prune_bool {k : Nat}
    {F : Fin (2 ^ k) → CNFFormula} (hwf : ∀ i, (F i).WellFormed = true)
    (b : Fin k → Bool)
    (hforbid : ∃ j : Fin k, isSatBool (binaryDisj k F j) ≠ b j) :
    ((∀ j : Fin k, b j = false) → ∃ i : Fin (2 ^ k), isSat (F i)) ∧
    ((∃ j : Fin k, b j = true) →
      ((∃ i : Fin (2 ^ k), isSat (F i)) ↔
        ∃ i : Fin (2 ^ k), i ≠ bitsToNatFin k b ∧ isSat (F i))) := by
  apply ogihara95_binary_disjunction_prune F b
  rcases hforbid with ⟨j, hj⟩
  refine ⟨j, fun hiff => hj ?_⟩
  have h1 := isSatBool_eq_true_iff (binaryDisj_wellFormed hwf j)
  cases hsb : isSatBool (binaryDisj k F j) <;> cases hbj : b j
  · rfl
  · rw [hbj] at hiff
    have hs := hiff.mpr rfl
    have ht := h1.mpr hs
    rw [hsb] at ht; cases ht
  · rw [hbj] at hiff
    have hs := h1.mp hsb
    have ht := hiff.mp hs
    cases ht
  · rfl

/-! ## Section 2: Iterated Frontier Pruning and Disjunctive Self-Reducibility Decider -/

/-- Frontier search state: `none` denotes an early `SAT` certificate (`b = 0^k`), while
`some L` holds the active frontier list `L` of CNF subformulas. -/
abbrev FrontierState := Option (List CNFFormula)

/-- Take the first `2 ^ k` elements of `L` as a `Fin (2 ^ k)`-indexed family. -/
def prefixFamily (k : Nat) (L : List CNFFormula) : Fin (2 ^ k) → CNFFormula :=
  fun i => L.getD i.val ⟨0, [[]]⟩

/-- Boolean check whether `b : Fin k → Bool` is the all-`false` vector. -/
def isAllFalse (k : Nat) (b : Fin k → Bool) : Bool :=
  (List.finRange k).all (fun j => !b j)

/-- `isAllFalse k b = true ↔ ∀ j, b j = false`. -/
theorem isAllFalse_eq_true_iff (k : Nat) (b : Fin k → Bool) :
    isAllFalse k b = true ↔ ∀ j : Fin k, b j = false := by
  simp [isAllFalse]

/-- Single pruning step on a `FrontierState` using comparator `cmp` on `k`-tuples of formulas. -/
def pruneStep (k : Nat) (cmp : (Fin k → CNFFormula) → (Fin k → Bool)) :
    FrontierState → FrontierState
  | none => none
  | some L =>
      if 2 ^ k ≤ L.length then
        let F := prefixFamily k L
        let b := cmp (binaryDisj k F)
        if isAllFalse k b then none
        else some (L.eraseIdx (bitsToNat k b))
      else some L

/-- Iterated frontier pruning: runs `L.length` applications of `pruneStep`. -/
def pruneFrontierAux (k : Nat) (cmp : (Fin k → CNFFormula) → (Fin k → Bool)) :
    Nat → FrontierState → FrontierState
  | 0, st => st
  | t + 1, st => pruneFrontierAux k cmp t (pruneStep k cmp st)

/-- Prune an active frontier `L` down to `< 2 ^ k` formulas (or `none` if `SAT` is certified). -/
def pruneFrontier (k : Nat) (cmp : (Fin k → CNFFormula) → (Fin k → Bool))
    (L : List CNFFormula) : FrontierState :=
  pruneFrontierAux k cmp L.length (some L)

/-- A comparator `cmp` is valid on a family of formulas satisfying predicate `P` if whenever
every input formula satisfies `P`, `cmp` returns a forbidden satisfiability bit-vector. -/
def ValidComparator (k : Nat) (P : CNFFormula → Prop)
    (cmp : (Fin k → CNFFormula) → (Fin k → Bool)) : Prop :=
  ∀ (F : Fin (2 ^ k) → CNFFormula), (∀ i, P (F i)) →
    ∃ j : Fin k, ¬ (isSat (binaryDisj k F j) ↔ cmp (binaryDisj k F) j = true)

private theorem mem_eraseIdx_imp_mem {α : Type} :
    ∀ {L : List α} {idx : Nat} {x : α}, x ∈ L.eraseIdx idx → x ∈ L
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => List.mem_cons_of_mem _ h
  | y :: ys, idx + 1, x, h => by
      simp only [List.eraseIdx_cons_succ, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_eraseIdx_imp_mem h)

private theorem exists_mem_eraseIdx_iff {α : Type} {Q : α → Prop} :
    ∀ {L : List α} {idx : Nat}, idx < L.length →
      ((∃ x ∈ L.eraseIdx idx, Q x) ↔ ∃ (i : Fin L.length), i.val ≠ idx ∧ Q L[i.val])
  | [], idx, h => by simp at h
  | y :: ys, 0, _ => by
      simp only [List.eraseIdx_zero, List.tail_cons]
      constructor
      · rintro ⟨x, hx, hqx⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, Nat.succ_ne_zero j, hqx⟩
      · rintro ⟨⟨i, hi⟩, hne, hqi⟩
        cases i with
        | zero => exact absurd rfl hne
        | succ j =>
            have hj : j < ys.length := by simp at hi; omega
            exact ⟨ys[j]'hj, List.getElem_mem hj, hqi⟩
  | y :: ys, idx + 1, h => by
      simp only [List.eraseIdx_cons_succ, List.mem_cons]
      constructor
      · rintro ⟨x, rfl | hx, hqx⟩
        · exact ⟨⟨0, Nat.succ_pos _⟩, Nat.zero_ne_add_one idx, hqx⟩
        · have ih := (exists_mem_eraseIdx_iff (Q := Q) (L := ys) (idx := idx) (by simp at h; omega)).mp
            ⟨x, hx, hqx⟩
          rcases ih with ⟨⟨j, hj⟩, hne, hqj⟩
          exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, by dsimp at hne ⊢; omega, hqj⟩
      · rintro ⟨⟨i, hi⟩, hne, hqi⟩
        cases i with
        | zero => exact ⟨y, Or.inl rfl, hqi⟩
        | succ j =>
            have hj : j < ys.length := by simp at hi; omega
            have ih := (exists_mem_eraseIdx_iff (Q := Q) (L := ys) (idx := idx) (by simp at h; omega)).mpr
              ⟨⟨j, hj⟩, by dsimp at hne ⊢; omega, hqi⟩
            rcases ih with ⟨x, hx, hqx⟩
            exact ⟨x, Or.inr hx, hqx⟩

/-- One step of `pruneStep` preserves exact satisfiability, subset inclusion, and decrements
length whenever `2 ^ k ≤ L.length`. -/
theorem pruneStep_spec {k : Nat} {P : CNFFormula → Prop}
    {cmp : (Fin k → CNFFormula) → (Fin k → Bool)}
    (hcmp : ValidComparator k P cmp) {L : List CNFFormula} (hP : ∀ φ ∈ L, P φ) :
    match pruneStep k cmp (some L) with
    | none => ∃ φ ∈ L, isSat φ
    | some L' =>
        (∀ φ ∈ L', φ ∈ L) ∧
        ((∃ φ ∈ L', isSat φ) ↔ (∃ φ ∈ L, isSat φ)) ∧
        (2 ^ k ≤ L.length → L'.length + 1 = L.length) ∧
        (L.length < 2 ^ k → L' = L) := by
  simp only [pruneStep]
  by_cases hlen : 2 ^ k ≤ L.length
  · simp only [hlen, ↓reduceIte]
    have hPF : ∀ i : Fin (2 ^ k), P (prefixFamily k L i) := by
      intro i
      have hi : i.val < L.length := Nat.lt_of_lt_of_le i.isLt hlen
      simp only [prefixFamily, List.getD, hi, List.getElem?_eq_getElem, Option.getD_some]
      exact hP _ (List.getElem_mem hi)
    have hforbid := hcmp (prefixFamily k L) hPF
    have hprune := ogihara95_binary_disjunction_prune (prefixFamily k L)
      (cmp (binaryDisj k (prefixFamily k L))) hforbid
    by_cases hall : isAllFalse k (cmp (binaryDisj k (prefixFamily k L))) = true
    · simp only [hall]
      obtain ⟨i, hi⟩ := hprune.1 ((isAllFalse_eq_true_iff _ _).mp hall)
      have hilt : i.val < L.length := Nat.lt_of_lt_of_le i.isLt hlen
      simp only [prefixFamily, List.getD, hilt, List.getElem?_eq_getElem, Option.getD_some] at hi
      exact ⟨L[i.val], List.getElem_mem hilt, hi⟩
    · simp only [hall]
      have hex : ∃ j : Fin k, cmp (binaryDisj k (prefixFamily k L)) j = true := by
        by_contra hno
        apply hall
        rw [isAllFalse_eq_true_iff]
        intro j
        cases hb : cmp (binaryDisj k (prefixFamily k L)) j
        · rfl
        · exact absurd ⟨j, hb⟩ hno
      have hdrop := hprune.2 hex
      let idx := bitsToNat k (cmp (binaryDisj k (prefixFamily k L)))
      have hidx_lt : idx < 2 ^ k := bitsToNat_lt k _
      have hidx_L : idx < L.length := Nat.lt_of_lt_of_le hidx_lt hlen
      refine ⟨fun φ hφ => mem_eraseIdx_imp_mem hφ, ?_, ?_, fun hlt => by omega⟩
      · rw [exists_mem_eraseIdx_iff hidx_L]
        constructor
        · rintro ⟨i, _, hi⟩
          exact ⟨L[i.val], List.getElem_mem i.isLt, hi⟩
        · rintro ⟨φ, hφ, hsat⟩
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hφ
          by_cases hmeq : m = idx
          · subst hmeq
            have hpre : ∃ i : Fin (2 ^ k), isSat (prefixFamily k L i) := by
              refine ⟨⟨idx, hidx_lt⟩, ?_⟩
              simp only [prefixFamily, List.getD, hidx_L, List.getElem?_eq_getElem, Option.getD_some]
              exact hsat
            obtain ⟨i, hne, hi⟩ := hdrop.mp hpre
            have hiL : i.val < L.length := Nat.lt_of_lt_of_le i.isLt hlen
            simp only [prefixFamily, List.getD, hiL, List.getElem?_eq_getElem, Option.getD_some] at hi
            refine ⟨⟨i.val, hiL⟩, ?_, hi⟩
            intro heq
            exact hne (Fin.ext heq)
          · exact ⟨⟨m, hm⟩, hmeq, hsat⟩
      · intro _
        rw [List.length_eraseIdx_of_lt hidx_L]
        omega
  · simp [hlen]

private theorem pruneFrontierAux_spec {k : Nat} {P : CNFFormula → Prop}
    {cmp : (Fin k → CNFFormula) → (Fin k → Bool)}
    (hcmp : ValidComparator k P cmp) :
    ∀ (t : Nat) (st : FrontierState),
      (match st with | none => True | some L => ∀ φ ∈ L, P φ) →
      match st, pruneFrontierAux k cmp t st with
      | none, none => True
      | none, some _ => False
      | some L, none => ∃ φ ∈ L, isSat φ
      | some L, some L' =>
          (∀ φ ∈ L', φ ∈ L) ∧
          ((∃ φ ∈ L', isSat φ) ↔ (∃ φ ∈ L, isSat φ)) ∧
          (L.length ≤ t → L'.length < 2 ^ k)
  | 0, none, _ => trivial
  | 0, some L, _ => ⟨fun _ h => h, Iff.rfl, fun h0 => by
      have : L.length = 0 := by omega
      rw [this]; exact Nat.two_pow_pos k⟩
  | t + 1, none, _ => by
      simp only [pruneFrontierAux, pruneStep]
      have h := pruneFrontierAux_spec hcmp t none trivial
      cases hfin : pruneFrontierAux k cmp t none with
      | none => trivial
      | some _ => rw [hfin] at h; exact False.elim h
  | t + 1, some L, hP => by
      simp only [pruneFrontierAux]
      have h1 := pruneStep_spec hcmp hP
      cases hstep : pruneStep k cmp (some L) with
      | none =>
          rw [hstep] at h1
          have h2 := pruneFrontierAux_spec hcmp t none trivial
          cases hfin : pruneFrontierAux k cmp t none with
          | none => exact h1
          | some _ => rw [hfin] at h2; exact False.elim h2
      | some L1 =>
          rw [hstep] at h1
          rcases h1 with ⟨hsub1, hiff1, hdec1, hstay1⟩
          have hP1 : ∀ φ ∈ L1, P φ := fun φ hφ => hP φ (hsub1 φ hφ)
          have h2 := pruneFrontierAux_spec hcmp t (some L1) hP1
          cases hfin : pruneFrontierAux k cmp t (some L1) with
          | none =>
              rw [hfin] at h2
              exact hiff1.mp h2
          | some L2 =>
              rw [hfin] at h2
              rcases h2 with ⟨hsub2, hiff2, hlt2⟩
              refine ⟨fun φ hφ => hsub1 φ (hsub2 φ hφ), hiff2.trans hiff1, fun hle => ?_⟩
              by_cases hbig : 2 ^ k ≤ L.length
              · have := hdec1 hbig
                exact hlt2 (by omega)
              · have hL1 : L1 = L := hstay1 (by omega)
                have hL1_len : L1.length < 2 ^ k := by rw [hL1]; omega
                -- Every subsequent step keeps length `< 2 ^ k`
                clear hle hdec1 hstay1
                have hstay_aux : ∀ (m : Nat) (M : List CNFFormula),
                    M.length < 2 ^ k → pruneFrontierAux k cmp m (some M) = some M := by
                  intro m
                  induction m with
                  | zero => intro M _; rfl
                  | succ m ih =>
                      intro M hM
                      simp only [pruneFrontierAux, pruneStep, Nat.not_le.mpr hM, ↓reduceIte]
                      exact ih M hM
                rw [hstay_aux t L1 hL1_len] at hfin
                injection hfin with heq
                rw [← heq]
                exact hL1_len

/-- **Iterated Frontier Pruning Theorem (`pruneFrontier_spec`):**
Starting from any frontier `L` whose elements satisfy `P`, `pruneFrontier k cmp L` either returns
`none` (certifying `∃ φ ∈ L, isSat φ`) or returns `some L'` with `L'.length < 2 ^ k`,
`L' ⊆ L`, and `(∃ φ ∈ L', isSat φ) ↔ (∃ φ ∈ L, isSat φ)`. -/
theorem pruneFrontier_spec {k : Nat} {P : CNFFormula → Prop}
    {cmp : (Fin k → CNFFormula) → (Fin k → Bool)}
    (hcmp : ValidComparator k P cmp) {L : List CNFFormula} (hP : ∀ φ ∈ L, P φ) :
    match pruneFrontier k cmp L with
    | none => ∃ φ ∈ L, isSat φ
    | some L' =>
        L'.length < 2 ^ k ∧
        (∀ φ ∈ L', φ ∈ L) ∧
        ((∃ φ ∈ L', isSat φ) ↔ (∃ φ ∈ L, isSat φ)) := by
  have h := pruneFrontierAux_spec hcmp L.length (some L) hP
  simp only [pruneFrontier]
  cases hfin : pruneFrontierAux k cmp L.length (some L) with
  | none => rw [hfin] at h; exact h
  | some L' =>
      rw [hfin] at h
      exact ⟨h.2.2 (Nat.le_refl _), h.1, h.2.1⟩

/-- Expand every formula in `L` by branching on variable `v` (`x_v := false` and `x_v := true`). -/
def expandFrontier (v : Nat) (L : List CNFFormula) : List CNFFormula :=
  L.flatMap (fun φ => [substVar v false φ, substVar v true φ])

/-- `expandFrontier` preserves satisfiability of the frontier disjunction. -/
theorem exists_isSat_expandFrontier_iff (v : Nat) (L : List CNFFormula) :
    (∃ ψ ∈ expandFrontier v L, isSat ψ) ↔ (∃ φ ∈ L, isSat φ) := by
  simp only [expandFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨ψ, ⟨φ, hφ, rfl | rfl⟩, hsat⟩
    · exact ⟨φ, hφ, (isSat_iff_substVar v φ).mpr (Or.inl hsat)⟩
    · exact ⟨φ, hφ, (isSat_iff_substVar v φ).mpr (Or.inr hsat)⟩
  · rintro ⟨φ, hφ, hsat⟩
    rcases (isSat_iff_substVar v φ).mp hsat with h0 | h1
    · exact ⟨substVar v false φ, ⟨φ, hφ, Or.inl rfl⟩, h0⟩
    · exact ⟨substVar v true φ, ⟨φ, hφ, Or.inr rfl⟩, h1⟩

/-- Self-reducibility expansion-and-pruning loop over variables `0, 1, ..., r - 1`. -/
def ogiharaLoop (k : Nat) (cmp : (Fin k → CNFFormula) → (Fin k → Bool)) :
    Nat → FrontierState → FrontierState
  | 0, st => st
  | r + 1, st =>
      match ogiharaLoop k cmp r st with
      | none => none
      | some L => pruneFrontier k cmp (expandFrontier r L)

/-- Full Ogihara (1995) polynomial-time self-reducibility `SAT` decider on a `CNFFormula`. -/
def ogihara95_sat_decider (k : Nat) (cmp : (Fin k → CNFFormula) → (Fin k → Bool))
    (φ : CNFFormula) : Bool :=
  match ogiharaLoop k cmp φ.numVars (some [φ]) with
  | none => true
  | some L => L.any (fun ψ => ψ.clauses.isEmpty)

private theorem ogiharaLoop_invariant {k : Nat} {φ₀ : CNFFormula} (hwf₀ : φ₀.WellFormed = true)
    {cmp : (Fin k → CNFFormula) → (Fin k → Bool)}
    (hcmp : ValidComparator k
      (fun ψ => ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ (encodeCNF φ₀).length) cmp) :
    ∀ r : Nat,
      match ogiharaLoop k cmp r (some [φ₀]) with
      | none => isSat φ₀
      | some L =>
          (∀ ψ ∈ L, ψ.WellFormed = true ∧ ψ.numVars = φ₀.numVars ∧
            (encodeCNF ψ).length ≤ (encodeCNF φ₀).length ∧
            (∀ c ∈ ψ.clauses, ∀ l ∈ c, r ≤ l.1)) ∧
          ((∃ ψ ∈ L, isSat ψ) ↔ isSat φ₀)
  | 0 => by
      simp only [ogiharaLoop, List.mem_singleton]
      refine ⟨fun ψ hψ => ?_, by simp⟩
      subst hψ
      exact ⟨hwf₀, rfl, Nat.le_refl _, fun _ _ _ _ => Nat.zero_le _⟩
  | r + 1 => by
      have ih := ogiharaLoop_invariant hwf₀ hcmp r
      simp only [ogiharaLoop]
      cases hprev : ogiharaLoop k cmp r (some [φ₀]) with
      | none => rw [hprev] at ih; exact ih
      | some L =>
          rw [hprev] at ih
          rcases ih with ⟨hinv, hiff⟩
          have hexp_inv : ∀ ψ ∈ expandFrontier r L,
              ψ.WellFormed = true ∧ ψ.numVars = φ₀.numVars ∧
                (encodeCNF ψ).length ≤ (encodeCNF φ₀).length ∧
                (∀ c ∈ ψ.clauses, ∀ l ∈ c, r + 1 ≤ l.1) := by
            intro ψ hψ
            simp only [expandFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false] at hψ
            rcases hψ with ⟨χ, hχ, rfl | rfl⟩
            · obtain ⟨hwχ, hnvχ, hlenχ, hgeχ⟩ := hinv χ hχ
              refine ⟨substVar_wellFormed hwχ r false, hnvχ,
                Nat.le_trans (substVar_encodeCNF_length_le r false χ) hlenχ, fun c hc l hl => ?_⟩
              obtain ⟨hne, c', hc', hl'⟩ := substVar_mem_lit hc hl
              have hge := hgeχ c' hc' l hl'
              omega
            · obtain ⟨hwχ, hnvχ, hlenχ, hgeχ⟩ := hinv χ hχ
              refine ⟨substVar_wellFormed hwχ r true, hnvχ,
                Nat.le_trans (substVar_encodeCNF_length_le r true χ) hlenχ, fun c hc l hl => ?_⟩
              obtain ⟨hne, c', hc', hl'⟩ := substVar_mem_lit hc hl
              have hge := hgeχ c' hc' l hl'
              omega
          have hpr := pruneFrontier_spec hcmp
            (fun ψ hψ => ⟨(hexp_inv ψ hψ).1, (hexp_inv ψ hψ).2.2.1⟩)
          cases hnext : pruneFrontier k cmp (expandFrontier r L) with
          | none =>
              rw [hnext] at hpr
              dsimp only
              rw [hnext]
              exact hiff.mp ((exists_isSat_expandFrontier_iff r L).mp hpr)
          | some L' =>
              rw [hnext] at hpr
              dsimp only
              rw [hnext]
              rcases hpr with ⟨_, hsub, hpr_iff⟩
              refine ⟨fun ψ hψ => hexp_inv ψ (hsub ψ hψ), ?_⟩
              exact hpr_iff.trans ((exists_isSat_expandFrontier_iff r L).trans hiff)

/-- **Exact Correctness of Ogihara's Self-Reducibility Decider (`ogihara95_sat_decider_correct`):**
For every well-formed `CNFFormula` `φ` and valid comparator `cmp` on subformulas of size
`≤ (encodeCNF φ).length`, `ogihara95_sat_decider k cmp φ = true ↔ isSat φ`. -/
theorem ogihara95_sat_decider_correct {k : Nat} {φ : CNFFormula} (hwf : φ.WellFormed = true)
    {cmp : (Fin k → CNFFormula) → (Fin k → Bool)}
    (hcmp : ValidComparator k
      (fun ψ => ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ (encodeCNF φ).length) cmp) :
    ogihara95_sat_decider k cmp φ = true ↔ isSat φ := by
  have hinv := ogiharaLoop_invariant hwf hcmp φ.numVars
  simp only [ogihara95_sat_decider]
  cases hfin : ogiharaLoop k cmp φ.numVars (some [φ]) with
  | none =>
      rw [hfin] at hinv
      exact ⟨fun _ => hinv, fun _ => rfl⟩
  | some L =>
      rw [hfin] at hinv
      rcases hinv with ⟨hL, hiff⟩
      rw [← hiff, List.any_eq_true]
      constructor
      · rintro ⟨ψ, hψ, hemp⟩
        have hnil : ψ.clauses = [] := List.isEmpty_iff.mp hemp
        exact ⟨ψ, hψ, fun _ => false, by simp [evalCNF, hnil]⟩
      · rintro ⟨ψ, hψ, hsat⟩
        obtain ⟨hwψ, hnvψ, _, hgeψ⟩ := hL ψ hψ
        have hno : ∀ c ∈ ψ.clauses, c = [] := by
          intro c hc
          cases c with
          | nil => rfl
          | cons l ls =>
              have h1 := hgeψ (l :: ls) hc l List.mem_cons_self
              simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwψ
              have h2 := hwψ (l :: ls) hc l List.mem_cons_self
              omega
        have hnil := (isSat_iff_clauses_nil_of_no_lits hno).mp hsat
        exact ⟨ψ, hψ, by simp [hnil]⟩

/-! ## Section 3: Exact `N = n^{1 / (1 - c)}` Polynomial Padding Arithmetic -/

private theorem encodeClause_length_le {c : Clause} {V : Nat}
    (hV : ∀ l ∈ c, l.1 ≤ V) :
    (encodeClause c).length ≤ c.length * (2 * Nat.log 2 V + 6) := by
  have hbound : ∀ w ∈ c.map encodeLit, w.length ≤ Nat.log 2 V + 2 := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨l, hl, rfl⟩
    simp only [encodeLit, List.length_cons]
    have h1 := natToBin_length_le l.1
    have h2 : Nat.log 2 l.1 ≤ Nat.log 2 V := Nat.log_mono_right (hV l hl)
    omega
  have henc := encodeList_length_le hbound
  rw [List.length_map] at henc
  exact Nat.le_trans henc (Nat.mul_le_mul_left _ (by omega))

private theorem encodeDisjOrClauses_length_le (m n : Nat) :
    ∀ (idx : Nat) (fs : List CNFFormula),
      idx + fs.length ≤ m →
      (∀ φ ∈ fs, φ.WellFormed = true ∧ (encodeCNF φ).length ≤ n) →
      (encodeList ((disjOrClauses m idx fs).map encodeClause)).length ≤
        fs.length * (8 * (n + 1) * (Nat.log 2 (n + m) + 4))
  | _, [], _, _ => by simp [disjOrClauses]
  | idx, φ :: fs, hlen, hbound => by
      simp only [List.length_cons] at hlen ⊢
      simp only [disjOrClauses, List.map_append, encodeList_append_length]
      have ih := encodeDisjOrClauses_length_le m n (idx + 1) fs (by omega)
        (fun ψ hψ => hbound ψ (by simp [hψ]))
      obtain ⟨hwφ, hlenφ⟩ := hbound φ (by simp)
      have hnvφ : φ.numVars ≤ n := Nat.le_trans (numVars_le_encodeCNF φ) hlenφ
      have hclφ : φ.clauses.length ≤ n := Nat.le_trans (clauses_le_encodeCNF φ) hlenφ
      have hltφ : totalLits φ ≤ n := Nat.le_trans (totalLits_le_encodeCNF φ) hlenφ
      have hφ_enc :
          (encodeList ((φ.clauses.map (fun c => (idx, false) :: shiftClause m c)).map encodeClause)).length ≤
            8 * (n + 1) * (Nat.log 2 (n + m) + 4) := by
        have hsum : ∀ cs : List Clause,
            (∀ c ∈ cs, ∀ l ∈ c, l.1 < n) →
            (encodeList ((cs.map (fun c => (idx, false) :: shiftClause m c)).map encodeClause)).length ≤
              (cs.length + (cs.map List.length).sum) * (4 * Nat.log 2 (n + m) + 14) := by
          intro cs
          induction cs with
          | nil => intro _; simp
          | cons c cs ihc =>
              intro hcs
              simp only [List.map_cons, encodeList_cons, pairWord_length, List.length_cons,
                List.sum_cons]
              have hc_len : (encodeClause ((idx, false) :: shiftClause m c)).length ≤
                  (c.length + 1) * (2 * Nat.log 2 (n + m) + 6) := by
                have hV : ∀ l ∈ ((idx, false) :: shiftClause m c), l.1 ≤ n + m := by
                  intro l hl
                  simp only [List.mem_cons, shiftClause, List.mem_map] at hl
                  rcases hl with rfl | ⟨u, hu, rfl⟩
                  · omega
                  · have := hcs c (by simp) u hu; omega
                have h := encodeClause_length_le hV
                simpa [shiftClause] using h
              have htail := ihc (fun d hd => hcs d (by simp [hd]))
              have h1 : 2 * ((c.length + 1) * (2 * Nat.log 2 (n + m) + 6)) + 2 ≤
                  (c.length + 1) * (4 * Nat.log 2 (n + m) + 14) := by
                have h2x : 2 * (2 * Nat.log 2 (n + m) + 6) = 4 * Nat.log 2 (n + m) + 12 := by omega
                rw [Nat.mul_left_comm 2 (c.length + 1), h2x]
                have hpos : 1 ≤ c.length + 1 := Nat.succ_pos _
                calc
                  (c.length + 1) * (4 * Nat.log 2 (n + m) + 12) + 2
                      ≤ (c.length + 1) * (4 * Nat.log 2 (n + m) + 12) + (c.length + 1) * 2 := by omega
                  _ = (c.length + 1) * (4 * Nat.log 2 (n + m) + 14) := by
                      rw [← Nat.mul_add]
              calc
                2 * (encodeClause ((idx, false) :: shiftClause m c)).length +
                    (encodeList ((cs.map (fun c => (idx, false) :: shiftClause m c)).map encodeClause)).length + 2
                    ≤ (c.length + 1) * (4 * Nat.log 2 (n + m) + 14) +
                        (cs.length + (cs.map List.length).sum) * (4 * Nat.log 2 (n + m) + 14) := by
                          omega
                _ = (cs.length + 1 + (c.length + (cs.map List.length).sum)) *
                      (4 * Nat.log 2 (n + m) + 14) := by
                          rw [← Nat.add_mul]; congr 1; omega
        have hlt_all : ∀ c ∈ φ.clauses, ∀ l ∈ c, l.1 < n := by
          intro c hc l hl
          simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwφ
          exact Nat.lt_of_lt_of_le (hwφ c hc l hl) hnvφ
        have h1 := hsum φ.clauses hlt_all
        have h2 : φ.clauses.length + (φ.clauses.map List.length).sum ≤ 2 * (n + 1) := by
          simp only [totalLits] at hltφ; omega
        have h3 : 4 * Nat.log 2 (n + m) + 14 ≤ 4 * (Nat.log 2 (n + m) + 4) := by omega
        calc
          (encodeList ((φ.clauses.map (fun c => (idx, false) :: shiftClause m c)).map encodeClause)).length
              ≤ (2 * (n + 1)) * (4 * (Nat.log 2 (n + m) + 4)) :=
                Nat.le_trans h1 (Nat.mul_le_mul h2 h3)
          _ = 8 * (n + 1) * (Nat.log 2 (n + m) + 4) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (n + 1) 4, ← Nat.mul_assoc 2 4,
                  show 2 * 4 = 8 by rfl, ← Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact encoded bit-length bound for `disjunctiveOrList`:
linear in `fs.length` and `n`, logarithmic in `n + fs.length`. -/
theorem encodeCNF_disjunctiveOrList_length_le {fs : List CNFFormula} {n : Nat}
    (hbound : ∀ φ ∈ fs, φ.WellFormed = true ∧ (encodeCNF φ).length ≤ n) :
    (encodeCNF (disjunctiveOrList fs)).length ≤
      16 * (fs.length + 1) * (n + 1) * (Nat.log 2 (n + fs.length) + 4) := by
  let m := fs.length
  let L := Nat.log 2 (n + m) + 4
  have hnv : maxNumVars fs ≤ n := by
    clear L
    induction fs with
    | nil => exact Nat.zero_le n
    | cons φ rest ih =>
        simp only [maxNumVars]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (numVars_le_encodeCNF φ) (hbound φ (by simp)).2,
           ih (fun ψ hψ => hbound ψ (by simp [hψ]))⟩
  have hsel : (encodeClause ((List.range m).map (fun i => (i, true)))).length ≤
      m * (2 * Nat.log 2 (n + m) + 6) := by
    have hV : ∀ l ∈ (List.range m).map (fun i => (i, true)), l.1 ≤ n + m := by
      intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      omega
    have h := encodeClause_length_le hV
    simpa using h
  have hrest := encodeDisjOrClauses_length_le m n 0 fs (by omega) hbound
  simp only [encodeCNF, disjunctiveOrList, pairWord_length, unaryWord_length, List.map_cons,
    encodeList_cons]
  have hpart1 : 2 * (m + maxNumVars fs) + 2 + 2 ≤ 2 * (m + 1) * (n + 1) * L := by
    have hL : 4 ≤ L := by omega
    have hbase : m + maxNumVars fs + 2 ≤ (m + 1) * (n + 1) * 4 := by
      have hm1 : m + 1 ≤ (m + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have hn1 : n + 1 ≤ (m + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      omega
    have hmul := Nat.mul_le_mul_left ((m + 1) * (n + 1)) hL
    have hassoc : 2 * ((m + 1) * (n + 1) * L) = 2 * (m + 1) * (n + 1) * L := by
      simp only [Nat.mul_assoc]
    omega
  have hpart2 : 2 * (m * (2 * Nat.log 2 (n + m) + 6)) ≤ 4 * (m + 1) * (n + 1) * L := by
    have h1 : 2 * (2 * Nat.log 2 (n + m) + 6) ≤ 4 * L := by omega
    have h2 : m ≤ (m + 1) * (n + 1) :=
      Nat.le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    calc
      2 * (m * (2 * Nat.log 2 (n + m) + 6))
          = m * (2 * (2 * Nat.log 2 (n + m) + 6)) := by rw [Nat.mul_left_comm]
      _ ≤ ((m + 1) * (n + 1)) * (4 * L) := Nat.mul_le_mul h2 h1
      _ = 4 * (m + 1) * (n + 1) * L := by
            rw [Nat.mul_left_comm ((m + 1) * (n + 1)) 4 L]
            simp only [Nat.mul_assoc]
  have hpart3 : m * (8 * (n + 1) * L) ≤ 8 * (m + 1) * (n + 1) * L := by
    calc
      m * (8 * (n + 1) * L)
          = 8 * m * (n + 1) * L := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm m 8]
      _ ≤ 8 * (m + 1) * (n + 1) * L :=
            Nat.mul_le_mul_right L (Nat.mul_le_mul_right (n + 1)
              (Nat.mul_le_mul_left 8 (Nat.le_succ m)))
  have hsum : 2 * (m + 1) * (n + 1) * L + 4 * (m + 1) * (n + 1) * L +
      8 * (m + 1) * (n + 1) * L ≤ 16 * (m + 1) * (n + 1) * L := by
    have : 2 * (m + 1) * (n + 1) * L + 4 * (m + 1) * (n + 1) * L + 8 * (m + 1) * (n + 1) * L =
        14 * ((m + 1) * (n + 1) * L) := by
      simp only [Nat.mul_assoc]; rw [← Nat.add_mul, ← Nat.add_mul]
    have h16 : 16 * (m + 1) * (n + 1) * L = 16 * ((m + 1) * (n + 1) * L) := by
      simp only [Nat.mul_assoc]
    omega
  dsimp only [m, L] at hsel hrest hpart1 hpart2 hpart3 hsum ⊢
  omega

/-- Simplified bit-length bound for any `binaryDisj k F j` when every `F i` has encoded length `≤ n`:
`(encodeCNF (binaryDisj k F j)).length ≤ 32 * 2 ^ k * (k + 1) * (n + 4) ^ 2`. -/
theorem encodeCNF_binaryDisj_length_le {k n : Nat} {F : Fin (2 ^ k) → CNFFormula}
    (hbound : ∀ i : Fin (2 ^ k), (F i).WellFormed = true ∧ (encodeCNF (F i)).length ≤ n)
    (j : Fin k) :
    (encodeCNF (binaryDisj k F j)).length ≤ 32 * 2 ^ k * (k + 1) * (n + 4) ^ 2 := by
  have h1 := encodeCNF_disjunctiveOrList_length_le (fs := binarySlice k F j) (n := n) (fun φ hφ => by
    obtain ⟨i, _, rfl⟩ := (mem_binarySlice_iff k F j φ).mp hφ
    exact hbound i)
  have hlen : (binarySlice k F j).length ≤ 2 ^ k := binarySlice_length_le k F j
  have hm1 : (binarySlice k F j).length + 1 ≤ 2 * 2 ^ k := by
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    omega
  have hlog : Nat.log 2 (n + (binarySlice k F j).length) ≤ n + k := by
    have hle : n + (binarySlice k F j).length ≤ 2 ^ (n + k) := by
      have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have h2 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have h3 : (2 ^ n - 1) + 2 ^ k ≤ 2 ^ n * 2 ^ k := by
        have hmul := Nat.mul_le_mul_right (2 ^ k) (Nat.le_refl (2 ^ n))
        have hsub : (2 ^ n - 1) * 1 ≤ (2 ^ n - 1) * 2 ^ k := Nat.mul_le_mul_left _ h2
        have hsplit : (2 ^ n - 1) * 2 ^ k + 2 ^ k = 2 ^ n * 2 ^ k := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.two_pow_pos n)]
        omega
      rw [Nat.pow_add]
      omega
    exact Nat.le_trans (Nat.log_mono_right hle) (by rw [Nat.log_pow (by omega)])
  have hL : Nat.log 2 (n + (binarySlice k F j).length) + 4 ≤ (k + 1) * (n + 4) := by
    have hmul_eq : (k + 1) * (n + 4) = k * n + 4 * k + (n + 4) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm k 4]
    omega
  have hn1 : n + 1 ≤ n + 4 := by omega
  calc
    (encodeCNF (binaryDisj k F j)).length
        ≤ 16 * (2 * 2 ^ k) * (n + 4) * ((k + 1) * (n + 4)) := by
          refine Nat.le_trans h1 ?_
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hm1) hn1) hL
    _ = 32 * 2 ^ k * (k + 1) * (n + 4) ^ 2 := by
          rw [Nat.pow_two]
          simp only [Nat.mul_assoc]
          have h32 : 16 * (2 * (2 ^ k * ((n + 4) * ((k + 1) * (n + 4))))) =
              32 * (2 ^ k * ((k + 1) * ((n + 4) * (n + 4)))) := by
            rw [← Nat.mul_assoc 16 2, show 16 * 2 = 32 by rfl]
            congr 1; congr 1
            rw [Nat.mul_left_comm (n + 4) (k + 1) (n + 4)]
          exact h32

private theorem succ_le_two_pow : ∀ m : Nat, m + 1 ≤ 2 ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => by
      have ih := succ_le_two_pow m
      rw [Nat.pow_succ]
      omega

/-- Elementary polynomial-vs-exponential bound for `Nat.log 2 N`:
for every `q ≥ 1` and `N ≥ 1`, `(Nat.log 2 N + 1) ^ q ≤ q ^ q * N`. -/
theorem log_succ_pow_le_const_mul {q N : Nat} (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (Nat.log 2 N + 1) ^ q ≤ q ^ q * N := by
  let y := Nat.log 2 N
  let y' := y / q
  have h1 : y + 1 ≤ q * (y' + 1) := by
    have := Nat.lt_mul_div_succ y (by omega : 0 < q)
    dsimp only [y']
    omega
  have h2 : y' + 1 ≤ 2 ^ y' := succ_le_two_pow y'
  have h3 : y + 1 ≤ q * 2 ^ y' := Nat.le_trans h1 (Nat.mul_le_mul_left q h2)
  have hpow : (y + 1) ^ q ≤ (q * 2 ^ y') ^ q := Nat.pow_le_pow_left h3 q
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul : y' * q ≤ y := Nat.div_mul_le_self y q
  have h2pow : 2 ^ (y' * q) ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hmul
  have h2N : 2 ^ y ≤ N := Nat.pow_log_le_self 2 (by omega)
  exact Nat.le_trans hpow (Nat.mul_le_mul_left (q ^ q) (Nat.le_trans h2pow h2N))

/-- Explicit polynomial padding size `N(n) = C(a, b) · (n + 4)^{d(a, b)}` for any rational
`c = a / b < 1` (`0 < a < b`), with exponent `d(a, b) = ⌈4 b / (b - a)⌉ = O(1 / (1 - c))`. -/
def ogiharaPadN (a b n : Nat) : Nat :=
  let δ := b - a
  let expC := (2 * b + δ - 1) / δ
  let expN := (4 * b + δ - 1) / δ
  2 ^ b * (64 * b) ^ expC * (n + 4) ^ expN

/-- Explicit `PolyBound` dominating `ogiharaPadN a b n`. -/
def ogiharaPadPolyBound (a b : Nat) : PolyBound :=
  let δ := b - a
  let expC := (2 * b + δ - 1) / δ
  let expN := (4 * b + δ - 1) / δ
  ⟨2 ^ b * (64 * b) ^ expC * 4 ^ expN, expN⟩

/-- `ogiharaPadN a b n` is bounded by `ogiharaPadPolyBound a b`. -/
theorem ogiharaPadN_le_polyBound (a b n : Nat) :
    ogiharaPadN a b n ≤ (ogiharaPadPolyBound a b).eval n := by
  simp only [ogiharaPadN, ogiharaPadPolyBound, PolyBound.eval]
  have h4 : n + 4 ≤ 4 * (n + 1) := by omega
  have hp : (n + 4) ^ ((4 * b + (b - a) - 1) / (b - a)) ≤
      (4 * (n + 1)) ^ ((4 * b + (b - a) - 1) / (b - a)) :=
    Nat.pow_le_pow_left h4 _
  rw [Nat.mul_pow] at hp
  rw [Nat.mul_assoc (2 ^ b * (64 * b) ^ ((2 * b + (b - a) - 1) / (b - a)))]
  exact Nat.mul_le_mul_left _ hp

private theorem le_of_pow_le_pow {x y m : Nat} (hm : 1 ≤ m) (h : x ^ m ≤ y ^ m) : x ≤ y := by
  by_contra hlt
  have hyx : y < x := Nat.lt_of_not_le hlt
  have hpow : y ^ m < x ^ m := Nat.pow_lt_pow_left hyx (by omega)
  omega

/-- **Exact `N = n^{1 / (1 - c)}` Polynomial Padding Theorem (`ogihara95_padding_poly_bound`):**
For EVERY pair of positive naturals `0 < a < b` (`c = a / b < 1`) and EVERY input length `n`,
setting `N := ogiharaPadN a b n` and `k := (a * Nat.log 2 N) / b` guarantees:
1. `1 ≤ k` (so `2 ^ k ≥ 2` and frontier pruning strictly shrinks oversized frontiers),
2. `2 ^ k ≤ N` (so the frontier bound `2 ^ k` is polynomial in `n`), and
3. `32 * 2 ^ k * (k + 1) * (n + 4) ^ 2 ≤ N` (so every binary-indexed disjunction `binaryDisj k F j`
   of subformulas of size `≤ n` has encoded bit-length `≤ N`). -/
theorem ogihara95_padding_poly_bound {a b : Nat} (ha : 0 < a) (hab : a < b) (n : Nat) :
    let N := ogiharaPadN a b n
    let k := a * Nat.log 2 N / b
    1 ≤ k ∧ 2 ^ k ≤ N ∧ 32 * 2 ^ k * (k + 1) * (n + 4) ^ 2 ≤ N := by
  intro N k
  have hδ : 1 ≤ b - a := by omega
  have hb : 1 ≤ b := by omega
  have h64b : 1 ≤ 64 * b := by omega
  have hN_ge_pow : 2 ^ b ≤ N := by
    simp only [N, ogiharaPadN]; rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right (2 ^ b)
      (Nat.mul_pos (Nat.one_le_pow _ _ h64b) (Nat.one_le_pow _ _ (by omega)))
  have hN_pos : 1 ≤ N := Nat.le_trans (Nat.two_pow_pos b) hN_ge_pow
  have hlog_ge : b ≤ Nat.log 2 N := by
    have h := Nat.log_mono_right (b := 2) hN_ge_pow; rwa [Nat.log_pow (by omega)] at h
  have hk_ge_1 : 1 ≤ k := Nat.div_pos
    (Nat.le_trans hlog_ge (Nat.le_mul_of_pos_left (Nat.log 2 N) ha)) (by omega)
  have hk_le_log : k ≤ Nat.log 2 N := by
    have hdiv := Nat.div_le_div_right (c := b) (Nat.mul_le_mul_right (Nat.log 2 N) (by omega : a ≤ b))
    rwa [Nat.mul_div_cancel_left _ (by omega)] at hdiv
  have h2k_le_N : 2 ^ k ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hk_le_log) (Nat.pow_log_le_self 2 (by omega))
  have h2b_pos : 1 ≤ 2 * b := by omega
  have hbudget : 32 * 2 ^ k * (k + 1) * (n + 4) ^ 2 ≤ N := by
    apply le_of_pow_le_pow h2b_pos
    have hpow1 : (2 ^ k) ^ (2 * b) ≤ N ^ (2 * a) := by
      rw [← Nat.pow_mul, show k * (2 * b) = 2 * (b * k) by rw [Nat.mul_comm, Nat.mul_assoc]]
      have h2bk : 2 ^ (b * k) ≤ N ^ a := calc
        2 ^ (b * k) ≤ 2 ^ (a * Nat.log 2 N) := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ b)
        _ = (2 ^ Nat.log 2 N) ^ a := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ N ^ a := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) a
      calc 2 ^ (2 * (b * k)) = (2 ^ (b * k)) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (N ^ a) ^ 2 := Nat.pow_le_pow_left h2bk 2
        _ = N ^ (2 * a) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hpow2 : (k + 1) ^ (2 * b) ≤ (2 * b) ^ (2 * b) * N :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hk_le_log 1) (2 * b))
        (log_succ_pow_le_const_mul h2b_pos hN_pos)
    have hceil : ∀ m : Nat, m ≤ ((m + (b - a) - 1) / (b - a)) * (b - a) := fun m => by
      have h1 := Nat.lt_mul_div_succ (m + (b - a) - 1) (by omega : 0 < b - a)
      have h2 : (b - a) * ((m + (b - a) - 1) / (b - a)) + (b - a) =
          (b - a) * ((m + (b - a) - 1) / (b - a) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_comm ((m + (b - a) - 1) / (b - a)) (b - a)]; omega
    have hpow3 : (64 * b) ^ (2 * b) * (n + 4) ^ (4 * b) ≤ N ^ (b - a) := by
      have hC : (64 * b) ^ (2 * b) ≤ ((64 * b) ^ ((2 * b + (b - a) - 1) / (b - a))) ^ (b - a) := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right h64b (hceil (2 * b))
      have hE : (n + 4) ^ (4 * b) ≤ ((n + 4) ^ ((4 * b + (b - a) - 1) / (b - a))) ^ (b - a) := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (hceil (4 * b))
      have hNge : (64 * b) ^ ((2 * b + (b - a) - 1) / (b - a)) *
          (n + 4) ^ ((4 * b + (b - a) - 1) / (b - a)) ≤ N := by
        simp only [N, ogiharaPadN]; rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)
      exact Nat.le_trans (Nat.mul_le_mul hC hE)
        (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hNge (b - a))
    have hsplit : (32 * 2 ^ k * (k + 1) * (n + 4) ^ 2) ^ (2 * b) =
        32 ^ (2 * b) * (2 ^ k) ^ (2 * b) * (k + 1) ^ (2 * b) * (n + 4) ^ (4 * b) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; congr 1
      rw [← Nat.pow_mul, show 2 * (2 * b) = 4 * b by omega]
    rw [hsplit]
    have hcomb1 := Nat.mul_le_mul_right ((n + 4) ^ (4 * b))
      (Nat.mul_le_mul (Nat.mul_le_mul_left (32 ^ (2 * b)) hpow1) hpow2)
    have hrearr : 32 ^ (2 * b) * N ^ (2 * a) * ((2 * b) ^ (2 * b) * N) * (n + 4) ^ (4 * b) =
        N ^ (2 * a + 1) * ((64 * b) ^ (2 * b) * (n + 4) ^ (4 * b)) := by
      have h64 : 32 ^ (2 * b) * (2 * b) ^ (2 * b) = (64 * b) ^ (2 * b) := by
        rw [← Nat.mul_pow]; congr 1; omega
      rw [← h64, Nat.pow_succ]; simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (32 ^ (2 * b)) (N ^ (2 * a)),
        Nat.mul_left_comm (32 ^ (2 * b)) ((2 * b) ^ (2 * b)),
        Nat.mul_left_comm (32 ^ (2 * b)) N, Nat.mul_left_comm ((2 * b) ^ (2 * b)) N,
        Nat.mul_left_comm (32 ^ (2 * b)) ((2 * b) ^ (2 * b))]
    exact Nat.le_trans (hrearr ▸ hcomb1)
      (Nat.le_trans (Nat.mul_le_mul_left _ hpow3)
        (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hN_pos (by omega)))
  exact ⟨hk_ge_1, h2k_le_N, hbudget⟩

/-! ## Section 4: Concrete Clocked `WordProg` Compilation (`satLang_inNP`, `ogihara95_sat_inP_of_pmc_clog`) -/

/-! ### Part 4a: List Combinators, Unary/Binary Arithmetic, and `satLang ∈ InNP` -/

/-- `WordProg` concatenating two `encodeList`-encoded word lists. -/
def progAppendLists (p q : WordProg) : WordProg :=
  .foldList p q (.pair foldElem foldAcc)

private theorem foldListState_appendLists_eq (x : Word) (ys : List Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState (.pair foldElem foldAcc) x (encodeList ys) idx es =
        encodeList (es ++ ys)
  | _, [] => rfl
  | idx, e :: es => by
      rw [foldListState, foldListState_appendLists_eq x ys (idx + 1) es]
      simp [foldElem, foldAcc]

private theorem foldListState_appendLists_raw (x acc0 : Word) :
    ∀ (idx : Nat) (es : List Word),
      (foldListState (.pair foldElem foldAcc) x acc0 idx es).length ≤
        acc0.length + (encodeList es).length
  | _, [] => by simp [foldListState]
  | idx, e :: es => by
      have ih := foldListState_appendLists_raw x acc0 (idx + 1) es
      rw [foldListState]
      simp only [run_pair, foldElem, foldAcc, run_comp, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord, pairWord_length, encodeList_cons] at ih ⊢
      omega

/-- Exact semantics of `progAppendLists`. -/
theorem run_progAppendLists {p q : WordProg} {x : Word} {xs ys : List Word}
    (hp : p.run x = encodeList xs) (hq : q.run x = encodeList ys) :
    (progAppendLists p q).run x = encodeList (xs ++ ys) := by
  simp only [progAppendLists, run_foldList, hp, hq, decodeList_encodeList]
  exact foldListState_appendLists_eq x ys 0 xs

/-- `progAppendLists` preserves polynomial time. -/
theorem hasPolyTime_progAppendLists {p q : WordProg}
    (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progAppendLists p q) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  rcases hq.output_poly with ⟨Oq, hOq⟩
  refine hasPolyTime_foldList hp hq (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldAcc)
    ⟨Oq.add Op, fun x suf i ⟨pref, hpre, _⟩ => ?_⟩
  have h1 := foldListState_appendLists_raw x (q.run x) i suf
  have h2 : (encodeList suf).length ≤ (p.run x).length := by
    have hsub : (encodeList suf).length ≤ (encodeList (pref ++ suf)).length := by
      rw [encodeList_append_length]; omega
    rw [hpre] at hsub
    exact Nat.le_trans hsub (encodeList_decodeList_length_le (p.run x))
  have h3 := hOp x; have h4 := hOq x; have ha := Oq.eval_add_le Op x.length
  omega

/-- `WordProg` filtering an `encodeList` by `pred` receiving `(idx, (elem, orig))`. -/
def progFilterIdxList (listP pred : WordProg) : WordProg :=
  .foldList listP (.const [])
    (.cond (.comp pred (.pair foldIdx (.pair foldElem foldOrig)))
      (.pair foldElem foldAcc) foldAcc)

/-- Pure index-aware list filter matching `progFilterIdxList`. -/
def filterIdxAux (p : Nat → Word → Bool) : Nat → List Word → List Word
  | _, [] => []
  | idx, e :: es =>
      if p idx e then e :: filterIdxAux p (idx + 1) es
      else filterIdxAux p (idx + 1) es

private theorem foldListState_filterIdx (pred : WordProg) (x : Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState
        (.cond (.comp pred (.pair foldIdx (.pair foldElem foldOrig)))
          (.pair foldElem foldAcc) foldAcc) x [] idx es =
        encodeList (filterIdxAux (fun i e => (pred.run (pairWord (unaryWord i) (pairWord e x))).headD false)
          idx es)
  | _, [] => rfl
  | idx, e :: es => by
      rw [foldListState, foldListState_filterIdx pred x (idx + 1) es]
      simp only [filterIdxAux, run_cond, run_comp, run_pair, foldIdx, foldElem, foldOrig, foldAcc,
        run_fst, run_snd, fstWord_pairWord, sndWord_pairWord]
      by_cases h : (pred.run (pairWord (unaryWord idx) (pairWord e x))).headD false = true
      · simp only [h, ↓reduceIte, encodeList_cons]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- Exact semantics of `progFilterIdxList`. -/
@[simp] theorem run_progFilterIdxList (listP pred : WordProg) (x : Word) :
    (progFilterIdxList listP pred).run x =
      encodeList (filterIdxAux
        (fun i e => (pred.run (pairWord (unaryWord i) (pairWord e x))).headD false)
        0 (decodeList (listP.run x))) := by
  simp only [progFilterIdxList, run_foldList, run_const]
  exact foldListState_filterIdx pred x 0 (decodeList (listP.run x))

private theorem encodeList_filterIdxAux_length_le (p : Nat → Word → Bool) :
    ∀ (idx : Nat) (es : List Word),
      (encodeList (filterIdxAux p idx es)).length ≤ (encodeList es).length
  | _, [] => by simp [filterIdxAux]
  | idx, e :: es => by
      simp only [filterIdxAux, encodeList_cons]
      have ih := encodeList_filterIdxAux_length_le p (idx + 1) es
      cases h : p idx e
      · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length]; omega
      · simp only [↓reduceIte, encodeList_cons, pairWord_length]; omega

/-- `progFilterIdxList` preserves polynomial time. -/
theorem hasPolyTime_progFilterIdxList {listP pred : WordProg}
    (hlist : HasPolyTime listP) (hpred : HasPolyTime pred) :
    HasPolyTime (progFilterIdxList listP pred) := by
  rcases hlist.output_poly with ⟨Ol, hOl⟩
  refine hasPolyTime_foldList hlist (hasPolyTime_const [])
    (hasPolyTime_cond
      (hasPolyTime_comp hpred (hasPolyTime_pair hasPolyTime_foldIdx
        (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldOrig)))
      (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldAcc) hasPolyTime_foldAcc)
    ⟨Ol, fun x suf i ⟨pref, hpre, _⟩ => ?_⟩
  rw [run_const, foldListState_filterIdx]
  have h1 := encodeList_filterIdxAux_length_le
    (fun j e => (pred.run (pairWord (unaryWord j) (pairWord e x))).headD false) i suf
  have h2 : (encodeList suf).length ≤ (encodeList (pref ++ suf)).length := by
    rw [encodeList_append_length]; omega
  rw [hpre] at h2
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (encodeList_decodeList_length_le _) (hOl x)))

/-- `WordProg` flat-mapping `fElem` (receiving `(idx, (elem, orig))`) across an `encodeList`. -/
def progFlatMapIdxList (listP fElem : WordProg) : WordProg :=
  .foldList listP (.const [])
    (progAppendLists (.comp fElem (.pair foldIdx (.pair foldElem foldOrig))) foldAcc)

/-- Pure index-aware flat-map specification matching `progFlatMapIdxList`. -/
def flatMapIdxAux (f : Nat → Word → List Word) : Nat → List Word → List Word
  | _, [] => []
  | idx, e :: es => f idx e ++ flatMapIdxAux f (idx + 1) es

private theorem foldListState_flatMapIdxList (fElem : WordProg) (x : Word)
    (hvalid : ∀ i e, ∃ ys, fElem.run (pairWord (unaryWord i) (pairWord e x)) = encodeList ys) :
    ∀ (idx : Nat) (es : List Word),
      foldListState
        (progAppendLists (.comp fElem (.pair foldIdx (.pair foldElem foldOrig))) foldAcc)
        x [] idx es =
        encodeList (flatMapIdxAux
          (fun i e => decodeList (fElem.run (pairWord (unaryWord i) (pairWord e x)))) idx es)
  | _, [] => rfl
  | idx, e :: es => by
      rw [foldListState, foldListState_flatMapIdxList fElem x hvalid (idx + 1) es]
      obtain ⟨ys, hys⟩ := hvalid idx e
      have hrun := run_progAppendLists
        (p := .comp fElem (.pair foldIdx (.pair foldElem foldOrig)))
        (q := foldAcc)
        (x := pairWord (unaryWord idx) (pairWord e (pairWord
          (encodeList (flatMapIdxAux
            (fun i e => decodeList (fElem.run (pairWord (unaryWord i) (pairWord e x))))
            (idx + 1) es)) x)))
        (xs := ys)
        (ys := flatMapIdxAux
          (fun i e => decodeList (fElem.run (pairWord (unaryWord i) (pairWord e x))))
          (idx + 1) es)
        (by simpa [foldIdx, foldElem, foldOrig] using hys)
        (by simp [foldAcc])
      simpa [flatMapIdxAux, hys, decodeList_encodeList] using hrun

private theorem foldListState_flatMapIdx_length_le (fElem : WordProg) (x : Word) (M : Nat) :
    ∀ (idx : Nat) (es : List Word),
      (∀ (j : Nat) (e : Word), j < idx + es.length → e ∈ es →
        (fElem.run (pairWord (unaryWord j) (pairWord e x))).length ≤ M) →
      (foldListState
        (progAppendLists (.comp fElem (.pair foldIdx (.pair foldElem foldOrig))) foldAcc)
        x [] idx es).length ≤ es.length * M
  | _, [], _ => by simp [foldListState]
  | idx, e :: es, hM => by
      rw [foldListState]
      simp only [List.length_cons] at hM ⊢
      have ih := foldListState_flatMapIdx_length_le fElem x M (idx + 1) es
        (fun j u hj hu => hM j u (by omega) (List.mem_cons_of_mem _ hu))
      have h1 := foldListState_appendLists_raw
        (pairWord (unaryWord idx) (pairWord e (pairWord
          (foldListState
            (progAppendLists (.comp fElem (.pair foldIdx (.pair foldElem foldOrig))) foldAcc)
            x [] (idx + 1) es) x)))
        (foldListState
          (progAppendLists (.comp fElem (.pair foldIdx (.pair foldElem foldOrig))) foldAcc)
          x [] (idx + 1) es)
        0 (decodeList (fElem.run (pairWord (unaryWord idx) (pairWord e x))))
      have h2 := encodeList_decodeList_length_le (fElem.run (pairWord (unaryWord idx) (pairWord e x)))
      have h3 := hM idx e (by omega) List.mem_cons_self
      simp only [progAppendLists, run_foldList, run_comp, run_pair, foldIdx, foldElem, foldOrig,
        foldAcc, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord] at ih h1 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact semantics of `progFlatMapIdxList`. -/
theorem run_progFlatMapIdxList (listP fElem : WordProg) (x : Word)
    (hvalid : ∀ i e, ∃ ys, fElem.run (pairWord (unaryWord i) (pairWord e x)) = encodeList ys) :
    (progFlatMapIdxList listP fElem).run x =
      encodeList (flatMapIdxAux
        (fun i e => decodeList (fElem.run (pairWord (unaryWord i) (pairWord e x))))
        0 (decodeList (listP.run x))) := by
  simp only [progFlatMapIdxList, run_foldList, run_const]
  exact foldListState_flatMapIdxList fElem x hvalid 0 (decodeList (listP.run x))

/-- `progFlatMapIdxList` preserves polynomial time. -/
theorem hasPolyTime_progFlatMapIdxList {listP fElem : WordProg}
    (hlist : HasPolyTime listP) (hf : HasPolyTime fElem) :
    HasPolyTime (progFlatMapIdxList listP fElem) := by
  rcases hlist.output_poly with ⟨Ol, hOl⟩
  rcases hf.output_poly with ⟨Of, hOf⟩
  let fourOl : PolyBound := (Ol.add Ol).add (Ol.add Ol)
  let argB : PolyBound := fourOl.add ((PolyBound.linear 1).add (PolyBound.const 4))
  let elemB : PolyBound := Of.comp argB
  refine hasPolyTime_foldList hlist (hasPolyTime_const [])
    (hasPolyTime_progAppendLists
      (hasPolyTime_comp hf (hasPolyTime_pair hasPolyTime_foldIdx
        (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldOrig)))
      hasPolyTime_foldAcc)
    ⟨Ol.mul elemB, fun x suf i ⟨pref, hpre, hi⟩ => ?_⟩
  rw [run_const]
  have hlw : (listP.run x).length ≤ Ol.eval x.length := hOl x
  have hdec_len : (decodeList (listP.run x)).length ≤ (listP.run x).length := by
    have := decodeList_length_le (listP.run x); omega
  have htot : i + suf.length ≤ (listP.run x).length := by
    have hlen : pref.length + suf.length = (decodeList (listP.run x)).length := by
      rw [← hpre, List.length_append]
    omega
  have hbound : ∀ j e, j < i + suf.length → e ∈ suf →
      (fElem.run (pairWord (unaryWord j) (pairWord e x))).length ≤ elemB.eval x.length := by
    intro j e hj he
    have he_mem : e ∈ decodeList (listP.run x) := by
      rw [← hpre, List.mem_append]; exact Or.inr he
    have he_len : e.length ≤ (listP.run x).length := mem_decodeList_length_le _ e he_mem
    have harg : (pairWord (unaryWord j) (pairWord e x)).length ≤ argB.eval x.length := by
      simp only [pairWord_length, unaryWord_length]
      have h1 := Ol.eval_add_le Ol x.length
      have h2 := (Ol.add Ol).eval_add_le (Ol.add Ol) x.length
      have h3 := (PolyBound.linear 1).eval_add_le (PolyBound.const 4) x.length
      have h4 := fourOl.eval_add_le ((PolyBound.linear 1).add (PolyBound.const 4)) x.length
      simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at h3
      dsimp only [argB, fourOl] at h4 ⊢
      omega
    exact Nat.le_trans (hOf _) (Nat.le_trans (Of.mono harg) (Of.eval_comp_le argB x.length))
  have hf_le := foldListState_flatMapIdx_length_le fElem x (elemB.eval x.length) i suf hbound
  rw [← Ol.eval_mul_eq elemB x.length]
  exact Nat.le_trans hf_le (Nat.mul_le_mul (by omega) (Nat.le_refl _))

/-- `WordProg` computing unary list length `unaryWord (decodeList (listP.run x)).length`. -/
def progListLen (listP : WordProg) : WordProg :=
  .foldList listP (.const []) (.comp (.cons true) foldAcc)

private theorem foldListState_listLen (x : Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState (.comp (.cons true) foldAcc) x [] idx es = unaryWord es.length
  | _, [] => rfl
  | idx, _ :: es => by
      rw [foldListState, foldListState_listLen x (idx + 1) es]
      simp [foldAcc, unaryWord, List.replicate_succ]

/-- Exact semantics of `progListLen`. -/
@[simp] theorem run_progListLen (listP : WordProg) (x : Word) :
    (progListLen listP).run x = unaryWord (decodeList (listP.run x)).length := by
  simp only [progListLen, run_foldList, run_const]
  exact foldListState_listLen x 0 (decodeList (listP.run x))

/-- `progListLen` preserves polynomial time. -/
theorem hasPolyTime_progListLen {listP : WordProg} (hl : HasPolyTime listP) :
    HasPolyTime (progListLen listP) := by
  rcases hl.output_poly with ⟨Ol, hOl⟩
  refine hasPolyTime_foldList hl (hasPolyTime_const [])
    (hasPolyTime_comp (hasPolyTime_cons true) hasPolyTime_foldAcc)
    ⟨Ol, fun x suf i ⟨pref, hpre, _⟩ => ?_⟩
  rw [run_const, foldListState_listLen, unaryWord_length]
  have h1 := decodeList_length_le (listP.run x)
  have h2 : suf.length ≤ (decodeList (listP.run x)).length := by
    rw [← hpre, List.length_append]; omega
  have h3 := hOl x
  omega

/-- Pure capped binary-to-unary conversion (MSB-first fold capping at `cap`). -/
def binToUnaryCappedAux (cap : Nat) : List Bool → Bool × Nat
  | [] => (false, 0)
  | b :: bs =>
      let prev := binToUnaryCappedAux cap bs
      let nxt := 2 * prev.2 + if b then 1 else 0
      if prev.1 || decide (cap < nxt) then (true, cap) else (false, nxt)

/-- Exactness of `binToUnaryCappedAux` when `binToNat bs ≤ cap`. -/
theorem binToUnaryCappedAux_exact (cap : Nat) :
    ∀ bs : Word, binToNat bs ≤ cap → binToUnaryCappedAux cap bs = (false, binToNat bs)
  | [], _ => rfl
  | b :: bs, h => by
      simp only [binToNat] at h
      have hbs : binToNat bs ≤ cap := by omega
      simp only [binToUnaryCappedAux, binToUnaryCappedAux_exact cap bs hbs, Bool.false_or]
      have hnxt : ¬ (cap < 2 * binToNat bs + if b then 1 else 0) := by omega
      simp only [decide_eq_false hnxt, Bool.false_eq_true, ↓reduceIte, binToNat]
      congr 1; omega

/-- Overflow detection of `binToUnaryCappedAux` when `cap < binToNat bs`. -/
theorem binToUnaryCappedAux_overflow (cap : Nat) :
    ∀ bs : Word, cap < binToNat bs → (binToUnaryCappedAux cap bs).1 = true
  | [], h => by simp [binToNat] at h
  | b :: bs, h => by
      simp only [binToNat] at h
      by_cases hsub : cap < binToNat bs
      · have ih := binToUnaryCappedAux_overflow cap bs hsub
        simp [binToUnaryCappedAux, ih]
      · have hle : binToNat bs ≤ cap := by omega
        rw [binToUnaryCappedAux, binToUnaryCappedAux_exact cap bs hle]
        have hgt : cap < 2 * binToNat bs + if b then 1 else 0 := by omega
        simp [hgt]

private theorem binToUnaryCappedAux_le (cap : Nat) :
    ∀ bs : Word, (binToUnaryCappedAux cap bs).2 ≤ cap
  | [] => Nat.zero_le cap
  | b :: bs => by
      simp only [binToUnaryCappedAux]
      by_cases h : ((binToUnaryCappedAux cap bs).1 ||
          decide (cap < 2 * (binToUnaryCappedAux cap bs).2 + if b then 1 else 0)) = true
      · simp [h]
      · simp only [h]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
        exact h.2

/-- `WordProg` computing capped binary-to-unary `binToUnaryCappedAux |capP x| (binP x)`. -/
def progBinToUnaryCapped (capP binP : WordProg) : WordProg :=
  let revBin := progReverse binP
  let stepP : WordProg :=
    let ov := .comp .fst iterAcc
    let rem := .comp .fst (.comp .snd iterAcc)
    let acc := .comp .snd (.comp .snd iterAcc)
    let cap := .comp capP iterOrig
    let dbl := .append acc acc
    let nxt := .cond (.comp .headBit rem) (.comp (.cons true) dbl) dbl
    let tooBig := progOr ov (progUnaryLt cap nxt)
    .cond tooBig
      (.pair (.const [true]) (.pair (.comp .tail rem) (progUnaryLen cap)))
      (.pair (.const [false]) (.pair (.comp .tail rem) nxt))
  let loop := .iter revBin (.pair (.const [false]) (.pair revBin (.const []))) stepP
  .pair (.comp .fst loop) (.comp .snd (.comp .snd loop))

private theorem iterState_binToUnaryCapped (capP binP : WordProg) (x : Word) :
    ∀ (t : Nat) (bs : Word), t ≤ bs.length →
      let stepP : WordProg :=
        let ov := .comp .fst iterAcc
        let rem := .comp .fst (.comp .snd iterAcc)
        let acc := .comp .snd (.comp .snd iterAcc)
        let cap := .comp capP iterOrig
        let dbl := .append acc acc
        let nxt := .cond (.comp .headBit rem) (.comp (.cons true) dbl) dbl
        let tooBig := progOr ov (progUnaryLt cap nxt)
        .cond tooBig
          (.pair (.const [true]) (.pair (.comp .tail rem) (progUnaryLen cap)))
          (.pair (.const [false]) (.pair (.comp .tail rem) nxt))
      iterState stepP x (pairWord [false] (pairWord bs.reverse [])) t =
        let r := binToUnaryCappedAux (capP.run x).length ((bs.reverse.take t).reverse)
        pairWord [r.1] (pairWord (bs.reverse.drop t) (unaryWord r.2))
  | 0, bs, _ => by simp [iterState, binToUnaryCappedAux, unaryWord]
  | t + 1, bs, ht => by
      simp only [iterState]
      rw [iterState_binToUnaryCapped capP binP x t bs (by omega)]
      have hlen : bs.reverse.length = bs.length := List.length_reverse
      have hdrop : bs.reverse.drop t = bs.reverse[t]'(by omega) :: bs.reverse.drop (t + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have htake : bs.reverse.take (t + 1) = bs.reverse.take t ++ [bs.reverse[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp only [binToUnaryCappedAux, run_cond, run_progOr_head, run_progUnaryLt, run_comp,
        run_pair, run_const, run_headBit, run_tail, run_cons, run_append, run_progUnaryLen,
        iterAcc, iterOrig, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
        hdrop, List.tail_cons, unaryWord_add]
      let r := binToUnaryCappedAux (capP.run x).length (bs.reverse.take t).reverse
      have h2r : r.2 + r.2 = 2 * r.2 := by omega
      cases hb : bs.reverse[t]'(by omega)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, unaryWord_length]
        change (if (r.1 || decide ((capP.run x).length < r.2 + r.2)) = true then
            pairWord [true] (pairWord (bs.reverse.drop (t + 1)) (unaryWord (capP.run x).length))
          else pairWord [false] (pairWord (bs.reverse.drop (t + 1)) (unaryWord (r.2 + r.2)))) =
          (let p := if (r.1 || decide ((capP.run x).length < 2 * r.2)) = true then
              (true, (capP.run x).length) else (false, 2 * r.2)
           pairWord [p.1] (pairWord (bs.reverse.drop (t + 1)) (unaryWord p.2)))
        rw [h2r]
        cases (r.1 || decide ((capP.run x).length < 2 * r.2)) <;> rfl
      · simp only [↓reduceIte, List.length_cons, unaryWord_length]
        have hcons : true :: unaryWord (r.2 + r.2) = unaryWord (2 * r.2 + 1) := by
          rw [h2r]; simp [unaryWord, List.replicate_succ]
        change (if (r.1 || decide ((capP.run x).length < r.2 + r.2 + 1)) = true then
            pairWord [true] (pairWord (bs.reverse.drop (t + 1)) (unaryWord (capP.run x).length))
          else pairWord [false] (pairWord (bs.reverse.drop (t + 1)) (true :: unaryWord (r.2 + r.2)))) =
          (let p := if (r.1 || decide ((capP.run x).length < 2 * r.2 + 1)) = true then
              (true, (capP.run x).length) else (false, 2 * r.2 + 1)
           pairWord [p.1] (pairWord (bs.reverse.drop (t + 1)) (unaryWord p.2)))
        rw [hcons, h2r]
        cases (r.1 || decide ((capP.run x).length < 2 * r.2 + 1)) <;> rfl

/-- Exact semantics of `progBinToUnaryCapped`. -/
@[simp] theorem run_progBinToUnaryCapped (capP binP : WordProg) (x : Word) :
    (progBinToUnaryCapped capP binP).run x =
      let r := binToUnaryCappedAux (capP.run x).length (binP.run x)
      pairWord [r.1] (unaryWord r.2) := by
  simp only [progBinToUnaryCapped, run_pair, run_comp, run_fst, run_snd, run_iter,
    run_progReverse, run_const, List.length_reverse]
  rw [iterState_binToUnaryCapped capP binP x (binP.run x).length (binP.run x) (Nat.le_refl _)]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hrev : ((binP.run x).reverse.take (binP.run x).length).reverse = binP.run x := by
    rw [← List.length_reverse (as := binP.run x), List.take_length, List.reverse_reverse]
  rw [hrev]

/-- `progBinToUnaryCapped` preserves polynomial time. -/
theorem hasPolyTime_progBinToUnaryCapped {capP binP : WordProg}
    (hc : HasPolyTime capP) (hb : HasPolyTime binP) :
    HasPolyTime (progBinToUnaryCapped capP binP) := by
  rcases hc.output_poly with ⟨Oc, hOc⟩
  rcases hb.output_poly with ⟨Ob, hOb⟩
  have hrev : HasPolyTime (progReverse binP) := hasPolyTime_progReverse hb
  let ov := WordProg.comp .fst iterAcc
  let rem := WordProg.comp .fst (.comp .snd iterAcc)
  let acc := WordProg.comp .snd (.comp .snd iterAcc)
  let cap := WordProg.comp capP iterOrig
  let dbl := WordProg.append acc acc
  let nxt := WordProg.cond (.comp .headBit rem) (.comp (.cons true) dbl) dbl
  let tooBig := progOr ov (progUnaryLt cap nxt)
  let stepP := WordProg.cond tooBig
    (.pair (.const [true]) (.pair (.comp .tail rem) (progUnaryLen cap)))
    (.pair (.const [false]) (.pair (.comp .tail rem) nxt))
  have hov : HasPolyTime ov := hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc
  have hrem : HasPolyTime rem :=
    hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  have hacc : HasPolyTime acc :=
    hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  have hcap : HasPolyTime cap := hasPolyTime_comp hc hasPolyTime_iterOrig
  have hdbl : HasPolyTime dbl := hasPolyTime_append hacc hacc
  have hnxt : HasPolyTime nxt :=
    hasPolyTime_cond (hasPolyTime_comp hasPolyTime_headBit hrem)
      (hasPolyTime_comp (hasPolyTime_cons true) hdbl) hdbl
  have htoo : HasPolyTime tooBig := hasPolyTime_progOr hov (hasPolyTime_progUnaryLt hcap hnxt)
  have hstep : HasPolyTime stepP :=
    hasPolyTime_cond htoo
      (hasPolyTime_pair (hasPolyTime_const [true])
        (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_tail hrem) (hasPolyTime_progUnaryLen hcap)))
      (hasPolyTime_pair (hasPolyTime_const [false])
        (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_tail hrem) hnxt))
  have hloop : HasPolyTime
      (.iter (progReverse binP)
        (.pair (.const [false]) (.pair (progReverse binP) (.const []))) stepP) := by
    refine hasPolyTime_iter hrev
      (hasPolyTime_pair (hasPolyTime_const [false]) (hasPolyTime_pair hrev (hasPolyTime_const [])))
      hstep ⟨((Ob.add Ob).add Oc).add (PolyBound.const 6), fun x t ht => ?_⟩
    simp only [run_pair, run_const, run_progReverse, List.length_reverse] at ht ⊢
    rw [iterState_binToUnaryCapped capP binP x t (binP.run x) ht, pairWord_length, pairWord_length,
      List.length_singleton, List.length_drop, List.length_reverse, unaryWord_length]
    have hle := binToUnaryCappedAux_le (capP.run x).length ((binP.run x).reverse.take t).reverse
    have h1 := hOb x; have h2 := hOc x
    have ha := Ob.eval_add_le Ob x.length
    have hb2 := (Ob.add Ob).eval_add_le Oc x.length
    have hc2 := ((Ob.add Ob).add Oc).eval_add_le (PolyBound.const 6) x.length
    simp only [PolyBound.eval_const] at hc2
    omega
  exact hasPolyTime_pair (hasPolyTime_comp hasPolyTime_fst hloop)
    (hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hloop))

/-- `WordProg` computing `pairWord [decide (|p x| % 2 = 1)] (unaryWord (|p x| / 2))`. -/
def progDivMod2 (p : WordProg) : WordProg :=
  let tog := WordProg.comp .fst iterAcc
  let q := WordProg.comp .snd iterAcc
  .iter p (.pair (.const [false]) (.const []))
    (.cond tog
      (.pair (.const [false]) (.comp (.cons true) q))
      (.pair (.const [true]) q))

private theorem iterState_divMod2 (x : Word) :
    ∀ t : Nat,
      iterState
        (.cond (.comp .fst iterAcc)
          (.pair (.const [false]) (.comp (.cons true) (.comp .snd iterAcc)))
          (.pair (.const [true]) (.comp .snd iterAcc)))
        x (pairWord [false] []) t =
      pairWord [decide (t % 2 = 1)] (unaryWord (t / 2))
  | 0 => rfl
  | t + 1 => by
      rw [iterState, iterState_divMod2 x t]
      simp only [run_cond, run_comp, run_fst, run_snd, run_pair, run_const, run_cons, iterAcc,
        fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have h1' : (t + 1) % 2 = 1 := by omega
        have hd' : (t + 1) / 2 = t / 2 := by omega
        simp [h0, h1', hd']
      · have h0' : (t + 1) % 2 = 0 := by omega
        have hd' : (t + 1) / 2 = t / 2 + 1 := by omega
        simp [h1, h0', hd', unaryWord, List.replicate_succ]

/-- Exact semantics of `progDivMod2`. -/
@[simp] theorem run_progDivMod2 (p : WordProg) (x : Word) :
    (progDivMod2 p).run x =
      pairWord [decide ((p.run x).length % 2 = 1)] (unaryWord ((p.run x).length / 2)) := by
  simp only [progDivMod2, run_iter, run_pair, run_const]
  exact iterState_divMod2 x (p.run x).length

/-- `progDivMod2` preserves polynomial time. -/
theorem hasPolyTime_progDivMod2 {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progDivMod2 p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  refine hasPolyTime_iter hp (hasPolyTime_pair (hasPolyTime_const [false]) (hasPolyTime_const []))
    (hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc)
      (hasPolyTime_pair (hasPolyTime_const [false])
        (hasPolyTime_comp (hasPolyTime_cons true) (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)))
      (hasPolyTime_pair (hasPolyTime_const [true]) (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)))
    ⟨Op.add (PolyBound.const 4), fun x t ht => ?_⟩
  simp only [run_pair, run_const]
  rw [iterState_divMod2, pairWord_length, List.length_singleton, unaryWord_length]
  have h1 := hOp x; have ha := Op.eval_add_le (PolyBound.const 4) x.length
  simp only [PolyBound.eval_const] at ha
  omega

/-- `WordProg` computing `unaryWord (Nat.log 2 (p.run x).length)`. -/
def progNatLog2 (p : WordProg) : WordProg :=
  let cur := WordProg.comp .fst iterAcc
  let ans := WordProg.comp .snd iterAcc
  .comp .snd
    (.iter p (.pair (progUnaryLen p) (.const []))
      (.cond (progUnaryLe (.const [true, true]) cur)
        (.pair (.comp .snd (progDivMod2 cur)) (.comp (.cons true) ans))
        iterAcc))

private theorem iterState_natLog2 (x : Word) :
    ∀ (t m : Nat),
      iterState
        (.cond (progUnaryLe (.const [true, true]) (.comp .fst iterAcc))
          (.pair (.comp .snd (progDivMod2 (.comp .fst iterAcc)))
            (.comp (.cons true) (.comp .snd iterAcc)))
          iterAcc)
        x (pairWord (unaryWord m) []) t =
      pairWord (unaryWord (m / 2 ^ min t (Nat.log 2 m))) (unaryWord (min t (Nat.log 2 m)))
  | 0, m => by simp [iterState, unaryWord]
  | t + 1, m => by
      rw [iterState, iterState_natLog2 x t m]
      simp only [run_cond, run_progUnaryLe, run_const, run_comp, run_fst, run_snd, run_pair,
        run_progDivMod2, run_cons, iterAcc, fstWord_pairWord, sndWord_pairWord, unaryWord_length,
        List.headD_cons, List.length_cons, List.length_nil]
      by_cases hlt : t < Nat.log 2 m
      · have hmin : min t (Nat.log 2 m) = t := Nat.min_eq_left (by omega)
        have hmin1 : min (t + 1) (Nat.log 2 m) = t + 1 := Nat.min_eq_left (by omega)
        rw [hmin, hmin1]
        have h2 : 2 ≤ m / 2 ^ t := by
          have hpow : 2 ^ (t + 1) ≤ m := by
            have hm_pos : m ≠ 0 := by
              intro hm0; subst hm0; simp at hlt
            exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : t + 1 ≤ Nat.log 2 m))
              (Nat.pow_log_le_self 2 hm_pos)
          rw [Nat.pow_succ] at hpow
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mpr (by omega)
        simp only [decide_eq_true h2, ↓reduceIte, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        simp [unaryWord, List.replicate_succ]
      · have hmin : min t (Nat.log 2 m) = Nat.log 2 m := Nat.min_eq_right (by omega)
        have hmin1 : min (t + 1) (Nat.log 2 m) = Nat.log 2 m := Nat.min_eq_right (by omega)
        rw [hmin, hmin1]
        have hlt2 : ¬ (2 ≤ m / 2 ^ Nat.log 2 m) := by
          intro hge
          have hpow : 2 ^ (Nat.log 2 m + 1) ≤ m := by
            rw [Nat.pow_succ]
            have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (Nat.log 2 m))).mp hge
            omega
          have hgt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
          omega
        simp [hlt2]

/-- Exact semantics of `progNatLog2`. -/
@[simp] theorem run_progNatLog2 (p : WordProg) (x : Word) :
    (progNatLog2 p).run x = unaryWord (Nat.log 2 (p.run x).length) := by
  simp only [progNatLog2, run_comp, run_snd, run_iter, run_pair, run_progUnaryLen, run_const]
  rw [iterState_natLog2, sndWord_pairWord, Nat.min_eq_right (Nat.log_le_self 2 _)]

/-- `progNatLog2` preserves polynomial time. -/
theorem hasPolyTime_progNatLog2 {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progNatLog2 p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  have hcur : HasPolyTime (.comp .fst iterAcc) := hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc
  have hans : HasPolyTime (.comp .snd iterAcc) := hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc
  refine hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_iter hp (hasPolyTime_pair (hasPolyTime_progUnaryLen hp) (hasPolyTime_const []))
      (hasPolyTime_cond (hasPolyTime_progUnaryLe (hasPolyTime_const [true, true]) hcur)
        (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_snd (hasPolyTime_progDivMod2 hcur))
          (hasPolyTime_comp (hasPolyTime_cons true) hans))
        hasPolyTime_iterAcc)
      ⟨((Op.add Op).add Op).add (PolyBound.const 2), fun x t _ => ?_⟩)
  simp only [run_pair, run_progUnaryLen, run_const]
  rw [iterState_natLog2, pairWord_length, unaryWord_length, unaryWord_length]
  have h1 : (p.run x).length / 2 ^ min t (Nat.log 2 (p.run x).length) ≤ (p.run x).length :=
    Nat.div_le_self _ _
  have h2 : min t (Nat.log 2 (p.run x).length) ≤ (p.run x).length :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.log_le_self 2 _)
  have h3 := hOp x
  have ha := Op.eval_add_le Op x.length
  have hb := (Op.add Op).eval_add_le Op x.length
  have hc := ((Op.add Op).add Op).eval_add_le (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at hc
  omega

/-- `WordProg` computing `unaryWord ((p.run x).length / b)` for any fixed `b ≥ 1`. -/
def progDivConst (b : Nat) (p : WordProg) : WordProg :=
  let rem := WordProg.comp .fst iterAcc
  let q := WordProg.comp .snd iterAcc
  .comp .snd
    (.iter p (.pair (progUnaryLen p) (.const []))
      (.cond (progUnaryLe (.const (unaryWord b)) rem)
        (.pair (progUnarySub rem (.const (unaryWord b))) (.comp (.cons true) q))
        iterAcc))

private theorem iterState_divConst {b : Nat} (hb : 0 < b) (x : Word) :
    ∀ (t m : Nat),
      iterState
        (.cond (progUnaryLe (.const (unaryWord b)) (.comp .fst iterAcc))
          (.pair (progUnarySub (.comp .fst iterAcc) (.const (unaryWord b)))
            (.comp (.cons true) (.comp .snd iterAcc)))
          iterAcc)
        x (pairWord (unaryWord m) []) t =
      pairWord (unaryWord (m - b * min t (m / b))) (unaryWord (min t (m / b)))
  | 0, m => by simp [iterState, unaryWord]
  | t + 1, m => by
      rw [iterState, iterState_divConst hb x t m]
      simp only [run_cond, run_progUnaryLe, run_const, run_comp, run_fst, run_snd, run_pair,
        run_progUnarySub, run_cons, iterAcc, fstWord_pairWord, sndWord_pairWord, unaryWord_length,
        List.headD_cons]
      by_cases hlt : t < m / b
      · have hmin : min t (m / b) = t := Nat.min_eq_left (by omega)
        have hmin1 : min (t + 1) (m / b) = t + 1 := Nat.min_eq_left (by omega)
        rw [hmin, hmin1]
        have hmul : b * (t + 1) ≤ m := by
          have := Nat.mul_div_le m b
          have hle : b * (t + 1) ≤ b * (m / b) := Nat.mul_le_mul_left b (by omega)
          omega
        have hge : b ≤ m - b * t := by rw [Nat.mul_add, Nat.mul_one] at hmul; omega
        simp only [decide_eq_true hge, ↓reduceIte]
        have hdrop : (unaryWord (m - b * t)).drop b = unaryWord (m - b * (t + 1)) := by
          simp only [unaryWord, List.drop_replicate]
          congr 1
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hdrop]
        simp [unaryWord, List.replicate_succ]
      · have hmin : min t (m / b) = m / b := Nat.min_eq_right (by omega)
        have hmin1 : min (t + 1) (m / b) = m / b := Nat.min_eq_right (by omega)
        rw [hmin, hmin1]
        have hnot : ¬ (b ≤ m - b * (m / b)) := by
          have hmod : m % b < b := Nat.mod_lt m hb
          have hdiv := Nat.div_add_mod m b
          omega
        simp [hnot]

/-- Exact semantics of `progDivConst` for `b > 0`. -/
theorem run_progDivConst {b : Nat} (hb : 0 < b) (p : WordProg) (x : Word) :
    (progDivConst b p).run x = unaryWord ((p.run x).length / b) := by
  simp only [progDivConst, run_comp, run_snd, run_iter, run_pair, run_progUnaryLen, run_const]
  rw [iterState_divConst hb, sndWord_pairWord, Nat.min_eq_right (Nat.div_le_self _ _)]

/-- `progDivConst` preserves polynomial time for every `b > 0`. -/
theorem hasPolyTime_progDivConst {b : Nat} (hb : 0 < b) {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progDivConst b p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  have hrem := hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc
  have hq := hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc
  refine hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_iter hp (hasPolyTime_pair (hasPolyTime_progUnaryLen hp) (hasPolyTime_const []))
      (hasPolyTime_cond (hasPolyTime_progUnaryLe (hasPolyTime_const _) hrem)
        (hasPolyTime_pair (hasPolyTime_progUnarySub hrem (hasPolyTime_const _))
          (hasPolyTime_comp (hasPolyTime_cons true) hq))
        hasPolyTime_iterAcc)
      ⟨((Op.add Op).add Op).add (PolyBound.const 2), fun x t _ => ?_⟩)
  simp only [run_pair, run_progUnaryLen, run_const]
  rw [iterState_divConst hb, pairWord_length, unaryWord_length, unaryWord_length]
  have h1 : (p.run x).length - b * min t ((p.run x).length / b) ≤ (p.run x).length := Nat.sub_le _ _
  have h2 : min t ((p.run x).length / b) ≤ (p.run x).length :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_self _ _)
  have h3 := hOp x
  have ha := Op.eval_add_le Op x.length
  have hb2 := (Op.add Op).eval_add_le Op x.length
  have hc := ((Op.add Op).add Op).eval_add_le (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at hc
  omega

/-- `WordProg` computing `unaryWord (min (2 ^ |kP x|) |capP x|)`. -/
def progPow2Capped (capP kP : WordProg) : WordProg :=
  let dbl := WordProg.append iterAcc iterAcc
  let cap := WordProg.comp capP iterOrig
  .iter kP (.cond (progUnaryLe (.const [true]) capP) (.const [true]) (progUnaryLen capP))
    (.cond (progUnaryLe dbl cap) dbl (progUnaryLen cap))

private theorem iterState_pow2Capped (capP : WordProg) (x : Word) :
    ∀ t : Nat,
      iterState
        (.cond (progUnaryLe (.append iterAcc iterAcc) (.comp capP iterOrig))
          (.append iterAcc iterAcc) (progUnaryLen (.comp capP iterOrig)))
        x (unaryWord (min 1 (capP.run x).length)) t =
      unaryWord (min (2 ^ t) (capP.run x).length)
  | 0 => rfl
  | t + 1 => by
      rw [iterState, iterState_pow2Capped capP x t]
      simp only [run_cond, run_progUnaryLe, run_append, run_comp, run_progUnaryLen, iterAcc,
        iterOrig, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, unaryWord_add,
        unaryWord_length, List.headD_cons]
      have h2t : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      by_cases hle : min (2 ^ t) (capP.run x).length + min (2 ^ t) (capP.run x).length ≤
          (capP.run x).length
      · simp only [decide_eq_true hle, ↓reduceIte]
        congr 1; omega
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        congr 1; omega

/-- Exact semantics of `progPow2Capped`. -/
@[simp] theorem run_progPow2Capped (capP kP : WordProg) (x : Word) :
    (progPow2Capped capP kP).run x =
      unaryWord (min (2 ^ (kP.run x).length) (capP.run x).length) := by
  have hinit :
      (WordProg.cond (progUnaryLe (.const [true]) capP) (.const [true]) (progUnaryLen capP)).run x =
        unaryWord (min 1 (capP.run x).length) := by
    simp only [run_cond, run_progUnaryLe, run_const, run_progUnaryLen, List.length_singleton,
      List.headD_cons]
    by_cases h1 : 1 ≤ (capP.run x).length
    · simp [h1, Nat.min_eq_left h1, unaryWord]
    · have h0 : (capP.run x).length = 0 := by omega
      simp [h0, unaryWord]
  simp only [progPow2Capped, run_iter, hinit]
  exact iterState_pow2Capped capP x (kP.run x).length

/-- `progPow2Capped` preserves polynomial time. -/
theorem hasPolyTime_progPow2Capped {capP kP : WordProg}
    (hc : HasPolyTime capP) (hk : HasPolyTime kP) :
    HasPolyTime (progPow2Capped capP kP) := by
  rcases hc.output_poly with ⟨Oc, hOc⟩
  have hinit : HasPolyTime
      (.cond (progUnaryLe (.const [true]) capP) (.const [true]) (progUnaryLen capP)) :=
    hasPolyTime_cond (hasPolyTime_progUnaryLe (hasPolyTime_const [true]) hc)
      (hasPolyTime_const [true]) (hasPolyTime_progUnaryLen hc)
  have hcap := hasPolyTime_comp hc hasPolyTime_iterOrig
  have hdbl := hasPolyTime_append hasPolyTime_iterAcc hasPolyTime_iterAcc
  refine hasPolyTime_iter hk hinit
    (hasPolyTime_cond (hasPolyTime_progUnaryLe hdbl hcap) hdbl (hasPolyTime_progUnaryLen hcap))
    ⟨Oc, fun x t _ => ?_⟩
  have hinit_eq :
      (WordProg.cond (progUnaryLe (.const [true]) capP) (.const [true]) (progUnaryLen capP)).run x =
        unaryWord (min 1 (capP.run x).length) := by
    simp only [run_cond, run_progUnaryLe, run_const, run_progUnaryLen, List.length_singleton,
      List.headD_cons]
    by_cases h1 : 1 ≤ (capP.run x).length
    · simp [h1, Nat.min_eq_left h1, unaryWord]
    · have h0 : (capP.run x).length = 0 := by omega
      simp [h0, unaryWord]
  rw [hinit_eq, iterState_pow2Capped, unaryWord_length]
  exact Nat.le_trans (Nat.min_le_right _ _) (hOc x)

/-- `WordProg` computing `[Nat.testBit (iP.run x).length (jP.run x).length]`. -/
def progTestBit (iP jP : WordProg) : WordProg :=
  .comp .fst (progDivMod2 (.iter jP (progUnaryLen iP) (.comp .snd (progDivMod2 iterAcc))))

private theorem iterState_shiftRight (x : Word) (m : Nat) :
    ∀ t : Nat,
      iterState (.comp .snd (progDivMod2 iterAcc)) x (unaryWord m) t = unaryWord (m / 2 ^ t)
  | 0 => by simp [iterState]
  | t + 1 => by
      rw [iterState, iterState_shiftRight x m t]
      simp only [run_comp, run_snd, run_progDivMod2, iterAcc, run_fst, fstWord_pairWord,
        sndWord_pairWord, unaryWord_length, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-- Exact semantics of `progTestBit`. -/
@[simp] theorem run_progTestBit (iP jP : WordProg) (x : Word) :
    (progTestBit iP jP).run x = [(iP.run x).length.testBit (jP.run x).length] := by
  simp only [progTestBit, run_comp, run_fst, run_progDivMod2, run_iter, run_progUnaryLen,
    fstWord_pairWord]
  rw [iterState_shiftRight, unaryWord_length]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hmod : (iP.run x).length / 2 ^ (jP.run x).length % 2 = 0 ∨
      (iP.run x).length / 2 ^ (jP.run x).length % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-- `progTestBit` preserves polynomial time. -/
theorem hasPolyTime_progTestBit {iP jP : WordProg}
    (hi : HasPolyTime iP) (hj : HasPolyTime jP) :
    HasPolyTime (progTestBit iP jP) := by
  rcases hi.output_poly with ⟨Oi, hOi⟩
  refine hasPolyTime_comp hasPolyTime_fst (hasPolyTime_progDivMod2
    (hasPolyTime_iter hj (hasPolyTime_progUnaryLen hi)
      (hasPolyTime_comp hasPolyTime_snd (hasPolyTime_progDivMod2 hasPolyTime_iterAcc))
      ⟨Oi, fun x t _ => ?_⟩))
  rw [run_progUnaryLen, iterState_shiftRight, unaryWord_length]
  exact Nat.le_trans (Nat.div_le_self _ _) (hOi x)

/-- `WordProg` checking whether `x` is a canonical well-formed `encodeCNF` (`(decodeCNF x).isSome`). -/
def progIsValidCNF : WordProg :=
  let nv := WordProg.fst
  let clw := WordProg.snd
  -- Inside `progAllList` over literals: input is `(lw, (cw, x))`
  let nvL := WordProg.comp .fst (.comp .snd .snd)
  let litValid : WordProg :=
    let lw := WordProg.fst
    let bs := WordProg.comp .tail lw
    let dec := progBinToUnaryCapped nvL bs
    let ov := WordProg.comp .fst dec
    let val := WordProg.comp .snd dec
    progAnd (progNot (.comp .isEmpty lw))
      (progAnd (progNot ov)
        (progAnd (progUnaryLt val nvL) (.eqWord (progUnaryToBin val) bs)))
  let clauseValid : WordProg :=
    progAnd (.eqWord (progMapList .fst .fst) .fst) (progAllList .fst litValid)
  progAnd .isPair
    (progAnd (.eqWord nv (progUnaryLen nv))
      (progAnd (.eqWord (progMapList clw .fst) clw)
        (progAllList clw clauseValid)))

/-- `progIsValidCNF` runs in polynomial time. -/
theorem hasPolyTime_progIsValidCNF : HasPolyTime progIsValidCNF := by
  have hnvL : HasPolyTime (.comp .fst (.comp .snd .snd)) :=
    hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)
  have hbs := hasPolyTime_comp hasPolyTime_tail hasPolyTime_fst
  have hdec := hasPolyTime_progBinToUnaryCapped hnvL hbs
  have hval := hasPolyTime_comp hasPolyTime_snd hdec
  have hlitV := hasPolyTime_progAnd
    (hasPolyTime_progNot (hasPolyTime_comp hasPolyTime_isEmpty hasPolyTime_fst))
    (hasPolyTime_progAnd (hasPolyTime_progNot (hasPolyTime_comp hasPolyTime_fst hdec))
      (hasPolyTime_progAnd (hasPolyTime_progUnaryLt hval hnvL)
        (hasPolyTime_eqWord (hasPolyTime_progUnaryToBin hval) hbs)))
  have hclV := hasPolyTime_progAnd
    (hasPolyTime_eqWord (hasPolyTime_progMapList hasPolyTime_fst hasPolyTime_fst) hasPolyTime_fst)
    (hasPolyTime_progAllList hasPolyTime_fst hlitV)
  exact hasPolyTime_progAnd hasPolyTime_isPair
    (hasPolyTime_progAnd (hasPolyTime_eqWord hasPolyTime_fst (hasPolyTime_progUnaryLen hasPolyTime_fst))
      (hasPolyTime_progAnd
        (hasPolyTime_eqWord (hasPolyTime_progMapList hasPolyTime_snd hasPolyTime_fst) hasPolyTime_snd)
        (hasPolyTime_progAllList hasPolyTime_snd hclV)))

private theorem decodeOptList_some_iff {α : Type} (dec : Word → Option α) :
    ∀ ws : List Word, (∃ xs, decodeOptList dec ws = some xs) ↔ ∀ u ∈ ws, ∃ a, dec u = some a
  | [] => by simp [decodeOptList]
  | w :: ws => by
      simp only [decodeOptList, List.mem_cons]
      constructor
      · rintro ⟨xs, hxs⟩ u (rfl | hu)
        · cases hw : dec u with
          | none => simp [hw] at hxs
          | some a => exact ⟨a, rfl⟩
        · cases hw : dec w with
          | none => simp [hw] at hxs
          | some a =>
              cases hws : decodeOptList dec ws with
              | none => simp [hw, hws] at hxs
              | some as => exact (decodeOptList_some_iff dec ws).mp ⟨as, hws⟩ u hu
      · intro hall
        obtain ⟨a, ha⟩ := hall w (Or.inl rfl)
        obtain ⟨as, has⟩ := (decodeOptList_some_iff dec ws).mpr (fun u hu => hall u (Or.inr hu))
        exact ⟨a :: as, by simp [ha, has]⟩

private theorem decodeOptList_mem_iff {α : Type} (dec : Word → Option α) :
    ∀ {ws : List Word} {xs : List α}, decodeOptList dec ws = some xs →
      (∀ a ∈ xs, ∃ w ∈ ws, dec w = some a) ∧ (∀ w ∈ ws, ∃ a ∈ xs, dec w = some a)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [decodeOptList] at h
  | w :: ws, xs, h => by
      simp only [decodeOptList] at h
      cases h1 : dec w with
      | none => simp [h1] at h
      | some a =>
          cases h2 : decodeOptList dec ws with
          | none => simp [h1, h2] at h
          | some as =>
              simp only [h1, h2, Option.some.injEq] at h
              subst h
              have ih := decodeOptList_mem_iff dec h2
              constructor
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ⟨w, by simp, h1⟩
                · obtain ⟨u, hu, hdu⟩ := ih.1 x hx
                  exact ⟨u, by simp [hu], hdu⟩
              · intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · exact ⟨a, by simp, h1⟩
                · obtain ⟨x, hx, hdx⟩ := ih.2 u hu
                  exact ⟨x, by simp [hx], hdx⟩

private theorem litValid_cond_iff (nv : Word) (lw : Word) :
    (!lw.isEmpty) = true ∧
      (!(binToUnaryCappedAux nv.length lw.tail).1) = true ∧
      (binToUnaryCappedAux nv.length lw.tail).2 < nv.length ∧
      natToBin (binToUnaryCappedAux nv.length lw.tail).2 = lw.tail ↔
      ∃ l : Lit, decodeLit lw = some l ∧ l.1 < nv.length := by
  cases lw with
  | nil => simp [decodeLit]
  | cons s bs =>
      simp only [List.isEmpty_cons, Bool.not_false, true_and, List.tail_cons, decodeLit]
      constructor
      · rintro ⟨hov, hlt, hbin⟩
        have hle : binToNat bs ≤ nv.length := by
          by_contra hgt
          have h1 := binToUnaryCappedAux_overflow nv.length bs (by omega)
          rw [h1] at hov; cases hov
        have hex := binToUnaryCappedAux_exact nv.length bs hle
        rw [hex] at hlt hbin
        exact ⟨(binToNat bs, s), by simp [hbin], hlt⟩
      · rintro ⟨⟨v, s'⟩, hdec, hlt⟩
        split at hdec
        · rename_i heq
          simp only [Option.some.injEq, Prod.mk.injEq] at hdec
          rcases hdec with ⟨rfl, rfl⟩
          simp only [beq_iff_eq] at heq
          have hex := binToUnaryCappedAux_exact nv.length bs (by omega)
          rw [hex]
          exact ⟨rfl, hlt, heq⟩
        · simp at hdec

/-- Exact specification of `progIsValidCNF`: accepts iff `decodeCNF x` succeeds. -/
theorem run_progIsValidCNF_iff (x : Word) :
    (progIsValidCNF.run x).headD false = true ↔ (decodeCNF x).isSome = true := by
  simp only [progIsValidCNF, run_progAnd_head, run_isPair, run_eqWord, run_progUnaryLen,
    run_progMapList, run_progAllList, run_progNot, run_progUnaryLt, run_progUnaryToBin,
    run_progBinToUnaryCapped, run_comp, run_tail, run_isEmpty, run_fst, run_snd,
    fstWord_pairWord, sndWord_pairWord, List.headD_cons, unaryWord_length, List.map_id',
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hpair, hnv, hclw, hall⟩
    have hclauses : ∀ cw ∈ decodeList (sndWord x), ∃ c, decodeClause cw = some c := by
      intro cw hcw
      obtain ⟨hcweq, hlv⟩ := hall cw hcw
      simp only [decodeClause, hcweq, beq_self_eq_true, ↓reduceIte]
      apply (decodeOptList_some_iff decodeLit _).mpr
      intro lw hlw
      obtain ⟨l, hl, _⟩ := (litValid_cond_iff (fstWord x) lw).mp (hlv lw hlw)
      exact ⟨l, hl⟩
    obtain ⟨cs, hcs⟩ := (decodeOptList_some_iff decodeClause _).mpr hclauses
    let φ : CNFFormula := ⟨(fstWord x).length, cs⟩
    have hwf : φ.WellFormed = true := by
      simp only [CNFFormula.WellFormed, φ, List.all_eq_true]
      intro c hc l hl
      obtain ⟨cw, hcw, hdcw⟩ := (decodeOptList_mem_iff decodeClause hcs).1 c hc
      obtain ⟨hcweq, hlv⟩ := hall cw hcw
      simp only [decodeClause, hcweq, beq_self_eq_true, ↓reduceIte] at hdcw
      obtain ⟨lw, hlw, hdlw⟩ := (decodeOptList_mem_iff decodeLit hdcw).1 l hl
      obtain ⟨l', hl', hlt'⟩ := (litValid_cond_iff (fstWord x) lw).mp (hlv lw hlw)
      rw [hdlw] at hl'; injection hl' with hll; subst hll
      exact decide_eq_true hlt'
    have hdec : decodeCNF x = some φ := by
      simp only [decodeCNF, hpair, ↓reduceIte]
      have h1 : (fstWord x == unaryWord (fstWord x).length) = true := beq_iff_eq.mpr hnv
      have h2 : (encodeList (decodeList (sndWord x)) == sndWord x) = true := beq_iff_eq.mpr hclw
      simp only [h1, h2, Bool.and_self, ↓reduceIte, hcs, φ, hwf]
    simp [hdec]
  · intro hsome
    cases hdec : decodeCNF x with
    | none => simp [hdec] at hsome
    | some φ =>
        obtain ⟨hwf, henc⟩ := encodeCNF_of_decodeCNF hdec
        subst henc
        simp only [encodeCNF, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          unaryWord_length, decodeList_encodeList, true_and]
        intro cw hcw
        rw [List.mem_map] at hcw
        rcases hcw with ⟨c, hc, rfl⟩
        simp only [encodeClause, decodeList_encodeList, true_and]
        intro lw hlw
        rw [List.mem_map] at hlw
        rcases hlw with ⟨l, hl, rfl⟩
        simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwf
        simpa only [unaryWord_length] using
          (litValid_cond_iff (unaryWord φ.numVars) (encodeLit l)).mpr
            ⟨l, decodeLit_encodeLit l, by simpa using hwf c hc l hl⟩

/-- Concrete `WordProg` verifier for `satLang` on `pairWord x w`. -/
def satVerifierProg : WordProg :=
  let x := WordProg.fst
  let clw := WordProg.comp .snd x
  let nvL := WordProg.comp .fst (.comp .fst (.comp .snd .snd))
  let wL := WordProg.comp .snd (.comp .snd .snd)
  let litSat : WordProg :=
    let lw := WordProg.fst
    let val := WordProg.comp .snd (progBinToUnaryCapped nvL (.comp .tail lw))
    .eqWord (progGetBit val wL) (.comp .headBit lw)
  progAnd (.comp progIsValidCNF x) (progAllList clw (progAnyList .fst litSat))

/-- Concrete `CNF-SAT` belongs to `InNP` via `satVerifierProg` with linear witness bound. -/
theorem satLang_inNP : InNP satLang := by
  have hnvL : HasPolyTime (.comp .fst (.comp .fst (.comp .snd .snd))) :=
    hasPolyTime_comp hasPolyTime_fst
      (hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd))
  have hwL : HasPolyTime (.comp .snd (.comp .snd .snd)) :=
    hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)
  have hval := hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_progBinToUnaryCapped hnvL (hasPolyTime_comp hasPolyTime_tail hasPolyTime_fst))
  have hlitS := hasPolyTime_eqWord (hasPolyTime_progGetBit hval hwL)
    (hasPolyTime_comp hasPolyTime_headBit hasPolyTime_fst)
  have hv : HasPolyTime satVerifierProg :=
    hasPolyTime_progAnd (hasPolyTime_comp hasPolyTime_progIsValidCNF hasPolyTime_fst)
      (hasPolyTime_progAllList (hasPolyTime_comp hasPolyTime_snd hasPolyTime_fst)
        (hasPolyTime_progAnyList hasPolyTime_fst hlitS))
  refine ⟨satVerifierProg, PolyBound.linear 1, hv, fun x => ?_⟩
  have hrun : ∀ w : Word,
      (satVerifierProg.run (pairWord x w)).headD false = true ↔
        ∃ φ : CNFFormula, decodeCNF x = some φ ∧ evalCNF (fun v => w.getD v false) φ = true := by
    intro w
    simp only [satVerifierProg, run_progAnd_head, run_comp, run_progAllList, run_progAnyList,
      run_eqWord, run_progGetBit, run_progBinToUnaryCapped, run_headBit, run_tail, run_fst,
      run_snd, fstWord_pairWord, sndWord_pairWord, List.headD_cons, unaryWord_length,
      Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.cons.injEq, and_true]
    rw [run_progIsValidCNF_iff]
    constructor
    · rintro ⟨hsome, hall⟩
      cases hdec : decodeCNF x with
      | none => simp [hdec] at hsome
      | some φ =>
          obtain ⟨hwf, henc⟩ := encodeCNF_of_decodeCNF hdec
          refine ⟨φ, rfl, ?_⟩
          simp only [evalCNF, List.all_eq_true]
          intro c hc
          have hcw : encodeClause c ∈ decodeList (sndWord x) := by
            rw [← henc, encodeCNF, sndWord_pairWord, decodeList_encodeList]
            exact List.mem_map.mpr ⟨c, hc, rfl⟩
          obtain ⟨lw, hlw, hsat⟩ := hall (encodeClause c) hcw
          rw [encodeClause, decodeList_encodeList, List.mem_map] at hlw
          rcases hlw with ⟨l, hl, rfl⟩
          simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwf
          have hlt := hwf c hc l hl
          have hnv_eq : (fstWord x).length = φ.numVars := by
            rw [← henc, encodeCNF, fstWord_pairWord, unaryWord_length]
          rw [hnv_eq] at hsat
          have hex := binToUnaryCappedAux_exact φ.numVars (natToBin l.1) (by simp; omega)
          simp only [encodeLit, List.tail_cons, List.headD_cons, hex, binToNat_natToBin] at hsat
          simp only [evalClause, List.any_eq_true]
          exact ⟨l, hl, by simp only [evalLit, beq_iff_eq]; exact hsat⟩
    · rintro ⟨φ, hdec, hsat⟩
      obtain ⟨hwf, henc⟩ := encodeCNF_of_decodeCNF hdec
      refine ⟨by simp [hdec], ?_⟩
      intro cw hcw
      rw [← henc, encodeCNF, sndWord_pairWord, decodeList_encodeList, List.mem_map] at hcw
      rcases hcw with ⟨c, hc, rfl⟩
      simp only [evalCNF, List.all_eq_true] at hsat
      have hcs := hsat c hc
      simp only [evalClause, List.any_eq_true] at hcs
      rcases hcs with ⟨l, hl, hls⟩
      refine ⟨encodeLit l, ?_, ?_⟩
      · rw [encodeClause, decodeList_encodeList]; exact List.mem_map.mpr ⟨l, hl, rfl⟩
      · simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwf
        have hlt := hwf c hc l hl
        have hnv_eq : (fstWord x).length = φ.numVars := by
          rw [← henc, encodeCNF, fstWord_pairWord, unaryWord_length]
        rw [hnv_eq]
        have hex := binToUnaryCappedAux_exact φ.numVars (natToBin l.1) (by simp; omega)
        simp only [evalLit, beq_iff_eq] at hls
        simp only [encodeLit, List.tail_cons, List.headD_cons, hex, binToNat_natToBin, hls]
  constructor
  · intro hsat
    simp only [satLang] at hsat
    cases hdec : decodeCNF x with
    | none => simp [hdec] at hsat
    | some φ =>
        simp only [hdec] at hsat
        obtain ⟨hwf, henc⟩ := encodeCNF_of_decodeCNF hdec
        obtain ⟨α, hα⟩ := (isSatBool_eq_true_iff hwf).mp hsat
        let w : Word := (List.range φ.numVars).map α
        refine ⟨w, ?_, (hrun w).mpr ⟨φ, hdec, ?_⟩⟩
        · have hnv := numVars_le_encodeCNF φ
          rw [henc] at hnv
          simp only [w, List.length_map, List.length_range, PolyBound.eval_linear, Nat.one_mul]
          omega
        · simp only [evalCNF, List.all_eq_true] at hα ⊢
          intro c hc
          have hcα := hα c hc
          simp only [evalClause, List.any_eq_true] at hcα ⊢
          rcases hcα with ⟨l, hl, hlα⟩
          simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwf
          have hlt := hwf c hc l hl
          refine ⟨l, hl, ?_⟩
          simpa [evalLit, w, List.getD, hlt] using hlα
  · rintro ⟨w, _, hw⟩
    obtain ⟨φ, hdec, hsat⟩ := (hrun w).mp hw
    obtain ⟨hwf, _⟩ := encodeCNF_of_decodeCNF hdec
    simp only [satLang, hdec]
    exact (isSatBool_eq_true_iff hwf).mpr ⟨fun v => w.getD v false, hsat⟩

/-! ### Part 4b: Concrete `WordProg` Compilation of Ogihara's Self-Reducibility `SAT` Decider -/

private theorem filterIdxAux_ignore_idx (p : Word → Bool) :
    ∀ (idx : Nat) (es : List Word), filterIdxAux (fun _ e => p e) idx es = es.filter p
  | _, [] => rfl
  | idx, e :: es => by
      simp only [filterIdxAux, List.filter_cons, filterIdxAux_ignore_idx p (idx + 1) es]

/-- `WordProg` realizing `substVar v val φ` on `encodeCNF φ` given `vBin = natToBin v`. -/
def progSubstVar (vBinP : WordProg) (val : Bool) (cnfP : WordProg) : WordProg :=
  -- Inside `progFlatMapIdxList` over clauses: input is `(idx, (cw, orig))`
  let cw := WordProg.comp .fst .snd
  let orig := WordProg.comp .snd .snd
  let vBinC := WordProg.comp vBinP orig
  let satLit := WordProg.comp (.cons val) vBinC
  -- Inside `progAnyList cw`: input is `(lw, (idx, (cw, orig)))`
  let hasSat := progAnyList cw (.eqWord .fst (.comp satLit .snd))
  -- Inside `progFilterIdxList cw`: input is `(lidx, (lw, (idx, (cw, orig))))`
  let keepLit := progNot (.eqWord (.comp .tail (.comp .fst .snd))
    (.comp vBinC (.comp .snd .snd)))
  let clauseStep := .cond hasSat (.const []) (.pair (progFilterIdxList cw keepLit) (.const []))
  .pair (.comp .fst cnfP) (progFlatMapIdxList (.comp .snd cnfP) clauseStep)

/-- Exact semantics of `progSubstVar` on canonical encodings. -/
theorem run_progSubstVar {vBinP cnfP : WordProg} {x : Word} {v : Nat} (val : Bool)
    {φ : CNFFormula} (hv : vBinP.run x = natToBin v) (hφ : cnfP.run x = encodeCNF φ) :
    (progSubstVar vBinP val cnfP).run x = encodeCNF (substVar v val φ) := by
  simp only [progSubstVar, run_pair, run_comp, run_fst, hφ, encodeCNF, fstWord_pairWord]
  congr 1
  have hvalid : ∀ i e, ∃ ys,
      (WordProg.cond
        (progAnyList (.comp .fst .snd) (.eqWord .fst (.comp (.comp (.cons val) (.comp vBinP (.comp .snd .snd))) .snd)))
        (.const [])
        (.pair (progFilterIdxList (.comp .fst .snd)
          (progNot (.eqWord (.comp .tail (.comp .fst .snd))
            (.comp (.comp vBinP (.comp .snd .snd)) (.comp .snd .snd))))) (.const []))).run
        (pairWord (unaryWord i) (pairWord e x)) = encodeList ys := by
    intro i e
    simp only [run_cond, run_const, run_pair]
    split
    · exact ⟨[], rfl⟩
    · exact ⟨[_], rfl⟩
  rw [run_progFlatMapIdxList _ _ _ hvalid]
  simp only [run_comp, run_snd, hφ, encodeCNF, sndWord_pairWord, decodeList_encodeList]
  congr 1
  simp only [substVar]
  suffices h : ∀ (idx : Nat) (cs : List Clause),
      flatMapIdxAux
        (fun i e => decodeList
          ((WordProg.cond
            (progAnyList (.comp .fst .snd)
              (.eqWord .fst (.comp (.comp (.cons val) (.comp vBinP (.comp .snd .snd))) .snd)))
            (.const [])
            (.pair (progFilterIdxList (.comp .fst .snd)
              (progNot (.eqWord (.comp .tail (.comp .fst .snd))
                (.comp (.comp vBinP (.comp .snd .snd)) (.comp .snd .snd))))) (.const []))).run
            (pairWord (unaryWord i) (pairWord e x))))
        idx (cs.map encodeClause) =
      (cs.filterMap (substClause v val)).map encodeClause by
    exact h 0 φ.clauses
  intro idx cs
  induction cs generalizing idx with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, flatMapIdxAux, List.filterMap_cons]
      rw [ih (idx + 1)]
      simp only [run_cond, run_progAnyList, run_progFilterIdxList, run_eqWord, run_progNot,
        run_comp, run_cons, run_tail, run_fst, run_snd, run_const, run_pair, fstWord_pairWord,
        sndWord_pairWord, hv, encodeClause, decodeList_encodeList, List.headD_cons, substClause]
      have hany : (c.map encodeLit).any (fun w => (w == val :: natToBin v)) =
          c.any (fun l => l.1 == v && l.2 == val) := by
        induction c with
        | nil => rfl
        | cons l ls ihl =>
            simp only [List.map_cons, List.any_cons, encodeLit]
            rw [ihl]
            congr 1
            cases l with
            | mk u s =>
                apply Bool.eq_iff_iff.mpr
                simp only [beq_iff_eq, List.cons.injEq, Bool.and_eq_true]
                exact ⟨fun ⟨hs, hu⟩ => ⟨natToBin_inj hu, hs⟩, fun ⟨hu, hs⟩ => ⟨hs, hu ▸ rfl⟩⟩
      rw [hany]
      cases hsat : c.any (fun l => l.1 == v && l.2 == val)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
        have hfilt : ∀ cs' : Clause, filterIdxAux
            (fun _ e => !(e.tail == natToBin v)) 0 (cs'.map encodeLit) =
            (cs'.filter (fun l => l.1 != v)).map encodeLit := by
          intro cs'
          rw [filterIdxAux_ignore_idx]
          induction cs' with
          | nil => rfl
          | cons l ls ihl =>
              simp only [List.map_cons, List.filter_cons, encodeLit, List.tail_cons]
              rw [ihl]
              have hbe : (!(natToBin l.1 == natToBin v)) = (l.1 != v) := by
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne]
                exact ⟨fun h heq => h (heq ▸ rfl), fun h heq => h (natToBin_inj heq)⟩
              cases h1 : (l.1 != v)
              · rw [h1] at hbe; simp [hbe]
              · rw [h1] at hbe; simp [hbe, encodeLit]
        rw [hfilt c]
        simp [encodeClause]
      · simp

/-- `progSubstVar` preserves polynomial time. -/
theorem hasPolyTime_progSubstVar {vBinP cnfP : WordProg} (val : Bool)
    (hv : HasPolyTime vBinP) (hφ : HasPolyTime cnfP) :
    HasPolyTime (progSubstVar vBinP val cnfP) := by
  have hcw := hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd
  have horig := hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd
  have hvC := hasPolyTime_comp hv horig
  have hsat := hasPolyTime_comp (hasPolyTime_cons val) hvC
  have hany := hasPolyTime_progAnyList hcw
    (hasPolyTime_eqWord hasPolyTime_fst (hasPolyTime_comp hsat hasPolyTime_snd))
  have hkeep := hasPolyTime_progNot
    (hasPolyTime_eqWord (hasPolyTime_comp hasPolyTime_tail hcw) (hasPolyTime_comp hvC horig))
  have hstep := hasPolyTime_cond hany (hasPolyTime_const [])
    (hasPolyTime_pair (hasPolyTime_progFilterIdxList hcw hkeep) (hasPolyTime_const []))
  exact hasPolyTime_pair (hasPolyTime_comp hasPolyTime_fst hφ)
    (hasPolyTime_progFlatMapIdxList (hasPolyTime_comp hasPolyTime_snd hφ) hstep)

/-- `WordProg` realizing `expandFrontier v L` on `encodeList (L.map encodeCNF)`. -/
def progExpandFrontier (vBinP listP : WordProg) : WordProg :=
  let φP := WordProg.comp .fst .snd
  let vP := WordProg.comp vBinP (.comp .snd .snd)
  progFlatMapIdxList listP
    (.pair (progSubstVar vP false φP) (.pair (progSubstVar vP true φP) (.const [])))

/-- Exact semantics of `progExpandFrontier`. -/
theorem run_progExpandFrontier {vBinP listP : WordProg} {x : Word} {v : Nat}
    {L : List CNFFormula} (hv : vBinP.run x = natToBin v)
    (hL : listP.run x = encodeList (L.map encodeCNF)) :
    (progExpandFrontier vBinP listP).run x = encodeList ((expandFrontier v L).map encodeCNF) := by
  simp only [progExpandFrontier]
  rw [run_progFlatMapIdxList _ _ _ (fun _ _ => ⟨[_, _], rfl⟩), hL, decodeList_encodeList]
  congr 1
  simp only [expandFrontier]
  suffices h : ∀ (idx : Nat) (gs : List CNFFormula),
      flatMapIdxAux
        (fun i e => decodeList
          ((WordProg.pair
              (progSubstVar (.comp vBinP (.comp .snd .snd)) false (.comp .fst .snd))
              (.pair (progSubstVar (.comp vBinP (.comp .snd .snd)) true (.comp .fst .snd))
                (.const []))).run
            (pairWord (unaryWord i) (pairWord e x))))
        idx (gs.map encodeCNF) =
      (gs.flatMap (fun φ => [substVar v false φ, substVar v true φ])).map encodeCNF by
    exact h 0 L
  intro idx gs
  induction gs generalizing idx with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.map_cons, flatMapIdxAux, List.flatMap_cons, List.cons_append, List.nil_append]
      rw [ih (idx + 1)]
      simp only [run_pair, run_const, decodeList_pairWord, decodeList_nil, List.cons_append,
        List.nil_append]
      rw [run_progSubstVar false (v := v) (φ := φ) (by simp [hv]) (by simp),
        run_progSubstVar true (v := v) (φ := φ) (by simp [hv]) (by simp)]

/-- `progExpandFrontier` preserves polynomial time. -/
theorem hasPolyTime_progExpandFrontier {vBinP listP : WordProg}
    (hv : HasPolyTime vBinP) (hL : HasPolyTime listP) :
    HasPolyTime (progExpandFrontier vBinP listP) := by
  have hφ := hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd
  have hvP := hasPolyTime_comp hv (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)
  exact hasPolyTime_progFlatMapIdxList hL
    (hasPolyTime_pair (hasPolyTime_progSubstVar false hvP hφ)
      (hasPolyTime_pair (hasPolyTime_progSubstVar true hvP hφ) (hasPolyTime_const [])))

/-- `WordProg` computing `unaryWord (maxNumVars fs)` on `encodeList (fs.map encodeCNF)`. -/
def progMaxNumVars (fsP : WordProg) : WordProg :=
  .foldList fsP (.const [])
    (.cond (progUnaryLe (.comp .fst foldElem) foldAcc) foldAcc (.comp .fst foldElem))

private theorem foldListState_maxNumVars (x : Word) :
    ∀ (idx : Nat) (fs : List CNFFormula),
      foldListState
        (.cond (progUnaryLe (.comp .fst foldElem) foldAcc) foldAcc (.comp .fst foldElem))
        x [] idx (fs.map encodeCNF) = unaryWord (maxNumVars fs)
  | _, [] => rfl
  | idx, φ :: fs => by
      simp only [List.map_cons]
      rw [foldListState, foldListState_maxNumVars x (idx + 1) fs]
      simp only [run_cond, run_progUnaryLe, run_comp, foldElem, foldAcc, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord, encodeCNF, unaryWord_length, List.headD_cons,
        maxNumVars]
      by_cases h : φ.numVars ≤ maxNumVars fs
      · simp [h, Nat.max_eq_right h]
      · simp [h, Nat.max_eq_left (by omega : maxNumVars fs ≤ φ.numVars)]

private theorem foldListState_maxNumVars_len_le (x : Word) (M : Nat) :
    ∀ (idx : Nat) (es : List Word),
      (∀ e ∈ es, e.length ≤ M) →
      (foldListState
        (.cond (progUnaryLe (.comp .fst foldElem) foldAcc) foldAcc (.comp .fst foldElem))
        x [] idx es).length ≤ M
  | _, [], _ => Nat.zero_le M
  | idx, e :: es, hM => by
      rw [foldListState]
      simp only [run_cond, run_progUnaryLe, run_comp, foldElem, foldAcc, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      have ih := foldListState_maxNumVars_len_le x M (idx + 1) es
        (fun u hu => hM u (List.mem_cons_of_mem _ hu))
      split
      · exact ih
      · exact Nat.le_trans (fstWord_length_le e) (hM e List.mem_cons_self)

/-- Exact semantics of `progMaxNumVars`. -/
theorem run_progMaxNumVars {fsP : WordProg} {x : Word} {fs : List CNFFormula}
    (hfs : fsP.run x = encodeList (fs.map encodeCNF)) :
    (progMaxNumVars fsP).run x = unaryWord (maxNumVars fs) := by
  simp only [progMaxNumVars, run_foldList, run_const, hfs, decodeList_encodeList]
  exact foldListState_maxNumVars x 0 fs

/-- `progMaxNumVars` preserves polynomial time. -/
theorem hasPolyTime_progMaxNumVars {fsP : WordProg} (hfs : HasPolyTime fsP) :
    HasPolyTime (progMaxNumVars fsP) := by
  rcases hfs.output_poly with ⟨Of, hOf⟩
  have he := hasPolyTime_comp hasPolyTime_fst hasPolyTime_foldElem
  refine hasPolyTime_foldList hfs (hasPolyTime_const [])
    (hasPolyTime_cond (hasPolyTime_progUnaryLe he hasPolyTime_foldAcc) hasPolyTime_foldAcc he)
    ⟨Of, fun x suf i ⟨pref, hpre, _⟩ => ?_⟩
  rw [run_const]
  refine foldListState_maxNumVars_len_le x (Of.eval x.length) i suf fun e he_mem => ?_
  have hin : e ∈ decodeList (fsP.run x) := by rw [← hpre, List.mem_append]; exact Or.inr he_mem
  exact Nat.le_trans (mem_decodeList_length_le _ e hin) (hOf x)

private def progDisjShiftClauses (fsP : WordProg) : WordProg :=
  let mU := progListLen fsP
  let φW := WordProg.comp .fst .snd
  let origF := WordProg.comp .snd .snd
  let clwF := WordProg.comp .snd φW
  let idxC := WordProg.comp .fst .snd
  let φWC := WordProg.comp φW .snd
  let origC := WordProg.comp origF .snd
  let negSel := WordProg.comp (.cons false) (progUnaryToBin idxC)
  let nvL := WordProg.comp .fst (.comp φWC .snd)
  let mUL := WordProg.comp mU (.comp origC .snd)
  let vU := WordProg.comp .snd (progBinToUnaryCapped nvL (.comp .tail .fst))
  let shiftedLit := .append (.comp .headBit .fst) (progUnaryToBin (.append vU mUL))
  progMapList clwF (.pair negSel (progMapList .fst shiftedLit))

/-- `WordProg` realizing `disjunctiveOrList fs` on `encodeList (fs.map encodeCNF)`. -/
def progDisjunctiveOrList (fsP : WordProg) : WordProg :=
  let mU := progListLen fsP
  let maxNV := progMaxNumVars fsP
  let selClause : WordProg :=
    .foldList fsP (.const []) (.pair (.comp (.cons true) (progUnaryToBin foldIdx)) foldAcc)
  .pair (.append mU maxNV) (.pair selClause (progFlatMapIdxList fsP (progDisjShiftClauses fsP)))

private theorem foldListState_selClause (x : Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState (.pair (.comp (.cons true) (progUnaryToBin foldIdx)) foldAcc) x [] idx es =
        encodeList ((List.range es.length).map (fun j => true :: natToBin (idx + j)))
  | _, [] => rfl
  | idx, _ :: es => by
      rw [foldListState, foldListState_selClause x (idx + 1) es]
      simp only [run_pair, run_comp, run_cons, run_progUnaryToBin, foldIdx, foldAcc, run_fst,
        run_snd, fstWord_pairWord, sndWord_pairWord, unaryWord_length, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.map_map, encodeList_cons, Nat.add_zero]
      congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      congr 2; omega

/-- Exact semantics of `progDisjunctiveOrList` on well-formed CNF lists. -/
theorem run_progDisjunctiveOrList {fsP : WordProg} {x : Word} {fs : List CNFFormula}
    (hfs : fsP.run x = encodeList (fs.map encodeCNF))
    (hwf : ∀ φ ∈ fs, φ.WellFormed = true) :
    (progDisjunctiveOrList fsP).run x = encodeCNF (disjunctiveOrList fs) := by
  simp only [progDisjunctiveOrList, run_pair, run_append, run_progListLen,
    run_progMaxNumVars hfs, hfs, decodeList_encodeList, List.length_map, unaryWord_add,
    encodeCNF, disjunctiveOrList, List.map_cons, encodeList_cons]
  congr 1
  congr 1
  · simp only [run_foldList, run_const, hfs, decodeList_encodeList]
    rw [foldListState_selClause, List.length_map]
    simp only [encodeClause, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [encodeLit]
  · rw [run_progFlatMapIdxList _ _ _
        (fun _ _ => by dsimp only [progDisjShiftClauses]; exact ⟨_, run_progMapList _ _ _⟩),
      hfs, decodeList_encodeList]
    congr 1
    have haux : ∀ (idx : Nat) (gs : List CNFFormula),
        (∀ φ ∈ gs, φ.WellFormed = true) →
        flatMapIdxAux (fun i e => decodeList ((progDisjShiftClauses fsP).run (pairWord (unaryWord i) (pairWord e x))))
          idx (gs.map encodeCNF) = (disjOrClauses fs.length idx gs).map encodeClause := by
      intro idx gs hgs
      induction gs generalizing idx with
      | nil => rfl
      | cons φ rest ih =>
          simp only [List.map_cons, flatMapIdxAux, disjOrClauses, List.map_append]
          rw [ih (idx + 1) (fun ψ hψ => hgs ψ (List.mem_cons_of_mem _ hψ))]
          congr 1
          have hwφ := hgs φ List.mem_cons_self
          simp only [progDisjShiftClauses, run_progMapList, run_comp, run_snd, run_fst,
            fstWord_pairWord, sndWord_pairWord, encodeCNF, decodeList_encodeList, List.map_map]
          apply List.map_congr_left
          intro c hc
          simp only [Function.comp_def, run_pair, run_comp, run_cons, run_progUnaryToBin,
            run_progMapList, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord,
            unaryWord_length, encodeClause, decodeList_encodeList, List.map_cons, encodeList_cons]
          congr 2
          simp only [shiftClause, List.map_map]
          apply List.map_congr_left
          intro l hl
          simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwφ
          have hlt := hwφ c hc l hl
          have hex := binToUnaryCappedAux_exact φ.numVars (natToBin l.1) (by simp; omega)
          simp only [Function.comp_def, run_append, run_comp, run_headBit, run_progUnaryToBin,
            run_snd, run_progBinToUnaryCapped, run_tail, run_progListLen, run_fst,
            fstWord_pairWord, sndWord_pairWord, hfs, decodeList_encodeList, List.length_map,
            encodeLit, List.headD_cons, List.tail_cons, unaryWord_length, hex, binToNat_natToBin,
            unaryWord_add, List.singleton_append]
    exact haux 0 fs hwf

/-- `progDisjunctiveOrList` preserves polynomial time. -/
theorem hasPolyTime_progDisjunctiveOrList {fsP : WordProg} (hfs : HasPolyTime fsP) :
    HasPolyTime (progDisjunctiveOrList fsP) := by
  rcases hfs.output_poly with ⟨Of, hOf⟩
  have hmU := hasPolyTime_progListLen hfs
  have hmax := hasPolyTime_progMaxNumVars hfs
  have hsel : HasPolyTime
      (.foldList fsP (.const []) (.pair (.comp (.cons true) (progUnaryToBin foldIdx)) foldAcc)) := by
    let perLit : PolyBound := (Of.add Of).add (PolyBound.const 6)
    refine hasPolyTime_foldList hfs (hasPolyTime_const [])
      (hasPolyTime_pair (hasPolyTime_comp (hasPolyTime_cons true)
        (hasPolyTime_progUnaryToBin hasPolyTime_foldIdx)) hasPolyTime_foldAcc)
      ⟨Of.mul perLit, fun x suf i ⟨pref, hpre, hi⟩ => ?_⟩
    rw [run_const, foldListState_selClause]
    have hlw := hOf x
    have hdec := decodeList_length_le (fsP.run x)
    have htot : i + suf.length ≤ (fsP.run x).length := by
      have hlen : pref.length + suf.length = (decodeList (fsP.run x)).length := by
        rw [← hpre, List.length_append]
      omega
    have helem : ∀ w ∈ (List.range suf.length).map (fun j => true :: natToBin (i + j)),
        w.length ≤ Of.eval x.length + 2 := by
      intro w hw
      rw [List.mem_map] at hw
      rcases hw with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      simp only [List.length_cons]
      have h1 := natToBin_length_le (i + j)
      have h2 : Nat.log 2 (i + j) ≤ i + j := Nat.log_le_self 2 _
      omega
    have henc := encodeList_length_le helem
    rw [List.length_map, List.length_range] at henc
    have hper : 2 * (Of.eval x.length + 2) + 2 ≤ perLit.eval x.length := by
      have ha := Of.eval_add_le Of x.length
      have hb := (Of.add Of).eval_add_le (PolyBound.const 6) x.length
      simp only [PolyBound.eval_const] at hb
      dsimp only [perLit] at hb ⊢
      omega
    rw [← Of.eval_mul_eq perLit x.length]
    exact Nat.le_trans henc (Nat.mul_le_mul (by omega) hper)
  have hφW := hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd
  have horigF := hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd
  have hclwF := hasPolyTime_comp hasPolyTime_snd hφW
  have hidxC := hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd
  have hφWC := hasPolyTime_comp hφW hasPolyTime_snd
  have horigC := hasPolyTime_comp horigF hasPolyTime_snd
  have hneg := hasPolyTime_comp (hasPolyTime_cons false) (hasPolyTime_progUnaryToBin hidxC)
  have hnvL := hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hφWC hasPolyTime_snd)
  have hmUL := hasPolyTime_comp hmU (hasPolyTime_comp horigC hasPolyTime_snd)
  have hvU := hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_progBinToUnaryCapped hnvL (hasPolyTime_comp hasPolyTime_tail hasPolyTime_fst))
  have hslit := hasPolyTime_append (hasPolyTime_comp hasPolyTime_headBit hasPolyTime_fst)
    (hasPolyTime_progUnaryToBin (hasPolyTime_append hvU hmUL))
  have hscl := hasPolyTime_pair hneg (hasPolyTime_progMapList hasPolyTime_fst hslit)
  have hall := hasPolyTime_progFlatMapIdxList hfs (hasPolyTime_progMapList hclwF hscl)
  exact hasPolyTime_pair (hasPolyTime_append hmU hmax) (hasPolyTime_pair hsel hall)

/-- Helper `WordProg` computing `encodeCNF (binaryDisj k F (k - 1 - t))` directly from
`pairWord (unaryWord t) orig`, independent of any loop accumulator. -/
def progBinaryDisjAt (kP pow2kP listP : WordProg) : WordProg :=
  let kO := WordProg.comp kP .snd
  let p2O := WordProg.comp pow2kP .snd
  let listO := WordProg.comp listP .snd
  let jU := progUnarySub (progUnarySub kO (.const [true])) .fst
  let pref := progFilterIdxList listO (progUnaryLt foldIdx (.comp p2O (.comp .snd .snd)))
  let slice := progFilterIdxList pref (progTestBit foldIdx (.comp jU (.comp .snd .snd)))
  progDisjunctiveOrList slice

/-- `progBinaryDisjAt` preserves polynomial time. -/
theorem hasPolyTime_progBinaryDisjAt {kP pow2kP listP : WordProg}
    (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP) (hL : HasPolyTime listP) :
    HasPolyTime (progBinaryDisjAt kP pow2kP listP) := by
  have hkO := hasPolyTime_comp hk hasPolyTime_snd
  have hp2O := hasPolyTime_comp hp2 hasPolyTime_snd
  have hLO := hasPolyTime_comp hL hasPolyTime_snd
  have hjU := hasPolyTime_progUnarySub (hasPolyTime_progUnarySub hkO (hasPolyTime_const [true]))
    hasPolyTime_fst
  have hpref := hasPolyTime_progFilterIdxList hLO
    (hasPolyTime_progUnaryLt hasPolyTime_foldIdx
      (hasPolyTime_comp hp2O (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)))
  have hslice := hasPolyTime_progFilterIdxList hpref
    (hasPolyTime_progTestBit hasPolyTime_foldIdx
      (hasPolyTime_comp hjU (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)))
  exact hasPolyTime_progDisjunctiveOrList hslice

/-- `WordProg` building the `k`-element `encodeList` of binary-indexed disjunctions
`[encodeCNF (binaryDisj k F 0), ..., encodeCNF (binaryDisj k F (k - 1))]`. -/
def progBuildBinaryDisj (kP pow2kP listP : WordProg) : WordProg :=
  .iter kP (.const []) (.pair (.comp (progBinaryDisjAt kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)

private theorem filterIdxAux_take_lt (m : Nat) :
    ∀ (idx : Nat) (es : List Word),
      filterIdxAux (fun i _ => decide (i < m)) idx es = es.take (m - idx)
  | _, [] => by simp [filterIdxAux]
  | idx, e :: es => by
      simp only [filterIdxAux]
      by_cases h : idx < m
      · have hsub : m - idx = (m - (idx + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons]
        simp only [decide_eq_true h, ↓reduceIte, filterIdxAux_take_lt m (idx + 1) es]
      · have hsub : m - idx = 0 := by omega
        rw [hsub, List.take_zero]
        have hfl : decide (idx < m) = false := decide_eq_false h
        simp only [hfl, Bool.false_eq_true, ↓reduceIte]
        rw [filterIdxAux_take_lt m (idx + 1) es, show m - (idx + 1) = 0 by omega, List.take_zero]

private theorem filterIdxAux_binarySlice (k : Nat) (L : List CNFFormula)
    (hlen : 2 ^ k ≤ L.length) (j : Fin k) :
    filterIdxAux (fun i _ => i.testBit j.val) 0 ((L.map encodeCNF).take (2 ^ k)) =
      (binarySlice k (prefixFamily k L) j).map encodeCNF := by
  have hlen_take : ((L.map encodeCNF).take (2 ^ k)).length = 2 ^ k := by
    simp [Nat.min_eq_left hlen]
  have hgen : ∀ (m : Nat) (hm : m ≤ 2 ^ k),
      filterIdxAux (fun i _ => i.testBit j.val) (2 ^ k - m)
        (((L.map encodeCNF).take (2 ^ k)).drop (2 ^ k - m)) =
      (((List.finRange (2 ^ k)).drop (2 ^ k - m)).filter (fun i => i.val.testBit j.val)).map
        (fun i => encodeCNF (prefixFamily k L i)) := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_eq_nil_of_le (by rw [hlen_take]),
          List.drop_eq_nil_of_le (by simp)]
        rfl
    | succ m ih =>
        intro hm
        have hpos : 2 ^ k - (m + 1) < 2 ^ k := by omega
        have hidxL : 2 ^ k - (m + 1) < L.length := Nat.lt_of_lt_of_le hpos hlen
        have hdrop1 : ((L.map encodeCNF).take (2 ^ k)).drop (2 ^ k - (m + 1)) =
            encodeCNF L[2 ^ k - (m + 1)] ::
              ((L.map encodeCNF).take (2 ^ k)).drop (2 ^ k - m) := by
          have h := List.drop_eq_getElem_cons (l := (L.map encodeCNF).take (2 ^ k))
            (i := 2 ^ k - (m + 1)) (by omega)
          rw [show 2 ^ k - (m + 1) + 1 = 2 ^ k - m by omega] at h
          rw [h]
          congr 1
          simp [List.getElem_take, List.getElem_map]
        have hdrop2 : (List.finRange (2 ^ k)).drop (2 ^ k - (m + 1)) =
            ⟨2 ^ k - (m + 1), hpos⟩ :: (List.finRange (2 ^ k)).drop (2 ^ k - m) := by
          have h := List.drop_eq_getElem_cons (l := List.finRange (2 ^ k))
            (i := 2 ^ k - (m + 1)) (by simp [hpos])
          rw [show 2 ^ k - (m + 1) + 1 = 2 ^ k - m by omega] at h
          simpa using h
        rw [hdrop1, hdrop2, filterIdxAux, List.filter_cons,
          show 2 ^ k - (m + 1) + 1 = 2 ^ k - m by omega, ih (by omega)]
        cases hb : (2 ^ k - (m + 1)).testBit j.val
        · simp
        · simp only [↓reduceIte, List.map_cons]
          congr 1
          simp [prefixFamily, List.getD, hidxL]
  have h0 := hgen (2 ^ k) (Nat.le_refl _)
  simpa [binarySlice, List.map_map, Function.comp_def] using h0

/-- Exact semantics of `progBinaryDisjAt`. -/
theorem run_progBinaryDisjAt {kP pow2kP listP : WordProg} {x : Word} {k t : Nat}
    {L : List CNFFormula} (ht : t < k) (hk : kP.run x = unaryWord k)
    (hp2 : pow2kP.run x = unaryWord (2 ^ k))
    (hL : listP.run x = encodeList (L.map encodeCNF))
    (hlen : 2 ^ k ≤ L.length) (hwf : ∀ φ ∈ L, φ.WellFormed = true) :
    (progBinaryDisjAt kP pow2kP listP).run (pairWord (unaryWord t) x) =
      encodeCNF (binaryDisj k (prefixFamily k L) ⟨k - 1 - t, by omega⟩) := by
  let jFin : Fin k := ⟨k - 1 - t, by omega⟩
  have hslice :
      (progFilterIdxList
        (progFilterIdxList (.comp listP .snd)
          (progUnaryLt foldIdx (.comp (.comp pow2kP .snd) (.comp .snd .snd))))
        (progTestBit foldIdx
          (.comp (progUnarySub (progUnarySub (.comp kP .snd) (.const [true])) .fst)
            (.comp .snd .snd)))).run (pairWord (unaryWord t) x) =
      encodeList ((binarySlice k (prefixFamily k L) jFin).map encodeCNF) := by
    simp only [run_progFilterIdxList, run_comp, run_fst, run_snd, fstWord_pairWord,
      sndWord_pairWord, hL, decodeList_encodeList, run_progUnaryLt, foldIdx, hp2, unaryWord_length,
      List.headD_cons, filterIdxAux_take_lt, Nat.sub_zero, run_progTestBit, run_progUnarySub, hk,
      run_const, List.length_singleton, List.length_drop]
    congr 1
    exact filterIdxAux_binarySlice k L hlen jFin
  refine run_progDisjunctiveOrList hslice fun φ hφ => ?_
  obtain ⟨i, _, rfl⟩ := (mem_binarySlice_iff k (prefixFamily k L) jFin φ).mp hφ
  have hilt : i.val < L.length := Nat.lt_of_lt_of_le i.isLt hlen
  simp only [prefixFamily, List.getD, hilt, List.getElem?_eq_getElem, Option.getD_some]
  exact hwf _ (List.getElem_mem hilt)

/-- Exact semantics of `progBuildBinaryDisj`. -/
theorem run_progBuildBinaryDisj {kP pow2kP listP : WordProg} {x : Word} {k : Nat}
    {L : List CNFFormula} (hk : kP.run x = unaryWord k)
    (hp2 : pow2kP.run x = unaryWord (2 ^ k))
    (hL : listP.run x = encodeList (L.map encodeCNF))
    (hlen : 2 ^ k ≤ L.length) (hwf : ∀ φ ∈ L, φ.WellFormed = true) :
    (progBuildBinaryDisj kP pow2kP listP).run x =
      encodeList (List.ofFn (fun j : Fin k => encodeCNF (binaryDisj k (prefixFamily k L) j))) := by
  simp only [progBuildBinaryDisj, run_iter, run_const, hk, unaryWord_length]
  have haux : ∀ t : Nat, (ht : t ≤ k) →
      iterState (.pair (.comp (progBinaryDisjAt kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
        x [] t =
      encodeList (List.ofFn (fun r : Fin t =>
        encodeCNF (binaryDisj k (prefixFamily k L) ⟨k - t + r.val, by omega⟩))) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        rw [iterState, ih (by omega)]
        simp only [run_pair, run_comp, iterIdx, iterOrig, iterAcc, run_fst, run_snd,
          fstWord_pairWord, sndWord_pairWord]
        rw [run_progBinaryDisjAt (by omega) hk hp2 hL hlen hwf]
        simp only [List.ofFn_succ, encodeList_cons]
        congr 1
        · congr 2; apply Fin.ext; dsimp; omega
        · congr 1; apply List.ext_getElem
          · simp
          · intro r h1 h2
            simp only [List.getElem_ofFn]
            congr 2; apply Fin.ext; dsimp; omega
  rw [haux k (Nat.le_refl k)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    congr 2; apply Fin.ext; dsimp; omega

/-- `progBuildBinaryDisj` preserves polynomial time. -/
theorem hasPolyTime_progBuildBinaryDisj {kP pow2kP listP : WordProg}
    (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP) (hL : HasPolyTime listP) :
    HasPolyTime (progBuildBinaryDisj kP pow2kP listP) := by
  have hat := hasPolyTime_progBinaryDisjAt hk hp2 hL
  rcases hk.output_poly with ⟨Ok, hOk⟩
  rcases hat.output_poly with ⟨Od, hOd⟩
  let argB : PolyBound := (Ok.add Ok).add ((PolyBound.linear 1).add (PolyBound.const 2))
  let elemB : PolyBound := Od.comp argB
  let perElem : PolyBound := (elemB.add elemB).add (PolyBound.const 2)
  refine hasPolyTime_iter hk (hasPolyTime_const [])
    (hasPolyTime_pair (hasPolyTime_comp hat (hasPolyTime_pair hasPolyTime_iterIdx hasPolyTime_iterOrig))
      hasPolyTime_iterAcc)
    ⟨Ok.mul perElem, fun x t ht => ?_⟩
  rw [run_const]
  have hlen_t : ∀ s : Nat, s ≤ (kP.run x).length →
      (iterState (.pair (.comp (progBinaryDisjAt kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
        x [] s).length ≤ s * (2 * elemB.eval x.length + 2) := by
    intro s
    induction s with
    | zero => intro _; simp [iterState]
    | succ s ih =>
        intro hs
        rw [iterState]
        have hstep_run :
            (WordProg.pair (.comp (progBinaryDisjAt kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc).run
              (pairWord (unaryWord s) (pairWord (iterState
                (.pair (.comp (progBinaryDisjAt kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
                x [] s) x)) =
            pairWord ((progBinaryDisjAt kP pow2kP listP).run (pairWord (unaryWord s) x))
              (iterState (.pair (.comp (progBinaryDisjAt kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
                x [] s) := by
          simp only [run_pair, run_comp, iterIdx, iterOrig, iterAcc, run_fst, run_snd,
            fstWord_pairWord, sndWord_pairWord]
        rw [hstep_run, pairWord_length]
        have harg : (pairWord (unaryWord s) x).length ≤ argB.eval x.length := by
          simp only [pairWord_length, unaryWord_length]
          have h1 := hOk x
          have ha := Ok.eval_add_le Ok x.length
          have hb := (PolyBound.linear 1).eval_add_le (PolyBound.const 2) x.length
          have hc := (Ok.add Ok).eval_add_le ((PolyBound.linear 1).add (PolyBound.const 2)) x.length
          simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at hb
          dsimp only [argB] at hc ⊢
          omega
        have hd_le : ((progBinaryDisjAt kP pow2kP listP).run (pairWord (unaryWord s) x)).length ≤
            elemB.eval x.length :=
          Nat.le_trans (hOd _) (Nat.le_trans (Od.mono harg) (Od.eval_comp_le argB x.length))
        have ih' := ih (by omega)
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have h1 := hlen_t t ht
  have hper : 2 * elemB.eval x.length + 2 ≤ perElem.eval x.length := by
    have ha := elemB.eval_add_le elemB x.length
    have hb := (elemB.add elemB).eval_add_le (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const] at hb
    dsimp only [perElem] at hb ⊢
    omega
  rw [← Ok.eval_mul_eq perElem x.length]
  exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_trans ht (hOk x)) hper)

/-- `WordProg` checking whether the first `|kP x|` bits of `wordP.run x` are all `false`. -/
def progAllZeroPrefix (kP wordP : WordProg) : WordProg :=
  .iter kP (.const [true])
    (progAnd iterAcc (progNot (progGetBit iterIdx (.comp wordP iterOrig))))

private theorem iterState_allZeroPrefix (wordP : WordProg) (x : Word) :
    ∀ t : Nat,
      iterState (progAnd iterAcc (progNot (progGetBit iterIdx (.comp wordP iterOrig)))) x [true] t =
        [isAllFalse t (fun j : Fin t => (wordP.run x).getD j.val false)]
  | 0 => rfl
  | t + 1 => by
      rw [iterState, iterState_allZeroPrefix wordP x t]
      simp only [progAnd, run_cond, run_progNot, run_progGetBit, run_comp, iterAcc, iterIdx,
        iterOrig, run_fst, run_snd, run_const, fstWord_pairWord, sndWord_pairWord, unaryWord_length,
        List.headD_cons]
      have hiff : ∀ b : Bool,
          (if isAllFalse t (fun j : Fin t => (wordP.run x).getD j.val false) = true then [!b] else [false]) =
          [isAllFalse t (fun j : Fin t => (wordP.run x).getD j.val false) && !b] := by
        intro b; cases isAllFalse t (fun j : Fin t => (wordP.run x).getD j.val false) <;> rfl
      rw [hiff]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', isAllFalse_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩ ⟨j, hj⟩
        by_cases hjt : j < t
        · exact h1 ⟨j, hjt⟩
        · have : j = t := by omega
          subst this; exact h2
      · intro hall
        exact ⟨fun j => hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hall ⟨t, Nat.lt_succ_self t⟩⟩

/-- Exact semantics of `progAllZeroPrefix`. -/
@[simp] theorem run_progAllZeroPrefix (kP wordP : WordProg) (x : Word) :
    (progAllZeroPrefix kP wordP).run x =
      [isAllFalse (kP.run x).length (fun j : Fin (kP.run x).length => (wordP.run x).getD j.val false)] := by
  simp only [progAllZeroPrefix, run_iter, run_const]
  exact iterState_allZeroPrefix wordP x (kP.run x).length

/-- `progAllZeroPrefix` preserves polynomial time. -/
theorem hasPolyTime_progAllZeroPrefix {kP wordP : WordProg}
    (hk : HasPolyTime kP) (hw : HasPolyTime wordP) :
    HasPolyTime (progAllZeroPrefix kP wordP) := by
  refine hasPolyTime_iter hk (hasPolyTime_const [true])
    (hasPolyTime_progAnd hasPolyTime_iterAcc
      (hasPolyTime_progNot (hasPolyTime_progGetBit hasPolyTime_iterIdx
        (hasPolyTime_comp hw hasPolyTime_iterOrig))))
    ⟨PolyBound.const 1, fun x t _ => ?_⟩
  rw [run_const, iterState_allZeroPrefix]
  simp

/-- `WordProg` extracting the first `|kP x|` bits of `wordP.run x` (padded with `false`). -/
def progTakePrefixBits (kP wordP : WordProg) : WordProg :=
  progReverse (.iter kP (.const [])
    (.cond (progGetBit iterIdx (.comp wordP iterOrig))
      (.comp (.cons true) iterAcc) (.comp (.cons false) iterAcc)))

private theorem ofFn_succ_eq_append {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ++
      [f ⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_ofFn] at h1
    by_cases hin : i < n
    · rw [List.getElem_append_left (by simp [hin]), List.getElem_ofFn, List.getElem_ofFn]
    · have hi : i = n := by omega
      subst hi
      rw [List.getElem_append_right (by simp), List.getElem_ofFn]
      simp [List.length_ofFn]

private theorem iterState_takePrefixBits (wordP : WordProg) (x : Word) :
    ∀ t : Nat,
      iterState
        (.cond (progGetBit iterIdx (.comp wordP iterOrig))
          (.comp (.cons true) iterAcc) (.comp (.cons false) iterAcc))
        x [] t =
      (List.ofFn (fun j : Fin t => (wordP.run x).getD j.val false)).reverse
  | 0 => rfl
  | t + 1 => by
      rw [iterState, iterState_takePrefixBits wordP x t]
      simp only [run_cond, run_progGetBit, run_comp, run_cons, iterIdx, iterOrig, iterAcc, run_fst,
        run_snd, fstWord_pairWord, sndWord_pairWord, unaryWord_length, List.headD_cons]
      rw [ofFn_succ_eq_append t (fun j : Fin (t + 1) => (wordP.run x).getD j.val false),
        List.reverse_append, List.reverse_singleton, List.singleton_append]
      cases (wordP.run x).getD t false <;> rfl

/-- Exact semantics of `progTakePrefixBits`. -/
@[simp] theorem run_progTakePrefixBits (kP wordP : WordProg) (x : Word) :
    (progTakePrefixBits kP wordP).run x =
      List.ofFn (fun j : Fin (kP.run x).length => (wordP.run x).getD j.val false) := by
  simp only [progTakePrefixBits, run_progReverse, run_iter, run_const]
  rw [iterState_takePrefixBits, List.reverse_reverse]

/-- `progTakePrefixBits` preserves polynomial time. -/
theorem hasPolyTime_progTakePrefixBits {kP wordP : WordProg}
    (hk : HasPolyTime kP) (hw : HasPolyTime wordP) :
    HasPolyTime (progTakePrefixBits kP wordP) := by
  rcases hk.output_poly with ⟨Ok, hOk⟩
  refine hasPolyTime_progReverse (hasPolyTime_iter hk (hasPolyTime_const [])
    (hasPolyTime_cond (hasPolyTime_progGetBit hasPolyTime_iterIdx
        (hasPolyTime_comp hw hasPolyTime_iterOrig))
      (hasPolyTime_comp (hasPolyTime_cons true) hasPolyTime_iterAcc)
      (hasPolyTime_comp (hasPolyTime_cons false) hasPolyTime_iterAcc))
    ⟨Ok, fun x t ht => ?_⟩)
  rw [run_const, iterState_takePrefixBits, List.length_reverse, List.length_ofFn]
  exact Nat.le_trans ht (hOk x)

private theorem binToNat_ofFn :
    ∀ (k : Nat) (b : Fin k → Bool), binToNat (List.ofFn b) = bitsToNat k b
  | 0, _ => rfl
  | k + 1, b => by
      have hbin_app : ∀ (xs ys : Word), binToNat (xs ++ ys) = binToNat xs + 2 ^ xs.length * binToNat ys := by
        intro xs ys
        induction xs with
        | nil => simp [binToNat]
        | cons c cs ih =>
            simp only [List.cons_append, binToNat, List.length_cons, ih, Nat.pow_succ]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ cs.length)]
            omega
      rw [ofFn_succ_eq_append k b, hbin_app, binToNat_ofFn k, List.length_ofFn, bitsToNat]
      simp only [binToNat, Nat.mul_zero, Nat.add_zero]
      cases b ⟨k, Nat.lt_succ_self k⟩ <;> simp

private theorem filterIdxAux_eraseIdx (target : Nat) :
    ∀ (idx : Nat) (es : List Word),
      filterIdxAux (fun i _ => !(unaryWord i == unaryWord target)) idx es =
        if idx ≤ target then es.eraseIdx (target - idx) else es
  | _, [] => by split <;> rfl
  | idx, e :: es => by
      simp only [filterIdxAux]
      by_cases hlt : idx < target
      · have hne : (unaryWord idx == unaryWord target) = false :=
          beq_eq_false_iff_ne.mpr (fun heq => by have := unaryWord_inj heq; omega)
        have hle1 : idx ≤ target := by omega
        have hle2 : idx + 1 ≤ target := by omega
        have hsub : target - idx = (target - (idx + 1)) + 1 := by omega
        simp only [hne, Bool.not_false, ↓reduceIte, hle1, hsub, List.eraseIdx_cons_succ]
        rw [filterIdxAux_eraseIdx target (idx + 1) es]
        simp [hle2]
      · by_cases heq : idx = target
        · subst heq
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.le_refl, Nat.sub_self, List.eraseIdx_zero, List.tail_cons]
          rw [filterIdxAux_eraseIdx idx (idx + 1) es]
          have hnot : ¬ (idx + 1 ≤ idx) := by omega
          simp [hnot]
        · have hne : (unaryWord idx == unaryWord target) = false :=
            beq_eq_false_iff_ne.mpr (fun h => heq (unaryWord_inj h))
          have hnot1 : ¬ (idx ≤ target) := by omega
          have hnot2 : ¬ (idx + 1 ≤ target) := by omega
          simp only [hne, Bool.not_false, ↓reduceIte, hnot1]
          rw [filterIdxAux_eraseIdx target (idx + 1) es]
          simp [hnot2]

/-- Canonical encoding of a `FrontierState` as `pairWord [halted] encodedList`. -/
def encodeFrontier : FrontierState → Word
  | none => pairWord [true] []
  | some L => pairWord [false] (encodeList (L.map encodeCNF))

/-- `WordProg` realizing one `pruneStep` given comparator `f` and parameter programs
`nP`, `kP`, `pow2kP` (operating on input `pairWord st x`). -/
def progPruneStep (nP kP pow2kP f : WordProg) : WordProg :=
  let st := WordProg.fst
  let orig := WordProg.snd
  let halted := WordProg.comp .fst st
  let listW := WordProg.comp .snd st
  let nO := WordProg.comp nP orig
  let kO := WordProg.comp kP orig
  let p2O := WordProg.comp pow2kP orig
  let disjs := progBuildBinaryDisj kO p2O listW
  let bW := WordProg.comp f (.pair nO disjs)
  let allZero := progAllZeroPrefix kO bW
  let iStarU := WordProg.comp .snd (progBinToUnaryCapped p2O (progTakePrefixBits kO bW))
  let dropped := progFilterIdxList listW (progNot (.eqWord foldIdx (.comp iStarU (.comp .snd .snd))))
  .cond halted st
    (.cond (progUnaryLe p2O (progListLen listW))
      (.cond allZero (.const (pairWord [true] [])) (.pair (.const [false]) dropped))
      st)

/-- `progPruneStep` preserves polynomial time whenever `nP`, `kP`, `pow2kP`, `f` do. -/
theorem hasPolyTime_progPruneStep {nP kP pow2kP f : WordProg}
    (hn : HasPolyTime nP) (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP) (hf : HasPolyTime f) :
    HasPolyTime (progPruneStep nP kP pow2kP f) := by
  have hst := hasPolyTime_fst
  have horig := hasPolyTime_snd
  have hhalted := hasPolyTime_comp hasPolyTime_fst hst
  have hlistW := hasPolyTime_comp hasPolyTime_snd hst
  have hnO := hasPolyTime_comp hn horig
  have hkO := hasPolyTime_comp hk horig
  have hp2O := hasPolyTime_comp hp2 horig
  have hdisjs := hasPolyTime_progBuildBinaryDisj hkO hp2O hlistW
  have hbW := hasPolyTime_comp hf (hasPolyTime_pair hnO hdisjs)
  have hallZ := hasPolyTime_progAllZeroPrefix hkO hbW
  have hiStar := hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_progBinToUnaryCapped hp2O (hasPolyTime_progTakePrefixBits hkO hbW))
  have hdrop := hasPolyTime_progFilterIdxList hlistW
    (hasPolyTime_progNot (hasPolyTime_eqWord hasPolyTime_foldIdx
      (hasPolyTime_comp hiStar (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd))))
  exact hasPolyTime_cond hhalted hst
    (hasPolyTime_cond (hasPolyTime_progUnaryLe hp2O (hasPolyTime_progListLen hlistW))
      (hasPolyTime_cond hallZ (hasPolyTime_const _) (hasPolyTime_pair (hasPolyTime_const [false]) hdrop))
      hst)

private theorem progPruneStep_snd_length_le (nP kP pow2kP f : WordProg) (st orig : Word) :
    (sndWord ((progPruneStep nP kP pow2kP f).run (pairWord st orig))).length ≤ (sndWord st).length := by
  simp only [progPruneStep, run_cond, run_progUnaryLe, run_progListLen, run_comp, run_fst,
    run_snd, run_const, run_pair, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  split
  · exact Nat.le_refl _
  · split
    · split
      · simp
      · rw [sndWord_pairWord, run_progFilterIdxList]
        simp only [run_comp, run_snd, run_fst, fstWord_pairWord]
        exact Nat.le_trans (encodeList_filterIdxAux_length_le _ 0 _)
          (encodeList_decodeList_length_le (sndWord st))
    · exact Nat.le_refl _

private theorem progPruneStep_fst_length_le (nP kP pow2kP f : WordProg) (st orig : Word) :
    (fstWord ((progPruneStep nP kP pow2kP f).run (pairWord st orig))).length ≤
      max (fstWord st).length 1 := by
  simp only [progPruneStep, run_cond, run_progUnaryLe, run_progListLen, run_comp, run_fst,
    run_snd, run_const, run_pair, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  split
  · exact Nat.le_max_left _ _
  · split
    · split <;> simp
    · exact Nat.le_max_left _ _

private theorem progPruneStep_isPairWord (nP kP pow2kP f : WordProg) {st : Word}
    (hp : isPairWord st = true) (orig : Word) :
    isPairWord ((progPruneStep nP kP pow2kP f).run (pairWord st orig)) = true := by
  simp only [progPruneStep, run_cond, run_progUnaryLe, run_progListLen, run_comp, run_fst,
    run_snd, run_const, run_pair, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  split
  · exact hp
  · split
    · split <;> exact isPairWord_pairWord _ _
    · exact hp

private theorem map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp [map_eraseIdx f l i]

/-- Exact semantics of `progPruneStep` matching `pruneStep` with comparator induced by `f`. -/
theorem run_progPruneStep {nP kP pow2kP f : WordProg} {x : Word} {N k : Nat}
    (hn : nP.run x = unaryWord N) (hk : kP.run x = unaryWord k)
    (hp2 : pow2kP.run x = unaryWord (2 ^ k))
    (st : FrontierState)
    (hwf : match st with | none => True | some L => ∀ φ ∈ L, φ.WellFormed = true) :
    let cmp : (Fin k → CNFFormula) → (Fin k → Bool) := fun fs j =>
      (f.run (pairWord (unaryWord N) (encodeList (List.ofFn (fun r => encodeCNF (fs r)))))).getD j.val false
    (progPruneStep nP kP pow2kP f).run (pairWord (encodeFrontier st) x) =
      encodeFrontier (pruneStep k cmp st) := by
  intro cmp
  cases st with
  | none =>
      simp [progPruneStep, encodeFrontier, pruneStep]
  | some L =>
      simp only [progPruneStep, encodeFrontier, pruneStep, run_cond, run_progUnaryLe,
        run_progListLen, run_comp, run_fst, run_snd, run_const, run_pair, fstWord_pairWord,
        sndWord_pairWord, hp2, unaryWord_length, decodeList_encodeList, List.length_map,
        List.headD_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : 2 ^ k ≤ L.length
      · simp only [decide_eq_true hlen, ↓reduceIte]
        have hdisj :
            (progBuildBinaryDisj (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst)).run
              (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x) =
            encodeList (List.ofFn (fun j : Fin k => encodeCNF (binaryDisj k (prefixFamily k L) j))) :=
          run_progBuildBinaryDisj (by simp [hk]) (by simp [hp2]) (by simp) hlen hwf
        let bWord := f.run (pairWord (unaryWord N)
          (encodeList (List.ofFn (fun j : Fin k => encodeCNF (binaryDisj k (prefixFamily k L) j)))))
        have hbW_eq :
            (WordProg.comp f (.pair (.comp nP .snd)
              (progBuildBinaryDisj (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst)))).run
              (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x) = bWord := by
          simp only [run_comp, run_pair, run_snd, sndWord_pairWord, hn, hdisj, bWord]
        have hkl : ((WordProg.comp kP .snd).run
            (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x)).length = k := by
          simp [hk]
        have hallZ_eq :
            ((progAllZeroPrefix (.comp kP .snd)
              (.comp f (.pair (.comp nP .snd)
                (progBuildBinaryDisj (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst))))).run
              (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x)).headD false =
            isAllFalse k (cmp (binaryDisj k (prefixFamily k L))) := by
          rw [run_progAllZeroPrefix, List.headD_cons]
          apply Bool.eq_iff_iff.mpr
          simp only [isAllFalse_eq_true_iff]
          constructor
          · intro h j
            have hj := h ⟨j.val, by omega⟩
            rw [hbW_eq] at hj; exact hj
          · intro h j
            rw [hbW_eq]
            exact h ⟨j.val, by omega⟩
        rw [hallZ_eq]
        by_cases hz : isAllFalse k (cmp (binaryDisj k (prefixFamily k L))) = true
        · simp only [hlen, hz, ↓reduceIte]
        · simp only [hlen, hz, ↓reduceIte]
          rw [run_progFilterIdxList]
          simp only [run_comp, run_snd, run_fst, fstWord_pairWord, sndWord_pairWord,
            decodeList_encodeList]
          have hiStar :
              (WordProg.comp .snd (progBinToUnaryCapped (.comp pow2kP .snd)
                (progTakePrefixBits (.comp kP .snd)
                  (.comp f (.pair (.comp nP .snd)
                    (progBuildBinaryDisj (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst))))))).run
                (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x) =
              unaryWord (bitsToNat k (cmp (binaryDisj k (prefixFamily k L)))) := by
            rw [run_comp, run_snd, run_progBinToUnaryCapped, run_progTakePrefixBits, hbW_eq]
            have hp2l : ((WordProg.comp pow2kP .snd).run
                (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x)).length = 2 ^ k := by
              simp [hp2]
            rw [hp2l, sndWord_pairWord]
            have hof_eq :
                List.ofFn (fun j : Fin ((WordProg.comp kP .snd).run
                    (pairWord (pairWord [false] (encodeList (L.map encodeCNF))) x)).length =>
                  bWord.getD j.val false) =
                List.ofFn (cmp (binaryDisj k (prefixFamily k L))) := by
              apply List.ext_getElem
              · simp [hk]
              · intro i h1 h2; simp [cmp, bWord]
            rw [hof_eq]
            have hle_bits : binToNat (List.ofFn (cmp (binaryDisj k (prefixFamily k L)))) ≤ 2 ^ k := by
              rw [binToNat_ofFn]
              exact Nat.le_of_lt (bitsToNat_lt k _)
            rw [binToUnaryCappedAux_exact (2 ^ k) _ hle_bits, binToNat_ofFn]
          have hfn_eq :
              (fun i (e : Word) =>
                ((progNot (.eqWord foldIdx (.comp (.comp .snd (progBinToUnaryCapped
                  (.comp pow2kP .snd) (progTakePrefixBits (.comp kP .snd)
                    (.comp f (.pair (.comp nP .snd)
                      (progBuildBinaryDisj (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst)))))))
                  (.comp .snd .snd)))).run
                  (pairWord (unaryWord i) (pairWord e (pairWord (pairWord [false]
                    (encodeList (L.map encodeCNF))) x)))).headD false) =
              (fun i _ => !(unaryWord i == unaryWord (bitsToNat k (cmp (binaryDisj k (prefixFamily k L)))))) := by
            funext i e
            simp only [run_progNot, run_eqWord, run_comp, foldIdx, run_fst, run_snd,
              fstWord_pairWord, sndWord_pairWord, hiStar, List.headD_cons]
          rw [hfn_eq, filterIdxAux_eraseIdx]
          simp [map_eraseIdx]
      · simp [hlen]

/-- `WordProg` realizing `pruneFrontier` on input `pairWord listW orig`. -/
def progPruneFrontier (nP kP pow2kP f : WordProg) : WordProg :=
  .iter (progListLen .fst) (.pair (.const [false]) .fst)
    (.comp (progPruneStep nP kP pow2kP f) (.pair iterAcc (.comp .snd iterOrig)))

/-- Exact semantics of `progPruneFrontier`. -/
theorem run_progPruneFrontier {nP kP pow2kP f : WordProg} {x : Word} {N k : Nat}
    (hn : nP.run x = unaryWord N) (hk : kP.run x = unaryWord k)
    (hp2 : pow2kP.run x = unaryWord (2 ^ k))
    {L : List CNFFormula} (hwf : ∀ φ ∈ L, φ.WellFormed = true) :
    let cmp : (Fin k → CNFFormula) → (Fin k → Bool) := fun fs j =>
      (f.run (pairWord (unaryWord N) (encodeList (List.ofFn (fun r => encodeCNF (fs r)))))).getD j.val false
    (progPruneFrontier nP kP pow2kP f).run (pairWord (encodeList (L.map encodeCNF)) x) =
      encodeFrontier (pruneFrontier k cmp L) := by
  intro cmp
  simp only [progPruneFrontier, run_iter, run_progListLen, run_pair, run_const, run_fst,
    fstWord_pairWord, decodeList_encodeList, List.length_map, unaryWord_length, pruneFrontier]
  have haux : ∀ (t : Nat) (st : FrontierState),
      (match st with | none => True | some M => ∀ φ ∈ M, φ.WellFormed = true) →
      iterState (.comp (progPruneStep nP kP pow2kP f) (.pair iterAcc (.comp .snd iterOrig)))
        (pairWord (encodeList (L.map encodeCNF)) x) (encodeFrontier st) t =
      encodeFrontier (pruneFrontierAux k cmp t st) := by
    intro t
    induction t with
    | zero => intro st _; rfl
    | succ t ih =>
        intro st hst
        have hstep_wf : ∀ st' : FrontierState,
            (match st' with | none => True | some M => ∀ φ ∈ M, φ.WellFormed = true) →
            (match pruneStep k cmp st' with | none => True | some M => ∀ φ ∈ M, φ.WellFormed = true) := by
          intro st' hst'
          cases st' with
          | none => trivial
          | some M =>
              simp only [pruneStep]
              by_cases hlen : 2 ^ k ≤ M.length
              · simp only [hlen, ↓reduceIte]
                by_cases hz : isAllFalse k (cmp (binaryDisj k (prefixFamily k M))) = true
                · simp [hz]
                · simp only [hz]
                  intro φ hφ; exact hst' φ (mem_eraseIdx_imp_mem hφ)
              · simp only [hlen, ↓reduceIte]; exact hst'
        -- Rewrite `pruneFrontierAux` to unfold from the outside (same as `t` steps then 1 step)
        have hcomm : ∀ (m : Nat) (s : FrontierState),
            pruneFrontierAux k cmp (m + 1) s = pruneStep k cmp (pruneFrontierAux k cmp m s) := by
          intro m
          induction m with
          | zero => intro s; rfl
          | succ m ihm =>
              intro s
              simp only [pruneFrontierAux]
              exact ihm (pruneStep k cmp s)
        have hwf_m : ∀ (m : Nat) (s : FrontierState),
            (match s with | none => True | some M => ∀ φ ∈ M, φ.WellFormed = true) →
            (match pruneFrontierAux k cmp m s with | none => True | some M => ∀ φ ∈ M, φ.WellFormed = true) := by
          intro m
          induction m with
          | zero => intro s hs; exact hs
          | succ m ihm => intro s hs; exact ihm (pruneStep k cmp s) (hstep_wf s hs)
        rw [iterState, ih st hst, hcomm t st]
        simp only [run_comp, run_pair, iterAcc, iterOrig, run_fst, run_snd, fstWord_pairWord,
          sndWord_pairWord]
        exact run_progPruneStep hn hk hp2 (pruneFrontierAux k cmp t st) (hwf_m t st hst)
  exact haux L.length (some L) hwf

private theorem progPruneFrontier_iter_inv (nP kP pow2kP f : WordProg) (z : Word) (s : Nat) :
    let res := iterState (.comp (progPruneStep nP kP pow2kP f)
      (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) s
    (fstWord res).length ≤ 1 ∧ (sndWord res).length ≤ (fstWord z).length ∧ isPairWord res = true := by
  induction s with
  | zero => simp [iterState]
  | succ s ih =>
      let prev := iterState (.comp (progPruneStep nP kP pow2kP f)
        (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) s
      rw [iterState]
      simp only [run_comp, run_pair, iterAcc, iterOrig, run_fst, run_snd, fstWord_pairWord,
        sndWord_pairWord]
      have hf1 := progPruneStep_fst_length_le nP kP pow2kP f prev (sndWord z)
      have hs1 := progPruneStep_snd_length_le nP kP pow2kP f prev (sndWord z)
      exact ⟨Nat.le_trans hf1 (Nat.max_le.mpr ⟨ih.1, Nat.le_refl 1⟩),
        Nat.le_trans hs1 ih.2.1, progPruneStep_isPairWord nP kP pow2kP f ih.2.2 _⟩

/-- `progPruneFrontier` preserves polynomial time. -/
theorem hasPolyTime_progPruneFrontier {nP kP pow2kP f : WordProg}
    (hn : HasPolyTime nP) (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP) (hf : HasPolyTime f) :
    HasPolyTime (progPruneFrontier nP kP pow2kP f) := by
  have hstep := hasPolyTime_comp (hasPolyTime_progPruneStep hn hk hp2 hf)
    (hasPolyTime_pair hasPolyTime_iterAcc (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterOrig))
  refine hasPolyTime_iter (hasPolyTime_progListLen hasPolyTime_fst)
    (hasPolyTime_pair (hasPolyTime_const [false]) hasPolyTime_fst) hstep
    ⟨(PolyBound.linear 1).add (PolyBound.const 4), fun z t _ => ?_⟩
  simp only [run_pair, run_const, run_fst]
  let res := iterState (.comp (progPruneStep nP kP pow2kP f)
    (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) t
  have hres := progPruneFrontier_iter_inv nP kP pow2kP f z t
  have heq : res = pairWord (fstWord res) (sndWord res) := eq_pairWord_of_isPairWord hres.2.2
  have hlen : res.length = 2 * (fstWord res).length + (sndWord res).length + 2 := by
    rw [← pairWord_length (fstWord res) (sndWord res), ← heq]
  have hfst := fstWord_length_le z
  have ha := (PolyBound.linear 1).eval_add_le (PolyBound.const 4) z.length
  simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at ha
  have h1 : (fstWord res).length ≤ 1 := hres.1
  have h2 : (sndWord res).length ≤ (fstWord z).length := hres.2.1
  change res.length ≤ _
  omega

/-- `WordProg` computing `unaryWord (ogiharaPadN a b x.length)` for fixed `a < b`. -/
def progOgiharaPadN (a b : Nat) : WordProg :=
  let δ := b - a
  let expC := (2 * b + δ - 1) / δ
  let expN := (4 * b + δ - 1) / δ
  let C := 2 ^ b * (64 * b) ^ expC
  progUnaryMul (.const (unaryWord C))
    (progUnaryPow expN (.append (.const (unaryWord 4)) (progUnaryLen .id)))

/-- Exact semantics of `progOgiharaPadN`. -/
@[simp] theorem run_progOgiharaPadN (a b : Nat) (x : Word) :
    (progOgiharaPadN a b).run x = unaryWord (ogiharaPadN a b x.length) := by
  simp only [progOgiharaPadN, ogiharaPadN]
  have h1 : (WordProg.append (.const (unaryWord 4)) (progUnaryLen .id)).run x =
      unaryWord (x.length + 4) := by
    simp [Nat.add_comm]
  exact run_progUnaryMul_unary (run_const _ x) (run_progUnaryPow_unary h1 _)

/-- `progOgiharaPadN` runs in polynomial time for all fixed `a, b`. -/
theorem hasPolyTime_progOgiharaPadN (a b : Nat) : HasPolyTime (progOgiharaPadN a b) :=
  hasPolyTime_progUnaryMul (hasPolyTime_const _)
    (hasPolyTime_progUnaryPow
      (hasPolyTime_append (hasPolyTime_const _) (hasPolyTime_progUnaryLen hasPolyTime_id)) _)

/-- Full concrete clocked `WordProg` realizing Ogihara's (1995) polynomial-time `SAT` decider
from any `InPMc (fun N => a * Nat.log 2 N / b)` comparator `f : WordProg`. -/
def progOgiharaSatDecider (a b : Nat) (f : WordProg) : WordProg :=
  let nP := progOgiharaPadN a b
  let kP := progDivConst b (progUnaryMul (.const (unaryWord a)) (progNatLog2 nP))
  let p2P := progPow2Capped nP kP
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true]) (progUnaryLen .id))
  let stepRaw : WordProg :=
    let halted := WordProg.comp .fst iterAcc
    let listW := WordProg.comp .snd iterAcc
    let expList := progExpandFrontier (progUnaryToBin iterIdx) listW
    let pruned := .comp (progPruneFrontier nP kP p2P f) (.pair expList iterOrig)
    .cond halted iterAcc pruned
  let capO := WordProg.comp capP iterOrig
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) capO) stepRaw (.const (pairWord [false] []))
  let initSt : WordProg := .pair (.const [false]) (.pair .id (.const []))
  let finalSt : WordProg := .iter .fst initSt stepGuarded
  let evalBase : WordProg := progAnyList (.comp .snd finalSt) (.comp .isEmpty (.comp .snd .fst))
  .cond progIsValidCNF
    (.cond (.comp .fst finalSt) (.const [true]) evalBase)
    (.const [false])

/-- `progOgiharaSatDecider a b f` runs in polynomial time for any `0 < b` and poly-time `f`. -/
theorem hasPolyTime_progOgiharaSatDecider {a b : Nat} (hb : 0 < b) {f : WordProg}
    (hf : HasPolyTime f) : HasPolyTime (progOgiharaSatDecider a b f) := by
  let nP := progOgiharaPadN a b
  let kP := progDivConst b (progUnaryMul (.const (unaryWord a)) (progNatLog2 nP))
  let p2P := progPow2Capped nP kP
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true]) (progUnaryLen .id))
  have hn : HasPolyTime nP := hasPolyTime_progOgiharaPadN a b
  have hk : HasPolyTime kP :=
    hasPolyTime_progDivConst hb (hasPolyTime_progUnaryMul (hasPolyTime_const _)
      (hasPolyTime_progNatLog2 hn))
  have hp2 : HasPolyTime p2P := hasPolyTime_progPow2Capped hn hk
  have hcap : HasPolyTime capP :=
    hasPolyTime_progUnaryMul (hasPolyTime_append hn hn)
      (hasPolyTime_append (hasPolyTime_const _) (hasPolyTime_progUnaryLen hasPolyTime_id))
  have hpf := hasPolyTime_progPruneFrontier hn hk hp2 hf
  have hexp := hasPolyTime_progExpandFrontier (hasPolyTime_progUnaryToBin hasPolyTime_iterIdx)
    (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  let stepRaw : WordProg :=
    .cond (.comp .fst iterAcc) iterAcc
      (.comp (progPruneFrontier nP kP p2P f)
        (.pair (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)) iterOrig))
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
      (.const (pairWord [false] []))
  have hraw : HasPolyTime stepRaw :=
    hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc)
      hasPolyTime_iterAcc (hasPolyTime_comp hpf (hasPolyTime_pair hexp hasPolyTime_iterOrig))
  have hguard : HasPolyTime stepGuarded :=
    hasPolyTime_cond (hasPolyTime_progUnaryLe (hasPolyTime_comp hasPolyTime_snd hraw)
      (hasPolyTime_comp hcap hasPolyTime_iterOrig)) hraw (hasPolyTime_const (pairWord [false] []))
  have hinit : HasPolyTime (.pair (.const [false]) (.pair .id (.const []))) :=
    hasPolyTime_pair (hasPolyTime_const [false]) (hasPolyTime_pair hasPolyTime_id (hasPolyTime_const []))
  rcases hcap.output_poly with ⟨Ocap, hOcap⟩
  have hfinal : HasPolyTime (.iter .fst (.pair (.const [false]) (.pair .id (.const []))) stepGuarded) := by
    have hinv : ∀ (x : Word) (t : Nat),
        let res := iterState stepGuarded x (pairWord [false] (pairWord x [])) t
        (fstWord res).length ≤ 1 ∧ (sndWord res).length ≤ max (2 * x.length + 2) (capP.run x).length ∧
          isPairWord res = true := by
      intro x t
      induction t with
      | zero => simp [iterState, pairWord_length]
      | succ t ih =>
          rw [iterState]
          generalize iterState stepGuarded x (pairWord [false] (pairWord x [])) t = prev at ih ⊢
          simp only [stepGuarded, run_cond, run_progUnaryLe, run_comp, run_snd, run_const,
            iterOrig, sndWord_pairWord, List.headD_cons]
          by_cases hle : (sndWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x)))).length ≤
              (capP.run x).length
          · simp only [decide_eq_true hle, ↓reduceIte]
            have hraw_inv :
                (fstWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x)))).length ≤ 1 ∧
                isPairWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x))) = true := by
              simp only [stepRaw, run_cond, run_comp, run_fst, run_snd, iterAcc, iterOrig,
                fstWord_pairWord, sndWord_pairWord]
              split
              · exact ⟨ih.1, ih.2.2⟩
              · simp only [progPruneFrontier, run_iter, run_pair, run_const, run_fst]
                exact ⟨(progPruneFrontier_iter_inv nP kP p2P f _ _).1,
                  (progPruneFrontier_iter_inv nP kP p2P f _ _).2.2⟩
            exact ⟨hraw_inv.1, Nat.le_trans hle (Nat.le_max_right _ _), hraw_inv.2⟩
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
              sndWord_pairWord, isPairWord_pairWord, List.length_singleton, List.length_nil]
            exact ⟨Nat.le_refl 1, Nat.zero_le _, trivial⟩
    refine hasPolyTime_iter hasPolyTime_fst hinit hguard
      ⟨((PolyBound.linear 2).add Ocap).add (PolyBound.const 6), fun x t _ => ?_⟩
    simp only [run_pair, run_const, run_id]
    let res := iterState stepGuarded x (pairWord [false] (pairWord x [])) t
    have hr := hinv x t
    have heq : res = pairWord (fstWord res) (sndWord res) := eq_pairWord_of_isPairWord hr.2.2
    have hlen : res.length = 2 * (fstWord res).length + (sndWord res).length + 2 := by
      rw [← pairWord_length (fstWord res) (sndWord res), ← heq]
    have h1 := hOcap x
    have ha := (PolyBound.linear 2).eval_add_le Ocap x.length
    have hb2 := ((PolyBound.linear 2).add Ocap).eval_add_le (PolyBound.const 6) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha hb2
    have hr1 : (fstWord res).length ≤ 1 := hr.1
    have hr2 : (sndWord res).length ≤ max (2 * x.length + 2) (capP.run x).length := hr.2.1
    change res.length ≤ _
    omega
  exact hasPolyTime_cond hasPolyTime_progIsValidCNF
    (hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hfinal) (hasPolyTime_const [true])
      (hasPolyTime_progAnyList (hasPolyTime_comp hasPolyTime_snd hfinal)
        (hasPolyTime_comp hasPolyTime_isEmpty (hasPolyTime_comp hasPolyTime_snd hasPolyTime_fst))))
    (hasPolyTime_const [false])

/-- **Ogihara (1995) Concrete Clocked Polynomial-Time `SAT` Collapse (`ogihara95_sat_inP_of_pmc_clog`):**
For EVERY pair of positive naturals `0 < a < b` (`c = a / b < 1`): if `satLang` is
polynomial-time `(c log n)`-membership comparable, then `satLang ∈ InP` via
`progOgiharaSatDecider a b f`. -/
theorem ogihara95_sat_inP_of_pmc_clog {a b : Nat} (ha : 0 < a) (hab : a < b)
    (hpmc : InPMc (fun N => a * Nat.log 2 N / b) satLang) :
    InP satLang := by
  rcases hpmc with ⟨f, hf, hfSpec⟩
  have hb : 0 < b := by omega
  refine ⟨progOgiharaSatDecider a b f, hasPolyTime_progOgiharaSatDecider hb hf, fun x => ?_⟩
  by_cases hvalid : (progIsValidCNF.run x).headD false = true
  · have hsome := (run_progIsValidCNF_iff x).mp hvalid
    cases hdec : decodeCNF x with
    | none => simp [hdec] at hsome
    | some φ =>
        obtain ⟨hwf, henc⟩ := encodeCNF_of_decodeCNF hdec
        let N := ogiharaPadN a b x.length
        let k := a * Nat.log 2 N / b
        obtain ⟨hk1, h2k_le_N, hbudget⟩ := ogihara95_padding_poly_bound ha hab x.length
        let cmp : (Fin k → CNFFormula) → (Fin k → Bool) := fun fs j =>
          (f.run (pairWord (unaryWord N)
            (encodeList (List.ofFn (fun r => encodeCNF (fs r)))))).getD j.val false
        have hcmp_valid : ValidComparator k
            (fun ψ => ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ (encodeCNF φ).length) cmp := by
          intro F hF
          have hlen_disj : ∀ j : Fin k, (encodeCNF (binaryDisj k F j)).length ≤ N := by
            intro j
            have h1 := encodeCNF_binaryDisj_length_le (k := k) (n := x.length)
              (fun i => ⟨(hF i).1, henc ▸ (hF i).2⟩) j
            exact Nat.le_trans h1 hbudget
          have htuple := InPMc.applyTuple hfSpec N
            (fun j : Fin k => encodeCNF (binaryDisj k F j)) hlen_disj
          have hex : ∃ j : Fin k, satLang (encodeCNF (binaryDisj k F j)) ≠ cmp (binaryDisj k F) j := by
            by_contra hall
            apply htuple
            funext j
            by_contra hne
            exact hall ⟨j, hne⟩
          rcases hex with ⟨j, hj⟩
          refine ⟨j, fun hiff => hj ?_⟩
          have hwj := binaryDisj_wellFormed (fun i => (hF i).1) j
          have hsat_iff := satLang_encodeCNF_iff hwj
          cases hsl : satLang (encodeCNF (binaryDisj k F j)) <;> cases hbj : cmp (binaryDisj k F) j
          · rfl
          · rw [hbj] at hiff
            have hs := hiff.mpr rfl
            have ht := hsat_iff.mpr hs
            rw [hsl] at ht; cases ht
          · rw [hbj] at hiff
            have hs := hsat_iff.mp hsl
            have ht := hiff.mp hs
            cases ht
          · rfl
        let nP := progOgiharaPadN a b
        let kP := progDivConst b (progUnaryMul (.const (unaryWord a)) (progNatLog2 nP))
        let p2P := progPow2Capped nP kP
        let capP := progUnaryMul (.append nP nP) (.append (.const [true, true]) (progUnaryLen .id))
        have hn_run : nP.run x = unaryWord N := run_progOgiharaPadN a b x
        have hk_run : kP.run x = unaryWord k := by
          dsimp only [kP]
          rw [run_progDivConst hb,
            run_progUnaryMul_unary (run_const _ x)
              (by rw [run_progNatLog2, hn_run, unaryWord_length]),
            unaryWord_length]
        have hp2_run : p2P.run x = unaryWord (2 ^ k) := by
          dsimp only [p2P]
          rw [run_progPow2Capped, hk_run, hn_run, unaryWord_length, unaryWord_length,
            Nat.min_eq_left h2k_le_N]
        have hcap_run : capP.run x = unaryWord (2 * N * (x.length + 2)) := by
          simp only [capP]
          have h1 : (WordProg.append nP nP).run x = unaryWord (2 * N) := by
            simp [hn_run]; congr 1; omega
          have h2 : (WordProg.append (.const [true, true]) (progUnaryLen .id)).run x =
              unaryWord (x.length + 2) := by
            simp only [run_append, run_const, run_progUnaryLen, run_id]
            have : [true, true] = unaryWord 2 := rfl
            rw [this, unaryWord_add, Nat.add_comm]
          exact run_progUnaryMul_unary h1 h2
        let stepRaw : WordProg :=
          .cond (.comp .fst iterAcc) iterAcc
            (.comp (progPruneFrontier nP kP p2P f)
              (.pair (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)) iterOrig))
        let stepGuarded : WordProg :=
          .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
            (.const (pairWord [false] []))
        have hloop_eq : ∀ r : Nat,
            iterState stepGuarded x (pairWord [false] (pairWord x [])) r =
              encodeFrontier (ogiharaLoop k cmp r (some [φ])) := by
          intro r
          induction r with
          | zero => simp [iterState, ogiharaLoop, encodeFrontier, henc]
          | succ r ih =>
              rw [iterState, ih]
              have hinv_r := ogiharaLoop_invariant hwf hcmp_valid r
              simp only [ogiharaLoop]
              cases hprev : ogiharaLoop k cmp r (some [φ]) with
              | none =>
                  simp only [stepGuarded, stepRaw, encodeFrontier, run_cond, run_progUnaryLe,
                    run_comp, run_fst, run_snd, iterAcc, iterOrig, fstWord_pairWord,
                    sndWord_pairWord, List.headD_cons, ↓reduceIte, List.length_nil, Nat.zero_le,
                    decide_true]
              | some L =>
                  rw [hprev] at hinv_r
                  rcases hinv_r with ⟨hL_inv, _⟩
                  have hexp_wf : ∀ ψ ∈ expandFrontier r L,
                      ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ x.length := by
                    intro ψ hψ
                    simp only [expandFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                      or_false] at hψ
                    rcases hψ with ⟨χ, hχ, rfl | rfl⟩
                    · exact ⟨substVar_wellFormed (hL_inv χ hχ).1 r false,
                        Nat.le_trans (substVar_encodeCNF_length_le r false χ)
                          (henc ▸ (hL_inv χ hχ).2.2.1)⟩
                    · exact ⟨substVar_wellFormed (hL_inv χ hχ).1 r true,
                        Nat.le_trans (substVar_encodeCNF_length_le r true χ)
                          (henc ▸ (hL_inv χ hχ).2.2.1)⟩
                  have hraw_eq :
                      stepRaw.run (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x)) =
                        encodeFrontier (pruneFrontier k cmp (expandFrontier r L)) := by
                    have hcond_fl :
                        ((WordProg.comp .fst iterAcc).run
                          (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x))).headD false = false := by
                      simp [iterAcc, encodeFrontier]
                    have hexp_eq :
                        (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)).run
                          (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x)) =
                        encodeList ((expandFrontier r L).map encodeCNF) :=
                      run_progExpandFrontier (by simp [iterIdx]) (by simp [iterAcc, encodeFrontier])
                    dsimp only [stepRaw]
                    rw [run_cond, hcond_fl]
                    simp only [Bool.false_eq_true, ↓reduceIte, run_comp, run_pair, hexp_eq]
                    have horig_eq : iterOrig.run
                        (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x)) = x := by
                      simp [iterOrig]
                    rw [horig_eq]
                    exact run_progPruneFrontier (f := f) hn_run hk_run hp2_run
                      (fun ψ hψ => (hexp_wf ψ hψ).1)
                  have hpr_spec := pruneFrontier_spec hcmp_valid
                    (fun ψ hψ => ⟨(hexp_wf ψ hψ).1, henc.symm ▸ (hexp_wf ψ hψ).2⟩)
                  have hcap_ok :
                      (sndWord (encodeFrontier (pruneFrontier k cmp (expandFrontier r L)))).length ≤
                        (capP.run x).length := by
                    rw [hcap_run, unaryWord_length]
                    cases hpr : pruneFrontier k cmp (expandFrontier r L) with
                    | none => simp [encodeFrontier]
                    | some L' =>
                        rw [hpr] at hpr_spec
                        rcases hpr_spec with ⟨hL'_lt, hL'_sub, _⟩
                        simp only [encodeFrontier, sndWord_pairWord]
                        have henc_le : (encodeList (L'.map encodeCNF)).length ≤
                            L'.length * (2 * x.length + 2) := by
                          have h := encodeList_length_le (ws := L'.map encodeCNF) (M := x.length)
                            (fun w hw => by
                              rw [List.mem_map] at hw
                              rcases hw with ⟨ψ, hψ, rfl⟩
                              exact (hexp_wf ψ (hL'_sub ψ hψ)).2)
                          rwa [List.length_map] at h
                        have hL'_le_N : L'.length ≤ N := Nat.le_trans (Nat.le_of_lt hL'_lt) h2k_le_N
                        have hmul := Nat.mul_le_mul hL'_le_N (show 2 * x.length + 2 ≤ 2 * (x.length + 2) by omega)
                        have hcomm : N * (2 * (x.length + 2)) = 2 * N * (x.length + 2) := by
                          rw [Nat.mul_left_comm N 2, ← Nat.mul_assoc]
                        omega
                  simp only [stepGuarded, run_cond, run_progUnaryLe, run_comp, run_snd, iterOrig,
                    sndWord_pairWord, hraw_eq, decide_eq_true hcap_ok,
                    List.headD_cons, ↓reduceIte]
        have hnv_x : (fstWord x).length = φ.numVars := by
          rw [← henc, encodeCNF, fstWord_pairWord, unaryWord_length]
        have hfin_eq :
            iterState stepGuarded x (pairWord [false] (pairWord x [])) (fstWord x).length =
              encodeFrontier (ogiharaLoop k cmp φ.numVars (some [φ])) := by
          rw [hnv_x]; exact hloop_eq φ.numVars
        have hdec_eq :
            ((progOgiharaSatDecider a b f).run x).headD false =
              ogihara95_sat_decider k cmp φ := by
          simp only [progOgiharaSatDecider, run_cond, hvalid, ↓reduceIte, run_comp, run_fst,
            run_snd, run_iter, run_pair, run_const, run_id, run_progAnyList, run_isEmpty,
            fstWord_pairWord, List.headD_cons]
          let finW := iterState stepGuarded x (pairWord [false] (pairWord x [])) (fstWord x).length
          change (if (fstWord finW).headD false = true then [true]
              else [(decodeList (sndWord finW)).any (fun e => (sndWord e).isEmpty)]).headD false =
            ogihara95_sat_decider k cmp φ
          have hfinW : finW = encodeFrontier (ogiharaLoop k cmp φ.numVars (some [φ])) := hfin_eq
          rw [hfinW]
          simp only [ogihara95_sat_decider]
          cases hloop : ogiharaLoop k cmp φ.numVars (some [φ]) with
          | none => simp [encodeFrontier]
          | some L =>
              simp only [encodeFrontier, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                Bool.false_eq_true, ↓reduceIte, decodeList_encodeList, List.any_map]
              congr 1
              funext ψ
              simp only [Function.comp_def, encodeCNF, sndWord_pairWord]
              cases hcs : ψ.clauses with
              | nil => simp
              | cons c cs => simp [pairWord]
        rw [hdec_eq]
        have hcorr := ogihara95_sat_decider_correct hwf hcmp_valid
        have hsat_iff := satLang_encodeCNF_iff hwf
        rw [henc] at hsat_iff
        exact Bool.eq_iff_iff.mpr (hcorr.trans hsat_iff.symm)
  · have hnone : decodeCNF x = none := by
      cases hdec : decodeCNF x with
      | none => rfl
      | some φ =>
          have h1 := (run_progIsValidCNF_iff x).mpr (by simp [hdec])
          exact absurd h1 hvalid
    have hfl : (progIsValidCNF.run x).headD false = false := Bool.eq_false_iff.mpr hvalid
    simp only [progOgiharaSatDecider, run_cond, hfl, Bool.false_eq_true, ↓reduceIte, run_const,
      List.headD_cons, satLang, hnone]

end PNP.Ogihara95FrontierPruningCore
