/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FMP82RestrictionAndEliminationCore

/-!
# Flagship Fischer–Meyer–Paterson (1982) Symmetric Formula Lower Bounds and Separations

This module packages the unconditional `Ω(n log n)` full-basis `B_2` formula lower bounds
of Fischer–Meyer–Paterson (1982), establishes the exact linear vs. `Ω(n log n)` full-basis
`B_2` dichotomy for symmetric Boolean functions, constructs an explicit linear-size `O(n)`
`B_2` DAG circuit computing `MAJ_n` (strictly separating `B_2` circuits from `B_2` formulas
on `MAJ_n`), and provides exact concrete small-`n` formula-size witnesses:

1. **Flagship Unconditional `B_2` Formula Lower Bounds (`Section 1`):**
   - `fmp82_majority_b2_formula_lb` and `fmp82_majority_b2_superlinear`:
     `12 * L_{B2}(MAJ_n) ≥ n * Nat.log2 n`, hence `L_{B2}^*(MAJ_n) = ω(n)`.
   - `fmp82_mod_m_b2_formula_lb` and `fmp82_mod_m_b2_superlinear`:
     `12 * L_{B2}(MOD_m^n) ≥ n * Nat.log2 (n / (m - 1))` for every `m ≥ 3`.
   - `fmp82_symmetric_dichotomy`: exact classification of symmetric spectra into
     globally period-2 (`≤ n` leaves), boundary-only deviation (`≤ 3n` leaves), and
     interior non-period-2 witness at centrality `r` (`12 * L ≥ (2r) * log₂(2r)`).
2. **Sharp Separations (`Section 2`):**
   - `fmp82_parity_vs_maj_b2_separation` and `fmp82_parity_vs_mod3_b2_separation`:
     `PARITY_n = MOD_2^n` has exact `B_2`-formula length `n`, whereas `MAJ_n` and `MOD_3^n`
     require `Ω(n log n)` leaves.
3. **Explicit `O(n)` `B_2` DAG Circuit for `MAJ_n` (`Section 3`):**
   - Defines `B2DAGCircuit n` (DAG of full-basis binary gates with wire sharing),
     builds a power-of-two divide-and-conquer binary popcount tree `popcountPow2` with
     exact gate count `G(k) + 5k + 10 = 10 * 2^k`, appends a linear-size threshold
     comparator to obtain `majB2Circuit n` of size `≤ 25 * n + 10`, and proves
     `fmp82_b2_circuit_vs_formula_maj_separation` (strict `O(n)` `B_2`-circuit vs.
     `Ω(n log n)` `B_2`-formula separation on `MAJ_n`).
4. **Exact Small-`n` Witnesses (`Section 4`):**
   - `maj3_exact_b2_formula_size`: `L_{B2}^*(MAJ_3) = 5` (exact upper and lower bound).
   - `mod3_3_exact_b2_formula_size`: `L_{B2}^*(MOD_3^3) = 4` (exact upper and lower bound).
   - `parity4_exact_b2_formula_size`: `L_{B2}^*(PARITY_4) = 4`.

## References

- M. J. Fischer, A. R. Meyer, and M. S. Paterson, *$\Omega(n \log n)$ Lower Bounds on
  Length of Boolean Formulas*, SIAM J. Comput. 11(3):416–427 (1982),
  `doi:10.1137/0211033` (preliminary version: 7th ACM STOC '75, pp. 37–44,
  `doi:10.1145/800116.803751`).
-/

namespace PNP.FMP82SymmetricFormulaLBTheorem

open PNP.FMP82FullBasisFormulaCore
open PNP.FMP82RestrictionAndEliminationCore

/-! ## Section 1: Flagship Unconditional Lower Bounds & Exact Symmetric Dichotomy -/

/-- **Flagship Majority Lower Bound (Fischer–Meyer–Paterson 1982):**
For every `n : Nat`, every full-basis `B_2` formula computing `MAJ_n` satisfies
`n * Nat.log2 n ≤ 12 * φ.leafSize`. -/
theorem fmp82_majority_b2_formula_lb (n : Nat) (φ : B2Form n) (hφ : φ.eval = majFn n) :
    n * Nat.log2 n ≤ 12 * φ.leafSize :=
  fmp82_maj_b2_formula_nlogn_lb φ hφ

/-- Monotonicity of `Nat.log2`: `a ≤ b → Nat.log2 a ≤ Nat.log2 b`. -/
theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hle : Nat.log2 a ≤ Nat.log2 b
    · exact hle
    · exfalso
      have hgt : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
      have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (n := 2) (by decide) hgt
      omega

/-- `Nat.log2 (2 ^ k) = k` for every `k : Nat`. -/
theorem nat_log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have hpos : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have h1 : 2 ^ Nat.log2 (2 ^ k) ≤ 2 ^ k := Nat.log2_self_le hpos
  have h2 : 2 ^ k < 2 ^ (Nat.log2 (2 ^ k) + 1) := Nat.lt_log2_self
  have hle : Nat.log2 (2 ^ k) ≤ k := by
    by_cases h : Nat.log2 (2 ^ k) ≤ k
    · exact h
    · exfalso
      have hge : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 (2 ^ k) :=
        Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega
  have hge : k ≤ Nat.log2 (2 ^ k) := by
    by_cases h : k ≤ Nat.log2 (2 ^ k)
    · exact h
    · exfalso
      have hle2 : 2 ^ (Nat.log2 (2 ^ k) + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      omega
  omega

/-- Superlinear corollary for `MAJ_n`: for every linear factor `C : Nat`, there exists `N`
such that for all `n ≥ N`, every `B_2` formula computing `MAJ_n` has `leafSize > C * n`. -/
theorem fmp82_majority_b2_superlinear (C : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ φ : B2Form n, φ.eval = majFn n → C * n < φ.leafSize := by
  refine ⟨2 ^ (12 * C + 13), fun n hn φ hφ => ?_⟩
  have hlb := fmp82_majority_b2_formula_lb n φ hφ
  have hlog : 12 * C + 13 ≤ Nat.log2 n := by
    rw [← nat_log2_two_pow (12 * C + 13)]
    exact nat_log2_mono hn
  have hpos : 0 < n := by
    have : 1 ≤ 2 ^ (12 * C + 13) := Nat.pow_pos (by decide)
    omega
  have hmul : n * (12 * C + 13) ≤ n * Nat.log2 n := Nat.mul_le_mul_left n hlog
  have h12 : 12 * (C * n) + 13 * n ≤ 12 * φ.leafSize := by
    have heq : n * (12 * C + 13) = 12 * (C * n) + 13 * n := by
      rw [Nat.mul_add, Nat.mul_comm n (12 * C), Nat.mul_assoc, Nat.mul_comm n 13]
    omega
  omega

/-- **Flagship `MOD_m^n` Lower Bound (Fischer–Meyer–Paterson 1982):**
For every modulus `m ≥ 3` and every `n : Nat`, every full-basis `B_2` formula computing
`MOD_m^n` satisfies `n * Nat.log2 (n / (m - 1)) ≤ 12 * φ.leafSize`. -/
theorem fmp82_mod_m_b2_formula_lb {m : Nat} (hm : 3 ≤ m) (n : Nat) (φ : B2Form n)
    (hφ : φ.eval = modFn n m) : n * Nat.log2 (n / (m - 1)) ≤ 12 * φ.leafSize :=
  fmp82_mod_m_b2_formula_nlogn_lb hm φ hφ

/-- Superlinear corollary for `MOD_m^n` (`m ≥ 3`): for every `C`, eventually every `B_2`
formula computing `MOD_m^n` has `leafSize > C * n`. -/
theorem fmp82_mod_m_b2_superlinear {m : Nat} (hm : 3 ≤ m) (C : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ φ : B2Form n, φ.eval = modFn n m → C * n < φ.leafSize := by
  refine ⟨(m - 1) * 2 ^ (12 * C + 13), fun n hn φ hφ => ?_⟩
  have hlb := fmp82_mod_m_b2_formula_lb hm n φ hφ
  have hdivGe : 2 ^ (12 * C + 13) ≤ n / (m - 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn)
  have hlog : 12 * C + 13 ≤ Nat.log2 (n / (m - 1)) := by
    rw [← nat_log2_two_pow (12 * C + 13)]
    exact nat_log2_mono hdivGe
  have hpos : 0 < n := by
    have h1 : 1 ≤ m - 1 := by omega
    have h2 : 1 ≤ 2 ^ (12 * C + 13) := Nat.pow_pos (by decide)
    have h3 : 1 * 1 ≤ (m - 1) * 2 ^ (12 * C + 13) := Nat.mul_le_mul h1 h2
    omega
  have hmul : n * (12 * C + 13) ≤ n * Nat.log2 (n / (m - 1)) := Nat.mul_le_mul_left n hlog
  have heq : n * (12 * C + 13) = 12 * (C * n) + 13 * n := by
    rw [Nat.mul_add, Nat.mul_comm n (12 * C), Nat.mul_assoc, Nat.mul_comm n 13]
  omega

/-- Every globally period-2 symmetric function (`0`, `1`, `PARITY`, `¬PARITY`) has a `B_2`
formula of leaf size at most `n`. -/
theorem period2_sym_b2_size_le_n {n : Nat} (σ : Fin (n + 1) → Bool) (hper : IsPeriod2 σ) :
    HasB2FormulaSizeLe (evalSym σ) n := by
  cases n with
  | zero =>
    refine ⟨.const (σ ⟨0, by omega⟩), ?_, Nat.zero_le 0⟩
    funext x
    have hw : hammingWeight x = 0 := Nat.le_zero.mp (hammingWeight_le x)
    simp [B2Form.eval, evalSym, hw]
  | succ m =>
    have hstep : ∀ k (hk : k ≤ m + 1),
        σ ⟨k, by omega⟩ = if k % 2 = 0 then σ ⟨0, by omega⟩ else σ ⟨1, by omega⟩ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k with
        | 0 => simp
        | 1 => simp
        | k + 2 =>
          rw [← hper k hk, ih k (by omega) (by omega)]
          have hmod : (k + 2) % 2 = k % 2 := by omega
          simp [hmod]
    by_cases h01 : σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩
    · refine ⟨.const (σ ⟨0, by omega⟩), ?_, Nat.zero_le _⟩
      funext x
      simp only [B2Form.eval, evalSym, hstep (hammingWeight x) (hammingWeight_le x)]
      by_cases hmod : hammingWeight x % 2 = 0
      · simp [hmod]
      · simp only [hmod, ↓reduceIte]; exact h01
    · cases h0 : σ ⟨0, by omega⟩
      · have h1 : σ ⟨1, by omega⟩ = true := by cases h : σ ⟨1, by omega⟩ <;> simp_all
        refine ⟨parityB2Form (m + 1), ?_, Nat.le_of_eq (leafSize_parityB2Form (m + 1))⟩
        funext x
        rw [eval_parityB2Form, parityFn, evalSym, evalSym, paritySpectrum,
          hstep (hammingWeight x) (hammingWeight_le x), h0, h1]
        have hrem : hammingWeight x % 2 = 0 ∨ hammingWeight x % 2 = 1 := by omega
        rcases hrem with he | ho
        · simp [he]
        · simp [ho]
      · have h1 : σ ⟨1, by omega⟩ = false := by cases h : σ ⟨1, by omega⟩ <;> simp_all
        refine ⟨(parityB2Form (m + 1)).neg, ?_, by simp [leafSize_parityB2Form]⟩
        funext x
        rw [B2Form.eval_neg, eval_parityB2Form, parityFn, evalSym, evalSym, paritySpectrum,
          hstep (hammingWeight x) (hammingWeight_le x), h0, h1]
        have hrem : hammingWeight x % 2 = 0 ∨ hammingWeight x % 2 = 1 := by omega
        rcases hrem with he | ho
        · simp [he]
        · simp [ho]

/-- Interior period-2 predicate: `σ(w) = σ(w + 2)` for all `1 ≤ w` with `w + 2 ≤ n - 1`. -/
def IsInteriorPeriod2 {n : Nat} (σ : Fin (n + 1) → Bool) : Prop :=
  ∀ (w : Nat) (hw1 : 1 ≤ w) (hw2 : w + 2 ≤ n - 1),
    σ ⟨w, by omega⟩ = σ ⟨w + 2, by omega⟩

/-- Every symmetric function whose spectrum is period-2 on the interior `{1, ..., n - 1}`
(allowing arbitrary deviations at `w = 0` and `w = n`, covering `AND_n`, `OR_n`,
`OR_n ⊕ PARITY_n`, etc.) has a linear-size `B_2` formula of leaf size at most `3 * n`. -/
theorem interior_period2_sym_b2_size_le_3n {n : Nat} (σ : Fin (n + 1) → Bool)
    (hint : IsInteriorPeriod2 σ) : HasB2FormulaSizeLe (evalSym σ) (3 * n) := by
  by_cases hn3 : n ≤ 2
  · -- For `n ≤ 2`, compute directly via `OR`, `AND`, `PARITY`, constants!
    cases n with
    | zero =>
      refine ⟨.const (σ ⟨0, by omega⟩), ?_, Nat.zero_le 0⟩
      funext x
      have hw : hammingWeight x = 0 := Nat.le_zero.mp (hammingWeight_le x)
      simp [B2Form.eval, evalSym, hw]
    | succ m =>
      cases m with
      | zero =>
        -- `n = 1`: `σ` is automatically period-2 (vacuously)
        have hper : IsPeriod2 σ := fun w hw => by omega
        rcases period2_sym_b2_size_le_n σ hper with ⟨φ, hev, hsz⟩
        exact ⟨φ, hev, by omega⟩
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        -- `n = 2`: `σ(0), σ(1), σ(2)`: `base = σ(1)` XORed with `NOR_2` (if `σ(0) ≠ σ(1)`)
        -- and `AND_2` (if `σ(2) ≠ σ(1)`), size `≤ 2 + 2 = 4 ≤ 6 = 3 * 2`!
        let base : B2Form 2 := .const (σ ⟨1, by omega⟩)
        let fix0 : B2Form 2 :=
          if σ ⟨0, by omega⟩ == σ ⟨1, by omega⟩ then .const false else (orB2Form 2).neg
        let fix2 : B2Form 2 :=
          if σ ⟨2, by omega⟩ == σ ⟨1, by omega⟩ then .const false else andB2Form 2
        let φ : B2Form 2 := .gate xor base (.gate xor fix0 fix2)
        refine ⟨φ, ?_, ?_⟩
        · funext x
          have hwLe : hammingWeight x ≤ 2 := hammingWeight_le x
          simp only [φ, base, fix0, fix2, B2Form.eval, evalSym]
          have hor : (orB2Form 2).eval x = decide (1 ≤ hammingWeight x) := by
            rw [eval_orB2Form]; rfl
          have hand : (andB2Form 2).eval x = decide (2 ≤ hammingWeight x) := by
            rw [eval_andB2Form]; rfl
          have hcases : hammingWeight x = 0 ∨ hammingWeight x = 1 ∨ hammingWeight x = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le hwLe⟩ : Fin 3) = ⟨0, by omega⟩ :=
              Fin.ext h0
            rw [hfin]
            cases hσ0 : σ ⟨0, by omega⟩ <;> cases hσ1 : σ ⟨1, by omega⟩ <;>
              cases hσ2 : σ ⟨2, by omega⟩ <;> simp [B2Form.eval, B2Form.eval_neg, hor, hand, h0]
          · have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le hwLe⟩ : Fin 3) = ⟨1, by omega⟩ :=
              Fin.ext h1
            rw [hfin]
            cases hσ0 : σ ⟨0, by omega⟩ <;> cases hσ1 : σ ⟨1, by omega⟩ <;>
              cases hσ2 : σ ⟨2, by omega⟩ <;> simp [B2Form.eval, B2Form.eval_neg, hor, hand, h1]
          · have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le hwLe⟩ : Fin 3) = ⟨2, by omega⟩ :=
              Fin.ext h2
            rw [hfin]
            cases hσ0 : σ ⟨0, by omega⟩ <;> cases hσ1 : σ ⟨1, by omega⟩ <;>
              cases hσ2 : σ ⟨2, by omega⟩ <;> simp [B2Form.eval, B2Form.eval_neg, hor, hand, h2]
        · simp only [φ, base, fix0, fix2, B2Form.leafSize]
          split <;> split <;> simp [B2Form.leafSize, leafSize_orB2Form, leafSize_andB2Form]
  · -- `n ≥ 3`: extend `(σ 1, σ 2)` periodically across all `{0, ..., n}` -> `σBase` (`IsPeriod2`),
    -- then correct `w = 0` via `NOR_n = (orB2Form n).neg` and `w = n` via `andB2Form n`!
    have hnGe3 : 3 ≤ n := by omega
    let σBase : Fin (n + 1) → Bool := fun w =>
      if w.val % 2 = 1 then σ ⟨1, by omega⟩ else σ ⟨2, by omega⟩
    have hBasePer : IsPeriod2 σBase := by
      intro w hw
      simp only [σBase]
      have hmod : (w + 2) % 2 = w % 2 := by omega
      simp [hmod]
    have hAgreeInt : ∀ (w : Nat) (hw1 : 1 ≤ w) (hw2 : w ≤ n - 1),
        σ ⟨w, by omega⟩ = σBase ⟨w, by omega⟩ := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih =>
        intro hw1 hw2
        match w with
        | 0 => omega
        | 1 => simp [σBase]
        | 2 => simp [σBase]
        | k + 3 =>
          have hprev := hint (k + 1) (by omega) (by omega)
          have hih := ih (k + 1) (by omega) (by omega) (by omega)
          rw [← hprev, hih]
          simp only [σBase]
          have hmod : (k + 3) % 2 = (k + 1) % 2 := by omega
          simp [hmod]
    rcases period2_sym_b2_size_le_n σBase hBasePer with ⟨φBase, hBaseEval, hBaseSize⟩
    let fix0 : B2Form n :=
      if σ ⟨0, by omega⟩ == σBase ⟨0, by omega⟩ then .const false else (orB2Form n).neg
    let fixN : B2Form n :=
      if σ ⟨n, by omega⟩ == σBase ⟨n, by omega⟩ then .const false else andB2Form n
    let φ : B2Form n := .gate xor φBase (.gate xor fix0 fixN)
    refine ⟨φ, ?_, ?_⟩
    · funext x
      have hwLe : hammingWeight x ≤ n := hammingWeight_le x
      simp only [φ, B2Form.eval, hBaseEval, evalSym]
      have hor : (orB2Form n).eval x = decide (1 ≤ hammingWeight x) := by
        rw [eval_orB2Form]; rfl
      have hand : (andB2Form n).eval x = decide (n ≤ hammingWeight x) := by
        rw [eval_andB2Form]; rfl
      by_cases hw0 : hammingWeight x = 0
      · have hneN : ¬ (n ≤ hammingWeight x) := by omega
        have hlt1 : ¬ (1 ≤ hammingWeight x) := by omega
        have hfn : fixN.eval x = false := by
          simp only [fixN]
          split
          · rfl
          · rw [hand]; simp [hneN]
        have hf0 : fix0.eval x = !(σ ⟨0, by omega⟩ == σBase ⟨0, by omega⟩) := by
          simp only [fix0]
          cases heq : (σ ⟨0, by omega⟩ == σBase ⟨0, by omega⟩)
          · simp [B2Form.eval_neg, hor, hlt1]
          · simp [B2Form.eval]
        rw [hfn, hf0, Bool.xor_false]
        have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le hwLe⟩ : Fin (n + 1)) = ⟨0, by omega⟩ :=
          Fin.ext hw0
        rw [hfin]
        cases σ ⟨0, by omega⟩ <;> cases σBase ⟨0, by omega⟩ <;> rfl
      · by_cases hwN : hammingWeight x = n
        · have hge1 : 1 ≤ hammingWeight x := by omega
          have hgeN : n ≤ hammingWeight x := by omega
          have hf0 : fix0.eval x = false := by
            simp only [fix0]
            split
            · rfl
            · simp [B2Form.eval_neg, hor, hge1]
          have hfn : fixN.eval x = !(σ ⟨n, by omega⟩ == σBase ⟨n, by omega⟩) := by
            simp only [fixN]
            cases heq : (σ ⟨n, by omega⟩ == σBase ⟨n, by omega⟩)
            · simp [hand, hgeN]
            · simp [B2Form.eval]
          rw [hf0, hfn, Bool.false_xor]
          have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le hwLe⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
            Fin.ext hwN
          rw [hfin]
          cases σ ⟨n, by omega⟩ <;> cases σBase ⟨n, by omega⟩ <;> rfl
        · have hge1 : 1 ≤ hammingWeight x := by omega
          have hleN1 : hammingWeight x ≤ n - 1 := by omega
          have hltN : ¬ (n ≤ hammingWeight x) := by omega
          have hf0 : fix0.eval x = false := by
            simp only [fix0]
            split
            · rfl
            · simp [B2Form.eval_neg, hor, hge1]
          have hfn : fixN.eval x = false := by
            simp only [fixN]
            split
            · rfl
            · simp [hand, hltN]
          rw [hf0, hfn, Bool.xor_false, Bool.xor_false]
          exact (hAgreeInt (hammingWeight x) hge1 hleN1).symm
    · have hsz0 : fix0.leafSize ≤ n := by
        simp only [fix0]; split
        · exact Nat.zero_le n
        · simp [leafSize_orB2Form]
      have hszN : fixN.leafSize ≤ n := by
        simp only [fixN]; split
        · exact Nat.zero_le n
        · simp [leafSize_andB2Form]
      simp only [φ, B2Form.leafSize]
      omega

/-- **Exact Linear vs. `Ω(n log n)` Full-Basis `B_2` Dichotomy for Symmetric Functions
(Fischer–Meyer–Paterson 1982):**
1. Every globally period-2 symmetric function (`0`, `1`, `PARITY`, `¬PARITY`) has `B_2`
   formula leaf size `≤ n` (and exact `= n` for `PARITY_n`).
2. Every interior period-2 symmetric function (deviating only at `w = 0` or `w = n`, such as
   `AND_n`, `OR_n`, `OR_n ⊕ PARITY_n`) has linear `B_2` formula leaf size `≤ 3 * n`.
3. Every symmetric function whose spectrum has a non-period-2 witness `σ(w) ≠ σ(w + 2)` at
   centrality `r = min (w + 1) (n - w - 1)` satisfies `12 * L_{B2}(φ) ≥ (2 * r) * log₂(2 * r)`
   (yielding `Ω(n log n)` for every central non-affine symmetric function including `MAJ_n`,
   linear-fraction thresholds `Th_k^n`, and `MOD_m^n` for every `m ≥ 3`). -/
theorem fmp82_symmetric_dichotomy {n : Nat} (σ : Fin (n + 1) → Bool) :
    (IsPeriod2 σ → HasB2FormulaSizeLe (evalSym σ) n) ∧
    (IsInteriorPeriod2 σ → HasB2FormulaSizeLe (evalSym σ) (3 * n)) ∧
    (∀ (w : Nat) (hw : w + 2 ≤ n),
      σ ⟨w, by omega⟩ ≠ σ ⟨w + 2, by omega⟩ →
      ∀ φ : B2Form n, φ.eval = evalSym σ →
        let r := min (w + 1) (n - w - 1)
        (2 * r) * Nat.log2 (2 * r) ≤ 12 * φ.leafSize) :=
  ⟨period2_sym_b2_size_le_n σ,
   interior_period2_sym_b2_size_le_3n σ,
   fun w hw hneq φ hφ => fmp82_symmetric_non_affine_nlogn_lb σ w hw hneq φ hφ⟩

/-! ## Section 2: Sharp Separations (`PARITY` vs. `MAJ` and `MOD_2` vs. `MOD_3`) -/

/-- **Sharp `PARITY_n` vs. `MAJ_n` Full-Basis `B_2` Separation:**
`PARITY_n` has exact linear `B_2`-formula length `n`, whereas `MAJ_n` requires
`12 * L ≥ n * Nat.log2 n` (superlinear over `B_2`, by an arbitrarily large factor `C`). -/
theorem fmp82_parity_vs_maj_b2_separation :
    (∀ n, IsMinB2FormulaSize (parityFn n) n) ∧
    (∀ n (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
    (∀ C : Nat, ∃ N : Nat, ∀ n ≥ N,
      HasB2FormulaSizeLe (parityFn n) n ∧
      ∀ φ : B2Form n, φ.eval = majFn n → C * n < φ.leafSize) :=
  ⟨parity_exact_b2_size,
   fmp82_majority_b2_formula_lb,
   fun C => by
     rcases fmp82_majority_b2_superlinear C with ⟨N, hN⟩
     exact ⟨N, fun n hn => ⟨(parity_exact_b2_size n).1, hN n hn⟩⟩⟩

/-- **Sharp `MOD_2` (`PARITY`) vs. `MOD_3` Full-Basis `B_2` Separation:**
`MOD_2^n` (`w % 2 = 0`, i.e., `¬PARITY_n`) has `B_2`-formula length `n`, whereas `MOD_3^n`
requires `12 * L ≥ n * Nat.log2 (n / 2)` (superlinear over `B_2`). -/
theorem fmp82_parity_vs_mod3_b2_separation :
    (∀ n, HasB2FormulaSizeLe (modFn n 2) n) ∧
    (∀ n (φ : B2Form n), φ.eval = modFn n 3 → n * Nat.log2 (n / 2) ≤ 12 * φ.leafSize) ∧
    (∀ C : Nat, ∃ N : Nat, ∀ n ≥ N,
      HasB2FormulaSizeLe (modFn n 2) n ∧
      ∀ φ : B2Form n, φ.eval = modFn n 3 → C * n < φ.leafSize) := by
  have hmod2 : ∀ n, HasB2FormulaSizeLe (modFn n 2) n := fun n => by
    apply period2_sym_b2_size_le_n (modSpectrum n 2)
    intro w hw
    simp only [modSpectrum]
    have hmod : (w + 2) % 2 = w % 2 := by omega
    simp [hmod]
  refine ⟨hmod2, fun n φ hφ => fmp82_mod3_b2_formula_nlogn_lb φ hφ, fun C => ?_⟩
  rcases fmp82_mod_m_b2_superlinear (m := 3) (Nat.le_refl 3) C with ⟨N, hN⟩
  exact ⟨N, fun n hn => ⟨hmod2 n, hN n hn⟩⟩

/-! ## Section 3: Explicit `O(n)` `B_2` DAG Circuit for `MAJ_n` (Circuit vs. Formula Separation) -/

/-- A binary gate in a full-basis `B_2` DAG circuit: applies `op` to two wire indices. -/
structure B2DAGGate where
  -- Binary Boolean gate operation in `B_2`.
  op : Bool → Bool → Bool
  -- Left input wire index (`< n + currentGateIdx`).
  lhs : Nat
  -- Right input wire index (`< n + currentGateIdx`).
  rhs : Nat

/-- A full-basis `B_2` Boolean DAG circuit on `n` inputs: wires `0 .. n-1` are the `n`
input variables, wire `n + k` is the output of `gates[k]`, and `outWire` selects the
designated output wire (or constant `defaultOut` when `outWire = none`). -/
structure B2DAGCircuit (n : Nat) where
  -- Topologically ordered list of binary `B_2` gates.
  gates : List B2DAGGate
  -- Optional output wire index (when `none`, circuit outputs `defaultOut`).
  outWire : Option Nat
  -- Fallback constant output when `outWire = none`.
  defaultOut : Bool := false

/-- Evaluate the wire table of a `B2DAGCircuit n` on input `x : Fin n → Bool`, returning
the list of all wire values `[x 0, ..., x (n-1), g_0, ..., g_{s-1}]`. -/
def evalWireTable {n : Nat} (gates : List B2DAGGate) (x : Fin n → Bool) : List Bool :=
  let init := (List.finRange n).map x
  gates.foldl (fun vals g =>
    let a := vals.getD g.lhs false
    let b := vals.getD g.rhs false
    vals ++ [g.op a b]) init

/-- Evaluate a `B2DAGCircuit n` on input `x : Fin n → Bool`. -/
def B2DAGCircuit.eval {n : Nat} (C : B2DAGCircuit n) (x : Fin n → Bool) : Bool :=
  match C.outWire with
  | none => C.defaultOut
  | some w => (evalWireTable C.gates x).getD w false

/-- Gate-count size of a `B2DAGCircuit n`. -/
def B2DAGCircuit.size {n : Nat} (C : B2DAGCircuit n) : Nat :=
  C.gates.length

/-- Topological well-formedness: every gate `k` reads only strictly earlier wires `< n + k`,
and `outWire` (if present) is `< n + gates.length`. -/
def B2DAGCircuit.WellFormed {n : Nat} (C : B2DAGCircuit n) : Prop :=
  (∀ (k : Nat) (hk : k < C.gates.length),
    C.gates[k].lhs < n + k ∧ C.gates[k].rhs < n + k) ∧
  (∀ w, C.outWire = some w → w < n + C.gates.length)

/-- Circuit builder state: accumulated `B_2` gates on `n` inputs. -/
private structure Builder (n : Nat) where
  gates : List B2DAGGate

private def Builder.nextWire {n : Nat} (b : Builder n) : Nat := n + b.gates.length

private def Builder.addGate {n : Nat} (b : Builder n) (op : Bool → Bool → Bool) (l r : Nat) :
    Builder n × Nat :=
  (⟨b.gates ++ [⟨op, l, r⟩]⟩, n + b.gates.length)

private def evalFrom (init : List Bool) (gates : List B2DAGGate) : List Bool :=
  gates.foldl (fun vals g => vals ++ [g.op (vals.getD g.lhs false) (vals.getD g.rhs false)]) init

private theorem evalFrom_append (init : List Bool) (g₁ g₂ : List B2DAGGate) :
    evalFrom init (g₁ ++ g₂) = evalFrom (evalFrom init g₁) g₂ := by
  simp [evalFrom, List.foldl_append]

private theorem evalFrom_length (init : List Bool) (gates : List B2DAGGate) :
    (evalFrom init gates).length = init.length + gates.length := by
  induction gates generalizing init with
  | nil => simp [evalFrom]
  | cons g rest ih =>
    simp only [evalFrom, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

private theorem evalFrom_prefix (init : List Bool) (gates : List B2DAGGate)
    (i : Nat) (hi : i < init.length) :
    (evalFrom init gates).getD i false = init.getD i false := by
  induction gates generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalFrom, List.foldl_cons] at ih ⊢
    have hlt : i < (init ++ [g.op (init.getD g.lhs false) (init.getD g.rhs false)]).length := by
      simp; omega
    rw [ih _ hlt, getD_append_left _ _ _ _ hi]

private theorem evalWireTable_eq_evalFrom {n : Nat} (gates : List B2DAGGate) (x : Fin n → Bool) :
    evalWireTable gates x = evalFrom ((List.finRange n).map x) gates := rfl

private theorem evalWireTable_length {n : Nat} (gates : List B2DAGGate) (x : Fin n → Bool) :
    (evalWireTable gates x).length = n + gates.length := by
  rw [evalWireTable_eq_evalFrom, evalFrom_length, List.length_map, List.length_finRange]

private theorem evalWireTable_addGate_self {n : Nat} (b : Builder n)
    (op : Bool → Bool → Bool) (l r : Nat) (x : Fin n → Bool) :
    let res := b.addGate op l r
    let t0 := evalWireTable b.gates x
    let t1 := evalWireTable res.1.gates x
    t1.getD res.2 false = op (t0.getD l false) (t0.getD r false) ∧
    (∀ i < n + b.gates.length, t1.getD i false = t0.getD i false) := by
  dsimp only [Builder.addGate]
  have hlen : (evalWireTable b.gates x).length = n + b.gates.length := evalWireTable_length b.gates x
  have happ : evalWireTable (b.gates ++ [⟨op, l, r⟩]) x =
      evalWireTable b.gates x ++
        [op ((evalWireTable b.gates x).getD l false) ((evalWireTable b.gates x).getD r false)] := by
    rw [evalWireTable_eq_evalFrom, evalFrom_append]
    rfl
  rw [happ]
  refine ⟨?_, ?_⟩
  · simp only [List.getD, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  · intro i hi
    exact getD_append_left _ _ _ _ (by omega)

/-- Well-formedness of a builder state `b`. -/
private def Builder.WF {n : Nat} (b : Builder n) : Prop :=
  ∀ (k : Nat) (hk : k < b.gates.length), b.gates[k].lhs < n + k ∧ b.gates[k].rhs < n + k

private theorem Builder.addGate_wf {n : Nat} {b : Builder n} (hwf : b.WF)
    (op : Bool → Bool → Bool) {l r : Nat} (hl : l < b.nextWire) (hr : r < b.nextWire) :
    (b.addGate op l r).1.WF := by
  intro k hk
  simp only [Builder.addGate, List.length_append, List.length_singleton] at hk ⊢
  by_cases hlt : k < b.gates.length
  · simp only [List.getElem_append_left hlt]
    exact hwf k hlt
  · have heq : k = b.gates.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

/-- Builder invariant: `b'` extends `b` (`b'.gates = b.gates ++ extra`). -/
private def Builder.Ext {n : Nat} (b' b : Builder n) : Prop :=
  ∃ extra, b'.gates = b.gates ++ extra

private theorem Builder.ext_refl {n : Nat} (b : Builder n) : b.Ext b := ⟨[], by simp⟩

private theorem Builder.ext_trans {n : Nat} {b₂ b₁ b₀ : Builder n}
    (h₂ : b₂.Ext b₁) (h₁ : b₁.Ext b₀) : b₂.Ext b₀ := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

private theorem Builder.ext_addGate {n : Nat} (b : Builder n) (op l r) :
    (b.addGate op l r).1.Ext b := ⟨[⟨op, l, r⟩], rfl⟩

private theorem evalWireTable_of_ext {n : Nat} {b' b : Builder n} (hext : b'.Ext b)
    (x : Fin n → Bool) {i : Nat} (hi : i < n + b.gates.length) :
    (evalWireTable b'.gates x).getD i false = (evalWireTable b.gates x).getD i false := by
  rcases hext with ⟨extra, hex⟩
  rw [hex, evalWireTable_eq_evalFrom, evalFrom_append]
  have hlen : (evalWireTable b.gates x).length = n + b.gates.length := evalWireTable_length b.gates x
  exact evalFrom_prefix _ extra i (by rw [← evalWireTable_eq_evalFrom, hlen]; exact hi)

/-- Interpret a list of LSB-first Boolean bits as a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

/-- Evaluate a list of wire indices under wire table `t` and decode as an LSB-first `Nat`. -/
def wiresToNat (t : List Bool) (ws : List Nat) : Nat :=
  bitsToNat (ws.map (fun w => t.getD w false))

/-- 5-gate full adder in `B_2`: given wires `a, b, cin`, emits `(sum, cout)` in 5 gates. -/
private def addFullAdder {n : Nat} (st : Builder n) (a b cin : Nat) : Builder n × Nat × Nat :=
  let (st1, p) := st.addGate xor a b          -- p = a ⊕ b
  let (st2, s) := st1.addGate xor p cin       -- s = a ⊕ b ⊕ cin
  let (st3, g1) := st2.addGate and a b        -- g1 = a ∧ b
  let (st4, g2) := st3.addGate and p cin      -- g2 = (a ⊕ b) ∧ cin
  let (st5, cout) := st4.addGate or g1 g2     -- cout = (a ∧ b) ∨ ((a ⊕ b) ∧ cin)
  (st5, s, cout)

private theorem addFullAdder_spec {n : Nat} (st : Builder n) (hwf : st.WF)
    {a b cin : Nat} (ha : a < st.nextWire) (hb : b < st.nextWire) (hc : cin < st.nextWire) :
    let (st', s, cout) := addFullAdder st a b cin
    st'.WF ∧ st'.Ext st ∧ st'.gates.length = st.gates.length + 5 ∧
    s < st'.nextWire ∧ cout < st'.nextWire ∧
    ∀ x : Fin n → Bool,
      let t0 := evalWireTable st.gates x
      let t' := evalWireTable st'.gates x
      (if t'.getD s false then 1 else 0) + 2 * (if t'.getD cout false then 1 else 0) =
        (if t0.getD a false then 1 else 0) + (if t0.getD b false then 1 else 0) +
        (if t0.getD cin false then 1 else 0) := by
  dsimp only [addFullAdder]
  have ha' : a < n + st.gates.length := ha
  have hb' : b < n + st.gates.length := hb
  have hc' : cin < n + st.gates.length := hc
  let st1 := (st.addGate xor a b).1
  let p := (st.addGate xor a b).2
  have hwf1 : st1.WF := Builder.addGate_wf hwf xor ha hb
  have hlen1 : st1.gates.length = st.gates.length + 1 := by simp [st1, Builder.addGate]
  have hp : p < st1.nextWire := by simp [p, st1, Builder.nextWire, Builder.addGate]
  have hc1 : cin < st1.nextWire := by simp only [Builder.nextWire, hlen1]; omega
  have ha1 : a < st1.nextWire := by simp only [Builder.nextWire, hlen1]; omega
  have hb1 : b < st1.nextWire := by simp only [Builder.nextWire, hlen1]; omega
  let st2 := (st1.addGate xor p cin).1
  let s := (st1.addGate xor p cin).2
  have hwf2 : st2.WF := Builder.addGate_wf hwf1 xor hp hc1
  have hlen2 : st2.gates.length = st.gates.length + 2 := by simp [st2, Builder.addGate, hlen1]
  have ha2 : a < st2.nextWire := by simp only [Builder.nextWire, hlen2]; omega
  have hb2 : b < st2.nextWire := by simp only [Builder.nextWire, hlen2]; omega
  have hp2 : p < st2.nextWire := by
    simp only [Builder.nextWire, hlen2]; simp only [Builder.nextWire, hlen1] at hp; omega
  have hc2 : cin < st2.nextWire := by simp only [Builder.nextWire, hlen2]; omega
  let st3 := (st2.addGate and a b).1
  let g1 := (st2.addGate and a b).2
  have hwf3 : st3.WF := Builder.addGate_wf hwf2 and ha2 hb2
  have hlen3 : st3.gates.length = st.gates.length + 3 := by simp [st3, Builder.addGate, hlen2]
  have hp3 : p < st3.nextWire := by
    simp only [Builder.nextWire, hlen3]; simp only [Builder.nextWire, hlen1] at hp; omega
  have hc3 : cin < st3.nextWire := by simp only [Builder.nextWire, hlen3]; omega
  let st4 := (st3.addGate and p cin).1
  let g2 := (st3.addGate and p cin).2
  have hwf4 : st4.WF := Builder.addGate_wf hwf3 and hp3 hc3
  have hlen4 : st4.gates.length = st.gates.length + 4 := by simp [st4, Builder.addGate, hlen3]
  have hg14 : g1 < st4.nextWire := by
    simp only [g1, Builder.addGate, Builder.nextWire, hlen4, hlen2]; omega
  have hg24 : g2 < st4.nextWire := by
    simp only [g2, Builder.addGate, Builder.nextWire, hlen4, hlen3]; omega
  let st5 := (st4.addGate or g1 g2).1
  let cout := (st4.addGate or g1 g2).2
  have hwf5 : st5.WF := Builder.addGate_wf hwf4 or hg14 hg24
  have hlen5 : st5.gates.length = st.gates.length + 5 := by simp [st5, Builder.addGate, hlen4]
  have hext5 : st5.Ext st :=
    Builder.ext_trans (Builder.ext_addGate st4 _ _ _)
      (Builder.ext_trans (Builder.ext_addGate st3 _ _ _)
        (Builder.ext_trans (Builder.ext_addGate st2 _ _ _)
          (Builder.ext_trans (Builder.ext_addGate st1 _ _ _) (Builder.ext_addGate st _ _ _))))
  refine ⟨hwf5, hext5, hlen5, ?_, ?_, ?_⟩
  · show n + st1.gates.length < n + st5.gates.length; omega
  · show n + st4.gates.length < n + st5.gates.length; omega
  · intro x
    have e1 := evalWireTable_addGate_self st xor a b x
    have e2 := evalWireTable_addGate_self st1 xor p cin x
    have e3 := evalWireTable_addGate_self st2 and a b x
    have e4 := evalWireTable_addGate_self st3 and p cin x
    have e5 := evalWireTable_addGate_self st4 or g1 g2 x
    have hs5 : (evalWireTable st5.gates x).getD s false = (evalWireTable st2.gates x).getD s false := by
      have he : st5.Ext st2 :=
        Builder.ext_trans (Builder.ext_addGate st4 _ _ _)
          (Builder.ext_trans (Builder.ext_addGate st3 _ _ _) (Builder.ext_addGate st2 _ _ _))
      exact evalWireTable_of_ext he x (by simp only [s, Builder.addGate, hlen1, hlen2]; omega)
    have hcout5 : (evalWireTable st5.gates x).getD cout false =
        ((evalWireTable st4.gates x).getD g1 false || (evalWireTable st4.gates x).getD g2 false) := e5.1
    have hg1_4 : (evalWireTable st4.gates x).getD g1 false = (evalWireTable st3.gates x).getD g1 false :=
      e4.2 g1 (by simp only [g1, Builder.addGate, hlen2, hlen3]; omega)
    have ha_2 : (evalWireTable st2.gates x).getD a false = (evalWireTable st.gates x).getD a false := by
      have he : st2.Ext st := Builder.ext_trans (Builder.ext_addGate st1 _ _ _) (Builder.ext_addGate st _ _ _)
      exact evalWireTable_of_ext he x ha'
    have hb_2 : (evalWireTable st2.gates x).getD b false = (evalWireTable st.gates x).getD b false := by
      have he : st2.Ext st := Builder.ext_trans (Builder.ext_addGate st1 _ _ _) (Builder.ext_addGate st _ _ _)
      exact evalWireTable_of_ext he x hb'
    have hc_1 : (evalWireTable st1.gates x).getD cin false = (evalWireTable st.gates x).getD cin false :=
      e1.2 cin hc'
    have hc_3 : (evalWireTable st3.gates x).getD cin false = (evalWireTable st.gates x).getD cin false := by
      have he : st3.Ext st :=
        Builder.ext_trans (Builder.ext_addGate st2 _ _ _)
          (Builder.ext_trans (Builder.ext_addGate st1 _ _ _) (Builder.ext_addGate st _ _ _))
      exact evalWireTable_of_ext he x hc'
    have hp_3 : (evalWireTable st3.gates x).getD p false = (evalWireTable st1.gates x).getD p false := by
      have he : st3.Ext st1 :=
        Builder.ext_trans (Builder.ext_addGate st2 _ _ _) (Builder.ext_addGate st1 _ _ _)
      exact evalWireTable_of_ext he x (by simp only [p, Builder.addGate, hlen1]; omega)
    rw [hs5, e2.1, hcout5, hg1_4, e3.1, e4.1, hp_3, e1.1, ha_2, hb_2, hc_1, hc_3]
    cases (evalWireTable st.gates x).getD a false <;>
    cases (evalWireTable st.gates x).getD b false <;>
    cases (evalWireTable st.gates x).getD cin false <;> rfl

/-- Ripple-carry adder of two equal-length LSB-first wire lists with carry-in `cin`,
producing `m + 1` output wires in `5 * m` gates. -/
private def addRipple {n : Nat} : Builder n → List Nat → List Nat → Nat → Builder n × List Nat
  | st, [], _, cin => (st, [cin])
  | st, _, [], cin => (st, [cin])
  | st, a :: as, b :: bs, cin =>
    let (st1, s, cout) := addFullAdder st a b cin
    let (st2, rest) := addRipple st1 as bs cout
    (st2, s :: rest)

private theorem addRipple_spec {n : Nat} (m : Nat) :
    ∀ (st : Builder n) (as bs : List Nat) (cin : Nat),
      st.WF → as.length = m → bs.length = m →
      (∀ w ∈ as, w < st.nextWire) → (∀ w ∈ bs, w < st.nextWire) → cin < st.nextWire →
      let (st', out) := addRipple st as bs cin
      st'.WF ∧ st'.Ext st ∧ st'.gates.length = st.gates.length + 5 * m ∧
      out.length = m + 1 ∧ (∀ w ∈ out, w < st'.nextWire) ∧
      ∀ x : Fin n → Bool,
        let t0 := evalWireTable st.gates x
        let t' := evalWireTable st'.gates x
        wiresToNat t' out =
          wiresToNat t0 as + wiresToNat t0 bs + (if t0.getD cin false then 1 else 0) := by
  induction m with
  | zero =>
    intro st as bs cin hwf has hbs _ _ hcin
    cases as with
    | cons _ _ => simp at has
    | nil =>
      cases bs with
      | cons _ _ => simp at hbs
      | nil =>
        refine ⟨hwf, Builder.ext_refl st, by simp, rfl, ?_, ?_⟩
        · intro w hw; simp at hw; subst hw; exact hcin
        · intro x; simp [wiresToNat, bitsToNat]
  | succ m ih =>
    intro st as bs cin hwf has hbs hwa hwb hcin
    cases as with
    | nil => simp at has
    | cons a as' =>
      cases bs with
      | nil => simp at hbs
      | cons b bs' =>
        simp only [addRipple]
        have ha : a < st.nextWire := hwa a List.mem_cons_self
        have hb : b < st.nextWire := hwb b List.mem_cons_self
        have hfa := addFullAdder_spec st hwf ha hb hcin
        rcases hfa_eq : addFullAdder st a b cin with ⟨st1, s, cout⟩
        rw [hfa_eq] at hfa
        rcases hfa with ⟨hwf1, hext1, hlen1, hs1, hcout1, heval1⟩
        have hwa1 : ∀ w ∈ as', w < st1.nextWire := fun w hw => by
          have := hwa w (List.mem_cons_of_mem a hw)
          simp only [Builder.nextWire] at this ⊢; omega
        have hwb1 : ∀ w ∈ bs', w < st1.nextWire := fun w hw => by
          have := hwb w (List.mem_cons_of_mem b hw)
          simp only [Builder.nextWire] at this ⊢; omega
        have hrec := ih st1 as' bs' cout hwf1 (by simp at has; omega) (by simp at hbs; omega)
          hwa1 hwb1 hcout1
        rcases hrec_eq : addRipple st1 as' bs' cout with ⟨st2, rest⟩
        rw [hrec_eq] at hrec
        rcases hrec with ⟨hwf2, hext2, hlen2, houtLen, houtW, heval2⟩
        dsimp only
        refine ⟨hwf2, Builder.ext_trans hext2 hext1, by omega, by simp [houtLen], ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hwr
          · simp only [Builder.nextWire] at hs1 ⊢; omega
          · exact houtW w hwr
        · intro x
          have h2 := heval2 x
          have h1 := heval1 x
          have hsEq : (evalWireTable st2.gates x).getD s false =
              (evalWireTable st1.gates x).getD s false :=
            evalWireTable_of_ext hext2 x hs1
          have hasEq : wiresToNat (evalWireTable st1.gates x) as' =
              wiresToNat (evalWireTable st.gates x) as' := by
            simp only [wiresToNat]; congr 1
            apply List.map_congr_left
            intro w hw; exact evalWireTable_of_ext hext1 x (hwa w (List.mem_cons_of_mem a hw))
          have hbsEq : wiresToNat (evalWireTable st1.gates x) bs' =
              wiresToNat (evalWireTable st.gates x) bs' := by
            simp only [wiresToNat]; congr 1
            apply List.map_congr_left
            intro w hw; exact evalWireTable_of_ext hext1 x (hwb w (List.mem_cons_of_mem b hw))
          change (if (evalWireTable st2.gates x).getD s false then 1 else 0) +
              2 * wiresToNat (evalWireTable st2.gates x) rest =
            ((if (evalWireTable st.gates x).getD a false then 1 else 0) +
              2 * wiresToNat (evalWireTable st.gates x) as') +
            ((if (evalWireTable st.gates x).getD b false then 1 else 0) +
              2 * wiresToNat (evalWireTable st.gates x) bs') +
            (if (evalWireTable st.gates x).getD cin false then 1 else 0)
          rw [hsEq, h2, hasEq, hbsEq]
          omega

/-- Power-of-two divide-and-conquer binary popcount circuit on `2 ^ k` input wires, using
exactly `G(k) = 10 * 2^k - 5 * k - 10` gates (`≤ 10 * 2^k`). -/
private def popcountPow2 {n : Nat} (zeroW : Nat) :
    (k : Nat) → Builder n → (Fin (2 ^ k) → Nat) → Builder n × List Nat
  | 0, st, ins => (st, [ins ⟨0, by decide⟩])
  | k + 1, st, ins =>
    let insL : Fin (2 ^ k) → Nat := fun i => ins ⟨i.val, by rw [Nat.pow_succ]; omega⟩
    let insR : Fin (2 ^ k) → Nat := fun i => ins ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩
    let (st1, bitsL) := popcountPow2 zeroW k st insL
    let (st2, bitsR) := popcountPow2 zeroW k st1 insR
    addRipple st2 bitsL bitsR zeroW

/-- Exact closed-form gate count `G(k)` of `popcountPow2`: `G(k) + 5k + 10 = 10 * 2^k`. -/
def popcountGateCount : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * popcountGateCount k + 5 * (k + 1)

/-- Closed-form linear identity `popcountGateCount k + 5 * k + 10 = 10 * 2 ^ k`. -/
theorem popcountGateCount_closed (k : Nat) :
    popcountGateCount k + 5 * k + 10 = 10 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popcountGateCount, Nat.pow_succ]
    omega

private theorem finSum_pow2_split (k : Nat) (f : Fin (2 ^ (k + 1)) → Nat) :
    finSum f =
      finSum (fun i : Fin (2 ^ k) => f ⟨i.val, by rw [Nat.pow_succ]; omega⟩) +
      finSum (fun i : Fin (2 ^ k) => f ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩) := by
  have h1 : finSum f =
      finSum (fun i : Fin (2 ^ (k + 1)) => if i.val < 2 ^ k then f i else 0) +
      finSum (fun i : Fin (2 ^ (k + 1)) => if i.val < 2 ^ k then 0 else f i) := by
    have hs := finSum_split_pred (fun i : Fin (2 ^ (k + 1)) => decide (i.val < 2 ^ k)) f
    simpa using hs
  rw [h1]
  have hPrefix : ∀ (a b : Nat) (g : Nat → Nat),
      (∀ m, m ≤ a → finSum (fun i : Fin (a + b) => if i.val < m then g i.val else 0) =
                    finSum (fun i : Fin a => if i.val < m then g i.val else 0)) := by
    intro a b g m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have step : ∀ (N : Nat) (hN : m < N),
          finSum (fun i : Fin N => if i.val < m + 1 then g i.val else 0) =
          finSum (fun i : Fin N => if i.val < m then g i.val else 0) + g m := by
        intro N hN
        have hadd : finSum (fun i : Fin N => if i.val < m + 1 then g i.val else 0) =
            finSum (fun i : Fin N => (if i.val < m then g i.val else 0) +
                                     (if i = ⟨m, hN⟩ then g m else 0)) := by
          apply finSum_congr; intro i
          by_cases him : i = ⟨m, hN⟩
          · subst him; simp
          · have hne : i.val ≠ m := fun h => him (Fin.ext h)
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [him, hiff]
        have hind : finSum (fun i : Fin N => if i = ⟨m, hN⟩ then g m else 0) = g m := by
          have heq : (fun i : Fin N => if i = ⟨m, hN⟩ then g m else 0) =
              (fun i : Fin N => g m * (if i = ⟨m, hN⟩ then 1 else 0)) := by
            funext i; by_cases h : i = ⟨m, hN⟩ <;> simp [h]
          rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
        rw [hadd, finSum_add, hind]
      rw [step (a + b) (by omega), step a (by omega), ih (by omega)]
  have hShift : ∀ (a b : Nat) (g : Nat → Nat),
      (∀ m, m ≤ b → finSum (fun i : Fin (a + b) => if a ≤ i.val ∧ i.val < a + m then g i.val else 0) =
                    finSum (fun i : Fin b => if i.val < m then g (a + i.val) else 0)) := by
    intro a b g m
    induction m with
    | zero =>
      intro _
      have hL : finSum (fun i : Fin (a + b) => if a ≤ i.val ∧ i.val < a + 0 then g i.val else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          split
          · omega
          · rfl
      have hR : finSum (fun i : Fin b => if i.val < 0 then g (a + i.val) else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i; simp
      rw [hL, hR]
    | succ m ih =>
      intro hm
      have stepL : finSum (fun i : Fin (a + b) => if a ≤ i.val ∧ i.val < a + (m + 1) then g i.val else 0) =
          finSum (fun i : Fin (a + b) => if a ≤ i.val ∧ i.val < a + m then g i.val else 0) + g (a + m) := by
        have hlt : a + m < a + b := by omega
        have hadd : finSum (fun i : Fin (a + b) => if a ≤ i.val ∧ i.val < a + (m + 1) then g i.val else 0) =
            finSum (fun i : Fin (a + b) =>
              (if a ≤ i.val ∧ i.val < a + m then g i.val else 0) +
              (if i = ⟨a + m, hlt⟩ then g (a + m) else 0)) := by
          apply finSum_congr; intro i
          by_cases him : i = ⟨a + m, hlt⟩
          · subst him; simp
          · have hne : i.val ≠ a + m := fun h => him (Fin.ext h)
            have hiff : (a ≤ i.val ∧ i.val < a + (m + 1)) ↔ (a ≤ i.val ∧ i.val < a + m) := by omega
            simp [him, hiff]
        have hind : finSum (fun i : Fin (a + b) => if i = ⟨a + m, hlt⟩ then g (a + m) else 0) = g (a + m) := by
          have heq : (fun i : Fin (a + b) => if i = ⟨a + m, hlt⟩ then g (a + m) else 0) =
              (fun i : Fin (a + b) => g (a + m) * (if i = ⟨a + m, hlt⟩ then 1 else 0)) := by
            funext i; by_cases h : i = ⟨a + m, hlt⟩ <;> simp [h]
          rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
        rw [hadd, finSum_add, hind]
      have stepR : finSum (fun i : Fin b => if i.val < m + 1 then g (a + i.val) else 0) =
          finSum (fun i : Fin b => if i.val < m then g (a + i.val) else 0) + g (a + m) := by
        have hlt : m < b := by omega
        have hadd : finSum (fun i : Fin b => if i.val < m + 1 then g (a + i.val) else 0) =
            finSum (fun i : Fin b =>
              (if i.val < m then g (a + i.val) else 0) +
              (if i = ⟨m, hlt⟩ then g (a + m) else 0)) := by
          apply finSum_congr; intro i
          by_cases him : i = ⟨m, hlt⟩
          · subst him; simp
          · have hne : i.val ≠ m := fun h => him (Fin.ext h)
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [him, hiff]
        have hind : finSum (fun i : Fin b => if i = ⟨m, hlt⟩ then g (a + m) else 0) = g (a + m) := by
          have heq : (fun i : Fin b => if i = ⟨m, hlt⟩ then g (a + m) else 0) =
              (fun i : Fin b => g (a + m) * (if i = ⟨m, hlt⟩ then 1 else 0)) := by
            funext i; by_cases h : i = ⟨m, hlt⟩ <;> simp [h]
          rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
        rw [hadd, finSum_add, hind]
      rw [stepL, stepR, ih (by omega)]
  let g : Nat → Nat := fun idx => if h : idx < 2 ^ (k + 1) then f ⟨idx, h⟩ else 0
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  congr 1
  · have hP := hPrefix (2 ^ k) (2 ^ k) g (2 ^ k) (Nat.le_refl _)
    have hL : finSum (fun i : Fin (2 ^ (k + 1)) => if i.val < 2 ^ k then f i else 0) =
        finSum (fun i : Fin (2 ^ k + 2 ^ k) => if i.val < 2 ^ k then g i.val else 0) := by
      rw [← h2k]
      apply finSum_congr; intro i; simp [g, i.isLt]
    have hR : finSum (fun i : Fin (2 ^ k) => if i.val < 2 ^ k then g i.val else 0) =
        finSum (fun i : Fin (2 ^ k) => f ⟨i.val, by rw [Nat.pow_succ]; omega⟩) := by
      apply finSum_congr; intro i
      have hlt : i.val < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp [g, i.isLt, hlt]
    rw [hL, hP, hR]
  · have hS := hShift (2 ^ k) (2 ^ k) g (2 ^ k) (Nat.le_refl _)
    have hL : finSum (fun i : Fin (2 ^ (k + 1)) => if i.val < 2 ^ k then 0 else f i) =
        finSum (fun i : Fin (2 ^ k + 2 ^ k) => if 2 ^ k ≤ i.val ∧ i.val < 2 ^ k + 2 ^ k then g i.val else 0) := by
      rw [← h2k]
      apply finSum_congr; intro i
      by_cases hlt : i.val < 2 ^ k
      · have hnot : ¬ (2 ^ k ≤ i.val ∧ i.val < 2 ^ (k + 1)) := by omega
        simp only [hlt, hnot, ↓reduceIte]
      · have hge : 2 ^ k ≤ i.val ∧ i.val < 2 ^ (k + 1) := by have := i.isLt; omega
        simp [hlt, hge, g]
    have hR : finSum (fun i : Fin (2 ^ k) => if i.val < 2 ^ k then g (2 ^ k + i.val) else 0) =
        finSum (fun i : Fin (2 ^ k) => f ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩) := by
      apply finSum_congr; intro i
      have hlt : 2 ^ k + i.val < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp [g, i.isLt, hlt]
    rw [hL, hS, hR]

private theorem popcountPow2_spec {n : Nat} (zeroW : Nat) (k : Nat) :
    ∀ (st : Builder n) (ins : Fin (2 ^ k) → Nat),
      st.WF → zeroW < st.nextWire → (∀ i, ins i < st.nextWire) →
      (∀ x : Fin n → Bool, (evalWireTable st.gates x).getD zeroW false = false) →
      let (st', out) := popcountPow2 zeroW k st ins
      st'.WF ∧ st'.Ext st ∧ st'.gates.length = st.gates.length + popcountGateCount k ∧
      out.length = k + 1 ∧ (∀ w ∈ out, w < st'.nextWire) ∧
      ∀ x : Fin n → Bool,
        wiresToNat (evalWireTable st'.gates x) out =
          finSum (fun i : Fin (2 ^ k) =>
            if (evalWireTable st.gates x).getD (ins i) false then 1 else 0) := by
  induction k with
  | zero =>
    intro st ins hwf _ hins _
    refine ⟨hwf, Builder.ext_refl st, by simp [popcountGateCount], rfl, ?_, ?_⟩
    · intro w hw; simp at hw; subst hw; exact hins _
    · intro x
      simp only [wiresToNat, List.map_cons, List.map_nil, bitsToNat, Nat.mul_zero, Nat.add_zero]
      have h1 : (List.finRange (2 ^ 0)) = [⟨0, by decide⟩] := rfl
      simp [finSum, h1]
  | succ k ih =>
    intro st ins hwf hz hins hzEval
    simp only [popcountPow2]
    let insL : Fin (2 ^ k) → Nat := fun i => ins ⟨i.val, by rw [Nat.pow_succ]; omega⟩
    let insR : Fin (2 ^ k) → Nat := fun i => ins ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩
    have hL := ih st insL hwf hz (fun i => hins _) hzEval
    rcases hL_eq : popcountPow2 zeroW k st insL with ⟨st1, bitsL⟩
    rw [hL_eq] at hL
    rcases hL with ⟨hwf1, hext1, hlen1, houtL, hmemL, hevalL⟩
    have hz1 : zeroW < st1.nextWire := by simp only [Builder.nextWire] at hz ⊢; omega
    have hinsR1 : ∀ i, insR i < st1.nextWire := fun i => by
      have := hins ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩
      simp only [insR, Builder.nextWire] at this ⊢; omega
    have hzEval1 : ∀ x, (evalWireTable st1.gates x).getD zeroW false = false := fun x => by
      rw [evalWireTable_of_ext hext1 x hz]; exact hzEval x
    have hR := ih st1 insR hwf1 hz1 hinsR1 hzEval1
    rcases hR_eq : popcountPow2 zeroW k st1 insR with ⟨st2, bitsR⟩
    rw [hR_eq] at hR
    rcases hR with ⟨hwf2, hext2, hlen2, houtR, hmemR, hevalR⟩
    have hmemL2 : ∀ w ∈ bitsL, w < st2.nextWire := fun w hw => by
      have := hmemL w hw; simp only [Builder.nextWire] at this ⊢; omega
    have hz2 : zeroW < st2.nextWire := by simp only [Builder.nextWire] at hz1 ⊢; omega
    have hrip := addRipple_spec (k + 1) st2 bitsL bitsR zeroW hwf2 houtL houtR hmemL2 hmemR hz2
    rcases hrip_eq : addRipple st2 bitsL bitsR zeroW with ⟨st3, out3⟩
    rw [hrip_eq] at hrip
    rcases hrip with ⟨hwf3, hext3, hlen3, hout3, hmem3, heval3⟩
    refine ⟨hwf3, Builder.ext_trans hext3 (Builder.ext_trans hext2 hext1), ?_, hout3, hmem3, ?_⟩
    · simp only [popcountGateCount]; omega
    · intro x
      rw [heval3 x]
      have hz2val : (evalWireTable st2.gates x).getD zeroW false = false := by
        rw [evalWireTable_of_ext hext2 x hz1]; exact hzEval1 x
      have hL2 : wiresToNat (evalWireTable st2.gates x) bitsL =
          wiresToNat (evalWireTable st1.gates x) bitsL := by
        simp only [wiresToNat]; congr 1
        apply List.map_congr_left; intro w hw
        exact evalWireTable_of_ext hext2 x (hmemL w hw)
      have hR0 : finSum (fun i : Fin (2 ^ k) =>
          if (evalWireTable st1.gates x).getD (insR i) false then 1 else 0) =
          finSum (fun i : Fin (2 ^ k) =>
          if (evalWireTable st.gates x).getD (insR i) false then 1 else 0) := by
        apply finSum_congr; intro i
        rw [evalWireTable_of_ext hext1 x (hins _)]
      rw [hz2val, hL2, hevalL x, hevalR x, hR0]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (finSum_pow2_split k (fun i =>
        if (evalWireTable st.gates x).getD (ins i) false then 1 else 0)).symm

/-- Constant-threshold comparator circuit on an LSB-first wire list `bs`: maintains a carry wire
`geW` tracking `tLow ≤ valLow` and updates it in **one gate per bit** (`and` when the next bit of
`t` is `1`, `or` when it is `0`), using `bs.length` gates in total. -/
private def addGeConst {n : Nat} : Builder n → List Nat → Nat → Nat → Builder n × Nat
  | st, [], _, geW => (st, geW)
  | st, b :: rest, t, geW =>
    let op := if t % 2 = 1 then and else or
    let (st1, ge1) := st.addGate op b geW
    addGeConst st1 rest (t / 2) ge1

private theorem addGeConst_spec {n : Nat} (bs : List Nat) :
    ∀ (st : Builder n) (t geW : Nat),
      st.WF → (∀ w ∈ bs, w < st.nextWire) → geW < st.nextWire → t < 2 ^ bs.length →
      let (st', outW) := addGeConst st bs t geW
      st'.WF ∧ st'.Ext st ∧ st'.gates.length = st.gates.length + bs.length ∧
      outW < st'.nextWire ∧
      ∀ (x : Fin n → Bool) (r tLow valLow : Nat),
        tLow < 2 ^ r → valLow < 2 ^ r →
        (evalWireTable st.gates x).getD geW false = decide (tLow ≤ valLow) →
        (evalWireTable st'.gates x).getD outW false =
          decide (tLow + 2 ^ r * t ≤ valLow + 2 ^ r * wiresToNat (evalWireTable st.gates x) bs) := by
  induction bs with
  | nil =>
    intro st t geW hwf _ hge ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    refine ⟨hwf, Builder.ext_refl st, by simp, hge, fun x r tLow valLow _ _ hgeEval => ?_⟩
    simpa [wiresToNat, bitsToNat] using hgeEval
  | cons b rest ih =>
    intro st t geW hwf hbs hge ht
    simp only [addGeConst]
    let op := if t % 2 = 1 then and else or
    have hb : b < st.nextWire := hbs b List.mem_cons_self
    let st1 := (st.addGate op b geW).1
    let ge1 := (st.addGate op b geW).2
    have hwf1 : st1.WF := Builder.addGate_wf hwf op hb hge
    have hlen1 : st1.gates.length = st.gates.length + 1 := by simp [st1, Builder.addGate]
    have hge1 : ge1 < st1.nextWire := by simp [ge1, st1, Builder.nextWire, Builder.addGate]
    have hrest1 : ∀ w ∈ rest, w < st1.nextWire := fun w hw => by
      have := hbs w (List.mem_cons_of_mem b hw)
      simp only [Builder.nextWire] at this ⊢; omega
    have ht' : t / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, Nat.pow_succ] at ht; omega
    have hrec := ih st1 (t / 2) ge1 hwf1 hrest1 hge1 ht'
    rcases hrec_eq : addGeConst st1 rest (t / 2) ge1 with ⟨st2, outW⟩
    rw [hrec_eq] at hrec
    rcases hrec with ⟨hwf2, hext2, hlen2, hout2, heval2⟩
    refine ⟨hwf2, Builder.ext_trans hext2 (Builder.ext_addGate st op b geW),
      by simp only [List.length_cons]; omega, hout2, ?_⟩
    intro x r tLow valLow htLow hvalLow hgeEval
    let bv := (evalWireTable st.gates x).getD b false
    let tLow' := tLow + 2 ^ r * (t % 2)
    let valLow' := valLow + 2 ^ r * (if bv then 1 else 0)
    have htLow' : tLow' < 2 ^ (r + 1) := by
      have hmodLt : t % 2 ≤ 1 := by omega
      have hmul : 2 ^ r * (t % 2) ≤ 2 ^ r := by
        calc 2 ^ r * (t % 2) ≤ 2 ^ r * 1 := Nat.mul_le_mul_left _ hmodLt
          _ = 2 ^ r := Nat.mul_one _
      simp only [tLow', Nat.pow_succ]; omega
    have hvalLow' : valLow' < 2 ^ (r + 1) := by
      simp only [valLow', Nat.pow_succ]
      cases bv <;> simp <;> omega
    have hge1Eval : (evalWireTable st1.gates x).getD ge1 false = decide (tLow' ≤ valLow') := by
      have e1 := (evalWireTable_addGate_self st op b geW x).1
      rw [e1, hgeEval]
      by_cases hmod : t % 2 = 1
      · simp only [op, hmod, ↓reduceIte, tLow', valLow', bv, Nat.mul_one]
        by_cases hbv : (evalWireTable st.gates x).getD b false = true
        · simp only [hbv, Bool.true_and, ↓reduceIte, Nat.mul_one]
          have hiff : (tLow + 2 ^ r ≤ valLow + 2 ^ r) ↔ (tLow ≤ valLow) := by omega
          by_cases hle : tLow ≤ valLow
          · simp [hle, hiff.mpr hle]
          · simp [hle, mt hiff.mp hle]
        · have hbf : (evalWireTable st.gates x).getD b false = false := by
            cases h : (evalWireTable st.gates x).getD b false
            · rfl
            · exact False.elim (hbv h)
          simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          have hnot : ¬ (tLow + 2 ^ r ≤ valLow) := by omega
          simp [hnot]
      · have hmod0 : t % 2 = 0 := by omega
        have hop0 : op = or := by simp [op, hmod0]
        simp only [hop0, tLow', valLow', bv, hmod0, Nat.mul_zero, Nat.add_zero]
        by_cases hbv : (evalWireTable st.gates x).getD b false = true
        · simp only [hbv, Bool.true_or, ↓reduceIte, Nat.mul_one]
          have hle : tLow ≤ valLow + 2 ^ r := by omega
          simp [hle]
        · have hbf : (evalWireTable st.gates x).getD b false = false := by
            cases h : (evalWireTable st.gates x).getD b false
            · rfl
            · exact False.elim (hbv h)
          simp only [hbf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    have hrestEq : wiresToNat (evalWireTable st1.gates x) rest =
        wiresToNat (evalWireTable st.gates x) rest := by
      simp only [wiresToNat]; congr 1
      apply List.map_congr_left
      intro w hw
      exact evalWireTable_of_ext (Builder.ext_addGate st op b geW) x (hbs w (List.mem_cons_of_mem b hw))
    have h2 := heval2 x (r + 1) tLow' valLow' htLow' hvalLow' hge1Eval
    rw [h2, hrestEq]
    have hL : tLow' + 2 ^ (r + 1) * (t / 2) = tLow + 2 ^ r * t := by
      simp only [tLow', Nat.pow_succ]
      have hdiv : t = t % 2 + 2 * (t / 2) := by omega
      calc tLow + 2 ^ r * (t % 2) + 2 ^ r * 2 * (t / 2)
          = tLow + 2 ^ r * (t % 2 + 2 * (t / 2)) := by
              rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add]
        _ = tLow + 2 ^ r * t := by rw [← hdiv]
    have hR : valLow' + 2 ^ (r + 1) * wiresToNat (evalWireTable st.gates x) rest =
        valLow + 2 ^ r * wiresToNat (evalWireTable st.gates x) (b :: rest) := by
      simp only [valLow', Nat.pow_succ, wiresToNat, List.map_cons, bitsToNat, bv]
      rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add]
    rw [hL, hR]

/-- Explicit linear-size `B_2` DAG circuit computing `MAJ_n` via a binary popcount tree followed by
a 1-gate-per-bit constant-threshold comparator. Total gate count is at most `25 * n + 10`. -/
def majB2Circuit (n : Nat) : B2DAGCircuit n :=
  if n = 0 then
    ⟨[], none, true⟩
  else
    let st0 : Builder n := ⟨[]⟩
    let (st1, zeroW) := st0.addGate xor 0 0
    let (st2, oneW) := st1.addGate (fun a b => a == b) 0 0
    let k := Nat.log2 n + 1
    let ins : Fin (2 ^ k) → Nat := fun i => if i.val < n then i.val else zeroW
    let (st3, sumBits) := popcountPow2 zeroW k st2 ins
    let (st4, outW) := addGeConst st3 sumBits ((n + 1) / 2) oneW
    ⟨st4.gates, some outW, false⟩

private theorem pow2_log2_succ_gt (n : Nat) (hn : 0 < n) : n < 2 ^ (Nat.log2 n + 1) := by
  have hne : n ≠ 0 := by omega
  exact (Nat.log2_lt hne).mp (Nat.lt_succ_self _)

private theorem pow2_log2_succ_le (n : Nat) (hn : 0 < n) : 2 ^ (Nat.log2 n + 1) ≤ 2 * n := by
  have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  rw [Nat.pow_succ]
  omega

/-- `majB2Circuit n` is topologically well-formed for every `n`. -/
theorem majB2Circuit_wellFormed (n : Nat) : (majB2Circuit n).WellFormed := by
  unfold majB2Circuit
  by_cases hn : n = 0
  · simp [hn, B2DAGCircuit.WellFormed]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < n := by omega
    let st0 : Builder n := ⟨[]⟩
    have hwf0 : st0.WF := fun k hk => by simp [st0] at hk
    have h0 : 0 < st0.nextWire := by simp [st0, Builder.nextWire]; omega
    let st1 := (st0.addGate xor 0 0).1
    let zeroW := (st0.addGate xor 0 0).2
    have hwf1 : st1.WF := Builder.addGate_wf hwf0 xor h0 h0
    have h01 : 0 < st1.nextWire := by simp [st1, Builder.nextWire, Builder.addGate]; omega
    let st2 := (st1.addGate (fun a b => a == b) 0 0).1
    let oneW := (st1.addGate (fun a b => a == b) 0 0).2
    have hwf2 : st2.WF := Builder.addGate_wf hwf1 (fun a b => a == b) h01 h01
    have hlen2 : st2.gates.length = 2 := by simp [st2, st1, st0, Builder.addGate]
    have hz2 : zeroW < st2.nextWire := by
      simp [zeroW, st2, st1, st0, Builder.nextWire, Builder.addGate]
    have ho2 : oneW < st2.nextWire := by
      simp [oneW, st2, st1, st0, Builder.nextWire, Builder.addGate]
    let k := Nat.log2 n + 1
    let ins : Fin (2 ^ k) → Nat := fun i => if i.val < n then i.val else zeroW
    have hins : ∀ i, ins i < st2.nextWire := fun i => by
      simp only [ins]
      by_cases hlt : i.val < n
      · simp only [hlt, ↓reduceIte, Builder.nextWire]; omega
      · simp only [hlt, ↓reduceIte]; exact hz2
    have hzEval : ∀ x : Fin n → Bool, (evalWireTable st2.gates x).getD zeroW false = false := fun x => by
      have e1 := (evalWireTable_addGate_self st0 xor 0 0 x).1
      have hext : st2.Ext st1 := Builder.ext_addGate st1 _ _ _
      have hz1 : zeroW < n + st1.gates.length := by
        simp [zeroW, st1, st0, Builder.addGate]
      rw [evalWireTable_of_ext hext x hz1, e1]
      cases (evalWireTable st0.gates x).getD 0 false <;> rfl
    have hpop := popcountPow2_spec zeroW k st2 ins hwf2 hz2 hins hzEval
    rcases hpop_eq : popcountPow2 zeroW k st2 ins with ⟨st3, sumBits⟩
    rw [hpop_eq] at hpop
    rcases hpop with ⟨hwf3, _, hlen3, houtLen3, houtW3, _⟩
    have ho3 : oneW < st3.nextWire := by
      simp only [Builder.nextWire] at ho2 ⊢; omega
    have htLt : (n + 1) / 2 < 2 ^ sumBits.length := by
      rw [houtLen3]
      have hgt : n < 2 ^ k := pow2_log2_succ_gt n hpos
      rw [Nat.pow_succ]; omega
    have hge := addGeConst_spec sumBits st3 ((n + 1) / 2) oneW hwf3 houtW3 ho3 htLt
    rcases hge_eq : addGeConst st3 sumBits ((n + 1) / 2) oneW with ⟨st4, outW⟩
    rw [hge_eq] at hge
    rcases hge with ⟨hwf4, _, _, hout4, _⟩
    change (⟨st4.gates, some outW, false⟩ : B2DAGCircuit n).WellFormed
    exact ⟨hwf4, fun w hw => by simp at hw; subst hw; exact hout4⟩

/-- Linear gate-count upper bound: `(majB2Circuit n).size ≤ 25 * n + 10` for all `n`. -/
theorem majB2Circuit_size_le (n : Nat) : (majB2Circuit n).size ≤ 25 * n + 10 := by
  unfold majB2Circuit B2DAGCircuit.size
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < n := by omega
    let st0 : Builder n := ⟨[]⟩
    have hwf0 : st0.WF := fun k hk => by simp [st0] at hk
    have h0 : 0 < st0.nextWire := by simp [st0, Builder.nextWire]; omega
    let st1 := (st0.addGate xor 0 0).1
    let zeroW := (st0.addGate xor 0 0).2
    have hwf1 : st1.WF := Builder.addGate_wf hwf0 xor h0 h0
    have h01 : 0 < st1.nextWire := by simp [st1, Builder.nextWire, Builder.addGate]; omega
    let st2 := (st1.addGate (fun a b => a == b) 0 0).1
    let oneW := (st1.addGate (fun a b => a == b) 0 0).2
    have hwf2 : st2.WF := Builder.addGate_wf hwf1 (fun a b => a == b) h01 h01
    have hlen2 : st2.gates.length = 2 := by simp [st2, st1, st0, Builder.addGate]
    have hz2 : zeroW < st2.nextWire := by
      simp [zeroW, st2, st1, st0, Builder.nextWire, Builder.addGate]
    have ho2 : oneW < st2.nextWire := by
      simp [oneW, st2, st1, st0, Builder.nextWire, Builder.addGate]
    let k := Nat.log2 n + 1
    let ins : Fin (2 ^ k) → Nat := fun i => if i.val < n then i.val else zeroW
    have hins : ∀ i, ins i < st2.nextWire := fun i => by
      simp only [ins]
      by_cases hlt : i.val < n
      · simp only [hlt, ↓reduceIte, Builder.nextWire]; omega
      · simp only [hlt, ↓reduceIte]; exact hz2
    have hzEval : ∀ x : Fin n → Bool, (evalWireTable st2.gates x).getD zeroW false = false := fun x => by
      have e1 := (evalWireTable_addGate_self st0 xor 0 0 x).1
      have hext : st2.Ext st1 := Builder.ext_addGate st1 _ _ _
      have hz1 : zeroW < n + st1.gates.length := by simp [zeroW, st1, st0, Builder.addGate]
      rw [evalWireTable_of_ext hext x hz1, e1]
      cases (evalWireTable st0.gates x).getD 0 false <;> rfl
    have hpop := popcountPow2_spec zeroW k st2 ins hwf2 hz2 hins hzEval
    rcases hpop_eq : popcountPow2 zeroW k st2 ins with ⟨st3, sumBits⟩
    rw [hpop_eq] at hpop
    rcases hpop with ⟨hwf3, _, hlen3, houtLen3, houtW3, _⟩
    have ho3 : oneW < st3.nextWire := by simp only [Builder.nextWire] at ho2 ⊢; omega
    have htLt : (n + 1) / 2 < 2 ^ sumBits.length := by
      rw [houtLen3]; have hgt : n < 2 ^ k := pow2_log2_succ_gt n hpos; rw [Nat.pow_succ]; omega
    have hge := addGeConst_spec sumBits st3 ((n + 1) / 2) oneW hwf3 houtW3 ho3 htLt
    rcases hge_eq : addGeConst st3 sumBits ((n + 1) / 2) oneW with ⟨st4, outW⟩
    rw [hge_eq] at hge
    rcases hge with ⟨_, _, hlen4, _, _⟩
    have hclosed := popcountGateCount_closed k
    have hpow : 2 ^ k ≤ 2 * n := pow2_log2_succ_le n hpos
    have hkLe : k ≤ 2 ^ k := by
      have : ∀ m, m < 2 ^ m := fun m => by
        induction m with
        | zero => decide
        | succ m ih => rw [Nat.pow_succ]; omega
      have := this k; omega
    change st4.gates.length ≤ 25 * n + 10
    omega

/-- Functional correctness of `majB2Circuit n`: it computes `MAJ_n` on every input `x`. -/
theorem majB2Circuit_eval (n : Nat) (x : Fin n → Bool) :
    (majB2Circuit n).eval x = majFn n x := by
  unfold majB2Circuit B2DAGCircuit.eval
  by_cases hn : n = 0
  · subst hn
    simp [majFn, evalSym, majSpectrum, hammingWeight]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < n := by omega
    let st0 : Builder n := ⟨[]⟩
    have hwf0 : st0.WF := fun k hk => by simp [st0] at hk
    have h0 : 0 < st0.nextWire := by simp [st0, Builder.nextWire]; omega
    let st1 := (st0.addGate xor 0 0).1
    let zeroW := (st0.addGate xor 0 0).2
    have hwf1 : st1.WF := Builder.addGate_wf hwf0 xor h0 h0
    have h01 : 0 < st1.nextWire := by simp [st1, Builder.nextWire, Builder.addGate]; omega
    let st2 := (st1.addGate (fun a b => a == b) 0 0).1
    let oneW := (st1.addGate (fun a b => a == b) 0 0).2
    have hwf2 : st2.WF := Builder.addGate_wf hwf1 (fun a b => a == b) h01 h01
    have hz2 : zeroW < st2.nextWire := by
      simp [zeroW, st2, st1, st0, Builder.nextWire, Builder.addGate]
    have ho2 : oneW < st2.nextWire := by
      simp [oneW, st2, st1, st0, Builder.nextWire, Builder.addGate]
    let k := Nat.log2 n + 1
    let ins : Fin (2 ^ k) → Nat := fun i => if i.val < n then i.val else zeroW
    have hins : ∀ i, ins i < st2.nextWire := fun i => by
      simp only [ins]
      by_cases hlt : i.val < n
      · simp only [hlt, ↓reduceIte, Builder.nextWire]; omega
      · simp only [hlt, ↓reduceIte]; exact hz2
    have hzEval : ∀ y : Fin n → Bool, (evalWireTable st2.gates y).getD zeroW false = false := fun y => by
      have e1 := (evalWireTable_addGate_self st0 xor 0 0 y).1
      have hext : st2.Ext st1 := Builder.ext_addGate st1 _ _ _
      have hz1 : zeroW < n + st1.gates.length := by simp [zeroW, st1, st0, Builder.addGate]
      rw [evalWireTable_of_ext hext y hz1, e1]
      cases (evalWireTable st0.gates y).getD 0 false <;> rfl
    have hoEval : (evalWireTable st2.gates x).getD oneW false = true := by
      have e2 := (evalWireTable_addGate_self st1 (fun a b => a == b) 0 0 x).1
      rw [e2]
      cases (evalWireTable st1.gates x).getD 0 false <;> rfl
    have hpop := popcountPow2_spec zeroW k st2 ins hwf2 hz2 hins hzEval
    rcases hpop_eq : popcountPow2 zeroW k st2 ins with ⟨st3, sumBits⟩
    rw [hpop_eq] at hpop
    rcases hpop with ⟨hwf3, hext3, hlen3, houtLen3, houtW3, heval3⟩
    have ho3 : oneW < st3.nextWire := by simp only [Builder.nextWire] at ho2 ⊢; omega
    have htLt : (n + 1) / 2 < 2 ^ sumBits.length := by
      rw [houtLen3]; have hgt : n < 2 ^ k := pow2_log2_succ_gt n hpos; rw [Nat.pow_succ]; omega
    have hge := addGeConst_spec sumBits st3 ((n + 1) / 2) oneW hwf3 houtW3 ho3 htLt
    rcases hge_eq : addGeConst st3 sumBits ((n + 1) / 2) oneW with ⟨st4, outW⟩
    rw [hge_eq] at hge
    rcases hge with ⟨_, _, _, _, heval4⟩
    have ho3Eval : (evalWireTable st3.gates x).getD oneW false = decide (0 ≤ 0) := by
      rw [evalWireTable_of_ext hext3 x ho2, hoEval]; rfl
    have h4 := heval4 x 0 0 0 (by decide) (by decide) ho3Eval
    change (evalWireTable st4.gates x).getD outW false = majFn n x
    rw [h4]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    rw [heval3 x]
    have hsum : finSum (fun i : Fin (2 ^ k) =>
        if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) = hammingWeight x := by
      have hgt : n < 2 ^ k := pow2_log2_succ_gt n hpos
      have hStep : ∀ m, m ≤ n →
          finSum (fun i : Fin (2 ^ k) =>
            if i.val < m then (if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) else 0) =
          finSum (fun i : Fin n => if i.val < m then (if x i then 1 else 0) else 0) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hL : finSum (fun i : Fin (2 ^ k) =>
              if i.val < m + 1 then (if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) else 0) =
              finSum (fun i : Fin (2 ^ k) =>
                if i.val < m then (if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) else 0) +
              (if (evalWireTable st2.gates x).getD (ins ⟨m, by omega⟩) false then 1 else 0) := by
            have hlt : m < 2 ^ k := by omega
            have hadd : finSum (fun i : Fin (2 ^ k) =>
                if i.val < m + 1 then (if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) else 0) =
                finSum (fun i : Fin (2 ^ k) =>
                  (if i.val < m then (if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) else 0) +
                  (if i = ⟨m, hlt⟩ then (if (evalWireTable st2.gates x).getD (ins ⟨m, hlt⟩) false then 1 else 0)
                   else 0)) := by
              apply finSum_congr; intro i
              by_cases him : i = ⟨m, hlt⟩
              · subst him; simp
              · have hne : i.val ≠ m := fun h => him (Fin.ext h)
                have hiff : i.val < m + 1 ↔ i.val < m := by omega
                simp [him, hiff]
            have hind : finSum (fun i : Fin (2 ^ k) =>
                if i = ⟨m, hlt⟩ then (if (evalWireTable st2.gates x).getD (ins ⟨m, hlt⟩) false then 1 else 0)
                else 0) =
                (if (evalWireTable st2.gates x).getD (ins ⟨m, hlt⟩) false then 1 else 0) := by
              have heq : (fun i : Fin (2 ^ k) =>
                  if i = ⟨m, hlt⟩ then (if (evalWireTable st2.gates x).getD (ins ⟨m, hlt⟩) false then 1 else 0)
                  else 0) =
                  (fun i : Fin (2 ^ k) =>
                    (if (evalWireTable st2.gates x).getD (ins ⟨m, hlt⟩) false then 1 else 0) *
                    (if i = ⟨m, hlt⟩ then 1 else 0)) := by
                funext i; by_cases h : i = ⟨m, hlt⟩ <;> simp [h]
              rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
            rw [hadd, finSum_add, hind]
          have hR : finSum (fun i : Fin n => if i.val < m + 1 then (if x i then 1 else 0) else 0) =
              finSum (fun i : Fin n => if i.val < m then (if x i then 1 else 0) else 0) +
              (if x ⟨m, by omega⟩ then 1 else 0) := by
            have hlt : m < n := by omega
            have hadd : finSum (fun i : Fin n => if i.val < m + 1 then (if x i then 1 else 0) else 0) =
                finSum (fun i : Fin n =>
                  (if i.val < m then (if x i then 1 else 0) else 0) +
                  (if i = ⟨m, hlt⟩ then (if x ⟨m, hlt⟩ then 1 else 0) else 0)) := by
              apply finSum_congr; intro i
              by_cases him : i = ⟨m, hlt⟩
              · subst him; simp
              · have hne : i.val ≠ m := fun h => him (Fin.ext h)
                have hiff : i.val < m + 1 ↔ i.val < m := by omega
                simp [him, hiff]
            have hind : finSum (fun i : Fin n => if i = ⟨m, hlt⟩ then (if x ⟨m, hlt⟩ then 1 else 0) else 0) =
                (if x ⟨m, hlt⟩ then 1 else 0) := by
              have heq : (fun i : Fin n => if i = ⟨m, hlt⟩ then (if x ⟨m, hlt⟩ then 1 else 0) else 0) =
                  (fun i : Fin n => (if x ⟨m, hlt⟩ then 1 else 0) * (if i = ⟨m, hlt⟩ then 1 else 0)) := by
                funext i; by_cases h : i = ⟨m, hlt⟩ <;> simp [h]
              rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
            rw [hadd, finSum_add, hind]
          have hTerm : (evalWireTable st2.gates x).getD (ins ⟨m, by omega⟩) false = x ⟨m, by omega⟩ := by
            have hmlt : m < n := by omega
            simp only [ins, hmlt, ↓reduceIte]
            have hext2 : st2.Ext st0 :=
              Builder.ext_trans (Builder.ext_addGate st1 _ _ _) (Builder.ext_addGate st0 _ _ _)
            rw [evalWireTable_of_ext hext2 x (by simp [st0]; omega)]
            have hltMap : m < ((List.finRange n).map x).length := by simp [hmlt]
            simp only [st0, evalWireTable, List.foldl_nil, List.getD,
              List.getElem?_eq_getElem hltMap, Option.getD_some, List.getElem_map,
              List.getElem_finRange]
            rfl
          rw [hL, hR, ih (by omega), hTerm]
      have hFull : finSum (fun i : Fin (2 ^ k) =>
          if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) =
          finSum (fun i : Fin (2 ^ k) =>
            if i.val < n then (if (evalWireTable st2.gates x).getD (ins i) false then 1 else 0) else 0) := by
        apply finSum_congr; intro i
        by_cases hlt : i.val < n
        · simp [hlt]
        · simp only [hlt, ↓reduceIte, ins, hzEval x, Bool.false_eq_true]
      have hNat : finSum (fun i : Fin n => if i.val < n then (if x i then 1 else 0) else 0) =
          hammingWeight x := by
        unfold hammingWeight finCount
        apply finSum_congr; intro i
        simp [i.isLt]
      rw [hFull, hStep n (Nat.le_refl n), hNat]
    rw [hsum]
    simp only [majFn, evalSym, majSpectrum]
    have hiff : ((n + 1) / 2 ≤ hammingWeight x) ↔ (n ≤ 2 * hammingWeight x) := by omega
    by_cases h : (n + 1) / 2 ≤ hammingWeight x
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]

/-- **Superlinear `B_2`-Circuit vs. `B_2`-Formula Separation on `MAJ_n`:**
`MAJ_n` is computed by an explicit linear-size `B_2` DAG circuit (`≤ 25 * n + 10` gates), while
every `B_2` formula for `MAJ_n` requires `12 * L ≥ n * Nat.log2 n` leaves, so the formula-to-circuit
size ratio grows without bound. -/
theorem fmp82_b2_circuit_vs_formula_maj_separation (c : Nat) :
    ∃ N : Nat, ∀ n ≥ N,
      (majB2Circuit n).WellFormed ∧
      (∀ x, (majB2Circuit n).eval x = majFn n x) ∧
      (majB2Circuit n).size ≤ 25 * n + 10 ∧
      ∀ φ : B2Form n, (∀ x, φ.eval x = majFn n x) → c * (majB2Circuit n).size < φ.leafSize := by
  refine ⟨2 ^ (12 * (35 * c) + 1), fun n hn => ?_⟩
  refine ⟨majB2Circuit_wellFormed n, majB2Circuit_eval n, majB2Circuit_size_le n, fun φ hφ => ?_⟩
  have hlb := fmp82_maj_b2_formula_nlogn_lb φ (funext hφ)
  have hlog : 12 * (35 * c) + 1 ≤ Nat.log2 n := by
    rw [← nat_log2_two_pow (12 * (35 * c) + 1)]
    exact nat_log2_mono hn
  have hsz := majB2Circuit_size_le n
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2 ^ (12 * (35 * c) + 1) := Nat.pow_pos (by decide)
    omega
  have hmul : n * (12 * (35 * c) + 1) ≤ n * Nat.log2 n := Nat.mul_le_mul_left n hlog
  have hcz : c * (majB2Circuit n).size ≤ 35 * c * n := by
    calc c * (majB2Circuit n).size
        ≤ c * (25 * n + 10) := Nat.mul_le_mul_left c hsz
      _ ≤ c * (25 * n + 10 * n) := Nat.mul_le_mul_left c (by omega)
      _ = c * (35 * n) := by congr 1; omega
      _ = 35 * c * n := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have h12 : 12 * (c * (majB2Circuit n).size) < n * (12 * (35 * c) + 1) := by
    have hmul' : n * (12 * (35 * c) + 1) = 12 * (35 * c * n) + n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n (12 * (35 * c)), Nat.mul_assoc]
    omega
  omega

/-! ## Section 4: Concrete Small-`n` Verified Witnesses -/

/-- Helper: every `B2Form n` with `leafSize = 0` is constant across all inputs. -/
private theorem b2Form_eval_const_of_leafSize_zero {n : Nat} (φ : B2Form n)
    (h0 : φ.leafSize = 0) (x y : Fin n → Bool) : φ.eval x = φ.eval y := by
  induction φ with
  | const c => rfl
  | var _ => simp [B2Form.leafSize] at h0
  | gate op L R ihL ihR =>
    simp only [B2Form.leafSize] at h0
    simp only [B2Form.eval, ihL (by omega), ihR (by omega)]

/-- Structural split lemma: any `B2Form n` with `leafSize ≥ 2` factors as `op (L.eval x) (R.eval x)`
where both `L` and `R` have `leafSize ≥ 1`, summing to `φ.leafSize` and preserving all variable
occurrence counts. -/
private theorem b2Form_split_of_leafSize_ge_two {n : Nat} (φ : B2Form n) (hge : 2 ≤ φ.leafSize) :
    ∃ (op : Bool → Bool → Bool) (L R : B2Form n),
      1 ≤ L.leafSize ∧ 1 ≤ R.leafSize ∧ L.leafSize + R.leafSize = φ.leafSize ∧
      (∀ i, L.occCount i + R.occCount i = φ.occCount i) ∧
      (∀ x, φ.eval x = op (L.eval x) (R.eval x)) := by
  induction φ with
  | const _ => simp [B2Form.leafSize] at hge
  | var _ => simp [B2Form.leafSize] at hge
  | gate g A B ihA ihB =>
    simp only [B2Form.leafSize] at hge
    by_cases hA : A.leafSize = 0
    · rcases ihB (by omega) with ⟨op, L, R, hL, hR, hsum, hocc, hev⟩
      refine ⟨fun u v => g (A.eval (fun _ => false)) (op u v), L, R, hL, hR, ?_, ?_, ?_⟩
      · simp [B2Form.leafSize, hA, hsum]
      · intro i
        have hAi : A.occCount i = 0 := by
          have := B2Form.occCount_le_leafSize A i; omega
        simp [B2Form.occCount, hAi, hocc i]
      · intro x
        simp only [B2Form.eval, b2Form_eval_const_of_leafSize_zero A hA x (fun _ => false), hev x]
    · by_cases hB : B.leafSize = 0
      · rcases ihA (by omega) with ⟨op, L, R, hL, hR, hsum, hocc, hev⟩
        refine ⟨fun u v => g (op u v) (B.eval (fun _ => false)), L, R, hL, hR, ?_, ?_, ?_⟩
        · simp [B2Form.leafSize, hB, hsum]
        · intro i
          have hBi : B.occCount i = 0 := by
            have := B2Form.occCount_le_leafSize B i; omega
          simp [B2Form.occCount, hBi, hocc i]
        · intro x
          simp only [B2Form.eval, b2Form_eval_const_of_leafSize_zero B hB x (fun _ => false), hev x]
      · exact ⟨g, A, B, by omega, by omega, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Helper: if `φ.occCount i = 0`, flipping input `i` does not change `φ.eval`. -/
private theorem b2Form_eval_indep_of_occCount_zero {n : Nat} (φ : B2Form n) (i : Fin n)
    (h0 : φ.occCount i = 0) (x y : Fin n → Bool) (hxy : ∀ j, j ≠ i → x j = y j) :
    φ.eval x = φ.eval y := by
  induction φ with
  | const _ => rfl
  | var j =>
    simp only [B2Form.occCount] at h0
    have hne : j ≠ i := by
      intro h; subst h; simp at h0
    exact hxy j hne
  | gate op L R ihL ihR =>
    simp only [B2Form.occCount] at h0
    simp only [B2Form.eval, ihL (by omega), ihR (by omega)]

/-- Helper: exhaustive 3-way split for `Fin 3`. -/
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; rfl
  | _ + 3 => omega

/-- Helper: explicit expansion of `finSum` on `Fin 3`. -/
private theorem finSum_fin3 (f : Fin 3 → Nat) : finSum f = f 0 + f 1 + f 2 := by
  have hr : List.finRange 3 = [0, 1, 2] := rfl
  simp [finSum, hr]

/-- Helper: a `B2Form 3` with `leafSize = 1` depends on a single variable `a : Fin 3`. -/
private theorem b2Form3_leafSize_one_single_var (φ : B2Form 3) (h1 : φ.leafSize = 1) :
    ∃ a : Fin 3, φ.occCount a = 1 ∧ ∀ j : Fin 3, j ≠ a → φ.occCount j = 0 := by
  have hsum := B2Form.sum_occCount_eq_leafSize φ
  rw [finSum_fin3] at hsum
  by_cases h0 : φ.occCount 0 = 1
  · refine ⟨0, h0, fun j hj => ?_⟩
    rcases fin3_cases j with rfl | rfl | rfl
    · exact False.elim (hj rfl)
    · omega
    · omega
  · by_cases h1' : φ.occCount 1 = 1
    · refine ⟨1, h1', fun j hj => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · omega
      · exact False.elim (hj rfl)
      · omega
    · refine ⟨2, by omega, fun j hj => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · omega
      · omega
      · exact False.elim (hj rfl)

/-- Helper: build an assignment `Fin 3 → Bool` assigning `va` to `a`, `vb` to `b`, `vc` to `c`
for three distinct coordinates of `Fin 3`. -/
private def assign3 (a : Fin 3) (va : Bool) (b : Fin 3) (vb : Bool) (_c : Fin 3) (vc : Bool) :
    Fin 3 → Bool :=
  fun i => if i = a then va else if i = b then vb else vc

private theorem assign3_a {a b c : Fin 3} (va vb vc : Bool) : assign3 a va b vb c vc a = va := by
  simp [assign3]

private theorem assign3_b {a b c : Fin 3} (hab : a ≠ b) (va vb vc : Bool) :
    assign3 a va b vb c vc b = vb := by
  simp [assign3, Ne.symm hab]

private theorem assign3_c {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (va vb vc : Bool) :
    assign3 a va b vb c vc c = vc := by
  simp [assign3, Ne.symm hac, Ne.symm hbc]

/-- Helper: given `a : Fin 3`, pick the other two distinct coordinates `b, c : Fin 3`. -/
private theorem fin3_other_two (a : Fin 3) :
    ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
  rcases fin3_cases a with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide, fun i => fin3_cases i⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun i => by
      rcases fin3_cases i with rfl | rfl | rfl <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun i => by
      rcases fin3_cases i with rfl | rfl | rfl <;> simp⟩

/-- **Read-Once Unary-Collapse Principle on `Fin 3`:**
If `φ : B2Form 3` has `leafSize ≤ 3` and every coordinate occurs (`occCount φ i ≥ 1`), then there
is a permutation `(a, b, c)` of `Fin 3` such that as `(x_b, x_c)` varies over any three pairs
`p₁, p₂, p₃`, at least two of the induced unary functions `u ↦ φ(a ↦ u, b ↦ p.1, c ↦ p.2)` coincide. -/
private theorem readOnce3_two_of_three_unary_eq (φ : B2Form 3) (hle : φ.leafSize ≤ 3)
    (hall : ∀ i : Fin 3, 1 ≤ φ.occCount i) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ (p₁ p₂ p₃ : Bool × Bool),
        (∀ u, φ.eval (assign3 a u b p₁.1 c p₁.2) = φ.eval (assign3 a u b p₂.1 c p₂.2)) ∨
        (∀ u, φ.eval (assign3 a u b p₁.1 c p₁.2) = φ.eval (assign3 a u b p₃.1 c p₃.2)) ∨
        (∀ u, φ.eval (assign3 a u b p₂.1 c p₂.2) = φ.eval (assign3 a u b p₃.1 c p₃.2)) := by
  have hsum := B2Form.sum_occCount_eq_leafSize φ
  rw [finSum_fin3] at hsum
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
  have hsz3 : φ.leafSize = 3 := by omega
  have hocc1 : ∀ i : Fin 3, φ.occCount i = 1 := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  rcases b2Form_split_of_leafSize_ge_two φ (by omega) with ⟨op, L, R, hL, hR, hLR, hocc, hev⟩
  have hEither : (∃ (op' : Bool → Bool → Bool) (A B : B2Form 3),
      A.leafSize = 1 ∧ (∀ i, A.occCount i + B.occCount i = φ.occCount i) ∧
      ∀ x, φ.eval x = op' (A.eval x) (B.eval x)) := by
    by_cases hL1 : L.leafSize = 1
    · exact ⟨op, L, R, hL1, hocc, hev⟩
    · exact ⟨fun u v => op v u, R, L, by omega, fun i => by rw [Nat.add_comm]; exact hocc i,
        fun x => hev x⟩
  rcases hEither with ⟨op', A, B, hA1, hABocc, hABev⟩
  rcases b2Form3_leafSize_one_single_var A hA1 with ⟨a, hAa, hAother⟩
  rcases fin3_other_two a with ⟨b, c, hab, hac, hbc, hcov⟩
  have hBa : B.occCount a = 0 := by have := hABocc a; have := hocc1 a; omega
  refine ⟨a, b, c, hab, hac, hbc, fun p₁ p₂ p₃ => ?_⟩
  have hAindep : ∀ (u : Bool) (p q : Bool × Bool),
      A.eval (assign3 a u b p.1 c p.2) = A.eval (assign3 a u b q.1 c q.2) := by
    intro u p q
    have h1 : A.eval (assign3 a u b p.1 c p.2) = A.eval (assign3 a u b q.1 c p.2) := by
      apply b2Form_eval_indep_of_occCount_zero A b (hAother b (Ne.symm hab))
      intro j hjb
      rcases hcov j with rfl | rfl | rfl
      · simp [assign3_a]
      · exact False.elim (hjb rfl)
      · simp [assign3_c hac hbc]
    have h2 : A.eval (assign3 a u b q.1 c p.2) = A.eval (assign3 a u b q.1 c q.2) := by
      apply b2Form_eval_indep_of_occCount_zero A c (hAother c (Ne.symm hac))
      intro j hjc
      rcases hcov j with rfl | rfl | rfl
      · simp [assign3_a]
      · simp [assign3_b hab]
      · exact False.elim (hjc rfl)
    exact h1.trans h2
  have hBindep : ∀ (u v : Bool) (p : Bool × Bool),
      B.eval (assign3 a u b p.1 c p.2) = B.eval (assign3 a v b p.1 c p.2) := by
    intro u v p
    apply b2Form_eval_indep_of_occCount_zero B a hBa
    intro j hja
    simp [assign3, hja]
  let r1 := B.eval (assign3 a false b p₁.1 c p₁.2)
  let r2 := B.eval (assign3 a false b p₂.1 c p₂.2)
  let r3 := B.eval (assign3 a false b p₃.1 c p₃.2)
  cases hr1 : r1 <;> cases hr2 : r2 <;> cases hr3 : r3
  · left; intro u; rw [hABev, hABev, hAindep u p₁ p₂, hBindep u false p₁, hBindep u false p₂]
    change op' _ r1 = op' _ r2; rw [hr1, hr2]
  · left; intro u; rw [hABev, hABev, hAindep u p₁ p₂, hBindep u false p₁, hBindep u false p₂]
    change op' _ r1 = op' _ r2; rw [hr1, hr2]
  · right; left; intro u; rw [hABev, hABev, hAindep u p₁ p₃, hBindep u false p₁, hBindep u false p₃]
    change op' _ r1 = op' _ r3; rw [hr1, hr3]
  · right; right; intro u; rw [hABev, hABev, hAindep u p₂ p₃, hBindep u false p₂, hBindep u false p₃]
    change op' _ r2 = op' _ r3; rw [hr2, hr3]
  · right; right; intro u; rw [hABev, hABev, hAindep u p₂ p₃, hBindep u false p₂, hBindep u false p₃]
    change op' _ r2 = op' _ r3; rw [hr2, hr3]
  · right; left; intro u; rw [hABev, hABev, hAindep u p₁ p₃, hBindep u false p₁, hBindep u false p₃]
    change op' _ r1 = op' _ r3; rw [hr1, hr3]
  · left; intro u; rw [hABev, hABev, hAindep u p₁ p₂, hBindep u false p₁, hBindep u false p₂]
    change op' _ r1 = op' _ r2; rw [hr1, hr2]
  · left; intro u; rw [hABev, hABev, hAindep u p₁ p₂, hBindep u false p₁, hBindep u false p₂]
    change op' _ r1 = op' _ r2; rw [hr1, hr2]

/-- Explicit 4-leaf `B_2` formula for `MOD_3^3`: `(x_0 ↔ x_1) ∧ (x_1 ↔ x_2)`. -/
def mod3_3B2Form : B2Form 3 :=
  .gate and
    (.gate (fun a b => a == b) (.var 0) (.var 1))
    (.gate (fun a b => a == b) (.var 1) (.var 2))

/-- `mod3_3B2Form` has leaf size `4` and computes `MOD_3^3`. -/
theorem mod3_3B2Form_spec :
    mod3_3B2Form.leafSize = 4 ∧ ∀ x : Fin 3 → Bool, mod3_3B2Form.eval x = modFn 3 3 x := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [mod3_3B2Form, B2Form.eval, modFn, evalSym, modSpectrum, hammingWeight, finCount,
    finSum_fin3]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> decide

private theorem assign3_hammingWeight {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (va vb vc : Bool) :
    hammingWeight (assign3 a va b vb c vc) =
      (if va then 1 else 0) + (if vb then 1 else 0) + (if vc then 1 else 0) := by
  simp only [hammingWeight, finCount, finSum_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
  first
  | exact False.elim (hab rfl)
  | exact False.elim (hac rfl)
  | exact False.elim (hbc rfl)
  | (cases va <;> cases vb <;> cases vc <;> rfl)

/-- **Exact Small-`n` Witness (`MOD_3^3`):** `L_{B2}^*(MOD_3^3) = 4` (no `≤ 3`-leaf `B_2` formula
computes `MOD_3^3`). -/
theorem mod3_3_exact_b2_formula_size : IsMinB2FormulaSize (modFn 3 3) 4 := by
  refine ⟨⟨mod3_3B2Form, funext mod3_3B2Form_spec.2, Nat.le_of_eq mod3_3B2Form_spec.1⟩, fun φ hφ => ?_⟩
  have hφ' : ∀ x, φ.eval x = modFn 3 3 x := fun x => congrFun hφ x
  by_cases hge : 4 ≤ φ.leafSize
  · exact hge
  · exfalso
    have hle : φ.leafSize ≤ 3 := by omega
    have hall : ∀ i : Fin 3, 1 ≤ φ.occCount i := fun i => by
      by_cases hi : φ.occCount i = 0
      · exfalso
        have hEq := b2Form_eval_indep_of_occCount_zero φ i hi (fun _ => false) (fun j => decide (j = i))
          (fun j hj => by simp [hj])
        rw [hφ', hφ'] at hEq
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [modFn, evalSym, modSpectrum, hammingWeight, finCount, finSum_fin3] at hEq
      · omega
    rcases readOnce3_two_of_three_unary_eq φ hle hall with ⟨a, b, c, hab, hac, hbc, h2of3⟩
    rcases h2of3 (false, false) (false, true) (true, true) with h12 | h13 | h23
    · have := h12 false; rw [hφ', hφ'] at this
      simp [modFn, evalSym, modSpectrum, assign3_hammingWeight hab hac hbc] at this
    · have := h13 false; rw [hφ', hφ'] at this
      simp [modFn, evalSym, modSpectrum, assign3_hammingWeight hab hac hbc] at this
    · have := h23 true; rw [hφ', hφ'] at this
      simp [modFn, evalSym, modSpectrum, assign3_hammingWeight hab hac hbc] at this

/-- Explicit 5-leaf `B_2` formula for `MAJ_3`: `x_0 ⊕ ((x_0 ⊕ x_1) ∧ (x_0 ⊕ x_2))`. -/
def maj3B2Form : B2Form 3 :=
  .gate xor (.var 0)
    (.gate and (.gate xor (.var 0) (.var 1)) (.gate xor (.var 0) (.var 2)))

/-- `maj3B2Form` has leaf size `5` and computes `MAJ_3`. -/
theorem maj3B2Form_spec :
    maj3B2Form.leafSize = 5 ∧ ∀ x : Fin 3 → Bool, maj3B2Form.eval x = majFn 3 x := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [maj3B2Form, B2Form.eval, majFn, evalSym, majSpectrum, hammingWeight, finCount,
    finSum_fin3]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> decide

/-- Helper: summing a Boolean function over `Bool` is invariant under bijections `Bool → Bool`. -/
private theorem bool_sum_bij (g : Bool → Nat) (f : Bool → Bool) (hbij : f false ≠ f true) :
    g (f false) + g (f true) = g false + g true := by
  cases hf0 : f false <;> cases hf1 : f true
  · exact False.elim (hbij (by rw [hf0, hf1]))
  · rfl
  · exact Nat.add_comm _ _
  · exact False.elim (hbij (by rw [hf0, hf1]))

/-- Helper: no single binary gate `op` can represent both `x ∧ y` and `x ∨ y` up to unary
input recodings (since `AND` has 1 true output and `OR` has 3). -/
private theorem no_single_op_and_or (op : Bool → Bool → Bool)
    (u0 v0 u1 v1 : Bool → Bool)
    (hAnd : ∀ x y, op (u0 y) (v0 x) = (x && y))
    (hOr : ∀ x y, op (u1 y) (v1 x) = (x || y)) : False := by
  have hu0 : u0 false ≠ u0 true := fun h => by
    have h1 := hAnd true false; have h2 := hAnd true true; rw [h] at h1; rw [h1] at h2; cases h2
  have hv0 : v0 false ≠ v0 true := fun h => by
    have h1 := hAnd false true; have h2 := hAnd true true; rw [h] at h1; rw [h1] at h2; cases h2
  have hu1 : u1 false ≠ u1 true := fun h => by
    have h1 := hOr false false; have h2 := hOr false true; rw [h] at h1; rw [h1] at h2; cases h2
  have hv1 : v1 false ≠ v1 true := fun h => by
    have h1 := hOr false false; have h2 := hOr true false; rw [h] at h1; rw [h1] at h2; cases h2
  let cnt (b : Bool) : Nat := if b then 1 else 0
  have hsum (u v : Bool → Bool) (hu : u false ≠ u true) (hv : v false ≠ v true) :
      (cnt (op (u false) (v false)) + cnt (op (u false) (v true))) +
      (cnt (op (u true) (v false)) + cnt (op (u true) (v true))) =
      (cnt (op false false) + cnt (op false true)) +
      (cnt (op true false) + cnt (op true true)) := by
    rw [bool_sum_bij (fun b => cnt (op (u false) b)) v hv,
        bool_sum_bij (fun b => cnt (op (u true) b)) v hv]
    exact bool_sum_bij (fun a => cnt (op a false) + cnt (op a true)) u hu
  have h1 := hsum u0 v0 hu0 hv0
  have h3 := hsum u1 v1 hu1 hv1
  simp [hAnd, hOr, cnt] at h1 h3
  omega

/-- Helper: no `≤ 3`-leaf `B2Form 3` computes `(if neg then !f x else f x)` for `f = MAJ_3` or
`f = x_d ⊕ MAJ_3`. -/
private theorem no_readOnce3_maj_or_xor_maj (R : B2Form 3) (hle : R.leafSize ≤ 3)
    (d : Fin 3) (useXor neg : Bool)
    (hR : ∀ x : Fin 3 → Bool,
      R.eval x = xor neg (if useXor then xor (x d) (majFn 3 x) else majFn 3 x)) : False := by
  have hall : ∀ i : Fin 3, 1 ≤ R.occCount i := fun i => by
    by_cases hi : R.occCount i = 0
    · exfalso
      rcases fin3_other_two i with ⟨j, k, hij, hik, hjk, _⟩
      have hEq := b2Form_eval_indep_of_occCount_zero R i hi
        (assign3 i false j true k false) (assign3 i true j true k false)
        (fun l hl => by simp [assign3, hl])
      rw [hR, hR] at hEq
      have hW0 := assign3_hammingWeight hij hik hjk false true false
      have hW1 := assign3_hammingWeight hij hik hjk true true false
      by_cases hid : d = i
      · subst hid
        have hEq0 := b2Form_eval_indep_of_occCount_zero R d hi
          (assign3 d false j false k false) (assign3 d true j false k false)
          (fun l hl => by simp [assign3, hl])
        rw [hR, hR] at hEq0
        have hW00 := assign3_hammingWeight hij hik hjk false false false
        have hW10 := assign3_hammingWeight hij hik hjk true false false
        cases useXor <;> cases neg <;>
          simp [majFn, evalSym, majSpectrum, hW0, hW1, hW00, hW10, assign3_a] at hEq hEq0
      · have hdx : assign3 i false j true k false d = assign3 i true j true k false d := by
          simp [assign3, hid]
        rw [hdx] at hEq
        cases useXor <;> cases neg <;> cases assign3 i true j true k false d <;>
          simp [majFn, evalSym, majSpectrum, hW0, hW1] at hEq
    · omega
  rcases readOnce3_two_of_three_unary_eq R hle hall with ⟨a, b, c, hab, hac, hbc, h2of3⟩
  cases useXor
  · rcases h2of3 (false, false) (false, true) (true, true) with h12 | h13 | h23
    · have := h12 true; rw [hR, hR] at this
      cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc] at this
    · have := h13 false; rw [hR, hR] at this
      cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc] at this
    · have := h23 false; rw [hR, hR] at this
      cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc] at this
  · by_cases hda : d = a
    · subst hda
      rcases h2of3 (false, false) (false, true) (true, true) with h12 | h13 | h23
      · have := h12 true; rw [hR, hR] at this
        cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc, assign3_a] at this
      · have := h13 false; rw [hR, hR] at this
        cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc, assign3_a] at this
      · have := h23 false; rw [hR, hR] at this
        cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc, assign3_a] at this
    · by_cases hdb : d = b
      · subst hdb
        rcases h2of3 (false, false) (false, true) (true, false) with h12 | h13 | h23
        · have := h12 true; rw [hR, hR] at this
          cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc,
            assign3_b hab] at this
        · have := h13 false; rw [hR, hR] at this
          cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc,
            assign3_b hab] at this
        · have := h23 false; rw [hR, hR] at this
          cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc,
            assign3_b hab] at this
      · have hdc : d = c := by
          rcases fin3_cases a with rfl | rfl | rfl <;>
          rcases fin3_cases b with rfl | rfl | rfl <;>
          rcases fin3_cases c with rfl | rfl | rfl <;>
          rcases fin3_cases d with rfl | rfl | rfl <;>
          first | rfl | exact False.elim (hab rfl) | exact False.elim (hac rfl) |
                  exact False.elim (hbc rfl) | exact False.elim (hda rfl) | exact False.elim (hdb rfl)
        subst hdc
        rcases h2of3 (false, false) (true, false) (false, true) with h12 | h13 | h23
        · have := h12 true; rw [hR, hR] at this
          cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc,
            assign3_c hac hbc] at this
        · have := h13 false; rw [hR, hR] at this
          cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc,
            assign3_c hac hbc] at this
        · have := h23 false; rw [hR, hR] at this
          cases neg <;> simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc,
            assign3_c hac hbc] at this

/-- **Exact Small-`n` Witness (`MAJ_3`):** `L_{B2}^*(MAJ_3) = 5` (achieved by
`x_0 ⊕ ((x_0 ⊕ x_1) ∧ (x_0 ⊕ x_2))`, and no `≤ 4`-leaf `B_2` formula computes `MAJ_3`). -/
theorem maj3_exact_b2_formula_size : IsMinB2FormulaSize (majFn 3) 5 := by
  refine ⟨⟨maj3B2Form, funext maj3B2Form_spec.2, Nat.le_of_eq maj3B2Form_spec.1⟩, fun φ hφ => ?_⟩
  have hφ' : ∀ x, φ.eval x = majFn 3 x := fun x => congrFun hφ x
  by_cases hge : 5 ≤ φ.leafSize
  · exact hge
  · exfalso
    have hle : φ.leafSize ≤ 4 := by omega
    have hall : ∀ i : Fin 3, 1 ≤ φ.occCount i := fun i => by
      by_cases hi : φ.occCount i = 0
      · exfalso
        rcases fin3_other_two i with ⟨j, k, hij, hik, hjk, _⟩
        have hEq := b2Form_eval_indep_of_occCount_zero φ i hi
          (assign3 i false j true k false) (assign3 i true j true k false)
          (fun l hl => by simp [assign3, hl])
        rw [hφ', hφ'] at hEq
        simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hij hik hjk] at hEq
      · omega
    have hsum := B2Form.sum_occCount_eq_leafSize φ
    rw [finSum_fin3] at hsum
    have hge3 : 3 ≤ φ.leafSize := by have := hall 0; have := hall 1; have := hall 2; omega
    rcases b2Form_split_of_leafSize_ge_two φ (by omega) with ⟨op, L, R, hL, hR, hLR, hocc, hev⟩
    by_cases h1 : L.leafSize = 1 ∨ R.leafSize = 1
    · have hNorm : ∃ (op' : Bool → Bool → Bool) (A B : B2Form 3),
          A.leafSize = 1 ∧ B.leafSize ≤ 3 ∧ ∀ x, φ.eval x = op' (A.eval x) (B.eval x) := by
        rcases h1 with hL1 | hR1
        · exact ⟨op, L, R, hL1, by omega, hev⟩
        · exact ⟨fun u v => op v u, R, L, hR1, by omega, hev⟩
      rcases hNorm with ⟨op', A, B, hA1, hB3, hABev⟩
      rcases b2Form3_leafSize_one_single_var A hA1 with ⟨d, _, hAother⟩
      rcases fin3_other_two d with ⟨e, f, hde, hdf, hef, hcov⟩
      have hAdep : ∀ x : Fin 3 → Bool,
          A.eval x = A.eval (assign3 d (x d) e false f false) := by
        intro x
        have hstep1 : A.eval x = A.eval (fun i => if i = e then false else x i) := by
          apply b2Form_eval_indep_of_occCount_zero A e (hAother e (Ne.symm hde))
          intro j hje; simp [hje]
        have hstep2 : A.eval (fun i => if i = e then false else x i) =
            A.eval (assign3 d (x d) e false f false) := by
          apply b2Form_eval_indep_of_occCount_zero A f (hAother f (Ne.symm hdf))
          intro j hjf
          rcases hcov j with rfl | rfl | rfl
          · simp [assign3_a, hde]
          · simp [assign3_b hde]
          · exact False.elim (hjf rfl)
        exact hstep1.trans hstep2
      let a0 := A.eval (assign3 d false e false f false)
      let a1 := A.eval (assign3 d true e false f false)
      have hop0 : op' a0 false ≠ op' a0 true := fun h => by
        have hF := hABev (assign3 d false e false f false)
        have hT := hABev (assign3 d false e true f true)
        rw [hφ'] at hF hT
        rw [hAdep] at hF hT
        simp only [assign3_a] at hF hT
        have hB : op' a0 (B.eval (assign3 d false e false f false)) =
            op' a0 (B.eval (assign3 d false e true f true)) := by
          cases B.eval (assign3 d false e false f false) <;>
          cases B.eval (assign3 d false e true f true) <;> simp [h]
        rw [← hF, ← hT] at hB
        simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hde hdf hef] at hB
      have hop1 : op' a1 false ≠ op' a1 true := fun h => by
        have hF := hABev (assign3 d true e false f false)
        have hT := hABev (assign3 d true e true f true)
        rw [hφ'] at hF hT
        rw [hAdep] at hF hT
        simp only [assign3_a] at hF hT
        have hB : op' a1 (B.eval (assign3 d true e false f false)) =
            op' a1 (B.eval (assign3 d true e true f true)) := by
          cases B.eval (assign3 d true e false f false) <;>
          cases B.eval (assign3 d true e true f true) <;> simp [h]
        rw [← hF, ← hT] at hB
        simp [majFn, evalSym, majSpectrum, assign3_hammingWeight hde hdf hef] at hB
      have hNeg0 : ∀ u, op' a0 u = xor (op' a0 false) u := fun u => by
        cases h0 : op' a0 false <;> cases h1' : op' a0 true <;> cases u
        · exact False.elim (hop0 (by rw [h0, h1']))
        · exact False.elim (hop0 (by rw [h0, h1']))
        · exact h0
        · exact h1'
        · exact h0
        · exact h1'
        · exact False.elim (hop0 (by rw [h0, h1']))
        · exact False.elim (hop0 (by rw [h0, h1']))
      have hNeg1 : ∀ u, op' a1 u = xor (op' a1 false) u := fun u => by
        cases h0 : op' a1 false <;> cases h1' : op' a1 true <;> cases u
        · exact False.elim (hop1 (by rw [h0, h1']))
        · exact False.elim (hop1 (by rw [h0, h1']))
        · exact h0
        · exact h1'
        · exact h0
        · exact h1'
        · exact False.elim (hop1 (by rw [h0, h1']))
        · exact False.elim (hop1 (by rw [h0, h1']))
      refine no_readOnce3_maj_or_xor_maj B hB3 d (xor (op' a0 false) (op' a1 false)) (op' a0 false) ?_
      intro x
      have hx := hABev x
      rw [hφ' x, hAdep x] at hx
      cases hxd : x d
      · rw [hxd] at hx
        change majFn 3 x = op' a0 (B.eval x) at hx
        rw [hNeg0] at hx
        rw [hx]
        cases op' a0 false <;> cases op' a1 false <;> cases B.eval x <;> rfl
      · rw [hxd] at hx
        change majFn 3 x = op' a1 (B.eval x) at hx
        rw [hNeg1] at hx
        rw [hx]
        cases op' a0 false <;> cases op' a1 false <;> cases B.eval x <;> rfl
    · have hL2 : L.leafSize = 2 := by omega
      have hR2 : R.leafSize = 2 := by omega
      have hMiss : ∀ (F : B2Form 3), F.leafSize = 2 → ∃ a : Fin 3, F.occCount a = 0 := fun F hF => by
        have hs := B2Form.sum_occCount_eq_leafSize F
        rw [finSum_fin3] at hs
        by_cases h0 : F.occCount 0 = 0
        · exact ⟨0, h0⟩
        · by_cases h1' : F.occCount 1 = 0
          · exact ⟨1, h1'⟩
          · exact ⟨2, by omega⟩
      rcases hMiss L hL2 with ⟨a, hLa⟩
      rcases hMiss R hR2 with ⟨b, hRb⟩
      have hab : a ≠ b := by
        intro h; subst h
        have := hocc a; have := hall a; omega
      rcases fin3_other_two a with ⟨b', c', hab', hac', hbc', hcov⟩
      have hThird : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
        by_cases hbb : b = b'
        · subst hbb; exact ⟨c', hac', hbc'⟩
        · have hbcEq : b = c' := by rcases hcov b with h | h | h <;> simp_all
          subst hbcEq; exact ⟨b', hab', Ne.symm hbc'⟩
      rcases hThird with ⟨c, hac, hbc⟩
      let u0 (yb : Bool) : Bool := L.eval (assign3 a false b yb c false)
      let v0 (xa : Bool) : Bool := R.eval (assign3 a xa b false c false)
      let u1 (yb : Bool) : Bool := L.eval (assign3 a false b yb c true)
      let v1 (xa : Bool) : Bool := R.eval (assign3 a xa b false c true)
      refine no_single_op_and_or op u0 v0 u1 v1 ?_ ?_
      · intro xa yb
        have hLeq : L.eval (assign3 a false b yb c false) = L.eval (assign3 a xa b yb c false) :=
          b2Form_eval_indep_of_occCount_zero L a hLa _ _ (fun j hj => by simp [assign3, hj])
        have hReq : R.eval (assign3 a xa b false c false) = R.eval (assign3 a xa b yb c false) :=
          b2Form_eval_indep_of_occCount_zero R b hRb _ _ (fun j hj => by simp [assign3, hj])
        change op (L.eval (assign3 a false b yb c false)) (R.eval (assign3 a xa b false c false)) = _
        rw [hLeq, hReq, ← hev, hφ']
        simp only [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc]
        cases xa <;> cases yb <;> rfl
      · intro xa yb
        have hLeq : L.eval (assign3 a false b yb c true) = L.eval (assign3 a xa b yb c true) :=
          b2Form_eval_indep_of_occCount_zero L a hLa _ _ (fun j hj => by simp [assign3, hj])
        have hReq : R.eval (assign3 a xa b false c true) = R.eval (assign3 a xa b yb c true) :=
          b2Form_eval_indep_of_occCount_zero R b hRb _ _ (fun j hj => by simp [assign3, hj])
        change op (L.eval (assign3 a false b yb c true)) (R.eval (assign3 a xa b false c true)) = _
        rw [hLeq, hReq, ← hev, hφ']
        simp only [majFn, evalSym, majSpectrum, assign3_hammingWeight hab hac hbc]
        cases xa <;> cases yb <;> rfl

/-- **Exact Small-`n` Witness (`PARITY_4`):** `L_{B2}^*(PARITY_4) = 4`. -/
theorem parity4_exact_b2_formula_size : IsMinB2FormulaSize (parityFn 4) 4 :=
  parity_exact_b2_size 4

end PNP.FMP82SymmetricFormulaLBTheorem
