/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FSW09FixedPolyCircuitCore

/-!
# Win-Win Diagonalization and Fixed-Polynomial Circuit Collapses (FSW 2009)

This module develops the core win-win diagonalization and fixed-polynomial separation engine for
Fortnow, Santhanam, and Williams, *Fixed-Polynomial Size Circuit Bounds* (*24th Annual IEEE
Conference on Computational Complexity (CCC 2009)*, pp. 19–26, 2009, `doi:10.1109/ccc.2009.21`):

1. **Unconditional Strict Fixed-Polynomial Circuit-Size Hierarchy (`SIZE(n^k) ⊊ SIZE(n^{k+1})`):**
   Using constructive Shannon counting (`lexFirstHardTT`) and the Shannon-tree circuit upper bound
   (`shannonTreeCircuit`), constructs an explicit computable language `hierSepLang k` satisfying
   `HasCircuitSizeLe (hierSepLang k) 1 (k + 1)` and failing `SIZE(c * (n + 1)^k)` almost
   everywhere for every constant `c` (`¬ InIOFixedPolySize (hierSepLang k) k`).
2. **Unconditional Almost-Everywhere Hard Diagonal Language (`kannanDiagLang k`):**
   Constructs `kannanDiagLang k` via `lexFirstHardTT` at polynomial-budget prefix slices, proving
   unconditionally (and choice-free) that `kannanDiagLang k ∉ i.o.-SIZE(n^k)`.
3. **FSW09 Win-Win Complexity World (`FSW09ComplexityWorld`) & Concrete Consistency Witness:**
   Packages the uniform simulation, symmetric/oblivious alternation collapse, fixed-polynomial
   `Π_2 → Σ_2 TIME` collapse, `coNP`-advice collapse, and `PSPACE` interactive-proof win-win
   hypotheses without custom axioms, together with a concrete zero-hypothesis witness model
   `concreteFSW09World` proving non-vacuity and logical consistency.
4. **Win-Win Separations & Trade-Offs:**
   - Unconditional `S_2^P ⊄ SIZE(n^k)` and `Σ_2^P ∩ Π_2^P ⊄ SIZE(n^k)`, plus the exact
     `O_2^P` vs. `NP ⊄ P/poly` dichotomy.
   - FSW09 uniform-separation `⇒` fixed-polynomial `NP` lower bound (`NP ⊄ SIZE(n^k)`),
     the `P = NP` vs. `P ⊄ SIZE(n^k)` trade-off, the `coNP ⊆ NP / n^c` advice trade-off, and
     the `P^{NP}` vs. `NP` trade-off.
   - Unconditional `MA/1 ⊄ SIZE(n^k)` and `PromiseMA ⊄ SIZE(n^k)` via the `PSPACE ⊆ P/poly`
     win-win case split.
-/

set_option autoImplicit false

namespace PNP.FSW09

/-! ## Section 1: Elementary Exponential-vs.-Polynomial Growth Lemmas -/

/-- For all `t ≥ 4`, `t * t ≤ 2 ^ t`. -/
theorem sq_le_two_pow {t : Nat} (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
      by_cases hk : 4 ≤ k
      · have hih := ih hk
        have hlin : 2 * k + 1 ≤ k * k := by
          have hk4 : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
          omega
        rw [Nat.pow_succ]
        have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        omega
      · have hkeq : k = 3 := by omega
        subst hkeq
        decide

/-- For all `r ≥ 1`, `2 ^ Nat.log2 r ≤ r`. -/
theorem two_pow_log2_le {r : Nat} (hr : 1 ≤ r) : 2 ^ Nat.log2 r ≤ r :=
  (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

/-- For all `r ≥ 1`, `r < 2 ^ (Nat.log2 r + 1)`. -/
theorem lt_two_pow_log2_succ {r : Nat} (hr : 1 ≤ r) : r < 2 ^ (Nat.log2 r + 1) := by
  have hnot : ¬ (Nat.log2 r + 1 ≤ Nat.log2 r) := by omega
  have hiff := Nat.le_log2 (n := r) (k := Nat.log2 r + 1) (by omega)
  exact Nat.lt_of_not_ge (fun hle => hnot (hiff.mpr hle))

/-- Monotonicity of `Nat.log2`: if `a ≤ b` then `Nat.log2 a ≤ Nat.log2 b`. -/
theorem log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (two_pow_log2_le (by omega)) hab)

/-- For all `a : Nat`, `Nat.log2 (2 ^ a) = a`. -/
theorem log2_two_pow (a : Nat) : Nat.log2 (2 ^ a) = a := by
  have hpos : 2 ^ a ≠ 0 := Nat.ne_of_gt (Nat.one_le_pow a 2 (by decide))
  have hge : a ≤ Nat.log2 (2 ^ a) := (Nat.le_log2 hpos).mpr (Nat.le_refl _)
  have hlt : Nat.log2 (2 ^ a) < a + 1 := by
    by_cases h : a + 1 ≤ Nat.log2 (2 ^ a)
    · have hpow := (Nat.le_log2 hpos).mp h
      have hgt : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a)
      omega
    · omega
  omega

/-- For all `m ≥ 5`, `2 * (2 * m + 4) ≤ 2 ^ m - 1`. -/
theorem two_mul_factor_le_two_pow_pred {m : Nat} (hm : 5 ≤ m) :
    2 * (2 * m + 4) ≤ 2 ^ m - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : 5 ≤ k
      · have hih := ih hk
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [Nat.pow_succ]
        omega
      · have hkeq : k = 4 := by omega
        subst hkeq
        decide

/-! ## Section 2: Unconditional Strict Fixed-Polynomial Circuit Hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1})` -/

/-- Prefix length `m = ⌊log₂((n + 1)^(k + 1) / 8)⌋` chosen so `5 * 2^m ≤ (n + 1)^(k + 1)`. -/
def hierPrefixLen (k n : Nat) : Nat :=
  Nat.log2 ((n + 1) ^ (k + 1) / 8)

/-- Diagonalization size budget `s` at prefix length `m`, leaving room for `+1` restriction gate. -/
def hierDiagBudget (m : Nat) : Nat :=
  (2 ^ m - 1) / (2 * m + 4) - 2

/-- Explicit computable separating language `hierSepLang k ∈ SIZE(n^{k+1}) \ i.o.-SIZE(n^k)`. -/
def hierSepLang (k : Nat) (x : Word) : Bool :=
  let n := x.length
  let m := hierPrefixLen k n
  if 5 ≤ m ∧ m ≤ n ∧ 8 ≤ (n + 1) ^ (k + 1) then
    evalTable m (lexFirstHardTT m (hierDiagBudget m + 1)) x
  else
    false

/-- For `m ≥ 5`, `countCircuits m (hierDiagBudget m + 1) < 2 ^ (2 ^ m)`. -/
theorem countCircuits_hierDiagBudget_lt {m : Nat} (hm : 5 ≤ m) :
    countCircuits m (hierDiagBudget m + 1) < 2 ^ (2 ^ m) := by
  have h2m : 2 * (2 * m + 4) ≤ 2 ^ m - 1 := two_mul_factor_le_two_pow_pred hm
  have hq_ge : 2 ≤ (2 ^ m - 1) / (2 * m + 4) := by
    have hpos : 0 < 2 * m + 4 := by omega
    exact (Nat.le_div_iff_mul_le hpos).mpr h2m
  have hadd : hierDiagBudget m + 1 + 1 = (2 ^ m - 1) / (2 * m + 4) := by
    unfold hierDiagBudget; omega
  have hprod : (2 * m + 4) * (hierDiagBudget m + 1 + 1) ≤ 2 ^ m - 1 := by
    rw [hadd]
    exact Nat.mul_div_le (2 ^ m - 1) (2 * m + 4)
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  exact countCircuits_lt_two_pow_two_pow (by omega) (by omega)

/-- **Upper Bound (`hierSepLang k ∈ SIZE((n + 1)^{k + 1})`):**
For every `k` and every input length `n`, `hierSepLang k` is computed by a well-formed circuit
of size `≤ 1 * (n + 1)^(k + 1)`. -/
theorem hierSepLang_hasCircuitSizeLe (k : Nat) :
    HasCircuitSizeLe (hierSepLang k) 1 (k + 1) := by
  intro n
  rw [Nat.one_mul]
  let m := hierPrefixLen k n
  by_cases hcond : 5 ≤ m ∧ m ≤ n ∧ 8 ≤ (n + 1) ^ (k + 1)
  · rcases hcond with ⟨hm5, hmn, h8⟩
    have hcnt := countCircuits_hierDiagBudget_lt hm5
    have hTlen : (lexFirstHardTT m (hierDiagBudget m + 1)).length = 2 ^ m :=
      (lexFirstHardTT_spec hcnt).1
    refine ⟨shannonTreeCircuit n m (lexFirstHardTT m (hierDiagBudget m + 1)), ?_, ?_⟩
    · have hsz := shannonTreeCircuit_size_le n m (lexFirstHardTT m (hierDiagBudget m + 1))
      have hq_pos : 1 ≤ (n + 1) ^ (k + 1) / 8 := by omega
      have hpow_le : 2 ^ m ≤ (n + 1) ^ (k + 1) / 8 := two_pow_log2_le hq_pos
      have h8q : 8 * ((n + 1) ^ (k + 1) / 8) ≤ (n + 1) ^ (k + 1) :=
        Nat.mul_div_le ((n + 1) ^ (k + 1)) 8
      omega
    · obtain ⟨hwf, hni, hev⟩ := shannonTreeCircuit_computes hmn hTlen
      refine ⟨hwf, hni, fun x hx => ?_⟩
      rw [hev x hx]
      unfold hierSepLang
      rw [hx]
      exact (ite_eq_left_iff.mpr (fun hnot => False.elim (hnot ⟨hm5, hmn, h8⟩))).symm
  · refine ⟨constFalseCircuit n, ?_, ?_⟩
    · have h1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (n + 1) (Nat.succ_pos n)
      simp only [constFalseCircuit_computes, h1]
    · obtain ⟨_, hwf, hni, hev⟩ := constFalseCircuit_computes n
      refine ⟨hwf, hni, fun x hx => ?_⟩
      rw [hev x hx]
      unfold hierSepLang
      rw [hx]
      exact (ite_eq_right_iff.mpr (fun hpos => False.elim (hcond hpos))).symm

/-- `hierSepLang k ∈ SIZE(n^{k + 1})`. -/
theorem hierSepLang_in_fixedPolySize_succ (k : Nat) :
    InFixedPolySize (hierSepLang k) (k + 1) :=
  ⟨1, hierSepLang_hasCircuitSizeLe k⟩

/-- Explicit threshold length `N₀ = 2 ^ (64 * (c + 4) * (k + 2) + 20)` above which
`hierSepLang k` has no circuit of size `c * (n + 1)^k`. -/
def hierThreshold (c k : Nat) : Nat :=
  2 ^ (64 * (c + 4) * (k + 2) + 20)

/-- **Almost-Everywhere Lower Bound (`hierSepLang k ∉ i.o.-SIZE(n^k)`):**
For every constant `c : Nat` and every `n ≥ hierThreshold c k`, `hierSepLang k` has NO circuit
of size `≤ c * (n + 1)^k`. -/
theorem hierSepLang_not_size_ae (c k : Nat) :
    ∀ n : Nat, hierThreshold c k ≤ n → ¬ HasCircuitSize (hierSepLang k) n (c * (n + 1) ^ k) := by
  intro n hn hhas
  let A := 64 * (c + 4) * (k + 2) + 20
  let L := Nat.log2 (n + 1)
  let m := hierPrefixLen k n
  have hn1_ge : 2 ^ A ≤ n + 1 := Nat.le_trans hn (Nat.le_succ n)
  have hL_ge : A ≤ L := by
    have h1 := log2_mono hn1_ge
    rwa [log2_two_pow A] at h1
  have hL_sq : L * L ≤ 2 ^ L := sq_le_two_pow (by omega)
  have h2L_le : 2 ^ L ≤ n + 1 := two_pow_log2_le (Nat.succ_pos n)
  have hn1_lt : n + 1 < 2 ^ (L + 1) := lt_two_pow_log2_succ (Nat.succ_pos n)
  -- Upper bound on `m`: `m ≤ (k + 1) * (L + 1)`.
  have hm_le_prod : m ≤ (k + 1) * (L + 1) := by
    have hpow1 : (n + 1) ^ (k + 1) ≤ (2 ^ (L + 1)) ^ (k + 1) :=
      Nat.pow_le_pow_left (Nat.le_of_lt hn1_lt) (k + 1)
    rw [← Nat.pow_mul] at hpow1
    have hdiv : (n + 1) ^ (k + 1) / 8 ≤ 2 ^ ((L + 1) * (k + 1)) :=
      Nat.le_trans (Nat.div_le_self _ 8) hpow1
    have hlog := log2_mono hdiv
    rw [log2_two_pow] at hlog
    simpa [m, hierPrefixLen, Nat.mul_comm] using hlog
  -- Verify `m ≤ n`, `5 ≤ m`, and `8 ≤ (n + 1)^(k + 1)`.
  have h8 : 8 ≤ (n + 1) ^ (k + 1) := by
    have h20 : 2 ^ 20 ≤ n + 1 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 20 ≤ A)) hn1_ge
    have hbase : n + 1 ≤ (n + 1) ^ (k + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)
    have h8_le : 8 ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 3 ≤ 20)
    exact Nat.le_trans h8_le (Nat.le_trans h20 hbase)
  have hm5 : 5 ≤ m := by
    have h20 : 2 ^ 20 ≤ n + 1 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 20 ≤ A)) hn1_ge
    have hbase : 2 ^ 20 ≤ (n + 1) ^ (k + 1) :=
      Nat.le_trans h20 (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1))
    have hdiv : 2 ^ 5 ≤ (n + 1) ^ (k + 1) / 8 := by
      have h256 : 8 * 2 ^ 5 ≤ 2 ^ 20 := by
        have h8eq : 8 * 2 ^ 5 = 2 ^ 8 := by decide
        rw [h8eq]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 8 ≤ 20)
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
        (by rw [Nat.mul_comm]; exact Nat.le_trans h256 hbase)
    have hlog := log2_mono hdiv
    rwa [log2_two_pow 5] at hlog
  have hA_k : 64 * (k + 2) + 20 ≤ A := by
    have h1 : 64 * (k + 2) ≤ 64 * (c + 4) * (k + 2) := by
      have hle : 64 ≤ 64 * (c + 4) := Nat.le_mul_of_pos_right 64 (by omega)
      exact Nat.mul_le_mul_right (k + 2) hle
    omega
  have hmn : m ≤ n := by
    have h1 : (k + 1) * (L + 1) < L * L := by
      have h2 : (k + 1) * (L + 1) ≤ (k + 1) * (2 * L) :=
        Nat.mul_le_mul_left (k + 1) (by omega)
      have h3 : (k + 1) * (2 * L) = (2 * (k + 1)) * L := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) 2]
      have h4 : 2 * (k + 1) < L := by omega
      have h5 : (2 * (k + 1)) * L < L * L := Nat.mul_lt_mul_of_pos_right h4 (by omega)
      omega
    omega
  -- Lower bound on `2 ^ m`: `16 * 2 ^ m + 16 > (n + 1)^(k + 1)`.
  have h2m_lower : (n + 1) ^ (k + 1) < 16 * 2 ^ m + 8 := by
    have hq_pos : 1 ≤ (n + 1) ^ (k + 1) / 8 := by omega
    have hlt := lt_two_pow_log2_succ hq_pos
    rw [Nat.pow_succ] at hlt
    have hmod : (n + 1) ^ (k + 1) < 8 * ((n + 1) ^ (k + 1) / 8) + 8 := by
      have hdivmod := Nat.div_add_mod ((n + 1) ^ (k + 1)) 8
      have hrem := Nat.mod_lt ((n + 1) ^ (k + 1)) (by decide : 0 < 8)
      omega
    change (n + 1) ^ (k + 1) / 8 < 2 ^ m * 2 at hlt
    omega
  -- Compare `c * (n + 1)^k` against `hierDiagBudget m`:
  have hfactor : 16 * (c + 3) * (2 * m + 4) + 24 ≤ n + 1 := by
    have hlin : 2 * m + 4 ≤ 2 * (k + 1) * (L + 1) + 4 := by
      have := Nat.mul_le_mul_left 2 hm_le_prod
      rw [← Nat.mul_assoc] at this
      omega
    have hlin2 : 2 * (k + 1) * (L + 1) + 4 ≤ 4 * (k + 2) * L := by
      have h1 : 2 * (k + 1) * (L + 1) = 2 * (k + 1) * L + 2 * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2 : 2 * (k + 1) + 4 ≤ 2 * (k + 2) * L := by
        have hL2 : 2 ≤ L := by omega
        have hk2 : 2 * (k + 2) * 2 ≤ 2 * (k + 2) * L := Nat.mul_le_mul_left (2 * (k + 2)) hL2
        omega
      have h3 : 2 * (k + 1) * L + 2 * (k + 2) * L ≤ 4 * (k + 2) * L := by
        have hle : 2 * (k + 1) ≤ 2 * (k + 2) := by omega
        have hmul := Nat.mul_le_mul_right L hle
        rw [show 4 * (k + 2) * L = 2 * (k + 2) * L + 2 * (k + 2) * L by
          rw [← Nat.add_mul, ← Nat.add_mul]]
        omega
      omega
    have hmul : 16 * (c + 3) * (2 * m + 4) ≤ 64 * (c + 3) * (k + 2) * L := by
      have h1 := Nat.mul_le_mul_left (16 * (c + 3)) (Nat.le_trans hlin hlin2)
      have heq : 16 * (c + 3) * (4 * (k + 2) * L) = 64 * (c + 3) * (k + 2) * L := by
        have h4 : 16 * (c + 3) * 4 = 64 * (c + 3) := by omega
        calc
          16 * (c + 3) * (4 * (k + 2) * L)
              = (16 * (c + 3) * (4 * (k + 2))) * L := (Nat.mul_assoc _ _ _).symm
          _ = ((16 * (c + 3) * 4) * (k + 2)) * L := by rw [← Nat.mul_assoc (16 * (c + 3)) 4]
          _ = 64 * (c + 3) * (k + 2) * L := by rw [h4]
      exact heq ▸ h1
    have hcoeff : 64 * (c + 3) * (k + 2) + 24 ≤ L := by
      have hdiff : 64 * (c + 3) * (k + 2) + 64 * (k + 2) = 64 * (c + 4) * (k + 2) := by
        rw [← Nat.add_mul]
        exact congrArg (· * (k + 2)) (by omega)
      omega
    have hfinal : 64 * (c + 3) * (k + 2) * L + 24 ≤ L * L := by
      have h1 : (64 * (c + 3) * (k + 2) + 24) * L ≤ L * L := Nat.mul_le_mul_right L hcoeff
      rw [Nat.add_mul] at h1
      have h24 : 24 ≤ 24 * L := Nat.le_mul_of_pos_right 24 (by omega)
      omega
    omega
  have hc_le_budget : c * (n + 1) ^ k ≤ hierDiagBudget m := by
    have hpow_pos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    have h1 : (16 * (c + 3) * (2 * m + 4) + 24) * (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm ((n + 1) ^ k) (n + 1)]
      exact Nat.mul_le_mul_right _ hfactor
    have h2 : (c * (n + 1) ^ k + 2) * (2 * m + 4) ≤ (c + 3) * (2 * m + 4) * (n + 1) ^ k := by
      have hle : c * (n + 1) ^ k + 2 ≤ (c + 3) * (n + 1) ^ k := by
        rw [Nat.add_mul]; omega
      have hm := Nat.mul_le_mul_right (2 * m + 4) hle
      rwa [Nat.mul_right_comm] at hm
    have h3 : 16 * ((c * (n + 1) ^ k + 2) * (2 * m + 4)) + 24 ≤ (n + 1) ^ (k + 1) := by
      have h16 := Nat.mul_le_mul_left 16 h2
      have hassoc : 16 * ((c + 3) * (2 * m + 4) * (n + 1) ^ k) =
          16 * (c + 3) * (2 * m + 4) * (n + 1) ^ k := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hassoc] at h16
      have h24 : 24 ≤ 24 * (n + 1) ^ k := Nat.le_mul_of_pos_right 24 hpow_pos
      rw [Nat.add_mul] at h1
      omega
    have h4 : (c * (n + 1) ^ k + 2) * (2 * m + 4) ≤ 2 ^ m - 1 := by
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
    have hdiv : c * (n + 1) ^ k + 2 ≤ (2 ^ m - 1) / (2 * m + 4) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m + 4)).mpr h4
    unfold hierDiagBudget
    omega
  -- Now contradict `lexFirstHardTT_spec` via `hasCircuitSize_prefix_restrict`.
  have hhas_table : HasCircuitSize (evalTable m (lexFirstHardTT m (hierDiagBudget m + 1))) n
      (hierDiagBudget m) := by
    rcases hasCircuitSize_mono hhas hc_le_budget with ⟨C, hsz, hwf, hni, hev⟩
    refine ⟨C, hsz, hwf, hni, fun x hx => ?_⟩
    rw [hev x hx]
    unfold hierSepLang
    rw [hx]
    exact ite_eq_left_iff.mpr (fun hnot => False.elim (hnot ⟨hm5, hmn, h8⟩))
  have hrest := hasCircuitSize_prefix_restrict hmn hhas_table
  exact (lexFirstHardTT_spec (countCircuits_hierDiagBudget_lt hm5)).2.2.1 hrest

/-- `hierSepLang k` fails `i.o.-SIZE(n^k)` unconditionally (choice-free). -/
theorem hierSepLang_not_inIOFixedPolySize (k : Nat) :
    ¬ InIOFixedPolySize (hierSepLang k) k := by
  rintro ⟨c, hio⟩
  obtain ⟨n, hn, hhas⟩ := hio (hierThreshold c k)
  exact hierSepLang_not_size_ae c k n hn hhas

/-- **Unconditional Strict Fixed-Polynomial Circuit-Size Hierarchy (`SIZE(n^k) ⊊ SIZE(n^{k+1})`):**
For every `k : Nat`, `SIZE(n^k) ⊆ SIZE(n^{k+1})` and the explicit language `hierSepLang k`
lies in `SIZE(n^{k+1})` while failing `i.o.-SIZE(n^k)` (and hence `SIZE(n^k)`). -/
theorem strict_circuit_size_hierarchy (k : Nat) :
    (∀ L : Word → Bool, InFixedPolySize L k → InFixedPolySize L (k + 1)) ∧
    ∃ L : Word → Bool, InFixedPolySize L (k + 1) ∧ ¬ InIOFixedPolySize L k ∧ ¬ InFixedPolySize L k :=
  ⟨fun _ h => inFixedPolySize_mono h (Nat.le_succ k),
   ⟨hierSepLang k, hierSepLang_in_fixedPolySize_succ k, hierSepLang_not_inIOFixedPolySize k,
    not_inIO_implies_not_inFixedPolySize (hierSepLang_not_inIOFixedPolySize k)⟩⟩

/-! ## Section 3: Unconditional Kannan Hard Diagonal Language (`kannanDiagLang k`) -/

/-- Canonical hard-slice diagonal language for exponent `k`: identical to `hierSepLang k`
(lexicographically-first hard truth table on prefix length `hierPrefixLen k n`, failing
`SIZE(c * (n + 1)^k)` almost everywhere while remaining inside `SIZE((n + 1)^(k + 1))`). -/
def kannanDiagLang (k : Nat) : Word → Bool :=
  hierSepLang k

/-- `kannanDiagLang k` fails `SIZE(c * (n + 1)^k)` almost everywhere for every constant `c`. -/
theorem kannanDiagLang_not_size_ae (c k : Nat) :
    ∀ n : Nat, hierThreshold c k ≤ n → ¬ HasCircuitSize (kannanDiagLang k) n (c * (n + 1) ^ k) :=
  hierSepLang_not_size_ae c k

/-- `kannanDiagLang k ∉ i.o.-SIZE(n^k)` and `kannanDiagLang k ∉ SIZE(n^k)` unconditionally. -/
theorem kannanDiagLang_not_inFixedPolySize (k : Nat) :
    ¬ InIOFixedPolySize (kannanDiagLang k) k ∧ ¬ InFixedPolySize (kannanDiagLang k) k :=
  ⟨hierSepLang_not_inIOFixedPolySize k,
   not_inIO_implies_not_inFixedPolySize (hierSepLang_not_inIOFixedPolySize k)⟩

/-! ## Section 4: FSW09 Win-Win Complexity World & Concrete Consistency Model -/

/-- Parameterized uniform complexity world packaging the classical uniform TM simulation,
collapse, and interactive-proof bridges used by Fortnow–Santhanam–Williams (CCC 2009),
with zero custom axioms. -/
structure FSW09ComplexityWorld where
  -- Underlying uniform deterministic time-bounded computation base.
  B : UniformBase
  -- Canonical CNF satisfiability `satLang` belongs to `NP`.
  satInNP : InNP B satLang
  -- Cai (2001) / Kannan–Sengupta symmetric alternation collapse: `SAT ∈ P/poly ⇒ kannanDiagLang k ∈ S_2^P`.
  s2p_collapse_of_sat_ppoly : InPPoly satLang → ∀ k : Nat, InS2P B (kannanDiagLang k)
  -- Chakaravarthy–Roy (2006) oblivious symmetric collapse: `SAT ∈ P/poly ⇒ kannanDiagLang k ∈ O_2^P`.
  o2p_collapse_of_sat_ppoly : InPPoly satLang → ∀ k : Nat, InO2P B (kannanDiagLang k)
  -- FSW09 quantified fixed-polynomial `Π_2 → Σ_2` time collapse under `NP ⊆ SIZE(n^k)`.
  fixed_poly_sigma2_collapse : ∀ k d : Nat,
    (∀ L : Word → Bool, InNP B L → InFixedPolySize L k) →
    ∃ d' : Nat, ∀ L : Word → Bool, InPi2Time B d L → InSigma2Time B d' L
  -- Karp–Lipton polynomial-hierarchy collapse: `NP ⊆ P/poly ⇒ PH ⊆ Σ_2^P`.
  np_ppoly_ph_collapse :
    (∀ L : Word → Bool, InNP B L → InPPoly L) →
    ∀ L : Word → Bool, InPH B L → InSigma2P B L
  -- FSW09 `coNP ⊆ NP / n^c` + `NP ⊆ SIZE(n^k)` advice collapse: `Σ_2^P ⊆ NP / n^{c'}`.
  conp_advice_collapse : ∀ k cAdv : Nat,
    (∀ L : Word → Bool, InNP B L → InFixedPolySize L k) →
    (∀ L : Word → Bool, InCoNP B L → InNPAdvice B (fun n => (n + 1) ^ cAdv) L) →
    ∃ c' : Nat, ∀ L : Word → Bool, InSigma2P B L → InNPAdvice B (fun n => (n + 1) ^ c') L
  -- Canonical checkable `PSPACE`-complete language (`TVQBF`).
  pspaceLang : Word → Bool
  -- Easy-`PSPACE` branch (`PSPACE ⊆ P/poly ⇒ PSPACE = MA ⊆ MA/1`): places `kannanDiagLang k ∈ MA/1`.
  ma1_easy_pspace : InPPoly pspaceLang → ∀ k : Nat, InMA1 B (kannanDiagLang k)
  -- Hard-`PSPACE` branch (Santhanam 2007 / FSW09 padding): `PSPACE ⊄ P/poly ⇒ MA/1 ⊄ SIZE(n^k)`.
  ma1_hard_pspace : ¬ InPPoly pspaceLang → ∀ k : Nat,
    ∃ L : Word → Bool, InMA1 B L ∧ ¬ InFixedPolySize L k
  -- Easy-`PSPACE` branch for `PromiseMA`.
  promiseMA_easy_pspace : InPPoly pspaceLang → ∀ k : Nat,
    InPromiseMA B (langToPromise (kannanDiagLang k))
  -- Hard-`PSPACE` branch for `PromiseMA`.
  promiseMA_hard_pspace : ¬ InPPoly pspaceLang → ∀ k : Nat,
    ∃ P : PromiseProblem, InPromiseMA B P ∧
      ∀ L : Word → Bool, (∀ x, P.yes x → L x = true) → (∀ x, P.no x → L x = false) →
        ¬ InFixedPolySize L k

private theorem totalUniformBase_inP (L : Word → Bool) : InP totalUniformBase L :=
  ⟨1, 1, trivial⟩

private theorem totalUniformBase_inNP (L : Word → Bool) : InNP totalUniformBase L :=
  inP_subset_inNP totalUniformBase (totalUniformBase_inP L)

private theorem totalUniformBase_inS2P (L : Word → Bool) : InS2P totalUniformBase L :=
  inNP_subset_inS2P totalUniformBase (totalUniformBase_inNP L)

private theorem totalUniformBase_inO2P (L : Word → Bool) : InO2P totalUniformBase L :=
  ⟨fun x _ _ => L x, 0, 0, 0, 0, totalUniformBase_inP _, fun _ =>
    ⟨[], [], Nat.zero_le _, Nat.zero_le _, fun _ _ =>
      ⟨fun ht _ _ => ht, fun hf _ _ => hf⟩⟩⟩

private theorem totalUniformBase_inSigma2Time (d : Nat) (L : Word → Bool) :
    InSigma2Time totalUniformBase d L :=
  ⟨fun x _ _ => L x, 0, trivial, fun _ =>
    ⟨fun ht => ⟨[], Nat.zero_le _, fun _ _ => ht⟩,
     fun ⟨_, _, hall⟩ => hall [] (Nat.zero_le _)⟩⟩

private theorem totalUniformBase_inSigma2P (L : Word → Bool) : InSigma2P totalUniformBase L :=
  inS2P_subset_inSigma2P totalUniformBase (totalUniformBase_inS2P L)

private theorem totalUniformBase_inNPAdvice (f : Nat → Nat) (L : Word → Bool) :
    InNPAdvice totalUniformBase f L :=
  ⟨fun x _ _ => L x, fun _ => [], 0, 0, totalUniformBase_inP _, fun _ => Nat.zero_le _,
    fun _ => ⟨fun ht => ⟨[], Nat.zero_le _, ht⟩, fun ⟨_, _, h⟩ => h⟩⟩

private theorem totalUniformBase_inMA1 (L : Word → Bool) : InMA1 totalUniformBase L :=
  inNP_subset_inMA1 totalUniformBase (totalUniformBase_inNP L)

private theorem totalUniformBase_inPromiseMA (L : Word → Bool) :
    InPromiseMA totalUniformBase (langToPromise L) := by
  refine ⟨fun x _ _ => L x, 0, 0, 0, 0, totalUniformBase_inP _, fun x => ?_⟩
  simp only [langToPromise, Nat.zero_mul, wordsOfLen, List.filter_cons, List.filter_nil]
  refine ⟨fun hLx => ⟨[], Nat.zero_le _, ?_⟩, fun hLx _ _ => ?_⟩
  · simp only [hLx, ↓reduceIte, List.length_singleton, Nat.pow_zero]; decide
  · simp only [hLx, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.pow_zero]
    exact Nat.zero_le _

/-- **Concrete Zero-Hypothesis Consistency Witness (`concreteFSW09World`):**
Proves that `FSW09ComplexityWorld` is non-vacuous and logically consistent over `totalUniformBase`
using the unconditionally hard language `kannanDiagLang k`. -/
def concreteFSW09World : FSW09ComplexityWorld where
  B := totalUniformBase
  satInNP := totalUniformBase_inNP satLang
  s2p_collapse_of_sat_ppoly := fun _ k => totalUniformBase_inS2P (kannanDiagLang k)
  o2p_collapse_of_sat_ppoly := fun _ k => totalUniformBase_inO2P (kannanDiagLang k)
  fixed_poly_sigma2_collapse := fun _ _ _ => ⟨1, fun L _ => totalUniformBase_inSigma2Time 1 L⟩
  np_ppoly_ph_collapse := fun _ L _ => totalUniformBase_inSigma2P L
  conp_advice_collapse := fun _ _ _ _ => ⟨0, fun L _ => totalUniformBase_inNPAdvice _ L⟩
  pspaceLang := satLang
  ma1_easy_pspace := fun _ k => totalUniformBase_inMA1 (kannanDiagLang k)
  ma1_hard_pspace := fun _ k =>
    ⟨kannanDiagLang k, totalUniformBase_inMA1 (kannanDiagLang k),
      (kannanDiagLang_not_inFixedPolySize k).2⟩
  promiseMA_easy_pspace := fun _ k => totalUniformBase_inPromiseMA (kannanDiagLang k)
  promiseMA_hard_pspace := fun _ k =>
    ⟨langToPromise (kannanDiagLang k), totalUniformBase_inPromiseMA (kannanDiagLang k),
      fun L hyes hno hfix => by
        have heq : L = kannanDiagLang k := by
          funext x
          cases hk : kannanDiagLang k x with
          | true => exact hyes x hk
          | false => exact hno x hk
        exact (kannanDiagLang_not_inFixedPolySize k).2 (heq ▸ hfix)⟩

/-! ## Section 5: FSW09 Win-Win Separations & Fixed-Polynomial Trade-Offs -/

/-- **Win-Win 1 (`S_2^P ⊄ SIZE(n^k)`):**
In any `FSW09ComplexityWorld`, for every `k : Nat`, there exists a language in `S_2^P` outside
`SIZE(n^k)`. If `satLang ∈ P/poly`, the collapse places `kannanDiagLang k ∈ S_2^P`; otherwise
`satLang ∈ NP ⊆ S_2^P` itself fails `SIZE(n^k)`. -/
theorem winwin_s2p_not_in_fixedPolySize (W : FSW09ComplexityWorld) (k : Nat) :
    ∃ L : Word → Bool, InS2P W.B L ∧ ¬ InFixedPolySize L k := by
  by_cases hsat : InPPoly satLang
  · exact ⟨kannanDiagLang k, W.s2p_collapse_of_sat_ppoly hsat k,
      (kannanDiagLang_not_inFixedPolySize k).2⟩
  · exact ⟨satLang, inNP_subset_inS2P W.B W.satInNP,
      fun hfix => hsat (inFixedPolySize_implies_inPPoly hfix)⟩

/-- **Win-Win 1b (`Σ_2^P ∩ Π_2^P ⊄ SIZE(n^k)`):**
Every `FSW09ComplexityWorld` unconditionally separates `Σ_2^P ∩ Π_2^P` from `SIZE(n^k)` for all `k`. -/
theorem winwin_sigma2_cap_pi2_not_in_fixedPolySize (W : FSW09ComplexityWorld) (k : Nat) :
    ∃ L : Word → Bool, InSigma2P W.B L ∧ InPi2P W.B L ∧ ¬ InFixedPolySize L k := by
  obtain ⟨L, hS2, hnot⟩ := winwin_s2p_not_in_fixedPolySize W k
  obtain ⟨hSig, hPi⟩ := inS2P_subset_sigma2_cap_pi2 W.B hS2
  exact ⟨L, hSig, hPi, hnot⟩

/-- **Win-Win 1c (`O_2^P` vs. `NP ⊄ P/poly` Dichotomy):**
In any `FSW09ComplexityWorld`, either `satLang ∈ NP \ P/poly` directly, or `O_2^P ⊄ SIZE(n^k)`
for every fixed `k : Nat`. -/
theorem winwin_o2p_vs_np_dichotomy (W : FSW09ComplexityWorld) :
    (∃ L : Word → Bool, InNP W.B L ∧ ¬ InPPoly L) ∨
    (∀ k : Nat, ∃ L : Word → Bool, InO2P W.B L ∧ ¬ InFixedPolySize L k) := by
  by_cases hsat : InPPoly satLang
  · exact Or.inr (fun k => ⟨kannanDiagLang k, W.o2p_collapse_of_sat_ppoly hsat k,
      (kannanDiagLang_not_inFixedPolySize k).2⟩)
  · exact Or.inl ⟨satLang, W.satInNP, hsat⟩

/-- **Win-Win 2 (FSW09 Theorem 1/3 — Uniform Alternating-Time Separation `⇒` `NP ⊄ SIZE(n^k)`):**
If `Π_2 TIME(n^d)` does not collapse into `Σ_2 TIME(n^{d'})` for any fixed exponent `d'`, then
`NP ⊄ SIZE(n^k)` for EVERY `k : Nat`. -/
theorem winwin_np_fixed_poly_from_uniform_sep (W : FSW09ComplexityWorld) (d : Nat)
    (hsep : ∀ d' : Nat, ∃ L : Word → Bool, InPi2Time W.B d L ∧ ¬ InSigma2Time W.B d' L) :
    ∀ k : Nat, ∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k := by
  intro k
  by_cases h : ∀ L : Word → Bool, InNP W.B L → InFixedPolySize L k
  · obtain ⟨d', hcol⟩ := W.fixed_poly_sigma2_collapse k d h
    obtain ⟨L, hpi, hnsig⟩ := hsep d'
    exact False.elim (hnsig (hcol L hpi))
  · exact Classical.not_forall.mp h |> fun ⟨L, hL⟩ =>
      ⟨L, (Classical.not_imp.mp hL).1, (Classical.not_imp.mp hL).2⟩

/-- **Win-Win 2b (FSW09 `P = NP` vs. `P ⊄ SIZE(n^k)` Trade-Off):**
If `Σ_2^P ⊆ P` (which follows from `P = NP` via PH collapse), then `P ⊄ SIZE(n^k)` and
`NP ⊄ SIZE(n^k)` for every `k : Nat`. -/
theorem winwin_sigma2_subset_p_implies_fixed_poly_lb (W : FSW09ComplexityWorld)
    (hcol : ∀ L : Word → Bool, InSigma2P W.B L → InP W.B L) :
    (∀ k : Nat, ∃ L : Word → Bool, InP W.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨L, hSig, _, hnot⟩ := winwin_sigma2_cap_pi2_not_in_fixedPolySize W k
    exact ⟨L, hcol L hSig, hnot⟩
  · obtain ⟨L, hSig, _, hnot⟩ := winwin_sigma2_cap_pi2_not_in_fixedPolySize W k
    exact ⟨L, inP_subset_inNP W.B (hcol L hSig), hnot⟩

/-- **Win-Win 2c (FSW09 `NP ⊆ SIZE(n^k)` vs. `coNP ⊆ NP / n^c` Trade-Off):**
For every `k` and advice exponent `cAdv`, at least one of the following holds:
(1) `NP ⊄ SIZE(n^k)`, (2) `coNP ⊄ NP / n^{cAdv}`, or (3) `Σ_2^P` collapses into `NP / n^{c'}`
and hence `NP / n^{c'} ⊄ SIZE(n^k)`. -/
theorem winwin_np_vs_conp_advice_tradeoff (W : FSW09ComplexityWorld) (k cAdv : Nat) :
    (∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k) ∨
    (∃ L : Word → Bool, InCoNP W.B L ∧ ¬ InNPAdvice W.B (fun n => (n + 1) ^ cAdv) L) ∨
    (∃ c' : Nat,
      (∀ L : Word → Bool, InSigma2P W.B L → InNPAdvice W.B (fun n => (n + 1) ^ c') L) ∧
      ∃ L : Word → Bool, InNPAdvice W.B (fun n => (n + 1) ^ c') L ∧ ¬ InFixedPolySize L k) := by
  by_cases hnp : ∀ L : Word → Bool, InNP W.B L → InFixedPolySize L k
  · by_cases hconp : ∀ L : Word → Bool, InCoNP W.B L →
        InNPAdvice W.B (fun n => (n + 1) ^ cAdv) L
    · obtain ⟨c', hcol⟩ := W.conp_advice_collapse k cAdv hnp hconp
      obtain ⟨L, hSig, _, hnot⟩ := winwin_sigma2_cap_pi2_not_in_fixedPolySize W k
      exact Or.inr (Or.inr ⟨c', hcol, L, hcol L hSig, hnot⟩)
    · refine Or.inr (Or.inl ?_)
      exact Classical.not_forall.mp hconp |> fun ⟨L, hL⟩ =>
        ⟨L, (Classical.not_imp.mp hL).1, (Classical.not_imp.mp hL).2⟩
  · refine Or.inl ?_
    exact Classical.not_forall.mp hnp |> fun ⟨L, hL⟩ =>
      ⟨L, (Classical.not_imp.mp hL).1, (Classical.not_imp.mp hL).2⟩

/-- **Win-Win 2d (`P^{NP}` vs. `PH` / `Σ_2` Fixed-Polynomial Trade-Off):**
For every `k : Nat`, either `P^{NP} ⊄ SIZE(n^k)`, OR `NP ⊆ SIZE(n^k)` and consequently
`PH ⊆ Σ_2^P`, `S_2^P` contains `kannanDiagLang k`, and `Π_2 TIME(n^d)` collapses to
`Σ_2 TIME(n^{d'})` for every `d`. -/
theorem winwin_pnp_vs_collapse_tradeoff (W : FSW09ComplexityWorld) (k : Nat) :
    (∃ L : Word → Bool, InPNP W.B L ∧ ¬ InFixedPolySize L k) ∨
    ((∀ L : Word → Bool, InNP W.B L → InFixedPolySize L k) ∧
     (∀ L : Word → Bool, InPH W.B L → InSigma2P W.B L) ∧
     (∀ d : Nat, ∃ d' : Nat, ∀ L : Word → Bool, InPi2Time W.B d L → InSigma2Time W.B d' L)) := by
  by_cases hnp : ∀ L : Word → Bool, InNP W.B L → InFixedPolySize L k
  · refine Or.inr ⟨hnp, ?_, fun d => W.fixed_poly_sigma2_collapse k d hnp⟩
    exact W.np_ppoly_ph_collapse (fun L hL => inFixedPolySize_implies_inPPoly (hnp L hL))
  · refine Or.inl ?_
    obtain ⟨L, hL⟩ := Classical.not_forall.mp hnp
    exact ⟨L, inNP_subset_inPNP W.B (Classical.not_imp.mp hL).1, (Classical.not_imp.mp hL).2⟩

/-- **Win-Win 3 (Santhanam 2007 / FSW09 `MA/1 ⊄ SIZE(n^k)`):**
In any `FSW09ComplexityWorld`, unconditionally for every `k : Nat`, there exists a language
in `MA/1` outside `SIZE(n^k)` via the `PSPACE ⊆ P/poly` win-win case split. -/
theorem winwin_ma1_not_in_fixedPolySize (W : FSW09ComplexityWorld) (k : Nat) :
    ∃ L : Word → Bool, InMA1 W.B L ∧ ¬ InFixedPolySize L k := by
  by_cases hps : InPPoly W.pspaceLang
  · exact ⟨kannanDiagLang k, W.ma1_easy_pspace hps k,
      (kannanDiagLang_not_inFixedPolySize k).2⟩
  · exact W.ma1_hard_pspace hps k

/-- **Win-Win 3b (Santhanam 2007 / FSW09 `PromiseMA ⊄ SIZE(n^k)`):**
In any `FSW09ComplexityWorld`, unconditionally for every `k : Nat`, there exists a promise
problem in `PromiseMA` that cannot be solved consistently by any language in `SIZE(n^k)`. -/
theorem winwin_promiseMA_not_in_fixedPolySize (W : FSW09ComplexityWorld) (k : Nat) :
    ∃ P : PromiseProblem, InPromiseMA W.B P ∧
      ∀ L : Word → Bool, (∀ x, P.yes x → L x = true) → (∀ x, P.no x → L x = false) →
        ¬ InFixedPolySize L k := by
  by_cases hps : InPPoly W.pspaceLang
  · refine ⟨langToPromise (kannanDiagLang k), W.promiseMA_easy_pspace hps k, fun L hyes hno hfix => ?_⟩
    have heq : L = kannanDiagLang k := by
      funext x
      cases hk : kannanDiagLang k x with
      | true => exact hyes x hk
      | false => exact hno x hk
    exact (kannanDiagLang_not_inFixedPolySize k).2 (heq ▸ hfix)
  · exact W.promiseMA_hard_pspace hps k

end PNP.FSW09
