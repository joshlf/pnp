/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKZModularApproximateCountingCore
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Relativized Toda Collapse and Flat `MOD_p` Normal Form in Bounded Arithmetic (`BKZ`)

This module formalizes the bounded-arithmetic collapse theorem of Buss–Kołodziejczyk–Zdanowski
(*Collapsing Modular Counting in Bounded Arithmetic and Constant Depth Propositional Proofs*,
*Trans. AMS* 367(11):7517–7563, 2015) together with Toda's modulus-amplifying polynomials
(Toda, *SIAM J. Comput.* 20(5):865–877, 1991), building directly on
`PNP.BKZModularApproximateCountingCore`:

1. **Section 1 — Toda's Modulus-Amplifying Polynomials `P_k(x)` & Fermat's Little Theorem:**
   - Defines `todaStepPoly := 3 X² - 2 X³ ∈ ℤ[X]` and its `k`-fold composition `todaPoly k`.
   - Proves exact degree bound `(todaPoly k).natDegree ≤ 3 ^ k` (`todaPoly_natDegree_le`) and
     quadratic modulus amplification `m ∣ x → m ^ (2 ^ k) ∣ (todaPoly k).eval x` and
     `m ∣ (x - 1) → m ^ (2 ^ k) ∣ ((todaPoly k).eval x - 1)`.
   - Combines `todaPoly` with Fermat's Little Theorem over `ℤ` (`int_fermat_indicator_modP`) to
     prove the **Toda Sum-of-`MOD_p` Modulus Amplification Theorem**
     (`bkz_toda_sum_modP_amplification`, `bkz_toda_exact_count_zmod_pow`): a sum of `N` `MOD_p`
     indicators lifts to an exact count modulo `p ^ (2 ^ t)` at polynomial degree `≤ (p - 1) * 3 ^ t`.
2. **Section 2 — Flat Depth-`2` `MOD_p ∘ AND_{≤ D}` Compiler & Exact Nested `MOD_p` Elimination:**
   - Constructs a computable enumerator `finSubsetsLe n D` of all subsets `S ⊆ Fin n` with
     `S.card ≤ D`, proving the elementary combinatorial size bound
     `(finSubsetsLe n D).length ≤ (n + 1) ^ D` (`finSubsetsLe_length_le_pow`).
   - Compiles any degree-`≤ D` `MultilinearPoly (ZMod p) n` into a concrete `AC0ModPCircuit p n`
     `polyToFlatModPCircuit hp r₀ D P` of **depth `≤ 2`** (a single `modPGate` over `bigAnd`
     terms of fan-in `≤ D`), proving exact Boolean evaluation (`polyToFlatModPCircuit_eval`) and
     size `≤ 1 + p * (D + 1) * (n + 1) ^ D` (`polyToFlatModPCircuit_size_le`).
   - Proves **Exact Nested `MOD_p` Elimination (`bkz_nested_modP_collapse`)**: every pure nested
     `MOD_p` circuit (`IsPureModPCircuit C`) of depth `d` collapses deterministically with **zero
     error** to a single flat depth-`≤ 2` `MOD_p ∘ AND_{≤ (p - 1) ^ d}` circuit.
3. **Section 3 — Collapsing Bounded-Depth Alternating `∃`/`∀`/`MOD_p` (`Σ^B_0[p]`) Formulas:**
   - Combines `randCircuitPoly` (from `PNP.BKZModularApproximateCountingCore`) with
     `polyToFlatModPCircuit` to construct `flatRandCircuit`, proving that *every* `AC0ModPCircuit`
     of depth `d` and size `S` (and every `SigmaB0ModPForm p` via `pwTranslateModP`) collapses to a
     probabilistic depth-`≤ 2` flat `MOD_p ∘ AND_{≤ (r * (p - 1)) ^ d}` normal form with pointwise
     error `≤ S / p ^ r` (`bkz_circuit_prob_flat_collapse`, `bkz_sigmaB0ModP_prob_flat_collapse`),
     derandomizing to exact deterministic equality on any finite domain `X` with `S * |X| < p ^ r`
     (`bkz_sigmaB0ModP_exact_on_domain`).
   - Proves the **Relativized Toda Alternating `∃`/`∀`-to-`MOD_p` Collapse**
     (`bkz_toda_existential_to_modP_collapse`, `bkz_toda_universal_to_modP_collapse`): using
     Valiant–Vazirani isolation over `ZMod p`, any bounded existential (resp. universal) quantifier
     reduces with zero false positives (resp. zero false negatives) and one-sided error
     `≤ ((4 * p - 1) / (4 * p)) ^ t` to `t` single `MOD_p` tests.
4. **Section 4 — Unified Bounded-Arithmetic Collapse Synthesis (`bkz_toda_bounded_arith_synthesis`):**
   - Bundles Toda modulus amplification, exact nested `MOD_p` elimination, probabilistic and
     finite-domain deterministic flat `MOD_p` normal form for `Σ^B_0[p]`, and compatibility with
     `BKZArithProof p`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKZTodaCollapseBoundedArith

open scoped BigOperators
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.BKZModularApproximateCountingCore

/-! ## Section 1: Toda's Modulus-Amplifying Polynomials `P_k(x)` & Fermat's Little Theorem -/

/-- Toda's base modulus-amplifying polynomial `P(X) = 3 X² - 2 X³ ∈ ℤ[X]`, which lifts
congruences modulo `m` on `{0, 1}` to congruences modulo `m²`. -/
noncomputable def todaStepPoly : Polynomial ℤ :=
  Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X ^ 3

/-- Evaluation of `todaStepPoly` at `x : ℤ`. -/
@[simp] theorem todaStepPoly_eval (x : ℤ) :
    todaStepPoly.eval x = 3 * x ^ 2 - 2 * x ^ 3 := by
  simp [todaStepPoly]

/-- `todaStepPoly` has degree at most `3`. -/
theorem todaStepPoly_natDegree_le : todaStepPoly.natDegree ≤ 3 := by
  dsimp only [todaStepPoly]
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    simp [Polynomial.natDegree_X_pow]
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    simp [Polynomial.natDegree_X_pow]

/-- `k`-fold iterated Toda polynomial `todaPoly k : Polynomial ℤ` amplifying modulus `m` to
`m ^ (2 ^ k)`. -/
noncomputable def todaPoly : Nat → Polynomial ℤ
  | 0 => Polynomial.X
  | k + 1 => todaStepPoly.comp (todaPoly k)

/-- Explicit degree bound `(todaPoly k).natDegree ≤ 3 ^ k`. -/
theorem todaPoly_natDegree_le : ∀ k : Nat, (todaPoly k).natDegree ≤ 3 ^ k
  | 0 => by simp [todaPoly]
  | k + 1 => by
      dsimp only [todaPoly]
      calc (todaStepPoly.comp (todaPoly k)).natDegree
            ≤ todaStepPoly.natDegree * (todaPoly k).natDegree := Polynomial.natDegree_comp_le
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul todaStepPoly_natDegree_le (todaPoly_natDegree_le k)
        _ = 3 ^ (k + 1) := by rw [pow_succ']

/-- Single-step quadratic amplification around `0`: `m ∣ x → m² ∣ todaStepPoly.eval x`. -/
theorem todaStepPoly_eval_dvd_zero {m x : ℤ} (h : m ∣ x) :
    m ^ 2 ∣ todaStepPoly.eval x := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨q ^ 2 * (3 - 2 * m * q), ?_⟩
  rw [todaStepPoly_eval]
  ring

/-- Single-step quadratic amplification around `1`: `m ∣ (x - 1) → m² ∣ (todaStepPoly.eval x - 1)`. -/
theorem todaStepPoly_eval_dvd_one {m x : ℤ} (h : m ∣ (x - 1)) :
    m ^ 2 ∣ (todaStepPoly.eval x - 1) := by
  obtain ⟨q, hq⟩ := h
  have hx : x = 1 + m * q := by linarith
  refine ⟨-q ^ 2 * (3 + 2 * m * q), ?_⟩
  rw [todaStepPoly_eval, hx]
  ring

/-- **Iterated Toda Amplification at `0` (`todaPoly_eval_dvd_zero`):**
if `m ∣ x`, then `m ^ (2 ^ k) ∣ (todaPoly k).eval x`. -/
theorem todaPoly_eval_dvd_zero (m x : ℤ) (h : m ∣ x) :
    ∀ k : Nat, m ^ (2 ^ k) ∣ (todaPoly k).eval x
  | 0 => by simpa [todaPoly] using h
  | k + 1 => by
      dsimp only [todaPoly]
      rw [Polynomial.eval_comp]
      have hstep := todaStepPoly_eval_dvd_zero (todaPoly_eval_dvd_zero m x h k)
      have hexp : (m ^ (2 ^ k)) ^ 2 = m ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rwa [hexp] at hstep

/-- **Iterated Toda Amplification at `1` (`todaPoly_eval_dvd_one`):**
if `m ∣ (x - 1)`, then `m ^ (2 ^ k) ∣ ((todaPoly k).eval x - 1)`. -/
theorem todaPoly_eval_dvd_one (m x : ℤ) (h : m ∣ (x - 1)) :
    ∀ k : Nat, m ^ (2 ^ k) ∣ ((todaPoly k).eval x - 1)
  | 0 => by simpa [todaPoly] using h
  | k + 1 => by
      dsimp only [todaPoly]
      rw [Polynomial.eval_comp]
      have hstep := todaStepPoly_eval_dvd_one (todaPoly_eval_dvd_one m x h k)
      have hexp : (m ^ (2 ^ k)) ^ 2 = m ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rwa [hexp] at hstep

/-- **Fermat's Little Theorem Indicator over `ℤ` (`int_fermat_indicator_modP`):**
for any prime `p` and integer `s`, the polynomial value `1 - s ^ (p - 1)` is congruent to `1`
modulo `p` if `p ∣ s` and congruent to `0` modulo `p` if `¬ p ∣ s`. -/
theorem int_fermat_indicator_modP {p : Nat} [Fact p.Prime] (s : ℤ) :
    ((p : ℤ) ∣ s → (p : ℤ) ∣ ((1 - s ^ (p - 1)) - 1)) ∧
    (¬ (p : ℤ) ∣ s → (p : ℤ) ∣ (1 - s ^ (p - 1))) := by
  have hp1 : p - 1 ≠ 0 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  constructor
  · intro hdiv
    have hpow : (p : ℤ) ∣ s ^ (p - 1) := dvd_pow hdiv hp1
    have hneg : (1 - s ^ (p - 1)) - 1 = -(s ^ (p - 1)) := by ring
    rw [hneg]
    exact dvd_neg.mpr hpow
  · intro hndiv
    have hnz : (s : ZMod p) ≠ 0 := by
      intro h0
      exact hndiv ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h0)
    have hferm : (s : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnz
    have hz : ((1 - s ^ (p - 1) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hferm, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - s ^ (p - 1)) p).mp hz

/-- **Toda Sum-of-`MOD_p` Modulus Amplification Theorem (`bkz_toda_sum_modP_amplification`):**
for any prime `p`, integer family `s : Fin N → ℤ`, and amplification depth `t`, the sum
`∑ i, (todaPoly t).eval (1 - (s i) ^ (p - 1))` equals the exact count `#{i | p ∣ s i}` modulo
`p ^ (2 ^ t)`. -/
theorem bkz_toda_sum_modP_amplification {p : Nat} [Fact p.Prime] {N : Nat}
    (s : Fin N → ℤ) (t : Nat) :
    ((p : ℤ) ^ (2 ^ t)) ∣
      ((∑ i : Fin N, (todaPoly t).eval (1 - (s i) ^ (p - 1))) -
        ((Finset.univ.filter fun i : Fin N => (p : ℤ) ∣ s i).card : ℤ)) := by
  classical
  have hcard : ((Finset.univ.filter fun i : Fin N => (p : ℤ) ∣ s i).card : ℤ) =
      ∑ i : Fin N, if (p : ℤ) ∣ s i then (1 : ℤ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcard, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  by_cases hd : (p : ℤ) ∣ s i
  · simp only [hd, ↓reduceIte]
    exact todaPoly_eval_dvd_one (p : ℤ) (1 - (s i) ^ (p - 1))
      ((int_fermat_indicator_modP (p := p) (s i)).1 hd) t
  · simp only [hd, ↓reduceIte, sub_zero]
    exact todaPoly_eval_dvd_zero (p : ℤ) (1 - (s i) ^ (p - 1))
      ((int_fermat_indicator_modP (p := p) (s i)).2 hd) t

/-- Exact `ZMod (p ^ (2 ^ t))` congruence form of `bkz_toda_sum_modP_amplification`: when
`N < p ^ (2 ^ t)`, this single modular sum recovers the exact count `#{i | p ∣ s i}`. -/
theorem bkz_toda_exact_count_zmod_pow {p : Nat} [Fact p.Prime] {N : Nat}
    (s : Fin N → ℤ) (t : Nat) :
    (∑ i : Fin N, (((todaPoly t).eval (1 - (s i) ^ (p - 1)) : ℤ) : ZMod (p ^ (2 ^ t)))) =
      ((Finset.univ.filter fun i : Fin N => (p : ℤ) ∣ s i).card : ZMod (p ^ (2 ^ t))) := by
  have hdvd := bkz_toda_sum_modP_amplification (p := p) s t
  have hcast : ((p ^ (2 ^ t) : Nat) : ℤ) = (p : ℤ) ^ (2 ^ t) := by push_cast; rfl
  rw [← hcast] at hdvd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (2 ^ t))).mpr hdvd
  push_cast at hz
  exact sub_eq_zero.mp hz

/-! ## Section 2: Flat Depth-`2` `MOD_p ∘ AND_{≤ D}` Compiler & Exact Nested `MOD_p` Elimination -/

/-- Deterministic conjunction circuit `⋀_{i ∈ S} x_i` over `AC0ModPCircuit p n`. -/
def monomialConjCircuit {p n : Nat} (S : Finset (Fin n)) : AC0ModPCircuit p n :=
  .bigAnd (((List.finRange n).filter (fun i => decide (i ∈ S))).map AC0ModPCircuit.var)

/-- Length of the filtered variable list of `S : Finset (Fin n)` equals `S.card`. -/
theorem filter_finRange_length {n : Nat} (S : Finset (Fin n)) :
    ((List.finRange n).filter (fun i => decide (i ∈ S))).length = S.card := by
  have hnodup : ((List.finRange n).filter (fun i => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange n).filter _
  have htoFinset : ((List.finRange n).filter (fun i => decide (i ∈ S))).toFinset = S := by
    ext i
    simp [List.mem_finRange]
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset]

/-- `monomialConjCircuit S` has circuit depth `1`. -/
theorem monomialConjCircuit_depth {p n : Nat} (S : Finset (Fin n)) :
    (monomialConjCircuit (p := p) S).depth = 1 := by
  dsimp only [monomialConjCircuit, AC0ModPCircuit.depth]
  have h0 : AC0ModPCircuit.depth.listMaxDepth
      (((List.finRange n).filter (fun i => decide (i ∈ S))).map (AC0ModPCircuit.var (p := p))) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply AC0ModPCircuit.listMaxDepth_le 0
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    rfl
  rw [h0]

/-- `monomialConjCircuit S` has circuit size `S.card + 1`. -/
theorem monomialConjCircuit_size {p n : Nat} (S : Finset (Fin n)) :
    (monomialConjCircuit (p := p) S).size = S.card + 1 := by
  dsimp only [monomialConjCircuit, AC0ModPCircuit.size]
  have hsum : ∀ xs : List (Fin n),
      AC0ModPCircuit.size.listSumSize (xs.map (AC0ModPCircuit.var (p := p))) = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, ih,
          List.length_cons]
        omega
  rw [hsum, filter_finRange_length]
  omega

/-- Exact Boolean evaluation of `monomialConjCircuit S`: evaluates to `true` iff `∀ i ∈ S, x i = true`,
matching the Boolean monomial product `∏ i ∈ S, boolVecToRing x i`. -/
theorem monomialConjCircuit_eval {p n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (monomialConjCircuit (p := p) S).eval x = decide (∀ i ∈ S, x i = true) := by
  dsimp only [monomialConjCircuit, AC0ModPCircuit.eval]
  rw [AC0ModPCircuit.evalListAll_eq, List.all_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Function.comp_def, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, AC0ModPCircuit.eval]

/-- Indicator product identity: over any commutative ring `R`, `∏ i ∈ S, boolVecToRing x i` equals
`boolToRing (monomialConjCircuit S).eval x`. -/
theorem prod_boolVecToRing_eq_monomialConj {R : Type*} [CommRing R] {p n : Nat}
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) x i) =
      MultilinearPoly.boolToRing (R := R) ((monomialConjCircuit (p := p) S).eval x) := by
  rw [monomialConjCircuit_eval]
  by_cases hall : ∀ i ∈ S, x i = true
  · have hdec : decide (∀ i ∈ S, x i = true) = true := decide_eq_true hall
    rw [hdec]
    simp only [MultilinearPoly.boolToRing, ↓reduceIte]
    exact Finset.prod_eq_one fun i hi => by
      simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hall i hi]
  · have hdec : decide (∀ i ∈ S, x i = true) = false := decide_eq_false hall
    rw [hdec]
    simp only [MultilinearPoly.boolToRing, Bool.false_eq_true, ↓reduceIte]
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hf : x i = false := Bool.eq_false_iff.mpr hne
    exact Finset.prod_eq_zero hi (by
      simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hf])

/-- Computable duplicate-free enumeration `finSubsetsLe n D` of all subsets `S : Finset (Fin n)`
with `S.card ≤ D`. -/
def finSubsetsLe : (n D : Nat) → List (Finset (Fin n))
  | 0, _ => [∅]
  | _ + 1, 0 => [∅]
  | n + 1, D + 1 =>
      (finSubsetsLe n (D + 1)).map (fun S => S.map ⟨Fin.succ, Fin.succ_injective n⟩) ++
      (finSubsetsLe n D).map (fun S => insert 0 (S.map ⟨Fin.succ, Fin.succ_injective n⟩))

/-- Membership characterization: `S ∈ finSubsetsLe n D ↔ S.card ≤ D`. -/
theorem mem_finSubsetsLe : ∀ (n D : Nat) (S : Finset (Fin n)),
    S ∈ finSubsetsLe n D ↔ S.card ≤ D
  | 0, D, S => by
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simp [finSubsetsLe]
  | n + 1, 0, S => by
      simp [finSubsetsLe, Finset.card_eq_zero]
  | n + 1, D + 1, S => by
      dsimp only [finSubsetsLe]
      rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
        · rw [Finset.card_map]
          exact (mem_finSubsetsLe n (D + 1) T).mp hT
        · have hnot : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
            simp
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          exact Nat.succ_le_succ ((mem_finSubsetsLe n D T).mp hT)
      · intro hcard
        by_cases h0 : (0 : Fin (n + 1)) ∈ S
        · right
          let T : Finset (Fin n) := Finset.univ.filter fun j => j.succ ∈ S
          have hT_eq : insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩) = S := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j
              simp [T, Fin.succ_ne_zero]
          have hT_card : T.card ≤ D := by
            have hnot : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
            have hc : (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)).card = T.card + 1 := by
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
            rw [hT_eq] at hc
            omega
          exact ⟨T, (mem_finSubsetsLe n D T).mpr hT_card, hT_eq⟩
        · left
          let T : Finset (Fin n) := Finset.univ.filter fun j => j.succ ∈ S
          have hT_eq : T.map ⟨Fin.succ, Fin.succ_injective n⟩ = S := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j
              simp [T]
          have hT_card : T.card ≤ D + 1 := by
            have hc : (T.map ⟨Fin.succ, Fin.succ_injective n⟩).card = T.card := Finset.card_map _
            rw [hT_eq] at hc
            omega
          exact ⟨T, (mem_finSubsetsLe n (D + 1) T).mpr hT_card, hT_eq⟩

/-- `finSubsetsLe n D` is duplicate-free (`Nodup`). -/
theorem nodup_finSubsetsLe : ∀ (n D : Nat), (finSubsetsLe n D).Nodup
  | 0, _ => by simp [finSubsetsLe]
  | n + 1, 0 => by simp [finSubsetsLe]
  | n + 1, D + 1 => by
      dsimp only [finSubsetsLe]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact (nodup_finSubsetsLe n (D + 1)).map fun A B h => by
          ext j
          have := Finset.ext_iff.mp h (Fin.succ j)
          simpa using this
      · exact (nodup_finSubsetsLe n D).map fun A B h => by
          ext j
          have := Finset.ext_iff.mp h (Fin.succ j)
          simpa [Fin.succ_ne_zero] using this
      · intro a ha b hb heq
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hb
        have h0in : (0 : Fin (n + 1)) ∈ insert 0 (B.map ⟨Fin.succ, Fin.succ_injective n⟩) :=
          Finset.mem_insert_self _ _
        rw [← heq] at h0in
        simp at h0in

/-- Exact length of `finSubsetsLe n D` equals the binomial sum `∑ k ≤ D, C(n, k)`. -/
theorem finSubsetsLe_length_eq (n D : Nat) :
    (finSubsetsLe n D).length = ∑ k ∈ Finset.range (D + 1), Nat.choose n k := by
  have hto : (finSubsetsLe n D).toFinset =
      Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D := by
    ext S
    simp [mem_finSubsetsLe]
  rw [← List.toFinset_card_of_nodup (nodup_finSubsetsLe n D), hto]
  exact MultilinearPoly.dim_multilinear_deg_le n D

/-- **Elementary Degree-`D` Monomial Count Bound (`finSubsetsLe_length_le_pow`):**
`(finSubsetsLe n D).length ≤ (n + 1) ^ D` for all `n, D : Nat`. -/
theorem finSubsetsLe_length_le_pow (n D : Nat) :
    (finSubsetsLe n D).length ≤ (n + 1) ^ D := by
  classical
  have hto : (finSubsetsLe n D).toFinset =
      Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D := by
    ext S
    simp [mem_finSubsetsLe]
  rw [← List.toFinset_card_of_nodup (nodup_finSubsetsLe n D), hto]
  let decode : (Fin D → Option (Fin n)) → Finset (Fin n) :=
    fun f => Finset.univ.biUnion fun i => (f i).toFinset
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D) ⊆
      Finset.univ.image decode := by
    intro S hS
    have hcard : S.card ≤ D := (Finset.mem_filter.mp hS).2
    rw [Finset.mem_image]
    let l := S.toList
    have hlen : l.length = S.card := Finset.length_toList S
    refine ⟨fun i => l[i.val]?, Finset.mem_univ _, ?_⟩
    ext a
    simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def]
    constructor
    · rintro ⟨i, hi⟩
      have hmem : a ∈ l := List.mem_of_getElem? hi
      exact (Finset.mem_toList (s := S)).mp hmem
    · intro ha
      have hmem : a ∈ l := (Finset.mem_toList (s := S)).mpr ha
      obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, by omega⟩, ?_⟩
      rw [List.getElem?_eq_getElem hk, hka]
  calc (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D).card
        ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin D → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ D := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
            Fintype.card_fin]

/-- **Flat Depth-`2` `MOD_p ∘ AND_{≤ D}` Compiler (`polyToFlatModPCircuit`):**
compiles any `MultilinearPoly (ZMod p) n` into a single `modPGate r₀` over `< p` repeated copies
of each monomial conjunction `monomialConjCircuit S` (`|S| ≤ D`). -/
def polyToFlatModPCircuit {p n : Nat} (_hp : 0 < p) (r₀ : Fin p) (D : Nat)
    (P : MultilinearPoly (ZMod p) n) : AC0ModPCircuit p n :=
  .modPGate r₀ ((finSubsetsLe n D).flatMap fun S =>
    List.replicate (P S).val (monomialConjCircuit (p := p) S))

/-- Depth bound: `polyToFlatModPCircuit hp r₀ D P` ALWAYS has depth `≤ 2`. -/
theorem polyToFlatModPCircuit_depth_le {p n : Nat} (hp : 0 < p) (r₀ : Fin p) (D : Nat)
    (P : MultilinearPoly (ZMod p) n) :
    (polyToFlatModPCircuit hp r₀ D P).depth ≤ 2 := by
  dsimp only [polyToFlatModPCircuit, AC0ModPCircuit.depth]
  have h1 : AC0ModPCircuit.depth.listMaxDepth
      ((finSubsetsLe n D).flatMap fun S =>
        List.replicate (P S).val (monomialConjCircuit (p := p) S)) ≤ 1 := by
    apply AC0ModPCircuit.listMaxDepth_le 1
    intro c hc
    obtain ⟨S, _, hrep⟩ := List.mem_flatMap.mp hc
    rw [List.eq_of_mem_replicate hrep, monomialConjCircuit_depth]
  omega

/-- Size bound: `polyToFlatModPCircuit hp r₀ D P` has size `≤ 1 + p * (D + 1) * (n + 1) ^ D`. -/
theorem polyToFlatModPCircuit_size_le {p n : Nat} (hp : 0 < p) (r₀ : Fin p) (D : Nat)
    (P : MultilinearPoly (ZMod p) n) :
    (polyToFlatModPCircuit hp r₀ D P).size ≤ 1 + p * (D + 1) * (n + 1) ^ D := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  dsimp only [polyToFlatModPCircuit, AC0ModPCircuit.size]
  have hflat : ∀ (xs : List (Finset (Fin n))),
      (∀ S ∈ xs, S.card ≤ D) →
      AC0ModPCircuit.size.listSumSize
        (xs.flatMap fun S => List.replicate (P S).val (monomialConjCircuit (p := p) S)) ≤
      xs.length * (p * (D + 1)) := by
    intro xs
    induction xs with
    | nil => intro _; simp [AC0ModPCircuit.size.listSumSize]
    | cons S xs ih =>
        intro hxs
        have hS : S.card ≤ D := hxs S List.mem_cons_self
        have hrest := ih fun T hT => hxs T (List.mem_cons_of_mem _ hT)
        have hsum_app : ∀ (l₁ l₂ : List (AC0ModPCircuit p n)),
            AC0ModPCircuit.size.listSumSize (l₁ ++ l₂) =
            AC0ModPCircuit.size.listSumSize l₁ + AC0ModPCircuit.size.listSumSize l₂ := by
          intro l₁ l₂
          induction l₁ with
          | nil => simp [AC0ModPCircuit.size.listSumSize]
          | cons a as iha =>
              simp only [List.cons_append, AC0ModPCircuit.size.listSumSize, iha, Nat.add_assoc]
        have hrep_sz : ∀ (k : Nat) (c : AC0ModPCircuit p n),
            AC0ModPCircuit.size.listSumSize (List.replicate k c) = k * c.size := by
          intro k c
          induction k with
          | zero => simp [AC0ModPCircuit.size.listSumSize]
          | succ k ihk =>
              simp only [List.replicate_succ, AC0ModPCircuit.size.listSumSize, ihk, Nat.succ_mul]
              omega
        simp only [List.flatMap_cons, hsum_app, hrep_sz, monomialConjCircuit_size, List.length_cons]
        have hval : (P S).val ≤ p := Nat.le_of_lt (ZMod.val_lt (P S))
        have hmul : (P S).val * (S.card + 1) ≤ p * (D + 1) :=
          Nat.mul_le_mul hval (Nat.succ_le_succ hS)
        rw [Nat.succ_mul]
        omega
  have h1 := hflat (finSubsetsLe n D) (fun S hS => (mem_finSubsetsLe n D S).mp hS)
  have h2 := finSubsetsLe_length_le_pow n D
  have h3 : (finSubsetsLe n D).length * (p * (D + 1)) ≤ (n + 1) ^ D * (p * (D + 1)) :=
    Nat.mul_le_mul_right _ h2
  have h4 : (n + 1) ^ D * (p * (D + 1)) = p * (D + 1) * (n + 1) ^ D := by ring
  omega

/-- **Exact Boolean Evaluation of `polyToFlatModPCircuit` (`polyToFlatModPCircuit_eval`):**
for any `P : MultilinearPoly (ZMod p) n` satisfying `P.degLe D`, residue `r₀ : Fin p`, and input
`x : Fin n → Bool`, the flat depth-`≤ 2` circuit `polyToFlatModPCircuit hp r₀ D P` evaluates to
`true` iff `P(x) = r₀` in `ZMod p`. -/
theorem polyToFlatModPCircuit_eval {p n : Nat} (hp : 0 < p) (r₀ : Fin p) (D : Nat)
    (P : MultilinearPoly (ZMod p) n) (hdeg : P.degLe D) (x : Fin n → Bool) :
    (polyToFlatModPCircuit hp r₀ D P).eval x =
      decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = (r₀.val : ZMod p)) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  dsimp only [polyToFlatModPCircuit, AC0ModPCircuit.eval]
  rw [AC0ModPCircuit.evalListCount_eq]
  have hcnt_flat : ∀ xs : List (Finset (Fin n)),
      (xs.flatMap fun S => List.replicate (P S).val (monomialConjCircuit (p := p) S)).countP
        (fun c => c.eval x) =
      (xs.map fun S => if (monomialConjCircuit (p := p) S).eval x then (P S).val else 0).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons S xs ih =>
        simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
        congr 1
        induction (P S).val with
        | zero => simp
        | succ k ihk =>
            simp only [List.replicate_succ, List.countP_cons, ihk]
            cases (monomialConjCircuit (p := p) S).eval x <;> simp
  rw [hcnt_flat]
  have hcast : (((finSubsetsLe n D).map fun S =>
      if (monomialConjCircuit (p := p) S).eval x then (P S).val else 0).sum : ZMod p) =
      MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) := by
    have hsum_list : ∀ xs : List (Finset (Fin n)),
        (((xs.map fun S => if (monomialConjCircuit (p := p) S).eval x then (P S).val else 0).sum : Nat) : ZMod p) =
        (xs.map fun S => P S * MultilinearPoly.boolToRing (R := ZMod p)
          ((monomialConjCircuit (p := p) S).eval x)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons S xs ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
          congr 1
          cases (monomialConjCircuit (p := p) S).eval x
          · simp [MultilinearPoly.boolToRing]
          · simp [MultilinearPoly.boolToRing, ZMod.natCast_zmod_val]
    rw [hsum_list]
    have hnodup := nodup_finSubsetsLe n D
    have hfinset : ((finSubsetsLe n D).map fun S =>
        P S * MultilinearPoly.boolToRing (R := ZMod p) ((monomialConjCircuit (p := p) S).eval x)).sum =
        ∑ S ∈ (finSubsetsLe n D).toFinset,
          P S * MultilinearPoly.boolToRing (R := ZMod p) ((monomialConjCircuit (p := p) S).eval x) := by
      rw [List.sum_toFinset _ hnodup]
    rw [hfinset]
    dsimp only [MultilinearPoly.eval]
    have hto : (finSubsetsLe n D).toFinset =
        Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D := by
      ext S; simp [mem_finSubsetsLe]
    rw [hto]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤ D)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ D),
        P S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := ZMod p) x i = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hgt : D < S.card := Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
      rw [hdeg S hgt, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prod_boolVecToRing_eq_monomialConj (p := p) S x]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← hcast]
  have hiff : ∀ m : Nat, m % p = r₀.val ↔ ((m : ZMod p) = (r₀.val : ZMod p)) := fun m => by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt r₀.isLt]
  exact hiff _

/-- Predicate identifying pure modular-counting circuits built exclusively from variables,
constants, negations, and arbitrary nested `modPGate` layers (no `bigOr`/`bigAnd` gates). -/
inductive IsPureModPCircuit {p n : Nat} : AC0ModPCircuit p n → Prop where
  | var (i : Fin n) : IsPureModPCircuit (.var i)
  | const (b : Bool) : IsPureModPCircuit (.const b)
  | neg {c : AC0ModPCircuit p n} : IsPureModPCircuit c → IsPureModPCircuit (.neg c)
  | modPGate (r : Fin p) {cs : List (AC0ModPCircuit p n)} :
      (∀ c ∈ cs, IsPureModPCircuit c) → IsPureModPCircuit (.modPGate r cs)

/-- **Exact Nested `MOD_p` Elimination (`bkz_nested_modP_collapse`):**
for every prime `p`, every pure nested `MOD_p` circuit `C` of arbitrary depth `d = C.depth`
collapses *deterministically with zero error* to a single flat depth-`≤ 2` `MOD_p ∘ AND_{≤ D}`
circuit `F` with `D = (p - 1) ^ C.depth` and size `≤ 1 + p * (D + 1) * (n + 1) ^ D`. -/
theorem bkz_nested_modP_collapse {p n : Nat} [Fact p.Prime] (C : AC0ModPCircuit p n)
    (hpure : IsPureModPCircuit C) :
    ∃ F : AC0ModPCircuit p n,
      F.depth ≤ 2 ∧
      F.size ≤ 1 + p * ((p - 1) ^ C.depth + 1) * (n + 1) ^ ((p - 1) ^ C.depth) ∧
      ∀ x : Fin n → Bool, F.eval x = C.eval x := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm1 : 1 ≤ p - 1 := by omega
  have hexPoly : ∀ (C : AC0ModPCircuit p n), IsPureModPCircuit C →
      ∃ P : MultilinearPoly (ZMod p) n,
        P.degLe ((p - 1) ^ C.depth) ∧
        ∀ x : Fin n → Bool,
          MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) =
            MultilinearPoly.boolToRing (C.eval x) := by
    intro C hC
    induction hC with
    | var i =>
        refine ⟨MultilinearPoly.var i, ?_, fun x => ?_⟩
        · simpa [AC0ModPCircuit.depth] using MultilinearPoly.degLe_var (R := ZMod p) i
        · simp [AC0ModPCircuit.eval, MultilinearPoly.boolVecToRing]
    | const b =>
        refine ⟨MultilinearPoly.const (MultilinearPoly.boolToRing b),
          MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const _) (Nat.zero_le _),
          fun x => by simp [AC0ModPCircuit.eval]⟩
    | @neg c _ ih =>
        obtain ⟨P, hdeg, hev⟩ := ih
        refine ⟨MultilinearPoly.compl P, hdeg |> MultilinearPoly.degLe_compl, fun x => ?_⟩
        dsimp only [AC0ModPCircuit.eval]
        rw [MultilinearPoly.eval_compl, hev x]
        cases c.eval x <;> simp [MultilinearPoly.boolToRing]
    | @modPGate r₀ cs hcs ih =>
        have hlist : ∀ (l : List (AC0ModPCircuit p n)),
            (∀ c ∈ l, ∃ P : MultilinearPoly (ZMod p) n,
              P.degLe ((p - 1) ^ c.depth) ∧
              ∀ x : Fin n → Bool,
                MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) =
                  MultilinearPoly.boolToRing (c.eval x)) →
            ∃ Ps : List (MultilinearPoly (ZMod p) n),
              ∃ hlen : Ps.length = l.length,
                (∀ P ∈ Ps, P.degLe ((p - 1) ^ AC0ModPCircuit.depth.listMaxDepth l)) ∧
                ∀ (x : Fin n → Bool) (j : Fin Ps.length),
                  MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) =
                    MultilinearPoly.boolToRing ((l[j.val]'(hlen ▸ j.isLt)).eval x) := by
          intro l hl
          induction l with
          | nil =>
              exact ⟨[], rfl, (fun _ h => by cases h), fun _ j => Fin.elim0 j⟩
          | cons a as ihl =>
              obtain ⟨P, hPdeg, hPev⟩ := hl a List.mem_cons_self
              obtain ⟨Ps, hlen, hPsdeg, hPsev⟩ := ihl fun c hc => hl c (List.mem_cons_of_mem _ hc)
              refine ⟨P :: Ps, by simp [hlen], ?_, ?_⟩
              · intro Q hQ
                dsimp only [AC0ModPCircuit.depth.listMaxDepth]
                rcases List.mem_cons.mp hQ with rfl | hQ'
                · exact MultilinearPoly.degLe_mono hPdeg
                    (Nat.pow_le_pow_right hpm1 (Nat.le_max_left _ _))
                · exact MultilinearPoly.degLe_mono (hPsdeg Q hQ')
                    (Nat.pow_le_pow_right hpm1 (Nat.le_max_right _ _))
              · intro x ⟨k, hk⟩
                cases k with
                | zero => exact hPev x
                | succ k =>
                    exact hPsev x ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        obtain ⟨Ps, hlen, hPsdeg, hPsev⟩ := hlist cs ih
        have hmod := modPGate_exact_poly (p := p) r₀ Ps hPsdeg
        have hpow : (p - 1) * (p - 1) ^ AC0ModPCircuit.depth.listMaxDepth cs =
            (p - 1) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
          rw [Nat.add_comm, pow_succ']
        refine ⟨modPGatePoly (p := p) r₀ Ps, hpow ▸ hmod.1, fun x => ?_⟩
        let bs := cs.map (fun c => c.eval x)
        have hblen : bs.length = Ps.length := by simp [bs, hlen]
        have hmatch : ∀ j : Fin Ps.length,
            MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) =
              MultilinearPoly.boolToRing (bs[j.val]'(hblen.symm ▸ j.isLt)) := fun j => by
          simpa [bs] using hPsev x j
        rw [hmod.2.2 x bs hblen hmatch]
        dsimp only [AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListCount_eq]
        have hcnt : bs.countP id = cs.countP (fun c => c.eval x) := by
          simp [bs, List.countP_map]
        rw [hcnt]
  obtain ⟨P, hPdeg, hPev⟩ := hexPoly C hpure
  let r1 : Fin p := ⟨1, hp2⟩
  refine ⟨polyToFlatModPCircuit hp_pos r1 ((p - 1) ^ C.depth) P,
    polyToFlatModPCircuit_depth_le hp_pos r1 _ P,
    polyToFlatModPCircuit_size_le hp_pos r1 _ P, fun x => ?_⟩
  rw [polyToFlatModPCircuit_eval hp_pos r1 _ P hPdeg x, hPev x]
  cases C.eval x
  · have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := zero_ne_one
    simp [r1, MultilinearPoly.boolToRing, h01]
  · simp [r1, MultilinearPoly.boolToRing]

/-! ## Section 3: Collapsing Alternating `∃`/`∀`/`MOD_p` (`Σ^B_0[p]`) Formulas to Flat Normal Form -/

section FlatCollapse

variable {p : Nat} [Fact p.Prime]

/-- Constructive randomized flat depth-`≤ 2` `MOD_p ∘ AND_{≤ D}` circuit approximating `C` under
random seed `ω : CircuitSeed p r C`, with `D = (r * (p - 1)) ^ C.depth`. -/
def flatRandCircuit (r : Nat) {n : Nat} (C : AC0ModPCircuit p n) (ω : CircuitSeed p r C) :
    AC0ModPCircuit p n :=
  polyToFlatModPCircuit (Fact.out : p.Prime).pos ⟨1, (Fact.out : p.Prime).two_le⟩
    ((r * (p - 1)) ^ C.depth) (randCircuitPoly (p := p) r C ω)

/-- **Probabilistic Flat Depth-`2` `MOD_p` Collapse for `AC⁰[p]` Circuits
(`bkz_circuit_prob_flat_collapse`):**
for every prime `p`, error parameter `r ≥ 1`, and `AC0ModPCircuit p n` `C` of depth `d` and size
`S`, every sample `flatRandCircuit r C ω` has depth `≤ 2`, size
`≤ 1 + p * ((r * (p - 1)) ^ d + 1) * (n + 1) ^ ((r * (p - 1)) ^ d)`, and pointwise error at most
`S / p ^ r` on *every* fixed input `x : Fin n → Bool`. -/
theorem bkz_circuit_prob_flat_collapse {r n : Nat} (hr : 1 ≤ r) (C : AC0ModPCircuit p n) :
    (∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
    (∀ ω : CircuitSeed p r C,
      (flatRandCircuit (p := p) r C ω).size ≤
        1 + p * ((r * (p - 1)) ^ C.depth + 1) * (n + 1) ^ ((r * (p - 1)) ^ C.depth)) ∧
    (∀ x : Fin n → Bool,
      p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
        (flatRandCircuit (p := p) r C ω).eval x ≠ C.eval x).card ≤
      C.size * Fintype.card (CircuitSeed p r C)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨fun ω => polyToFlatModPCircuit_depth_le hp_pos ⟨1, hp2⟩ _ _,
    fun ω => polyToFlatModPCircuit_size_le hp_pos ⟨1, hp2⟩ _ _, fun x => ?_⟩
  have hpt := bkz_pointwise_smolensky_prob (p := p) hr C x
  have hsub : (Finset.univ.filter fun ω : CircuitSeed p r C =>
      (flatRandCircuit (p := p) r C ω).eval x ≠ C.eval x) ⊆
      Finset.univ.filter fun ω : CircuitSeed p r C =>
        MultilinearPoly.eval (randCircuitPoly (p := p) r C ω) (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (C.eval x) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdeg := (randCircuitPoly_degLe_and_bool (p := p) hr C ω).1
    have hev := polyToFlatModPCircuit_eval hp_pos ⟨1, hp2⟩ ((r * (p - 1)) ^ C.depth)
      (randCircuitPoly (p := p) r C ω) hdeg x
    intro heq
    apply hω.2
    dsimp only [flatRandCircuit]
    rw [hev, heq]
    cases C.eval x
    · have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := zero_ne_one
      simp [MultilinearPoly.boolToRing, h01]
    · simp [MultilinearPoly.boolToRing]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) hpt

/-- **BKZ Bounded-Arithmetic `Σ^B_0[p]` Probabilistic Flat `MOD_p` Collapse
(`bkz_sigmaB0ModP_prob_flat_collapse`):**
for any prime `p`, any bounded-depth alternating `∃`/`∀`/`MOD_p` formula `φ : SigmaB0ModPForm p`
of quantifier depth `d = φ.qdepth` and size exponent `e = φ.sizeExp`, any input length `n`, any
bound `B ≥ n + 2` bounding the number environment `ρ`, and any error parameter `r ≥ 1`, the
Paris–Wilkie circuit `C = pwTranslateModP hp n ρ φ` collapses to a probabilistic flat depth-`≤ 2`
`MOD_p ∘ AND_{≤ D}` normal form (`D = (r * (p - 1)) ^ d`) with explicit size and pointwise error
`≤ B ^ e / p ^ r` on every word `w` of length `n`. -/
theorem bkz_sigmaB0ModP_prob_flat_collapse {r n B : Nat} (hr : 1 ≤ r) (hB : n + 2 ≤ B)
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B) (φ : SigmaB0ModPForm p) :
    let C := pwTranslateModP (Fact.out : p.Prime).pos n ρ φ
    let D := (r * (p - 1)) ^ φ.qdepth
    (∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
    (∀ ω : CircuitSeed p r C,
      (flatRandCircuit (p := p) r C ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
    (∀ (w : Word) (hw : w.length = n),
      p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
        (flatRandCircuit (p := p) r C ω).eval (wordToFin w hw) ≠
          satSigmaB0ModP ρ (singleStr w) φ).card ≤
      B ^ φ.sizeExp * Fintype.card (CircuitSeed p r C)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hbase : 1 ≤ r * (p - 1) :=
    Nat.mul_pos hr (Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le)
  let C := pwTranslateModP hp_pos n ρ φ
  have hdepth : C.depth ≤ φ.qdepth := pwTranslateModP_depth_le hp_pos n φ ρ
  have hsize : C.size ≤ B ^ φ.sizeExp := pwTranslateModP_size_le_pow hp_pos n φ B hB ρ hρ
  have hDle : (r * (p - 1)) ^ C.depth ≤ (r * (p - 1)) ^ φ.qdepth :=
    Nat.pow_le_pow_right hbase hdepth
  have hcol := bkz_circuit_prob_flat_collapse (p := p) hr C
  refine ⟨hcol.1, fun ω => ?_, fun w hw => ?_⟩
  · have hsz := hcol.2.1 ω
    have hpow : (n + 1) ^ ((r * (p - 1)) ^ C.depth) ≤ (n + 1) ^ ((r * (p - 1)) ^ φ.qdepth) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) hDle
    have hmul : p * ((r * (p - 1)) ^ C.depth + 1) * (n + 1) ^ ((r * (p - 1)) ^ C.depth) ≤
        p * ((r * (p - 1)) ^ φ.qdepth + 1) * (n + 1) ^ ((r * (p - 1)) ^ φ.qdepth) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left p (Nat.succ_le_succ hDle)) hpow
    exact Nat.le_trans hsz (Nat.add_le_add_left hmul 1)
  · have hev := eval_pwTranslateModP hp_pos n w hw φ ρ
    have hpt := hcol.2.2 (wordToFin w hw)
    rw [hev] at hpt
    exact Nat.le_trans hpt (Nat.mul_le_mul_right _ hsize)

/-- **Deterministic Finite-Domain Flat `MOD_p` Collapse (`bkz_sigmaB0ModP_exact_on_domain`):**
for any `φ : SigmaB0ModPForm p` and finite set of inputs `X : Finset (Fin n → Bool)`, whenever
`(pwTranslateModP hp n ρ φ).size * X.card < p ^ r`, there exists a *single* deterministic flat
depth-`≤ 2` `MOD_p ∘ AND_{≤ D}` circuit `F` agreeing *exactly* with `pwTranslateModP hp n ρ φ` on
every `x ∈ X`. -/
theorem bkz_sigmaB0ModP_exact_on_domain {r n : Nat} (hr : 1 ≤ r) (ρ : Nat → Nat)
    (φ : SigmaB0ModPForm p) (X : Finset (Fin n → Bool))
    (hpr : (pwTranslateModP (Fact.out : p.Prime).pos n ρ φ).size * X.card < p ^ r) :
    ∃ F : AC0ModPCircuit p n,
      F.depth ≤ 2 ∧
      F.size ≤ 1 + p * ((r * (p - 1)) ^ φ.qdepth + 1) * (n + 1) ^ ((r * (p - 1)) ^ φ.qdepth) ∧
      ∀ x ∈ X, F.eval x = (pwTranslateModP (Fact.out : p.Prime).pos n ρ φ).eval x := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ r * (p - 1) := Nat.mul_pos hr (Nat.le_sub_of_add_le hp2)
  let C := pwTranslateModP hp_pos n ρ φ
  have hsum : AC0ModPCircuit.size.listSumSize [C] = C.size := by
    simp [AC0ModPCircuit.size.listSumSize]
  obtain ⟨⟨ω, _⟩, hω⟩ := bkz_exact_seed_on_finite_domain (p := p) hr [C] X (by simpa [hsum] using hpr)
  have hdepth : C.depth ≤ φ.qdepth := pwTranslateModP_depth_le hp_pos n φ ρ
  have hDle : (r * (p - 1)) ^ C.depth ≤ (r * (p - 1)) ^ φ.qdepth :=
    Nat.pow_le_pow_right hbase hdepth
  refine ⟨flatRandCircuit (p := p) r C ω,
    (bkz_circuit_prob_flat_collapse (p := p) hr C).1 ω, ?_, fun x hx => ?_⟩
  · have hsz := (bkz_circuit_prob_flat_collapse (p := p) hr C).2.1 ω
    have hpow : (n + 1) ^ ((r * (p - 1)) ^ C.depth) ≤ (n + 1) ^ ((r * (p - 1)) ^ φ.qdepth) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) hDle
    have hmul : p * ((r * (p - 1)) ^ C.depth + 1) * (n + 1) ^ ((r * (p - 1)) ^ C.depth) ≤
        p * ((r * (p - 1)) ^ φ.qdepth + 1) * (n + 1) ^ ((r * (p - 1)) ^ φ.qdepth) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left p (Nat.succ_le_succ hDle)) hpow
    exact Nat.le_trans hsz (Nat.add_le_add_left hmul 1)
  · have hmatch := hω x hx ⟨0, by simp⟩
    dsimp only [randCircuitPolyAt, randCircuitPolyList] at hmatch
    rw [List.get_eq_getElem] at hmatch
    simp only [List.getElem_cons_zero] at hmatch
    have hdeg := (randCircuitPoly_degLe_and_bool (p := p) hr C ω).1
    have hev := polyToFlatModPCircuit_eval hp_pos ⟨1, hp2⟩ ((r * (p - 1)) ^ C.depth)
      (randCircuitPoly (p := p) r C ω) hdeg x
    dsimp only [flatRandCircuit]
    rw [hev, hmatch]
    cases C.eval x
    · have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := zero_ne_one
      simp [MultilinearPoly.boolToRing, h01]
    · simp [MultilinearPoly.boolToRing]

/-- Single `MOD_p` test on the affine-hashed slice of a predicate `P : (Fin m → ZMod p) → Bool`:
returns `true` iff `#{y | P y = true ∧ h(y) = 0} ≢ 0 (mod p)`. -/
def todaModPTest {m k : Nat} (h : AffineHashSpace p m k) (P : (Fin m → ZMod p) → Bool) : Bool :=
  decide ((Finset.univ.filter fun y : Fin m → ZMod p => P y = true ∧ affineHashEval h y = 0).card % p ≠ 0)

/-- `t`-trial OR-amplified `MOD_p` test over `hs : Fin t → AffineHashSpace p m k`. -/
def todaModPTestAmplified {m k t : Nat} (hs : Fin t → AffineHashSpace p m k)
    (P : (Fin m → ZMod p) → Bool) : Bool :=
  (List.finRange t).any fun i => todaModPTest (p := p) (hs i) P

/-- **Relativized Toda Existential-to-`MOD_p` Collapse (`bkz_toda_existential_to_modP_collapse`):**
for any prime `p` and predicate `P : (Fin m → ZMod p) → Bool`:
1. **Zero false positives:** if `∀ y, P y = false`, then `todaModPTestAmplified hs P = false` for
   *every* dimension `k` and *every* tuple `hs` of affine hashes.
2. **One-sided amplified completeness:** if `∃ y, P y = true`, then there exists a hash dimension
   `k ∈ [1, m + 1]` such that for every `t : Nat`, `todaModPTestAmplified hs P = false` on at most
   a `((4 * p - 1) / (4 * p)) ^ t` fraction of `t`-tuples `hs`. -/
theorem bkz_toda_existential_to_modP_collapse {m : Nat} (P : (Fin m → ZMod p) → Bool) :
    ((∀ y, P y = false) → ∀ (k t : Nat) (hs : Fin t → AffineHashSpace p m k),
      todaModPTestAmplified (p := p) hs P = false) ∧
    ((∃ y, P y = true) → ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧ ∀ t : Nat,
      (4 * p) ^ t * (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
        todaModPTestAmplified (p := p) hs P = false).card ≤
      (4 * p - 1) ^ t * (Fintype.card (AffineHashSpace p m k)) ^ t) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  constructor
  · intro hall k t hs
    dsimp only [todaModPTestAmplified]
    rw [List.any_eq_false]
    intro i _
    dsimp only [todaModPTest]
    have hemp : (Finset.univ.filter fun y : Fin m → ZMod p =>
        P y = true ∧ affineHashEval (hs i) y = 0) = ∅ := by
      ext y; simp [hall y]
    simp [hemp]
  · intro ⟨y₀, hy₀⟩
    let S : Finset (Fin m → ZMod p) := Finset.univ.filter fun y => P y = true
    have hne : S.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
    obtain ⟨k, hk1, hkm, hlo, hhi⟩ := bkz_vv_exists_good_dim (p := p) S hne
    refine ⟨k, hk1, hkm, fun t => ?_⟩
    have hamp := bkz_vv_isolation_amplified (p := p) hk1 S hlo hhi t
    have hsub : (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
        todaModPTestAmplified (p := p) hs P = false) ⊆
        Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
          ∀ i : Fin t, (S.filter fun y => affineHashEval (hs i) y = 0).card ≠ 1 := by
      intro hs hhs
      rw [Finset.mem_filter] at hhs ⊢
      refine ⟨Finset.mem_univ _, fun i h1 => ?_⟩
      have hfalse := hhs.2
      dsimp only [todaModPTestAmplified] at hfalse
      rw [List.any_eq_false] at hfalse
      have hi := hfalse i (List.mem_finRange i)
      dsimp only [todaModPTest] at hi
      have hfilt : (Finset.univ.filter fun y : Fin m → ZMod p =>
          P y = true ∧ affineHashEval (hs i) y = 0) =
          S.filter fun y => affineHashEval (hs i) y = 0 := by
        ext y; simp [S]
      rw [hfilt, h1, Nat.mod_eq_of_lt (by omega : 1 < p)] at hi
      simp at hi
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) hamp

/-- **Relativized Toda Universal-to-`MOD_p` Collapse (`bkz_toda_universal_to_modP_collapse`):**
De Morgan dual of `bkz_toda_existential_to_modP_collapse`, collapsing a bounded universal
quantifier `∀ y, P y = true` to the negation of `todaModPTestAmplified hs (fun y => !P y)` with
zero false negatives and one-sided false-positive error `≤ ((4 * p - 1) / (4 * p)) ^ t`. -/
theorem bkz_toda_universal_to_modP_collapse {m : Nat} (P : (Fin m → ZMod p) → Bool) :
    ((∀ y, P y = true) → ∀ (k t : Nat) (hs : Fin t → AffineHashSpace p m k),
      !(todaModPTestAmplified (p := p) hs (fun y => !P y)) = true) ∧
    ((∃ y, P y = false) → ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧ ∀ t : Nat,
      (4 * p) ^ t * (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
        !(todaModPTestAmplified (p := p) hs (fun y => !P y)) = true).card ≤
      (4 * p - 1) ^ t * (Fintype.card (AffineHashSpace p m k)) ^ t) := by
  have hex := bkz_toda_existential_to_modP_collapse (p := p) (fun y => !P y)
  constructor
  · intro hall k t hs
    have h0 : ∀ y, (!P y) = false := fun y => by simp [hall y]
    rw [hex.1 h0 k t hs]; rfl
  · intro ⟨y₀, hy₀⟩
    have h1 : ∃ y, (!P y) = true := ⟨y₀, by simp [hy₀]⟩
    obtain ⟨k, hk1, hkm, hbd⟩ := hex.2 h1
    refine ⟨k, hk1, hkm, fun t => ?_⟩
    have hfilt : (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
        !(todaModPTestAmplified (p := p) hs (fun y => !P y)) = true) =
        Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
          todaModPTestAmplified (p := p) hs (fun y => !P y) = false := by
      ext hs; simp
    rw [hfilt]
    exact hbd t

end FlatCollapse

/-! ## Section 4: Unified Bounded-Arithmetic Toda Collapse Synthesis -/

/-- **BKZ Relativized Toda Collapse in Bounded Arithmetic (`bkz_toda_bounded_arith_synthesis`):**
unites for every prime `p`:
1. Soundness and consistency of `BKZArithProof p` (`V⁰(p) + sWPHP`),
2. Toda's modulus-amplifying polynomial sum congruence modulo `p ^ (2 ^ t)` at degree `≤ 3 ^ t`,
3. Exact zero-error collapse of arbitrary-depth pure `MOD_p` circuits to flat depth-`≤ 2`
   `MOD_p ∘ AND_{≤ (p - 1) ^ d}`,
4. Probabilistic flat depth-`≤ 2` `MOD_p` normal form for every `Σ^B_0[p]` formula with pointwise
   error `≤ B ^ φ.sizeExp / p ^ r`, and
5. Relativized Toda `∃`/`∀`-to-`MOD_p` collapse via Valiant–Vazirani isolation over `ZMod p`. -/
theorem bkz_toda_bounded_arith_synthesis (p : Nat) [Fact p.Prime] :
    IsEmpty (BKZArithProof p [] []) ∧
    (∀ (N t : Nat) (s : Fin N → ℤ),
      (todaPoly t).natDegree ≤ 3 ^ t ∧
      (∑ i : Fin N, (((todaPoly t).eval (1 - (s i) ^ (p - 1)) : ℤ) : ZMod (p ^ (2 ^ t)))) =
        ((Finset.univ.filter fun i : Fin N => (p : ℤ) ∣ s i).card : ZMod (p ^ (2 ^ t)))) ∧
    (∀ (n : Nat) (C : AC0ModPCircuit p n), IsPureModPCircuit C →
      ∃ F : AC0ModPCircuit p n,
        F.depth ≤ 2 ∧
        F.size ≤ 1 + p * ((p - 1) ^ C.depth + 1) * (n + 1) ^ ((p - 1) ^ C.depth) ∧
        ∀ x : Fin n → Bool, F.eval x = C.eval x) ∧
    (∀ (r n B : Nat), 1 ≤ r → n + 2 ≤ B → ∀ (ρ : Nat → Nat), (∀ y, ρ y ≤ B) →
      ∀ (φ : SigmaB0ModPForm p),
        let C := pwTranslateModP (Fact.out : p.Prime).pos n ρ φ
        let D := (r * (p - 1)) ^ φ.qdepth
        (∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
        (∀ ω : CircuitSeed p r C,
          (flatRandCircuit (p := p) r C ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
        (∀ (w : Word) (hw : w.length = n),
          p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
            (flatRandCircuit (p := p) r C ω).eval (wordToFin w hw) ≠
              satSigmaB0ModP ρ (singleStr w) φ).card ≤
          B ^ φ.sizeExp * Fintype.card (CircuitSeed p r C))) ∧
    (∀ (m : Nat) (P : (Fin m → ZMod p) → Bool),
      ((∀ y, P y = false) → ∀ (k t : Nat) (hs : Fin t → AffineHashSpace p m k),
        todaModPTestAmplified (p := p) hs P = false) ∧
      ((∃ y, P y = true) → ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧ ∀ t : Nat,
        (4 * p) ^ t * (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
          todaModPTestAmplified (p := p) hs P = false).card ≤
        (4 * p - 1) ^ t * (Fintype.card (AffineHashSpace p m k)) ^ t)) :=
  ⟨bkzArith_consistent (Fact.out : p.Prime).pos,
   fun _ t s => ⟨todaPoly_natDegree_le t, bkz_toda_exact_count_zmod_pow (p := p) s t⟩,
   fun _ C hC => bkz_nested_modP_collapse (p := p) C hC,
   fun _ _ _ hr hB ρ hρ φ => bkz_sigmaB0ModP_prob_flat_collapse (p := p) hr hB ρ hρ φ,
   fun _ P => bkz_toda_existential_to_modP_collapse (p := p) P⟩

end PNP.BKZTodaCollapseBoundedArith
