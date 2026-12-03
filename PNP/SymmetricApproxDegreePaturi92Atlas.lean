/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.PaturiMinskyPapertSymCore
import PNP.PaturiMarkovChebyshevDegreeLB
import PNP.PaturiSymmetricApproxDegreeTheorem
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.WilliamsPolynomialMethod

/-!
# Symmetric Approximate Degree Atlas and Published Circuit-Complexity Bridges

This atlas unifies the four pillars of Ramamohan Paturi's characterization of symmetric
approximate polynomial degree (*STOC 1992*, pp. 468–474, `doi:10.1145/129712.129758`) and
connects them to the published circuit-complexity modules in `PNP`:

1. **Vector/Word Bridges:**
   - Converts between `Fin n → Bool` (`PaturiSymApprox`) and `OracleCircuit.Word` (`List.ofFn x`
     and `fun i => lookup w i.val`) as well as big-endian bitmasks `mask < 2 ^ n` via
     `maskToWord n mask`.
   - Proves exact correspondence for `PARITY_n`, `AND_n`, and `OR_n`:
     `parityWord (finToWord x) = parityBoolFn n x`,
     `andAll n mask = andBoolFn n (maskToFin n mask)`, and
     `orAll n mask = orBoolFn n (maskToFin n mask)`.
2. **Unified Four-Pillar Paturi Bundle (`paturi_1992_symmetric_approx_degree_atlas`):**
   - **Pillar 1 (Minsky–Papert 1969):** Exact symmetrization equality
     `approxDeg (evalSym g) ε = univariateApproxDeg g n ε` and exact degree `n`.
   - **Pillar 2 (Bernstein, Markov, Ehlich–Zeller, Coppersmith–Rivlin & Lower Bound):**
     Bernstein's `d · M / √(1 - x²)` inequality, Markov Brothers' `d² · M` inequality,
     Ehlich–Zeller and Coppersmith–Rivlin discrete-supremum bounds, and `Ω(√(n · m(f)))`.
   - **Pillar 3 (Fejér Upper Bound & Two-Sided Characterization):**
     Tight `Θ(√(n · m(f)))` characterization, `OR_n`/`AND_n` `Θ(√n)` vs. exact `n`,
     `Th^n_k` `Θ(√(k(n - k + 1)))`, `EXACT_k^n` `Θ(√(n · min(k, n - k)))`, `MAJ_n` `Θ(n)`,
     and `PARITY_n` exact `n`.
   - **Pillar 4 (`PTF` vs. Approximate Degree Contrast):**
     Unconditional `O(1)`-vs-`Ω(n)` gap between `ptfDeg` and `approxDeg (1/3)`.
3. **Published Circuit-Complexity Bridges:**
   - **Parity (`AC^0[3]` vs. `TC^0` vs. Real Approx Degree):** `parityWord` separates `TC^0`
     (depth-2 majority/threshold gates, echoing `ptfDeg (majorityBoolFn n) = 1`) from
     `AC^0[3]` while its real `1/3`-approximate degree remains full `n`.
   - **`AND_n`/`OR_n` ($\mathbb{F}_2$ Exact Degree `n` vs. Real `Θ(√n)` Approx Degree):**
     Combines `WilliamsPolynomialMethod.{andAll,orAll}_unique_degree_n` with Paturi's
     `Θ(√n)` approximate-degree gap.
   - **Depth-3 `TC^0` Frontier Bundle:** Packages Paturi's full suite alongside
     `g10_chokepoint2b_depth3_tc0_barrier_and_evasion`.
-/

namespace PNP.SymmetricApproxDegreePaturi92Atlas

open PNP.PaturiSymApprox
open PNP.ConstructiveKarpLipton
open PNP.NaturalProofsBarrier
open PNP.AC0ParityLowerBound
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.WilliamsPolynomialMethod

/-! ## Section 1: Boolean Cube (`Fin n → Bool`) to `Word` / Bitmask Correspondences -/

/-- Converts an `n`-bit vector `x : Fin n → Bool` into a word of exact length `n`. -/
def finToWord {n : ℕ} (x : Fin n → Bool) : OracleCircuit.Word :=
  List.ofFn x

/-- Converts a word into a coordinate vector `Fin n → Bool` by total lookup. -/
def wordToFin (n : ℕ) (w : OracleCircuit.Word) : Fin n → Bool :=
  fun i => OracleCircuit.lookup w i.val

/-- Converts a big-endian bitmask `mask < 2 ^ n` into a coordinate vector `Fin n → Bool`. -/
def maskToFin (n mask : ℕ) : Fin n → Bool :=
  wordToFin n (maskToWord n mask)

/-- `finToWord x` always belongs to `wordsOfLen n`. -/
theorem finToWord_mem_wordsOfLen {n : ℕ} (x : Fin n → Bool) :
    finToWord x ∈ wordsOfLen n :=
  (mem_wordsOfLen_iff n (finToWord x)).mpr (by simp [finToWord])

/-- Every word `w ∈ wordsOfLen n` is recovered as `finToWord (wordToFin n w)`. -/
theorem finToWord_wordToFin_of_mem {n : ℕ} {w : OracleCircuit.Word} (hw : w ∈ wordsOfLen n) :
    finToWord (wordToFin n w) = w := by
  have hlen : w.length = n := (mem_wordsOfLen_iff n w).mp hw
  apply List.ext_getElem
  · simp [finToWord, hlen]
  · intro i _ hi2
    simp [finToWord, wordToFin, OracleCircuit.lookup, hi2]

/-- Folding `xor` over `finToWord x` equals `parityBoolFn n x`. -/
theorem parityWord_finToWord {n : ℕ} (x : Fin n → Bool) :
    parityWord (finToWord x) = parityBoolFn n x := by
  induction n with
  | zero =>
      have hx : hammingWeight x = 0 := Nat.le_zero.mp (hammingWeight_le x)
      simp [finToWord, parityWord, parityBoolFn, evalSym, parityProfile, hx]
  | succ n ih =>
      let tail : Fin n → Bool := fun i => x i.succ
      have hof : finToWord x = x 0 :: finToWord tail := by
        simp [finToWord, List.ofFn_succ, tail]
      have hfold_shift : ∀ (init : Bool) (l : List Bool),
          l.foldl xor init = xor init (l.foldl xor false) := by
        intro init l
        induction l generalizing init with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ihb (xor init b), ihb b, Bool.xor_assoc]
      have hfold : parityWord (x 0 :: finToWord tail) = xor (x 0) (parityWord (finToWord tail)) := by
        unfold parityWord
        rw [List.foldl_cons, Bool.false_xor, hfold_shift (x 0) (finToWord tail)]
      have hw : hammingWeight x = hammingWeight tail + if x 0 then 1 else 0 := by
        unfold hammingWeight
        have hcard : ∀ y : Fin (n + 1) → Bool,
            (Finset.univ.filter fun i : Fin (n + 1) => y i = true).card =
              ∑ i : Fin (n + 1), (if y i then 1 else 0) := by
          intro y
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            mul_one]
        have hcard_n : ∀ y : Fin n → Bool,
            (Finset.univ.filter fun i : Fin n => y i = true).card =
              ∑ i : Fin n, (if y i then 1 else 0) := by
          intro y
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            mul_one]
        rw [hcard x, hcard_n tail, Fin.sum_univ_succ, add_comm]
      rw [hof, hfold, ih tail]
      unfold parityBoolFn evalSym parityProfile
      rw [hw]
      rcases Nat.mod_two_eq_zero_or_one (hammingWeight tail) with hmod | hmod <;>
        cases h0 : x 0 <;> simp [hmod, Nat.add_mod]

/-- Exact agreement between `andAll n mask` (`PNP.WilliamsPolynomialMethod`) and
`andBoolFn n (maskToFin n mask)` (`PNP.PaturiSymApprox`) on all masks `mask < 2 ^ n`. -/
theorem andAll_eq_andBoolFn_maskToFin (n : ℕ) {mask : ℕ} (hm : mask < 2 ^ n) :
    andAll n mask = andBoolFn n (maskToFin n mask) := by
  rw [andAll_eq_word_all n hm, andBoolFn_eq_all]
  let w : OracleCircuit.Word := maskToWord n mask
  have hlen : w.length = n := maskToWord_length n mask
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, id_eq, decide_eq_true_eq]
  constructor
  · intro hall i
    have hi : i.val < w.length := by rw [hlen]; exact i.isLt
    have hmem : w[i.val] ∈ w := List.getElem_mem hi
    have htrue : w[i.val] = true := hall _ hmem
    simpa [maskToFin, wordToFin, OracleCircuit.lookup, w, List.getElem?_eq_getElem hi] using htrue
  · intro hfin b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hj' : j < n := by rwa [hlen] at hj
    have htrue := hfin ⟨j, hj'⟩
    simpa [maskToFin, wordToFin, OracleCircuit.lookup, w, List.getElem?_eq_getElem hj] using htrue

/-- Exact agreement between `orAll n mask` (`PNP.WilliamsPolynomialMethod`) and
`orBoolFn n (maskToFin n mask)` (`PNP.PaturiSymApprox`) on all masks `mask < 2 ^ n`. -/
theorem orAll_eq_orBoolFn_maskToFin (n : ℕ) {mask : ℕ} (hm : mask < 2 ^ n) :
    orAll n mask = orBoolFn n (maskToFin n mask) := by
  let w : OracleCircuit.Word := maskToWord n mask
  have hlen : w.length = n := maskToWord_length n mask
  have hword : orAll n mask = w.any id := by
    unfold orAll
    cases hzero : decide (mask ≠ 0) with
    | false =>
        have hm0 : mask = 0 := by simpa using hzero
        subst hm0
        symm
        apply Bool.eq_false_iff.mpr
        intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨b, hb, hbid⟩ := hany
        have hfalse : ∀ k : ℕ, ∀ c ∈ maskToWord k 0, c = false := by
          intro k
          induction k with
          | zero => intro c hc; cases hc
          | succ k ih =>
              intro c hc
              have hnot : ¬(2 ^ k ≤ 0) := Nat.not_le.mpr Nat.one_le_two_pow
              simp only [maskToWord, decide_eq_false hnot, Nat.zero_mod, List.mem_cons] at hc
              rcases hc with rfl | hc'
              · rfl
              · exact ih c hc'
        have hb0 := hfalse n b hb
        simp only [id_eq] at hbid
        rw [hb0] at hbid
        cases hbid
    | true =>
        have hm0 : mask ≠ 0 := by simpa using hzero
        symm
        rw [List.any_eq_true]
        have hex : ∀ k m : ℕ, m < 2 ^ k → m ≠ 0 → ∃ c ∈ maskToWord k m, c = true := by
          intro k
          induction k with
          | zero =>
              intro m hm1 hmne
              omega
          | succ k ih =>
              intro m hm1 hmne
              by_cases hge : 2 ^ k ≤ m
              · refine ⟨decide (2 ^ k ≤ m), ?_, decide_eq_true hge⟩
                simp [maskToWord]
              · have hlt : m < 2 ^ k := Nat.lt_of_not_ge hge
                obtain ⟨c, hc, hct⟩ := ih (m % 2 ^ k) (Nat.mod_lt _ Nat.one_le_two_pow)
                  (by rw [Nat.mod_eq_of_lt hlt]; exact hmne)
                exact ⟨c, by simp [maskToWord, hc], hct⟩
        obtain ⟨b, hb, hbt⟩ := hex n mask hm hm0
        exact ⟨b, hb, by simpa using hbt⟩
  rw [hword, orBoolFn_eq_any]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, id_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, hbid⟩
    have hbtrue : b = true := by simpa [id_eq] using hbid
    subst hbtrue
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hb
    have hj' : j < n := by rwa [hlen] at hj
    refine ⟨⟨j, hj'⟩, ?_⟩
    simpa [maskToFin, wordToFin, OracleCircuit.lookup, w, List.getElem?_eq_getElem hj] using hget
  · rintro ⟨i, hi⟩
    have hi' : i.val < w.length := by rw [hlen]; exact i.isLt
    have hmem : w[i.val] ∈ w := List.getElem_mem hi'
    refine ⟨w[i.val], hmem, ?_⟩
    simpa [maskToFin, wordToFin, OracleCircuit.lookup, w, List.getElem?_eq_getElem hi'] using hi

/-! ## Section 2: Unified Paturi (1992) Four-Pillar Atlas -/

/-- **Unified Paturi (1992) Symmetric Approximate Degree Atlas:**
Packages the complete four-pillar characterization from Modules 1–3 for any `0 < ε < 1/2`:
1. **Minsky–Papert exact symmetrization:** `approxDeg (evalSym g) ε = univariateApproxDeg g n ε`
   and exact degree `exactDeg (orBoolFn n) = n`, `exactDeg (andBoolFn n) = n`,
   `exactDeg (parityBoolFn n) = n`.
2. **Bernstein, Markov, Ehlich–Zeller, Coppersmith–Rivlin & `Ω(√(n · m(f)))` lower bound:**
   analytic derivative bounds and Paturi's general lower bound
   `paturiLowerConst ε · √(n · m(f)) ≤ approxDeg f ε`.
3. **Fejér `O(√(n · m(f)))` upper bound, two-sided `Θ(√(n · m(f)))` theorem & benchmarks:**
   general two-sided bound plus tight characterizations for `OR_n`, `AND_n`, `Th^n_k`,
   `EXACT_k^n`, `MAJ_n`, and `PARITY_n`.
4. **Sign-threshold (`PTF`) vs. approximate degree contrast:** unconditional `O(1)` vs. `Ω(n)`
   separation across `Th^n_k`, `MAJ_n`, and `EXACT_k^n`. -/
theorem paturi_1992_symmetric_approx_degree_atlas {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    -- Pillar 1: Minsky–Papert symmetrization + exact multilinear degree
    ((∀ {n : ℕ} (g : ℕ → Bool), approxDeg (evalSym g (n := n)) ε = univariateApproxDeg g n ε) ∧
      (∀ {n : ℕ}, 1 ≤ n → exactDeg (orBoolFn n) = n ∧ exactDeg (andBoolFn n) = n ∧
        exactDeg (parityBoolFn n) = n)) ∧
    -- Pillar 2: Bernstein, Markov, Ehlich–Zeller, Coppersmith–Rivlin & Paturi lower bound
    ((∀ (q : Polynomial ℝ) (d : ℕ) (M : ℝ), q.natDegree ≤ d →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ M) →
        ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |(Polynomial.derivative q).eval x| ≤
          (d : ℝ) * M / Real.sqrt (1 - x ^ 2)) ∧
      (∀ (q : Polynomial ℝ) (d : ℕ) (M : ℝ), q.natDegree ≤ d →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ M) →
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Polynomial.derivative q).eval x| ≤ (d : ℝ) ^ 2 * M) ∧
      (∀ {n d : ℕ} {q : Polynomial ℝ} {M : ℝ}, 1 ≤ n → q.natDegree ≤ d → d ^ 2 ≤ n / 2 →
        (∀ k : ℕ, k ≤ n → |q.eval (gridPt n k)| ≤ M) →
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ 2 * M) ∧
      (∀ {d n : ℕ} {q : Polynomial ℝ} {M : ℝ}, 1 ≤ d → 20 * d < n → q.natDegree ≤ d →
        (∀ j ≤ n, |q.eval (gridPt n j)| ≤ M) →
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ (2 : ℝ) ^ (48 * d ^ 2 / n + 8) * M) ∧
      (∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, 1 ≤ n → IsSymmetric f →
        0 < jumpRadius (symProfile f) n →
        paturiLowerConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) ≤
          (approxDeg f ε : ℝ))) ∧
    -- Pillar 3: Fejér upper bound, two-sided Θ(√(n · m(f))) characterization, and benchmarks
    ((∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, 1 ≤ n → IsSymmetric f →
        0 < jumpRadius (symProfile f) n →
        paturiLowerConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) ≤
          (approxDeg f ε : ℝ) ∧
        (approxDeg f ε : ℝ) ≤
          paturiUpperConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ))) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        (paturiLowerConst ε * Real.sqrt (n : ℝ) ≤ (approxDeg (orBoolFn n) ε : ℝ) ∧
          (approxDeg (orBoolFn n) ε : ℝ) ≤ paturiUpperConst ε * Real.sqrt (n : ℝ)) ∧
        (paturiLowerConst ε * Real.sqrt (n : ℝ) ≤ (approxDeg (andBoolFn n) ε : ℝ) ∧
          (approxDeg (andBoolFn n) ε : ℝ) ≤ paturiUpperConst ε * Real.sqrt (n : ℝ)) ∧
        ((paturiLowerConst ε / Real.sqrt 2) * (n : ℝ) ≤ (approxDeg (majorityBoolFn n) ε : ℝ) ∧
          (approxDeg (majorityBoolFn n) ε : ℝ) ≤ (n : ℝ)) ∧
        approxDeg (parityBoolFn n) ε = n) ∧
      (∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
        (paturiLowerConst ε / Real.sqrt 2) * Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) ≤
            (approxDeg (thresholdBoolFn n k) ε : ℝ) ∧
          (approxDeg (thresholdBoolFn n k) ε : ℝ) ≤
            paturiUpperConst ε * Real.sqrt (2 * ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)))) ∧
      (∀ {n k : ℕ}, 1 ≤ k → k + 1 ≤ n →
        paturiLowerConst ε * Real.sqrt ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ)) ≤
            (approxDeg (exactBoolFn n k) ε : ℝ) ∧
          (approxDeg (exactBoolFn n k) ε : ℝ) ≤
            paturiUpperConst ε * Real.sqrt (2 * ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ))))) ∧
    -- Pillar 4: PTF degree O(1) vs. 1/3-approximate degree Ω(n) separation
    (∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → k ≤ n →
      (ptfDeg (thresholdBoolFn n k) = 1 ∧
        (paturiLowerConst (1 / 3) / Real.sqrt 2) * Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) ≤
          (approxDeg (thresholdBoolFn n k) (1 / 3) : ℝ)) ∧
      (ptfDeg (majorityBoolFn n) = 1 ∧
        (paturiLowerConst (1 / 3) / Real.sqrt 2) * (n : ℝ) ≤
          (approxDeg (majorityBoolFn n) (1 / 3) : ℝ) ∧
        (approxDeg (majorityBoolFn n) (1 / 3) : ℝ) ≤ (n : ℝ)) ∧
      (ptfDeg (exactBoolFn n k) ≤ 2 ∧
        (k + 1 ≤ n → paturiLowerConst (1 / 3) * Real.sqrt ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ)) ≤
          (approxDeg (exactBoolFn n k) (1 / 3) : ℝ)))) := by
  refine ⟨⟨fun {n} g => approxDeg_eq_univariateApproxDeg g n hε.le,
      fun hn => ⟨exactDeg_or hn, exactDeg_and hn, exactDeg_parity hn⟩⟩,
    ⟨fun _ _ _ hd hbd _ hx => bernstein_deriv_bound hd hbd hx,
     fun _ _ _ hd hbd _ hx => markov_brothers_bound hd hbd hx,
     fun {n d q M} hn hd hdn hgrid x hx => ehlich_zeller_discrete_sup_bound hn hdn hd hgrid x hx,
     fun {d n q M} hd hdn hQ hgrid x hx => coppersmith_rivlin_discrete_sup_bound hd hdn hQ hgrid x hx,
     fun {n f} hn hf hm => paturi_symmetric_lower_bound hε.le hε_lt hn hf hm⟩,
    ⟨fun {n f} hn hf hm => paturi_symmetric_approxDeg_theta hε hε_lt hn hf hm,
     fun hn => ⟨orBoolFn_approxDeg_theta hε hε_lt hn, andBoolFn_approxDeg_theta hε hε_lt hn,
       majorityBoolFn_approxDeg_theta hε hε_lt hn, parity_approxDeg_eq_n hε.le hε_lt hn⟩,
     fun hk1 hkn =>
       let h := thresholdBoolFn_approxDeg_theta hε hε_lt hk1 hkn
       ⟨h.2.2.1, h.2.2.2⟩,
     fun hk1 hkn => exactBoolFn_approxDeg_theta hε hε_lt hk1 hkn⟩,
    fun hn hk1 hkn => paturi_approx_vs_threshold_deg_contrast hn hk1 hkn⟩

/-! ## Section 3: Bridges to Published Circuit & Polynomial Complexity Modules -/

/-- **Bridge 1 (`PARITY`: `TC^0` vs. `AC^0[3]` vs. Real `1/3`-Approximate Degree):**
Unites the published circuit separation `parity_separates_TC0_from_AC0_3` (`PARITY ∈ TC^0 \ AC^0[3]`)
and `parity_not_in_AC0` with Paturi's exact approximate degree `approxDeg (parityBoolFn n) ε = n`
for every `0 ≤ ε < 1/2` and the exact word-level agreement `parityWord (finToWord x) = parityBoolFn n x`. -/
theorem parity_circuit_vs_approx_deg_bridge :
    -- Word/vector correspondence
    (∀ {n : ℕ} (x : Fin n → Bool), parityWord (finToWord x) = parityBoolFn n x) ∧
    -- Published circuit lower bound and separation
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord ∧
      (∀ (d A k : ℕ) (C : ℕ → AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
      (∀ n, (parityTC0Circuit n).WellFormed ∧ (parityTC0Circuit n).depth = 2 ∧
        (parityTC0Circuit n).gates.length ≤ 2 * n + 3 ∧ (parityTC0Circuit n).maxAbsWeight ≤ 1 ∧
        ∀ x ∈ wordsOfLen n, (parityTC0Circuit n).eval x = parityWord x)) ∧
    -- Paturi real approximate degree & threshold contrast
    ((∀ {n : ℕ} {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 → 1 ≤ n → approxDeg (parityBoolFn n) ε = n) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ptfDeg (majorityBoolFn n) = 1 ∧
        (paturiLowerConst (1 / 3) / Real.sqrt 2) * (n : ℝ) ≤
          (approxDeg (majorityBoolFn n) (1 / 3) : ℝ))) :=
  ⟨fun x => parityWord_finToWord x,
   ⟨parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1,
    parity_not_in_AC0, parity_separates_TC0_from_AC0_3.2.2⟩,
   ⟨fun hε0 hε1 hn => parity_approxDeg_eq_n hε0 hε1 hn,
    fun hn => ⟨ptfDeg_majority_eq_one hn, (majorityBoolFn_approxDeg_theta (by norm_num) (by norm_num) hn).1⟩⟩⟩

/-- **Bridge 2 (`AND_n`/`OR_n`: $\mathbb{F}_2$ Exact Degree `n` vs. Real `Θ(√n)` Approx Degree):**
Demonstrates on the exact same functions (`andAll`/`andBoolFn`, `orAll`/`orBoolFn` equated on
every `mask < 2 ^ n` via `maskToFin`) that exact polynomial representation requires full degree
`n` over BOTH $\mathbb{F}_2$ (`andAll_unique_degree_n`, `orAll_unique_degree_n`) and $\mathbb{R}$
(`exactDeg = n`), whereas real `1/3`-approximate degree drops quadratically to `Θ(√n)`. -/
theorem williams_f2_exact_vs_paturi_real_approx_bridge :
    -- Exact mask/vector agreement for AND_n and OR_n
    ((∀ (n mask : ℕ), mask < 2 ^ n → andAll n mask = andBoolFn n (maskToFin n mask)) ∧
      (∀ (n mask : ℕ), mask < 2 ^ n → orAll n mask = orBoolFn n (maskToFin n mask))) ∧
    -- F_2 exact degree-n wall (WilliamsPolynomialMethod)
    ((∀ (n : ℕ) (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ (n : ℕ) (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = orAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs)) ∧
    -- Real exact degree n vs. O(√n) 1/3-approximate degree (Paturi)
    (∀ {n : ℕ}, 1 ≤ n →
      (exactDeg (andBoolFn n) = n ∧
        paturiLowerConst (1 / 3) * Real.sqrt (n : ℝ) ≤ (approxDeg (andBoolFn n) (1 / 3) : ℝ) ∧
        (approxDeg (andBoolFn n) (1 / 3) : ℝ) ≤ paturiUpperConst (1 / 3) * Real.sqrt (n : ℝ)) ∧
      (exactDeg (orBoolFn n) = n ∧
        paturiLowerConst (1 / 3) * Real.sqrt (n : ℝ) ≤ (approxDeg (orBoolFn n) (1 / 3) : ℝ) ∧
        (approxDeg (orBoolFn n) (1 / 3) : ℝ) ≤ paturiUpperConst (1 / 3) * Real.sqrt (n : ℝ))) :=
  ⟨⟨fun n _ hm => andAll_eq_andBoolFn_maskToFin n hm, fun n _ hm => orAll_eq_orBoolFn_maskToFin n hm⟩,
   ⟨fun n p hrep hn => (andAll_unique_degree_n n p hrep).2.2.2 hn,
    fun n p hrep hn => ((orAll_unique_degree_n n p hrep).2 hn).2⟩,
   fun hn =>
     ⟨⟨exactDeg_and hn, andBoolFn_approxDeg_theta (by norm_num) (by norm_num) hn⟩,
      ⟨exactDeg_or hn, orBoolFn_approxDeg_theta (by norm_num) (by norm_num) hn⟩⟩⟩

/-- **Bridge 3 (Grand Circuit-Complexity & Symmetric Approximate Degree Synthesis):**
Combines the unified Paturi (1992) four-pillar atlas (`1/3`-approximation), the `PARITY` and
`AND_n`/`OR_n` polynomial-degree bridges, and the depth-3 `TC^0` natural-proofs frontier
(`g10_chokepoint2b_depth3_tc0_barrier_and_evasion`). -/
theorem grand_paturi_circuit_and_prf_frontier_synthesis :
    -- Paturi two-sided theorem & benchmarks for ε = 1/3
    ((∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, 1 ≤ n → IsSymmetric f →
        0 < jumpRadius (symProfile f) n →
        paturiLowerConst (1 / 3) * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) ≤
          (approxDeg f (1 / 3) : ℝ) ∧
        (approxDeg f (1 / 3) : ℝ) ≤
          paturiUpperConst (1 / 3) * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ))) ∧
      (∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → k ≤ n →
        ptfDeg (thresholdBoolFn n k) = 1 ∧
        (paturiLowerConst (1 / 3) / Real.sqrt 2) * Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) ≤
          (approxDeg (thresholdBoolFn n k) (1 / 3) : ℝ))) ∧
    -- PARITY and AND/OR polynomial/circuit separations
    ((InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
      (∀ (n : ℕ) (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        exactDeg (orBoolFn n) = n ∧
        (approxDeg (orBoolFn n) (1 / 3) : ℝ) ≤ paturiUpperConst (1 / 3) * Real.sqrt (n : ℝ))) ∧
    -- Published Depth-3 TC^0 separation, Razborov–Rudich barrier, and constructive evasions
    (((∀ (n : ℕ) (k : OracleCircuit.Word), (keyedDepth3Circuit (2 * n) k).WellFormed ∧
        (keyedDepth3Circuit (2 * n) k).depth ≤ 3 ∧
        (keyedDepth3Circuit (2 * n) k).gates.length ≤ 2 * (2 * n) + 2 ∧
        (keyedDepth3Circuit (2 * n) k).maxAbsWeight ≤ 1 ∧
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
          (keyedDepth3Circuit (2 * n) k).eval (x ++ y) = keyedDepth3TC0Family k (x ++ y))) ∧
      (∀ (n W : ℕ) (k : OracleCircuit.Word) (C : Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
          C.eval (x ++ y) = keyedDepth3TC0Family k (x ++ y)) →
        2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
          2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (InDepth3TC0 (keyedDepth3TC0Family []) ∧
        ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family []))) ∧
      ((∀ L : OracleCircuit.Word → Bool, InDepth3TC0 L → InPPoly L) ∧
        (∀ A k invDenom, TC0Depth3PRF A k invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k))) ∧
      (((∀ A k : ℕ, UsefulAgainstDepth3TC0 (firstHardDepth3TC0Prop subexpDepth3Size) A k) ∧
          (∀ n : ℕ, uniformHits (firstHardDepth3TC0Prop subexpDepth3Size) n = 1) ∧
          (∀ invDenom : ℕ → ℕ, (∃ n : ℕ, invDenom n < 2 ^ (2 ^ n)) →
            ¬ LargeDensity (firstHardDepth3TC0Prop subexpDepth3Size) invDenom) ∧
          (∀ d : ℕ, ¬ LargeDensity (firstHardDepth3TC0Prop subexpDepth3Size) (fun n => 2 ^ (n ^ d)))) ∧
        (SyntacticTC0Property (fun _ C => C.depth ≤ 3) ∧
          SyntacticSymPlusProperty (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1) ∧
          SyntacticCircuitProperty (fun _ C => C.gates.length ≤ 1) ∧
          (∀ P : ℕ → TC0Circuit → Bool, ExtensionalTC0BoolProperty P →
            ∃ Q : TruthTableProperty, ∀ n C, C.WellFormed → C.varCount = n → P n C = Q n (tc0Table n C))))) :=
  ⟨⟨fun hn hf hm => paturi_symmetric_approxDeg_theta (by norm_num) (by norm_num) hn hf hm,
    fun hn hk1 hkn => (paturi_approx_vs_threshold_deg_contrast hn hk1 hkn).1⟩,
   ⟨⟨parity_circuit_vs_approx_deg_bridge.2.1.1, parity_circuit_vs_approx_deg_bridge.2.1.2.1⟩,
    williams_f2_exact_vs_paturi_real_approx_bridge.2.1.1,
    fun hn => orBoolFn_exact_vs_approx_gap hn⟩,
   g10_chokepoint2b_depth3_tc0_barrier_and_evasion⟩

end PNP.SymmetricApproxDegreePaturi92Atlas
