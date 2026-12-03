/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Razborov03JohnsonSchemeCore
import PNP.Razborov03GeneralizedDiscrepancyCore
import PNP.SherstovPatternMatrixSpectrumCore

/-!
# Quantum Communication Lower Bounds for Disjointness & Symmetric Predicates

This module proves the main lower bounds of Alexander A. Razborov, *"Quantum communication
complexity of symmetric predicates"*, *Izvestiya: Mathematics* 67(1):145–159 (2003),
`doi:10.1070/im2003v067n01abeh000422`, for protocols with **unlimited prior entanglement**:

1. **Main Theorem 1** (`razborov_disj_qcomm_lb`): `Q^*_ε(DISJ_m) = Ω(√m)`; explicitly, a
   `1/6`-error protocol with `c` qubits forces `m ≤ 419904 · (2c + 3)² + 7`.
2. **Symmetric predicates `D(|x ∧ y|)`.** The master reduction `symmetric_qcomm_lb_of_dual`
   (approximate-degree duals of `z ↦ D(|z| + s)` give quantum lower bounds), the
   last-transition bound `lastTransition_qcomm_explicit` (`Ω(√(m - s))` whenever `D` is constant
   on `(s, m]` and differs at `s`), thresholds `threshold_qcomm_explicit`, and inner product
   `ip_qcomm_explicit` (`Q^*_{1/6}(IP_m) ≤ c → m ≤ 16c + 23`).
3. **Main Theorem 3** (`razborov_sharpness_contrast`): `IP` is `Θ(m)` while `DISJ` is
   `Ω(√m)`, together with the exact `(2m + 1)`-qubit protocol `hasEntangledQCommLe_trivial`,
   which also certifies that the protocol model is not vacuous.
4. **Johnson-scheme witnesses** (`johnson_matrix_method`): Razborov's matrix method applied to
   signed combinations of intersection matrices of `J(n, k)`.

## Method

The witnesses are Sherstov's pattern-matrix lifts of approximate-degree dual polynomials
(published `patternMatrix_dual_spectral_bound`, `or_not_hasApproxDegLe_of_eight_sq_lt`,
`parityDual_spec`), embedded into `D(|x ∧ y|)` by the doubling map `encRow`/`encCol`
(`interCard_enc`) and padded with forced intersections (`interCard_padVec`); the quantum engine
is Razborov's generalized discrepancy method from `PNP.Razborov03GeneralizedDiscrepancyCore`.

## Scope Notes

- Razborov's original witness for `DISJ` lives in the Johnson scheme and is analysed through
  the full eigenvalue spectrum of `J(n, k)`; here the `Ω(√m)` bound is obtained instead from the
  pattern-matrix witness, which yields the same asymptotic theorem with explicit (large)
  constants.
- The general bound `Ω(√(n · l₀(D)) + l₁(D))` for every symmetric `D` is not proved: it needs
  Paturi's approximate-degree theorem for symmetric functions. Covered here are the
  last-transition family (giving `Ω(√(m - s))`, which loses the `√l₀` factor), thresholds, `DISJ`,
  and `IP` (`l₁ = Ω(m)`).
-/

set_option autoImplicit false

noncomputable section

namespace PNP.Razborov03QuantumDisjointnessLBTheorem

open scoped BigOperators Matrix
open PNP.SherstovApproxDegreeDualCore PNP.SherstovPatternMatrixSpectrumCore
open PNP.Razborov03GeneralizedDiscrepancyCore

/-! ## Section 1: Symmetric Predicates `D(|x ∧ y|)` & Embeddings -/

section Symmetric

/-- Intersection size `|x ∧ y| = #{i : xᵢ = yᵢ = 1}`. -/
def interCard {ι : Type} [Fintype ι] (a b : ι → Bool) : ℕ :=
  ∑ i, if a i = true ∧ b i = true then 1 else 0

/-- The symmetric predicate `f_D(x, y) = D(|x ∧ y|)`. -/
def symFn {ι : Type} [Fintype ι] (D : ℕ → Bool) (a b : ι → Bool) : Bool := D (interCard a b)

/-- Set disjointness `DISJ(x, y) = [x ∩ y = ∅]`. -/
def disjFn {ι : Type} [Fintype ι] (a b : ι → Bool) : Bool := decide (interCard a b = 0)

/-- Inner product modulo `2`, `IP(x, y) = |x ∧ y| mod 2`. -/
def ipFn {ι : Type} [Fintype ι] (a b : ι → Bool) : Bool := decide (interCard a b % 2 = 1)

/-- The threshold predicate `Th_ℓ(x ∧ y) = [|x ∧ y| ≥ ℓ]`. -/
def thrFn {ι : Type} [Fintype ι] (ℓ : ℕ) (a b : ι → Bool) : Bool := decide (ℓ ≤ interCard a b)

/-- `DISJ` is the symmetric predicate `D(w) = [w = 0]`. -/
theorem disjFn_eq_symFn {ι : Type} [Fintype ι] :
    (disjFn : (ι → Bool) → (ι → Bool) → Bool) = symFn (fun w => decide (w = 0)) := rfl

/-- `IP` is the symmetric predicate `D(w) = w mod 2`. -/
theorem ipFn_eq_symFn {ι : Type} [Fintype ι] :
    (ipFn : (ι → Bool) → (ι → Bool) → Bool) = symFn (fun w => decide (w % 2 = 1)) := rfl

/-- `Th_ℓ` is the symmetric predicate `D(w) = [w ≥ ℓ]`. -/
theorem thrFn_eq_symFn {ι : Type} [Fintype ι] (ℓ : ℕ) :
    (thrFn ℓ : (ι → Bool) → (ι → Bool) → Bool) = symFn (fun w => decide (ℓ ≤ w)) := rfl

end Symmetric

/-! ## Section 2: Padding With Forced Intersections -/

section Padding

variable {ι : Type} [Fintype ι] {m s : ℕ}

/-- Embed `a : ι → Bool` into `Fin m` along `e : ι ⊕ Fin s ↪ Fin m`, setting the `s` extra
coordinates to `1` (forced common elements) and every coordinate outside the image to `0`. -/
def padVec (e : ι ⊕ Fin s ↪ Fin m) (a : ι → Bool) : Fin m → Bool :=
  Function.extend e (Sum.elim a fun _ => true) fun _ => false

/-- Padding shifts the intersection size by exactly `s`:
`|pad(x) ∧ pad(y)| = |x ∧ y| + s`. -/
theorem interCard_padVec (e : ι ⊕ Fin s ↪ Fin m) (a b : ι → Bool) :
    interCard (padVec e a) (padVec e b) = interCard a b + s := by
  unfold interCard
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    simp only [padVec, e.injective.extend_apply]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, and_self, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    congr 1
  · intro j _ hj
    have hne : ¬∃ p, e p = j := by
      rintro ⟨p, rfl⟩
      exact hj (Finset.mem_map_of_mem e (Finset.mem_univ p))
    simp [padVec, Function.extend_apply' _ _ _ hne]

end Padding

/-! ## Section 3: Embedding Sherstov's Pattern Matrices Into `D(|x ∧ y|)` -/

section PatternEmbedding

/-- Coordinates `(block, position, polarity)` of the doubled pattern-matrix universe. -/
abbrev PMIdx (n t : ℕ) : Type := Fin n × Fin t × Bool

/-- Alice's encoding: the row `x` together with its complement. -/
def encRow {n t : ℕ} (x : PMRow n t) : PMIdx n t → Bool :=
  fun p => if p.2.2 then x p.1 p.2.1 else !x p.1 p.2.1

/-- Bob's encoding of a column `(V, w)`: in block `i` select position `V i` with polarity
`¬ w i`. -/
def encCol {n t : ℕ} (vw : PMCol n t) : PMIdx n t → Bool :=
  fun p => decide (p.2.1 = vw.1 p.1 ∧ p.2.2 = !vw.2 p.1)

/-- Hamming weight as a sum of indicators. -/
theorem hammingWeight_eq_sum {n : ℕ} (z : Fin n → Bool) :
    hammingWeight z = ∑ i, if z i = true then 1 else 0 := by
  unfold hammingWeight
  rw [Finset.card_filter]

/-- Hamming weights are at most the length. -/
theorem hammingWeight_le {n : ℕ} (z : Fin n → Bool) : hammingWeight z ≤ n := by
  unfold hammingWeight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Pattern embedding identity:** `|enc(x) ∧ enc(V, w)| = |x|_V ⊕ w|`. -/
theorem interCard_enc {n t : ℕ} (x : PMRow n t) (vw : PMCol n t) :
    interCard (encRow x) (encCol vw) = hammingWeight (pmExtract x vw) := by
  rw [hammingWeight_eq_sum]
  unfold interCard
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (vw.1 i)]
  · rw [Fintype.sum_bool]
    cases hw : vw.2 i <;> cases hx : x i (vw.1 i) <;> simp [encRow, encCol, pmExtract, hw, hx]
  · intro j _ hj
    simp [encCol, hj]
  · simp

/-- The doubled pattern universe has `8 n` coordinates when `t = 4`. -/
theorem card_pmIdx_four (n : ℕ) : Fintype.card (PMIdx n 4) = 8 * n := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

end PatternEmbedding

/-! ## Section 4: The Master Reduction — Approximate Degree ⇒ `Q^*` of `D(|x ∧ y|)` -/

section Master

/-- `signOf` coincides with Sherstov's `sgn`. -/
theorem signOf_eq_sgn (b : Bool) : signOf b = sgn b := rfl

/-- Spectral normalization: `√((1/4)^(d+1)) = (1/2)^(d+1)`. -/
theorem sqrt_quarter_pow (d : ℕ) : Real.sqrt ((1 / (4 : ℕ) : ℝ) ^ (d + 1)) = (1 / 2) ^ (d + 1) := by
  have h : ((1 / (4 : ℕ) : ℝ)) ^ (d + 1) = ((1 / 2 : ℝ) ^ (d + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h, Real.sqrt_sq (by positivity)]

/-- **Master reduction (Razborov's method instantiated on Sherstov pattern witnesses).**
Let `D : ℕ → Bool`, and suppose the shifted symmetric function `z ↦ D(|z| + s)` on `n` bits has
a dual polynomial certifying `δ`-approximate degree `> d`. Then every entangled quantum protocol
of cost `c` computing `D(|x ∧ y|)` on `m ≥ 8 n + s` bits with error `ε` satisfies
`δ - 2 ε < 2^{-(d+1)} · (1 + 2 · 4^c)`. -/
theorem symmetric_qcomm_lb_of_dual {m n s c d : ℕ} {D : ℕ → Bool} {ε δ : ℝ}
    (hm : 8 * n + s ≤ m) {ψ : (Fin n → Bool) → ℝ}
    (hψ : IsApproxDual (sgnFn fun z => D (hammingWeight z + s)) δ d ψ)
    (hQ : HasEntangledQCommLe (symFn D : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    δ - 2 * ε < (1 / 2 : ℝ) ^ (d + 1) * (1 + 2 * 4 ^ c) := by
  have hcard : Fintype.card (PMIdx n 4 ⊕ Fin s) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_sum, card_pmIdx_four, Fintype.card_fin, Fintype.card_fin]
    exact hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : (Fin n → Bool) → Bool := fun z => D (hammingWeight z + s)
  have hQ' := hasEntangledQCommLe_comap hQ (fun x : PMRow n 4 => padVec e (encRow x))
    (fun vw : PMCol n 4 => padVec e (encCol vw))
  have hF : (fun (x : PMRow n 4) (vw : PMCol n 4) =>
      (symFn D : (Fin m → Bool) → (Fin m → Bool) → Bool) (padVec e (encRow x))
        (padVec e (encCol vw))) = fun x vw => f (pmExtract x vw) := by
    funext x vw
    simp only [symFn, interCard_padVec, interCard_enc, f]
  rw [hF] at hQ'
  obtain ⟨hl1, hcorr, hspec⟩ :=
    patternMatrix_dual_spectral_bound n (t := 4) (by norm_num) hψ.1 hψ.2.1
  set S := Real.sqrt ((Fintype.card (PMRow n 4) : ℝ) * (Fintype.card (PMCol n 4) : ℝ)) with hS
  have hSpos : 0 < S := by
    rw [hS]
    refine Real.sqrt_pos.mpr (mul_pos ?_ ?_) <;> exact_mod_cast Fintype.card_pos
  set q := Real.sqrt ((1 / (4 : ℕ) : ℝ) ^ (d + 1)) with hq
  have hB : HasBilinearBound (pmDualMatrix n 4 ψ) (q / S) := by
    intro u v
    have h := hspec u v
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hSpos]
    linarith
  have hcorr' : δ < ∑ x, ∑ vw, pmDualMatrix n 4 ψ x vw * signOf (f (pmExtract x vw)) := by
    have h := hcorr (sgnFn f)
    simp only [sgnFn] at h
    simp only [signOf_eq_sgn]
    rw [h]
    exact hψ.2.2
  have hmain := hasEntangledQCommLe_matrix_method hQ' (by positivity) hB hl1 hcorr'
  have hXY : q / S * Real.sqrt (Fintype.card (PMRow n 4)) * Real.sqrt (Fintype.card (PMCol n 4))
      = q := by
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _), ← hS]
    field_simp
  rw [hXY, hq, sqrt_quarter_pow] at hmain
  exact hmain

end Master

/-! ## Section 5: Unconditional `Q^*_ε(DISJ_m) = Ω(√m)` and Shifted Threshold Predicates -/

section Disjointness

/-- `OR_n` has `(2/3)`-approximate degree `> d` whenever `8 · (81 d)² < n` (Nisan–Szegedy
combined with constant-factor error amplification). -/
theorem or_not_hasApproxDegLe_two_thirds {n d : ℕ} (h : 8 * (81 * d) ^ 2 < n) :
    ¬ HasApproxDegLe (sgnFn (orBool (n := n))) (2 / 3) d := fun hd =>
  or_not_hasApproxDegLe_of_eight_sq_lt h (approxDeg_two_thirds_le_81_mul_one_third _ hd)

/-- A `(2/3)`-correlation dual polynomial for `OR_n` exists whenever `8 · (81 d)² < n`. -/
theorem or_exists_approxDual_two_thirds {n d : ℕ} (h : 8 * (81 * d) ^ 2 < n) :
    ∃ ψ : (Fin n → Bool) → ℝ, IsApproxDual (sgnFn (orBool (n := n))) (2 / 3) d ψ :=
  (approxDeg_gt_iff_exists_dual _ (by norm_num) d).mp (or_not_hasApproxDegLe_two_thirds h)

/-- Negating a Boolean function negates its dual polynomial. -/
theorem isApproxDual_of_neg {n d : ℕ} {g h : (Fin n → Bool) → Bool} {δ : ℝ}
    {ψ : (Fin n → Bool) → ℝ} (hgh : ∀ z, h z = !g z) (hψ : IsApproxDual (sgnFn g) δ d ψ) :
    IsApproxDual (sgnFn h) δ d (fun z => -ψ z) := by
  obtain ⟨hl1, horth, hcorr⟩ := hψ
  refine ⟨?_, ?_, ?_⟩
  · simpa only [abs_neg] using hl1
  · intro S hS
    simp only [neg_mul, Finset.sum_neg_distrib, horth S hS, neg_zero]
  · have hs : ∀ z, sgnFn h z = -sgnFn g z := fun z => by
      simp only [sgnFn, hgh z]
      cases g z <;> norm_num [sgn]
    simp only [hs, neg_mul_neg]
    exact hcorr

/-- A symmetric predicate with its *last transition* at `s` (`D w = ¬ D s` for all
`s < w ≤ m`) restricts, after `s` forced intersections, to `OR` or `NOR` of the free part. -/
theorem shifted_eq_or {m n s : ℕ} {D : ℕ → Bool} (hm : n + s ≤ m)
    (hD : ∀ w, s < w → w ≤ m → D w = !D s) (z : Fin n → Bool) :
    D (hammingWeight z + s) = if orBool z then !D s else D s := by
  by_cases h0 : hammingWeight z = 0
  · have hor : orBool z = false := (orBool_eq_false_iff z).mpr h0
    simp [h0, hor]
  · have hor : orBool z = true := by
      by_contra hc
      exact h0 ((orBool_eq_false_iff z).mp (by simpa using hc))
    simp only [hor, ↓reduceIte]
    exact hD _ (by omega) (by have := hammingWeight_le z; omega)

/-- **Razborov's `l₀`-type lower bound (last-transition form).** If `D(w) = ¬ D(s)` for every
`s < w ≤ m`, `8 n + s ≤ m`, and `8 · (81 d)² < n`, then every entangled quantum protocol of
cost `c` computing `D(|x ∧ y|)` on `m` bits with error `ε` satisfies
`2/3 - 2 ε < 2^{-(d+1)} · (1 + 2 · 4^c)`. -/
theorem lastTransition_qcomm_lb {m n s c d : ℕ} {D : ℕ → Bool} {ε : ℝ}
    (hm : 8 * n + s ≤ m) (hd : 8 * (81 * d) ^ 2 < n)
    (hD : ∀ w, s < w → w ≤ m → D w = !D s)
    (hQ : HasEntangledQCommLe (symFn D : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    2 / 3 - 2 * ε < (1 / 2 : ℝ) ^ (d + 1) * (1 + 2 * 4 ^ c) := by
  obtain ⟨ψ, hψ⟩ := or_exists_approxDual_two_thirds hd
  have hshift := shifted_eq_or (n := n) (by omega) hD
  cases hDs : D s with
  | false =>
    have hf : (fun z : Fin n → Bool => D (hammingWeight z + s)) = orBool := by
      funext z
      rw [hshift z, hDs]
      cases orBool z <;> rfl
    exact symmetric_qcomm_lb_of_dual hm (hf ▸ hψ) hQ
  | true =>
    have hψ' := isApproxDual_of_neg (h := fun z : Fin n → Bool => D (hammingWeight z + s))
      (fun z => by rw [hshift z, hDs]; cases orBool z <;> rfl) hψ
    exact symmetric_qcomm_lb_of_dual hm hψ' hQ

/-- Arithmetic core of the explicit bounds: `2^{-(2c+4)} · (1 + 2 · 4^c) ≤ 3/16`. -/
theorem half_pow_mul_le (c : ℕ) : (1 / 2 : ℝ) ^ (2 * c + 4) * (1 + 2 * 4 ^ c) ≤ 3 / 16 := by
  have h1 : (1 / 2 : ℝ) ^ (2 * c + 4) = (1 / 16) * (1 / 4) ^ c := by
    rw [pow_add, pow_mul, mul_comm]
    norm_num
  have h2 : (1 / 4 : ℝ) ^ c * 4 ^ c = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (1 / 4 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [h1]
  nlinarith

/-- **Explicit last-transition bound.** If `D(w) = ¬ D(s)` for every `s < w ≤ m` and
`Q^*_{1/6}(D(|x ∧ y|)) ≤ c` on `m` bits, then `m ≤ s + 419904 · (2c + 3)² + 7`, i.e.
`c = Ω(√(m - s))`. -/
theorem lastTransition_qcomm_explicit {m s c : ℕ} {D : ℕ → Bool} {ε : ℝ} (hε : ε ≤ 1 / 6)
    (hD : ∀ w, s < w → w ≤ m → D w = !D s)
    (hQ : HasEntangledQCommLe (symFn D : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    m ≤ s + 419904 * (2 * c + 3) ^ 2 + 7 := by
  by_contra hcon
  have hcon' := not_le.mp hcon
  have hm : 8 * (52488 * (2 * c + 3) ^ 2 + 1) + s ≤ m := by omega
  have hsq : (81 * (2 * c + 3)) ^ 2 = 6561 * (2 * c + 3) ^ 2 := by ring
  have hd : 8 * (81 * (2 * c + 3)) ^ 2 < 52488 * (2 * c + 3) ^ 2 + 1 := by omega
  have h := lastTransition_qcomm_lb hm hd hD hQ
  have h2 := half_pow_mul_le c
  have he : 2 * c + 3 + 1 = 2 * c + 4 := by ring
  rw [he] at h
  linarith

/-- **Main Theorem 1 (`Q^*_ε(DISJ_m) = Ω(√m)`, unconditional, unlimited prior
entanglement).** For every `8 n ≤ m` and `8 · (81 d)² < n`, every entangled protocol computing
`DISJ_m` with error `ε` using `c` qubits satisfies `2/3 - 2 ε < 2^{-(d+1)} · (1 + 2 · 4^c)`;
in particular (for `ε ≤ 1/6`) `m ≤ 419904 · (2c + 3)² + 7`. -/
theorem razborov_disj_qcomm_lb {m c : ℕ} {ε : ℝ}
    (hQ : HasEntangledQCommLe (disjFn : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    (∀ n d : ℕ, 8 * n ≤ m → 8 * (81 * d) ^ 2 < n →
      2 / 3 - 2 * ε < (1 / 2 : ℝ) ^ (d + 1) * (1 + 2 * 4 ^ c)) ∧
    (ε ≤ 1 / 6 → m ≤ 419904 * (2 * c + 3) ^ 2 + 7) := by
  have hD : ∀ w, 0 < w → w ≤ m → decide (w = 0) = !decide (0 = 0) := fun w hw _ => by
    simp [Nat.pos_iff_ne_zero.mp hw]
  rw [disjFn_eq_symFn] at hQ
  refine ⟨fun n d hm hd => lastTransition_qcomm_lb (by omega) hd hD hQ, fun hε => ?_⟩
  have h := lastTransition_qcomm_explicit hε hD hQ
  omega

/-- **Threshold predicates `Th_ℓ(x ∧ y)`.** For `1 ≤ ℓ`, `Q^*_{1/6}(Th_ℓ ∘ AND_m) ≤ c` forces
`m ≤ ℓ - 1 + 419904 · (2c + 3)² + 7`, i.e. `c = Ω(√(m - ℓ))`. -/
theorem threshold_qcomm_explicit {m ℓ c : ℕ} {ε : ℝ} (hℓ : 1 ≤ ℓ) (hε : ε ≤ 1 / 6)
    (hQ : HasEntangledQCommLe (thrFn ℓ : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    m ≤ ℓ - 1 + 419904 * (2 * c + 3) ^ 2 + 7 := by
  rw [thrFn_eq_symFn] at hQ
  refine lastTransition_qcomm_explicit hε (fun w hw _ => ?_) hQ
  have h1 : ℓ ≤ w := by omega
  have h2 : ¬ ℓ ≤ ℓ - 1 := by omega
  simp [h1, h2]

end Disjointness

/-! ## Section 6: `Q^*_ε(IP_m) = Ω(m)` -/

section InnerProduct

/-- **Inner product mod 2.** For `1 ≤ n` with `8 n ≤ m`, every entangled protocol computing
`IP_m` with error `ε` using `c` qubits satisfies `1 - 2 ε ≤ 2^{-n} · (1 + 2 · 4^c)`. -/
theorem ip_qcomm_lb {m n c : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hm : 8 * n ≤ m)
    (hQ : HasEntangledQCommLe (ipFn : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    1 - 2 * ε ≤ (1 / 2 : ℝ) ^ n * (1 + 2 * 4 ^ c) := by
  rw [ipFn_eq_symFn] at hQ
  obtain ⟨⟨hl1, horth, _⟩, _, hcorr1, _⟩ := parityDual_spec hn
  have hf : (fun z : Fin n → Bool => decide ((hammingWeight z + 0) % 2 = 1)) = parityBool := by
    funext z
    rfl
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  refine le_of_forall_lt fun x hx => ?_
  have hψ : IsApproxDual (sgnFn fun z : Fin n → Bool => decide ((hammingWeight z + 0) % 2 = 1))
      (x + 2 * ε) (n - 1) (parityDual n) := by
    rw [hf]
    refine ⟨hl1, horth, ?_⟩
    rw [hcorr1]
    linarith
  have h := symmetric_qcomm_lb_of_dual (s := 0) (D := fun w => decide (w % 2 = 1))
    (ψ := parityDual n) (by omega) hψ hQ
  rw [hsub] at h
  linarith

/-- **Explicit `Q^*_{1/6}(IP_m) = Ω(m)`:** `Q^*_{1/6}(IP_m) ≤ c` forces `m ≤ 16 c + 23`. -/
theorem ip_qcomm_explicit {m c : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 6)
    (hQ : HasEntangledQCommLe (ipFn : (Fin m → Bool) → (Fin m → Bool) → Bool) ε c) :
    m ≤ 16 * c + 23 := by
  by_contra hcon
  have hcon' := not_le.mp hcon
  have h := ip_qcomm_lb (n := 2 * c + 3) (by omega) (by omega) hQ
  have h2 := half_pow_mul_le c
  have h3 : (1 / 2 : ℝ) ^ (2 * c + 3) = 2 * (1 / 2) ^ (2 * c + 4) := by
    rw [pow_succ (1 / 2 : ℝ) (2 * c + 3)]
    ring
  rw [h3] at h
  nlinarith

end InnerProduct

/-! ## Section 7: Non-Vacuity — Every Predicate Has an Exact `(2m + 1)`-Qubit Protocol -/

section TrivialProtocol

variable {m : ℕ} {Y : Type}

/-- Permutation matrix `p ↦ [p = f q]` of an involution `f`. -/
def invMat {α : Type} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  fun p q => if p = f q then 1 else 0

/-- The permutation matrix of an involution is a contraction (indeed an isometry). -/
theorem isContr_invMat {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) : IsContr (invMat f) := fun v => by
  have hmv : invMat f *ᵥ v = fun p => v (f p) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, invMat, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (f p)]
    · simp [hf p]
    · intro q _ hq
      have : p ≠ f q := fun h => hq (by rw [h, hf q])
      simp [this]
    · simp
  rw [hmv]
  unfold sqNorm
  exact le_of_eq (Equiv.sum_comp (Function.Involutive.toPerm f hf) fun p => ‖v p‖ ^ 2)

/-- Conditionally flip a message qubit. -/
def flipIf (b : Bool) (c : Fin 2) : Fin 2 := if b then 1 - c else c

/-- `flipIf b` is an involution. -/
theorem flipIf_involutive (b : Bool) : Function.Involutive (flipIf b) := by
  intro c
  cases b <;> fin_cases c <;> rfl

/-- Read a message-qubit basis value as a Boolean. -/
def toB (c : Fin 2) : Bool := decide (c = 1)

/-- Write a Boolean as a message-qubit basis value. -/
def ofB (b : Bool) : Fin 2 := if b then 1 else 0

/-- `ofB ∘ toB = id`. -/
theorem ofB_toB (c : Fin 2) : ofB (toB c) = c := by
  fin_cases c <;> rfl

/-- `toB ∘ ofB = id`. -/
theorem toB_ofB (b : Bool) : toB (ofB b) = b := by
  cases b <;> rfl

/-- Bob's swap of the message qubit with his memory cell `i`. -/
def swapCell (i : Fin m) (p : Fin 2 × (Fin m → Bool)) : Fin 2 × (Fin m → Bool) :=
  (ofB (p.2 i), Function.update p.2 i (toB p.1))

/-- `swapCell i` is an involution. -/
theorem swapCell_involutive (i : Fin m) : Function.Involutive (swapCell i) := by
  rintro ⟨c, b⟩
  simp only [swapCell, Function.update_self, toB_ofB, ofB_toB, Function.update_idem,
    Function.update_eq_self]

/-- Alice's round `i`: XOR her bit `xᵢ` into the message qubit. -/
def aliceRound (i : Fin m) : QStep (Fin m → Bool) Y Unit (Fin m → Bool) :=
  QStep.alice fun x => invMat fun p : Unit × Fin 2 => (p.1, flipIf (x i) p.2)

/-- Bob's round `i`: store the message qubit in memory cell `i` (which still holds `0`). -/
def bobRound (i : Fin m) : QStep (Fin m → Bool) Y Unit (Fin m → Bool) :=
  QStep.bob fun _ => invMat (swapCell i)

/-- Bob's final round: XOR `F(x, y)` (computed from his memory copy of `x`) into the qubit. -/
def bobFinal (F : (Fin m → Bool) → Y → Bool) : QStep (Fin m → Bool) Y Unit (Fin m → Bool) :=
  QStep.bob fun y => invMat fun p : Fin 2 × (Fin m → Bool) => (flipIf (F p.2 y) p.1, p.2)

/-- The first `k` rounds of transmission (`2` qubits per input bit). -/
def roundsUpTo : ℕ → List (QStep (Fin m → Bool) Y Unit (Fin m → Bool))
  | 0 => []
  | k + 1 => roundsUpTo k ++
      (if h : k < m then [aliceRound ⟨k, h⟩, bobRound ⟨k, h⟩] else [])

/-- The transmission rounds use at most `2 k` qubits. -/
theorem length_roundsUpTo_le (k : ℕ) : (roundsUpTo (m := m) (Y := Y) k).length ≤ 2 * k := by
  induction k with
  | zero => simp [roundsUpTo]
  | succ k ih =>
    simp only [roundsUpTo, List.length_append]
    split_ifs <;> simp <;> omega

/-- Every transmission round is admissible. -/
theorem valid_roundsUpTo (k : ℕ) : ∀ s ∈ roundsUpTo (m := m) (Y := Y) k, s.Valid := by
  induction k with
  | zero => simp [roundsUpTo]
  | succ k ih =>
    intro s hs
    simp only [roundsUpTo, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ih s hs
    · split_ifs at hs with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact fun x => isContr_invMat fun p => by
            simp only [flipIf_involutive (x _) p.2]
        · exact fun _ => isContr_invMat (swapCell_involutive _)
      · simp at hs

/-- Classical basis state `|()⟩ |c₀⟩ |b₀⟩`. -/
def basisState (c₀ : Fin 2) (b₀ : Fin m → Bool) : QState Unit (Fin m → Bool) :=
  fun _ c b => if c = c₀ ∧ b = b₀ then 1 else 0

/-- Alice's round acts on basis states by flipping the qubit when `xᵢ = 1`. -/
theorem apply_aliceRound (i : Fin m) (x : Fin m → Bool) (y : Y) (c₀ : Fin 2)
    (b₀ : Fin m → Bool) :
    (aliceRound i).apply x y (basisState c₀ b₀) = basisState (flipIf (x i) c₀) b₀ := by
  funext u c b
  simp only [aliceRound, QStep.apply, invMat, basisState, Finset.univ_unique,
    Finset.sum_singleton, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c₀]
  · by_cases hb : b = b₀ <;> simp [hb, Prod.ext_iff]
  · intro c' _ hc'
    simp [hc']
  · simp

/-- Bob's swap round acts on basis states through `swapCell`. -/
theorem apply_bobRound (i : Fin m) (x : Fin m → Bool) (y : Y) (c₀ : Fin 2)
    (b₀ : Fin m → Bool) :
    (bobRound i).apply x y (basisState c₀ b₀) =
      basisState (swapCell i (c₀, b₀)).1 (swapCell i (c₀, b₀)).2 := by
  funext u c b
  simp only [bobRound, QStep.apply, invMat, basisState, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single b₀]
    · simp [Prod.ext_iff]
    · intro b' _ hb'
      simp [hb']
    · simp
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun b' _ => by simp [hc']
  · simp

/-- Bob's final round flips the qubit exactly when `F(memory, y) = 1`. -/
theorem apply_bobFinal (F : (Fin m → Bool) → Y → Bool) (x : Fin m → Bool) (y : Y)
    (c₀ : Fin 2) (b₀ : Fin m → Bool) :
    (bobFinal F).apply x y (basisState c₀ b₀) = basisState (flipIf (F b₀ y) c₀) b₀ := by
  funext u c b
  simp only [bobFinal, QStep.apply, invMat, basisState, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single b₀]
    · simp [Prod.ext_iff]
    · intro b' _ hb'
      simp [hb']
    · simp
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun b' _ => by simp [hc']
  · simp

/-- Prefix of `x`: the first `k` bits, padded by zeros. -/
def prefixVec (k : ℕ) (x : Fin m → Bool) : Fin m → Bool := fun j => decide (j.1 < k) && x j

/-- After the first `k` transmission rounds the joint state is `|0⟩ |prefix_k(x)⟩`. -/
theorem runSteps_roundsUpTo (x : Fin m → Bool) (y : Y) (k : ℕ) :
    EntangledProtocol.runSteps x y (roundsUpTo k) (basisState 0 (prefixVec 0 x)) =
      basisState 0 (prefixVec k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [roundsUpTo, EntangledProtocol.runSteps, List.foldl_append] at ih ⊢
    rw [ih]
    split_ifs with h
    · simp only [List.foldl_cons, List.foldl_nil]
      rw [apply_aliceRound, apply_bobRound]
      have hpk : prefixVec k x ⟨k, h⟩ = false := by simp [prefixVec]
      have h1 : (swapCell ⟨k, h⟩ (flipIf (x ⟨k, h⟩) 0, prefixVec k x)).1 = 0 := by
        simp [swapCell, hpk, ofB]
      have h2 : (swapCell ⟨k, h⟩ (flipIf (x ⟨k, h⟩) 0, prefixVec k x)).2 =
          prefixVec (k + 1) x := by
        funext j
        simp only [swapCell]
        by_cases hj : j = ⟨k, h⟩
        · subst hj
          cases hx : x ⟨k, h⟩ <;> simp [prefixVec, flipIf, toB, hx]
        · rw [Function.update_of_ne hj]
          have hjk : j.1 ≠ k := fun hc => hj (Fin.ext hc)
          simp only [prefixVec]
          by_cases hlt : j.1 < k
          · have : j.1 < k + 1 := by omega
            simp [hlt, this]
          · have : ¬ j.1 < k + 1 := by omega
            simp [hlt, this]
      rw [h1, h2]
    · simp only [List.foldl_nil]
      congr 1
      funext j
      have hj : j.1 < k := by omega
      have hj' : j.1 < k + 1 := by omega
      simp [prefixVec, hj, hj']

/-- The trivial exact protocol: Alice transmits `x` bit by bit (`2m` qubits including Bob's
acknowledgement rounds) and Bob writes `F(x, y)` into the final qubit. -/
def trivialProtocol (F : (Fin m → Bool) → Y → Bool) :
    EntangledProtocol (Fin m → Bool) Y Unit (Fin m → Bool) where
  init := fun _ b => if b = fun _ => false then 1 else 0
  init_norm := by
    unfold sqNorm2
    rw [Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_eq_single (fun _ : Fin m => false)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  steps := roundsUpTo m ++ [bobFinal F]
  steps_valid := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with hs | hs
    · exact valid_roundsUpTo m s hs
    · rw [List.mem_singleton] at hs
      subst hs
      exact fun y => isContr_invMat fun p => by
        simp only [flipIf_involutive (F p.2 y) p.1]

/-- **Non-vacuity of the model:** every predicate `F(x, y)` with `x ∈ {0,1}^m` is computed
*exactly* by an entangled protocol with `2m + 1` qubits; hence `Q^*_0(F) ≤ 2m + 1`. -/
theorem hasEntangledQCommLe_trivial (F : (Fin m → Bool) → Y → Bool) :
    HasEntangledQCommLe F 0 (2 * m + 1) := by
  refine ⟨Unit, Fin m → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    trivialProtocol F, ?_, ?_⟩
  · simp only [EntangledProtocol.cost, trivialProtocol, List.length_append,
      List.length_singleton]
    have := length_roundsUpTo_le (m := m) (Y := Y) m
    omega
  · intro x y
    have hinit : EntangledProtocol.initState (trivialProtocol F).init =
        basisState 0 (prefixVec 0 x) := by
      funext u c b
      have hp : prefixVec 0 x = fun _ => false := by
        funext j
        simp [prefixVec]
      simp only [EntangledProtocol.initState, trivialProtocol, basisState, hp]
      by_cases hc : c = 0 <;> simp [hc]
    have hfin : (trivialProtocol F).finalState x y = basisState (flipIf (F x y) 0) x := by
      unfold EntangledProtocol.finalState
      rw [hinit, show (trivialProtocol F).steps = roundsUpTo m ++ [bobFinal F] from rfl]
      simp only [EntangledProtocol.runSteps, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have h := runSteps_roundsUpTo (Y := Y) x y m
      simp only [EntangledProtocol.runSteps] at h
      rw [h, apply_bobFinal]
      have hx : prefixVec m x = x := by
        funext j
        simp [prefixVec, j.2]
      rw [hx]
    unfold EntangledProtocol.acceptProb
    rw [hfin, Finset.univ_unique, Finset.sum_singleton, Finset.sum_eq_single x]
    · cases hF : F x y <;> simp [basisState, flipIf, EntangledProtocol.boolInd]
    · intro b _ hb
      simp [basisState, hb]
    · simp

end TrivialProtocol

/-! ## Section 8: Main Theorem 3 — Sharpness Contrast (`DISJ` vs. `IP`) -/

section Contrast

/-- **Main Theorem 3 (sharpness contrast).** For every `m`:
1. `IP_m` is *linear*: `Q^*_{1/6}(IP_m) ≤ c → m ≤ 16 c + 23`, while `Q^*_0(IP_m) ≤ 2m + 1`, so
   `Q^*_{1/6}(IP_m) = Θ(m)`.
2. `DISJ_m` is at least *square-root*: `Q^*_{1/6}(DISJ_m) ≤ c → m ≤ 419904 (2c + 3)² + 7`,
   while `Q^*_0(DISJ_m) ≤ 2m + 1`. -/
theorem razborov_sharpness_contrast (m : ℕ) :
    (∀ c : ℕ, HasEntangledQCommLe (ipFn : (Fin m → Bool) → (Fin m → Bool) → Bool) (1 / 6) c →
      m ≤ 16 * c + 23) ∧
    HasEntangledQCommLe (ipFn : (Fin m → Bool) → (Fin m → Bool) → Bool) 0 (2 * m + 1) ∧
    (∀ c : ℕ, HasEntangledQCommLe (disjFn : (Fin m → Bool) → (Fin m → Bool) → Bool) (1 / 6) c →
      m ≤ 419904 * (2 * c + 3) ^ 2 + 7) ∧
    HasEntangledQCommLe (disjFn : (Fin m → Bool) → (Fin m → Bool) → Bool) 0 (2 * m + 1) :=
  ⟨fun _ hQ => ip_qcomm_explicit le_rfl hQ, hasEntangledQCommLe_trivial _,
    fun _ hQ => (razborov_disj_qcomm_lb hQ).2 le_rfl, hasEntangledQCommLe_trivial _⟩

end Contrast

/-! ## Section 9: Johnson-Scheme Witnesses in Razborov's Matrix Method -/

section JohnsonWitness

open PNP.Razborov03JohnsonSchemeCore

/-- Every intersection matrix `A_t` of `J(n, k)` has bilinear bound `r_t` (its exact spectral
norm), in the format consumed by Razborov's matrix method. -/
theorem interMat_hasBilinearBound (n k t : ℕ) :
    HasBilinearBound (interMat n k t) (rowSum n k t : ℝ) := fun u v =>
  interMat_bilinear k t u v

/-- Every signed Johnson-scheme witness `W = ∑_{t ≤ k} c_t A_t` has bilinear bound
`∑_t |c_t| r_t`. -/
theorem combo_hasBilinearBound (n k : ℕ) (c : ℕ → ℝ) :
    HasBilinearBound (∑ t ∈ Finset.range (k + 1), c t • interMat n k t)
      (∑ t ∈ Finset.range (k + 1), |c t| * rowSum n k t) := fun u v =>
  combo_bilinear k c u v

/-- **Razborov's matrix method on Johnson-scheme witnesses.** For any predicate `F` on pairs of
`k`-subsets of `[n]` computed by an `ε`-error entangled protocol with `c` qubits, and any signed
witness `W = ∑_{t ≤ k} c_t A_t`,
`⟨W, ±F⟩ - 2 ε ‖W‖₁ ≤ (∑_t |c_t| r_t) · C(n, k) · (1 + 2 · 4^c)`. -/
theorem johnson_matrix_method {n k c : ℕ} {F : KSet n k → KSet n k → Bool} {ε : ℝ}
    (hQ : HasEntangledQCommLe F ε c) (coef : ℕ → ℝ) :
    ∑ S, ∑ T, (∑ t ∈ Finset.range (k + 1), coef t • interMat n k t) S T * signOf (F S T) -
        2 * ε * ∑ S, ∑ T, |(∑ t ∈ Finset.range (k + 1), coef t • interMat n k t) S T| ≤
      (∑ t ∈ Finset.range (k + 1), |coef t| * rowSum n k t) * (n.choose k : ℝ) *
        (1 + 2 * 4 ^ c) := by
  obtain ⟨ιA, ιB, _, _, _, _, P, hc, hP⟩ := hQ
  have hB0 : 0 ≤ ∑ t ∈ Finset.range (k + 1), |coef t| * (rowSum n k t : ℝ) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have h := razborov_matrix_method_lb P hP hB0 (combo_hasBilinearBound n k coef)
  have hsq : Real.sqrt (Fintype.card (KSet n k)) * Real.sqrt (Fintype.card (KSet n k)) =
      (n.choose k : ℝ) := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), card_kSet]
  have hpow : (4 : ℝ) ^ P.cost ≤ 4 ^ c := pow_le_pow_right₀ (by norm_num) hc
  calc _ ≤ (∑ t ∈ Finset.range (k + 1), |coef t| * (rowSum n k t : ℝ)) *
        Real.sqrt (Fintype.card (KSet n k)) * Real.sqrt (Fintype.card (KSet n k)) *
          (1 + 2 * 4 ^ P.cost) := h
    _ = (∑ t ∈ Finset.range (k + 1), |coef t| * (rowSum n k t : ℝ)) * (n.choose k : ℝ) *
          (1 + 2 * 4 ^ P.cost) := by rw [← hsq]; ring
    _ ≤ _ := by
        have : 0 ≤ (∑ t ∈ Finset.range (k + 1), |coef t| * (rowSum n k t : ℝ)) *
          (n.choose k : ℝ) := mul_nonneg hB0 (Nat.cast_nonneg _)
        nlinarith

end JohnsonWitness

end PNP.Razborov03QuantumDisjointnessLBTheorem

end
