/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore

/-!
# Low-Discrepancy Gadgets: Inner Product Characters and the Blockwise Hitting Lemma

This module develops the Fourier-analytic core of query-to-communication lifting with the inner
product gadget `IP_b(x, y) = ⟨x, y⟩ mod 2` on `b`-bit blocks, following the low-discrepancy
approach of Chattopadhyay, Filmus, Koroth, Meir, and Pitassi (*SIAM J. Comput.* 50(1):171–210,
2021, `doi:10.1137/19m1310153`). Everything is proved over finite sums with real coefficients.

1. **Characters and the gadget.** `chi u v = ∏_j (-1)^{u_j ∧ v_j}` equals `(-1)^{IP(u, v)}`
   (`chi_eq_sgn_ip`), is multiplicative (`chi_mul`), and satisfies the orthogonality relation
   `∑_v χ(u, v) = 2^{|ι|} [u = 0]` (`sum_chi`).
2. **Discrepancy of inner product.** Lindsey's lemma
   `(∑_{x ∈ A, y ∈ B} χ(x, y))² ≤ 2^b |A| |B|` (`lindsey_sq`) and the normalized form
   `disc(IP_b)² ≤ 2^{-b}` (`ip_discrepancy_sq`).
3. **Block Lindsey bound.** For block inputs `x, y : β → ι → Bool` and a block set `S`, the
   correlation of a rectangle with `χ_S` is bounded by the collision counts of the marginals of
   `A` and `B` on `S` (`block_lindsey_sq`). This is the tensorized spectral bound
   `‖H_b^{⊗|S|}‖ = 2^{b|S|/2}` written without matrices.
4. **Fourier counting identity and the hitting lemma.** The number of pairs of `A × B` mapped to a
   target `z` on `I` satisfies `2^{|I|} · count = ∑_{S ⊆ I} ± corr_S(A, B)`
   (`hitCount_identity`). If both sides have blockwise min-entropy `d` bits per block (fibers on
   every `S` have size at most `c |A| / 2^{d|S|}`) and `2^b 2^{2m} c_A c_B ≤ 2^{2d}`,
   `4 |I| ≤ 2^m`, then at least half of the expected `2^{-|I|} |A| |B|` pairs hit `z`
   (`dense_pair_hitCount`), so the rectangle hits every target (`dense_pair_hits`). For `IP_b` at
   min-entropy rate `3/4` this needs only `b ≥ 4m` with `2^m ≥ 4n`, i.e. block length
   `b = O(log n)` (`ip_rate_three_quarters_hits_all`).
5. **Lifted problems and the simulation upper bound.** `liftIP`, `liftedIPFn`, `liftedIPRel`
   define `f ∘ IP_b^n` and `S ∘ IP_b^n`; the protocol `protoOfDT` (Alice sends her queried block,
   Bob answers with the gadget value) proves `D^{cc}(S ∘ IP_b^n) ≤ D^{dt}(S) · (b + 1)`
   (`liftedIPRel_cc_upper_bound`).
6. **Interface lemmas.** Membership lemmas for fibers and slices, symmetry of the gadget, and the
   one-sided counting identity used by the density-restoration module.

## References

- Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, and Toniann Pitassi (2021),
  *Query-to-communication lifting using low-discrepancy gadgets*, *SIAM J. Comput.*
  50(1):171–210, `doi:10.1137/19m1310153`.
- Benny Chor and Oded Goldreich (1988), *Unbiased bits from sources of weak randomness and
  probabilistic communication complexity*, *SIAM J. Comput.* 17(2):230–261 (Lindsey's lemma and
  the discrepancy of inner product).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LowDiscrepancyGadgetCore

open Finset

/-! ## Section 1: Signs, characters, and the inner-product gadget -/

/-- The sign `(-1)^c` of a Boolean value `c`, as a real number. -/
def sgn (c : Bool) : ℝ := if c then -1 else 1

/-- The one-bit character `(-1)^(a ∧ c)`. -/
def chiBit (a c : Bool) : ℝ := if (a && c) = true then -1 else 1

/-- The inner-product character `χ(u, v) = (-1)^⟨u, v⟩ = ∏_j (-1)^(u_j ∧ v_j)` on `ι → Bool`. -/
def chi {ι : Type*} [Fintype ι] (u v : ι → Bool) : ℝ := ∏ j, chiBit (u j) (v j)

/-- The inner product mod 2 gadget `IP(u, v) = ⟨u, v⟩ mod 2` on `ι → Bool`. -/
def ip {ι : Type*} [Fintype ι] (u v : ι → Bool) : Bool :=
  decide ((univ.filter fun j => (u j && v j) = true).card % 2 = 1)

/-- The all-`false` vector, the zero of `ι → Bool` viewed as `𝔽₂^ι`. -/
def zeroVec {ι : Type*} : ι → Bool := fun _ => false

/-- Pointwise exclusive or, the addition of `𝔽₂^ι`. -/
def xorVec {ι : Type*} (u u' : ι → Bool) : ι → Bool := fun j => xor (u j) (u' j)

/-- Signs square to one: `sgn c · sgn c = 1`. -/
theorem sgn_sq (c : Bool) : sgn c * sgn c = 1 := by
  cases c <;> norm_num [sgn]

/-- Signs have absolute value one. -/
theorem abs_sgn (c : Bool) : |sgn c| = 1 := by
  cases c <;> norm_num [sgn]

/-- Rewrite an `if` whose condition holds (a non-deprecated local form of `if_pos`). -/
theorem ite_of_pos {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

/-- Rewrite an `if` whose condition fails (a non-deprecated local form of `if_neg`). -/
theorem ite_of_neg {α : Sort*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

private theorem neg_one_pow_eq_ite (k : ℕ) :
    ((-1 : ℝ) ^ k) = if k % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, ite_of_neg]
    rw [Nat.even_iff] at h
    omega
  · rw [h.neg_one_pow, ite_of_pos]
    exact Nat.odd_iff.mp h

/-- The character is the sign of the gadget: `χ(u, v) = (-1)^{IP(u, v)}`. -/
theorem chi_eq_sgn_ip {ι : Type*} [Fintype ι] (u v : ι → Bool) : chi u v = sgn (ip u v) := by
  unfold chi chiBit
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    neg_one_pow_eq_ite]
  unfold sgn ip
  by_cases h : (univ.filter fun j => (u j && v j) = true).card % 2 = 1
  · simp
  · simp

/-- One-bit characters multiply by xor in the first argument. -/
theorem chiBit_mul (a a' c : Bool) : chiBit a c * chiBit a' c = chiBit (xor a a') c := by
  cases a <;> cases a' <;> cases c <;> norm_num [chiBit]

/-- Multiplicativity in the first argument: `χ(u, v) χ(u', v) = χ(u ⊕ u', v)`. -/
theorem chi_mul {ι : Type*} [Fintype ι] (u u' v : ι → Bool) :
    chi u v * chi u' v = chi (xorVec u u') v := by
  unfold chi xorVec
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => chiBit_mul _ _ _

/-- One-bit orthogonality: `∑_c (-1)^{a ∧ c}` is `2` if `a` is false and `0` otherwise. -/
theorem sum_chiBit (a : Bool) : ∑ c : Bool, chiBit a c = if a then 0 else 2 := by
  cases a <;> norm_num [chiBit]

/-- Two vectors have zero xor exactly when they are equal. -/
theorem xorVec_eq_zero_iff {ι : Type*} (u u' : ι → Bool) : xorVec u u' = zeroVec ↔ u = u' := by
  constructor
  · intro h
    funext j
    have := congrFun h j
    unfold xorVec zeroVec at this
    cases hu : u j <;> cases hu' : u' j <;> simp_all
  · intro h
    subst h
    funext j
    unfold xorVec zeroVec
    simp

/-- Character orthogonality: `∑_v χ(u, v) = 2^{|ι|} [u = 0]`. -/
theorem sum_chi {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → Bool) :
    ∑ v : ι → Bool, chi u v = if u = zeroVec then (2 : ℝ) ^ Fintype.card ι else 0 := by
  unfold chi
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool))
    (fun j c => chiBit (u j) c)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp_rw [sum_chiBit]
  by_cases hu : u = zeroVec
  · rw [ite_of_pos hu]
    subst hu
    simp [zeroVec, Finset.card_univ]
  · rw [ite_of_neg hu]
    have : ∃ j, u j = true := by
      by_contra hne
      exact hu (funext fun j => by
        cases hj : u j
        · rfl
        · exact absurd ⟨j, hj⟩ hne)
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-! ## Section 2: Lindsey's lemma and the discrepancy of inner product -/

/-- Expanding a sum of squares of inner sums into a double sum over pairs. -/
theorem sum_sq_eq_double {α γ : Type*} (A : Finset α) (s : Finset γ) (f : α → γ → ℝ) :
    ∑ y ∈ s, (∑ x ∈ A, f x y) ^ 2 = ∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ s, f x y * f x' y := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- Parseval for the inner-product kernel: `∑_y (∑_{x ∈ A} χ(x, y))² = 2^{|ι|} |A|`. -/
theorem sum_charSum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ι → Bool)) :
    ∑ y, (∑ x ∈ A, chi x y) ^ 2 = (2 : ℝ) ^ Fintype.card ι * A.card := by
  rw [sum_sq_eq_double]
  simp_rw [chi_mul, sum_chi, xorVec_eq_zero_iff]
  calc ∑ x ∈ A, ∑ x' ∈ A, (if x = x' then (2 : ℝ) ^ Fintype.card ι else 0)
      = ∑ _x ∈ A, (2 : ℝ) ^ Fintype.card ι :=
        Finset.sum_congr rfl fun x hx => by rw [Finset.sum_ite_eq, ite_of_pos hx]
    _ = (2 : ℝ) ^ Fintype.card ι * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Lindsey's lemma.** For every rectangle `A × B ⊆ 𝔽₂^ι × 𝔽₂^ι`,
`(∑_{x ∈ A, y ∈ B} (-1)^{⟨x, y⟩})² ≤ 2^{|ι|} |A| |B|`. -/
theorem lindsey_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Finset (ι → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, chi x y) ^ 2 ≤ (2 : ℝ) ^ Fintype.card ι * A.card * B.card := by
  rw [Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun y => ∑ x ∈ A, chi x y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ y ∈ B, (∑ x ∈ A, chi x y) ^ 2 ≤ ∑ y, (∑ x ∈ A, chi x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_charSum_sq] at hsub
  have hB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  calc _ ≤ (B.card : ℝ) * ∑ y ∈ B, (∑ x ∈ A, chi x y) ^ 2 := hcs
    _ ≤ (B.card : ℝ) * ((2 : ℝ) ^ Fintype.card ι * A.card) := mul_le_mul_of_nonneg_left hsub hB
    _ = _ := by ring

/-- **Discrepancy of `IP_b`.** Normalized by the full domain size `2^b · 2^b`, the squared
rectangle discrepancy of inner product mod 2 on `b`-bit blocks is at most `2^{-b}`, i.e.
`disc(IP_b) ≤ 2^{-b/2}`. -/
theorem ip_discrepancy_sq (b : ℕ) (A B : Finset (Fin b → Bool)) :
    ((∑ x ∈ A, ∑ y ∈ B, chi x y) / ((2 : ℝ) ^ b * 2 ^ b)) ^ 2 ≤ 1 / (2 : ℝ) ^ b := by
  have hA : (A.card : ℝ) ≤ 2 ^ b := by
    have := Finset.card_le_univ A
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hB : (B.card : ℝ) ≤ 2 ^ b := by
    have := Finset.card_le_univ B
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hL := lindsey_sq A B
  simp only [Fintype.card_fin] at hL
  have hpos : (0 : ℝ) < 2 ^ b := by positivity
  rw [div_pow, div_le_div_iff₀ (by positivity) hpos]
  have h2 : (2 : ℝ) ^ b * A.card * B.card ≤ 2 ^ b * 2 ^ b * 2 ^ b := by
    have := mul_le_mul hA hB (Nat.cast_nonneg _) hpos.le
    nlinarith
  nlinarith

/-! ## Section 3: Blockwise characters and the block Lindsey bound -/

section Block

variable {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- The blockwise character `χ_S(x, y) = ∏_{i ∈ S} (-1)^{⟨x_i, y_i⟩}` on block inputs. -/
def chiS (S : Finset β) (x y : β → ι → Bool) : ℝ := ∏ i ∈ S, chi (x i) (y i)

/-- The fiber of `A` through `x` on the block set `S`: points of `A` agreeing with `x` on `S`. -/
def fiberOn (S : Finset β) (A : Finset (β → ι → Bool)) (x : β → ι → Bool) :
    Finset (β → ι → Bool) :=
  A.filter fun x' => ∀ i ∈ S, x' i = x i

/-- The size of the fiber `fiberOn S A x`. -/
def fibc (S : Finset β) (A : Finset (β → ι → Bool)) (x : β → ι → Bool) : ℕ :=
  (fiberOn S A x).card

/-- Projection onto the blocks in `S`, zeroing every block outside `S`. -/
def projOn (S : Finset β) (y : β → ι → Bool) : β → ι → Bool :=
  fun i => if i ∈ S then y i else zeroVec

/-- The allowed values of each block in the image of `projOn S`. -/
def cubeSlots (S : Finset β) : β → Finset (ι → Bool) :=
  fun i => if i ∈ S then univ else {zeroVec}

/-- The correlation `∑_{x ∈ A} χ_S(x, v)` of a set with a fixed second argument. -/
def charSum (S : Finset β) (A : Finset (β → ι → Bool)) (v : β → ι → Bool) : ℝ :=
  ∑ x ∈ A, chiS S x v

/-- The number of points of `B` projecting to `v` on `S`. -/
def projCount (S : Finset β) (B : Finset (β → ι → Bool)) (v : β → ι → Bool) : ℝ :=
  ((B.filter fun y => projOn S y = v).card : ℝ)

/-- Two points have the same projection onto `S` exactly when they agree on `S`. -/
theorem projOn_eq_iff (S : Finset β) (y y' : β → ι → Bool) :
    projOn S y' = projOn S y ↔ ∀ i ∈ S, y' i = y i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [projOn, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [projOn, hi, h i hi]
    · simp [projOn, hi]

/-- The block character on `S` only depends on the projection of its second argument. -/
theorem chiS_projOn (S : Finset β) (x y : β → ι → Bool) :
    chiS S x (projOn S y) = chiS S x y :=
  Finset.prod_congr rfl fun i hi => by simp [projOn, hi]

/-- Every projection onto `S` lies in the subcube of vectors supported on `S`. -/
theorem projOn_mem (S : Finset β) (y : β → ι → Bool) :
    projOn S y ∈ Fintype.piFinset (cubeSlots (ι := ι) S) := by
  rw [Fintype.mem_piFinset]
  intro i
  by_cases hi : i ∈ S <;> simp [projOn, cubeSlots, hi]

/-- Block characters multiply by blockwise xor in the first argument. -/
theorem chiS_mul (S : Finset β) (x x' v : β → ι → Bool) :
    chiS S x v * chiS S x' v = chiS S (fun i => xorVec (x i) (x' i)) v := by
  unfold chiS
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => chi_mul _ _ _

/-- The block character on the empty set is identically one. -/
theorem chiS_empty (x y : β → ι → Bool) : chiS ∅ x y = 1 := by
  simp [chiS]

private theorem filter_mem_univ_eq (S : Finset β) : (univ.filter fun i => i ∈ S) = S := by
  ext i
  simp

/-- Block orthogonality on the subcube of vectors supported on `S`. -/
theorem sum_chiS_cube (S : Finset β) (w : β → ι → Bool) :
    ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), chiS S w v =
      if ∀ i ∈ S, w i = zeroVec then ((2 : ℝ) ^ Fintype.card ι) ^ S.card else 0 := by
  have hrw : ∀ v : β → ι → Bool, chiS S w v =
      ∏ i, (fun i c => if i ∈ S then chi (w i) c else (1 : ℝ)) i (v i) := by
    intro v
    unfold chiS
    beta_reduce
    rw [← Finset.prod_filter, filter_mem_univ_eq]
  have hslot : ∀ i, ∑ c ∈ cubeSlots S i, (fun i c => if i ∈ S then chi (w i) c else (1 : ℝ)) i c =
      if i ∈ S then (if w i = zeroVec then (2 : ℝ) ^ Fintype.card ι else 0) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [cubeSlots, hi, ite_true]
      exact sum_chi (w i)
    · simp [cubeSlots, hi]
  calc ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), chiS S w v
      = ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S),
          ∏ i, (fun i c => if i ∈ S then chi (w i) c else (1 : ℝ)) i (v i) :=
        Finset.sum_congr rfl fun v _ => hrw v
    _ = ∏ i, ∑ c ∈ cubeSlots S i, (fun i c => if i ∈ S then chi (w i) c else (1 : ℝ)) i c :=
        (Finset.prod_univ_sum (cubeSlots (ι := ι) S)
          (fun i c => if i ∈ S then chi (w i) c else (1 : ℝ))).symm
    _ = ∏ i, (if i ∈ S then (if w i = zeroVec then (2 : ℝ) ^ Fintype.card ι else 0) else 1) :=
        Finset.prod_congr rfl fun i _ => hslot i
    _ = ∏ i ∈ S, (if w i = zeroVec then (2 : ℝ) ^ Fintype.card ι else 0) := by
        rw [← Finset.prod_filter, filter_mem_univ_eq]
    _ = _ := by
        by_cases h : ∀ i ∈ S, w i = zeroVec
        · rw [ite_of_pos h, Finset.prod_congr rfl (fun i hi => ite_of_pos (h i hi) _ _),
            Finset.prod_const]
        · rw [ite_of_neg h]
          obtain ⟨i, hi, hne⟩ : ∃ i ∈ S, ¬ w i = zeroVec := by
            by_contra hc
            exact h fun i hi => by_contra fun hne => hc ⟨i, hi, hne⟩
          exact Finset.prod_eq_zero hi (ite_of_neg hne _ _)

/-- Regrouping a sum over `B` of a function of the `S`-projection by projection classes. -/
theorem sum_comp_projOn (S : Finset β) (B : Finset (β → ι → Bool)) (F : (β → ι → Bool) → ℝ) :
    ∑ y ∈ B, F (projOn S y) =
      ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), projCount S B v * F v := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := B) (fun y _ => projOn_mem S y)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The projection class of `y` is exactly the fiber of `B` through `y` on `S`. -/
theorem projCount_projOn (S : Finset β) (B : Finset (β → ι → Bool)) (y : β → ι → Bool) :
    projCount S B (projOn S y) = fibc S B y := by
  simp only [projCount, fibc, fiberOn]
  congr 2
  exact Finset.filter_congr fun y' _ => projOn_eq_iff S y y'

/-- Block Parseval: `∑_{v supported on S} (∑_{x ∈ A} χ_S(x, v))² = 2^{|ι||S|} ∑_{x ∈ A} |A_S(x)|`. -/
theorem sum_charSum_sq_cube (S : Finset β) (A : Finset (β → ι → Bool)) :
    ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), charSum S A v ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι) ^ S.card * ∑ x ∈ A, (fibc S A x : ℝ) := by
  simp only [charSum]
  rw [sum_sq_eq_double]
  simp_rw [chiS_mul, sum_chiS_cube]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  congr 2
  unfold fibc fiberOn
  congr 1
  exact Finset.filter_congr fun x' _ => by
    constructor
    · intro h i hi
      exact ((xorVec_eq_zero_iff _ _).mp (h i hi)).symm
    · intro h i hi
      exact (xorVec_eq_zero_iff _ _).mpr (h i hi).symm

/-- **Block Lindsey bound.** For every block set `S` and rectangle `A × B`,
`(∑_{x ∈ A, y ∈ B} χ_S(x, y))² ≤ 2^{|ι| |S|} (∑_{x ∈ A} |A_S(x)|) (∑_{y ∈ B} |B_S(y)|)`,
where `A_S(x)` is the fiber of `A` through `x` on `S`. The right-hand sums are the collision
counts `‖A_S‖₂²` and `‖B_S‖₂²` of the marginals on `S`. -/
theorem block_lindsey_sq (S : Finset β) (A B : Finset (β → ι → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, chiS S x y) ^ 2 ≤
      ((2 : ℝ) ^ Fintype.card ι) ^ S.card * (∑ x ∈ A, (fibc S A x : ℝ)) *
        (∑ y ∈ B, (fibc S B y : ℝ)) := by
  have h1 : ∑ x ∈ A, ∑ y ∈ B, chiS S x y =
      ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), projCount S B v * charSum S A v := by
    rw [Finset.sum_comm, ← sum_comp_projOn]
    exact Finset.sum_congr rfl fun y _ => by simp only [charSum, chiS_projOn]
  have h2 : ∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), projCount S B v ^ 2 =
      ∑ y ∈ B, (fibc S B y : ℝ) := by
    have : ∑ y ∈ B, (fibc S B y : ℝ) = ∑ y ∈ B, projCount S B (projOn S y) :=
      Finset.sum_congr rfl fun y _ => (projCount_projOn S B y).symm
    rw [this, sum_comp_projOn]
    exact Finset.sum_congr rfl fun v _ => sq _
  calc _ = (∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S),
        projCount S B v * charSum S A v) ^ 2 := by rw [h1]
    _ ≤ (∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), projCount S B v ^ 2) *
          (∑ v ∈ Fintype.piFinset (cubeSlots (ι := ι) S), charSum S A v ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [h2, sum_charSum_sq_cube]; ring

end Block

/-! ## Section 4: The Fourier counting identity and the blockwise hitting lemma -/

section Hitting

variable {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- The number of pairs `(x, y) ∈ A × B` whose blockwise gadget outputs agree with `z` on `I`. -/
def hitCount (I : Finset β) (z : β → Bool) (A B : Finset (β → ι → Bool)) : ℕ :=
  ((A ×ˢ B).filter fun p => ∀ i ∈ I, ip (p.1 i) (p.2 i) = z i).card

/-- The rectangle correlation `∑_{x ∈ A, y ∈ B} χ_S(x, y)` with the block character on `S`. -/
def corr (S : Finset β) (A B : Finset (β → ι → Bool)) : ℝ := ∑ x ∈ A, ∑ y ∈ B, chiS S x y

/-- The sign pattern `∏_{i ∈ S} (-1)^{z_i}` of a target string on a block set. -/
def signOn (S : Finset β) (z : β → Bool) : ℝ := ∏ i ∈ S, sgn (z i)

/-- Sign patterns have absolute value one. -/
theorem abs_signOn (S : Finset β) (z : β → Bool) : |signOn S z| = 1 := by
  unfold signOn
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_sgn _

/-- The two-valued indicator identity `1 + (-1)^c (-1)^g = 2 [g = c]`. -/
theorem one_add_sgn_mul (g c : Bool) : 1 + sgn c * sgn g = if g = c then 2 else 0 := by
  cases g <;> cases c <;> norm_num [sgn]

/-- The correlation with the empty block character is the size of the rectangle. -/
theorem corr_empty (A B : Finset (β → ι → Bool)) : corr ∅ A B = A.card * B.card := by
  simp [corr, chiS_empty, Finset.sum_const, nsmul_eq_mul]

/-- Fourier expansion of the hitting indicator:
`2^{|I|} · [∀ i ∈ I, IP(x_i, y_i) = z_i] = ∑_{S ⊆ I} (-1)^{⟨z, S⟩} χ_S(x, y)`. -/
theorem indicator_expand (I : Finset β) (z : β → Bool) (x y : β → ι → Bool) :
    (if ∀ i ∈ I, ip (x i) (y i) = z i then (2 : ℝ) ^ I.card else 0) =
      ∑ S ∈ I.powerset, signOn S z * chiS S x y := by
  have hprod : ∑ S ∈ I.powerset, signOn S z * chiS S x y =
      ∏ i ∈ I, (1 + sgn (z i) * chi (x i) (y i)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold signOn chiS
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [chi_eq_sgn_ip, one_add_sgn_mul]
  by_cases h : ∀ i ∈ I, ip (x i) (y i) = z i
  · rw [ite_of_pos h, Finset.prod_congr rfl (fun i hi => ite_of_pos (h i hi) _ _),
      Finset.prod_const]
  · rw [ite_of_neg h]
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ I, ¬ ip (x i) (y i) = z i := by
      by_contra hc
      exact h fun i hi => by_contra fun hne => hc ⟨i, hi, hne⟩
    exact (Finset.prod_eq_zero hi (ite_of_neg hne _ _)).symm

/-- **Fourier counting identity.**
`2^{|I|} · #{(x, y) ∈ A × B : IP^I(x, y) = z_I} = ∑_{S ⊆ I} (-1)^{⟨z, S⟩} corr_S(A, B)`. -/
theorem hitCount_identity (I : Finset β) (z : β → Bool) (A B : Finset (β → ι → Bool)) :
    (2 : ℝ) ^ I.card * hitCount I z A B = ∑ S ∈ I.powerset, signOn S z * corr S A B := by
  have hpt : ∀ x y : β → ι → Bool,
      (2 : ℝ) ^ I.card * (if ∀ i ∈ I, ip (x i) (y i) = z i then 1 else 0) =
        ∑ S ∈ I.powerset, signOn S z * chiS S x y := by
    intro x y
    rw [← indicator_expand, mul_ite, mul_one, mul_zero]
  unfold hitCount
  calc (2 : ℝ) ^ I.card * ((A ×ˢ B).filter fun p => ∀ i ∈ I, ip (p.1 i) (p.2 i) = z i).card
      = ∑ x ∈ A, ∑ y ∈ B, ∑ S ∈ I.powerset, signOn S z * chiS S x y := by
        rw [Finset.natCast_card_filter, Finset.mul_sum, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y
    _ = ∑ S ∈ I.powerset, ∑ x ∈ A, ∑ y ∈ B, signOn S z * chiS S x y := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = _ := by simp only [corr, Finset.mul_sum]

/-- **Correlation bound from blockwise density.** If every fiber of `A` (resp. `B`) on `S`
has size at most `c_A |A| / 2^{d|S|}` (resp. `c_B |B| / 2^{d|S|}`) and
`2^{|ι||S|} · 2^{2m|S|} · c_A c_B ≤ 2^{2d|S|}`, then `|corr_S(A, B)| ≤ |A| |B| / 2^{m|S|}`. -/
theorem abs_corr_le_of_dense (S : Finset β) (A B : Finset (β → ι → Bool)) (d m cA cB : ℕ)
    (hA : ∀ x ∈ A, fibc S A x * 2 ^ (d * S.card) ≤ cA * A.card)
    (hB : ∀ y ∈ B, fibc S B y * 2 ^ (d * S.card) ≤ cB * B.card)
    (hpar : (2 ^ Fintype.card ι) ^ S.card * (2 ^ (m * S.card)) ^ 2 * (cA * cB) ≤
      (2 ^ (d * S.card)) ^ 2) :
    |corr S A B| ≤ ((2 : ℝ) ^ (m * S.card))⁻¹ * (A.card * B.card) := by
  set s := S.card with hs
  have hsA : (∑ x ∈ A, fibc S A x) * 2 ^ (d * s) ≤ cA * A.card * A.card := by
    rw [Finset.sum_mul]
    calc ∑ x ∈ A, fibc S A x * 2 ^ (d * s) ≤ ∑ _x ∈ A, cA * A.card := Finset.sum_le_sum hA
      _ = cA * A.card * A.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hsB : (∑ y ∈ B, fibc S B y) * 2 ^ (d * s) ≤ cB * B.card * B.card := by
    rw [Finset.sum_mul]
    calc ∑ y ∈ B, fibc S B y * 2 ^ (d * s) ≤ ∑ _y ∈ B, cB * B.card := Finset.sum_le_sum hB
      _ = cB * B.card * B.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hNat : (2 ^ Fintype.card ι) ^ s * (2 ^ (m * s)) ^ 2 *
      ((∑ x ∈ A, fibc S A x) * 2 ^ (d * s)) * ((∑ y ∈ B, fibc S B y) * 2 ^ (d * s)) ≤
        (2 ^ (d * s)) ^ 2 * (A.card * B.card) ^ 2 := by
    calc _ ≤ (2 ^ Fintype.card ι) ^ s * (2 ^ (m * s)) ^ 2 * (cA * A.card * A.card) *
          (cB * B.card * B.card) := by gcongr
      _ = ((2 ^ Fintype.card ι) ^ s * (2 ^ (m * s)) ^ 2 * (cA * cB)) *
          (A.card * B.card) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hpar
  have hNatR : ((2 : ℝ) ^ Fintype.card ι) ^ s * ((2 : ℝ) ^ (m * s)) ^ 2 *
      ((∑ x ∈ A, (fibc S A x : ℝ)) * (2 : ℝ) ^ (d * s)) *
        ((∑ y ∈ B, (fibc S B y : ℝ)) * (2 : ℝ) ^ (d * s)) ≤
        ((2 : ℝ) ^ (d * s)) ^ 2 * ((A.card : ℝ) * B.card) ^ 2 := by
    exact_mod_cast hNat
  have hL := block_lindsey_sq S A B
  rw [← hs] at hL
  set E : ℝ := (2 : ℝ) ^ (m * s)
  set D : ℝ := (2 : ℝ) ^ (d * s)
  set P : ℝ := (A.card : ℝ) * B.card
  have hE : 0 < E := by positivity
  have hD : 0 < D := by positivity
  have hP : 0 ≤ P := by positivity
  have h1 : corr S A B ^ 2 * E ^ 2 * D ^ 2 ≤ P ^ 2 * D ^ 2 := by
    have hc : corr S A B ^ 2 ≤ ((2 : ℝ) ^ Fintype.card ι) ^ s *
        (∑ x ∈ A, (fibc S A x : ℝ)) * (∑ y ∈ B, (fibc S B y : ℝ)) := hL
    calc corr S A B ^ 2 * E ^ 2 * D ^ 2
        ≤ (((2 : ℝ) ^ Fintype.card ι) ^ s * (∑ x ∈ A, (fibc S A x : ℝ)) *
            (∑ y ∈ B, (fibc S B y : ℝ))) * E ^ 2 * D ^ 2 := by gcongr
      _ = ((2 : ℝ) ^ Fintype.card ι) ^ s * E ^ 2 * ((∑ x ∈ A, (fibc S A x : ℝ)) * D) *
            ((∑ y ∈ B, (fibc S B y : ℝ)) * D) := by ring
      _ ≤ D ^ 2 * P ^ 2 := hNatR
      _ = P ^ 2 * D ^ 2 := by ring
  have h2 : corr S A B ^ 2 * E ^ 2 ≤ P ^ 2 := le_of_mul_le_mul_right h1 (by positivity)
  have h3 : corr S A B ^ 2 ≤ (E⁻¹ * P) ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h2
  exact abs_le_of_sq_le_sq h3 (by positivity)

/-- A linear upper bound on `(1 + t)^k` valid while `2 k t ≤ 1`. -/
theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) : ∀ k : ℕ, 2 * k * t ≤ 1 → (1 + t) ^ k ≤ 1 + 2 * k * t
  | 0, _ => by simp
  | k + 1, h => by
    push_cast at h ⊢
    have hk : 2 * (k : ℝ) * t ≤ 1 := by nlinarith
    have ih := one_add_pow_le t ht k hk
    rw [pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + t)
    have h2 := mul_nonneg ht (sub_nonneg.mpr hk)
    nlinarith

/-- The sum of `t^{|S|}` over the nonempty subsets `S ⊆ I` equals `(1 + t)^{|I|} - 1`. -/
theorem sum_nonempty_pow (I : Finset β) (t : ℝ) :
    ∑ S ∈ I.powerset.erase ∅, t ^ S.card = (1 + t) ^ I.card - 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow t 1 I
  simp only [one_pow, mul_one] at h
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at h
  simp only [Finset.card_empty, pow_zero] at h
  rw [add_comm t 1] at h
  linarith

/-- Per-block parameter condition implies the per-set condition for every nonempty set. -/
theorem param_pow (k m d c s : ℕ) (hs : 1 ≤ s)
    (hpar : 2 ^ k * (2 ^ m) ^ 2 * c ≤ (2 ^ d) ^ 2) :
    (2 ^ k) ^ s * (2 ^ (m * s)) ^ 2 * c ≤ (2 ^ (d * s)) ^ 2 := by
  have h1 : c ≤ c ^ s := Nat.le_self_pow (by omega) _
  have h2 : (2 ^ k * (2 ^ m) ^ 2 * c) ^ s ≤ ((2 ^ d) ^ 2) ^ s := Nat.pow_le_pow_left hpar s
  calc (2 ^ k) ^ s * (2 ^ (m * s)) ^ 2 * c ≤ (2 ^ k) ^ s * (2 ^ (m * s)) ^ 2 * c ^ s :=
        Nat.mul_le_mul_left _ h1
    _ = (2 ^ k * (2 ^ m) ^ 2 * c) ^ s := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ ((2 ^ d) ^ 2) ^ s := h2
    _ = (2 ^ (d * s)) ^ 2 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring

/-- Blockwise density of a set `A` on the coordinate set `J` with per-block min-entropy `d` and
slack `c`: every fiber on every `S ⊆ J` has size at most `c |A| / 2^{d|S|}`. With `c = 1` this is
the `δ = d / b` blockwise min-entropy condition `H_∞(A_S) ≥ d |S|`. -/
def DenseOn (J : Finset β) (d c : ℕ) (A : Finset (β → ι → Bool)) : Prop :=
  ∀ S ⊆ J, ∀ x ∈ A, fibc S A x * 2 ^ (d * S.card) ≤ c * A.card

/-- **Blockwise hitting lemma (counting form).** If `A` and `B` are blockwise dense on `I` with
slacks `c_A, c_B`, the per-block parameters satisfy `2^{|ι|} · 2^{2m} · c_A c_B ≤ 2^{2d}`, and
`4 |I| ≤ 2^m`, then for every target `z` at least half of the expected `2^{-|I|} |A| |B|` pairs
of `A × B` are mapped to `z` on `I`. -/
theorem dense_pair_hitCount (I : Finset β) (z : β → Bool) (A B : Finset (β → ι → Bool))
    (d m cA cB : ℕ)
    (hA : DenseOn I d cA A) (hB : DenseOn I d cB B)
    (hpar : 2 ^ Fintype.card ι * (2 ^ m) ^ 2 * (cA * cB) ≤ (2 ^ d) ^ 2)
    (hm : 4 * I.card ≤ 2 ^ m) :
    (A.card : ℝ) * B.card ≤ 2 * 2 ^ I.card * hitCount I z A B := by
  set P : ℝ := (A.card : ℝ) * B.card with hPdef
  set t : ℝ := ((2 : ℝ) ^ m)⁻¹ with htdef
  have ht : 0 ≤ t := by positivity
  have hP : 0 ≤ P := by positivity
  have hid := hitCount_identity I z A B
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at hid
  simp only [signOn, Finset.prod_empty, one_mul, corr_empty] at hid
  have hterm : ∀ S ∈ I.powerset.erase ∅, |(∏ i ∈ S, sgn (z i)) * corr S A B| ≤ t ^ S.card * P := by
    intro S hS
    have hSI : S ⊆ I := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hS
    have hs1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    rw [abs_mul]
    have hsg : |∏ i ∈ S, sgn (z i)| = 1 := abs_signOn S z
    rw [hsg, one_mul]
    have hc := abs_corr_le_of_dense S A B d m cA cB (hA S hSI) (hB S hSI)
      (param_pow _ m d (cA * cB) S.card hs1 hpar)
    rw [pow_mul, ← inv_pow] at hc
    exact hc
  have hsum : |∑ S ∈ I.powerset.erase ∅, (∏ i ∈ S, sgn (z i)) * corr S A B| ≤ P / 2 := by
    calc _ ≤ ∑ S ∈ I.powerset.erase ∅, |(∏ i ∈ S, sgn (z i)) * corr S A B| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ I.powerset.erase ∅, t ^ S.card * P := Finset.sum_le_sum hterm
      _ = ((1 + t) ^ I.card - 1) * P := by rw [← Finset.sum_mul, sum_nonempty_pow]
      _ ≤ (2 * I.card * t) * P := by
          have hkt : 2 * (I.card : ℝ) * t ≤ 1 := by
            have h4 : (4 : ℝ) * I.card ≤ 2 ^ m := by exact_mod_cast hm
            have h2m : (0 : ℝ) < 2 ^ m := by positivity
            rw [htdef, ← div_eq_mul_inv, div_le_one h2m]
            linarith [Nat.cast_nonneg (α := ℝ) I.card]
          have := one_add_pow_le t ht I.card hkt
          exact mul_le_mul_of_nonneg_right (by linarith) hP
      _ ≤ P / 2 := by
          have hkt : 2 * (I.card : ℝ) * t ≤ 1 / 2 := by
            have h4 : (4 : ℝ) * I.card ≤ 2 ^ m := by exact_mod_cast hm
            have h2m : (0 : ℝ) < 2 ^ m := by positivity
            rw [htdef, ← div_eq_mul_inv, div_le_iff₀ h2m]
            linarith
          nlinarith
  have hlow := neg_abs_le (∑ S ∈ I.powerset.erase ∅, (∏ i ∈ S, sgn (z i)) * corr S A B)
  linarith

/-- **Blockwise hitting lemma (full-range form).** Under the hypotheses of
`dense_pair_hitCount`, if `A` and `B` are nonempty then every target `z` is hit on `I`:
there are `x ∈ A`, `y ∈ B` with `IP(x_i, y_i) = z_i` for all `i ∈ I`. -/
theorem dense_pair_hits (I : Finset β) (z : β → Bool) (A B : Finset (β → ι → Bool))
    (d m cA cB : ℕ)
    (hA : DenseOn I d cA A) (hB : DenseOn I d cB B)
    (hpar : 2 ^ Fintype.card ι * (2 ^ m) ^ 2 * (cA * cB) ≤ (2 ^ d) ^ 2)
    (hm : 4 * I.card ≤ 2 ^ m) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ I, ip (x i) (y i) = z i := by
  have h := dense_pair_hitCount I z A B d m cA cB hA hB hpar hm
  have hP : (0 : ℝ) < (A.card : ℝ) * B.card := by
    have h1 : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
    have h2 : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
    positivity
  have hpos : 0 < hitCount I z A B := by
    by_contra h0
    have h0' : hitCount I z A B = 0 := by omega
    rw [h0'] at h
    simp at h
    linarith
  unfold hitCount at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_product] at hp
  exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2⟩

end Hitting

/-! ## Section 5: The inner-product instance of the hitting lemma -/

/-- **Hitting lemma for `IP_b` at logarithmic block length.** Let `A, B ⊆ ({0,1}^b)^n` both have
blockwise min-entropy at least `d` bits per block on a coordinate set `I` (exact density, no
slack). If `b + 2m ≤ 2d` and `4 |I| ≤ 2^m`, then `IP_b^I(A × B)` is all of `{0,1}^I`. For the rate
`δ = d / b = 3/4` this requires only `b ≥ 4m`, i.e. `b = 4 ⌈log₂(4n)⌉` suffices. -/
theorem ip_dense_pair_hits_all {n b : ℕ} (I : Finset (Fin n)) (z : Fin n → Bool)
    (A B : Finset (Fin n → Fin b → Bool)) (d m : ℕ)
    (hA : DenseOn I d 1 A) (hB : DenseOn I d 1 B) (hpar : b + 2 * m ≤ 2 * d)
    (hm : 4 * I.card ≤ 2 ^ m) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ I, ip (x i) (y i) = z i := by
  refine dense_pair_hits I z A B d m 1 1 hA hB ?_ hm hAne hBne
  have h1 : 2 ^ b * (2 ^ m) ^ 2 * (1 * 1) = 2 ^ (b + 2 * m) := by ring
  have h2 : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by ring
  rw [Fintype.card_fin, h1, h2]
  exact Nat.pow_le_pow_right (by norm_num) hpar

/-- The rate-`3/4` instance: blockwise min-entropy rate `d / b ≥ 3/4` on both sides and block
length `b ≥ 4m` with `4 |I| ≤ 2^m` force full range. -/
theorem ip_rate_three_quarters_hits_all {n b : ℕ} (I : Finset (Fin n)) (z : Fin n → Bool)
    (A B : Finset (Fin n → Fin b → Bool)) (d m : ℕ)
    (hA : DenseOn I d 1 A) (hB : DenseOn I d 1 B) (hrate : 3 * b ≤ 4 * d) (hbm : 4 * m ≤ b)
    (hm : 4 * I.card ≤ 2 ^ m) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ I, ip (x i) (y i) = z i :=
  ip_dense_pair_hits_all I z A B d m hA hB (by omega) hm hAne hBne

/-! ## Section 6: Lifted functions, lifted search problems, and the simulation upper bound -/

open PNP.DeterministicQueryLiftingCore

section Lift

variable {n b : ℕ}

/-- The `n`-fold inner-product composition `IP_b^n(x, y) = (IP_b(x_1, y_1), …, IP_b(x_n, y_n))`. -/
def liftIP (x y : Fin n → Fin b → Bool) : Fin n → Bool := fun i => ip (x i) (y i)

/-- The lifted function `f ∘ IP_b^n`. -/
def liftedIPFn {α : Type} (f : (Fin n → Bool) → α) :
    (Fin n → Fin b → Bool) → (Fin n → Fin b → Bool) → α :=
  fun x y => f (liftIP x y)

/-- The lifted search problem `S ∘ IP_b^n`: `a` is a valid answer on `(x, y)` iff it is valid for
`S` on `IP_b^n(x, y)`. -/
def liftedIPRel {α : Type} (R : (Fin n → Bool) → α → Prop) :
    (Fin n → Fin b → Bool) → (Fin n → Fin b → Bool) → α → Prop :=
  fun x y a => R (liftIP x y) a

/-- Alice announces the bits `js` of her block `i`, recording them in `acc`; the continuation
receives the recorded block. -/
def sendBlock {α : Type} (i : Fin n) :
    List (Fin b) → (Fin b → Bool) →
      ((Fin b → Bool) → DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) α) →
        DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) α
  | [], acc, k => k acc
  | j :: js, acc, k =>
      .alice (fun x => x i j) (sendBlock i js (Function.update acc j false) k)
        (sendBlock i js (Function.update acc j true) k)

/-- Executing `sendBlock` hands the continuation the announced bits of Alice's block. -/
theorem sendBlock_eval {α : Type} (i : Fin n) :
    ∀ (js : List (Fin b)) (acc : Fin b → Bool)
      (k : (Fin b → Bool) → DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) α)
      (x y : Fin n → Fin b → Bool),
      (sendBlock i js acc k).eval x y = (k (fun j => if j ∈ js then x i j else acc j)).eval x y
  | [], acc, k, x, y => by simp [sendBlock]
  | j :: js, acc, k, x, y => by
    have hstep : (sendBlock i (j :: js) acc k).eval x y =
        (sendBlock i js (Function.update acc j (x i j)) k).eval x y := by
      simp only [sendBlock, DetCommProtocol.eval]
      cases h : x i j <;> simp
    rw [hstep, sendBlock_eval i js]
    congr 2
    funext j'
    by_cases hj : j' ∈ js
    · simp [hj]
    · by_cases hjj : j' = j
      · subst hjj
        simp [hj]
      · simp [hj, hjj, Function.update]

/-- Announcing the bits `js` costs `|js|` bits on top of the continuation. -/
theorem sendBlock_ccCost {α : Type} (i : Fin n) (C : ℕ) :
    ∀ (js : List (Fin b)) (acc : Fin b → Bool)
      (k : (Fin b → Bool) → DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) α),
      (∀ v, (k v).ccCost ≤ C) → (sendBlock i js acc k).ccCost ≤ js.length + C
  | [], acc, k, hk => by simpa [sendBlock] using hk acc
  | j :: js, acc, k, hk => by
    simp only [sendBlock, DetCommProtocol.ccCost, List.length_cons]
    have h0 := sendBlock_ccCost i C js (Function.update acc j false) k hk
    have h1 := sendBlock_ccCost i C js (Function.update acc j true) k hk
    omega

/-- The trivial simulation protocol: for every query `i` of the decision tree, Alice sends her
`b`-bit block `x_i` and Bob answers with the gadget value `IP_b(x_i, y_i)`. -/
def protoOfDT {α : Type} :
    QueryDT n α → DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) α
  | .leaf a => .leaf a
  | .branch i k =>
      sendBlock i (List.finRange b) (fun _ => false)
        (fun v => .bob (fun y => ip v (y i)) (protoOfDT (k false)) (protoOfDT (k true)))

/-- The simulation protocol computes the decision tree on the lifted input `IP_b^n(x, y)`. -/
theorem protoOfDT_eval {α : Type} :
    ∀ (t : QueryDT n α) (x y : Fin n → Fin b → Bool),
      (protoOfDT (b := b) t).eval x y = t.eval (liftIP x y)
  | .leaf a, x, y => rfl
  | .branch i k, x, y => by
    simp only [protoOfDT]
    rw [sendBlock_eval]
    have hv : (fun j => if j ∈ List.finRange b then x i j else false) = x i := by
      funext j
      simp
    rw [hv]
    simp only [DetCommProtocol.eval, PNP.QueryTFNP.QueryDT.eval, liftIP]
    rcases Bool.eq_false_or_eq_true (ip (x i) (y i)) with h | h
    · simp only [h, ite_true]
      exact protoOfDT_eval (k true) x y
    · simp only [h, Bool.false_eq_true, ite_false]
      exact protoOfDT_eval (k false) x y

/-- The simulation protocol communicates at most `(b + 1)` bits per decision-tree query. -/
theorem protoOfDT_ccCost {α : Type} :
    ∀ t : QueryDT n α, (protoOfDT (b := b) t).ccCost ≤ dtDepth t * (b + 1)
  | .leaf a => by simp [protoOfDT, DetCommProtocol.ccCost]
  | .branch i k => by
    simp only [protoOfDT, dtDepth]
    have h0 := protoOfDT_ccCost (k false)
    have h1 := protoOfDT_ccCost (k true)
    have hC : ∀ v : Fin b → Bool,
        (DetCommProtocol.bob (fun y : Fin n → Fin b → Bool => ip v (y i))
          (protoOfDT (b := b) (k false)) (protoOfDT (k true))).ccCost ≤
            max (dtDepth (k false)) (dtDepth (k true)) * (b + 1) + 1 := by
      intro v
      simp only [DetCommProtocol.ccCost]
      have hm0 : dtDepth (k false) * (b + 1) ≤ max (dtDepth (k false)) (dtDepth (k true)) * (b + 1) :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have hm1 : dtDepth (k true) * (b + 1) ≤ max (dtDepth (k false)) (dtDepth (k true)) * (b + 1) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      omega
    have := sendBlock_ccCost i _ (List.finRange b) (fun _ => false) _ hC
    rw [List.length_finRange] at this
    calc _ ≤ b + (max (dtDepth (k false)) (dtDepth (k true)) * (b + 1) + 1) := this
      _ = (max (dtDepth (k false)) (dtDepth (k true)) + 1) * (b + 1) := by ring

/-- **Simulation upper bound.** `D^{cc}(S ∘ IP_b^n) ≤ D^{dt}(S) · (b + 1)` for every search
problem `S` (and hence for every function). -/
theorem liftedIPRel_cc_upper_bound {α : Type} (R : (Fin n → Bool) → α → Prop) (d : ℕ)
    (h : HasRelDTDepth R d) : HasRelCCCost (liftedIPRel (b := b) R) (d * (b + 1)) := by
  obtain ⟨t, hdep, hsolve⟩ := h
  refine ⟨protoOfDT t, ?_, ?_⟩
  · exact (protoOfDT_ccCost t).trans (Nat.mul_le_mul_right _ hdep)
  · intro x y
    show R (liftIP x y) ((protoOfDT t).eval x y)
    rw [protoOfDT_eval]
    exact hsolve _

end Lift

/-! ## Section 7: Interface lemmas for fibers, slices, and symmetry -/

section Interface

variable {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- Membership in a fiber: lying in `A` and agreeing with `x` on `S`. -/
theorem mem_fiberOn (S : Finset β) (A : Finset (β → ι → Bool)) (x x' : β → ι → Bool) :
    x' ∈ fiberOn S A x ↔ x' ∈ A ∧ ∀ i ∈ S, x' i = x i := by
  simp [fiberOn]

/-- A fiber of `A` is a subset of `A`. -/
theorem fiberOn_subset (S : Finset β) (A : Finset (β → ι → Bool)) (x : β → ι → Bool) :
    fiberOn S A x ⊆ A :=
  Finset.filter_subset _ _

/-- Fibers are monotone in the underlying set. -/
theorem fiberOn_mono (S : Finset β) {A A' : Finset (β → ι → Bool)} (h : A' ⊆ A)
    (x : β → ι → Bool) : fiberOn S A' x ⊆ fiberOn S A x :=
  Finset.filter_subset_filter _ h

/-- The fiber on the empty block set is the whole set. -/
theorem fiberOn_empty (A : Finset (β → ι → Bool)) (x : β → ι → Bool) : fiberOn ∅ A x = A := by
  ext x'
  simp [fiberOn]

/-- A projection class with no representative in `R` is empty. -/
theorem projCount_eq_zero (S : Finset β) (R : Finset (β → ι → Bool)) (v : β → ι → Bool)
    (h : ∀ x ∈ R, projOn S x ≠ v) : projCount S R v = 0 := by
  unfold projCount
  rw [Finset.filter_eq_empty_iff.mpr h]
  simp

/-- The slice of `O` consistent with the gadget outputs `z` on `I` against a fixed point `x`:
`{y ∈ O : IP(x_i, y_i) = z_i for all i ∈ I}`. -/
def sliceOn (I : Finset β) (z : β → Bool) (O : Finset (β → ι → Bool)) (x : β → ι → Bool) :
    Finset (β → ι → Bool) :=
  O.filter fun y => ∀ i ∈ I, ip (x i) (y i) = z i

/-- Membership in a slice: lying in `O` and realizing `z` on `I` against `x`. -/
theorem mem_sliceOn (I : Finset β) (z : β → Bool) (O : Finset (β → ι → Bool))
    (x y : β → ι → Bool) : y ∈ sliceOn I z O x ↔ y ∈ O ∧ ∀ i ∈ I, ip (x i) (y i) = z i := by
  simp [sliceOn]

/-- A slice of `O` is a subset of `O`. -/
theorem sliceOn_subset (I : Finset β) (z : β → Bool) (O : Finset (β → ι → Bool))
    (x : β → ι → Bool) : sliceOn I z O x ⊆ O :=
  Finset.filter_subset _ _

/-- The inner-product gadget is symmetric. -/
theorem ip_comm (u v : ι → Bool) : ip u v = ip v u := by
  unfold ip
  simp only [Bool.and_comm]

/-- The blockwise character is symmetric. -/
theorem chiS_comm (S : Finset β) (x y : β → ι → Bool) : chiS S x y = chiS S y x := by
  unfold chiS chi chiBit
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Bool.and_comm]

/-- One-sided Fourier counting identity for a fixed point `x`:
`2^{|I|} · |sliceOn I z O x| = ∑_{S ⊆ I} (-1)^{⟨z, S⟩} ∑_{y ∈ O} χ_S(y, x)`. -/
theorem one_sided_identity (I : Finset β) (z : β → Bool) (O : Finset (β → ι → Bool))
    (x : β → ι → Bool) :
    (2 : ℝ) ^ I.card * (sliceOn I z O x).card = ∑ S ∈ I.powerset, signOn S z * charSum S O x := by
  unfold sliceOn
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  have hpt : ∀ y ∈ O, (2 : ℝ) ^ I.card * (if ∀ i ∈ I, ip (x i) (y i) = z i then 1 else 0) =
      ∑ S ∈ I.powerset, signOn S z * chiS S y x := by
    intro y _
    rw [mul_ite, mul_one, mul_zero, indicator_expand I z x y]
    exact Finset.sum_congr rfl fun S _ => by rw [chiS_comm]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  simp only [charSum, Finset.mul_sum]

end Interface

end PNP.LowDiscrepancyGadgetCore
