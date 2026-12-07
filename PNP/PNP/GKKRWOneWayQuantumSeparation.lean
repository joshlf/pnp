/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKRWHiddenMatchingQuantumCore
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Perm

/-!
# The `Ω(√n)` Classical One-Way Lower Bound for Boolean Hidden Matching

This module proves the classical half of the exponential separation of Gavinsky, Kempe,
Kerenidis, Raz, and de Wolf, *Exponential Separation for One-Way Quantum Communication
Complexity, with Applications to Cryptography*, SIAM J. Comput. 38(5):1695–1708 (2008),
`doi:10.1137/070706550`, and combines it with the quantum upper bound of
`PNP.GKKRWHiddenMatchingQuantumCore`.

## The argument

* **Hard distribution.** Alice's input `x` is uniform on `{0,1}^n`. Bob's matching is obtained
  from a uniformly random bijection `σ : V ≃ [n]` from a fixed vertex set `V` consisting of `k`
  labelled edges and `n - 2k` isolated vertices (`layoutMatching`), and `w = M x ⊕ b^k` for a
  uniform answer bit `b` (`hardInput`). Every such input satisfies the promise.
* **Fiber bound (`fiber_success_le`).** For a fixed message fiber `A` and fixed matching, the
  number of correct answers is at most `|A| + (∑_{|v| odd} (∑_{x ∈ A} χ_v(M x))^2)^{1/2}`. The
  proof uses the exact Fourier identity for the bias between the YES and NO distributions of
  `w` (`bias_fourier_identity`): the coefficient at `v` vanishes when `|v|` is even and equals
  `2 ∑_{x ∈ A} χ_v(M x)` when `|v|` is odd. Then Cauchy–Schwarz and Plancherel apply.
* **Matching symmetry (`matching_symmetry_average`).** `χ_v(M_σ x) = χ_{S}(x)` for a set `S` of
  size `2|v|` that is a uniformly random `2|v|`-subset of `[n]` as `σ` varies, so the average of
  `(∑_{x ∈ A} χ_v(M_σ x))^2` over `σ` is `L_{2|v|}(A) / C(n, 2|v|)`, with `L_j` the level-`j`
  Fourier weight.
* **KKL and summation.** The KKL level bound of `PNP.GKKRWHypercontractivityKKLCore` together
  with `C(k, j) / C(n, 2j) ≤ (8 j k / n^2)^j` (`qCoef_le`) bounds the average squared bias of a
  fiber of density at least `2^{-C}` by `(2C^2 + 4)/n` (`level_series_le`).
* **Conclusion.** If `64k ≤ n` and `n ≥ 128 (c + 3)^2 + 256`, every deterministic `c`-bit
  one-way protocol answers at most a `79/128` fraction of the hard distribution correctly
  (`det_distributional_bound`), so no public-coin protocol has error `1/3`
  (`gkkrw_classical_one_way_lb`): `R^{1}_{1/3}(BHM) = Ω(√n)`.
* **Separation (`gkkrw_one_way_exponential_separation`).** For `n = 64k`, `BHM` has a one-way
  quantum protocol with at most `13 ⌈log₂ n⌉` qubits and error `1/3`, while every `c`-bit
  public-coin classical protocol with error `1/3` has `n < 128 (c + 3)^2 + 256`.
-/

set_option autoImplicit false

namespace PNP.GKKRWOneWayQuantumSeparation

open Finset
open PNP.GKKRWHypercontractivityKKLCore
open PNP.GKKRWHiddenMatchingQuantumCore

/-! ## Section 1: Weight classes and permutation symmetry -/

/-- The Hamming weight is the size of the support. -/
theorem wt_eq_card_filter {ι : Type*} [Fintype ι] (t : ι → Bool) :
    wt t = (univ.filter (fun p => t p = true)).card := by
  unfold wt
  rw [Finset.card_filter]

/-- Weights are invariant under relabelling by a bijection. -/
theorem wt_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (t : V → Bool) (σ : V ≃ W) :
    wt (t ∘ σ.symm) = wt t := by
  unfold wt
  exact Equiv.sum_comp σ.symm (fun p => if t p then 1 else 0)

/-- Weights are at most the size of the index type. -/
theorem wt_le_card {ι : Type*} [Fintype ι] (t : ι → Bool) : wt t ≤ Fintype.card ι := by
  rw [wt_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- The number of Boolean vectors of weight `r` on `V` is `C(|V|, r)`. -/
theorem card_wt_eq {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) :
    (univ.filter (fun t : V → Bool => wt t = r)).card = (Fintype.card V).choose r := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard r (univ : Finset V)]
  refine Finset.card_nbij' (fun t => univ.filter (fun p => t p = true))
    (fun S p => decide (p ∈ S)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [← wt_eq_card_filter, ht.2]⟩
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [wt_eq_card_filter]
    convert hS.2 using 2
    ext p
    simp
  · intro t _
    funext p
    simp
  · intro S _
    ext p
    simp

/-- Any two Boolean vectors of equal weight differ by a permutation of the index type. -/
theorem exists_perm_of_wt_eq {V : Type*} [Fintype V] [DecidableEq V] (t t' : V → Bool)
    (h : wt t = wt t') : ∃ τ : Equiv.Perm V, ∀ p, t' p = t (τ p) := by
  have h1 : Fintype.card {p // t' p = true} = Fintype.card {p // t p = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← wt_eq_card_filter, ← wt_eq_card_filter, h]
  have h2 : Fintype.card {p // ¬ t' p = true} = Fintype.card {p // ¬ t p = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  set e1 := Fintype.equivOfCardEq h1
  set e2 := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e1 e2, fun p => ?_⟩
  by_cases hp : t' p = true
  · have he : Equiv.subtypeCongr e1 e2 p = e1 ⟨p, hp⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hp]
    rw [he, hp]
    exact (e1 ⟨p, hp⟩).2.symm
  · have he : Equiv.subtypeCongr e1 e2 p = e2 ⟨p, hp⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hp]
    rw [he]
    have := (e2 ⟨p, hp⟩).2
    simp only [Bool.not_eq_true] at hp this
    rw [hp, this]

/-- Averages over bijections of a function of `t ∘ σ⁻¹` depend only on the weight of `t`. -/
theorem sum_equiv_comp_eq_of_wt_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (F : (W → Bool) → ℝ) (t t' : V → Bool) (h : wt t = wt t') :
    ∑ σ : V ≃ W, F (t' ∘ σ.symm) = ∑ σ : V ≃ W, F (t ∘ σ.symm) := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_wt_eq t t' h
  let e : (V ≃ W) ≃ (V ≃ W) :=
    { toFun := fun σ => τ.symm.trans σ
      invFun := fun σ => τ.trans σ
      left_inv := by intro σ; ext p; simp
      right_inv := by intro σ; ext p; simp }
  refine Fintype.sum_equiv e _ _ (fun σ => ?_)
  congr 1
  funext w
  simp only [Function.comp, e, Equiv.coe_fn_mk, Equiv.symm_trans_apply, Equiv.symm_symm]
  exact hτ (σ.symm w)

/-- **Permutation averaging.** For `t : V → Bool` of weight `r` and `|V| = |W|`,
`(∑_σ F(t ∘ σ⁻¹)) · #{weight-`r` vectors on `V`} = |V ≃ W| · ∑_{|s| = r} F(s)`. -/
theorem perm_average {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : (W → Bool) → ℝ) (t : V → Bool) :
    (∑ σ : V ≃ W, F (t ∘ σ.symm)) * ((univ.filter (fun s : V → Bool => wt s = wt t)).card : ℝ) =
      (Fintype.card (V ≃ W) : ℝ) * ∑ s : W → Bool, if wt s = wt t then F s else 0 := by
  have hG : ∑ t' ∈ univ.filter (fun s : V → Bool => wt s = wt t), ∑ σ : V ≃ W, F (t' ∘ σ.symm) =
      ((univ.filter (fun s : V → Bool => wt s = wt t)).card : ℝ) * ∑ σ : V ≃ W, F (t ∘ σ.symm) := by
    rw [Finset.sum_congr rfl (fun t' ht' => sum_equiv_comp_eq_of_wt_eq F t t' (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
      exact ht'.symm))]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hswap : ∑ t' ∈ univ.filter (fun s : V → Bool => wt s = wt t), ∑ σ : V ≃ W, F (t' ∘ σ.symm) =
      ∑ _σ : V ≃ W, ∑ s : W → Bool, if wt s = wt t then F s else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)) _ _ (fun t' => ?_)
    have hcomp : (σ.arrowCongr (Equiv.refl Bool)) t' = t' ∘ σ.symm := by
      funext w
      simp [Equiv.arrowCongr_apply]
    rw [hcomp, wt_comp_equiv]
  rw [hswap, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hG
  linarith [hG]

/-- Sums of a function of the weight over `{0,1}^k`, grouped by weight. -/
theorem sum_wt_fiber {k : ℕ} (G : ℕ → ℝ) :
    ∑ v : Fin k → Bool, G (wt v) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * G j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (k + 1)) (g := fun v => wt v)
    (fun v _ => by
      have := wt_le_card v
      rw [Fintype.card_fin] at this
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_congr rfl (fun v hv => by
    rw [(Finset.mem_filter.mp hv).2]), Finset.sum_const, nsmul_eq_mul]
  have := card_wt_eq (V := Fin k) j
  rw [Fintype.card_fin] at this
  rw [this]

/-! ## Section 2: The fiber bound -/

/-- `w ⊕ b^k`: exclusive-or of every entry of `w` with the bit `b`. -/
def xorConst {k : ℕ} (w : Fin k → Bool) (b : Bool) : Fin k → Bool := fun j => xor (w j) b

/-- `xorConst w false = w`. -/
@[simp] theorem xorConst_false {k : ℕ} (w : Fin k → Bool) : xorConst w false = w := by
  funext j
  simp [xorConst]

/-- Flipping all bits multiplies the character by `(-1)^{|v|}`. -/
theorem chi_xorConst_true {k : ℕ} (v w : Fin k → Bool) :
    chi v (xorConst w true) = (-1) ^ wt v * chi v w := by
  have : xorConst w true = fun j => !w j := by
    funext j
    simp [xorConst]
  rw [this, chi_not_right]

/-- The odd-level squared Fourier mass of the pushforward of `A` under `φ`:
`∑_{|v| odd} (∑_{x ∈ A} χ_v(φ x))^2`. -/
def oddSum {X : Type*} {k : ℕ} (A : Finset X) (φ : X → (Fin k → Bool)) : ℝ :=
  ∑ v : Fin k → Bool, if wt v % 2 = 1 then (∑ x ∈ A, chi v (φ x)) ^ 2 else 0

/-- Odd-level masses are nonnegative. -/
theorem oddSum_nonneg {X : Type*} {k : ℕ} (A : Finset X) (φ : X → (Fin k → Bool)) :
    0 ≤ oddSum A φ := by
  unfold oddSum
  refine Finset.sum_nonneg (fun v _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_refl _

/-- The count `N_b(w) = #{x ∈ A : φ(x) ⊕ b^k = w}`. -/
def fiberCount {X : Type*} {k : ℕ} (A : Finset X) (φ : X → (Fin k → Bool)) (b : Bool)
    (w : Fin k → Bool) : ℝ :=
  ∑ x ∈ A, if xorConst (φ x) b = w then 1 else 0

/-- **Exact Fourier identity for the bias.** The Fourier coefficient at `v` of the difference
`N_0 - N_1` of the YES and NO distributions of `w` is `(1 - (-1)^{|v|}) ∑_{x ∈ A} χ_v(φ x)`: it
vanishes for even `|v|` and equals `2 ∑_{x ∈ A} χ_v(φ x)` for odd `|v|`. -/
theorem bias_fourier_identity {X : Type*} {k : ℕ} (A : Finset X) (φ : X → (Fin k → Bool))
    (v : Fin k → Bool) :
    ∑ w, (fiberCount A φ false w - fiberCount A φ true w) * chi v w =
      (1 - (-1) ^ wt v) * ∑ x ∈ A, chi v (φ x) := by
  unfold fiberCount
  simp_rw [sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := univ)]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    xorConst_false, chi_xorConst_true]
  rw [← Finset.mul_sum]

/-- `(1 - (-1)^m)^2` is `4` for odd `m` and `0` for even `m`. -/
theorem one_sub_neg_one_pow_sq (m : ℕ) : (1 - (-1 : ℝ) ^ m) ^ 2 = if m % 2 = 1 then 4 else 0 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow]
    have : m % 2 = 0 := Nat.even_iff.mp h
    simp [this]
  · rw [h.neg_one_pow]
    have : m % 2 = 1 := Nat.odd_iff.mp h
    simp [this]
    norm_num

/-- **Fiber bound.** For a finite set `A`, a map `φ` to `{0,1}^k`, and any decoder `β`, the
number of pairs `(x, b)` with `x ∈ A` on which `β(φ(x) ⊕ b^k) = b` is at most
`|A| + (∑_{|v| odd} (∑_{x ∈ A} χ_v(φ x))^2)^{1/2}`. -/
theorem fiber_success_le {X : Type*} {k : ℕ} (A : Finset X) (φ : X → (Fin k → Bool))
    (β : (Fin k → Bool) → Bool) :
    ∑ x ∈ A, ∑ b : Bool, (if β (xorConst (φ x) b) = b then (1 : ℝ) else 0) ≤
      A.card + Real.sqrt (oddSum A φ) := by
  set N := fiberCount A φ with hN
  -- Rewrite the count through the fiber counts `N_b(w)`.
  have hswap : ∑ x ∈ A, ∑ b : Bool, (if β (xorConst (φ x) b) = b then (1 : ℝ) else 0) =
      ∑ w, ∑ b : Bool, N b w * (if β w = b then 1 else 0) := by
    have e1 : ∀ w b, N b w * (if β w = b then (1 : ℝ) else 0) =
        ∑ x ∈ A, (if xorConst (φ x) b = w then (if β w = b then (1 : ℝ) else 0) else 0) := by
      intro w b
      simp only [hN, fiberCount, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    have e2 : ∀ x b, (if β (xorConst (φ x) b) = b then (1 : ℝ) else 0) =
        ∑ w, (if xorConst (φ x) b = w then (if β w = b then (1 : ℝ) else 0) else 0) := by
      intro x b
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [e1, e2]
    calc ∑ x ∈ A, ∑ b : Bool, ∑ w,
          (if xorConst (φ x) b = w then (if β w = b then (1 : ℝ) else 0) else 0)
        = ∑ b : Bool, ∑ x ∈ A, ∑ w,
          (if xorConst (φ x) b = w then (if β w = b then (1 : ℝ) else 0) else 0) := Finset.sum_comm
      _ = ∑ b : Bool, ∑ w, ∑ x ∈ A,
          (if xorConst (φ x) b = w then (if β w = b then (1 : ℝ) else 0) else 0) :=
          Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = ∑ w, ∑ b : Bool, ∑ x ∈ A,
          (if xorConst (φ x) b = w then (if β w = b then (1 : ℝ) else 0) else 0) := Finset.sum_comm
  have hmax : ∀ w, ∑ b : Bool, N b w * (if β w = b then 1 else 0) ≤
      (N false w + N true w + |N false w - N true w|) / 2 := by
    intro w
    rw [Fintype.sum_bool]
    have h1 := le_abs_self (N false w - N true w)
    have h2 := neg_abs_le (N false w - N true w)
    cases β w <;> simp <;> linarith
  have hmass : ∀ b, ∑ w, N b w = A.card := by
    intro b
    simp only [hN, fiberCount]
    rw [Finset.sum_comm]
    simp
  -- Cauchy–Schwarz and Plancherel.
  set D : (Fin k → Bool) → ℝ := fun w => N false w - N true w with hD
  have hcs : (∑ w, |D w|) ^ 2 ≤ (2 : ℝ) ^ k * ∑ w, D w ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k → Bool)) (fun _ => (1 : ℝ))
      (fun w => |D w|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at this
    push_cast at this
    exact this
  have hplan : (2 : ℝ) ^ k * ∑ w, D w ^ 2 = 4 * oddSum A φ := by
    have h := plancherel D
    rw [Fintype.card_fin] at h
    rw [← h]
    unfold oddSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [hD, hN]
    rw [bias_fourier_identity, mul_pow, one_sub_neg_one_pow_sq]
    split_ifs <;> ring
  have hsqrt : ∑ w, |D w| ≤ 2 * Real.sqrt (oddSum A φ) := by
    have h0 : 0 ≤ 2 * Real.sqrt (oddSum A φ) := by positivity
    rw [← Real.sqrt_sq (Finset.sum_nonneg (fun w _ => abs_nonneg (D w)))]
    rw [show 2 * Real.sqrt (oddSum A φ) = Real.sqrt (4 * oddSum A φ) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [← hplan]
    exact hcs
  rw [hswap]
  calc ∑ w, ∑ b : Bool, N b w * (if β w = b then 1 else 0)
      ≤ ∑ w, (N false w + N true w + |N false w - N true w|) / 2 := Finset.sum_le_sum (fun w _ => hmax w)
    _ = ((∑ w, N false w) + (∑ w, N true w) + ∑ w, |D w|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (A.card + A.card + 2 * Real.sqrt (oddSum A φ)) / 2 := by
        rw [hmass false, hmass true]
        linarith
    _ = A.card + Real.sqrt (oddSum A φ) := by ring

/-- The trivial fiber bound: at most `2|A|` correct pairs. -/
theorem fiber_success_le_two {X : Type*} {k : ℕ} (A : Finset X) (φ : X → (Fin k → Bool))
    (β : (Fin k → Bool) → Bool) :
    ∑ x ∈ A, ∑ b : Bool, (if β (xorConst (φ x) b) = b then (1 : ℝ) else 0) ≤ 2 * A.card := by
  calc ∑ x ∈ A, ∑ b : Bool, (if β (xorConst (φ x) b) = b then (1 : ℝ) else 0)
      ≤ ∑ _x ∈ A, (2 : ℝ) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [Fintype.sum_bool]
        split_ifs <;> norm_num
    _ = 2 * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Section 3: The hard distribution -/

/-- The fixed vertex set: `k` labelled edges with two endpoints each, and `n - 2k` isolated
vertices. -/
abbrev HV (n k : ℕ) := (Fin k × Bool) ⊕ Fin (n - 2 * k)

/-- The fixed vertex set has `n` elements when `2k ≤ n`. -/
theorem card_HV {n k : ℕ} (hkn : 2 * k ≤ n) : Fintype.card (HV n k) = n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- A layout: a bijection from the fixed vertex set onto `[n]`. -/
abbrev Layout (n k : ℕ) := HV n k ≃ Fin n

/-- The matching determined by a layout: edge `j` joins the images of `(j, false)` and
`(j, true)`. -/
def layoutMatching {n k : ℕ} (σ : Layout n k) : Matching n k where
  u := fun j => σ (Sum.inl (j, false))
  v := fun j => σ (Sum.inl (j, true))
  inj := by
    rintro (a | a) (b | b) h <;> simp at h <;> simp [h]

/-- The hard input: matching `M_σ` and `w = M_σ x ⊕ b^k`. -/
def hardInput {n k : ℕ} (σ : Layout n k) (x : Fin n → Bool) (b : Bool) : BHMInput n k :=
  ⟨layoutMatching σ, xorConst ((layoutMatching σ).parity x) b⟩

/-- Every hard input is a promise instance with answer `b`. -/
theorem hardInput_promise {n k : ℕ} (σ : Layout n k) (x : Fin n → Bool) (b : Bool) :
    BHMPromise x (hardInput σ x b) b := by
  intro j
  simp [hardInput, xorConst]

/-- Lifting a parity vector `v ∈ {0,1}^k` to the vertex set: both endpoints of edge `j` get
`v_j`, isolated vertices get `0`. -/
def liftV {n k : ℕ} (v : Fin k → Bool) : HV n k → Bool
  | Sum.inl (j, _) => v j
  | Sum.inr _ => false

/-- The lifted vector has weight `2|v|`. -/
theorem wt_liftV {n k : ℕ} (v : Fin k → Bool) : wt (liftV (n := n) v) = 2 * wt v := by
  unfold wt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [liftV, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
    add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases Bool.eq_false_or_eq_true (v j) with h | h <;> simp [h]

/-- **Character transport.** `χ_v(M_σ x) = χ_{lift(v) ∘ σ⁻¹}(x)`. -/
theorem chi_parity_layout {n k : ℕ} (σ : Layout n k) (v : Fin k → Bool) (x : Fin n → Bool) :
    chi v ((layoutMatching σ).parity x) = chi (liftV v ∘ σ.symm) x := by
  unfold chi
  rw [← Equiv.prod_comp σ (fun i => sgn ((liftV v ∘ σ.symm) i && x i))]
  simp only [Function.comp, Equiv.symm_apply_apply]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, liftV, Bool.false_and, sgn_false, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [layoutMatching, Matching.parity]
  cases v j <;> cases x (σ (Sum.inl (j, true))) <;> cases x (σ (Sum.inl (j, false))) <;> simp

/-- **Matching symmetry.** Averaging over layouts turns the squared Fourier mass at `v` into
the level-`2|v|` Fourier weight divided by `C(n, 2|v|)`:
`(∑_σ (∑_{x ∈ A} χ_v(M_σ x))^2) · C(n, 2|v|) = |Layouts| · L_{2|v|}(A)`. -/
theorem matching_symmetry_average {n k : ℕ} (hkn : 2 * k ≤ n) (A : Finset (Fin n → Bool))
    (v : Fin k → Bool) :
    (∑ σ : Layout n k, (∑ x ∈ A, chi v ((layoutMatching σ).parity x)) ^ 2) *
        (n.choose (2 * wt v) : ℝ) =
      (Fintype.card (Layout n k) : ℝ) * levelWeight A (2 * wt v) := by
  have h := perm_average (fun s => fourierCount A s ^ 2) (liftV (n := n) v)
  rw [card_wt_eq, card_HV hkn, wt_liftV] at h
  simp_rw [chi_parity_layout]
  exact h

/-! ## Section 4: Binomial and series estimates -/

/-- The matching-symmetry coefficient `q_j = C(k, j) / C(n, 2j)`. -/
noncomputable def qCoef (n k j : ℕ) : ℝ := (k.choose j : ℝ) / (n.choose (2 * j) : ℝ)

/-- `(2j)! ≤ j! (2j)^j`. -/
theorem factorial_two_mul_le (j : ℕ) : (2 * j).factorial ≤ j.factorial * (2 * j) ^ j := by
  have h := Nat.factorial_mul_descFactorial (n := 2 * j) (k := j) (by omega)
  have e : 2 * j - j = j := by omega
  rw [e] at h
  rw [← h]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- **Binomial ratio bound.** `C(k, j) / C(n, 2j) ≤ (8 j k / n^2)^j` when `4j ≤ n + 2`. -/
theorem qCoef_le (n k j : ℕ) (hj : 4 * j ≤ n + 2) (hn : 0 < n) :
    qCoef n k j ≤ (8 * j * k / (n : ℝ) ^ 2) ^ j := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (k.choose j : ℝ) ≤ (k : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j k
  have hc2 : ((n + 1 - 2 * j : ℕ) : ℝ) ^ (2 * j) / (2 * j).factorial ≤ (n.choose (2 * j) : ℝ) :=
    Nat.pow_le_choose (2 * j) n
  have hbase : (n : ℝ) / 2 ≤ ((n + 1 - 2 * j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (4 : ℝ) * j ≤ n + 2 := by exact_mod_cast hj
    linarith
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hf2j : (0 : ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos (2 * j)
  have hfrel : ((2 * j).factorial : ℝ) ≤ j.factorial * (2 * j : ℝ) ^ j := by
    exact_mod_cast factorial_two_mul_le j
  have hden : ((n : ℝ) / 2) ^ (2 * j) / (2 * j).factorial ≤ (n.choose (2 * j) : ℝ) :=
    le_trans (by gcongr) hc2
  have hdenpos : (0 : ℝ) < ((n : ℝ) / 2) ^ (2 * j) / (2 * j).factorial := by positivity
  unfold qCoef
  calc (k.choose j : ℝ) / (n.choose (2 * j) : ℝ)
      ≤ ((k : ℝ) ^ j / j.factorial) / (((n : ℝ) / 2) ^ (2 * j) / (2 * j).factorial) :=
        div_le_div₀ (by positivity) hc1 hdenpos hden
    _ = (k : ℝ) ^ j * (2 * j).factorial / (j.factorial * ((n : ℝ) / 2) ^ (2 * j)) := by
        field_simp
    _ ≤ (k : ℝ) ^ j * (j.factorial * (2 * j : ℝ) ^ j) / (j.factorial * ((n : ℝ) / 2) ^ (2 * j)) := by
        gcongr
    _ = (k : ℝ) ^ j * (2 * j : ℝ) ^ j / (((n : ℝ) / 2) ^ 2) ^ j := by
        rw [← pow_mul]
        field_simp
    _ = (8 * j * k / (n : ℝ) ^ 2) ^ j := by
        rw [← mul_pow, ← div_pow]
        congr 1
        field_simp
        ring

/-- `x^j ≤ x (1/2)^{j-1}` for `0 ≤ x ≤ 1/2` and `j ≥ 1`. -/
theorem pow_le_mul_half_pow (x : ℝ) (j : ℕ) (hj : 1 ≤ j) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    x ^ j ≤ x * (1 / 2) ^ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx i) hx0

/-- **Per-level term bound.** If `1 ≤ j ≤ k`, `64k ≤ n`, and `128 C^2 + 256 ≤ n`, then
`q_j (2 (C/j + 1))^{2j} ≤ (C^2/n + j/n) (1/2)^{j-1}`. -/
theorem level_term_le (n k j C : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : 64 * k ≤ n)
    (hC : 128 * C ^ 2 + 256 ≤ n) :
    qCoef n k j * (2 * ((C : ℝ) / j + 1)) ^ (2 * j) ≤
      ((C : ℝ) ^ 2 / n + j / n) * (1 / 2) ^ (j - 1) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hkR : (64 : ℝ) * k ≤ n := by exact_mod_cast hk
  have hCR : (128 : ℝ) * (C : ℝ) ^ 2 + 256 ≤ n := by exact_mod_cast hC
  have hq := qCoef_le n k j (by omega) hn
  set y : ℝ := ((C : ℝ) + j) ^ 2 / (2 * j * n) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyhalf : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((C : ℝ) - j)]
  have hyle : y ≤ (C : ℝ) ^ 2 / n + j / n := by
    have hnum : ((C : ℝ) + j) ^ 2 ≤ 2 * j * ((C : ℝ) ^ 2 + j) := by
      nlinarith [sq_nonneg ((C : ℝ) - j), mul_le_mul_of_nonneg_right hjR (sq_nonneg (C : ℝ))]
    rw [hy, ← add_div, div_le_div_iff₀ (by positivity) hnR]
    nlinarith [mul_le_mul_of_nonneg_right hnum hnR.le]
  have hstep : (8 * j * k / (n : ℝ) ^ 2) * (2 * ((C : ℝ) / j + 1)) ^ 2 ≤ y := by
    have e : (8 * j * k / (n : ℝ) ^ 2) * (2 * ((C : ℝ) / j + 1)) ^ 2 =
        32 * k * ((C : ℝ) + j) ^ 2 / (j * (n : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e, hy, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ ((C : ℝ) + j) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hkR (mul_nonneg h1 (by positivity : (0 : ℝ) ≤ j * n))]
  calc qCoef n k j * (2 * ((C : ℝ) / j + 1)) ^ (2 * j)
      ≤ (8 * j * k / (n : ℝ) ^ 2) ^ j * (2 * ((C : ℝ) / j + 1)) ^ (2 * j) := by gcongr
    _ = ((8 * j * k / (n : ℝ) ^ 2) * (2 * ((C : ℝ) / j + 1)) ^ 2) ^ j := by
        rw [mul_pow (8 * (j : ℝ) * k / (n : ℝ) ^ 2) ((2 * ((C : ℝ) / j + 1)) ^ 2) j, ← pow_mul]
    _ ≤ y ^ j := pow_le_pow_left₀ (by positivity) hstep j
    _ ≤ y * (1 / 2) ^ (j - 1) := pow_le_mul_half_pow y j hj hy0 hyhalf
    _ ≤ ((C : ℝ) ^ 2 / n + j / n) * (1 / 2) ^ (j - 1) := by gcongr

/-- `∑_{i < N} (i + 1) (1/2)^i + 2 (N + 2) (1/2)^N = 4`. -/
theorem sum_succ_mul_half_pow (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) + 1) * (1 / 2) ^ i + 2 * ((N : ℝ) + 2) * (1 / 2) ^ N = 4 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    linarith [ih]

/-- `∑_{i < N} (i + 1) (1/2)^i ≤ 4`. -/
theorem sum_succ_mul_half_pow_le (N : ℕ) : ∑ i ∈ range N, ((i : ℝ) + 1) * (1 / 2) ^ i ≤ 4 := by
  have h := sum_succ_mul_half_pow N
  have : 0 ≤ 2 * ((N : ℝ) + 2) * (1 / 2) ^ N := by positivity
  linarith

/-- **Level series bound.** If `64k ≤ n` and `128 C^2 + 256 ≤ n`, then
`∑_{1 ≤ j ≤ k} q_j (2 (C/j + 1))^{2j} ≤ (2C^2 + 4)/n ≤ 1/64`. -/
theorem level_series_le (n k C : ℕ) (hk : 64 * k ≤ n) (hC : 128 * C ^ 2 + 256 ≤ n) :
    ∑ i ∈ range k, qCoef n k (i + 1) * (2 * ((C : ℝ) / (i + 1 : ℕ) + 1)) ^ (2 * (i + 1)) ≤
      1 / 64 := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (128 : ℝ) * (C : ℝ) ^ 2 + 256 ≤ n := by exact_mod_cast hC
  calc ∑ i ∈ range k, qCoef n k (i + 1) * (2 * ((C : ℝ) / (i + 1 : ℕ) + 1)) ^ (2 * (i + 1))
      ≤ ∑ i ∈ range k, (((C : ℝ) ^ 2 / n + ((i + 1 : ℕ) : ℝ) / n) * (1 / 2) ^ i) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have := level_term_le n k (i + 1) C (by omega)
          (by have := Finset.mem_range.mp hi; omega) hk hC
        simpa using this
    _ = ((C : ℝ) ^ 2 / n) * ∑ i ∈ range k, (1 / 2 : ℝ) ^ i +
          (1 / n) * ∑ i ∈ range k, ((i : ℝ) + 1) * (1 / 2) ^ i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        push_cast
        ring
    _ ≤ ((C : ℝ) ^ 2 / n) * 2 + (1 / n) * 4 := by
        gcongr
        · exact sum_geometric_two_le k
        · exact sum_succ_mul_half_pow_le k
    _ ≤ 1 / 64 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ hnR (by norm_num)]
        linarith

/-! ## Section 5: The distributional lower bound -/

/-- The number of correct answers of a deterministic protocol on the hard distribution,
summed over layouts `σ`, inputs `x`, and answer bits `b`. -/
noncomputable def distSuccess {n k c : ℕ} (P : OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c) :
    ℝ :=
  ∑ σ : Layout n k, ∑ x, ∑ b : Bool,
    if P.bob (P.alice x) (hardInput σ x b) = b then (1 : ℝ) else 0

/-- The message fiber `A_ℓ = {x : Alice sends ℓ}`. -/
def msgFiber {n k c : ℕ} (P : OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c)
    (ℓ : Fin (2 ^ c)) : Finset (Fin n → Bool) :=
  univ.filter (fun x => P.alice x = ℓ)

/-- Cauchy–Schwarz for square roots: `∑_i √(X_i) ≤ √(N ∑_i X_i)`. -/
theorem sum_sqrt_le {ι : Type*} (s : Finset ι) (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i) :
    ∑ i ∈ s, Real.sqrt (X i) ≤ Real.sqrt (s.card * ∑ i ∈ s, X i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (X i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  simp_rw [Real.sq_sqrt (hX _)] at h
  rw [← Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg (X i)))]
  exact Real.sqrt_le_sqrt h

/-- **Big-fiber bound.** If `A` has density at least `2^{-C}`, `64k ≤ n`, and
`128 C^2 + 256 ≤ n`, then `∑_σ (odd-level mass of A under M_σ) ≤ |Layouts| |A|^2 / 64`. -/
theorem big_fiber_oddSum_le {n k C : ℕ} (hk : 64 * k ≤ n) (hC : 128 * C ^ 2 + 256 ≤ n)
    (A : Finset (Fin n → Bool)) (hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card) :
    ∑ σ : Layout n k, oddSum A (layoutMatching σ).parity ≤
      (Fintype.card (Layout n k) : ℝ) * (A.card : ℝ) ^ 2 / 64 := by
  have hkn : 2 * k ≤ n := by omega
  set NL := (Fintype.card (Layout n k) : ℝ) with hNL
  have hNL0 : 0 ≤ NL := Nat.cast_nonneg _
  -- Per-weight contribution.
  set h : ℕ → ℝ := fun j => if j % 2 = 1 then NL * levelWeight A (2 * j) / (n.choose (2 * j) : ℝ)
    else 0 with hh
  have hper : ∀ v : Fin k → Bool, ∑ σ : Layout n k,
      (if wt v % 2 = 1 then (∑ x ∈ A, chi v ((layoutMatching σ).parity x)) ^ 2 else 0) = h (wt v) := by
    intro v
    simp only [hh]
    split_ifs with hodd
    · have hsym := matching_symmetry_average hkn A v
      have hpos : (0 : ℝ) < (n.choose (2 * wt v) : ℝ) := by
        have := wt_le_card v
        rw [Fintype.card_fin] at this
        exact_mod_cast Nat.choose_pos (by omega)
      rw [eq_div_iff hpos.ne']
      exact hsym
    · simp
  have hswap : ∑ σ : Layout n k, oddSum A (layoutMatching σ).parity = ∑ v : Fin k → Bool, h (wt v) := by
    unfold oddSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => hper v)
  rw [hswap, sum_wt_fiber, Finset.sum_range_succ']
  -- The weight-0 term vanishes.
  have h0 : h 0 = 0 := by simp [hh]
  rw [h0, mul_zero, add_zero]
  -- Bound each level by KKL.
  have hlev : ∀ i ∈ range k, (k.choose (i + 1) : ℝ) * h (i + 1) ≤
      NL * (A.card : ℝ) ^ 2 * (qCoef n k (i + 1) * (2 * ((C : ℝ) / (i + 1 : ℕ) + 1)) ^ (2 * (i + 1))) := by
    intro i hi
    have hik : i + 1 ≤ k := by have := Finset.mem_range.mp hi; omega
    have hpos : (0 : ℝ) < (n.choose (2 * (i + 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hkkl := kkl_level_k_bound A (2 * (i + 1)) C (by omega) hdens
    have e : 2 * (C : ℝ) / ((2 * (i + 1) : ℕ) : ℝ) = (C : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e] at hkkl
    simp only [hh]
    split_ifs
    · unfold qCoef
      have hc : (0 : ℝ) ≤ NL * (k.choose (i + 1) : ℝ) := by positivity
      calc (k.choose (i + 1) : ℝ) * (NL * levelWeight A (2 * (i + 1)) / (n.choose (2 * (i + 1)) : ℝ))
          = (NL * (k.choose (i + 1) : ℝ)) * levelWeight A (2 * (i + 1)) /
              (n.choose (2 * (i + 1)) : ℝ) := by ring
        _ ≤ (NL * (k.choose (i + 1) : ℝ)) * ((A.card : ℝ) ^ 2 *
              (2 * ((C : ℝ) / ((i + 1 : ℕ) : ℝ) + 1)) ^ (2 * (i + 1))) /
              (n.choose (2 * (i + 1)) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkkl hc) hpos.le
        _ = NL * (A.card : ℝ) ^ 2 * ((k.choose (i + 1) : ℝ) / (n.choose (2 * (i + 1)) : ℝ) *
              (2 * ((C : ℝ) / ((i + 1 : ℕ) : ℝ) + 1)) ^ (2 * (i + 1))) := by ring
    · rw [mul_zero]
      unfold qCoef
      positivity
  calc ∑ i ∈ range k, (k.choose (i + 1) : ℝ) * h (i + 1)
      ≤ ∑ i ∈ range k, NL * (A.card : ℝ) ^ 2 *
          (qCoef n k (i + 1) * (2 * ((C : ℝ) / (i + 1 : ℕ) + 1)) ^ (2 * (i + 1))) :=
        Finset.sum_le_sum hlev
    _ = NL * (A.card : ℝ) ^ 2 * ∑ i ∈ range k,
          qCoef n k (i + 1) * (2 * ((C : ℝ) / (i + 1 : ℕ) + 1)) ^ (2 * (i + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ NL * (A.card : ℝ) ^ 2 * (1 / 64) := by
        gcongr
        exact level_series_le n k C hk hC
    _ = NL * (A.card : ℝ) ^ 2 / 64 := by ring

/-- **Per-message bound.** For every message `ℓ`, the correct answers within its fiber,
summed over layouts, number at most `(9/8) |Layouts| |A_ℓ| + (7/8) |Layouts| 2^n / 2^C`. -/
theorem msg_success_le {n k c C : ℕ} (hk : 64 * k ≤ n) (hC : 128 * C ^ 2 + 256 ≤ n)
    (P : OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c) (ℓ : Fin (2 ^ c)) :
    ∑ σ : Layout n k, ∑ x ∈ msgFiber P ℓ, ∑ b : Bool,
        (if P.bob ℓ (hardInput σ x b) = b then (1 : ℝ) else 0) ≤
      (9 / 8) * (Fintype.card (Layout n k) : ℝ) * (msgFiber P ℓ).card +
        (7 / 8) * (Fintype.card (Layout n k) : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by
  set A := msgFiber P ℓ
  set NL := (Fintype.card (Layout n k) : ℝ) with hNL
  have hNL0 : 0 ≤ NL := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hcount : ∀ σ : Layout n k, ∑ x ∈ A, ∑ b : Bool,
      (if P.bob ℓ (hardInput σ x b) = b then (1 : ℝ) else 0) =
      ∑ x ∈ A, ∑ b : Bool, (if (fun w => P.bob ℓ ⟨layoutMatching σ, w⟩)
        (xorConst ((layoutMatching σ).parity x) b) = b then (1 : ℝ) else 0) := by
    intro σ
    rfl
  have h2C : (0 : ℝ) < (2 : ℝ) ^ C := by positivity
  by_cases hbig : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card
  · have hodd := big_fiber_oddSum_le (k := k) hk hC A hbig
    calc ∑ σ : Layout n k, ∑ x ∈ A, ∑ b : Bool,
          (if P.bob ℓ (hardInput σ x b) = b then (1 : ℝ) else 0)
        ≤ ∑ σ : Layout n k, ((A.card : ℝ) + Real.sqrt (oddSum A (layoutMatching σ).parity)) := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          rw [hcount σ]
          exact fiber_success_le A (layoutMatching σ).parity (fun w => P.bob ℓ ⟨layoutMatching σ, w⟩)
      _ = NL * A.card + ∑ σ : Layout n k, Real.sqrt (oddSum A (layoutMatching σ).parity) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ NL * A.card + Real.sqrt (NL * ∑ σ : Layout n k, oddSum A (layoutMatching σ).parity) := by
          gcongr
          have := sum_sqrt_le (univ : Finset (Layout n k))
            (fun σ => oddSum A (layoutMatching σ).parity) (fun σ => oddSum_nonneg _ _)
          rw [Finset.card_univ] at this
          exact this
      _ ≤ NL * A.card + NL * A.card / 8 := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          calc NL * ∑ σ : Layout n k, oddSum A (layoutMatching σ).parity
              ≤ NL * (NL * (A.card : ℝ) ^ 2 / 64) := mul_le_mul_of_nonneg_left hodd hNL0
            _ = (NL * A.card / 8) ^ 2 := by ring
      _ ≤ (9 / 8) * NL * A.card + (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by
          have : 0 ≤ (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by positivity
          linarith
  · push Not at hbig
    have hsmall : (A.card : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ C := by
      rw [le_div_iff₀ h2C]
      linarith
    calc ∑ σ : Layout n k, ∑ x ∈ A, ∑ b : Bool,
          (if P.bob ℓ (hardInput σ x b) = b then (1 : ℝ) else 0)
        ≤ ∑ _σ : Layout n k, 2 * (A.card : ℝ) := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          rw [hcount σ]
          exact fiber_success_le_two A (layoutMatching σ).parity
            (fun w => P.bob ℓ ⟨layoutMatching σ, w⟩)
      _ = NL * (2 * A.card) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (9 / 8) * NL * A.card + (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by
          nlinarith [mul_le_mul_of_nonneg_left hsmall hNL0]

/-- **Distributional bound.** If `64k ≤ n` and `128 (c + 3)^2 + 256 ≤ n`, every deterministic
`c`-bit one-way protocol is correct on at most a `79/128` fraction of the hard distribution. -/
theorem det_distributional_bound {n k c : ℕ} (hk : 64 * k ≤ n) (hC : 128 * (c + 3) ^ 2 + 256 ≤ n)
    (P : OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c) :
    distSuccess P ≤ (79 / 64) * (Fintype.card (Layout n k) : ℝ) * (2 : ℝ) ^ n := by
  set NL := (Fintype.card (Layout n k) : ℝ) with hNL
  have hNL0 : 0 ≤ NL := Nat.cast_nonneg _
  have hfib : distSuccess P = ∑ ℓ : Fin (2 ^ c), ∑ σ : Layout n k, ∑ x ∈ msgFiber P ℓ,
      ∑ b : Bool, (if P.bob ℓ (hardInput σ x b) = b then (1 : ℝ) else 0) := by
    unfold distSuccess
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Finset.sum_fiberwise univ P.alice (fun x => ∑ b : Bool,
      (if P.bob (P.alice x) (hardInput σ x b) = b then (1 : ℝ) else 0))]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' : P.alice x = ℓ := (Finset.mem_filter.mp hx).2
    rw [hx']
  have hcard : ∑ ℓ : Fin (2 ^ c), ((msgFiber P ℓ).card : ℝ) = (2 : ℝ) ^ n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → Bool)))
      (t := (univ : Finset (Fin (2 ^ c)))) (f := P.alice) (fun x _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    unfold msgFiber
    exact_mod_cast this.symm
  rw [hfib]
  calc ∑ ℓ : Fin (2 ^ c), ∑ σ : Layout n k, ∑ x ∈ msgFiber P ℓ, ∑ b : Bool,
        (if P.bob ℓ (hardInput σ x b) = b then (1 : ℝ) else 0)
      ≤ ∑ ℓ : Fin (2 ^ c), ((9 / 8) * NL * (msgFiber P ℓ).card +
          (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ (c + 3))) :=
        Finset.sum_le_sum (fun ℓ _ => msg_success_le hk hC P ℓ)
    _ = (9 / 8) * NL * (2 : ℝ) ^ n + (2 : ℝ) ^ c * ((7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ (c + 3))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = (79 / 64) * NL * (2 : ℝ) ^ n := by
        rw [pow_add]
        field_simp
        ring

/-- **Yao's principle for the hard distribution.** A public-coin protocol with error at most
`1/3` on every promise instance yields average success at least `(2/3)` on the hard
distribution, which a deterministic bound of `79/128` contradicts. -/
theorem rand_distributional_ge {n k c : ℕ}
    (P : OneWayRandProtocol (Fin n → Bool) (BHMInput n k) c) (hP : P.SolvesWithError BHMPromise (1 / 3)) :
    (4 / 3) * (Fintype.card (Layout n k) : ℝ) * (2 : ℝ) ^ n ≤
      ∑ r, P.μ r * distSuccess (⟨P.alice r, P.bob r⟩ : OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c) := by
  have hsum : ∑ r, P.μ r * distSuccess (⟨P.alice r, P.bob r⟩ :
      OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c) =
      ∑ σ : Layout n k, ∑ x, ∑ b : Bool, P.successProb x (hardInput σ x b) b := by
    unfold distSuccess OneWayRandProtocol.successProb
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  rw [hsum]
  calc (4 / 3) * (Fintype.card (Layout n k) : ℝ) * (2 : ℝ) ^ n
      = ∑ _σ : Layout n k, ∑ _x : Fin n → Bool, ∑ _b : Bool, (1 - 1 / 3 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ σ : Layout n k, ∑ x, ∑ b : Bool, P.successProb x (hardInput σ x b) b := by
        refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun x _ =>
          Finset.sum_le_sum (fun b _ => ?_)))
        exact hP x (hardInput σ x b) b (hardInput_promise σ x b)

/-- **GKKRW classical one-way lower bound.** If `64k ≤ n` and some `c`-bit public-coin one-way
protocol solves `BHM` with error at most `1/3`, then `n < 128 (c + 3)^2 + 256`; that is,
`R^{1}_{1/3}(BHM) ≥ √((n - 256)/128) - 3 = Ω(√n)`. -/
theorem gkkrw_classical_one_way_lb (n k c : ℕ) (hk : 64 * k ≤ n)
    (hcost : HasRandOneWayCost (BHMPromise (n := n) (k := k)) c (1 / 3)) :
    n < 128 * (c + 3) ^ 2 + 256 := by
  obtain ⟨P, hP⟩ := hcost
  by_contra hcon
  push Not at hcon
  have hkn : 2 * k ≤ n := by omega
  have hNLpos : (0 : ℝ) < (Fintype.card (Layout n k) : ℝ) := by
    have : Nonempty (Layout n k) := ⟨Fintype.equivOfCardEq (by rw [card_HV hkn, Fintype.card_fin])⟩
    exact_mod_cast Fintype.card_pos
  have hlow := rand_distributional_ge P hP
  have hup : ∑ r, P.μ r * distSuccess (⟨P.alice r, P.bob r⟩ :
      OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c) ≤
      (79 / 64) * (Fintype.card (Layout n k) : ℝ) * (2 : ℝ) ^ n := by
    calc ∑ r, P.μ r * distSuccess (⟨P.alice r, P.bob r⟩ :
          OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c)
        ≤ ∑ r, P.μ r * ((79 / 64) * (Fintype.card (Layout n k) : ℝ) * (2 : ℝ) ^ n) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
            (det_distributional_bound hk hcon _) (P.μ_nonneg r))
      _ = (79 / 64) * (Fintype.card (Layout n k) : ℝ) * (2 : ℝ) ^ n := by
          rw [← Finset.sum_mul, P.μ_sum, one_mul]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith [mul_pos hNLpos h2n]

/-- **Square-root form of the classical lower bound.** Under the hypotheses of
`gkkrw_classical_one_way_lb`, `(c + 3)^2 > (n - 256) / 128`. -/
theorem gkkrw_classical_one_way_lb_sqrt (n k c : ℕ) (hk : 64 * k ≤ n)
    (hcost : HasRandOneWayCost (BHMPromise (n := n) (k := k)) c (1 / 3)) :
    ((n : ℝ) - 256) / 128 < ((c : ℝ) + 3) ^ 2 := by
  have h := gkkrw_classical_one_way_lb n k c hk hcost
  have hR : (n : ℝ) < 128 * ((c : ℝ) + 3) ^ 2 + 256 := by exact_mod_cast h
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-! ## Section 6: The exponential separation -/

/-- **GKKRW exponential separation for one-way communication.** For `n = 64k` with `k ≥ 1`,
the Boolean Hidden Matching problem with `k`-edge matchings
1. has a one-way quantum protocol with error at most `1/3` sending at most `13 ⌈log₂ n⌉`
   qubits, and
2. every public-coin one-way classical protocol with error at most `1/3` sends `c` bits with
   `n < 128 (c + 3)^2 + 256`, i.e. `c ≥ √((n - 256)/128) - 3`. -/
theorem gkkrw_one_way_exponential_separation (k : ℕ) (hk : 0 < k) :
    (∃ P : OneWayQuantumProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k),
        P.SolvesWithError BHMPromise (1 / 3) ∧ P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
      (∀ c : ℕ, HasRandOneWayCost (BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
        64 * k < 128 * (c + 3) ^ 2 + 256) :=
  ⟨gkkrw_quantum_one_way_ub k hk, fun c hc => gkkrw_classical_one_way_lb (64 * k) k c le_rfl hc⟩

end PNP.GKKRWOneWayQuantumSeparation
