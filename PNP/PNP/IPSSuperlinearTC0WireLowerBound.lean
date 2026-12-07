/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPSWireEliminationSwitching
import Mathlib.Algebra.Order.Chebyshev

/-!
# Superlinear Wire Lower Bounds for `PARITY` in Arbitrary-Weight `TC⁰`

This module proves wire lower bounds for `PARITY_n` against arbitrary-weight linear threshold
circuits in the setting of Impagliazzo, Paturi, and Saks (*Size-depth tradeoffs for threshold
circuits*, STOC 1993 pp. 196–204; *SIAM J. Comput.* 26(3):693–707, 1997). It also proves a
depth-two lower bound and a depth-three upper bound that need no hypothesis.

1. **The depth induction (`Section 1`).** Write `θ = e + 1` and `V = c * (W + n)`. Assume the
   bottom-layer restriction lemma `IPSLayerCollapse c e` from
   `PNP.IPSWireEliminationSwitching`. Then every depth-`(d + 1)` arbitrary-weight threshold
   circuit for `PARITY_n ⊕ b` (`n ≥ 2`) with `W` wires satisfies
   `n ^ (θ ^ d) ≤ V ^ (θ ^ d - 1)` (`ips_parity_depth_d_superlinear_wire_lb`). Equivalently
   `V ≥ n^{1 + 1/(θ^d - 1)}`: a wire bound of the form `n^{1 + ε(d)}`, where the exponent gap
   `ε(d) = 1 / (θ^d - 1)` shrinks exponentially with depth. With `e = 2` this is the
   `Ω(n^{1 + 1/3^{d}})`-type bound of Impagliazzo–Paturi–Saks. The proof is a genuine induction
   on depth. Each step uses the collapse step `ips_bottom_layer_collapse_restriction`, and the
   base case is the unconditional depth-one impossibility `depth_le_one_not_parity`.
2. **An unconditional depth-two wire–gate trade-off (`Section 2`).** Every arbitrary-weight
   threshold gate is unate. Write `r` for the number of inputs that carry nonzero total weight
   into the gate. An orthogonality and Cauchy–Schwarz argument over the Boolean cube shows
   that the gate cuts at most `2^n · √r` cube edges in each direction-weighted count
   (`threshold_cut_sq_le`). A depth-two circuit for `PARITY_n` must cut all `n · 2^{n-1}`
   edges, either with a bottom gate or with a direct input wire into the output gate. Hence
   `(n - D)^2 ≤ 4 · g · W` (`depth2_parity_edge_cut_tradeoff`), where `g` is the number of
   gates, `W` the number of wires, and `D` the number of inputs that the output gate reads
   directly. For layered circuits (`D = 0`) this gives `n^2 ≤ 4 g W` and `n ≤ 4 g^2`
   (`depth2_layered_parity_tradeoff`).
3. **Upper bounds (`Section 3`).** `PARITY_n` has depth-two circuits with `n + 1` gates and
   `n^2 + n` wires (`parity_depth2_linear_gates`). These satisfy the bound of `Section 1` at
   depth two for every `c ≥ 1` and `e ≥ 1` (`parity_depth2_meets_ips_bound`), a consistency
   check on the hypothesis.
4. **A depth-three upper bound (`Section 4`).** Split the inputs into blocks of size
   `b = ⌊√n⌋ + 1`. Level-one gates `[blockCount ≥ k]` feed level-two gates that read the
   alternating sums of the block parities directly, and an alternating output gate finishes.
   This gives a depth-three circuit for `PARITY_n` with at most `3 (⌊√n⌋ + 1)^3 = O(n^{3/2})`
   wires (`parity_depth3_wire_ub`), fewer than the `n² + n` wires of the depth-two
   construction once `n ≥ 64` (`depth3_beats_depth2_construction`).

## Scope

`Section 1` is **conditional**: it assumes `IPSLayerCollapse c e`, a named proposition (not an
axiom) stating the Impagliazzo–Paturi–Saks bottom-layer restriction lemma. That lemma's
anti-concentration argument for arbitrary weights is not formalized here. Sections 2–4 are
unconditional. The lower-bound exponent `1 + 1/(θ^d - 1)` and the upper-bound exponents
(`2` at depth two, `3/2` at depth three) do not meet, so no strict depth hierarchy for wires
is claimed.

## Attribution and Prior Art

The depth induction follows Impagliazzo–Paturi–Saks (1997). The edge-cutting argument for a
single threshold gate is the classical unate-function bound of O'Neil (*Hyperplane cuts of an
n-cube*, Discrete Math. 1971), here in its Cauchy–Schwarz form. Related Lean 4 work on
threshold circuits appears in `cslib-community/cslib-frontier`
(`Computability/Circuit/Boolean/TC0/*`).

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.IPSSuperlinearTC0WireLowerBound

open PNP.ThresholdGateRestrictionCore
open PNP.IPSWireEliminationSwitching

/-! ## Section 1: The Conditional Depth Induction -/

section Induction

/-- Exponent arithmetic for the induction step: `θ ^ d - 1 + e * θ ^ d = θ ^ (d + 1) - 1` where
`θ = e + 1`. -/
theorem exp_step (e d : Nat) :
    (e + 1) ^ d - 1 + e * (e + 1) ^ d = (e + 1) ^ (d + 1) - 1 := by
  have h1 : 1 ≤ (e + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos e)
  rw [Nat.pow_succ]
  have : (e + 1) ^ d * (e + 1) = (e + 1) ^ d + e * (e + 1) ^ d := by ring
  omega

/-- **Conditional IPS wire lower bound (`ips_parity_depth_d_superlinear_wire_lb`).** Assume the
Impagliazzo–Paturi–Saks bottom-layer restriction lemma `IPSLayerCollapse c e` with `c ≥ 1`. Let
`C` be an arbitrary-weight threshold circuit of depth at most `d + 1` with `W` wires that
computes `PARITY_n ⊕ b` with `n ≥ 2`. Then `n ^ (θ ^ d) ≤ (c * (W + n)) ^ (θ ^ d - 1)`, where
`θ = e + 1`. That is, `c * (W + n) ≥ n ^ {1 + 1 / (θ ^ d - 1)}`. -/
theorem ips_parity_depth_d_superlinear_wire_lb {c e : Nat} (hIPS : IPSLayerCollapse c e)
    (hc : 1 ≤ c) (d : Nat) :
    ∀ (n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
      (∀ x, C.eval x = xor (parity x) b) →
      n ^ ((e + 1) ^ d) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1) := by
  induction d with
  | zero =>
    intro n C b hn hd hC
    exact absurd hC (depth_le_one_not_parity hn C hd b)
  | succ d ih =>
    intro n C b hn hd hC
    by_cases hd1 : C.depth ≤ 1
    · exact absurd hC (depth_le_one_not_parity hn C hd1 b)
    rw [Nat.not_le] at hd1
    obtain ⟨m, C', b', hmn, hm, hdep, hwires, hC'⟩ :=
      ips_bottom_layer_collapse_restriction hIPS C b hC hd1
    set V := c * (C.wires + n) with hV
    have hVpos : 1 ≤ V := by
      rw [hV]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hpow : n ^ ((e + 1) ^ (d + 1)) = (n ^ (e + 1)) ^ ((e + 1) ^ d) := by
      rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← exp_step e d]
    by_cases hm2 : 2 ≤ m
    · have hrec := ih m C' b' hm2 (by omega) hC'
      have hV' : c * (C'.wires + m) ≤ V := by
        rw [hV]; exact Nat.mul_le_mul_left c (by omega)
      have hrec' : m ^ ((e + 1) ^ d) ≤ V ^ ((e + 1) ^ d - 1) :=
        Nat.le_trans hrec (Nat.pow_le_pow_left hV' _)
      calc (n ^ (e + 1)) ^ ((e + 1) ^ d)
          ≤ (m * V ^ e) ^ ((e + 1) ^ d) := Nat.pow_le_pow_left hm _
        _ = m ^ ((e + 1) ^ d) * V ^ (e * (e + 1) ^ d) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ V ^ ((e + 1) ^ d - 1) * V ^ (e * (e + 1) ^ d) := Nat.mul_le_mul_right _ hrec'
        _ = V ^ ((e + 1) ^ d - 1 + e * (e + 1) ^ d) := by rw [Nat.pow_add]
    · have hm1 : m ≤ 1 := by omega
      calc (n ^ (e + 1)) ^ ((e + 1) ^ d)
          ≤ (m * V ^ e) ^ ((e + 1) ^ d) := Nat.pow_le_pow_left hm _
        _ ≤ (1 * V ^ e) ^ ((e + 1) ^ d) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm1) _
        _ = V ^ (e * (e + 1) ^ d) := by rw [Nat.one_mul, ← Nat.pow_mul]
        _ ≤ V ^ ((e + 1) ^ d - 1 + e * (e + 1) ^ d) :=
          Nat.pow_le_pow_right hVpos (Nat.le_add_left _ _)

/-- The exponent `θ ^ d - 1` of the conditional bound is positive at every depth `d ≥ 1`
(`e ≥ 1`), so the bound is a genuine `n^{1 + ε}` statement with `ε = 1 / (θ ^ d - 1) > 0`. -/
theorem ips_exponent_pos {e : Nat} (he : 1 ≤ e) {d : Nat} (hd : 1 ≤ d) :
    1 ≤ (e + 1) ^ d - 1 := by
  have : 2 ≤ (e + 1) ^ d :=
    Nat.le_trans (by omega : 2 ≤ e + 1) (Nat.le_self_pow (by omega) _)
  omega

/-- **The IPS exponent gap vanishes with depth.** For every target `t`, some depth `d` has
`θ ^ d - 1 > t` (`θ = e + 1 ≥ 2`). The guaranteed superlinear exponent `1 / (θ ^ d - 1)` thus
tends to `0`: the depth-dependent quantifier order `∀ d ∃ ε(d)` gives no single `ε > 0`. -/
theorem ips_exponent_unbounded {e : Nat} (he : 1 ≤ e) (t : Nat) :
    ∃ d : Nat, t < (e + 1) ^ d - 1 := by
  refine ⟨t + 2, ?_⟩
  have h1 : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (t + 2) ≤ (e + 1) ^ (t + 2) := Nat.pow_le_pow_left (by omega) _
  omega

/-- **Conditional IPS bound in root-free form, for every depth `d ≥ 1`.** Under
`IPSLayerCollapse c e` (`c ≥ 1`), every depth-`(d + 1)` circuit for `PARITY_n ⊕ b` (`n ≥ 2`) with
`W` wires satisfies `n * n ^ t ≤ (c * (W + n)) ^ t` with `t = θ ^ d - 1 ≥ 1`. In other words
`c * (W + n) ≥ n ^ {1 + 1/t}`. -/
theorem ips_parity_wire_lb_root_form {c e : Nat} (hIPS : IPSLayerCollapse c e) (hc : 1 ≤ c)
    (d : Nat) (n : Nat) (C : Circuit n) (b : Bool) (hn : 2 ≤ n) (hd : C.depth ≤ d + 1)
    (hC : ∀ x, C.eval x = xor (parity x) b) :
    n * n ^ ((e + 1) ^ d - 1) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1) := by
  have h := ips_parity_depth_d_superlinear_wire_lb hIPS hc d n C b hn hd hC
  have h1 : 1 ≤ (e + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos e)
  calc n * n ^ ((e + 1) ^ d - 1) = n ^ ((e + 1) ^ d - 1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = n ^ ((e + 1) ^ d) := by rw [Nat.sub_add_cancel h1]
    _ ≤ _ := h

end Induction

/-! ## Section 2: An Unconditional Depth-Two Edge-Cutting Trade-Off -/

section EdgeCut

variable {n : Nat}

/-- Flip coordinate `i` of `x`. -/
def flipAt (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flipping twice restores the input. -/
theorem flipAt_flipAt (x : Fin n → Bool) (i : Fin n) : flipAt (flipAt x i) i = x := by
  funext j
  unfold flipAt
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Flipping coordinate `i` is an involution of the cube. -/
def flipEquiv (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := flipAt x i
  invFun x := flipAt x i
  left_inv x := flipAt_flipAt x i
  right_inv x := flipAt_flipAt x i

/-- Summing over the cube is invariant under flipping a coordinate. -/
theorem sum_flipAt (g : (Fin n → Bool) → Int) (i : Fin n) :
    ∑ x, g (flipAt x i) = ∑ x, g x :=
  Equiv.sum_comp (flipEquiv i) g

/-- The `±1` character of coordinate `i`: `1` if `xᵢ` is `true`, `-1` otherwise. -/
def chi (x : Fin n → Bool) (i : Fin n) : Int :=
  if x i then 1 else -1

/-- Flipping coordinate `i` negates its character. -/
theorem chi_flipAt_self (x : Fin n → Bool) (i : Fin n) : chi (flipAt x i) i = -chi x i := by
  unfold chi flipAt
  cases x i <;> simp

/-- Flipping coordinate `i` fixes the other characters. -/
theorem chi_flipAt_ne (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    chi (flipAt x i) j = chi x j := by
  unfold chi flipAt
  simp [h]

/-- The size of the cube. -/
theorem card_cube : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
  simp

/-- **Orthogonality of characters.** `∑ₓ χᵢ(x) χⱼ(x) = 2^n [i = j]`. -/
theorem sum_chi_mul_chi (i j : Fin n) :
    ∑ x : Fin n → Bool, chi x i * chi x j = if i = j then (2 : Int) ^ n else 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ x : Fin n → Bool, chi x i * chi x i = 1 := fun x => by
      unfold chi; cases x i <;> simp
    simp only [h1, ite_true, Finset.sum_const, card_cube, nsmul_eq_mul, mul_one]
    push_cast; ring
  · simp only [hij, ite_false]
    have h := sum_flipAt (fun x => chi x i * chi x j) i
    simp only [chi_flipAt_self, chi_flipAt_ne _ (Ne.symm hij)] at h
    have h2 : ∑ x : Fin n → Bool, -chi x i * chi x j = -∑ x : Fin n → Bool, chi x i * chi x j := by
      rw [← Finset.sum_neg_distrib]; congr 1; funext x; ring
    linarith

/-- Integer indicator of a Boolean. -/
def bInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Indicator that the edge from `x` in direction `i` is cut by `f`. -/
def cutAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (i : Fin n) : Int :=
  if f x = f (flipAt x i) then 0 else 1

/-- The number of (ordered) cube edges cut by `f`: every unordered edge is counted twice. -/
def cutCount (f : (Fin n → Bool) → Bool) : Int :=
  ∑ x, ∑ i, cutAt f x i

/-- The threshold function `x ↦ [θ ≤ ∑ Wᵢ xᵢ]`. -/
def thrFn (W : Fin n → Int) (θ : Int) (x : Fin n → Bool) : Bool :=
  decide (θ ≤ linForm W x)

/-- Flipping coordinate `i` moves the linear form by `-χᵢ(x) Wᵢ`. -/
theorem linForm_flipAt (W : Fin n → Int) (x : Fin n → Bool) (i : Fin n) :
    linForm W (flipAt x i) = linForm W x - chi x i * W i := by
  unfold linForm flipAt
  have hfun : (fun j => if Function.update x i (!x i) j then W j else 0) =
      Function.update (fun j => if x j then W j else 0) i (if !x i then W i else 0) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ (fun j => if x j then W j else 0) (Finset.mem_univ i)]
  unfold chi
  cases x i
  · simp; ring
  · simp

set_option linter.unusedSimpArgs false in
/-- **Unateness, pointwise.** For a threshold function, the cut indicator in direction `i`
equals `sign(Wᵢ) · χᵢ(x) · (h(x) - h(x ⊕ eᵢ))`. -/
theorem cutAt_thrFn (W : Fin n → Int) (θ : Int) (x : Fin n → Bool) (i : Fin n) :
    cutAt (thrFn W θ) x i =
      Int.sign (W i) * (chi x i * (bInt (thrFn W θ x) - bInt (thrFn W θ (flipAt x i)))) := by
  unfold cutAt thrFn bInt
  rw [linForm_flipAt]
  generalize linForm W x = L
  have hc : chi x i = 1 ∨ chi x i = -1 := by unfold chi; cases x i <;> simp
  rcases lt_trichotomy (W i) 0 with hw | hw | hw
  · rw [Int.sign_eq_neg_one_of_neg hw]
    rcases hc with hc | hc <;> rw [hc] <;>
      by_cases h1 : θ ≤ L <;> by_cases h2 : θ ≤ L - 1 * W i <;> by_cases h3 : θ ≤ L - -1 * W i <;>
      simp [h1, h2, h3] <;> omega
  · rw [hw]; simp
  · rw [Int.sign_eq_one_of_pos hw]
    rcases hc with hc | hc <;> rw [hc] <;>
      by_cases h1 : θ ≤ L <;> by_cases h2 : θ ≤ L - 1 * W i <;> by_cases h3 : θ ≤ L - -1 * W i <;>
      simp [h1, h2, h3] <;> omega

/-- **Unateness, summed.** For a threshold function `h`, the number of edges cut in direction
`i` is `2 · sign(Wᵢ) · ∑ₓ h(x) χᵢ(x)`. -/
theorem sum_cutAt_thrFn (W : Fin n → Int) (θ : Int) (i : Fin n) :
    ∑ x, cutAt (thrFn W θ) x i = 2 * Int.sign (W i) * ∑ x, bInt (thrFn W θ x) * chi x i := by
  simp_rw [cutAt_thrFn]
  rw [← Finset.mul_sum]
  have h := sum_flipAt (fun x => bInt (thrFn W θ x) * chi x i) i
  simp only [chi_flipAt_self] at h
  have hsplit : ∑ x, chi x i * (bInt (thrFn W θ x) - bInt (thrFn W θ (flipAt x i))) =
      ∑ x, bInt (thrFn W θ x) * chi x i + ∑ x, bInt (thrFn W θ (flipAt x i)) * -chi x i := by
    rw [← Finset.sum_add_distrib]; congr 1; funext x; ring
  rw [hsplit, h]
  ring

/-- The signed character sum `S(x) = ∑ᵢ sign(Wᵢ) χᵢ(x)`. -/
def signSum (W : Fin n → Int) (x : Fin n → Bool) : Int :=
  ∑ i, Int.sign (W i) * chi x i

/-- The cut count of a threshold function is `2 ∑ₓ h(x) S(x)`. -/
theorem cutCount_thrFn (W : Fin n → Int) (θ : Int) :
    cutCount (thrFn W θ) = 2 * ∑ x, bInt (thrFn W θ x) * signSum W x := by
  unfold cutCount signSum
  rw [Finset.sum_comm]
  simp_rw [sum_cutAt_thrFn, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- `∑ₓ S(x)² = 2^n · ∑ᵢ sign(Wᵢ)²`. -/
theorem sum_signSum_sq (W : Fin n → Int) :
    ∑ x, signSum W x ^ 2 = 2 ^ n * ∑ i, Int.sign (W i) ^ 2 := by
  unfold signSum
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ i j : Fin n, ∑ x : Fin n → Bool, Int.sign (W i) * chi x i * (Int.sign (W j) * chi x j) =
      Int.sign (W i) * Int.sign (W j) * ∑ x : Fin n → Bool, chi x i * chi x j := by
    intro i j
    rw [Finset.mul_sum]; congr 1; funext x; ring
  have h2 : ∀ i : Fin n, ∑ x : Fin n → Bool, ∑ j, Int.sign (W i) * chi x i * (Int.sign (W j) * chi x j) =
      ∑ j, ∑ x : Fin n → Bool, Int.sign (W i) * chi x i * (Int.sign (W j) * chi x j) :=
    fun i => Finset.sum_comm
  simp_rw [h2, h, sum_chi_mul_chi]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  congr 1; funext i; ring

/-- **Edge-cut bound for one threshold gate (`threshold_cut_sq_le`).** For integer weights `W`
and any threshold, `cutCount² ≤ 4 · 4^n · r`, where `r = ∑ᵢ sign(Wᵢ)²` counts the coordinates
with nonzero weight. This is O'Neil's `O(2^n √r)` bound on the cube edges cut by a hyperplane. -/
theorem threshold_cut_sq_le (W : Fin n → Int) (θ : Int) :
    cutCount (thrFn W θ) ^ 2 ≤ 4 * 4 ^ n * ∑ i, Int.sign (W i) ^ 2 := by
  have hnn : 0 ≤ cutCount (thrFn W θ) := by
    unfold cutCount cutAt
    apply Finset.sum_nonneg; intro x _
    apply Finset.sum_nonneg; intro i _
    split_ifs <;> norm_num
  have hle : cutCount (thrFn W θ) ≤ 2 * ∑ x, |signSum W x| := by
    rw [cutCount_thrFn]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro x _
    unfold bInt
    split_ifs
    · rw [one_mul]; exact le_abs_self _
    · rw [zero_mul]; exact abs_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n → Bool => (1 : Int))
    (fun x => |signSum W x|)
  simp only [one_mul, one_pow, Finset.sum_const, card_cube, nsmul_eq_mul, mul_one, sq_abs]
    at hcs
  rw [sum_signSum_sq] at hcs
  calc cutCount (thrFn W θ) ^ 2 ≤ (2 * ∑ x, |signSum W x|) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = 4 * (∑ x, |signSum W x|) ^ 2 := by ring
    _ ≤ 4 * ((2 : Int) ^ n * (2 ^ n * ∑ i, Int.sign (W i) ^ 2)) := by
      have : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by push_cast; ring
      rw [this] at hcs
      linarith
    _ = 4 * 4 ^ n * ∑ i, Int.sign (W i) ^ 2 := by
      rw [show (4 : Int) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; ring

/-- The number of coordinates with nonzero effective weight is at most the fan-in. -/
theorem sum_sign_sq_le_fanin (ps : List (Src n × Int)) :
    ∑ i, Int.sign (effWeight ps i) ^ 2 ≤ (ps.length : Int) := by
  classical
  have h1 : ∀ i, Int.sign (effWeight ps i) ^ 2 = if effWeight ps i = 0 then 0 else 1 := by
    intro i
    rcases lt_trichotomy (effWeight ps i) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; simp [h.ne]
    · rw [h]; simp
    · rw [Int.sign_eq_one_of_pos h]; simp [h.ne']
  simp_rw [h1]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : (Finset.univ.filter fun i => ¬ effWeight ps i = 0).card ≤
      (ps.map Prod.fst).toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i => Src.input i)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      by_contra hcon
      apply hi
      unfold effWeight
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have : p.1 ≠ Src.input i := fun h => hcon ⟨p, hp, h⟩
      simp [this]
    · intro a _ b _ h
      exact Src.input.inj h
  have h2 := List.toFinset_card_le (ps.map Prod.fst)
  rw [List.length_map] at h2
  exact_mod_cast Nat.le_trans hsub h2

end EdgeCut

/-! ### Section 2.2: Depth-Two Circuits Must Cut Every Cube Edge -/

section DepthTwoCircuit

variable {n : Nat}

/-- The inputs read directly by a gate. -/
def directInputs (g : Gate n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ p ∈ g.wires, p.1 = Src.input i

/-- The depth-one gates preceding the output gate. -/
def bottomGates (C : Circuit n) : Finset Nat :=
  (Finset.range C.out).filter fun k => C.gateDepth k = 1

/-- The empty gate, used as the default when indexing gate lists. -/
def emptyGate : Gate n :=
  ⟨[], 0⟩

/-- Indexing a gate list in range agrees with `getD`. -/
theorem getElem_eq_getD (C : Circuit n) {k : Nat} (hk : k < C.gates.length) :
    C.gates[k] = C.gates.getD k emptyGate := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- A depth-one gate computes the threshold function of its effective input weights. -/
theorem depth_one_gateVal (C : Circuit n) {k : Nat} (hk : k < C.gates.length)
    (hd1 : C.gateDepth k = 1) (x : Fin n → Bool) :
    C.gateVal k x = thrFn (effWeight C.gates[k].wires) C.gates[k].thr x := by
  rw [gateVal_eq C hk]
  unfold Gate.fire thrFn
  rw [wsum_eq_linForm (srcVal x ((evalVals x C.gates).take k)) x _ (fun i => rfl)]
  intro p hp k' hk'
  rcases p with ⟨s, w⟩
  simp only at hk'
  subst hk'
  show srcVal x _ (Src.gate k') = false
  rw [srcVal_take]
  simp only
  split_ifs with hlt
  · exfalso
    have h1 := gateDepth_src_lt C hk hp hlt
    have h2 := gateDepth_pos C (Nat.lt_trans hlt hk)
    omega
  · rfl

/-- **Every edge is covered.** Let a circuit of depth at most two compute `PARITY_n ⊕ b`. If the
output gate does not read `xᵢ` directly, then for every `x` some depth-one gate below the
output changes value between `x` and `x ⊕ eᵢ`. -/
theorem depth2_edge_covered (C : Circuit n) (b : Bool) (hd : C.depth ≤ 2)
    (hout : C.out < C.gates.length) (hC : ∀ x, C.eval x = xor (parity x) b)
    (x : Fin n → Bool) (i : Fin n) (hi : i ∉ directInputs C.gates[C.out]) :
    ∃ k ∈ bottomGates C, C.gateVal k x ≠ C.gateVal k (flipAt x i) := by
  by_contra hcon
  push Not at hcon
  have hw : wsum (srcVal x ((evalVals x C.gates).take C.out)) C.gates[C.out].wires =
      wsum (srcVal (flipAt x i) ((evalVals (flipAt x i) C.gates).take C.out))
        C.gates[C.out].wires := by
    apply wsum_congr
    intro p hp
    rcases p with ⟨s, w⟩
    cases s with
    | input i' =>
      have hne : i' ≠ i := by
        intro h
        subst h
        apply hi
        simp only [directInputs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨_, hp, rfl⟩
      simp [srcVal, flipAt, hne]
    | gate k =>
      show srcVal _ _ (Src.gate k) = srcVal _ _ (Src.gate k)
      rw [srcVal_take, srcVal_take]
      simp only
      split_ifs with hk
      · have hkd : C.gateDepth k = 1 := by
          have h1 := gateDepth_src_lt C hout hp hk
          have h2 := gateDepth_pos C (Nat.lt_trans hk hout)
          have h3 : C.gateDepth C.out ≤ 2 := hd
          omega
        have hmem : k ∈ bottomGates C := by simp [bottomGates, hk, hkd]
        exact hcon k hmem
      · rfl
  have heq : C.eval x = C.eval (flipAt x i) := by
    change C.gateVal C.out x = C.gateVal C.out (flipAt x i)
    rw [gateVal_eq C hout, gateVal_eq C hout]
    unfold Gate.fire
    rw [hw]
  rw [hC, hC] at heq
  have hflip : parity (flipAt x i) = !parity x := parity_update_not x i
  rw [hflip] at heq
  cases parity x <;> cases b <;> simp at heq

/-- Edge counting: `2^n · (n - D)` is at most the total number of edges cut by the bottom
gates, where `D` is the number of inputs read directly by the output gate. -/
theorem depth2_cut_sum_ge (C : Circuit n) (b : Bool) (hd : C.depth ≤ 2)
    (hout : C.out < C.gates.length) (hC : ∀ x, C.eval x = xor (parity x) b) :
    (2 : Int) ^ n * ((n : Int) - (directInputs C.gates[C.out]).card) ≤
      ∑ k ∈ bottomGates C, cutCount (fun x => C.gateVal k x) := by
  set D := directInputs C.gates[C.out] with hD
  have hlhs : ∑ _x : Fin n → Bool, ∑ i : Fin n, (if i ∈ D then (0 : Int) else 1) =
      (2 : Int) ^ n * ((n : Int) - D.card) := by
    have h1 : ∀ i : Fin n, (if i ∈ D then (0 : Int) else 1) = 1 - (if i ∈ D then 1 else 0) := by
      intro i; split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_const, card_cube, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  rw [← hlhs]
  unfold cutCount
  have hrhs : ∑ k ∈ bottomGates C, ∑ x, ∑ i, cutAt (fun x => C.gateVal k x) x i =
      ∑ x, ∑ i, ∑ k ∈ bottomGates C, cutAt (fun x => C.gateVal k x) x i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  rw [hrhs]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro i _
  have hnn : ∀ k ∈ bottomGates C, 0 ≤ cutAt (fun x => C.gateVal k x) x i := by
    intro k _; unfold cutAt; split_ifs <;> norm_num
  split_ifs with hiD
  · exact Finset.sum_nonneg hnn
  · obtain ⟨k, hk, hne⟩ := depth2_edge_covered C b hd hout hC x i hiD
    have h1 : cutAt (fun x => C.gateVal k x) x i = 1 := by
      unfold cutAt; simp [hne]
    rw [← h1]
    exact Finset.single_le_sum hnn hk

/-- The total fan-in over the gates of a list, indexed by position. -/
theorem range_sum_getD_fanin (l : List (Gate n)) :
    ∑ k ∈ Finset.range l.length, (l.getD k emptyGate).wires.length =
      (l.map fun g => g.wires.length).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- The fan-ins of any set of gate positions sum to at most the number of wires. -/
theorem sum_fanin_le_wires (C : Circuit n) (B : Finset Nat)
    (hB : B ⊆ Finset.range C.gates.length) :
    ∑ k ∈ B, ((C.gates.getD k emptyGate).wires.length : Int) ≤ C.wires := by
  calc ∑ k ∈ B, ((C.gates.getD k emptyGate).wires.length : Int)
      ≤ ∑ k ∈ Finset.range C.gates.length, ((C.gates.getD k emptyGate).wires.length : Int) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)
    _ = C.wires := by
      unfold Circuit.wires
      exact_mod_cast range_sum_getD_fanin C.gates

/-- The number of nonzero-weight coordinates is at most `n`. -/
theorem sum_sign_sq_le_n (W : Fin n → Int) : ∑ i, Int.sign (W i) ^ 2 ≤ (n : Int) := by
  calc ∑ i, Int.sign (W i) ^ 2 ≤ ∑ _i : Fin n, (1 : Int) := by
        apply Finset.sum_le_sum; intro i _
        rcases lt_trichotomy (W i) 0 with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
        · rw [h]; norm_num
        · rw [Int.sign_eq_one_of_pos h]; norm_num
    _ = n := by simp

/-- **Unconditional depth-two edge-cutting trade-off (`depth2_parity_edge_cut_tradeoff`).** Let
`C` be an arbitrary-weight threshold circuit of depth at most two that computes `PARITY_n ⊕ b`.
Let `D` be the number of inputs read directly by its output gate, `g` the number of depth-one
gates below the output, and `W` the number of wires. Then `D ≤ n`, `g ≤ C.size`,
`(n - D)² ≤ 4 · g · W`, and `(n - D)² ≤ 4 · g² · n`. -/
theorem depth2_parity_edge_cut_tradeoff (C : Circuit n) (b : Bool) (hd : C.depth ≤ 2)
    (hC : ∀ x, C.eval x = xor (parity x) b) (hout : C.out < C.gates.length) :
    (directInputs C.gates[C.out]).card ≤ n ∧ (bottomGates C).card ≤ C.size ∧
      (n - (directInputs C.gates[C.out]).card) ^ 2 ≤ 4 * (bottomGates C).card * C.wires ∧
      (n - (directInputs C.gates[C.out]).card) ^ 2 ≤
        4 * (bottomGates C).card * (bottomGates C).card * n := by
  set D := directInputs C.gates[C.out]
  set B := bottomGates C
  have hBsub : B ⊆ Finset.range C.gates.length := by
    intro k hk
    simp only [B, bottomGates, Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.mpr (Nat.lt_trans hk.1 hout)
  have hBcard : B.card ≤ C.size := by
    have := Finset.card_le_card hBsub
    simpa [Circuit.size] using this
  have hDn : D.card ≤ n := by
    have := Finset.card_le_univ D
    simpa using this
  -- Threshold descriptions of the bottom gates.
  have hthr : ∀ k ∈ B, (fun x => C.gateVal k x) =
      thrFn (effWeight (C.gates.getD k emptyGate).wires) (C.gates.getD k emptyGate).thr := by
    intro k hk
    have hk' : k < C.gates.length := Finset.mem_range.mp (hBsub hk)
    have hd1 : C.gateDepth k = 1 := (Finset.mem_filter.mp hk).2
    funext x
    rw [depth_one_gateVal C hk' hd1 x, getElem_eq_getD C hk']
  have hcut : ∀ k ∈ B, cutCount (fun x => C.gateVal k x) ^ 2 ≤
      4 * 4 ^ n * ∑ i, Int.sign (effWeight (C.gates.getD k emptyGate).wires i) ^ 2 := by
    intro k hk
    rw [hthr k hk]
    exact threshold_cut_sq_le _ _
  set T := ∑ k ∈ B, cutCount (fun x => C.gateVal k x)
  have hT := depth2_cut_sum_ge C b hd hout hC
  have hlhs_nn : 0 ≤ (2 : Int) ^ n * ((n : Int) - D.card) := by
    apply mul_nonneg (by positivity); have : (D.card : Int) ≤ n := by exact_mod_cast hDn
    linarith
  have hsq : ((2 : Int) ^ n * ((n : Int) - D.card)) ^ 2 ≤
      B.card * ∑ k ∈ B, 4 * 4 ^ n * ∑ i, Int.sign (effWeight (C.gates.getD k emptyGate).wires i) ^ 2 :=
    calc ((2 : Int) ^ n * ((n : Int) - D.card)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hlhs_nn hT 2
      _ ≤ B.card * ∑ k ∈ B, cutCount (fun x => C.gateVal k x) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcut) (by positivity)
  have h4 : ((2 : Int) ^ n * ((n : Int) - D.card)) ^ 2 = 4 ^ n * ((n : Int) - D.card) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (4 : Int) ^ n = 2 ^ (n * 2) by
      rw [Nat.mul_comm, pow_mul]; norm_num]
  rw [h4, ← Finset.mul_sum] at hsq
  have h4pos : (0 : Int) < 4 ^ n := by positivity
  refine ⟨hDn, hBcard, ?_, ?_⟩
  · -- Wire bound.
    have hR : ∑ k ∈ B, ∑ i, Int.sign (effWeight (C.gates.getD k emptyGate).wires i) ^ 2 ≤
        C.wires :=
      le_trans (Finset.sum_le_sum fun k _ => sum_sign_sq_le_fanin _)
        (sum_fanin_le_wires C B hBsub)
    have key : 4 ^ n * ((n : Int) - D.card) ^ 2 ≤ 4 ^ n * (4 * B.card * C.wires) := by
      calc 4 ^ n * ((n : Int) - D.card) ^ 2 ≤ B.card * (4 * 4 ^ n *
            ∑ k ∈ B, ∑ i, Int.sign (effWeight (C.gates.getD k emptyGate).wires i) ^ 2) := hsq
        _ ≤ B.card * (4 * 4 ^ n * C.wires) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hR (by positivity)
        _ = 4 ^ n * (4 * B.card * C.wires) := by ring
    have key' := le_of_mul_le_mul_left key h4pos
    have hcast : (((n - D.card) ^ 2 : Nat) : Int) = ((n : Int) - D.card) ^ 2 := by
      push_cast [hDn]; ring
    exact_mod_cast (hcast ▸ key')
  · -- Gate bound.
    have hR : ∑ k ∈ B, ∑ i, Int.sign (effWeight (C.gates.getD k emptyGate).wires i) ^ 2 ≤
        B.card * (n : Int) := by
      calc _ ≤ ∑ _k ∈ B, (n : Int) := Finset.sum_le_sum fun k _ => sum_sign_sq_le_n _
        _ = B.card * n := by simp
    have key : 4 ^ n * ((n : Int) - D.card) ^ 2 ≤ 4 ^ n * (4 * B.card * B.card * n) := by
      calc 4 ^ n * ((n : Int) - D.card) ^ 2 ≤ B.card * (4 * 4 ^ n *
            ∑ k ∈ B, ∑ i, Int.sign (effWeight (C.gates.getD k emptyGate).wires i) ^ 2) := hsq
        _ ≤ B.card * (4 * 4 ^ n * (B.card * n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hR (by positivity)
        _ = 4 ^ n * (4 * B.card * B.card * n) := by ring
    have key' := le_of_mul_le_mul_left key h4pos
    have hcast : (((n - D.card) ^ 2 : Nat) : Int) = ((n : Int) - D.card) ^ 2 := by
      push_cast [hDn]; ring
    exact_mod_cast (hcast ▸ key')

/-- **Layered depth-two trade-off (`depth2_layered_parity_tradeoff`).** A depth-two
arbitrary-weight threshold circuit for `PARITY_n ⊕ b` whose output gate reads no input directly
satisfies `n² ≤ 4 · g · W` and `n ≤ 4 · g²`, where `g` is the number of gates and `W` the
number of wires. In particular such a circuit has at least `√n / 2` gates, and
`gates × wires ≥ n² / 4`. -/
theorem depth2_layered_parity_tradeoff (C : Circuit n) (b : Bool) (hd : C.depth ≤ 2)
    (hC : ∀ x, C.eval x = xor (parity x) b) (hout : C.out < C.gates.length)
    (hlayer : directInputs C.gates[C.out] = ∅) :
    n ^ 2 ≤ 4 * C.size * C.wires ∧ n ≤ 4 * C.size * C.size := by
  obtain ⟨_, hB, h1, h2⟩ := depth2_parity_edge_cut_tradeoff C b hd hC hout
  rw [hlayer, Finset.card_empty, Nat.sub_zero] at h1 h2
  constructor
  · exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hB))
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · have h3 : n * n ≤ (4 * C.size * C.size) * n := by
        calc n * n = n ^ 2 := by ring
          _ ≤ 4 * (bottomGates C).card * (bottomGates C).card * n := h2
          _ ≤ (4 * C.size * C.size) * n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB) hB)
      exact Nat.le_of_mul_le_mul_right h3 hn

end DepthTwoCircuit

/-! ## Section 3: Upper Bounds and Consistency of the Conditional Bound -/

section UpperBounds

/-- **The depth-two construction meets the conditional bound.** For every `c ≥ 1` and `e ≥ 1`,
the `n + 1`-gate, `n² + n`-wire depth-two circuit `parityDepth2 n` satisfies the depth-two
instance `n ^ (e + 1) ≤ (c * (W + n)) ^ e` of `ips_parity_depth_d_superlinear_wire_lb`. So the
conditional lower bound is consistent with the best known depth-two upper bound. -/
theorem parity_depth2_meets_ips_bound (c e n : Nat) (hc : 1 ≤ c) (he : 1 ≤ e) :
    n ^ (e + 1) ≤ (c * ((parityDepth2 n).wires + n)) ^ e := by
  rw [parityDepth2_wires]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have h1 : n * n ≤ c * (n * n + n + n) := by
    calc n * n ≤ n * n + n + n := by omega
      _ ≤ c * (n * n + n + n) := Nat.le_mul_of_pos_left _ (by omega)
  calc n ^ (e + 1) ≤ n ^ (2 * e) := Nat.pow_le_pow_right hn (by omega)
    _ = (n * n) ^ e := by rw [Nat.pow_mul, Nat.pow_two]
    _ ≤ (c * (n * n + n + n)) ^ e := Nat.pow_le_pow_left h1 e

/-- **Depth-two sharpness, restated (`parity_depth2_upper_bound`).** `PARITY_n` has an
arbitrary-weight threshold circuit of depth at most two with `n + 1` gates and `n * n + n`
wires. -/
theorem parity_depth2_upper_bound (n : Nat) :
    ∃ C : Circuit n, C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
      ∀ x, C.eval x = parity x :=
  parity_depth2_linear_gates n

end UpperBounds


/-! ## Section 4: A Depth-Three `PARITY` Circuit with `O(n^{3/2})` Wires -/

section DepthThree

variable {n : Nat}

/-- Unit-weight wires from the inputs of block `J`, i.e. those `xᵢ` with `i / b = J`. -/
def blockWires (n b J : Nat) : List (Src n × Int) :=
  ((List.finRange n).filter fun i => i.val / b = J).map fun i => (Src.input i, 1)

/-- Number of `true` inputs in block `J`. -/
def blockCount (b J : Nat) (x : Fin n → Bool) : Nat :=
  ∑ i, if i.val / b = J then (x i).toNat else 0

/-- Summing a mapped filtered list as a masked sum. -/
theorem sum_map_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

/-- Unit-weight input wires sum the bits they read. -/
theorem wsum_unit_inputs (x : Fin n → Bool) (vals : List Bool) (l : List (Fin n)) :
    wsum (srcVal x vals) (l.map fun i => (Src.input i, (1 : Int))) =
      (l.map fun i => if x i then (1 : Int) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, wsum_cons, List.sum_cons, ih]; rfl

/-- The unit-weight sum over block `J` counts the `true` inputs of block `J`. -/
theorem wsum_blockWires (b J : Nat) (x : Fin n → Bool) (vals : List Bool) :
    wsum (srcVal x vals) (blockWires n b J) = (blockCount b J x : Int) := by
  unfold blockWires blockCount
  rw [wsum_unit_inputs, sum_map_filter, Nat.cast_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hJ : i.val / b = J <;> cases x i <;> simp [hJ]

/-- A block has at most `b` `true` inputs. -/
theorem blockCount_le (b J : Nat) (hb : 1 ≤ b) (x : Fin n → Bool) : blockCount b J x ≤ b := by
  classical
  unfold blockCount
  calc ∑ i : Fin n, (if i.val / b = J then (x i).toNat else 0)
      ≤ ∑ i : Fin n, (if i.val / b = J then 1 else 0) := by
        apply Finset.sum_le_sum; intro i _
        by_cases h : i.val / b = J
        · simp only [h, ite_true]; exact Bool.toNat_le _
        · simp only [h, ite_false, le_refl]
    _ = (Finset.univ.filter fun i : Fin n => i.val / b = J).card := by
        rw [Finset.sum_boole]; simp
    _ ≤ (Finset.range b).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val % b)
        · intro i _
          simp only [Finset.mem_coe, Finset.mem_range]
          exact Nat.mod_lt _ (by omega)
        · intro i hi j hj hij
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          apply Fin.ext
          have h1 := Nat.div_add_mod i.val b
          have h2 := Nat.div_add_mod j.val b
          simp only at hij
          rw [hi, hij] at h1
          rw [hj] at h2
          omega
    _ = b := Finset.card_range b

/-- The block counts add up to the total number of `true` inputs. -/
theorem sum_blockCount (b B : Nat) (hB : ∀ i : Fin n, i.val / b < B) (x : Fin n → Bool) :
    ∑ J ∈ Finset.range B, blockCount b J x = countTrue x := by
  unfold blockCount countTrue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp [hB i]

/-- A list-range sum as a `Finset.range` sum. -/
theorem list_range_sum (N : Nat) (g : Nat → Int) :
    ((List.range N).map g).sum = ∑ t ∈ Finset.range N, g t := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Splitting a sum over `t < B * b` into blocks `t = J * b + r` with `r < b`. -/
theorem sum_range_mul_blocks (B b : Nat) (g : Nat → Int) :
    ∑ t ∈ Finset.range (B * b), g t = ∑ J ∈ Finset.range B, ∑ r ∈ Finset.range b, g (J * b + r) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The level-one gate `t`: `[blockCount (t / b) ≥ t % b + 1]`. -/
def lvl1Gate (n b t : Nat) : Gate n where
  wires := blockWires n b (t / b)
  thr := (t % b : Nat) + 1

/-- Alternating-sum wires over all level-one gates. -/
def lvl1AltWires (n B b : Nat) : List (Src n × Int) :=
  (List.range (B * b)).map fun t => (Src.gate t, altWeight (t % b))

/-- The level-two gate `k`: `[∑_J (blockCount J mod 2) ≥ k + 1]`. -/
def lvl2Gate (n B b k : Nat) : Gate n where
  wires := lvl1AltWires n B b
  thr := (k : Int) + 1

/-- The output gate: the alternating sum of the level-two gates. -/
def lvl3Out (n B b : Nat) : Gate n where
  wires := (List.range B).map fun k => (Src.gate (B * b + k), altWeight k)
  thr := 1

/-- The depth-three `PARITY` circuit with block size `b` and `B` blocks. -/
def parityDepth3 (n B b : Nat) : Circuit n where
  gates := (List.range (B * b)).map (lvl1Gate n b) ++ (List.range B).map (lvl2Gate n B b) ++
    [lvl3Out n B b]
  out := B * b + B

/-- The depth-three circuit has `B * b + B + 1` gates. -/
theorem parityDepth3_length (B b : Nat) : (parityDepth3 n B b).gates.length = B * b + B + 1 := by
  simp [parityDepth3, Nat.add_assoc]

/-- Level-one gates of the depth-three circuit. -/
theorem parityDepth3_gate_lvl1 (B b : Nat) {t : Nat} (ht : t < B * b) :
    (parityDepth3 n B b).gates[t]'(by rw [parityDepth3_length]; omega) = lvl1Gate n b t := by
  simp [parityDepth3, List.getElem_append_left, ht]

/-- Level-two gates of the depth-three circuit. -/
theorem parityDepth3_gate_lvl2 (B b : Nat) {k : Nat} (hk : k < B) :
    (parityDepth3 n B b).gates[B * b + k]'(by rw [parityDepth3_length]; omega) =
      lvl2Gate n B b k := by
  simp [parityDepth3, List.getElem_append_left, List.getElem_append_right, hk]

/-- The output gate of the depth-three circuit. -/
theorem parityDepth3_gate_out (B b : Nat) :
    (parityDepth3 n B b).gates[B * b + B]'(by rw [parityDepth3_length]; omega) =
      lvl3Out n B b := by
  simp [parityDepth3, List.getElem_append_right]

/-- Level-one gate values. -/
theorem parityDepth3_val_lvl1 (B b : Nat) {t : Nat} (ht : t < B * b) (x : Fin n → Bool) :
    (parityDepth3 n B b).gateVal t x = decide (t % b < blockCount b (t / b) x) := by
  rw [gateVal_eq _ (by rw [parityDepth3_length]; omega), parityDepth3_gate_lvl1 B b ht]
  unfold Gate.fire lvl1Gate
  simp only
  rw [wsum_blockWires]
  exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

/-- The number of blocks with an odd count of `true` inputs. -/
def oddBlocks (B b : Nat) (x : Fin n → Bool) : Nat :=
  ∑ J ∈ Finset.range B, blockCount b J x % 2

/-- The alternating sum over all level-one gates equals the number of odd blocks. -/
theorem wsum_lvl1AltWires (B b : Nat) (hb : 1 ≤ b) (x : Fin n → Bool) (j : Nat)
    (hj : B * b ≤ j) :
    wsum (srcVal x ((evalVals x (parityDepth3 n B b).gates).take j)) (lvl1AltWires n B b) =
      (oddBlocks B b x : Int) := by
  unfold lvl1AltWires
  rw [wsum_map]
  have hmap : ((List.range (B * b)).map fun t =>
      if srcVal x ((evalVals x (parityDepth3 n B b).gates).take j) (Src.gate t : Src n) then
        altWeight (t % b) else 0) =
      (List.range (B * b)).map fun t =>
        if t % b < blockCount b (t / b) x then altWeight (t % b) else 0 := by
    apply List.map_congr_left
    intro t ht
    have ht' : t < B * b := List.mem_range.mp ht
    rw [srcVal_take]
    simp only [show t < j by omega, ite_true]
    have := parityDepth3_val_lvl1 B b ht' x
    unfold Circuit.gateVal at this
    rw [this]
    simp
  rw [hmap, list_range_sum, sum_range_mul_blocks]
  unfold oddBlocks
  push_cast
  apply Finset.sum_congr rfl
  intro J _
  have hdiv : ∀ r ∈ Finset.range b, (J * b + r) / b = J ∧ (J * b + r) % b = r := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr', Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
  rw [Finset.sum_congr rfl fun r hr => by rw [(hdiv r hr).1, (hdiv r hr).2]]
  rw [← list_range_sum, altSum_range, Nat.min_eq_right (blockCount_le b J hb x)]
  split_ifs <;> omega

/-- The number of odd blocks is at most the number of blocks. -/
theorem oddBlocks_le (B b : Nat) (x : Fin n → Bool) : oddBlocks B b x ≤ B := by
  unfold oddBlocks
  calc ∑ J ∈ Finset.range B, blockCount b J x % 2 ≤ ∑ _J ∈ Finset.range B, 1 :=
        Finset.sum_le_sum fun J _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    _ = B := by simp

/-- Level-two gate values. -/
theorem parityDepth3_val_lvl2 (B b : Nat) (hb : 1 ≤ b) {k : Nat} (hk : k < B) (x : Fin n → Bool) :
    (parityDepth3 n B b).gateVal (B * b + k) x = decide (k < oddBlocks B b x) := by
  rw [gateVal_eq _ (by rw [parityDepth3_length]; omega), parityDepth3_gate_lvl2 B b hk]
  unfold Gate.fire lvl2Gate
  simp only
  rw [wsum_lvl1AltWires B b hb x (B * b + k) (by omega)]
  exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

/-- **Correctness of the depth-three circuit.** If every input index lies in one of the `B`
blocks of size `b ≥ 1`, then `parityDepth3 n B b` computes `PARITY_n`. -/
theorem parityDepth3_eval (B b : Nat) (hb : 1 ≤ b) (hB : ∀ i : Fin n, i.val / b < B)
    (x : Fin n → Bool) : (parityDepth3 n B b).eval x = parity x := by
  change (parityDepth3 n B b).gateVal (B * b + B) x = parity x
  rw [gateVal_eq _ (by rw [parityDepth3_length]; omega), parityDepth3_gate_out,
    parity_eq_countTrue]
  unfold Gate.fire lvl3Out
  simp only
  rw [wsum_map]
  have hmap : ((List.range B).map fun k =>
      if srcVal x ((evalVals x (parityDepth3 n B b).gates).take (B * b + B))
          (Src.gate (B * b + k) : Src n) then altWeight k else 0) =
      (List.range B).map fun k => if k < oddBlocks B b x then altWeight k else 0 := by
    apply List.map_congr_left
    intro k hk
    have hk' : k < B := List.mem_range.mp hk
    rw [srcVal_take]
    simp only [show B * b + k < B * b + B by omega, ite_true]
    have := parityDepth3_val_lvl2 B b hb hk' x
    unfold Circuit.gateVal at this
    rw [this]
    simp
  rw [hmap, altSum_range, Nat.min_eq_right (oddBlocks_le B b x)]
  have hodd : oddBlocks B b x % 2 = countTrue x % 2 := by
    unfold oddBlocks
    rw [← Finset.sum_nat_mod, sum_blockCount b B hB x]
  rw [hodd]
  split_ifs with h <;> simp [h]

/-- Gates whose sources all have depth at most `D` have depth at most `D + 1`. -/
theorem gateDepth_le_of_srcs (C : Circuit n) {j : Nat} (hj : j < C.gates.length) (D : Nat)
    (h : ∀ p ∈ C.gates[j].wires, srcDepth ((depthVals C.gates).take j) p.1 ≤ D) :
    C.gateDepth j ≤ D + 1 := by
  rw [gateDepth_eq C hj]
  unfold Gate.depthWith
  have := foldr_max_le (l := C.gates[j].wires.map fun p => srcDepth ((depthVals C.gates).take j) p.1)
    (B := D) (fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact h p hp)
  omega

/-- The depth-three circuit has depth at most three. -/
theorem parityDepth3_depth (B b : Nat) : (parityDepth3 n B b).depth ≤ 3 := by
  have h1 : ∀ t < B * b, (parityDepth3 n B b).gateDepth t ≤ 1 := by
    intro t ht
    apply gateDepth_le_of_srcs _ (by rw [parityDepth3_length]; omega) 0
    intro p hp
    rw [parityDepth3_gate_lvl1 B b ht] at hp
    simp only [lvl1Gate, blockWires, List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact le_refl 0
  have h2 : ∀ k < B, (parityDepth3 n B b).gateDepth (B * b + k) ≤ 2 := by
    intro k hk
    apply gateDepth_le_of_srcs _ (by rw [parityDepth3_length]; omega) 1
    intro p hp
    rw [parityDepth3_gate_lvl2 B b hk] at hp
    simp only [lvl2Gate, lvl1AltWires, List.mem_map, List.mem_range] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [srcDepth_take]
    simp only [show t < B * b + k by omega, ite_true]
    exact h1 t ht
  change (parityDepth3 n B b).gateDepth (B * b + B) ≤ 3
  apply gateDepth_le_of_srcs _ (by rw [parityDepth3_length]; omega) 2
  intro p hp
  rw [parityDepth3_gate_out B b] at hp
  simp only [lvl3Out, List.mem_map, List.mem_range] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  rw [srcDepth_take]
  simp only [show B * b + k < B * b + B by omega, ite_true]
  exact h2 k hk

/-- Unit-weight wires read against the all-`true` input sum to their number. -/
theorem wsum_true_unit (l : List (Fin n)) :
    wsum (srcVal (fun _ => true) []) (l.map fun i => (Src.input i, (1 : Int))) = (l.length : Int) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [srcVal, ih]; ring

/-- A block has at most `b` inputs, so each level-one gate has at most `b` wires. -/
theorem blockWires_length_le (b J : Nat) (hb : 1 ≤ b) : (blockWires n b J).length ≤ b := by
  have h := blockCount_le (n := n) b J hb (fun _ => true)
  have h2 := wsum_blockWires (n := n) b J (fun _ => true) []
  unfold blockWires at h2 ⊢
  rw [wsum_true_unit] at h2
  rw [List.length_map]
  have h3 : (((List.finRange n).filter fun i => i.val / b = J).length : Int) ≤ b := by
    rw [h2]; exact_mod_cast h
  exact_mod_cast h3

/-- Wire count of the depth-three circuit: at most `B b² + B² b + B`. -/
theorem parityDepth3_wires_le (B b : Nat) (hb : 1 ≤ b) :
    (parityDepth3 n B b).wires ≤ B * b * b + B * (B * b) + B := by
  unfold Circuit.wires parityDepth3
  simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  have hl1 : ((List.range (B * b)).map ((fun g : Gate n => g.wires.length) ∘ lvl1Gate n b)).sum ≤
      B * b * b := by
    have : ∀ t ∈ List.range (B * b), ((fun g : Gate n => g.wires.length) ∘ lvl1Gate n b) t ≤ b :=
      fun t _ => blockWires_length_le b (t / b) hb
    calc _ ≤ ((List.range (B * b)).map fun _ => b).sum := List.sum_le_sum this
      _ = B * b * b := by simp
  have hl2 : ((List.range B).map ((fun g : Gate n => g.wires.length) ∘ lvl2Gate n B b)).sum =
      B * (B * b) := by
    simp [lvl2Gate, lvl1AltWires, Function.comp_def]
  have hl3 : (lvl3Out n B b).wires.length = B := by simp [lvl3Out]
  omega

/-- **Depth-three `PARITY` upper bound (`parity_depth3_wire_ub`).** For every `n`,
`PARITY_n` has an arbitrary-weight threshold circuit of depth at most three with at most
`3 * (⌊√n⌋ + 1) ^ 3 = O(n^{3/2})` wires. Blocks have size `b = ⌊√n⌋ + 1`, and the circuit
combines the block parities at level two without a further alternating layer. -/
theorem parity_depth3_wire_ub (n : Nat) :
    ∃ C : Circuit n, C.depth ≤ 3 ∧ C.wires ≤ 3 * (Nat.sqrt n + 1) ^ 3 ∧
      ∀ x, C.eval x = parity x := by
  set b := Nat.sqrt n + 1 with hbdef
  have hb : 1 ≤ b := by omega
  have hnb : n < b * b := by
    have := Nat.lt_succ_sqrt n
    rw [hbdef]; simpa [Nat.succ_eq_add_one] using this
  set B := n / b + 1 with hBdef
  have hBb : B ≤ b := by
    have : n / b < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr hnb
    omega
  have hB : ∀ i : Fin n, i.val / b < B := fun i =>
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.isLt))
  refine ⟨parityDepth3 n B b, parityDepth3_depth B b, ?_, parityDepth3_eval B b hb hB⟩
  calc (parityDepth3 n B b).wires ≤ B * b * b + B * (B * b) + B := parityDepth3_wires_le B b hb
    _ ≤ b * b * b + b * (b * b) + b * b * b := by
      have h1 : B * b * b ≤ b * b * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBb)
      have h2 : B * (B * b) ≤ b * (b * b) :=
        Nat.mul_le_mul hBb (Nat.mul_le_mul_right _ hBb)
      have h3 : B ≤ b * b * b := le_trans hBb (by nlinarith)
      omega
    _ = 3 * b ^ 3 := by ring

/-- **Depth three beats the depth-two construction.** For `n ≥ 64`, the depth-three bound
`3 (⌊√n⌋ + 1)^3` is strictly smaller than the `n² + n` wires of `parityDepth2 n`. -/
theorem depth3_beats_depth2_construction (n : Nat) (hn : 64 ≤ n) :
    3 * (Nat.sqrt n + 1) ^ 3 < (parityDepth2 n).wires := by
  rw [parityDepth2_wires]
  set s := Nat.sqrt n with hs
  have hs8 : 8 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have h1 : 3 * (s + 1) ^ 3 < s * s * (s * s) := by nlinarith
  have h2 : s * s * (s * s) ≤ n * n := Nat.mul_le_mul hsn hsn
  omega

end DepthThree

end PNP.IPSSuperlinearTC0WireLowerBound
