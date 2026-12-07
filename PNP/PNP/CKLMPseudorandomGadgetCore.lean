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
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pseudorandom Communication Gadgets: Discrepancy, Hitting, and Spectral Bounds

This module sets up the gadget side of the simulation theorems of Chattopadhyay, Koucký, Loff,
and Mukhopadhyay (*Comput. Complex.* 28(4):617–659, 2019). Lifting is decoupled from any single
gadget: every statement is about an arbitrary Boolean gadget `g : X → Y → Bool`, and concrete
gadgets enter only through the pseudorandomness properties they are shown to satisfy.

1. **Signs and rectangle correlations.** `sgnG g x y = (-1)^{g(x,y)}` and
   `rectCorr g A B = ∑_{x ∈ A, y ∈ B} (-1)^{g(x,y)}`.
2. **Gadget pseudorandomness predicates.**
   * `gadgetDisc g`: the rectangle discrepancy `max_{A,B} |rectCorr g A B| / (|X| |Y|)`;
   * `HasHitting g γ δ`: every rectangle with `|A| ≥ γ |X|` and `|B| ≥ δ |Y|` sees both outputs;
   * `RowBound g L`: the spectral (operator-norm) bound `‖M_g b‖² ≤ L ‖b‖²` for the sign
     matrix `M_g`, and its bilinear form `SpectralBound g L`;
   * `HasFourierPR g L`: the two-sided spectral bound (for `g` and its transpose), the hypothesis
     consumed by the blockwise engine and the simulation theorem;
   * blockwise notions on `X^n × Y^n`: block characters `chiS`, fibers `fiberOn`, blockwise
     density `DenseOn` (bounded blockwise min-entropy deficiency), `HasBlockUniformity`, and
     `HasBlockHitting`.
3. **From spectra to discrepancy and hitting.** `RowBound g L` gives the generalized Lindsey
   bound `rectCorr² ≤ L |A| |B|` (`rectCorr_sq_le`), `gadgetDisc g² ≤ L / (|X| |Y|)`
   (`gadgetDisc_sq_le`), and the hitting property whenever `L < γ δ |X| |Y|`
   (`hasHitting_of_rowBound`). The row bound is transposition invariant
   (`rowBound_flip_of_rowBound`). A Gram-matrix criterion (`rowBound_of_gram`) turns
   near-orthogonal columns into a spectral bound.
4. **Concrete gadgets.**
   * `ipGadget b` (inner product mod 2 on `b` bits): exact Parseval, `RowBound (ipGadget b) 2^b`,
     hence Lindsey's lemma `disc(IP_b) ≤ 2^{-b/2}`.
   * `paleyGadget p` (`g(x, y) = [x + y is a quadratic non-residue mod p]` on `ZMod p`, `p` an odd
     prime): the column correlations are `-1 + χ(a) + χ(-a)` by a Jacobi-sum computation, so
     `RowBound (paleyGadget p) (4p)` and `disc(Paley_p)² ≤ 4 / p`. This second family is
     algebraically unrelated to inner product.
   * `eqGadget b` (equality on `b` bits) is the non-pseudorandom counterexample: it misses the
     output `true` on a rectangle of density `1/2 × 1/2`, has discrepancy at least `1/4`, and
     satisfies no spectral bound with `L < 4^b / 4`.

## References

- Arkadev Chattopadhyay, Michal Koucký, Bruno Loff, and Sagnik Mukhopadhyay (2019),
  *Simulation theorems via pseudo-random properties*, *Computational Complexity* 28(4):617–659,
  `doi:10.1007/s00037-019-00190-7`.
- J. H. Lindsey (1960s), the Hadamard-matrix rectangle bound, as presented in Eyal Kushilevitz and
  Noam Nisan, *Communication Complexity*, Cambridge University Press (1997), Example 3.29.
- R. E. A. C. Paley (1933), *On orthogonal matrices*, *J. Math. Phys.* 12:311–320.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CKLMPseudorandomGadgetCore

open Finset

/-! ## Section 1: Signs and rectangle correlations -/

/-- The sign `(-1)^c` of a Boolean value `c`, as a real number. -/
def sgn (c : Bool) : ℝ := if c then -1 else 1

/-- Signs square to one: `sgn c * sgn c = 1`. -/
theorem sgn_mul_self (c : Bool) : sgn c * sgn c = 1 := by
  cases c <;> norm_num [sgn]

/-- Signs square to one, power form. -/
theorem sgn_sq (c : Bool) : sgn c ^ 2 = 1 := by
  rw [sq, sgn_mul_self]

/-- Signs have absolute value one. -/
theorem abs_sgn (c : Bool) : |sgn c| = 1 := by
  cases c <;> norm_num [sgn]

/-- Rewrite an `if` whose condition holds. -/
theorem ite_of_pos {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

/-- Rewrite an `if` whose condition fails. -/
theorem ite_of_neg {α : Sort*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

section Gadget

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The sign matrix of a gadget: `sgnG g x y = (-1)^{g(x, y)}`. -/
def sgnG (g : X → Y → Bool) (x : X) (y : Y) : ℝ := sgn (g x y)

/-- Entries of the sign matrix square to one. -/
theorem sgnG_mul_self (g : X → Y → Bool) (x : X) (y : Y) : sgnG g x y * sgnG g x y = 1 :=
  sgn_mul_self _

/-- Entries of the sign matrix have absolute value one. -/
theorem abs_sgnG (g : X → Y → Bool) (x : X) (y : Y) : |sgnG g x y| = 1 :=
  abs_sgn _

/-- The sign matrix of the transposed gadget is the transpose. -/
theorem sgnG_flip (g : X → Y → Bool) (x : X) (y : Y) : sgnG (flip g) y x = sgnG g x y := rfl

/-- The rectangle correlation `∑_{x ∈ A, y ∈ B} (-1)^{g(x, y)}`. -/
def rectCorr (g : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, sgnG g x y

/-- A monochromatic rectangle has correlation `± |A| |B|`. -/
theorem rectCorr_of_const (g : X → Y → Bool) (A : Finset X) (B : Finset Y) (c : Bool)
    (h : ∀ x ∈ A, ∀ y ∈ B, g x y = c) : rectCorr g A B = sgn c * (A.card * B.card) := by
  unfold rectCorr sgnG
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [h x hx y hy]]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## Section 2: Pseudorandomness predicates of a single gadget -/

/-- **Spectral row bound.** The sign matrix `M_g` of `g` has squared operator norm at most `L`:
`∑_x (∑_y (-1)^{g(x,y)} b(y))² ≤ L ∑_y b(y)²` for every real vector `b`. -/
def RowBound (g : X → Y → Bool) (L : ℝ) : Prop :=
  ∀ b : Y → ℝ, ∑ x, (∑ y, sgnG g x y * b y) ^ 2 ≤ L * ∑ y, b y ^ 2

/-- **Spectral bilinear bound.** `(∑_{x,y} a(x) (-1)^{g(x,y)} b(y))² ≤ L ‖a‖² ‖b‖²`. -/
def SpectralBound (g : X → Y → Bool) (L : ℝ) : Prop :=
  ∀ (a : X → ℝ) (b : Y → ℝ),
    (∑ x, ∑ y, a x * sgnG g x y * b y) ^ 2 ≤ L * (∑ x, a x ^ 2) * ∑ y, b y ^ 2

/-- **Two-sided Fourier pseudorandomness.** Both `g` and its transpose satisfy the spectral row
bound `L`. This is the hypothesis used by the blockwise engine and the simulation theorem. -/
def HasFourierPR (g : X → Y → Bool) (L : ℝ) : Prop :=
  RowBound g L ∧ RowBound (flip g) L

/-- **`(γ, δ)`-hitting.** Every rectangle `A × B` with `|A| ≥ γ |X|` and `|B| ≥ δ |Y|` contains
both a `0`-entry and a `1`-entry of `g`. -/
def HasHitting (g : X → Y → Bool) (γ δ : ℝ) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), γ * Fintype.card X ≤ A.card → δ * Fintype.card Y ≤ B.card →
    ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, g x y = c

variable [DecidableEq X] [DecidableEq Y]

/-- The rectangle discrepancy `disc(g) = max_{A, B} |rectCorr g A B| / (|X| |Y|)`. -/
noncomputable def gadgetDisc (g : X → Y → Bool) : ℝ :=
  ((univ : Finset (Finset X)) ×ˢ (univ : Finset (Finset Y))).sup'
      ⟨(∅, ∅), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      (fun p => |rectCorr g p.1 p.2|) /
    ((Fintype.card X : ℝ) * Fintype.card Y)

/-- Every rectangle correlation is bounded by the discrepancy times `|X| |Y|`. -/
theorem abs_rectCorr_le_gadgetDisc [Nonempty X] [Nonempty Y] (g : X → Y → Bool) (A : Finset X)
    (B : Finset Y) :
    |rectCorr g A B| ≤ gadgetDisc g * ((Fintype.card X : ℝ) * Fintype.card Y) := by
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) * Fintype.card Y := by
    have h1 : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    positivity
  unfold gadgetDisc
  rw [div_mul_cancel₀ _ hpos.ne']
  exact Finset.le_sup' (f := fun p : Finset X × Finset Y => |rectCorr g p.1 p.2|) (b := (A, B))
    (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-- The discrepancy is attained by some rectangle. -/
theorem exists_rectCorr_eq_gadgetDisc (g : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y),
      gadgetDisc g = |rectCorr g A B| / ((Fintype.card X : ℝ) * Fintype.card Y) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨(∅, ∅), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩ :
      ((univ : Finset (Finset X)) ×ˢ (univ : Finset (Finset Y))).Nonempty)
    (fun p => |rectCorr g p.1 p.2|)
  exact ⟨p.1, p.2, by unfold gadgetDisc; rw [hp]⟩

/-- The discrepancy is nonnegative. -/
theorem gadgetDisc_nonneg (g : X → Y → Bool) : 0 ≤ gadgetDisc g := by
  obtain ⟨A, B, h⟩ := exists_rectCorr_eq_gadgetDisc g
  rw [h]
  positivity

end Gadget

/-! ## Section 3: Spectral bounds, Lindsey's bound, discrepancy, and hitting -/

section Spectral

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Expanding a sum of squares of inner sums into a double sum over pairs. -/
theorem sum_sq_eq_double {α γ : Type*} (s : Finset α) (t : Finset γ) (f : α → γ → ℝ) :
    ∑ x ∈ s, (∑ y ∈ t, f x y) ^ 2 = ∑ y ∈ t, ∑ y' ∈ t, ∑ x ∈ s, f x y * f x y' := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- A row bound implies the bilinear spectral bound (Cauchy–Schwarz). -/
theorem spectral_of_rowBound {g : X → Y → Bool} {L : ℝ} (h : RowBound g L) :
    SpectralBound g L := by
  intro a b
  have hrw : ∑ x, ∑ y, a x * sgnG g x y * b y = ∑ x, a x * ∑ y, sgnG g x y * b y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrw]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ a (fun x => ∑ y, sgnG g x y * b y)
  have ha : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (∑ x, a x ^ 2) * ∑ x, (∑ y, sgnG g x y * b y) ^ 2 := hcs
    _ ≤ (∑ x, a x ^ 2) * (L * ∑ y, b y ^ 2) := mul_le_mul_of_nonneg_left (h b) ha
    _ = L * (∑ x, a x ^ 2) * ∑ y, b y ^ 2 := by ring

/-- A bilinear spectral bound with `L ≥ 0` gives the row bound of the transposed gadget. -/
theorem rowBound_flip_of_spectral {g : X → Y → Bool} {L : ℝ} (hL : 0 ≤ L)
    (h : SpectralBound g L) : RowBound (flip g) L := by
  intro a
  set c : Y → ℝ := fun y => ∑ x, sgnG (flip g) y x * a x with hc
  have hS : ∑ y, c y ^ 2 = ∑ x, ∑ y, a x * sgnG g x y * c y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sq, hc]
    simp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sgnG_flip]
    ring
  have hb := h a c
  rw [← hS] at hb
  set S := ∑ y, c y ^ 2
  set A := ∑ x, a x ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  show S ≤ L * A
  rcases hS0.lt_or_eq with hpos | hzero
  · have : S * S ≤ (L * A) * S := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]
    positivity

/-- **Transposition invariance of the row bound** (for `L ≥ 0`). -/
theorem rowBound_flip_of_rowBound {g : X → Y → Bool} {L : ℝ} (hL : 0 ≤ L) (h : RowBound g L) :
    RowBound (flip g) L :=
  rowBound_flip_of_spectral hL (spectral_of_rowBound h)

/-- A row bound with `L ≥ 0` yields two-sided Fourier pseudorandomness. -/
theorem hasFourierPR_of_rowBound {g : X → Y → Bool} {L : ℝ} (hL : 0 ≤ L) (h : RowBound g L) :
    HasFourierPR g L :=
  ⟨h, rowBound_flip_of_rowBound hL h⟩

/-- Two-sided Fourier pseudorandomness is symmetric under transposition. -/
theorem HasFourierPR.flip {g : X → Y → Bool} {L : ℝ} (h : HasFourierPR g L) :
    HasFourierPR (flip g) L :=
  ⟨h.2, h.1⟩

/-- Row bounds are monotone in the constant. -/
theorem RowBound.mono {g : X → Y → Bool} {L L' : ℝ} (h : RowBound g L) (hLL : L ≤ L') :
    RowBound g L' := fun b =>
  (h b).trans (mul_le_mul_of_nonneg_right hLL (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Row bounds force `L ≥ 0` as soon as `X` and `Y` are nonempty. -/
theorem RowBound.nonneg [Nonempty X] [Nonempty Y] {g : X → Y → Bool} {L : ℝ}
    (h : RowBound g L) : 0 ≤ L := by
  classical
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hb := h (fun y => if y = y₀ then 1 else 0)
  have hR : ∑ y, (if y = y₀ then (1 : ℝ) else 0) ^ 2 = 1 := by
    simp
  rw [hR, mul_one] at hb
  have hL : (∑ y, sgnG g x₀ y * (if y = y₀ then (1 : ℝ) else 0)) ^ 2 ≤
      ∑ x, (∑ y, sgnG g x y * (if y = y₀ then (1 : ℝ) else 0)) ^ 2 :=
    Finset.single_le_sum (f := fun x => (∑ y, sgnG g x y * (if y = y₀ then (1 : ℝ) else 0)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x₀)
  have h1 : (∑ y, sgnG g x₀ y * (if y = y₀ then (1 : ℝ) else 0)) = sgnG g x₀ y₀ := by
    simp
  rw [h1, sq, sgnG_mul_self] at hL
  linarith

variable [DecidableEq Y]

/-- **Generalized Lindsey bound.** A spectral row bound controls every rectangle correlation:
`rectCorr g A B ² ≤ L |A| |B|`. -/
theorem rectCorr_sq_le {g : X → Y → Bool} {L : ℝ} (h : RowBound g L) (A : Finset X)
    (B : Finset Y) : rectCorr g A B ^ 2 ≤ L * A.card * B.card := by
  set b : Y → ℝ := fun y => if y ∈ B then 1 else 0 with hb
  have hT : ∀ x, ∑ y ∈ B, sgnG g x y = ∑ y, sgnG g x y * b y := by
    intro x
    rw [hb]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hbsq : ∑ y, b y ^ 2 = B.card := by
    rw [hb]
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ))
    (fun x => ∑ y, sgnG g x y * b y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ x ∈ A, (∑ y, sgnG g x y * b y) ^ 2 ≤ ∑ x, (∑ y, sgnG g x y * b y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hrow := h b
  rw [hbsq] at hrow
  have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  unfold rectCorr
  rw [Finset.sum_congr rfl fun x _ => hT x]
  calc _ ≤ (A.card : ℝ) * ∑ x ∈ A, (∑ y, sgnG g x y * b y) ^ 2 := hcs
    _ ≤ (A.card : ℝ) * (L * B.card) := mul_le_mul_of_nonneg_left (hsub.trans hrow) hA
    _ = L * A.card * B.card := by ring

/-- **Spectral bound ⇒ hitting.** If `RowBound g L`, `γ, δ > 0`, and `L < γ δ |X| |Y|`, then
`g` has the `(γ, δ)`-hitting property. -/
theorem hasHitting_of_rowBound [Nonempty X] [Nonempty Y] {g : X → Y → Bool} {L γ δ : ℝ}
    (h : RowBound g L) (hγ : 0 < γ) (hδ : 0 < δ)
    (hL : L < γ * δ * Fintype.card X * Fintype.card Y) : HasHitting g γ δ := by
  intro A B hA hB c
  by_contra hne
  push Not at hne
  have hconst : ∀ x ∈ A, ∀ y ∈ B, g x y = !c := by
    intro x hx y hy
    have := hne x hx y hy
    cases c <;> simp_all
  have hrc := rectCorr_of_const g A B (!c) hconst
  have hsq := rectCorr_sq_le h A B
  rw [hrc, mul_pow, sgn_sq, one_mul] at hsq
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hAp : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hA
  have hBp : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB
  have hAB : γ * δ * Fintype.card X * Fintype.card Y ≤ (A.card : ℝ) * B.card := by
    calc γ * δ * Fintype.card X * Fintype.card Y
        = (γ * Fintype.card X) * (δ * Fintype.card Y) := by ring
      _ ≤ (A.card : ℝ) * B.card := mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)
  have hP : 0 < (A.card : ℝ) * B.card := by positivity
  have hLP : L < (A.card : ℝ) * B.card := lt_of_lt_of_le hL hAB
  have h2 : ((A.card : ℝ) * B.card) ^ 2 ≤ L * ((A.card : ℝ) * B.card) := by
    calc ((A.card : ℝ) * B.card) ^ 2 ≤ L * A.card * B.card := hsq
      _ = L * ((A.card : ℝ) * B.card) := by ring
  nlinarith

variable [DecidableEq X]

/-- **Spectral bound ⇒ low discrepancy.** `RowBound g L` gives `disc(g)² ≤ L / (|X| |Y|)`. -/
theorem gadgetDisc_sq_le [Nonempty X] [Nonempty Y] {g : X → Y → Bool} {L : ℝ}
    (h : RowBound g L) :
    gadgetDisc g ^ 2 ≤ L / ((Fintype.card X : ℝ) * Fintype.card Y) := by
  obtain ⟨A, B, hd⟩ := exists_rectCorr_eq_gadgetDisc g
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hAX : (A.card : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ A
  have hBY : (B.card : ℝ) ≤ Fintype.card Y := by exact_mod_cast Finset.card_le_univ B
  have hsq := rectCorr_sq_le h A B
  have hL0 : 0 ≤ L := h.nonneg
  rw [hd, div_pow, sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : L * A.card * B.card ≤ L * Fintype.card X * Fintype.card Y := by
    have := mul_le_mul hAX hBY (Nat.cast_nonneg _) hX.le
    calc L * A.card * B.card = L * ((A.card : ℝ) * B.card) := by ring
      _ ≤ L * ((Fintype.card X : ℝ) * Fintype.card Y) := mul_le_mul_of_nonneg_left this hL0
      _ = L * Fintype.card X * Fintype.card Y := by ring
  have hXY : 0 < (Fintype.card X : ℝ) * Fintype.card Y := by positivity
  calc rectCorr g A B ^ 2 * ((Fintype.card X : ℝ) * Fintype.card Y)
      ≤ (L * Fintype.card X * Fintype.card Y) * ((Fintype.card X : ℝ) * Fintype.card Y) :=
        mul_le_mul_of_nonneg_right (hsq.trans h1) hXY.le
    _ = L * ((Fintype.card X : ℝ) * Fintype.card Y) ^ 2 := by ring

end Spectral

/-! ## Section 4: A Gram-matrix criterion for spectral bounds -/

section Gram

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Gram criterion.** If the columns of the sign matrix are pairwise nearly orthogonal,
`|∑_x (-1)^{g(x,y)} (-1)^{g(x,y')}| ≤ ε` for `y ≠ y'`, then `RowBound g (|X| + ε |Y|)`. -/
theorem rowBound_of_gram [DecidableEq Y] (g : X → Y → Bool) (ε : ℝ) (hε : 0 ≤ ε)
    (hoff : ∀ y y', y ≠ y' → |∑ x, sgnG g x y * sgnG g x y'| ≤ ε) :
    RowBound g (Fintype.card X + ε * Fintype.card Y) := by
  intro b
  rw [sum_sq_eq_double]
  set G : Y → Y → ℝ := fun y y' => ∑ x, sgnG g x y * sgnG g x y' with hG
  have hdiag : ∀ y, G y y = Fintype.card X := by
    intro y
    simp [hG, sgnG_mul_self]
  have hrw : ∀ y y', ∑ x, sgnG g x y * b y * (sgnG g x y' * b y') = b y * b y' * G y y' := by
    intro y y'
    rw [hG]
    simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hrw]
  have hsplit : ∀ y, ∑ y', b y * b y' * G y y' =
      b y * b y * G y y + ∑ y' ∈ univ.erase y, b y * b y' * G y y' := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  simp_rw [hsplit, hdiag]
  rw [Finset.sum_add_distrib]
  have hoffb : ∀ y, ∑ y' ∈ univ.erase y, b y * b y' * G y y' ≤
      ε * (|b y| * ∑ y', |b y'|) := by
    intro y
    calc ∑ y' ∈ univ.erase y, b y * b y' * G y y'
        ≤ ∑ y' ∈ univ.erase y, |b y * b y' * G y y'| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ y' ∈ univ.erase y, ε * (|b y| * |b y'|) := by
          refine Finset.sum_le_sum fun y' hy' => ?_
          have hne : y ≠ y' := fun h => (Finset.mem_erase.mp hy').1 h.symm
          rw [abs_mul, abs_mul]
          have := hoff y y' hne
          have h0 : 0 ≤ |b y| * |b y'| := by positivity
          nlinarith [abs_nonneg (G y y')]
      _ ≤ ∑ y', ε * (|b y| * |b y'|) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by positivity)
      _ = ε * (|b y| * ∑ y', |b y'|) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum2 : ∑ y, ∑ y' ∈ univ.erase y, b y * b y' * G y y' ≤
      ε * (∑ y, |b y|) ^ 2 := by
    calc _ ≤ ∑ y, ε * (|b y| * ∑ y', |b y'|) := Finset.sum_le_sum fun y _ => hoffb y
      _ = ε * (∑ y, |b y|) ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hcs : (∑ y, |b y|) ^ 2 ≤ Fintype.card Y * ∑ y, b y ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun y => |b y|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs,
      Finset.card_univ] at this
    exact this
  have hdiag' : ∑ y, b y * b y * (Fintype.card X : ℝ) = Fintype.card X * ∑ y, b y ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hdiag']
  have := mul_le_mul_of_nonneg_left hcs hε
  nlinarith

end Gram

/-! ## Section 5: Blockwise notions on `X^n × Y^n` -/

section Block

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}

/-- The block character `χ_S(x, y) = ∏_{i ∈ S} (-1)^{g(x_i, y_i)}` of the `n`-fold gadget. -/
def chiS (g : X → Y → Bool) (S : Finset (Fin n)) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i ∈ S, sgnG g (x i) (y i)

/-- The fiber of `A` through `x` on the coordinates `S`: points of `A` agreeing with `x` on `S`. -/
def fiberOn {Z : Type*} [DecidableEq Z] (S : Finset (Fin n)) (A : Finset (Fin n → Z))
    (x : Fin n → Z) : Finset (Fin n → Z) :=
  A.filter fun x' => ∀ i ∈ S, x' i = x i

/-- The size of the fiber of `A` through `x` on `S`. -/
def fibc {Z : Type*} [DecidableEq Z] (S : Finset (Fin n)) (A : Finset (Fin n → Z))
    (x : Fin n → Z) : ℕ :=
  (fiberOn S A x).card

/-- **Blockwise density** of `A ⊆ Z^n` on the free coordinates `J`, with per-block density `D`
and slack `c`: every fiber on every `S ⊆ J` has at most `c |A| / D^{|S|}` points. With `c = 1`
this is the blockwise min-entropy condition `H_∞(A_S) ≥ |S| log₂ D`, i.e. deficiency at most
`log₂ (|Z| / D)` per block. -/
def DenseOn {Z : Type*} [DecidableEq Z] (J : Finset (Fin n)) (D c : ℕ) (A : Finset (Fin n → Z)) :
    Prop :=
  ∀ S ⊆ J, ∀ x ∈ A, fibc S A x * D ^ S.card ≤ c * A.card

/-- The rectangle correlation of the block character, `∑_{x ∈ A, y ∈ B} χ_S(x, y)`. -/
def corr (g : X → Y → Bool) (S : Finset (Fin n)) (A : Finset (Fin n → X))
    (B : Finset (Fin n → Y)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, chiS g S x y

/-- The `n`-fold composed gadget `g^n(x, y) = (g(x_1, y_1), …, g(x_n, y_n))`. -/
def liftG (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) : Fin n → Bool :=
  fun i => g (x i) (y i)

/-- The number of pairs of `A × B` whose composed outputs agree with `z` on `I`. -/
def hitCount (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool) (A : Finset (Fin n → X))
    (B : Finset (Fin n → Y)) : ℕ :=
  ((A ×ˢ B).filter fun p => ∀ i ∈ I, g (p.1 i) (p.2 i) = z i).card

end Block

/-- **Blockwise `(D, c, ε)`-uniformity.** For every `n`, every nonempty coordinate set `S`, and
every rectangle `A × B ⊆ X^n × Y^n` that is blockwise dense on `S` (density `D`, slack `c`) on
both sides, the block character on `S` has correlation at most `ε^{|S|} |A| |B|`. -/
def HasBlockUniformity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (g : X → Y → Bool) (D c : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)), S.Nonempty →
    ∀ (A : Finset (Fin n → X)) (B : Finset (Fin n → Y)), DenseOn S D c A → DenseOn S D c B →
      |corr g S A B| ≤ ε ^ S.card * (A.card * B.card)

/-- **Blockwise hitting up to `k` free coordinates.** For every nonempty rectangle that is
exactly `D`-dense on both sides on a coordinate set `J` with `|J| ≤ k`, the composed gadget
`g^J` reaches every output string `z ∈ {0,1}^J`. -/
def HasBlockHitting {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (g : X → Y → Bool) (D k : ℕ) : Prop :=
  ∀ (n : ℕ) (J : Finset (Fin n)), J.card ≤ k →
    ∀ (A : Finset (Fin n → X)) (B : Finset (Fin n → Y)), A.Nonempty → B.Nonempty →
      DenseOn J D 1 A → DenseOn J D 1 B →
        ∀ z : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ J, g (x i) (y i) = z i

/-! ## Section 6: The inner-product gadget `IP_b` -/

section InnerProduct

/-- The one-bit character `(-1)^(a ∧ c)`. -/
def chiBit (a c : Bool) : ℝ := if (a && c) = true then -1 else 1

/-- The inner-product character `χ(u, v) = (-1)^⟨u, v⟩` on `Fin b → Bool`. -/
def chiIP {b : ℕ} (u v : Fin b → Bool) : ℝ := ∏ j, chiBit (u j) (v j)

/-- The inner product mod 2 gadget `IP_b(u, v) = ⟨u, v⟩ mod 2` on `b`-bit blocks. -/
def ipGadget (b : ℕ) (u v : Fin b → Bool) : Bool :=
  decide ((univ.filter fun j => (u j && v j) = true).card % 2 = 1)

private theorem neg_one_pow_eq_ite (k : ℕ) :
    ((-1 : ℝ) ^ k) = if k % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, ite_of_neg]
    rw [Nat.even_iff] at h
    omega
  · rw [h.neg_one_pow, ite_of_pos]
    exact Nat.odd_iff.mp h

/-- The character is the sign of the gadget: `χ(u, v) = (-1)^{IP_b(u, v)}`. -/
theorem chiIP_eq_sgnG {b : ℕ} (u v : Fin b → Bool) : chiIP u v = sgnG (ipGadget b) u v := by
  unfold chiIP chiBit sgnG
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, neg_one_pow_eq_ite]
  unfold sgn ipGadget
  by_cases h : (univ.filter fun j => (u j && v j) = true).card % 2 = 1
  · simp [h]
  · simp [h]

/-- The inner-product character is symmetric. -/
theorem chiIP_comm {b : ℕ} (u v : Fin b → Bool) : chiIP u v = chiIP v u := by
  unfold chiIP chiBit
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Bool.and_comm]

/-- Multiplicativity: `χ(u, v) χ(u', v) = χ(u ⊕ u', v)`. -/
theorem chiIP_mul {b : ℕ} (u u' v : Fin b → Bool) :
    chiIP u v * chiIP u' v = chiIP (fun j => xor (u j) (u' j)) v := by
  have hbit : ∀ a a' c : Bool, chiBit a c * chiBit a' c = chiBit (xor a a') c := by
    intro a a' c
    cases a <;> cases a' <;> cases c <;> norm_num [chiBit]
  unfold chiIP
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hbit _ _ _

/-- Character orthogonality: `∑_v χ(u, v) = 2^b [u = 0]`. -/
theorem sum_chiIP {b : ℕ} (u : Fin b → Bool) :
    ∑ v : Fin b → Bool, chiIP u v = if u = (fun _ => false) then (2 : ℝ) ^ b else 0 := by
  unfold chiIP
  have h := Finset.prod_univ_sum (fun _ : Fin b => (univ : Finset Bool))
    (fun j c => chiBit (u j) c)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have hbit : ∀ a : Bool, ∑ c : Bool, chiBit a c = if a then 0 else 2 := by
    intro a
    cases a <;> norm_num [chiBit]
  simp_rw [hbit]
  by_cases hu : u = (fun _ => false)
  · rw [ite_of_pos hu]
    subst hu
    simp
  · rw [ite_of_neg hu]
    have : ∃ j, u j = true := by
      by_contra hne
      exact hu (funext fun j => by
        cases hj : u j
        · rfl
        · exact absurd ⟨j, hj⟩ hne)
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Column orthogonality of the Hadamard matrix of `IP_b`:
`∑_x χ(x, y) χ(x, y') = 2^b [y = y']`. -/
theorem ip_gram {b : ℕ} (y y' : Fin b → Bool) :
    ∑ x : Fin b → Bool, sgnG (ipGadget b) x y * sgnG (ipGadget b) x y' =
      if y = y' then (2 : ℝ) ^ b else 0 := by
  simp_rw [← chiIP_eq_sgnG]
  simp_rw [chiIP_comm _ y, chiIP_comm _ y', chiIP_mul]
  rw [sum_chiIP]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    have := congrFun h j
    cases hy : y j <;> cases hy' : y' j <;> simp_all
  · intro h
    subst h
    funext j
    simp

/-- **Parseval for `IP_b`.** `∑_x (∑_y (-1)^{IP_b(x,y)} b(y))² = 2^b ∑_y b(y)²`. -/
theorem ip_parseval (b : ℕ) (v : (Fin b → Bool) → ℝ) :
    ∑ x, (∑ y, sgnG (ipGadget b) x y * v y) ^ 2 = (2 : ℝ) ^ b * ∑ y, v y ^ 2 := by
  rw [sum_sq_eq_double]
  have hrw : ∀ y y', ∑ x, sgnG (ipGadget b) x y * v y * (sgnG (ipGadget b) x y' * v y') =
      v y * v y' * (if y = y' then (2 : ℝ) ^ b else 0) := by
    intro y y'
    rw [← ip_gram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hrw]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- **`IP_b` is spectrally pseudorandom:** `RowBound (ipGadget b) 2^b`. -/
theorem ip_rowBound (b : ℕ) : RowBound (ipGadget b) ((2 : ℝ) ^ b) := fun v =>
  (ip_parseval b v).le

/-- Two-sided Fourier pseudorandomness of `IP_b` with `L = 2^b`. -/
theorem ip_hasFourierPR (b : ℕ) : HasFourierPR (ipGadget b) ((2 : ℝ) ^ b) :=
  hasFourierPR_of_rowBound (by positivity) (ip_rowBound b)

/-- The block domain of `IP_b` has `2^b` points. -/
theorem card_block (b : ℕ) : Fintype.card (Fin b → Bool) = 2 ^ b := by
  simp

/-- **Lindsey's lemma.** `rectCorr(IP_b, A, B)² ≤ 2^b |A| |B|` for every rectangle. -/
theorem ip_lindsey (b : ℕ) (A B : Finset (Fin b → Bool)) :
    rectCorr (ipGadget b) A B ^ 2 ≤ (2 : ℝ) ^ b * A.card * B.card :=
  rectCorr_sq_le (ip_rowBound b) A B

/-- **Discrepancy of `IP_b`:** `disc(IP_b)² ≤ 2^{-b}`, i.e. `disc(IP_b) ≤ 2^{-b/2}`. -/
theorem ip_gadgetDisc_sq_le (b : ℕ) : gadgetDisc (ipGadget b) ^ 2 ≤ ((2 : ℝ) ^ b)⁻¹ := by
  have h := gadgetDisc_sq_le (ip_rowBound b)
  rw [card_block] at h
  push_cast at h
  have hpos : (0 : ℝ) < 2 ^ b := by positivity
  calc _ ≤ (2 : ℝ) ^ b / ((2 : ℝ) ^ b * 2 ^ b) := h
    _ = ((2 : ℝ) ^ b)⁻¹ := by field_simp

/-- **`IP_b` hitting.** For `γ δ 2^b > 1` with `γ, δ > 0`, `IP_b` is `(γ, δ)`-hitting; e.g. every
rectangle of density at least `2^{-b/2 + 1}` on both sides sees both outputs. -/
theorem ip_hasHitting (b : ℕ) (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (h : 1 < γ * δ * 2 ^ b) :
    HasHitting (ipGadget b) γ δ := by
  apply hasHitting_of_rowBound (ip_rowBound b) hγ hδ
  rw [card_block]
  push_cast
  have hpos : (0 : ℝ) < 2 ^ b := by positivity
  nlinarith

end InnerProduct

/-! ## Section 7: The Paley gadget over `ZMod p` -/

section Paley

variable (p : ℕ) [hp : Fact p.Prime]

/-- The quadratic character `χ` of `ZMod p`, valued in `ℤ`. -/
noncomputable abbrev qchar : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)

/-- The **Paley gadget** on `ZMod p × ZMod p`: `g(x, y) = true` iff `x + y` is a quadratic
non-residue. Its sign matrix is the Paley (Jacobsthal) matrix `χ(x + y)`, with the diagonal
`x + y = 0` set to `+1`. -/
def paleyGadget (x y : ZMod p) : Bool :=
  decide (quadraticChar (ZMod p) (x + y) = -1)

/-- The sign of the Paley gadget: `(-1)^{g(x,y)} = χ(x + y) + [x + y = 0]`. -/
theorem sgnG_paley (x y : ZMod p) :
    sgnG (paleyGadget p) x y =
      ((quadraticChar (ZMod p) (x + y) : ℤ) : ℝ) + (if x + y = 0 then 1 else 0) := by
  unfold sgnG sgn paleyGadget
  by_cases h0 : x + y = 0
  · have hz : quadraticChar (ZMod p) (x + y) = 0 := quadraticChar_eq_zero_iff.mpr h0
    simp [h0, hz]
  · rcases quadraticChar_dichotomy h0 with h1 | h1
    · simp [h1, h0]
    · simp [h1, h0]

/-- The characteristic of `ZMod p` is not `2` once `p ≠ 2`. -/
theorem ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

/-- **Jacobsthal sum.** For `a ≠ 0`, `∑_w χ(w) χ(w + a) = -1` (via the Jacobi sum
`J(χ, χ) = -χ(-1)`). -/
theorem quadChar_shift_sum (hp2 : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∑ w : ZMod p, quadraticChar (ZMod p) w * quadraticChar (ZMod p) (w + a) = -1 := by
  set χ := quadraticChar (ZMod p) with hχ
  have hne : χ ≠ 1 := quadraticChar_ne_one (ringChar_ne_two p hp2)
  have hinv : χ⁻¹ = χ := (quadraticChar_isQuadratic (ZMod p)).inv
  have hJ : jacobiSum χ χ = -χ (-1) := by
    have := jacobiSum_nontrivial_inv hne
    rwa [hinv] at this
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hsub : ∑ w : ZMod p, χ w * χ (w + a) = ∑ t : ZMod p, χ (-a * t) * χ (-a * t + a) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (-a) hna) (fun t => χ (-a * t) * χ (-a * t + a))
      (fun w => χ w * χ (w + a)) (fun t => rfl)).symm
  rw [hsub]
  have hpt : ∀ t : ZMod p, χ (-a * t) * χ (-a * t + a) = χ (-1) * (χ t * χ (1 - t)) := by
    intro t
    have e1 : -a * t + a = a * (1 - t) := by ring
    have e2 : -a * t = (-1) * a * t := by ring
    rw [e1, e2, map_mul, map_mul, map_mul]
    have hsq : χ a * χ a = 1 := by
      have := quadraticChar_sq_one ha
      rw [sq] at this
      exact this
    calc χ (-1) * χ a * χ t * (χ a * χ (1 - t))
        = χ (-1) * (χ a * χ a) * (χ t * χ (1 - t)) := by ring
      _ = χ (-1) * (χ t * χ (1 - t)) := by rw [hsq, mul_one]
  rw [Finset.sum_congr rfl fun t _ => hpt t, ← Finset.mul_sum]
  have hjac : ∑ t : ZMod p, χ t * χ (1 - t) = jacobiSum χ χ := rfl
  rw [hjac, hJ]
  have hm1 : χ (-1) * χ (-1) = 1 := by
    have := quadraticChar_sq_one (F := ZMod p) (a := -1) (neg_ne_zero.mpr one_ne_zero)
    rw [sq] at this
    exact this
  linarith [hm1]

/-- **Column correlations of the Paley matrix.** For `y ≠ y'`, the two columns have inner
product `-1 + χ(a) + χ(-a)` with `a = y' - y`; in particular it has absolute value at most `3`. -/
theorem paley_gram_off (hp2 : p ≠ 2) (y y' : ZMod p) (hne : y ≠ y') :
    |∑ x : ZMod p, sgnG (paleyGadget p) x y * sgnG (paleyGadget p) x y'| ≤ 3 := by
  set χ := quadraticChar (ZMod p) with hχ
  set a := y' - y with ha
  have ha0 : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set F : ZMod p → ℤ := fun w =>
    (χ w + if w = 0 then 1 else 0) * (χ (w + a) + if w + a = 0 then 1 else 0) with hF
  have hsum : ∑ x : ZMod p, sgnG (paleyGadget p) x y * sgnG (paleyGadget p) x y' =
      ((∑ w : ZMod p, F w : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => ?_)
    simp only [Equiv.coe_addRight, hF]
    rw [sgnG_paley, sgnG_paley]
    have e2 : x + y + a = x + y' := by rw [ha]; ring
    rw [e2]
    push_cast
    rfl
  rw [hsum]
  have e1 : ∑ w : ZMod p, χ w * (if w + a = 0 then (1 : ℤ) else 0) = χ (-a) := by
    have : ∀ w : ZMod p, χ w * (if w + a = 0 then (1 : ℤ) else 0) = if w = -a then χ w else 0 := by
      intro w
      by_cases hw : w = -a
      · subst hw; simp
      · have : ¬ (w + a = 0) := fun h => hw (eq_neg_of_add_eq_zero_left h)
        simp [hw, this]
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_ite_eq']
    simp
  have e2 : ∑ w : ZMod p, (if w = 0 then (1 : ℤ) else 0) * χ (w + a) = χ a := by
    simp [ite_mul]
  have e3 : ∑ w : ZMod p, (if w = 0 then (1 : ℤ) else 0) * (if w + a = 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = 0
    · subst hw; simp [ha0]
    · simp [hw]
  have hexp : ∑ w : ZMod p, F w = -1 + χ a + χ (-a) := by
    have hsplit : ∀ w : ZMod p, F w = χ w * χ (w + a) + χ w * (if w + a = 0 then 1 else 0) +
        (if w = 0 then 1 else 0) * χ (w + a) +
        (if w = 0 then 1 else 0) * (if w + a = 0 then 1 else 0) := by
      intro w
      simp only [hF]
      ring
    rw [Finset.sum_congr rfl fun w _ => hsplit w, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, quadChar_shift_sum p hp2 a ha0, e1, e2, e3]
    ring
  rw [hexp]
  have hb : ∀ u : ZMod p, |((χ u : ℤ) : ℝ)| ≤ 1 := by
    intro u
    by_cases hu : u = 0
    · rw [hχ, quadraticChar_eq_zero_iff.mpr hu]; simp
    · rcases quadraticChar_dichotomy hu with h | h <;> rw [hχ, h] <;> simp
  push_cast
  have h1 := hb a
  have h2 := hb (-a)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The Paley gadget is spectrally pseudorandom:** `RowBound (paleyGadget p) (4p)` for every
odd prime `p`. -/
theorem paley_rowBound (hp2 : p ≠ 2) : RowBound (paleyGadget p) (4 * p) := by
  have h := rowBound_of_gram (paleyGadget p) 3 (by norm_num)
    (fun y y' hne => paley_gram_off p hp2 y y' hne)
  rw [ZMod.card] at h
  have : ((p : ℝ) + 3 * p) = 4 * p := by ring
  rw [this] at h
  exact h

/-- Two-sided Fourier pseudorandomness of the Paley gadget with `L = 4p`. -/
theorem paley_hasFourierPR (hp2 : p ≠ 2) : HasFourierPR (paleyGadget p) (4 * p) :=
  hasFourierPR_of_rowBound (by positivity) (paley_rowBound p hp2)

/-- **Discrepancy of the Paley gadget:** `disc(Paley_p)² ≤ 4 / p`. -/
theorem paley_gadgetDisc_sq_le (hp2 : p ≠ 2) : gadgetDisc (paleyGadget p) ^ 2 ≤ 4 / p := by
  have h := gadgetDisc_sq_le (paley_rowBound p hp2)
  rw [ZMod.card] at h
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  calc _ ≤ 4 * (p : ℝ) / ((p : ℝ) * p) := h
    _ = 4 / p := by field_simp

/-- **Paley hitting.** For `γ, δ > 0` with `γ δ p > 4`, the Paley gadget is `(γ, δ)`-hitting. -/
theorem paley_hasHitting (hp2 : p ≠ 2) (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ)
    (h : 4 < γ * δ * p) : HasHitting (paleyGadget p) γ δ := by
  apply hasHitting_of_rowBound (paley_rowBound p hp2) hγ hδ
  rw [ZMod.card]
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  nlinarith

end Paley

/-! ## Section 8: The equality gadget is not pseudorandom -/

section Equality

/-- The **equality gadget** `EQ_b(x, y) = [x = y]` on `b`-bit blocks. -/
def eqGadget (b : ℕ) (x y : Fin b → Bool) : Bool := decide (x = y)

/-- The half of the cube whose first bit is `c` (for `b ≥ 1`). -/
def halfCube (b : ℕ) (hb : 1 ≤ b) (c : Bool) : Finset (Fin b → Bool) :=
  univ.filter fun x => x ⟨0, hb⟩ = c

/-- Each half of the cube has `2^{b-1}` points, i.e. half of `2^b`. -/
theorem two_mul_card_halfCube (b : ℕ) (hb : 1 ≤ b) (c : Bool) :
    2 * (halfCube b hb c).card = 2 ^ b := by
  have hsplit : (halfCube b hb c).card + (halfCube b hb (!c)).card = 2 ^ b := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b → Bool)))
      (fun x => x ⟨0, hb⟩ = c)
    rw [Finset.card_univ, card_block] at h
    unfold halfCube
    have he : (univ.filter fun x : Fin b → Bool => x ⟨0, hb⟩ = !c) =
        univ.filter fun x : Fin b → Bool => ¬ x ⟨0, hb⟩ = c := by
      ext x
      cases c <;> cases x ⟨0, hb⟩ <;> simp
    rw [he]
    exact h
  have hbij : (halfCube b hb c).card = (halfCube b hb (!c)).card := by
    apply Finset.card_bij (fun x _ => Function.update x ⟨0, hb⟩ (!c))
    · intro x hx
      simp [halfCube]
    · intro x hx x' hx' h
      have hx0 : x ⟨0, hb⟩ = c := (Finset.mem_filter.mp hx).2
      have hx0' : x' ⟨0, hb⟩ = c := (Finset.mem_filter.mp hx').2
      funext j
      by_cases hj : j = ⟨0, hb⟩
      · subst hj; rw [hx0, hx0']
      · have := congrFun h j
        simpa [Function.update_of_ne hj] using this
    · intro y hy
      have hy0 : y ⟨0, hb⟩ = !c := (Finset.mem_filter.mp hy).2
      refine ⟨Function.update y ⟨0, hb⟩ c, by simp [halfCube], ?_⟩
      funext j
      by_cases hj : j = ⟨0, hb⟩
      · subst hj; simp [hy0]
      · simp [Function.update_of_ne hj]
  omega

/-- On the rectangle `{x₀ = false} × {y₀ = true}` the equality gadget is constantly `false`. -/
theorem eq_const_false_on_halves (b : ℕ) (hb : 1 ≤ b) :
    ∀ x ∈ halfCube b hb false, ∀ y ∈ halfCube b hb true, eqGadget b x y = false := by
  intro x hx y hy
  have hx0 : x ⟨0, hb⟩ = false := (Finset.mem_filter.mp hx).2
  have hy0 : y ⟨0, hb⟩ = true := (Finset.mem_filter.mp hy).2
  unfold eqGadget
  rw [decide_eq_false_iff_not]
  intro h
  rw [h, hy0] at hx0
  exact Bool.noConfusion hx0

/-- **`EQ_b` fails hitting.** For every `b ≥ 1`, the equality gadget is not `(1/2, 1/2)`-hitting:
the half-by-half rectangle `{x₀ = 0} × {y₀ = 1}` never outputs `true`. -/
theorem eq_not_hasHitting (b : ℕ) (hb : 1 ≤ b) : ¬ HasHitting (eqGadget b) (1 / 2) (1 / 2) := by
  intro h
  have hA : (1 / 2 : ℝ) * Fintype.card (Fin b → Bool) ≤ (halfCube b hb false).card := by
    have := two_mul_card_halfCube b hb false
    rw [card_block]
    have : (2 : ℝ) * (halfCube b hb false).card = 2 ^ b := by exact_mod_cast this
    push_cast
    linarith
  have hB : (1 / 2 : ℝ) * Fintype.card (Fin b → Bool) ≤ (halfCube b hb true).card := by
    have := two_mul_card_halfCube b hb true
    rw [card_block]
    have : (2 : ℝ) * (halfCube b hb true).card = 2 ^ b := by exact_mod_cast this
    push_cast
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := h _ _ hA hB true
  rw [eq_const_false_on_halves b hb x hx y hy] at hxy
  exact Bool.noConfusion hxy

/-- The half-by-half monochromatic rectangle of `EQ_b` has correlation `4^b / 4`. -/
theorem eq_rectCorr_halves (b : ℕ) (hb : 1 ≤ b) :
    rectCorr (eqGadget b) (halfCube b hb false) (halfCube b hb true) = (2 : ℝ) ^ b * 2 ^ b / 4 := by
  rw [rectCorr_of_const _ _ _ false (eq_const_false_on_halves b hb)]
  have h1 : (2 : ℝ) * (halfCube b hb false).card = 2 ^ b := by
    exact_mod_cast two_mul_card_halfCube b hb false
  have h2 : (2 : ℝ) * (halfCube b hb true).card = 2 ^ b := by
    exact_mod_cast two_mul_card_halfCube b hb true
  have hA : ((halfCube b hb false).card : ℝ) = 2 ^ b / 2 := by linarith
  have hB : ((halfCube b hb true).card : ℝ) = 2 ^ b / 2 := by linarith
  simp only [sgn, Bool.false_eq_true, ite_false, one_mul]
  rw [hA, hB]
  ring

/-- **`EQ_b` has large discrepancy:** `disc(EQ_b) ≥ 1/4` for every `b ≥ 1`, in contrast with
`disc(IP_b) ≤ 2^{-b/2}`. -/
theorem eq_gadgetDisc_ge (b : ℕ) (hb : 1 ≤ b) : 1 / 4 ≤ gadgetDisc (eqGadget b) := by
  have h := abs_rectCorr_le_gadgetDisc (eqGadget b) (halfCube b hb false) (halfCube b hb true)
  rw [eq_rectCorr_halves, card_block] at h
  push_cast at h
  have hpos : (0 : ℝ) < 2 ^ b * 2 ^ b := by positivity
  rw [abs_of_nonneg (by positivity)] at h
  nlinarith

/-- **`EQ_b` has no useful spectral bound:** any `RowBound (eqGadget b) L` forces
`L ≥ 4^b / 4`, the trivial order (compare `L = 2^b` for `IP_b`). -/
theorem eq_rowBound_ge (b : ℕ) (hb : 1 ≤ b) (L : ℝ) (h : RowBound (eqGadget b) L) :
    (2 : ℝ) ^ b * 2 ^ b / 4 ≤ L := by
  have hsq := rectCorr_sq_le h (halfCube b hb false) (halfCube b hb true)
  rw [eq_rectCorr_halves] at hsq
  have h1 : (2 : ℝ) * (halfCube b hb false).card = 2 ^ b := by
    exact_mod_cast two_mul_card_halfCube b hb false
  have h2 : (2 : ℝ) * (halfCube b hb true).card = 2 ^ b := by
    exact_mod_cast two_mul_card_halfCube b hb true
  have hA : ((halfCube b hb false).card : ℝ) = 2 ^ b / 2 := by linarith
  have hB : ((halfCube b hb true).card : ℝ) = 2 ^ b / 2 := by linarith
  rw [hA, hB] at hsq
  have hpos : (0 : ℝ) < 2 ^ b * 2 ^ b / 4 := by positivity
  have : ((2 : ℝ) ^ b * 2 ^ b / 4) * ((2 : ℝ) ^ b * 2 ^ b / 4) ≤
      L * ((2 : ℝ) ^ b * 2 ^ b / 4) := by
    calc ((2 : ℝ) ^ b * 2 ^ b / 4) * ((2 : ℝ) ^ b * 2 ^ b / 4)
        = ((2 : ℝ) ^ b * 2 ^ b / 4) ^ 2 := by ring
      _ ≤ L * (2 ^ b / 2) * (2 ^ b / 2) := hsq
      _ = L * ((2 : ℝ) ^ b * 2 ^ b / 4) := by ring
  exact le_of_mul_le_mul_right this hpos

end Equality

end PNP.CKLMPseudorandomGadgetCore
