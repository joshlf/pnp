/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGW89FourCycleQuasirandomCore

/-!
# Exact Moments, Chebyshev Largeness, and Small-Slice Enumeration for `box(M_T)`

This module proves that the Chung–Graham–Wilson four-cycle quasirandomness property `boxProp`
(`box(M_T) ≤ 3 N^{3/2}`, implemented via the exact integer test `box(M_T)^2 ≤ 9 N^3`) is
unconditionally large (`LargeDensity boxProp (fun _ => 2)`) across all input lengths `m : Nat`:

1. **Coordinate-Flip Orthogonality (`Sections 1–2`):**
   - Represents `m`-variable Boolean truth tables as uniform vectors `g : Fin (2 ^ m) → Bool`
     on the `r × c` grid (`r = 2 ^ ⌊m / 2⌋`, `c = 2 ^ ⌈m / 2⌉`, `r · c = N = 2 ^ m`).
   - Proves exact involution orthogonality of nondegenerate four-cycle Walsh characters
     `chiQ c g q` (`sum_chiQ_eq_zero`, `sum_chiQ_mul_chiQ`).
2. **Exact First and Second Moments (`Section 3`):**
   - Proves the exact uniform expectation `E[box(M)] = r · c · (r + c - 1)` for arbitrary
     `r × c = N` (`sum_boxSum_exact`), handling both even `m` (`r = c = √N`, yielding
     `2 N^{3/2} - N`) and odd `m` (`c = 2 r`, e.g., at `m = 5` with `r = 4, c = 8`, yielding
     `352`, strictly distinguishing rectangular odd slices from the square even formula).
   - Proves the exact uniform variance `Var[box(M)] = 4 r (r - 1) c (c - 1)`
     (`sum_boxSum_var_exact`).
3. **Uniform Chebyshev Largeness (`Sections 4–5`):**
   - Applies Chebyshev's inequality in pure integer arithmetic (`failSet_card_bound`) to show
     that at every slice `m : Nat`, strictly at most `124 / 1000` of all `2 ^ (2 ^ m)` tables
     fail `boxProp` (worst case `m = 3`: Chebyshev bound `96 / 784 ≈ 0.12245 < 0.124`),
     yielding `≥ 87.6%` density (`boxProp_density_876`) and unconditionally
     `LargeDensity boxProp (fun _ => 2)` (`boxProp_largeDensity`).
4. **Exact Small-Slice Witnesses (`Section 6`):**
   - Verifies exact enumerations by `decide` at `m = 2` (`0 / 16` failures, sum `192`,
     variance sum `256`) and `m = 3` (`0 / 256` failures, sum `10240`, variance sum `24576`),
     verifies the odd-slice mean `352` at `m = 5`, and proves the exact `m = 4` failure count
     `128 / 65,536` (`failSet_four_card`, `uniformHits_boxProp_four`) via the exact rank-1
     characterization of failing `4 × 4` tables.

## References

- Fan R. K. Chung, Ronald L. Graham, and Richard M. Wilson, *Quasi-random graphs*,
  Combinatorica 9(4):345–362, 1989 (`doi:10.1007/BF02125347`).
- Alexander A. Razborov and Steven Rudich, *Natural proofs*, J. Comput. System Sci.
  55(1):24–35, 1997 (`doi:10.1006/jcss.1997.1494`).
-/

namespace PNP.CGW89BoxNormLargenessCore

open Finset PNP.CGW89FourCycleQuasirandomCore

/-! ## Section 1: Coordinate Flips and Uniform Tables -/

section Flip

variable {N : Nat}

/-- Flip coordinate `e` of a Boolean vector. -/
def flipAt (e : Fin N) (g : Fin N → Bool) : Fin N → Bool := fun i => if i = e then !g i else g i

/-- Flipping twice is the identity. -/
theorem flipAt_flipAt (e : Fin N) (g : Fin N → Bool) : flipAt e (flipAt e g) = g := by
  funext i
  unfold flipAt
  split_ifs <;> simp

/-- Coordinate flip as an involutive equivalence. -/
def flipEquiv (e : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun := flipAt e
  invFun := flipAt e
  left_inv := flipAt_flipAt e
  right_inv := flipAt_flipAt e

/-- A function that changes sign under a coordinate flip sums to zero over all vectors. -/
theorem sum_eq_zero_of_flip_neg (e : Fin N) (F : (Fin N → Bool) → Int)
    (h : ∀ g, F (flipAt e g) = -F g) : ∑ g, F g = 0 := by
  have h1 : ∑ g, F (flipEquiv e g) = ∑ g, F g := Equiv.sum_comp (flipEquiv e) F
  simp only [flipEquiv, Equiv.coe_fn_mk, h, sum_neg_distrib] at h1
  linarith

/-- Truth table of a Boolean vector. -/
def tbl (g : Fin N → Bool) : List Bool := List.ofFn g

/-- `tbl g` has length `N`. -/
@[simp] theorem tbl_length (g : Fin N → Bool) : (tbl g).length = N := List.length_ofFn

/-- Reading `tbl g` at index `i`. -/
theorem tbl_getD (g : Fin N → Bool) (i : Nat) :
    (tbl g).getD i false = if h : i < N then g ⟨i, h⟩ else false := by
  unfold tbl
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

/-- Signed `r × c` matrix of a Boolean vector. -/
def sg (c : Nat) (g : Fin N → Bool) : Nat → Nat → Int := signMatrix (tbl g) c

/-- Effect of a coordinate flip on one sign entry. -/
theorem sg_flipAt (c : Nat) (e : Fin N) (g : Fin N → Bool) (a b : Nat) :
    sg c (flipAt e g) a b = if a * c + b = e.val then -sg c g a b else sg c g a b := by
  unfold sg signMatrix entry
  rw [tbl_getD, tbl_getD]
  by_cases h : a * c + b < N
  · simp only [h, ↓reduceDIte, flipAt]
    by_cases he : a * c + b = e.val
    · simp only [↓reduceIte, he]
      cases g e <;> simp [sgnB]
    · have : (⟨a * c + b, h⟩ : Fin N) ≠ e := fun h' => he (congrArg Fin.val h')
      simp only [this, ↓reduceIte, he]
  · have he : a * c + b ≠ e.val := by have := e.isLt; omega
    simp only [h, ↓reduceDIte, he, ↓reduceIte]

end Flip

/-! ## Section 2: Four-Cycle Characters -/

/-- Index quadruples `((x, x'), (y, y'))`. -/
abbrev Quad := (Nat × Nat) × (Nat × Nat)

/-- The quadruples of an `r × c` grid. -/
def gridQ (r c : Nat) : Finset Quad := (range r ×ˢ range r) ×ˢ (range c ×ˢ range c)

/-- Unfolding a sum over `gridQ` into four nested sums. -/
theorem sum_gridQ (r c : Nat) (F : Quad → Int) :
    ∑ q ∈ gridQ r c, F q =
      ∑ x ∈ range r, ∑ x' ∈ range r, ∑ y ∈ range c, ∑ y' ∈ range c, F ((x, x'), (y, y')) := by
  rw [gridQ, sum_product, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  rw [sum_product]

/-- Nondegenerate quadruples: `x ≠ x'` and `y ≠ y'`. -/
def NonDeg (q : Quad) : Prop := q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2

instance : DecidablePred NonDeg := fun _ => instDecidableAnd

/-- Grid cells hit by a quadruple. -/
def MemQ (q : Quad) (i j : Nat) : Prop := (i = q.1.1 ∨ i = q.1.2) ∧ (j = q.2.1 ∨ j = q.2.2)

instance (q : Quad) (i j : Nat) : Decidable (MemQ q i j) := instDecidableAnd

/-- Row-major cells are injective inside the column range. -/
theorem grid_inj {a b i j c : Nat} (hb : b < c) (hj : j < c) :
    a * c + b = i * c + j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    have hc : 0 < c := by omega
    have h1 : (b + a * c) / c = (j + i * c) / c := by rw [Nat.add_comm b, Nat.add_comm j, h]
    have h2 : (b + a * c) % c = (j + i * c) % c := by rw [Nat.add_comm b, Nat.add_comm j, h]
    rw [Nat.add_mul_div_right _ _ hc, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hb,
      Nat.div_eq_of_lt hj] at h1
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hj] at h2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

variable {N : Nat}

/-- Four-cycle character `χ_q(g) = s(x,y) s(x,y') s(x',y) s(x',y')`. -/
def chiQ (c : Nat) (g : Fin N → Bool) (q : Quad) : Int :=
  sg c g q.1.1 q.2.1 * sg c g q.1.1 q.2.2 * sg c g q.1.2 q.2.1 * sg c g q.1.2 q.2.2

/-- Sign entries square to `1`. -/
theorem sg_mul_self (c : Nat) (g : Fin N → Bool) (a b : Nat) : sg c g a b * sg c g a b = 1 := by
  unfold sg signMatrix sgnB; split_ifs <;> rfl

/-- Characters square to `1`. -/
theorem chiQ_mul_self (c : Nat) (g : Fin N → Bool) (q : Quad) : chiQ c g q * chiQ c g q = 1 := by
  have h1 := sg_mul_self c g q.1.1 q.2.1
  have h2 := sg_mul_self c g q.1.1 q.2.2
  have h3 := sg_mul_self c g q.1.2 q.2.1
  have h4 := sg_mul_self c g q.1.2 q.2.2
  have e : chiQ c g q * chiQ c g q = (sg c g q.1.1 q.2.1 * sg c g q.1.1 q.2.1) *
      (sg c g q.1.1 q.2.2 * sg c g q.1.1 q.2.2) * (sg c g q.1.2 q.2.1 * sg c g q.1.2 q.2.1) *
      (sg c g q.1.2 q.2.2 * sg c g q.1.2 q.2.2) := by unfold chiQ; ring
  rw [e, h1, h2, h3, h4]; rfl

/-- Degenerate quadruples have character `1`. -/
theorem chiQ_of_not_nonDeg (c : Nat) (g : Fin N → Bool) {q : Quad} (h : ¬ NonDeg q) :
    chiQ c g q = 1 := by
  obtain ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ := q
  unfold NonDeg at h
  simp only [not_and_or, not_not] at h
  unfold chiQ
  rcases h with h | h
  · subst h
    have h1 := sg_mul_self c g x y
    have h2 := sg_mul_self c g x y'
    calc sg c g x y * sg c g x y' * sg c g x y * sg c g x y'
        = (sg c g x y * sg c g x y) * (sg c g x y' * sg c g x y') := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := rfl
  · subst h
    have h1 := sg_mul_self c g x y
    have h2 := sg_mul_self c g x' y
    calc sg c g x y * sg c g x y * sg c g x' y * sg c g x' y
        = (sg c g x y * sg c g x y) * (sg c g x' y * sg c g x' y) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := rfl

/-- Flipping cell `(i, j)` negates exactly the characters whose four-cycle contains it. -/
theorem chiQ_flipAt (c : Nat) (g : Fin N → Bool) {q : Quad} (hq : NonDeg q) (hy : q.2.1 < c)
    (hy' : q.2.2 < c) {i j : Nat} (hj : j < c) (e : Fin N) (he : e.val = i * c + j) :
    chiQ c (flipAt e g) q = (if MemQ q i j then -1 else 1) * chiQ c g q := by
  obtain ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ := q
  obtain ⟨hx, hyy⟩ := hq
  dsimp only at hx hyy hy hy'
  simp only [chiQ, sg_flipAt, he, grid_inj hy hj, grid_inj hy' hj, MemQ]
  by_cases h1 : x = i <;> by_cases h2 : x' = i <;> by_cases h3 : y = j <;> by_cases h4 : y' = j
  all_goals
    simp only [h1, h2, h3, h4, eq_comm (a := i), eq_comm (a := j), and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte] at *
    first | contradiction | ring

/-! ## Section 3: Exact Expectation and Variance of `box(M_T)` -/

/-- Nondegenerate quadruples in an `r × c` grid. -/
def nonDegQ (r c : Nat) : Finset Quad := (gridQ r c).filter NonDeg

/-- Degenerate quadruples in an `r × c` grid. -/
def degQ (r c : Nat) : Finset Quad := (gridQ r c).filter (fun q => ¬ NonDeg q)

/-- Off-diagonal pairs in `range n ×ˢ range n`. -/
def offDiagRange (n : Nat) : Finset (Nat × Nat) := (range n ×ˢ range n).filter (fun p => p.1 ≠ p.2)

/-- Number of ordered distinct pairs in `range n` is `n * (n - 1)`. -/
theorem card_offDiagRange (n : Nat) : (offDiagRange n).card = n * (n - 1) := by
  have hdisj : Disjoint (offDiagRange n) ((range n ×ˢ range n).filter (fun p => p.1 = p.2)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hunion : offDiagRange n ∪ (range n ×ˢ range n).filter (fun p => p.1 = p.2) =
      range n ×ˢ range n := by
    ext p
    simp only [mem_union, offDiagRange, mem_filter, mem_product, mem_range]
    tauto
  have hdiag : ((range n ×ˢ range n).filter (fun p => p.1 = p.2)).card = n := by
    have heq : (range n ×ˢ range n).filter (fun p => p.1 = p.2) = (range n).image (fun i => (i, i)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨hi, hi⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_range]
  have htot := card_union_of_disjoint hdisj
  rw [hunion, card_product, card_range, hdiag] at htot
  cases n with
  | zero => simp at htot; omega
  | succ k => rw [Nat.mul_succ] at htot; rw [Nat.add_sub_cancel]; omega

/-- `nonDegQ r c` is the product of row and column off-diagonal pairs. -/
theorem nonDegQ_eq_product (r c : Nat) : nonDegQ r c = offDiagRange r ×ˢ offDiagRange c := by
  ext ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
  simp only [nonDegQ, gridQ, offDiagRange, NonDeg, mem_filter, mem_product, mem_range]
  tauto

/-- Number of nondegenerate quadruples is `r * (r - 1) * (c * (c - 1))`. -/
theorem card_nonDegQ (r c : Nat) : (nonDegQ r c).card = r * (r - 1) * (c * (c - 1)) := by
  rw [nonDegQ_eq_product, card_product, card_offDiagRange, card_offDiagRange]

/-- Number of degenerate quadruples is `r * c * (r + c - 1)` when `1 ≤ r` and `1 ≤ c`. -/
theorem card_degQ {r c : Nat} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (degQ r c).card = r * c * (r + c - 1) := by
  have hdisj : Disjoint (degQ r c) (nonDegQ r c) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hunion : degQ r c ∪ nonDegQ r c = gridQ r c := by
    ext q
    simp only [mem_union, degQ, nonDegQ, mem_filter]
    tauto
  have htot := card_union_of_disjoint hdisj
  rw [hunion, gridQ, card_product, card_product, card_product, card_range, card_range,
    card_nonDegQ] at htot
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hsub : r' + 1 + (c' + 1) - 1 = r' + c' + 1 := by omega
  have hlin : (r' + 1) * (r' + 1) * ((c' + 1) * (c' + 1)) =
      (r' + 1) * (c' + 1) * (r' + 1 + (c' + 1) - 1) +
      (r' + 1) * (r' + 1 - 1) * ((c' + 1) * (c' + 1 - 1)) := by
    rw [hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  omega

/-- `boxSum` splits into degenerate constant `degQ.card` plus nondegenerate character sum. -/
theorem boxSum_eq_deg_add_nonDeg (r c : Nat) (g : Fin N → Bool) :
    boxSum (sg c g) r c = ((degQ r c).card : Int) + ∑ q ∈ nonDegQ r c, chiQ c g q := by
  have hbox : boxSum (sg c g) r c = ∑ q ∈ gridQ r c, chiQ c g q := by
    rw [sum_gridQ]; rfl
  rw [hbox]
  have hdisj : Disjoint (degQ r c) (nonDegQ r c) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hunion : degQ r c ∪ nonDegQ r c = gridQ r c := by
    ext q; simp only [mem_union, degQ, nonDegQ, mem_filter]; tauto
  rw [← hunion, sum_union hdisj]
  congr 1
  have hdeg : ∑ q ∈ degQ r c, chiQ c g q = ∑ _q ∈ degQ r c, (1 : Int) :=
    sum_congr rfl fun q hq => chiQ_of_not_nonDeg c g (mem_filter.mp hq).2
  rw [hdeg, sum_const, nsmul_eq_mul, mul_one]

/-- Every nondegenerate character has zero sum over all Boolean tables. -/
theorem sum_chiQ_eq_zero {r c : Nat} (hrc : r * c = N) {q : Quad} (hq : q ∈ nonDegQ r c) :
    ∑ g : Fin N → Bool, chiQ c g q = 0 := by
  rw [nonDegQ_eq_product, mem_product] at hq
  obtain ⟨hx, hy⟩ := hq
  simp only [offDiagRange, mem_filter, mem_product, mem_range] at hx hy
  have hlt : q.1.1 * c + q.2.1 < N := by
    rw [← hrc]
    have h1 : (q.1.1 + 1) * c ≤ r * c := Nat.mul_le_mul_right c hx.1.1
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  let e : Fin N := ⟨q.1.1 * c + q.2.1, hlt⟩
  refine sum_eq_zero_of_flip_neg e _ fun g => ?_
  have hflip := chiQ_flipAt c g ⟨hx.2, hy.2⟩ hy.1.1 hy.1.2 hy.1.1 e rfl
  have hmem : MemQ q q.1.1 q.2.1 := ⟨Or.inl rfl, Or.inl rfl⟩
  simp only [hmem, ↓reduceIte] at hflip
  linarith

/-- **Exact First Moment of `box(M_T)`** for arbitrary `r × c = N` (`1 ≤ r`, `1 ≤ c`):
`∑_g box(M_g) = 2 ^ N * r * c * (r + c - 1)`. Works uniformly for both even and odd `m`. -/
theorem sum_boxSum_exact {r c : Nat} (hr : 1 ≤ r) (hc : 1 ≤ c) (hrc : r * c = N) :
    ∑ g : Fin N → Bool, boxSum (sg c g) r c =
      (2 ^ N : Int) * ((r * c * (r + c - 1) : Nat) : Int) := by
  have hsplit : ∑ g : Fin N → Bool, boxSum (sg c g) r c =
      ∑ g : Fin N → Bool, (((degQ r c).card : Int) + ∑ q ∈ nonDegQ r c, chiQ c g q) :=
    sum_congr rfl fun g _ => boxSum_eq_deg_add_nonDeg r c g
  rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, card_degQ hr hc, sum_comm]
  have hzero : ∑ q ∈ nonDegQ r c, ∑ g : Fin N → Bool, chiQ c g q = 0 :=
    sum_eq_zero fun q hq => sum_chiQ_eq_zero hrc hq
  rw [hzero, add_zero]
  push_cast
  rfl

/-- Two quadruples trace the same unordered 4-cycle. -/
def SameCycle (q₁ q₂ : Quad) : Prop :=
  ((q₁.1.1 = q₂.1.1 ∧ q₁.1.2 = q₂.1.2) ∨ (q₁.1.1 = q₂.1.2 ∧ q₁.1.2 = q₂.1.1)) ∧
  ((q₁.2.1 = q₂.2.1 ∧ q₁.2.2 = q₂.2.2) ∨ (q₁.2.1 = q₂.2.2 ∧ q₁.2.2 = q₂.2.1))

instance (q₁ q₂ : Quad) : Decidable (SameCycle q₁ q₂) := instDecidableAnd

/-- Equivalent 4-cycles define identical characters. -/
theorem chiQ_eq_of_sameCycle (c : Nat) (g : Fin N → Bool) {q₁ q₂ : Quad}
    (h : SameCycle q₁ q₂) : chiQ c g q₁ = chiQ c g q₂ := by
  obtain ⟨⟨x₁, x₁'⟩, ⟨y₁, y₁'⟩⟩ := q₁
  obtain ⟨⟨x₂, x₂'⟩, ⟨y₂, y₂'⟩⟩ := q₂
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (unfold chiQ; ring)

/-- Distinct nondegenerate 4-cycles differ on at least one cell of `q₁`. -/
theorem exists_diff_cell {q₁ q₂ : Quad} (h₁ : NonDeg q₁) (h₂ : NonDeg q₂)
    (hne : ¬ SameCycle q₁ q₂) :
    ∃ i j, (i = q₁.1.1 ∨ i = q₁.1.2) ∧ (j = q₁.2.1 ∨ j = q₁.2.2) ∧
      MemQ q₁ i j ∧ ¬ MemQ q₂ i j := by
  obtain ⟨⟨x₁, x₁'⟩, ⟨y₁, y₁'⟩⟩ := q₁
  obtain ⟨⟨x₂, x₂'⟩, ⟨y₂, y₂'⟩⟩ := q₂
  obtain ⟨hx₁, hy₁⟩ := h₁
  obtain ⟨hx₂, hy₂⟩ := h₂
  by_cases hrow : (x₁ = x₂ ∧ x₁' = x₂') ∨ (x₁ = x₂' ∧ x₁' = x₂)
  · have hcol : ¬ ((y₁ = y₂ ∧ y₁' = y₂') ∨ (y₁ = y₂' ∧ y₁' = y₂)) := fun hc => hne ⟨hrow, hc⟩
    by_cases hy1 : y₁ = y₂ ∨ y₁ = y₂'
    · refine ⟨x₁, y₁', Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl⟩, fun hm => ?_⟩
      rcases hm with ⟨_, hy1'⟩
      rcases hy1 with rfl | rfl <;> rcases hy1' with rfl | rfl <;> simp_all
    · refine ⟨x₁, y₁, Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl⟩, fun hm => hy1 hm.2⟩
  · by_cases hx1 : x₁ = x₂ ∨ x₁ = x₂'
    · refine ⟨x₁', y₁, Or.inr rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl⟩, fun hm => ?_⟩
      rcases hm with ⟨hx1', _⟩
      rcases hx1 with rfl | rfl <;> rcases hx1' with rfl | rfl <;> simp_all
    · refine ⟨x₁, y₁, Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl⟩, fun hm => hx1 hm.1⟩

/-- Orthogonality of nondegenerate 4-cycle characters. -/
theorem sum_chiQ_mul_chiQ {r c : Nat} (hrc : r * c = N) {q₁ q₂ : Quad}
    (hq₁ : q₁ ∈ nonDegQ r c) (hq₂ : q₂ ∈ nonDegQ r c) :
    ∑ g : Fin N → Bool, chiQ c g q₁ * chiQ c g q₂ = if SameCycle q₁ q₂ then (2 ^ N : Int) else 0 := by
  split_ifs with hsame
  · have hone : ∀ g : Fin N → Bool, chiQ c g q₁ * chiQ c g q₂ = 1 := fun g => by
      rw [chiQ_eq_of_sameCycle c g hsame, chiQ_mul_self]
    simp only [hone, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [nonDegQ_eq_product, mem_product] at hq₁ hq₂
    simp only [offDiagRange, mem_filter, mem_product, mem_range] at hq₁ hq₂
    obtain ⟨i, j, hi, hj, hm₁, hm₂⟩ := exists_diff_cell ⟨hq₁.1.2, hq₁.2.2⟩ ⟨hq₂.1.2, hq₂.2.2⟩ hsame
    have hir : i < r := by rcases hi with rfl | rfl; exact hq₁.1.1.1; exact hq₁.1.1.2
    have hjc : j < c := by rcases hj with rfl | rfl; exact hq₁.2.1.1; exact hq₁.2.1.2
    have hlt : i * c + j < N := by
      rw [← hrc]
      have h1 : (i + 1) * c ≤ r * c := Nat.mul_le_mul_right c hir
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    let e : Fin N := ⟨i * c + j, hlt⟩
    refine sum_eq_zero_of_flip_neg e _ fun g => ?_
    have hf1 := chiQ_flipAt c g ⟨hq₁.1.2, hq₁.2.2⟩ hq₁.2.1.1 hq₁.2.1.2 hjc e rfl
    have hf2 := chiQ_flipAt c g ⟨hq₂.1.2, hq₂.2.2⟩ hq₂.2.1.1 hq₂.2.1.2 hjc e rfl
    simp only [hm₁, hm₂, ↓reduceIte] at hf1 hf2
    rw [hf1, hf2]
    ring

/-- Every nondegenerate quadruple has exactly `4` equivalent quadruples in `nonDegQ r c`. -/
theorem card_sameCycle {r c : Nat} {q₁ : Quad} (hq₁ : q₁ ∈ nonDegQ r c) :
    ((nonDegQ r c).filter (SameCycle q₁)).card = 4 := by
  obtain ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ := q₁
  rw [nonDegQ_eq_product, mem_product] at hq₁
  simp only [offDiagRange, mem_filter, mem_product, mem_range] at hq₁
  obtain ⟨⟨⟨hx, hx'⟩, hne_x⟩, ⟨⟨hy, hy'⟩, hne_y⟩⟩ := hq₁
  let s : Finset Quad :=
    {((x, x'), (y, y')), ((x, x'), (y', y)), ((x', x), (y, y')), ((x', x), (y', y))}
  have heq : (nonDegQ r c).filter (SameCycle ((x, x'), (y, y'))) = s := by
    ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
    simp only [s, mem_filter, nonDegQ_eq_product, mem_product, offDiagRange, mem_range, SameCycle,
      mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
    · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
              ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      · exact ⟨⟨⟨⟨hx, hx'⟩, hne_x⟩, ⟨⟨hy, hy'⟩, hne_y⟩⟩, ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨⟨⟨⟨hx, hx'⟩, hne_x⟩, ⟨⟨hy', hy⟩, hne_y.symm⟩⟩,
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
      · exact ⟨⟨⟨⟨hx', hx⟩, hne_x.symm⟩, ⟨⟨hy, hy'⟩, hne_y⟩⟩,
          ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨⟨⟨⟨hx', hx⟩, hne_x.symm⟩, ⟨⟨hy', hy⟩, hne_y.symm⟩⟩,
          ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [heq]
  dsimp only [s]
  have h1 : (((x, x'), (y, y')) : Quad) ∉
      ({((x, x'), (y', y)), ((x', x), (y, y')), ((x', x), (y', y))} : Finset Quad) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; intro h
    rcases h with ⟨_, h, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact absurd h (by assumption)
  have h2 : (((x, x'), (y', y)) : Quad) ∉
      ({((x', x), (y, y')), ((x', x), (y', y))} : Finset Quad) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; intro h
    rcases h with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact hne_x h
  have h3 : (((x', x), (y, y')) : Quad) ∉ ({((x', x), (y', y))} : Finset Quad) := by
    simp only [mem_singleton, Prod.mk.injEq]; rintro ⟨_, h, _⟩; exact hne_y h
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3, card_singleton]

/-- **Exact Second Central Moment (Variance) of `box(M_T)`** for arbitrary `r × c = N`
(`1 ≤ r`, `1 ≤ c`):
`∑_g (box(M_g) - r c (r + c - 1))^2 = 2 ^ N * 4 r (r - 1) c (c - 1)`. -/
theorem sum_boxSum_var_exact {r c : Nat} (hr : 1 ≤ r) (hc : 1 ≤ c) (hrc : r * c = N) :
    ∑ g : Fin N → Bool, (boxSum (sg c g) r c - ((r * c * (r + c - 1) : Nat) : Int)) ^ 2 =
      (2 ^ N : Int) * ((4 * r * (r - 1) * c * (c - 1) : Nat) : Int) := by
  have hcent : ∀ g : Fin N → Bool,
      boxSum (sg c g) r c - ((r * c * (r + c - 1) : Nat) : Int) =
        ∑ q ∈ nonDegQ r c, chiQ c g q := fun g => by
    rw [boxSum_eq_deg_add_nonDeg, card_degQ hr hc]; ring
  simp_rw [hcent, sq, sum_mul_sum]
  rw [sum_comm]
  have hinner : ∑ q₁ ∈ nonDegQ r c, ∑ g : Fin N → Bool, ∑ q₂ ∈ nonDegQ r c,
      chiQ c g q₁ * chiQ c g q₂ =
      ∑ q₁ ∈ nonDegQ r c, ∑ q₂ ∈ nonDegQ r c, ∑ g : Fin N → Bool, chiQ c g q₁ * chiQ c g q₂ :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hinner]
  have hterm : ∀ q₁ ∈ nonDegQ r c,
      ∑ q₂ ∈ nonDegQ r c, ∑ g : Fin N → Bool, chiQ c g q₁ * chiQ c g q₂ = 4 * (2 ^ N : Int) := by
    intro q₁ hq₁
    calc _ = ∑ q₂ ∈ nonDegQ r c, (if SameCycle q₁ q₂ then (2 ^ N : Int) else 0) :=
          sum_congr rfl fun q₂ hq₂ => sum_chiQ_mul_chiQ hrc hq₁ hq₂
      _ = ∑ _q₂ ∈ (nonDegQ r c).filter (SameCycle q₁), (2 ^ N : Int) := by
          rw [sum_filter]
      _ = 4 * (2 ^ N : Int) := by
          rw [sum_const, card_sameCycle hq₁, nsmul_eq_mul]; rfl
  rw [sum_congr rfl hterm, sum_const, card_nonDegQ, nsmul_eq_mul]
  push_cast
  ring

/-! ## Section 4: Chebyshev Failure Bound (`≤ 0.124`) and Uniform `LargeDensity` -/

/-- Set of `m`-variable Boolean truth tables (as vectors `Fin (2^m) → Bool`) rejected by `P_box`. -/
def failSet (m : Nat) : Finset (Fin (2 ^ m) → Bool) :=
  univ.filter (fun g => boxDecide (tbl g) = false)

/-- Cast of `boxNorm (tbl g)` equals `boxSum (sg (numCols m) g) (numRows m) (numCols m)`. -/
theorem boxNorm_tbl_cast (m : Nat) (g : Fin (2 ^ m) → Bool) :
    (boxNorm (tbl g) : Int) = boxSum (sg (numCols m) g) (numRows m) (numCols m) := by
  have hlen : (tbl g).length = 2 ^ m := tbl_length g
  rw [boxNorm, tableExp_of_length hlen, boxNatRC_cast]
  rfl

/-- At `m = 0` (`1 × 1`), every table has `boxNorm = 1`, so no table fails `P_box`. -/
theorem failSet_zero : failSet 0 = ∅ := by
  ext g
  simp only [failSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  have hbox : (boxNorm (tbl g) : Int) = 1 := by
    rw [boxNorm_tbl_cast 0 g]
    have h1 : boxSum (sg (numCols 0) g) (numRows 0) (numCols 0) =
        sg 1 g 0 0 * sg 1 g 0 0 * sg 1 g 0 0 * sg 1 g 0 0 := by
      simp [boxSum, numRows, numCols, rowExp, colExp]
    rw [h1]
    have hs := sg_mul_self 1 g 0 0
    calc sg 1 g 0 0 * sg 1 g 0 0 * sg 1 g 0 0 * sg 1 g 0 0
        = (sg 1 g 0 0 * sg 1 g 0 0) * (sg 1 g 0 0 * sg 1 g 0 0) := by ring
      _ = 1 := by rw [hs]; rfl
  have hbn : boxNorm (tbl g) = 1 := by exact_mod_cast hbox
  simp [boxDecide, hbn, tbl_length]

/-- At `m = 1` (`1 × 2`), every table has `boxNorm = 4`, so no table fails `P_box`. -/
theorem failSet_one : failSet 1 = ∅ := by
  ext g
  simp only [failSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  have hbox : (boxNorm (tbl g) : Int) = 4 := by
    rw [boxNorm_tbl_cast 1 g, boxSum_eq_sum_rowCorr_sq]
    have hr : numRows 1 = 1 := rfl
    have hc : numCols 1 = 2 := rfl
    rw [hr, hc]
    simp only [range_one, sum_singleton, rowCorrF, sum_range_succ]
    rw [sg_mul_self, sg_mul_self]
    norm_num
  have hbn : boxNorm (tbl g) = 4 := by exact_mod_cast hbox
  simp [boxDecide, hbn, tbl_length]

private theorem chebyshev_scaled {m : Nat} (S K : Int) (hK : 0 ≤ K)
    (hgap : ∀ g ∈ failSet m,
      K ≤ S * (boxSum (sg (numCols m) g) (numRows m) (numCols m) -
        ((numRows m * numCols m * (numRows m + numCols m - 1) : Nat) : Int))) :
    ((failSet m).card : Int) * K ^ 2 ≤
      S ^ 2 * (2 ^ (2 ^ m) : Int) *
        ((4 * numRows m * (numRows m - 1) * numCols m * (numCols m - 1) : Nat) : Int) := by
  let r := numRows m
  let c := numCols m
  let μ : Int := ((r * c * (r + c - 1) : Nat) : Int)
  have hr : 1 ≤ r := Nat.one_le_two_pow
  have hc : 1 ≤ c := Nat.one_le_two_pow
  have hrc : r * c = 2 ^ m := numRows_mul_numCols m
  have hvar := sum_boxSum_var_exact (N := 2 ^ m) hr hc hrc
  calc ((failSet m).card : Int) * K ^ 2
      = ∑ _g ∈ failSet m, K ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ g ∈ failSet m, (S * (boxSum (sg c g) r c - μ)) ^ 2 :=
        sum_le_sum fun g hg => pow_le_pow_left₀ hK (hgap g hg) 2
    _ = S ^ 2 * ∑ g ∈ failSet m, (boxSum (sg c g) r c - μ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ S ^ 2 * ∑ g : Fin (2 ^ m) → Bool, (boxSum (sg c g) r c - μ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    _ = S ^ 2 * ((2 ^ (2 ^ m) : Int) * ((4 * r * (r - 1) * c * (c - 1) : Nat) : Int)) := by
        rw [hvar]
    _ = _ := by ring

private theorem poly4_nonneg (a b c d e : Nat) (x : Nat) :
    (0 : Int) ≤ (a : Int) * (x : Int) ^ 4 + (b : Int) * (x : Int) ^ 3 +
      (c : Int) * (x : Int) ^ 2 + (d : Int) * (x : Int) + (e : Int) := by
  have h : (a : Int) * (x : Int) ^ 4 + (b : Int) * (x : Int) ^ 3 +
      (c : Int) * (x : Int) ^ 2 + (d : Int) * (x : Int) + (e : Int) =
      ((a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e : Nat) : Int) := by push_cast; rfl
  rw [h]
  exact Int.natCast_nonneg _

private theorem even_chebyshev_poly (r : Nat) (hr : 2 ≤ r) :
    (1000 : Int) * ((4 * r * (r - 1) * r * (r - 1) : Nat) : Int) ≤
      124 * (((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hsub : t + 2 - 1 = t + 1 := by omega
  rw [hsub]
  push_cast
  cases t with
  | zero => norm_num
  | succ s =>
    push_cast
    have hd : 124 * (((s : Int) + 1 + 2) ^ 3 + ((s : Int) + 1 + 2) ^ 2) ^ 2 -
        1000 * (4 * ((s : Int) + 1 + 2) * ((s : Int) + 1 + 1) *
          ((s : Int) + 1 + 2) * ((s : Int) + 1 + 1)) =
        ((s : Int) + 3) ^ 2 * (124 * (s : Int) ^ 4 + 1736 * (s : Int) ^ 3 +
          5052 * (s : Int) ^ 2 + 4832 * (s : Int) + 1856) := by ring
    have hnn : (0 : Int) ≤ ((s : Int) + 3) ^ 2 * (124 * (s : Int) ^ 4 + 1736 * (s : Int) ^ 3 +
        5052 * (s : Int) ^ 2 + 4832 * (s : Int) + 1856) :=
      mul_nonneg (sq_nonneg _) (by simpa using poly4_nonneg 124 1736 5052 4832 1856 s)
    linarith

private theorem odd_chebyshev_poly (r : Nat) (hr : 2 ≤ r) :
    (1000 : Int) * 100 ^ 2 * ((4 * r * (r - 1) * (2 * r) * (2 * r - 1) : Nat) : Int) ≤
      124 * ((248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hsub1 : t + 2 - 1 = t + 1 := by omega
  have hsub2 : 2 * (t + 2) - 1 = 2 * t + 3 := by omega
  rw [hsub1, hsub2]
  push_cast
  have hd : 124 * (248 * ((t : Int) + 2) ^ 3 + 200 * ((t : Int) + 2) ^ 2) ^ 2 -
      1000 * 100 ^ 2 * (4 * ((t : Int) + 2) * ((t : Int) + 1) *
        (2 * ((t : Int) + 2)) * (2 * (t : Int) + 3)) =
      ((t : Int) + 2) ^ 2 * (7626496 * (t : Int) ^ 4 + 73312768 * (t : Int) ^ 3 +
        101800704 * (t : Int) ^ 2 + 11497472 * (t : Int) + 270336) := by ring
  have hnn : (0 : Int) ≤ ((t : Int) + 2) ^ 2 * (7626496 * (t : Int) ^ 4 +
      73312768 * (t : Int) ^ 3 + 101800704 * (t : Int) ^ 2 +
      11497472 * (t : Int) + 270336) :=
    mul_nonneg (sq_nonneg _) (by simpa using poly4_nonneg 7626496 73312768 101800704 11497472 270336 t)
  linarith

/-- **Uniform Chebyshev Failure-Rate Bound (`≤ 0.124` for every `m : Nat`):**
At every input length `m`, strictly at most `124 / 1000` of all `2 ^ (2 ^ m)` Boolean truth
tables fail `P_box` (worst case `m = 3`: Chebyshev ratio `96 / 784 ≈ 0.12245 < 0.124`). -/
theorem failSet_card_bound (m : Nat) :
    1000 * (failSet m).card ≤ 124 * 2 ^ (2 ^ m) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [failSet_zero]; simp
  by_cases hm1 : m = 1
  · subst hm1; rw [failSet_one]; simp
  have hm2 : 2 ≤ m := by omega
  have hr2 : 2 ≤ numRows m := by
    unfold numRows rowExp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  set r := numRows m with hrdef
  set c := numCols m with hcdef
  have hrc : r * c = 2 ^ m := numRows_mul_numCols m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hceq : c = r := by
      rw [hcdef, hrdef, numCols, numRows, colExp, rowExp]
      congr 1; omega
    have hKpos : (0 : Int) < ((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2 := by positivity
    have hgap : ∀ g ∈ failSet (2 * k),
        ((r : Int) ^ 3 + (r : Int) ^ 2) ≤
          1 * (boxSum (sg c g) r c - ((r * c * (r + c - 1) : Nat) : Int)) := by
      intro g hg
      simp only [failSet, mem_filter, mem_univ, true_and, boxDecide, decide_eq_false_iff_not,
        not_le, tbl_length] at hg
      have h3r : 3 * r ^ 3 < boxNorm (tbl g) := Nat.lt_of_not_ge fun hle => by
        have hsq : boxNorm (tbl g) * boxNorm (tbl g) ≤ (3 * r ^ 3) * (3 * r ^ 3) :=
          Nat.mul_le_mul hle hle
        have hrhs : (3 * r ^ 3) * (3 * r ^ 3) = 9 * (2 ^ (2 * k)) ^ 3 := by
          rw [← hrc, hceq]; ring
        omega
      have hcast : ((3 * r ^ 3 : Nat) : Int) ≤ boxSum (sg c g) r c := by
        rw [← boxNorm_tbl_cast (2 * k) g]; exact_mod_cast Nat.le_of_lt h3r
      have hμ : ((r * c * (r + c - 1) : Nat) : Int) = 2 * (r : Int) ^ 3 - (r : Int) ^ 2 := by
        rw [hceq]
        have hsub : r + r - 1 + 1 = 2 * r := by omega
        have hn : r * r * (r + r - 1) + r * r = 2 * (r * r * r) := by
          calc r * r * (r + r - 1) + r * r = r * r * (r + r - 1 + 1) := by ring
            _ = r * r * (2 * r) := by rw [hsub]
            _ = 2 * (r * r * r) := by ring
        have hcast' := congrArg (Nat.cast (R := Int)) hn
        push_cast at hcast' ⊢
        linarith
      rw [one_mul, hμ]
      push_cast at hcast
      linarith
    have hch := chebyshev_scaled (m := 2 * k) 1 ((r : Int) ^ 3 + (r : Int) ^ 2)
      (by positivity) hgap
    have hpoly := even_chebyshev_poly r hr2
    rw [← hrdef, ← hcdef, hceq] at hch
    have hcomb : (1000 : Int) * ((failSet (2 * k)).card : Int) *
        ((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2 ≤
        124 * (2 ^ (2 ^ (2 * k)) : Int) * ((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2 := by
      calc (1000 : Int) * ((failSet (2 * k)).card : Int) * ((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2
          = 1000 * (((failSet (2 * k)).card : Int) * ((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2) := by
            ring
        _ ≤ 1000 * (1 ^ 2 * (2 ^ (2 ^ (2 * k)) : Int) *
            ((4 * r * (r - 1) * r * (r - 1) : Nat) : Int)) :=
            mul_le_mul_of_nonneg_left hch (by norm_num)
        _ = (2 ^ (2 ^ (2 * k)) : Int) *
            (1000 * ((4 * r * (r - 1) * r * (r - 1) : Nat) : Int)) := by ring
        _ ≤ (2 ^ (2 ^ (2 * k)) : Int) * (124 * ((r : Int) ^ 3 + (r : Int) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = _ := by ring
    have hcancel := le_of_mul_le_mul_right hcomb hKpos
    exact_mod_cast hcancel
  · have hceq : c = 2 * r := by
      rw [hcdef, hrdef, numCols, numRows, colExp, rowExp]
      have he : 2 * k + 1 - (2 * k + 1) / 2 = (2 * k + 1) / 2 + 1 := by omega
      rw [he, Nat.pow_succ, Nat.mul_comm]
    have hKpos : (0 : Int) < (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2 := by positivity
    have hgap : ∀ g ∈ failSet (2 * k + 1),
        (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ≤
          100 * (boxSum (sg c g) r c - ((r * c * (r + c - 1) : Nat) : Int)) := by
      intro g hg
      simp only [failSet, mem_filter, mem_univ, true_and, boxDecide, decide_eq_false_iff_not,
        not_le, tbl_length] at hg
      have h848 : 848 * r ^ 3 < 100 * boxNorm (tbl g) := Nat.lt_of_not_ge fun hle => by
        have hsq : (100 * boxNorm (tbl g)) * (100 * boxNorm (tbl g)) ≤
            (848 * r ^ 3) * (848 * r ^ 3) := Nat.mul_le_mul hle hle
        have hlhs : 10000 * (9 * (2 ^ (2 * k + 1)) ^ 3) = 720000 * r ^ 6 := by
          rw [← hrc, hceq]; ring
        have hrhs : (848 * r ^ 3) * (848 * r ^ 3) = 719104 * r ^ 6 := by ring
        have hlt : 10000 * (9 * (2 ^ (2 * k + 1)) ^ 3) <
            (100 * boxNorm (tbl g)) * (100 * boxNorm (tbl g)) := by
          have : (100 * boxNorm (tbl g)) * (100 * boxNorm (tbl g)) =
              10000 * (boxNorm (tbl g) * boxNorm (tbl g)) := by ring
          rw [this]
          exact Nat.mul_lt_mul_of_pos_left hg (by omega)
        rw [hlhs] at hlt
        rw [hrhs] at hsq
        have : 720000 * r ^ 6 < 719104 * r ^ 6 := lt_of_lt_of_le hlt hsq
        omega
      have hcast : ((848 * r ^ 3 : Nat) : Int) ≤ 100 * boxSum (sg c g) r c := by
        rw [← boxNorm_tbl_cast (2 * k + 1) g]; exact_mod_cast Nat.le_of_lt h848
      have hμ : ((r * c * (r + c - 1) : Nat) : Int) = 6 * (r : Int) ^ 3 - 2 * (r : Int) ^ 2 := by
        rw [hceq]
        have hsub : r + 2 * r - 1 + 1 = 3 * r := by omega
        have hn : r * (2 * r) * (r + 2 * r - 1) + 2 * (r * r) = 6 * (r * r * r) := by
          calc r * (2 * r) * (r + 2 * r - 1) + 2 * (r * r)
              = 2 * (r * r) * (r + 2 * r - 1 + 1) := by ring
            _ = 2 * (r * r) * (3 * r) := by rw [hsub]
            _ = 6 * (r * r * r) := by ring
        have hcast' := congrArg (Nat.cast (R := Int)) hn
        push_cast at hcast' ⊢
        linarith
      rw [hμ]
      push_cast at hcast
      linarith
    have hch := chebyshev_scaled (m := 2 * k + 1) 100 (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2)
      (by positivity) hgap
    have hpoly := odd_chebyshev_poly r hr2
    rw [← hrdef, ← hcdef, hceq] at hch
    have hcomb : (1000 : Int) * ((failSet (2 * k + 1)).card : Int) *
        (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2 ≤
        124 * (2 ^ (2 ^ (2 * k + 1)) : Int) * (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2 := by
      calc (1000 : Int) * ((failSet (2 * k + 1)).card : Int) *
            (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2
          = 1000 * (((failSet (2 * k + 1)).card : Int) *
            (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2) := by ring
        _ ≤ 1000 * (100 ^ 2 * (2 ^ (2 ^ (2 * k + 1)) : Int) *
            ((4 * r * (r - 1) * (2 * r) * (2 * r - 1) : Nat) : Int)) :=
            mul_le_mul_of_nonneg_left hch (by norm_num)
        _ = (2 ^ (2 ^ (2 * k + 1)) : Int) *
            (1000 * 100 ^ 2 * ((4 * r * (r - 1) * (2 * r) * (2 * r - 1) : Nat) : Int)) := by ring
        _ ≤ (2 ^ (2 ^ (2 * k + 1)) : Int) *
            (124 * (248 * (r : Int) ^ 3 + 200 * (r : Int) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = _ := by ring
    have hcancel := le_of_mul_le_mul_right hcomb hKpos
    exact_mod_cast hcancel

/-! ## Section 5: Bijection to `allTruthTables` and `LargeDensity boxProp (fun _ => 2)` -/

open PNP.NaturalProofsBarrier

/-- `tbl` is injective on `Fin N → Bool`. -/
theorem tbl_injective {N : Nat} : Function.Injective (tbl (N := N)) := by
  intro g₁ g₂ h
  funext i
  have := congrArg (fun l => l.getD i.val false) h
  simpa only [tbl_getD, i.isLt, ↓reduceDIte] using this

/-- `uniformHits boxProp m` equals the number of `g : Fin (2^m) → Bool` passing `boxDecide`. -/
theorem uniformHits_boxProp_eq_passCard (m : Nat) :
    uniformHits boxProp m = (univ.filter (fun g : Fin (2 ^ m) → Bool => boxDecide (tbl g) = true)).card := by
  unfold uniformHits
  rw [← List.toFinset_card_of_nodup ((allTruthTables_nodup m).filter _)]
  symm
  refine Finset.card_bij (fun g _ => tbl g) ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    simp only [List.mem_toFinset, List.mem_filter, mem_allTruthTables_iff, tbl_length]
    exact ⟨trivial, hg⟩
  · intro g₁ _ g₂ _ h
    exact tbl_injective h
  · intro T hT
    simp only [List.mem_toFinset, List.mem_filter, mem_allTruthTables_iff] at hT
    obtain ⟨hlen, hpass⟩ := hT
    let g : Fin (2 ^ m) → Bool := fun i => T[i.val]'(by omega)
    have htbl : tbl g = T := by
      refine List.ext_getElem (by rw [tbl_length, hlen]) fun i hi _ => ?_
      simp [tbl, g]
    refine ⟨g, ?_, htbl⟩
    simp only [mem_filter, mem_univ, true_and, htbl]
    exact hpass

/-- Passing count plus failing count equals `2 ^ (2 ^ m)`. -/
theorem uniformHits_add_failSet_card (m : Nat) :
    uniformHits boxProp m + (failSet m).card = 2 ^ (2 ^ m) := by
  rw [uniformHits_boxProp_eq_passCard, failSet]
  have hdisj : Disjoint
      (univ.filter (fun g : Fin (2 ^ m) → Bool => boxDecide (tbl g) = true))
      (univ.filter (fun g : Fin (2 ^ m) → Bool => boxDecide (tbl g) = false)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
  have hunion :
      (univ.filter (fun g : Fin (2 ^ m) → Bool => boxDecide (tbl g) = true)) ∪
      (univ.filter (fun g : Fin (2 ^ m) → Bool => boxDecide (tbl g) = false)) = univ := by
    ext g
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases boxDecide (tbl g) <;> simp
  rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- **Sharp Density Lower Bound (`≥ 87.6%`):** At every slice `m`, at least `876 / 1000` of all
`2 ^ (2 ^ m)` Boolean truth tables satisfy `P_box`. -/
theorem boxProp_density_876 (m : Nat) :
    876 * 2 ^ (2 ^ m) ≤ 1000 * uniformHits boxProp m := by
  have h1 := failSet_card_bound m
  have h2 := uniformHits_add_failSet_card m
  omega

/-- **`LargeDensity boxProp (fun _ => 2)`** (unconditional across all `m : Nat`). -/
theorem boxProp_largeDensity : LargeDensity boxProp (fun _ => 2) := by
  intro m
  have h := boxProp_density_876 m
  dsimp only
  omega

/-! ## Section 6: Exact Enumeration Witnesses (`m = 2, 3, 4`) and Odd-Slice `m = 5` Check -/

/-- Odd-slice `m = 5` (`r = 4, c = 8`) exact mean witness `r * c * (r + c - 1) = 352`. -/
theorem mean_witness_m5 : numRows 5 * numCols 5 * (numRows 5 + numCols 5 - 1) = 352 := by
  decide

/-- Fast bitmask row correlation of two `c`-bit rows extracted from an `N`-bit mask `k`. -/
def maskRowCorr (k c x x' : Nat) : Int :=
  (List.range c).foldl
    (fun acc y => acc + if k.testBit (x * c + y) == k.testBit (x' * c + y) then 1 else -1) 0

/-- Fast bitmask four-cycle sum `box(M_k)` for a table encoded by bitmask `k`. -/
def maskBox (k r c : Nat) : Nat :=
  (List.range r).foldl (fun acc x =>
    acc + (List.range r).foldl (fun acc' x' =>
      acc' + (maskRowCorr k c x x').natAbs * (maskRowCorr k c x x').natAbs) 0) 0

/-- Choice-free `decide` exact enumeration at `m = 2` (`16` tables):
`0` failures, exact sum `192 = 16 · 12`, and exact variance sum `256 = 16 · 16`. -/
theorem exact_enum_m2 :
    ((List.range 16).filter (fun k => decide (9 * 4 ^ 3 < maskBox k 2 2 ^ 2))).length = 0 ∧
    (List.range 16).foldl (fun acc k => acc + maskBox k 2 2) 0 = 192 ∧
    (List.range 16).foldl
      (fun acc k => acc + ((maskBox k 2 2 : Int) - 12) ^ 2) (0 : Int) = 256 := by
  decide +kernel

/-- Choice-free `decide` exact enumeration at `m = 3` (`256` tables):
`0` failures, exact sum `10240 = 256 · 40`, and exact variance sum `24576 = 256 · 96`. -/
theorem exact_enum_m3 :
    ((List.range 256).filter (fun k => decide (9 * 8 ^ 3 < maskBox k 2 4 ^ 2))).length = 0 ∧
    (List.range 256).foldl (fun acc k => acc + maskBox k 2 4) 0 = 10240 ∧
    (List.range 256).foldl
      (fun acc k => acc + ((maskBox k 2 4 : Int) - 40) ^ 2) (0 : Int) = 24576 := by
  decide +kernel

/-- Extract row `i : Fin 4` of a `4 × 4` Boolean table `g : Fin 16 → Bool`. -/
def row4 (g : Fin 16 → Bool) (i : Fin 4) : Fin 4 → Bool :=
  fun j => g ⟨i.val * 4 + j.val, by omega⟩

/-- Signed inner product of two 4-bit rows. -/
def corr4 (u v : Fin 4 → Bool) : Int :=
  ∑ j : Fin 4, sgnB (u j) * sgnB (v j)

/-- Two 4-bit rows are proportional in `{±1}^4` (equal or bitwise complementary). -/
def RowProp4 (u v : Fin 4 → Bool) : Prop := u = v ∨ u = fun j => !v j

instance (u v : Fin 4 → Bool) : Decidable (RowProp4 u v) := instDecidableOr

private theorem rowProp4_symm {u v : Fin 4 → Bool} (h : RowProp4 u v) : RowProp4 v u := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (funext fun j => by simp)

private theorem rowProp4_trans {u v w : Fin 4 → Bool} (h1 : RowProp4 u v) (h2 : RowProp4 v w) :
    RowProp4 u w := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (funext fun j => by simp)

private theorem sum_fin4 (f : Fin 4 → Int) : ∑ j : Fin 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have h := Fin.sum_univ_eq_sum_range (fun n => if h : n < 4 then f ⟨n, h⟩ else 0) 4
  have h1 : ∑ j : Fin 4, f j = ∑ j : Fin 4, if h : j.val < 4 then f ⟨j.val, h⟩ else 0 :=
    sum_congr rfl fun j _ => by simp [j.isLt]
  rw [h1, h]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceLT, ↓reduceDIte]
  rfl

/-- Exhaustive dichotomy on `4`-bit rows: `corr4 u v ^ 2 = 16` if `RowProp4 u v`,
and otherwise `corr4 u v ^ 2 ≤ 4`. -/
theorem corr4_sq_dichotomy (u v : Fin 4 → Bool) :
    (RowProp4 u v → corr4 u v ^ 2 = 16) ∧
    (¬ RowProp4 u v → corr4 u v ^ 2 ≤ 4) := by
  have hterm : ∀ j : Fin 4, sgnB (u j) * sgnB (v j) = if u j = v j then 1 else -1 := fun j => by
    cases u j <;> cases v j <;> rfl
  have hsum : corr4 u v = (if u 0 = v 0 then 1 else -1) + (if u 1 = v 1 then 1 else -1) +
      (if u 2 = v 2 then 1 else -1) + (if u 3 = v 3 then 1 else -1) := by
    unfold corr4
    rw [sum_fin4, hterm 0, hterm 1, hterm 2, hterm 3]
  have hrow_iff : RowProp4 u v ↔
      (u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3) ∨
      (u 0 ≠ v 0 ∧ u 1 ≠ v 1 ∧ u 2 ≠ v 2 ∧ u 3 ≠ v 3) := by
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
      · left; funext ⟨j, hj⟩
        match j with
        | 0 => exact h0
        | 1 => exact h1
        | 2 => exact h2
        | 3 => exact h3
        | _ + 4 => omega
      · right; funext ⟨j, hj⟩
        have hneg : ∀ a b : Bool, a ≠ b → a = !b := by decide
        match j with
        | 0 => exact hneg _ _ h0
        | 1 => exact hneg _ _ h1
        | 2 => exact hneg _ _ h2
        | 3 => exact hneg _ _ h3
        | _ + 4 => omega
  rw [hsum, hrow_iff]
  by_cases h0 : u 0 = v 0 <;> by_cases h1 : u 1 = v 1 <;>
    by_cases h2 : u 2 = v 2 <;> by_cases h3 : u 3 = v 3 <;>
    simp only [h0, h1, h2, h3, ↓reduceIte] <;>
    exact ⟨fun _ => by norm_num <;> tauto, fun _ => by norm_num <;> tauto⟩

private theorem rowCorrF_eq_corr4 (g : Fin 16 → Bool) (i i' : Fin 4) :
    rowCorrF (sg 4 g) 4 i.val i'.val = corr4 (row4 g i) (row4 g i') := by
  unfold rowCorrF corr4 sg signMatrix entry row4
  rw [← Fin.sum_univ_eq_sum_range (fun y => sgnB ((tbl g).getD (i.val * 4 + y) false) *
    sgnB ((tbl g).getD (i'.val * 4 + y) false)) 4]
  refine sum_congr rfl fun j _ => ?_
  have hi : i.val * 4 + j.val < 16 := by omega
  have hi' : i'.val * 4 + j.val < 16 := by omega
  simp only [tbl_getD, hi, hi', ↓reduceDIte]

private theorem corr4_self (u : Fin 4 → Bool) : corr4 u u ^ 2 = 16 :=
  (corr4_sq_dichotomy u u).1 (Or.inl rfl)

private theorem corr4_comm (u v : Fin 4 → Bool) : corr4 u v = corr4 v u := by
  unfold corr4; refine sum_congr rfl fun j _ => by ring

private theorem boxSum_4x4_eq (g : Fin 16 → Bool) :
    boxSum (sg 4 g) 4 4 =
      64 + 2 * (corr4 (row4 g 0) (row4 g 1) ^ 2 + corr4 (row4 g 0) (row4 g 2) ^ 2 +
        corr4 (row4 g 0) (row4 g 3) ^ 2 + corr4 (row4 g 1) (row4 g 2) ^ 2 +
        corr4 (row4 g 1) (row4 g 3) ^ 2 + corr4 (row4 g 2) (row4 g 3) ^ 2) := by
  rw [boxSum_eq_sum_rowCorr_sq]
  rw [← Fin.sum_univ_eq_sum_range _ 4]
  have hrow : ∀ i : Fin 4, ∑ x' ∈ range 4, rowCorrF (sg 4 g) 4 i.val x' ^ 2 =
      ∑ j : Fin 4, corr4 (row4 g i) (row4 g j) ^ 2 := fun i => by
    rw [← Fin.sum_univ_eq_sum_range _ 4]
    exact sum_congr rfl fun j _ => by rw [rowCorrF_eq_corr4]
  simp_rw [hrow, sum_fin4, corr4_self]
  rw [corr4_comm (row4 g 1) (row4 g 0), corr4_comm (row4 g 2) (row4 g 0),
    corr4_comm (row4 g 3) (row4 g 0), corr4_comm (row4 g 2) (row4 g 1),
    corr4_comm (row4 g 3) (row4 g 1), corr4_comm (row4 g 3) (row4 g 2)]
  ring

private theorem corr4_sq_le_16 (u v : Fin 4 → Bool) : corr4 u v ^ 2 ≤ 16 := by
  by_cases h : RowProp4 u v
  · rw [(corr4_sq_dichotomy u v).1 h]
  · linarith [(corr4_sq_dichotomy u v).2 h]

/-- **Exact `m = 4` Failure Characterization:** A `4 × 4` truth table fails `boxProp`
iff all four rows are mutually equal or bitwise complementary (rank 1 over `{±1}`). -/
theorem mem_failSet_four_iff (g : Fin 16 → Bool) :
    g ∈ failSet 4 ↔
      RowProp4 (row4 g 0) (row4 g 1) ∧
      RowProp4 (row4 g 0) (row4 g 2) ∧
      RowProp4 (row4 g 0) (row4 g 3) := by
  simp only [failSet, mem_filter, mem_univ, true_and, boxDecide, decide_eq_false_iff_not,
    not_le, tbl_length]
  have hgt : 9 * (2 ^ 4) ^ 3 < boxNorm (tbl g) * boxNorm (tbl g) ↔ 192 < boxSum (sg 4 g) 4 4 := by
    have hbn := boxNorm_tbl_cast 4 g
    have h4 : numRows 4 = 4 ∧ numCols 4 = 4 := ⟨rfl, rfl⟩
    rw [h4.1, h4.2] at hbn
    rw [← hbn]
    constructor
    · intro h
      have h192 : 192 < boxNorm (tbl g) := Nat.lt_of_not_ge fun hle => by
        have := Nat.mul_le_mul hle hle; omega
      exact_mod_cast h192
    · intro h
      have h192 : 192 < boxNorm (tbl g) := by exact_mod_cast h
      have : 193 * 193 ≤ boxNorm (tbl g) * boxNorm (tbl g) := Nat.mul_le_mul h192 h192
      omega
  rw [hgt, boxSum_4x4_eq]
  set r0 := row4 g 0; set r1 := row4 g 1; set r2 := row4 g 2; set r3 := row4 g 3
  constructor
  · intro hbox
    have hb01 := corr4_sq_le_16 r0 r1; have hb02 := corr4_sq_le_16 r0 r2
    have hb03 := corr4_sq_le_16 r0 r3; have hb12 := corr4_sq_le_16 r1 r2
    have hb13 := corr4_sq_le_16 r1 r3; have hb23 := corr4_sq_le_16 r2 r3
    by_contra hall
    by_cases h1 : RowProp4 r0 r1 <;> by_cases h2 : RowProp4 r0 r2 <;> by_cases h3 : RowProp4 r0 r3
    · exact hall ⟨h1, h2, h3⟩
    · have hc03 := (corr4_sq_dichotomy r0 r3).2 h3
      have hc13 := (corr4_sq_dichotomy r1 r3).2 fun h => h3 (rowProp4_trans h1 h)
      have hc23 := (corr4_sq_dichotomy r2 r3).2 fun h => h3 (rowProp4_trans h2 h)
      linarith
    · have hc02 := (corr4_sq_dichotomy r0 r2).2 h2
      have hc12 := (corr4_sq_dichotomy r1 r2).2 fun h => h2 (rowProp4_trans h1 h)
      have hc23 := (corr4_sq_dichotomy r2 r3).2 fun h => h2 (rowProp4_trans h3 (rowProp4_symm h))
      linarith
    · have hc02 := (corr4_sq_dichotomy r0 r2).2 h2
      have hc03 := (corr4_sq_dichotomy r0 r3).2 h3
      have hc12 := (corr4_sq_dichotomy r1 r2).2 fun h => h2 (rowProp4_trans h1 h)
      have hc13 := (corr4_sq_dichotomy r1 r3).2 fun h => h3 (rowProp4_trans h1 h)
      linarith
    · have hc01 := (corr4_sq_dichotomy r0 r1).2 h1
      have hc12 := (corr4_sq_dichotomy r1 r2).2 fun h => h1 (rowProp4_trans h2 (rowProp4_symm h))
      have hc13 := (corr4_sq_dichotomy r1 r3).2 fun h => h1 (rowProp4_trans h3 (rowProp4_symm h))
      linarith
    · have hc01 := (corr4_sq_dichotomy r0 r1).2 h1
      have hc03 := (corr4_sq_dichotomy r0 r3).2 h3
      have hc12 := (corr4_sq_dichotomy r1 r2).2 fun h => h1 (rowProp4_trans h2 (rowProp4_symm h))
      have hc23 := (corr4_sq_dichotomy r2 r3).2 fun h => h3 (rowProp4_trans h2 h)
      linarith
    · have hc01 := (corr4_sq_dichotomy r0 r1).2 h1
      have hc02 := (corr4_sq_dichotomy r0 r2).2 h2
      have hc13 := (corr4_sq_dichotomy r1 r3).2 fun h => h1 (rowProp4_trans h3 (rowProp4_symm h))
      have hc23 := (corr4_sq_dichotomy r2 r3).2 fun h => h2 (rowProp4_trans h3 (rowProp4_symm h))
      linarith
    · have hc01 := (corr4_sq_dichotomy r0 r1).2 h1
      have hc02 := (corr4_sq_dichotomy r0 r2).2 h2
      have hc03 := (corr4_sq_dichotomy r0 r3).2 h3
      linarith
  · rintro ⟨h1, h2, h3⟩
    rw [(corr4_sq_dichotomy r0 r1).1 h1, (corr4_sq_dichotomy r0 r2).1 h2,
      (corr4_sq_dichotomy r0 r3).1 h3,
      (corr4_sq_dichotomy r1 r2).1 (rowProp4_trans (rowProp4_symm h1) h2),
      (corr4_sq_dichotomy r1 r3).1 (rowProp4_trans (rowProp4_symm h1) h3),
      (corr4_sq_dichotomy r2 r3).1 (rowProp4_trans (rowProp4_symm h2) h3)]
    norm_num

/-- Build a rank-1 `4 × 4` truth table from its first row `u` and three row-negation bits. -/
def mkRank1Table4 (p : (Fin 4 → Bool) × Bool × Bool × Bool) : Fin 16 → Bool :=
  fun idx =>
    let r := idx.val / 4
    let j : Fin 4 := ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩
    let flip := match r with
      | 0 => false
      | 1 => p.2.1
      | 2 => p.2.2.1
      | _ => p.2.2.2
    xor flip (p.1 j)

/-- **Exact `m = 4` Failure Count (`128 / 65,536`):** Exactly `128` of the `65,536` four-variable
Boolean truth tables fail `boxProp`. -/
theorem failSet_four_card : (failSet 4).card = 128 := by
  have hbij : (failSet 4).card =
      (univ : Finset ((Fin 4 → Bool) × Bool × Bool × Bool)).card := by
    symm
    refine Finset.card_bij (fun p _ => mkRank1Table4 p) ?_ ?_ ?_
    · intro ⟨u, b1, b2, b3⟩ _
      rw [mem_failSet_four_iff]
      have hr0 : row4 (mkRank1Table4 (u, b1, b2, b3)) 0 = u := by
        funext j; simp [row4, mkRank1Table4, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
      have hr1 : row4 (mkRank1Table4 (u, b1, b2, b3)) 1 = fun j => xor b1 (u j) := by
        funext j; simp [row4, mkRank1Table4,
          show (4 + j.val) / 4 = 1 by omega, show (4 + j.val) % 4 = j.val by omega]
      have hr2 : row4 (mkRank1Table4 (u, b1, b2, b3)) 2 = fun j => xor b2 (u j) := by
        funext j; simp [row4, mkRank1Table4,
          show (8 + j.val) / 4 = 2 by omega, show (8 + j.val) % 4 = j.val by omega]
      have hr3 : row4 (mkRank1Table4 (u, b1, b2, b3)) 3 = fun j => xor b3 (u j) := by
        funext j; simp [row4, mkRank1Table4,
          show (12 + j.val) / 4 = 3 by omega, show (12 + j.val) % 4 = j.val by omega]
      rw [hr0, hr1, hr2, hr3]
      refine ⟨?_, ?_, ?_⟩
      · cases b1 <;> [exact Or.inl (funext fun j => by simp); exact Or.inr (funext fun j => by simp)]
      · cases b2 <;> [exact Or.inl (funext fun j => by simp); exact Or.inr (funext fun j => by simp)]
      · cases b3 <;> [exact Or.inl (funext fun j => by simp); exact Or.inr (funext fun j => by simp)]
    · intro ⟨u₁, a1, a2, a3⟩ _ ⟨u₂, b1, b2, b3⟩ _ h
      have hu : u₁ = u₂ := funext fun j => by
        have := congrFun h ⟨j.val, by omega⟩
        simpa [mkRank1Table4, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt] using this
      subst hu
      have h1 : a1 = b1 := by
        have := congrFun h ⟨4, by omega⟩
        simp only [mkRank1Table4] at this
        cases a1 <;> cases b1 <;> cases u₁ 0 <;> simp_all
      have h2 : a2 = b2 := by
        have := congrFun h ⟨8, by omega⟩
        simp only [mkRank1Table4] at this
        cases a2 <;> cases b2 <;> cases u₁ 0 <;> simp_all
      have h3 : a3 = b3 := by
        have := congrFun h ⟨12, by omega⟩
        simp only [mkRank1Table4] at this
        cases a3 <;> cases b3 <;> cases u₁ 0 <;> simp_all
      subst h1; subst h2; subst h3; rfl
    · intro g hg
      rw [mem_failSet_four_iff] at hg
      obtain ⟨h1, h2, h3⟩ := hg
      let u := row4 g 0
      let b1 : Bool := decide (row4 g 1 ≠ u)
      let b2 : Bool := decide (row4 g 2 ≠ u)
      let b3 : Bool := decide (row4 g 3 ≠ u)
      refine ⟨(u, b1, b2, b3), mem_univ _, ?_⟩
      have hrow_eq : ∀ (r : Fin 4) (b : Bool),
          RowProp4 u (row4 g r) → b = decide (row4 g r ≠ u) →
          ∀ j : Fin 4, xor b (u j) = row4 g r j := by
        intro r b hprop hb j
        rcases hprop with hsame | hcomp
        · have hbf : b = false := by rw [hb, ← hsame]; simp
          rw [hbf, Bool.false_xor, hsame]
        · have hne : row4 g r ≠ u := fun heq => by
            have := congrFun hcomp 0
            rw [heq] at this
            cases row4 g r 0 <;> simp at this
          have hbt : b = true := by rw [hb]; exact decide_eq_true hne
          rw [hbt, Bool.true_xor, hcomp]; simp
      funext idx
      have hd : idx.val / 4 < 4 := by omega
      have hrec : (idx.val / 4) * 4 + idx.val % 4 = idx.val := by omega
      have h0 : ∀ j : Fin 4, xor false (u j) = row4 g 0 j := fun j => Bool.false_xor (u j)
      have hr1 := hrow_eq 1 b1 h1 rfl
      have hr2 := hrow_eq 2 b2 h2 rfl
      have hr3 := hrow_eq 3 b3 h3 rfl
      let j : Fin 4 := ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩
      have hcases : idx.val / 4 = 0 ∨ idx.val / 4 = 1 ∨ idx.val / 4 = 2 ∨ idx.val / 4 = 3 := by
        omega
      rcases hcases with h | h | h | h
      · have hidx : (⟨0 * 4 + j.val, by omega⟩ : Fin 16) = idx :=
          Fin.ext (by dsimp only [j]; omega)
        simp only [mkRank1Table4, h]
        have := h0 j; unfold row4 at this; simpa only [Fin.val_zero, hidx] using this
      · have hidx : (⟨1 * 4 + j.val, by omega⟩ : Fin 16) = idx :=
          Fin.ext (by dsimp only [j]; omega)
        simp only [mkRank1Table4, h]
        have := hr1 j; unfold row4 at this; simpa only [Fin.val_one, hidx] using this
      · have hidx : (⟨2 * 4 + j.val, by omega⟩ : Fin 16) = idx :=
          Fin.ext (by dsimp only [j]; omega)
        simp only [mkRank1Table4, h]
        have := hr2 j; unfold row4 at this; simpa only [Fin.val_two, hidx] using this
      · have hidx : (⟨3 * 4 + j.val, by omega⟩ : Fin 16) = idx :=
          Fin.ext (by dsimp only [j]; omega)
        simp only [mkRank1Table4, h]
        have := hr3 j; unfold row4 at this
        have h3v : ((3 : Fin 4) : Nat) = 3 := rfl
        simpa only [h3v, hidx] using this
  rw [hbij, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rfl

/-- Exact passing count at `m = 4`: `65,408` of `65,536` truth tables pass `boxProp`
(exactly `128 / 65,536` failures). -/
theorem uniformHits_boxProp_four : uniformHits boxProp 4 = 65408 := by
  have h1 := uniformHits_add_failSet_card 4
  rw [failSet_four_card] at h1
  omega

end PNP.CGW89BoxNormLargenessCore
