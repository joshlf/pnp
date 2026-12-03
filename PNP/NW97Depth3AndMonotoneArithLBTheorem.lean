/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NW97HomogDepth3SymPolyLBCore
import PNP.ShpilkaWigdersonQuadraticDepth3LB
import PNP.JerrumSnirMonotoneSeparations

/-!
# Nisan–Wigderson Depth-3, Set-Multilinear, and Monotone Arithmetic Lower Bounds

This module establishes the headline lower bounds and sharp separations of Noam Nisan and Avi
Wigderson (*FOCS* 1995, pp. 16–25, `doi:10.1109/sfcs.1995.492458`; *Comput. Complex.*
6(3):217–234, 1996, `doi:10.1007/bf01294256`), together with Ben-Or's non-homogeneous upper bound,
set-multilinear depth-3 lower bounds for Iterated Matrix Multiplication (`IMM`) and `Det`/`Perm`,
and an unconditional monotone unrestricted depth-3 collapse and separation:

1. **Headline Homogeneous Depth-3 (`ΣΠΣ`) Lower Bounds (`Section 1`):**
   - `nw97_homog_depth3_det_perm_exp_lb`: Over **every** `[Field F]`, every homogeneous depth-3
     circuit computing `detPoly F n` or `permPoly F n` satisfies `Nat.choose n (n / 2) ≤ C.size`,
     `2 ^ n ≤ (n + 1) * C.size`, and `2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma`.
   - `nw97_homog_depth3_elemSym_lb`: Over `[Field F] [CharZero F]` (`1 ≤ d ≤ n`),
     `(n / d) ^ (d / 2) ≤ C.size` (and `2 ^ k ≤ C.size` at `n = 4k, d = 2k`); over **every**
     `[Field F]` (`2 ≤ d`, `2 * d ≤ n`), `(n / (2 * d)) ^ (d / 2) ≤ 2 * C.size`.
2. **Ben-Or `O(n²)` Non-Homogeneous Upper Bound & Homogeneity Separation (`Section 2`):**
   - `ben_or_nonhomog_depth3_elemSym_ub`: Over every `[Field F]` with `|F| > n` (parametrized by
     an injection `α : Fin (n + 1) ↪ F`, with finite-field corollary when `n < Fintype.card F`),
     Ben-Or's Lagrange interpolation circuit computes `esymm (Fin n) F d` with `size = n + 1`,
     total size `(n + 1)^2`, and gate count `(n + 1)^2 + 1`.
   - `nw97_homog_vs_nonhomog_depth3_separation`: Unconditional `O(d²)` vs. `2^{Ω(d)}` separation
     between non-homogeneous and homogeneous depth-3 circuits on `e_d^{2d}`.
3. **Set-Multilinear Depth-3 `ΣΠΣ` Lower Bounds (`IMM_{n, 2k}`, `Det_n`, `Perm_n`, `Section 3`):**
   - Defines `SetMultilinearDepth3 F d m`, embeds it faithfully into `HomogSigmaPiSigma F (d * m) d`,
     and proves the exact bipartition rank-1 theorem (`setMultilinearDepth3_bipartite_rank_le`):
     every bipartition coefficient matrix has rank at most `C.size` over every `[Field F]`.
   - Constructs the `(0, 0)`-entry Iterated Matrix Multiplication polynomial `immPoly F k n` of
     `2 * k` generic `n × n` matrices and proves its even/odd bipartition matrix is the exact
     `n ^ (2 * k - 1) × n ^ (2 * k - 1)` identity matrix, yielding `n ^ (2 * k - 1) ≤ C.size`
     (`nw97_set_multilinear_depth3_imm_lb`), alongside `Nat.choose n (n / 2) ≤ C.size` for
     `Det_n` and `Perm_n` (`nw97_set_multilinear_depth3_lb`).
4. **Monotone Unrestricted Depth-3 Collapse & General-vs-Monotone Separation (`Section 4`):**
   - Proves `monotone_depth3_homog_collapse`: over any ordered field (`[Field F] [LinearOrder F]
     [IsStrictOrderedRing F]`), every nonnegative-coefficient unrestricted `SigmaPiSigma F n`
     circuit computing a homogeneous degree-`d` polynomial collapses with no size blowup to a
     `HomogSigmaPiSigma F n d` circuit (`H.size ≤ C.size`).
   - Deduces exponential lower bounds for **monotone unrestricted** depth-3 circuits on `e_d^{2d}`
     (`2 ^ k ≤ C.size` at `d = 2k`) and `Perm_n` (`Nat.choose n (n / 2) ≤ C.size`), establishing
     an unconditional `O(d²)` vs. `2^{Ω(d)}` separation between general and monotone unrestricted
     depth-3 circuits and bridging to Jerrum–Snir's `mVP ⊊ mVNP` and `mVP ⊊ VP`.
-/

namespace PNP.NW97Depth3AndMonotoneArithLBTheorem

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.ShpilkaWigdersonQuadraticDepth3LB
open PNP.NW97PartialDerivativeDimCore
open PNP.NW97HomogDepth3SymPolyLBCore
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.MonotoneAlgebraicCore
open PNP.JerrumSnirMonotoneSeparations

/-! ## Section 1: Headline Homogeneous Depth-3 Lower Bounds (`Det_n`, `Perm_n`, `e_d^n`) -/

/-- **Nisan–Wigderson Exponential Homogeneous Depth-3 Lower Bound for `Det_n` and `Perm_n`
(`nw97_homog_depth3_det_perm_exp_lb`):**
Over **every** field `[Field F]` of **arbitrary characteristic** and every `n : Nat`, every
homogeneous depth-3 `ΣΠΣ` circuit `C : HomogSigmaPiSigma F (n * n) n` computing `detPoly F n` or
`permPoly F n` satisfies `Nat.choose n (n / 2) ≤ C.size`, `2 ^ n ≤ (n + 1) * C.size`,
`n * Nat.choose n (n / 2) ≤ sigmaPiSigmaBottomProdWires C.toSigmaPiSigma`, and
`2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma`, and every degree-`n` `SigmaPiSigma F (n * n)`
circuit computing `detPoly F n` or `permPoly F n` obeys `Nat.choose n (n / 2) ≤ C.size`. -/
theorem nw97_homog_depth3_det_perm_exp_lb (F : Type) [Field F] (n : Nat) :
    (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPoly F n →
      Nat.choose n (n / 2) ≤ C.size ∧
      2 ^ n ≤ (n + 1) * C.size ∧
      n * Nat.choose n (n / 2) ≤ sigmaPiSigmaBottomProdWires C.toSigmaPiSigma ∧
      (n + 1) * Nat.choose n (n / 2) ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma ∧
      2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma) ∧
    (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPoly F n →
      Nat.choose n (n / 2) ≤ C.size ∧
      2 ^ n ≤ (n + 1) * C.size ∧
      n * Nat.choose n (n / 2) ≤ sigmaPiSigmaBottomProdWires C.toSigmaPiSigma ∧
      (n + 1) * Nat.choose n (n / 2) ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma ∧
      2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma) ∧
    (∀ C : SigmaPiSigma F (n * n), C.HasProdDegreeBound n → C.toMvPoly = detPoly F n →
      Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) ∧
    (∀ C : SigmaPiSigma F (n * n), C.HasProdDegreeBound n → C.toMvPoly = permPoly F n →
      Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) := by
  obtain ⟨hdet, hperm⟩ := nw97_det_perm_homog_depth3_totalSize_lb F n
  refine ⟨hdet, hperm, fun C hdeg hC => ?_, fun C hdeg hC => ?_⟩
  · have hch := nisan_wigderson_det_depth3_degBound_lb F (Nat.div_le_self n 2) C hdeg hC
    exact ⟨hch, (two_pow_le_mul_central_choose n).trans (Nat.mul_le_mul_left (n + 1) hch)⟩
  · have hch := nisan_wigderson_perm_depth3_degBound_lb F (Nat.div_le_self n 2) C hdeg hC
    exact ⟨hch, (two_pow_le_mul_central_choose n).trans (Nat.mul_le_mul_left (n + 1) hch)⟩

/-- **Nisan–Wigderson Homogeneous Depth-3 Lower Bound for Elementary Symmetric Polynomials `e_d^n`
(`nw97_homog_depth3_elemSym_lb`):**
Packages both the sharp characteristic-zero lower bound (`(n / d) ^ (d / 2) ≤ C.size` and
`2 ^ k ≤ C.size` at `n = 4k, d = 2k`) and the universal characteristic-free lower bound over every
field `[Field F]` (`(n / (2 * d)) ^ (d / 2) ≤ 2 * C.size` for `2 ≤ d, 2 * d ≤ n`, and
`2 ^ (d / 2 - 1) ≤ C.size` at `n = 2 * d`). -/
theorem nw97_homog_depth3_elemSym_lb :
    (∀ (F : Type) [Field F] [CharZero F] {n d : Nat}, 1 ≤ d → d ≤ n →
      ∀ C : HomogSigmaPiSigma F n d, C.eval = MvPolynomial.esymm (Fin n) F d →
        Nat.choose n (d / 2) ≤ C.size * Nat.choose d (d / 2) ∧
        (n / d) ^ (d / 2) ≤ C.size ∧
        (n / (2 * d)) ^ (d / 2) ≤ C.size) ∧
    (∀ (F : Type) [Field F] [CharZero F] (k : Nat) (C : HomogSigmaPiSigma F (4 * k) (2 * k)),
      C.eval = MvPolynomial.esymm (Fin (4 * k)) F (2 * k) → 2 ^ k ≤ C.size) ∧
    (∀ (F : Type) [Field F] {n d : Nat}, 2 ≤ d → 2 * d ≤ n →
      ∀ C : HomogSigmaPiSigma F n d, C.eval = MvPolynomial.esymm (Fin n) F d →
        (n / (2 * d)) ^ (d / 2) ≤ 2 * C.size) ∧
    (∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
      ∀ C : HomogSigmaPiSigma F (2 * d) d, C.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        2 ^ (d / 2) ≤ 2 * C.size ∧ 2 ^ (d / 2 - 1) ≤ C.size) := by
  refine ⟨fun F _ _ n d hd hdn C hC => ?_,
    fun F _ _ k C hC => nisan_wigderson_esym_even_exp_lb_charZero F k C hC,
    fun F _ n d hd h2dn C hC => nw97_esym_homog_depth3_power_lb_charFree F hd h2dn C hC,
    fun F _ d hd C hC => nisan_wigderson_esym_half_deg_exp_lb F hd C hC⟩
  obtain ⟨h1, _, h3, h4⟩ := nw97_esym_homog_depth3_power_lb_charZero F hd hdn C hC
  exact ⟨h1, h3, h4⟩

/-! ## Section 2: Ben-Or's `O(n²)` Non-Homogeneous Upper Bound & Homogeneity Separation -/

/-- **Ben-Or's `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound (`ben_or_nonhomog_depth3_elemSym_ub`):**
Over any `[Field F] [DecidableEq F]` equipped with `n + 1` distinct field elements
`α : Fin (n + 1) ↪ F`, `MvPolynomial.esymm (Fin n) F d` is computed by an explicit non-homogeneous
`SigmaPiSigma F n` circuit of top fan-in `n + 1`, bottom product wires `n * (n + 1)`, total size
`(n + 1)^2`, gate count `(n + 1)^2 + 1`, formal degree `n`, and sparse wire size
`≤ (n + 1) * (3 * n + 1)`. -/
theorem ben_or_nonhomog_depth3_elemSym_ub {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin (n + 1) ↪ F) (d : Nat) :
    ∃ C : SigmaPiSigma F n,
      C.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
      C.size = n + 1 ∧
      sigmaPiSigmaBottomProdWires C = n * (n + 1) ∧
      sigmaPiSigmaTotalSize C = (n + 1) ^ 2 ∧
      sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1 ∧
      sigmaPiSigmaFormalDegree C = n ∧
      sigmaPiSigmaSparseWireSize C ≤ (n + 1) * (3 * n + 1) := by
  have hbase := benOr_esym_nonhomog_depth3_ub α α.injective d
  exact ⟨benOrESymCircuit α d, hbase.1, hbase.2.1, benOrESymCircuit_bottomProdWires α d,
    benOrESymCircuit_totalSize α d, hbase.2.2.2.1, benOrESymCircuit_formalDegree α d,
    hbase.2.2.2.2⟩

/-- Finite-field specialization of `ben_or_nonhomog_depth3_elemSym_ub`: any finite field `F` with
`n < Fintype.card F` admits Ben-Or's `O(n²)` non-homogeneous `ΣΠΣ` circuit for `e_d^n`. -/
theorem ben_or_nonhomog_depth3_elemSym_ub_of_card_gt {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : Nat} (hcard : n < Fintype.card F) (d : Nat) :
    ∃ C : SigmaPiSigma F n,
      C.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
      C.size = n + 1 ∧
      sigmaPiSigmaTotalSize C = (n + 1) ^ 2 ∧
      sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1 := by
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let α : Fin (n + 1) ↪ F :=
    (Fin.castLEEmb (Nat.succ_le_of_lt hcard)).trans e.toEmbedding
  obtain ⟨C, h1, h2, _, h4, h5, _, _⟩ := ben_or_nonhomog_depth3_elemSym_ub α d
  exact ⟨C, h1, h2, h4, h5⟩

/-- **Sharp Exponential Separation Between Non-Homogeneous and Homogeneous Depth-3 Circuits
(`nw97_homog_vs_nonhomog_depth3_separation`):**
1. Over **every** field `F` with `|F| > 2 * d` (witnessed by `α : Fin (2 * d + 1) ↪ F`) and `d ≥ 2`,
   `e_d^{2d}` has a non-homogeneous `SigmaPiSigma` circuit of total size `(2 * d + 1) ^ 2` yet every
   homogeneous `HomogSigmaPiSigma F (2 * d) d` circuit requires top fan-in `≥ 2 ^ (d / 2 - 1)`.
2. Over every `[Field F] [CharZero F]`, `e_{n/2}^n` has tight `Θ(n²)` non-homogeneous `ΣΠΣ`
   complexity (Ben-Or `O(n²)` upper bound paired with Shpilka–Wigderson `Ω(n²)` lower bound) while
   requiring super-polynomial `2^{Ω(n)}` homogeneous `ΣΠΣ` circuits. -/
theorem nw97_homog_vs_nonhomog_depth3_separation :
    (∀ (F : Type) [Field F] [DecidableEq F] {d : Nat}, 2 ≤ d →
      (Fin (2 * d + 1) ↪ F) →
      (∃ C : SigmaPiSigma F (2 * d),
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
        C.size = 2 * d + 1 ∧
        sigmaPiSigmaTotalSize C = (2 * d + 1) ^ 2) ∧
      (∀ H : HomogSigmaPiSigma F (2 * d) d,
        H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          c * (2 * d + 1) ^ p < H.size) ∧
      (∀ n : Nat, 4 ≤ n →
        (∃ C : SigmaPiSigma F n,
          C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 2) ∧
          sigmaPiSigmaTotalSize C = (n + 1) ^ 2) ∧
        (∀ C : SigmaPiSigma F n,
          C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 2) →
          n ^ 2 ≤ 640 * sigmaPiSigmaTotalSize C))) := by
  refine ⟨fun F _ _ d hd α => ⟨?_, fun H hH => nisan_wigderson_esym_half_deg_exp_lb F hd H hH⟩,
    fun F _ _ _ => ⟨(homog_vs_nonhomog_depth3_exp_sep F).2, fun n hn => ?_⟩⟩
  · obtain ⟨C, h1, h2, _, h4, _, _, _⟩ := ben_or_nonhomog_depth3_elemSym_ub α d
    exact ⟨C, h1, h2, h4⟩
  · obtain ⟨C, hC1, _, _, hC4, _, _, _⟩ := benOr_esym_complete_ub_charZero F n (n / 2)
    refine ⟨⟨C, hC1, hC4⟩, fun C' hC' => ?_⟩
    exact (sw_esym_half_quadratic_depth3_lb hn C' hC').2

/-! ## Section 3: Set-Multilinear Depth-3 `ΣΠΣ` Lower Bounds (`IMM_{n, 2k}`, `Det`, `Perm`) -/

/-- Flattened variable index `i * m + j : Fin (d * m)` for block `i : Fin d` and slot `j : Fin m`. -/
def blockVarIdx {d m : Nat} (i : Fin d) (j : Fin m) : Fin (d * m) :=
  ⟨i.val * m + j.val, by
    have h1 : i.val + 1 ≤ d := i.isLt
    have h2 : (i.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m h1
    nlinarith [j.isLt]⟩

/-- Block coordinate `idx / m : Fin d` of a flattened block variable index `idx : Fin (d * m)`. -/
def blockVarBlock {d m : Nat} (idx : Fin (d * m)) : Fin d :=
  ⟨idx.val / m, Nat.div_lt_of_lt_mul (by
    have hlt : idx.val < d * m := idx.isLt
    nlinarith)⟩

/-- Within-block slot `idx % m : Fin m` of a flattened block variable index `idx : Fin (d * m)`. -/
def blockVarSlot {d m : Nat} (idx : Fin (d * m)) : Fin m :=
  ⟨idx.val % m, Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd idx.isLt (by simp)
    · exact hm)⟩

/-- `blockVarBlock (blockVarIdx i j) = i`. -/
@[simp] theorem blockVarBlock_blockVarIdx {d m : Nat} (i : Fin d) (j : Fin m) :
    blockVarBlock (blockVarIdx i j) = i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  apply Fin.ext
  change (i.val * m + j.val) / m = i.val
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `blockVarSlot (blockVarIdx i j) = j`. -/
@[simp] theorem blockVarSlot_blockVarIdx {d m : Nat} (i : Fin d) (j : Fin m) :
    blockVarSlot (blockVarIdx i j) = j := by
  apply Fin.ext
  change (i.val * m + j.val) % m = j.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- `blockVarIdx` is jointly injective in `(i, j)`. -/
theorem blockVarIdx_injective {d m : Nat} {i₁ i₂ : Fin d} {j₁ j₂ : Fin m}
    (h : blockVarIdx i₁ j₁ = blockVarIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · have := congrArg blockVarBlock h; simpa using this
  · have := congrArg blockVarSlot h; simpa using this

/-- A **Set-Multilinear Product Gate** over `d` disjoint variable blocks of size `m`:
`coeff * ∏ i : Fin d, ∑ j : Fin m, coeffs i j * X (blockVarIdx i j)`. -/
structure SetMultilinearProdGate (F : Type) (d m : Nat) where
  -- Scalar weight multiplying the product gate.
  coeff : F
  -- Linear-form coefficients `coeffs i j` for block `i` and within-block variable `j`.
  coeffs : Fin d → Fin m → F

/-- Block-`i` homogeneous linear factor `∑ j : Fin m, C (G.coeffs i j) * X (blockVarIdx i j)`. -/
noncomputable def SetMultilinearProdGate.blockForm {F : Type} [CommSemiring F] {d m : Nat}
    (G : SetMultilinearProdGate F d m) (i : Fin d) : MvPolynomial (Fin (d * m)) F :=
  ∑ j : Fin m, MvPolynomial.C (G.coeffs i j) * MvPolynomial.X (blockVarIdx i j)

/-- Formal polynomial computed by a `SetMultilinearProdGate`. -/
noncomputable def SetMultilinearProdGate.toMvPoly {F : Type} [CommSemiring F] {d m : Nat}
    (G : SetMultilinearProdGate F d m) : MvPolynomial (Fin (d * m)) F :=
  MvPolynomial.C G.coeff * ∏ i : Fin d, G.blockForm i

/-- Embed a `SetMultilinearProdGate F d m` into a `HomogProdGate F (d * m) d`. -/
def SetMultilinearProdGate.toHomogProdGate {F : Type} [Zero F] {d m : Nat}
    (G : SetMultilinearProdGate F d m) : HomogProdGate F (d * m) d where
  coeff := G.coeff
  factors := fun i =>
    ⟨fun idx => if blockVarBlock idx = i then G.coeffs i (blockVarSlot idx) else 0⟩

/-- `SetMultilinearProdGate.toHomogProdGate` preserves `toMvPoly`. -/
theorem SetMultilinearProdGate.toHomogProdGate_toMvPoly {F : Type} [CommSemiring F] {d m : Nat}
    (G : SetMultilinearProdGate F d m) :
    G.toHomogProdGate.toMvPoly = G.toMvPoly := by
  classical
  unfold SetMultilinearProdGate.toHomogProdGate HomogProdGate.toMvPoly
    SetMultilinearProdGate.toMvPoly
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold HomogLinearForm.toMvPoly SetMultilinearProdGate.blockForm
  dsimp only
  have hfilter :
      (∑ idx : Fin (d * m),
        MvPolynomial.C (if blockVarBlock idx = i then G.coeffs i (blockVarSlot idx) else 0) *
          MvPolynomial.X idx) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin (d * m) => blockVarBlock idx = i),
        MvPolynomial.C (G.coeffs i (blockVarSlot idx)) * MvPolynomial.X idx := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> simp
  rw [hfilter]
  refine Finset.sum_bij (fun idx _ => blockVarSlot idx)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hslot
    have hba : blockVarBlock a = i := (Finset.mem_filter.mp ha).2
    have hbb : blockVarBlock b = i := (Finset.mem_filter.mp hb).2
    apply Fin.ext
    have hdiv : a.val / m = b.val / m := by
      have h1 : (blockVarBlock a).val = (blockVarBlock b).val := by rw [hba, hbb]
      exact h1
    have hmod : a.val % m = b.val % m := congrArg Fin.val hslot
    rw [← Nat.div_add_mod a.val m, ← Nat.div_add_mod b.val m, hdiv, hmod]
  · intro j _
    refine ⟨blockVarIdx i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockVarBlock_blockVarIdx i j⟩,
      blockVarSlot_blockVarIdx i j⟩
  · intro idx hidx
    have hb : blockVarBlock idx = i := (Finset.mem_filter.mp hidx).2
    have hidx_eq : blockVarIdx i (blockVarSlot idx) = idx := by
      apply Fin.ext
      change i.val * m + idx.val % m = idx.val
      have hi : i.val = idx.val / m := congrArg Fin.val hb.symm
      rw [hi, Nat.mul_comm, Nat.div_add_mod]
    rw [hidx_eq]

/-- A **Set-Multilinear Depth-3 `ΣΠΣ` Arithmetic Circuit** (`SetMultilinearDepth3 F d m`) over
`d` variable blocks of size `m`. -/
structure SetMultilinearDepth3 (F : Type) (d m : Nat) where
  -- List of set-multilinear product gates summed at the top `Σ` gate.
  gates : List (SetMultilinearProdGate F d m)

/-- Top fan-in (number of product gates) of a `SetMultilinearDepth3` circuit. -/
def SetMultilinearDepth3.size {F : Type} {d m : Nat} (C : SetMultilinearDepth3 F d m) : Nat :=
  C.gates.length

/-- Formal polynomial computed by a `SetMultilinearDepth3` circuit. -/
noncomputable def SetMultilinearDepth3.eval {F : Type} [CommSemiring F] {d m : Nat}
    (C : SetMultilinearDepth3 F d m) : MvPolynomial (Fin (d * m)) F :=
  (C.gates.map SetMultilinearProdGate.toMvPoly).sum

/-- Embed a `SetMultilinearDepth3 F d m` circuit into `HomogSigmaPiSigma F (d * m) d`. -/
def SetMultilinearDepth3.toHomogSigmaPiSigma {F : Type} [Zero F] {d m : Nat}
    (C : SetMultilinearDepth3 F d m) : HomogSigmaPiSigma F (d * m) d :=
  ⟨C.gates.map SetMultilinearProdGate.toHomogProdGate⟩

/-- Embedding `SetMultilinearDepth3` into `HomogSigmaPiSigma` preserves `size`. -/
@[simp] theorem SetMultilinearDepth3.toHomogSigmaPiSigma_size {F : Type} [Zero F] {d m : Nat}
    (C : SetMultilinearDepth3 F d m) :
    C.toHomogSigmaPiSigma.size = C.size := by
  simp [SetMultilinearDepth3.toHomogSigmaPiSigma, HomogSigmaPiSigma.size, SetMultilinearDepth3.size]

/-- Embedding `SetMultilinearDepth3` into `HomogSigmaPiSigma` preserves `eval`. -/
@[simp] theorem SetMultilinearDepth3.toHomogSigmaPiSigma_eval {F : Type} [CommSemiring F]
    {d m : Nat} (C : SetMultilinearDepth3 F d m) :
    C.toHomogSigmaPiSigma.eval = C.eval := by
  simp only [SetMultilinearDepth3.toHomogSigmaPiSigma, HomogSigmaPiSigma.eval,
    SetMultilinearDepth3.eval, List.map_map]
  congr 1
  exact List.map_congr_left fun G _ => G.toHomogProdGate_toMvPoly

/-- Predicate asserting that every variable appearing in monomial `μ` lies in a block from `A`. -/
def MonoSupportedOnBlocks {d m : Nat} (A : Finset (Fin d)) (μ : Fin (d * m) →₀ Nat) : Prop :=
  ∀ idx : Fin (d * m), μ idx ≠ 0 → blockVarBlock idx ∈ A

/-- Predicate asserting that every monomial in `p.support` is supported on blocks in `A`. -/
def PolySupportedOnBlocks {F : Type} [CommSemiring F] {d m : Nat} (A : Finset (Fin d))
    (p : MvPolynomial (Fin (d * m)) F) : Prop :=
  ∀ μ : Fin (d * m) →₀ Nat, p.coeff μ ≠ 0 → MonoSupportedOnBlocks A μ

private theorem polySupportedOnBlocks_C {F : Type} [CommSemiring F] {d m : Nat}
    (A : Finset (Fin d)) (c : F) :
    PolySupportedOnBlocks A (MvPolynomial.C c : MvPolynomial (Fin (d * m)) F) := by
  intro μ hμ idx hidx
  rw [MvPolynomial.coeff_C] at hμ
  by_cases h0 : μ = 0
  · subst h0; simp at hidx
  · have hne : (0 : Fin (d * m) →₀ Nat) ≠ μ := Ne.symm h0
    simp [hne] at hμ

private theorem polySupportedOnBlocks_add {F : Type} [CommSemiring F] {d m : Nat}
    {A : Finset (Fin d)} {p q : MvPolynomial (Fin (d * m)) F}
    (hp : PolySupportedOnBlocks A p) (hq : PolySupportedOnBlocks A q) :
    PolySupportedOnBlocks A (p + q) := by
  intro μ hμ
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hμ
  by_cases hp0 : p.coeff μ = 0
  · rw [hp0, zero_add] at hμ; exact hq μ hμ
  · exact hp μ hp0

private theorem polySupportedOnBlocks_mul {F : Type} [CommSemiring F] {d m : Nat}
    {A : Finset (Fin d)} {p q : MvPolynomial (Fin (d * m)) F}
    (hp : PolySupportedOnBlocks A p) (hq : PolySupportedOnBlocks A q) :
    PolySupportedOnBlocks A (p * q) := by
  classical
  intro μ hμ
  rw [MvPolynomial.coeff_mul] at hμ
  have hex : ∃ x ∈ Finset.antidiagonal μ, p.coeff x.1 * q.coeff x.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ (Finset.sum_eq_zero fun x hx => hall x hx)
  obtain ⟨⟨α, β⟩, hmem, hnz⟩ := hex
  have hαβ : α + β = μ := Finset.mem_antidiagonal.mp hmem
  have hpα : p.coeff α ≠ 0 := left_ne_zero_of_mul hnz
  have hqβ : q.coeff β ≠ 0 := right_ne_zero_of_mul hnz
  intro idx hidx
  rw [← hαβ, Finsupp.add_apply] at hidx
  by_cases hα0 : α idx = 0
  · rw [hα0, zero_add] at hidx; exact hq β hqβ idx hidx
  · exact hp α hpα idx hα0

private theorem polySupportedOnBlocks_finset_sum {F : Type} [CommSemiring F] {d m : Nat} {ι : Type*}
    (A : Finset (Fin d)) (s : Finset ι) (f : ι → MvPolynomial (Fin (d * m)) F)
    (hf : ∀ x ∈ s, PolySupportedOnBlocks A (f x)) :
    PolySupportedOnBlocks A (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      intro μ hμ
      simp at hμ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact polySupportedOnBlocks_add (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem polySupportedOnBlocks_finset_prod {F : Type} [CommSemiring F] {d m : Nat} {ι : Type*}
    (A : Finset (Fin d)) (s : Finset ι) (f : ι → MvPolynomial (Fin (d * m)) F)
    (hf : ∀ x ∈ s, PolySupportedOnBlocks A (f x)) :
    PolySupportedOnBlocks A (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact polySupportedOnBlocks_C A 1
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact polySupportedOnBlocks_mul (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem blockForm_polySupportedOnBlocks {F : Type} [CommSemiring F] {d m : Nat}
    {A : Finset (Fin d)} (G : SetMultilinearProdGate F d m) {i : Fin d} (hi : i ∈ A) :
    PolySupportedOnBlocks A (G.blockForm i) := by
  unfold SetMultilinearProdGate.blockForm
  refine polySupportedOnBlocks_finset_sum A Finset.univ _ fun j _ => ?_
  refine polySupportedOnBlocks_mul (polySupportedOnBlocks_C A _) ?_
  intro μ hμ idx hidx
  rw [MvPolynomial.coeff_X] at hμ
  by_cases hEq : Finsupp.single (blockVarIdx i j) 1 = μ
  · subst hEq
    by_cases hidx_eq : idx = blockVarIdx i j
    · subst hidx_eq; simpa using hi
    · rw [Finsupp.single_eq_of_ne hidx_eq] at hidx
      exact absurd rfl hidx
  · simp [hEq] at hμ

/-- Disjoint-block multiplication factorizes coefficients cleanly: if `p` and `μA` are supported on
blocks `A` while `q` and `μB` are supported on disjoint blocks `B`, then
`(p * q).coeff (μA + μB) = p.coeff μA * q.coeff μB`. -/
theorem coeff_mul_disjoint_blocks {F : Type} [CommSemiring F] {d m : Nat}
    {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    {p q : MvPolynomial (Fin (d * m)) F}
    (hp : PolySupportedOnBlocks A p) (hq : PolySupportedOnBlocks B q)
    {μA μB : Fin (d * m) →₀ Nat}
    (hμA : MonoSupportedOnBlocks A μA) (hμB : MonoSupportedOnBlocks B μB) :
    (p * q).coeff (μA + μB) = p.coeff μA * q.coeff μB := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (μA, μB)]
  · intro ⟨α, β⟩ hmem hne
    have hsum : α + β = μA + μB := Finset.mem_antidiagonal.mp hmem
    by_cases hnz : p.coeff α * q.coeff β = 0
    · exact hnz
    · exfalso
      have hpα := hp α (left_ne_zero_of_mul hnz)
      have hqβ := hq β (right_ne_zero_of_mul hnz)
      have hα_eq : α = μA := by
        ext idx
        have heval : α idx + β idx = μA idx + μB idx := by
          have := congrArg (fun f : Fin (d * m) →₀ Nat => f idx) hsum
          simpa [Finsupp.add_apply] using this
        by_cases hA : blockVarBlock idx ∈ A
        · have hnotB : blockVarBlock idx ∉ B := Finset.disjoint_left.mp hdisj hA
          have hβ0 : β idx = 0 := by
            by_contra h; exact hnotB (hqβ idx h)
          have hμB0 : μB idx = 0 := by
            by_contra h; exact hnotB (hμB idx h)
          omega
        · have hα0 : α idx = 0 := by
            by_contra h; exact hA (hpα idx h)
          have hμA0 : μA idx = 0 := by
            by_contra h; exact hA (hμA idx h)
          omega
      have hβ_eq : β = μB := by
        rw [hα_eq] at hsum
        exact add_left_cancel hsum
      exact hne (Prod.ext hα_eq hβ_eq)
  · intro hnot
    rw [Finset.mem_antidiagonal] at hnot
    exact absurd rfl hnot

/-- The bipartition coefficient matrix `M_{a, b} = f.coeff (μA a + μB b)`. -/
noncomputable def bipartCoeffMatrix {F : Type} [CommSemiring F] {N : Nat} {ιA ιB : Type*}
    (μA : ιA → (Fin N →₀ Nat)) (μB : ιB → (Fin N →₀ Nat))
    (f : MvPolynomial (Fin N) F) : Matrix ιA ιB F :=
  fun a b => f.coeff (μA a + μB b)

/-- A rank-1 outer-product matrix `fun a b => u a * v b` has matrix rank at most `1`. -/
theorem rank_outer_prod_le_one {F : Type*} [Field F] {ιA ιB : Type*} [Fintype ιB]
    (u : ιA → F) (v : ιB → F) :
    (Matrix.of fun a b => u a * v b).rank ≤ 1 := by
  let M : Matrix ιA ιB F := Matrix.of fun a b => u a * v b
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span F ({u} : Set (ιA → F)) := by
    rintro _ ⟨x, rfl⟩
    have hvec : M.mulVecLin x = (∑ b : ιB, v b * x b) • u := by
      funext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have hfin : Module.Finite F (Submodule.span F ({u} : Set (ιA → F))) :=
    Module.Finite.span_of_finite F (Set.finite_singleton u)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({u} : Set (ιA → F))).trans (by simp))

/-- **Set-Multilinear Bipartition Rank-1 Bound (`setMultilinearProdGate_bipartCoeffMatrix_rank_le_one`):**
For any block subset `A : Finset (Fin d)` and monomial families `μA` supported on `A` and `μB`
supported on `Aᶜ`, every `SetMultilinearProdGate F d m` has `bipartCoeffMatrix` rank at most `1`. -/
theorem setMultilinearProdGate_bipartCoeffMatrix_rank_le_one {F : Type} [Field F] {d m : Nat}
    {ιA ιB : Type*} [Fintype ιB] (A : Finset (Fin d))
    (μA : ιA → (Fin (d * m) →₀ Nat)) (μB : ιB → (Fin (d * m) →₀ Nat))
    (hμA : ∀ a, MonoSupportedOnBlocks A (μA a))
    (hμB : ∀ b, MonoSupportedOnBlocks Aᶜ (μB b))
    (G : SetMultilinearProdGate F d m) :
    (bipartCoeffMatrix μA μB G.toMvPoly).rank ≤ 1 := by
  classical
  let pA : MvPolynomial (Fin (d * m)) F := MvPolynomial.C G.coeff * ∏ i ∈ A, G.blockForm i
  let pB : MvPolynomial (Fin (d * m)) F := ∏ i ∈ Aᶜ, G.blockForm i
  have hG : G.toMvPoly = pA * pB := by
    unfold SetMultilinearProdGate.toMvPoly
    dsimp only [pA, pB]
    rw [mul_assoc, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hpA : PolySupportedOnBlocks A pA :=
    polySupportedOnBlocks_mul (polySupportedOnBlocks_C A G.coeff)
      (polySupportedOnBlocks_finset_prod A A _ fun i hi => blockForm_polySupportedOnBlocks G hi)
  have hpB : PolySupportedOnBlocks Aᶜ pB :=
    polySupportedOnBlocks_finset_prod Aᶜ Aᶜ _ fun i hi => blockForm_polySupportedOnBlocks G hi
  have hmat : bipartCoeffMatrix μA μB G.toMvPoly =
      Matrix.of (fun a b => pA.coeff (μA a) * pB.coeff (μB b)) := by
    ext a b
    simp only [bipartCoeffMatrix, Matrix.of_apply, hG]
    exact coeff_mul_disjoint_blocks disjoint_compl_right hpA hpB (hμA a) (hμB b)
  rw [hmat]
  exact rank_outer_prod_le_one (fun a => pA.coeff (μA a)) (fun b => pB.coeff (μB b))

/-- **Set-Multilinear Depth-3 Bipartition Rank Ceiling (`setMultilinearDepth3_bipartite_rank_le`):**
Over **every** field `[Field F]`, every `SetMultilinearDepth3 F d m` circuit has
`(bipartCoeffMatrix μA μB C.eval).rank ≤ C.size`. -/
theorem setMultilinearDepth3_bipartite_rank_le {F : Type} [Field F] {d m : Nat}
    {ιA ιB : Type*} [Fintype ιB] (A : Finset (Fin d))
    (μA : ιA → (Fin (d * m) →₀ Nat)) (μB : ιB → (Fin (d * m) →₀ Nat))
    (hμA : ∀ a, MonoSupportedOnBlocks A (μA a))
    (hμB : ∀ b, MonoSupportedOnBlocks Aᶜ (μB b))
    (C : SetMultilinearDepth3 F d m) :
    (bipartCoeffMatrix μA μB C.eval).rank ≤ C.size := by
  unfold SetMultilinearDepth3.eval SetMultilinearDepth3.size
  have haux : ∀ gs : List (SetMultilinearProdGate F d m),
      (bipartCoeffMatrix μA μB (gs.map SetMultilinearProdGate.toMvPoly).sum).rank ≤ gs.length := by
    intro gs
    induction gs with
    | nil =>
        have hz : bipartCoeffMatrix μA μB (0 : MvPolynomial (Fin (d * m)) F) = 0 := by
          ext a b; simp [bipartCoeffMatrix]
        simp [hz, Matrix.rank_zero]
    | cons G tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hadd : bipartCoeffMatrix μA μB (G.toMvPoly + (tl.map SetMultilinearProdGate.toMvPoly).sum) =
            bipartCoeffMatrix μA μB G.toMvPoly +
              bipartCoeffMatrix μA μB (tl.map SetMultilinearProdGate.toMvPoly).sum := by
          ext a b; simp [bipartCoeffMatrix]
        rw [hadd]
        have h1 := setMultilinearProdGate_bipartCoeffMatrix_rank_le_one A μA μB hμA hμB G
        exact (rank_add_le_univ _ _).trans (by omega)
  exact haux C.gates

/-- Left endpoint vertex of step `i : Fin (2 * k)` along an internal path `v : Fin (2 * k - 1) → Fin n`. -/
def immPathLeft {k n : Nat} (hn : 0 < n) (v : Fin (2 * k - 1) → Fin n) (i : Fin (2 * k)) : Fin n :=
  if h : i.val = 0 then ⟨0, hn⟩ else v ⟨i.val - 1, by omega⟩

/-- Right endpoint vertex of step `i : Fin (2 * k)` along an internal path `v : Fin (2 * k - 1) → Fin n`. -/
def immPathRight {k n : Nat} (hn : 0 < n) (v : Fin (2 * k - 1) → Fin n) (i : Fin (2 * k)) : Fin n :=
  if h : i.val < 2 * k - 1 then v ⟨i.val, h⟩ else ⟨0, hn⟩

/-- **Iterated Matrix Multiplication Polynomial `IMM_{n, 2k}` (`immPoly`):**
The `(0, 0)`-entry of the product of `2 * k` generic `n × n` matrices over `F`, represented as a
set-multilinear degree-`(2 * k)` polynomial over `2 * k` blocks of `n * n` variables. -/
noncomputable def immPoly (F : Type) [CommSemiring F] (k n : Nat) (hn : 0 < n) :
    MvPolynomial (Fin ((2 * k) * (n * n))) F :=
  ∑ v : Fin (2 * k - 1) → Fin n,
    ∏ i : Fin (2 * k),
      MvPolynomial.X (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)))

/-- Monomial of a path `v` restricted to a subset `S` of matrix layers `Fin (2 * k)`. -/
noncomputable def immLayerMono {k n : Nat} (hn : 0 < n) (S : Finset (Fin (2 * k)))
    (v : Fin (2 * k - 1) → Fin n) : Fin ((2 * k) * (n * n)) →₀ Nat :=
  ∑ i ∈ S, Finsupp.single
    (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i))) 1

/-- The set of even-indexed matrix layers `{i : Fin (2 * k) | i.val % 2 = 0}`. -/
def evenLayers (k : Nat) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i : Fin (2 * k) => i.val % 2 = 0

private theorem immLayerMono_supported {k n : Nat} (hn : 0 < n) (S : Finset (Fin (2 * k)))
    (v : Fin (2 * k - 1) → Fin n) :
    MonoSupportedOnBlocks S (immLayerMono hn S v) := by
  intro idx hidx
  unfold immLayerMono at hidx
  rw [Finsupp.finsetSum_apply] at hidx
  have hex : ∃ i ∈ S,
      (Finsupp.single (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i))) 1)
        idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hidx (Finset.sum_eq_zero fun i hi => hall i hi)
  obtain ⟨i, hiS, hne⟩ := hex
  have hEq : idx = blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)) := by
    by_contra hdiff
    exact hne (Finsupp.single_eq_of_ne hdiff)
  subst hEq
  simpa using hiS

private theorem immLayerMono_eval_at {k n : Nat} (hn : 0 < n) (S : Finset (Fin (2 * k)))
    (v : Fin (2 * k - 1) → Fin n) {i : Fin (2 * k)} (hi : i ∈ S) (j : Fin (n * n)) :
    immLayerMono hn S v (blockVarIdx i j) =
      if j = flatMatIdx (immPathLeft hn v i) (immPathRight hn v i) then 1 else 0 := by
  classical
  unfold immLayerMono
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · by_cases hj : j = flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)
    · subst hj; simp
    · have hne : blockVarIdx i j ≠
          blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)) :=
        fun h => hj (blockVarIdx_injective h).2
      rw [Finsupp.single_eq_of_ne hne]
      simp [hj]
  · intro i' _ hi'
    have hne : blockVarIdx i j ≠
        blockVarIdx i' (flatMatIdx (immPathLeft hn v i') (immPathRight hn v i')) :=
      fun h => hi' (blockVarIdx_injective h).1.symm
    exact Finsupp.single_eq_of_ne hne
  · intro hnot; exact absurd hi hnot

private theorem immLayerMono_even_injective {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n) :
    Function.Injective (immLayerMono (k := k) (n := n) hn (evenLayers k)) := by
  intro v w hEq
  funext r
  by_cases hpar : r.val % 2 = 0
  · let i : Fin (2 * k) := ⟨r.val, by omega⟩
    have hi : i ∈ evenLayers k := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpar⟩
    have h1 := congrArg (fun μ : Fin ((2 * k) * (n * n)) →₀ Nat =>
      μ (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)))) hEq
    rw [immLayerMono_eval_at hn (evenLayers k) v hi, immLayerMono_eval_at hn (evenLayers k) w hi]
      at h1
    simp only [↓reduceIte] at h1
    have hflat : flatMatIdx (immPathLeft hn v i) (immPathRight hn v i) =
        flatMatIdx (immPathLeft hn w i) (immPathRight hn w i) := by
      by_contra hne
      simp [hne] at h1
    have hR := (flatMatIdx_injective hflat).2
    simp only [immPathRight, i, r.isLt, ↓reduceDIte] at hR
    exact hR
  · let i : Fin (2 * k) := ⟨r.val + 1, by omega⟩
    have hi : i ∈ evenLayers k := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by dsimp [i]; omega⟩
    have h1 := congrArg (fun μ : Fin ((2 * k) * (n * n)) →₀ Nat =>
      μ (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)))) hEq
    rw [immLayerMono_eval_at hn (evenLayers k) v hi, immLayerMono_eval_at hn (evenLayers k) w hi]
      at h1
    simp only [↓reduceIte] at h1
    have hflat : flatMatIdx (immPathLeft hn v i) (immPathRight hn v i) =
        flatMatIdx (immPathLeft hn w i) (immPathRight hn w i) := by
      by_contra hne
      simp [hne] at h1
    have hL := (flatMatIdx_injective hflat).1
    have hi0 : ¬ (i.val = 0) := by dsimp [i]; omega
    simp only [immPathLeft, hi0, ↓reduceDIte] at hL
    simpa [i] using hL

private theorem immLayerMono_odd_injective {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n) :
    Function.Injective (immLayerMono (k := k) (n := n) hn (evenLayers k)ᶜ) := by
  intro v w hEq
  funext r
  by_cases hpar : r.val % 2 = 0
  · let i : Fin (2 * k) := ⟨r.val + 1, by omega⟩
    have hi : i ∈ (evenLayers k)ᶜ := by
      simp only [Finset.mem_compl, evenLayers, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [i]; omega
    have h1 := congrArg (fun μ : Fin ((2 * k) * (n * n)) →₀ Nat =>
      μ (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)))) hEq
    rw [immLayerMono_eval_at hn (evenLayers k)ᶜ v hi,
      immLayerMono_eval_at hn (evenLayers k)ᶜ w hi] at h1
    simp only [↓reduceIte] at h1
    have hflat : flatMatIdx (immPathLeft hn v i) (immPathRight hn v i) =
        flatMatIdx (immPathLeft hn w i) (immPathRight hn w i) := by
      by_contra hne
      simp [hne] at h1
    have hL := (flatMatIdx_injective hflat).1
    have hi0 : ¬ (i.val = 0) := by dsimp [i]; omega
    simp only [immPathLeft, hi0, ↓reduceDIte] at hL
    simpa [i] using hL
  · let i : Fin (2 * k) := ⟨r.val, by omega⟩
    have hi : i ∈ (evenLayers k)ᶜ := by
      simp only [Finset.mem_compl, evenLayers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpar
    have h1 := congrArg (fun μ : Fin ((2 * k) * (n * n)) →₀ Nat =>
      μ (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i)))) hEq
    rw [immLayerMono_eval_at hn (evenLayers k)ᶜ v hi,
      immLayerMono_eval_at hn (evenLayers k)ᶜ w hi] at h1
    simp only [↓reduceIte] at h1
    have hflat : flatMatIdx (immPathLeft hn v i) (immPathRight hn v i) =
        flatMatIdx (immPathLeft hn w i) (immPathRight hn w i) := by
      by_contra hne
      simp [hne] at h1
    have hR := (flatMatIdx_injective hflat).2
    simp only [immPathRight, i, r.isLt, ↓reduceDIte] at hR
    exact hR

private theorem imm_prod_X_eq_monomial {F : Type} [CommSemiring F] {k n : Nat} (hn : 0 < n)
    (v : Fin (2 * k - 1) → Fin n) :
    (∏ i : Fin (2 * k),
        (MvPolynomial.X (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i))) :
          MvPolynomial (Fin ((2 * k) * (n * n))) F)) =
      MvPolynomial.monomial
        (immLayerMono hn (evenLayers k) v + immLayerMono hn (evenLayers k)ᶜ v) 1 := by
  classical
  have hsum : immLayerMono hn (evenLayers k) v + immLayerMono hn (evenLayers k)ᶜ v =
      immLayerMono hn Finset.univ v := by
    unfold immLayerMono
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsum]
  unfold immLayerMono
  have hgen : ∀ S : Finset (Fin (2 * k)),
      (∏ i ∈ S,
          (MvPolynomial.X (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i))) :
            MvPolynomial (Fin ((2 * k) * (n * n))) F)) =
        MvPolynomial.monomial
          (∑ i ∈ S, Finsupp.single
            (blockVarIdx i (flatMatIdx (immPathLeft hn v i) (immPathRight hn v i))) 1) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one]
  exact hgen Finset.univ

private theorem immLayerMono_disj_eq {k n : Nat} (hn : 0 < n)
    {v w u : Fin (2 * k - 1) → Fin n}
    (h : immLayerMono hn (evenLayers k) v + immLayerMono hn (evenLayers k)ᶜ w =
         immLayerMono hn (evenLayers k) u + immLayerMono hn (evenLayers k)ᶜ u) :
    immLayerMono hn (evenLayers k) v = immLayerMono hn (evenLayers k) u ∧
      immLayerMono hn (evenLayers k)ᶜ w = immLayerMono hn (evenLayers k)ᶜ u := by
  have hdisj : Disjoint (evenLayers k) (evenLayers k)ᶜ := disjoint_compl_right
  have hv := immLayerMono_supported hn (evenLayers k) v
  have hw := immLayerMono_supported hn (evenLayers k)ᶜ w
  have huA := immLayerMono_supported hn (evenLayers k) u
  have huB := immLayerMono_supported hn (evenLayers k)ᶜ u
  have hA : immLayerMono hn (evenLayers k) v = immLayerMono hn (evenLayers k) u := by
    ext idx
    have heval := congrArg (fun μ : Fin ((2 * k) * (n * n)) →₀ Nat => μ idx) h
    simp only [Finsupp.add_apply] at heval
    by_cases hmem : blockVarBlock idx ∈ evenLayers k
    · have hnot : blockVarBlock idx ∉ (evenLayers k)ᶜ := Finset.disjoint_left.mp hdisj hmem
      have hw0 : immLayerMono hn (evenLayers k)ᶜ w idx = 0 := by
        by_contra hne; exact hnot (hw idx hne)
      have hu0 : immLayerMono hn (evenLayers k)ᶜ u idx = 0 := by
        by_contra hne; exact hnot (huB idx hne)
      omega
    · have hv0 : immLayerMono hn (evenLayers k) v idx = 0 := by
        by_contra hne; exact hmem (hv idx hne)
      have hu0 : immLayerMono hn (evenLayers k) u idx = 0 := by
        by_contra hne; exact hmem (huA idx hne)
      omega
  refine ⟨hA, ?_⟩
  rw [hA] at h
  exact add_left_cancel h

/-- The even/odd bipartition coefficient matrix of `immPoly F k n` is the exact
`n ^ (2 * k - 1) × n ^ (2 * k - 1)` identity matrix over every `[CommSemiring F]`. -/
theorem immPoly_bipartCoeffMatrix_eq_one (F : Type) [CommSemiring F] {k n : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) :
    bipartCoeffMatrix (immLayerMono hn (evenLayers k)) (immLayerMono hn (evenLayers k)ᶜ)
      (immPoly F k n hn) = 1 := by
  classical
  ext v w
  simp only [bipartCoeffMatrix, Matrix.one_apply, immPoly, MvPolynomial.coeff_sum]
  by_cases hvw : v = w
  · subst hvw
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single v]
    · rw [imm_prod_X_eq_monomial, MvPolynomial.coeff_monomial]; simp
    · intro u _ huv
      rw [imm_prod_X_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : immLayerMono hn (evenLayers k) u + immLayerMono hn (evenLayers k)ᶜ u ≠
          immLayerMono hn (evenLayers k) v + immLayerMono hn (evenLayers k)ᶜ v := by
        intro hEq
        exact huv (immLayerMono_even_injective hk hn (immLayerMono_disj_eq hn hEq.symm).1).symm
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ v) hnot
  · simp only [hvw, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [imm_prod_X_eq_monomial, MvPolynomial.coeff_monomial]
    have hne : immLayerMono hn (evenLayers k) u + immLayerMono hn (evenLayers k)ᶜ u ≠
        immLayerMono hn (evenLayers k) v + immLayerMono hn (evenLayers k)ᶜ w := by
      intro hEq
      obtain ⟨hA, hB⟩ := immLayerMono_disj_eq hn hEq.symm
      have hv_eq : v = u := immLayerMono_even_injective hk hn hA
      have hw_eq : w = u := immLayerMono_odd_injective hk hn hB
      exact hvw (hv_eq.trans hw_eq.symm)
    simp [hne]

/-- **Nisan–Wigderson Exponential `n ^ (2 * k - 1)` Set-Multilinear Depth-3 Lower Bound for `IMM`
(`nw97_set_multilinear_depth3_imm_lb`):**
Over **every** field `[Field F]` of **arbitrary characteristic**, for all `1 ≤ k` and `0 < n`,
every `SetMultilinearDepth3 F (2 * k) (n * n)` circuit computing `immPoly F k n hn` has top fan-in
`n ^ (2 * k - 1) ≤ C.size`. -/
theorem nw97_set_multilinear_depth3_imm_lb (F : Type) [Field F] {k n : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) (C : SetMultilinearDepth3 F (2 * k) (n * n))
    (hC : C.eval = immPoly F k n hn) :
    n ^ (2 * k - 1) ≤ C.size := by
  have hub := setMultilinearDepth3_bipartite_rank_le (evenLayers k)
    (immLayerMono hn (evenLayers k)) (immLayerMono hn (evenLayers k)ᶜ)
    (fun v => immLayerMono_supported hn (evenLayers k) v)
    (fun w => immLayerMono_supported hn (evenLayers k)ᶜ w) C
  rw [hC, immPoly_bipartCoeffMatrix_eq_one F hk hn, Matrix.rank_one] at hub
  simpa using hub

/-- **Unified Set-Multilinear Depth-3 Lower Bound Suite (`nw97_set_multilinear_depth3_lb`):**
Over **every** field `[Field F]` of **arbitrary characteristic**:
1. Every `SetMultilinearDepth3 F (2 * k) (n * n)` computing `immPoly F k n hn` (`1 ≤ k, 0 < n`)
   requires top fan-in `n ^ (2 * k - 1) ≤ C.size` (`n^{Ω(d)}`).
2. Every `SetMultilinearDepth3 F n n` computing `detPoly F n` or `permPoly F n` requires top fan-in
   `Nat.choose n (n / 2) ≤ C.size` and `2 ^ n ≤ (n + 1) * C.size` (`2^{Ω(n)}`). -/
theorem nw97_set_multilinear_depth3_lb (F : Type) [Field F] :
    (∀ {k n : Nat}, 1 ≤ k → ∀ (hn : 0 < n) (C : SetMultilinearDepth3 F (2 * k) (n * n)),
      C.eval = immPoly F k n hn → n ^ (2 * k - 1) ≤ C.size) ∧
    (∀ (n : Nat) (C : SetMultilinearDepth3 F n n),
      C.eval = detPoly F n → Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) ∧
    (∀ (n : Nat) (C : SetMultilinearDepth3 F n n),
      C.eval = permPoly F n → Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) := by
  refine ⟨fun hk hn C hC => nw97_set_multilinear_depth3_imm_lb F hk hn C hC,
    fun n C hC => ?_, fun n C hC => ?_⟩
  · have hH := nisan_wigderson_det_homog_depth3_exp_lb F n C.toHomogSigmaPiSigma (by simpa using hC)
    simpa using hH
  · have hH := nisan_wigderson_perm_homog_depth3_exp_lb F n C.toHomogSigmaPiSigma (by simpa using hC)
    simpa using hH

/-! ## Section 4: Monotone Unrestricted Depth-3 Collapse & General-vs-Monotone Separation -/

/-- Monotone (nonnegative-coefficient) predicate on an affine `LinearForm F n`. -/
def IsMonotoneLinearForm {F : Type} [LinearOrder F] [Zero F] {n : Nat}
    (L : LinearForm F n) : Prop :=
  0 ≤ L.const ∧ ∀ i : Fin n, 0 ≤ L.coeffs i

/-- Monotone (nonnegative-coefficient) predicate on a `Depth3ProdGate F n`. -/
def IsMonotoneProdGate {F : Type} [LinearOrder F] [Zero F] {n : Nat}
    (G : Depth3ProdGate F n) : Prop :=
  0 ≤ G.coeff ∧ ∀ L ∈ G.factors, IsMonotoneLinearForm L

/-- Monotone (nonnegative-coefficient) predicate on an unrestricted `SigmaPiSigma F n` circuit. -/
def IsMonotoneDepth3SPS {F : Type} [LinearOrder F] [Zero F] {n : Nat}
    (C : SigmaPiSigma F n) : Prop :=
  ∀ G ∈ C.gates, IsMonotoneProdGate G

/-- Coefficientwise nonnegativity of a multivariate polynomial over an ordered ring. -/
def PolyNonneg {F : Type} [CommSemiring F] [LinearOrder F] {n : Nat}
    (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ μ : Fin n →₀ Nat, 0 ≤ p.coeff μ

private theorem polyNonneg_zero {F : Type} [CommSemiring F] [LinearOrder F] {n : Nat} :
    PolyNonneg (0 : MvPolynomial (Fin n) F) :=
  fun _ => by simp

private theorem polyNonneg_C {F : Type} [CommSemiring F] [LinearOrder F] {n : Nat}
    {c : F} (hc : 0 ≤ c) :
    PolyNonneg (MvPolynomial.C c : MvPolynomial (Fin n) F) := by
  intro μ
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact le_refl 0

private theorem polyNonneg_X {F : Type} [CommSemiring F] [LinearOrder F] [ZeroLEOneClass F]
    {n : Nat} (i : Fin n) :
    PolyNonneg (MvPolynomial.X i : MvPolynomial (Fin n) F) := by
  intro μ
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact zero_le_one
  · exact le_refl 0

private theorem polyNonneg_add {F : Type} [CommSemiring F] [LinearOrder F] [IsOrderedAddMonoid F]
    {n : Nat} {p q : MvPolynomial (Fin n) F} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p + q) := fun μ => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_nonneg (hp μ) (hq μ)

private theorem polyNonneg_mul {F : Type} [CommSemiring F] [LinearOrder F] [IsOrderedRing F]
    {n : Nat} {p q : MvPolynomial (Fin n) F} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p * q) := by
  classical
  intro μ
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private theorem polyNonneg_finset_sum {F : Type} [CommSemiring F] [LinearOrder F]
    [IsOrderedAddMonoid F] {n : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) F) (hf : ∀ i ∈ s, PolyNonneg (f i)) :
    PolyNonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyNonneg_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact polyNonneg_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem polyNonneg_list_prod {F : Type} [CommSemiring F] [LinearOrder F] [IsOrderedRing F]
    {n : Nat} (ps : List (MvPolynomial (Fin n) F)) (hps : ∀ p ∈ ps, PolyNonneg p) :
    PolyNonneg ps.prod := by
  induction ps with
  | nil => simpa using polyNonneg_C (le_refl (0 : F) |>.trans zero_le_one)
  | cons p tl ih =>
      simp only [List.prod_cons]
      exact polyNonneg_mul (hps p (List.mem_cons_self))
        (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))

private theorem polyNonneg_list_sum {F : Type} [CommSemiring F] [LinearOrder F]
    [IsOrderedAddMonoid F] {n : Nat} (ps : List (MvPolynomial (Fin n) F))
    (hps : ∀ p ∈ ps, PolyNonneg p) :
    PolyNonneg ps.sum := by
  induction ps with
  | nil => simpa using polyNonneg_zero
  | cons p tl ih =>
      simp only [List.sum_cons]
      exact polyNonneg_add (hps p (List.mem_cons_self))
        (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))

private theorem polyNonneg_linearForm {F : Type} [CommSemiring F] [LinearOrder F]
    [IsOrderedRing F] {n : Nat} {L : LinearForm F n} (hL : IsMonotoneLinearForm L) :
    PolyNonneg L.toMvPoly := by
  unfold LinearForm.toMvPoly
  exact polyNonneg_add (polyNonneg_C hL.1)
    (polyNonneg_finset_sum Finset.univ _ fun i _ =>
      polyNonneg_mul (polyNonneg_C (hL.2 i)) (polyNonneg_X i))

private theorem polyNonneg_prodGate {F : Type} [CommSemiring F] [LinearOrder F] [IsOrderedRing F]
    {n : Nat} {G : Depth3ProdGate F n} (hG : IsMonotoneProdGate G) :
    PolyNonneg G.toMvPoly := by
  unfold Depth3ProdGate.toMvPoly
  refine polyNonneg_mul (polyNonneg_C hG.1) (polyNonneg_list_prod _ ?_)
  intro p hp
  rcases List.mem_map.mp hp with ⟨L, hL, rfl⟩
  exact polyNonneg_linearForm (hG.2 L hL)

private theorem isHomogeneous_of_polyNonneg_add {F : Type} [CommSemiring F] [LinearOrder F]
    [IsOrderedCancelAddMonoid F] {n d : Nat} {p q : MvPolynomial (Fin n) F}
    (hp : PolyNonneg p) (hq : PolyNonneg q) (hadd : (p + q).IsHomogeneous d) :
    p.IsHomogeneous d ∧ q.IsHomogeneous d := by
  have haux : ∀ μ : Fin n →₀ Nat, p.coeff μ + q.coeff μ = 0 →
      p.coeff μ = 0 ∧ q.coeff μ = 0 := by
    intro μ h0
    have h1 : p.coeff μ ≤ 0 := by
      calc p.coeff μ = p.coeff μ + 0 := (add_zero _).symm
        _ ≤ p.coeff μ + q.coeff μ := add_le_add (le_refl _) (hq μ)
        _ = 0 := h0
    have hp0 : p.coeff μ = 0 := le_antisymm h1 (hp μ)
    rw [hp0, zero_add] at h0
    exact ⟨hp0, h0⟩
  constructor
  · intro μ hne
    by_contra hdeg
    have h0 : (p + q).coeff μ = 0 := by
      by_contra hadd_nz
      exact hdeg (hadd hadd_nz)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h0
    exact hne (haux μ h0).1
  · intro μ hne
    by_contra hdeg
    have h0 : (p + q).coeff μ = 0 := by
      by_contra hadd_nz
      exact hdeg (hadd hadd_nz)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h0
    exact hne (haux μ h0).2

private theorem isHomogeneous_factors_of_polyNonneg_mul {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n d : Nat} {p q : MvPolynomial (Fin n) F}
    (hp : PolyNonneg p) (hq : PolyNonneg q) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hmul : (p * q).IsHomogeneous d) :
    ∃ a b : Nat, a + b = d ∧ p.IsHomogeneous a ∧ q.IsHomogeneous b := by
  classical
  have hps : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  have hqs : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
  let deg : (Fin n →₀ Nat) → Nat := fun μ => (Finsupp.weight (R := Nat) (1 : Fin n → Nat)) μ
  obtain ⟨μMin, hμMin_mem, hμMin_le⟩ := p.support.exists_min_image deg hps
  obtain ⟨μMax, hμMax_mem, hμMax_ge⟩ := p.support.exists_max_image deg hps
  obtain ⟨νMin, hνMin_mem, hνMin_le⟩ := q.support.exists_min_image deg hqs
  obtain ⟨νMax, hνMax_mem, hνMax_ge⟩ := q.support.exists_max_image deg hqs
  have hcoeff_pos : ∀ α ∈ p.support, ∀ β ∈ q.support, (p * q).coeff (α + β) ≠ 0 := by
    intro α hα β hβ
    have hpos_term : 0 < p.coeff α * q.coeff β := by
      have hp_pos : 0 < p.coeff α := lt_of_le_of_ne (hp α) (Ne.symm (MvPolynomial.mem_support_iff.mp hα))
      have hq_pos : 0 < q.coeff β := lt_of_le_of_ne (hq β) (Ne.symm (MvPolynomial.mem_support_iff.mp hβ))
      exact mul_pos hp_pos hq_pos
    rw [MvPolynomial.coeff_mul]
    have hge : p.coeff α * q.coeff β ≤
        ∑ x ∈ Finset.antidiagonal (α + β), p.coeff x.1 * q.coeff x.2 := by
      refine Finset.single_le_sum (a := (α, β))
        (f := fun x : (Fin n →₀ Nat) × (Fin n →₀ Nat) => p.coeff x.1 * q.coeff x.2)
        (fun x _ => mul_nonneg (hp x.1) (hq x.2)) ?_
      rw [Finset.mem_antidiagonal]
    exact ne_of_gt (lt_of_lt_of_le hpos_term hge)
  have hdeg_add : ∀ α β : Fin n →₀ Nat, deg (α + β) = deg α + deg β := fun α β =>
    map_add (Finsupp.weight (R := Nat) (1 : Fin n → Nat)) α β
  have hmin_eq : deg μMin + deg νMin = d := by
    rw [← hdeg_add]
    exact hmul (hcoeff_pos μMin hμMin_mem νMin hνMin_mem)
  have hmax_eq : deg μMax + deg νMax = d := by
    rw [← hdeg_add]
    exact hmul (hcoeff_pos μMax hμMax_mem νMax hνMax_mem)
  have hμ_le : deg μMin ≤ deg μMax := hμMin_le μMax hμMax_mem
  have hν_le : deg νMin ≤ deg νMax := hνMin_le νMax hνMax_mem
  have hμ_eq : deg μMin = deg μMax := by omega
  have hν_eq : deg νMin = deg νMax := by omega
  refine ⟨deg μMin, deg νMin, hmin_eq, ?_, ?_⟩
  · intro α hα
    have hmem : α ∈ p.support := MvPolynomial.mem_support_iff.mpr hα
    have h1 : deg μMin ≤ deg α := hμMin_le α hmem
    have h2 : deg α ≤ deg μMax := hμMax_ge α hmem
    change deg α = deg μMin
    omega
  · intro β hβ
    have hmem : β ∈ q.support := MvPolynomial.mem_support_iff.mpr hβ
    have h1 : deg νMin ≤ deg β := hνMin_le β hmem
    have h2 : deg β ≤ deg νMax := hνMax_ge β hmem
    change deg β = deg νMin
    omega

private theorem monotone_linearForm_homog_dichotomy {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n a : Nat} {L : LinearForm F n}
    (hLnz : L.toMvPoly ≠ 0) (hhom : L.toMvPoly.IsHomogeneous a) :
    (a = 0 ∧ L.toMvPoly = MvPolynomial.C L.const) ∨
      (a = 1 ∧ L.const = 0 ∧ L.toMvPoly = (HomogLinearForm.mk L.coeffs).toMvPoly) := by
  have hdeg : L.toMvPoly.totalDegree ≤ 1 := totalDegree_linearForm_le_one L
  have ha_le : a ≤ 1 := by
    rw [← hhom.totalDegree hLnz]
    exact hdeg
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hcoeffs : ∀ i : Fin n, L.coeffs i = 0 := by
      intro i
      by_contra hne
      have hcoeff : L.toMvPoly.coeff (Finsupp.single i 1) = L.coeffs i := by
        unfold LinearForm.toMvPoly
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
          MvPolynomial.coeff_sum]
        have h0 : (0 : Fin n →₀ Nat) ≠ Finsupp.single i 1 := by
          intro h
          have := congrArg (fun f : Fin n →₀ Nat => f i) h
          simp at this
        simp only [h0, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
        · intro j _ hji
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne' : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
            intro h
            have := congrArg (fun f : Fin n →₀ Nat => f j) h
            simp [hji] at this
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hdeg1 := hhom (by rw [hcoeff]; exact hne)
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] at hdeg1
      simp at hdeg1
    exact linearForm_toMvPoly_of_isConst hcoeffs
  · right
    have hc0 : L.const = 0 := by
      by_contra hne
      have hcoeff : L.toMvPoly.coeff 0 = L.const := by
        unfold LinearForm.toMvPoly
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
          MvPolynomial.coeff_sum]
        simp only [↓reduceIte]
        have hzero : (∑ i : Fin n, (MvPolynomial.C (L.coeffs i) * MvPolynomial.X i).coeff 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne' : Finsupp.single i 1 ≠ (0 : Fin n →₀ Nat) := by
            intro h
            have := congrArg (fun f : Fin n →₀ Nat => f i) h
            simp at this
          simp [hne']
        rw [hzero, add_zero]
      have hdeg0 := hhom (by rw [hcoeff]; exact hne)
      simp at hdeg0
    refine ⟨rfl, hc0, ?_⟩
    unfold LinearForm.toMvPoly HomogLinearForm.toMvPoly
    rw [hc0, map_zero, zero_add]

private theorem monotone_list_prod_to_homog {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : Nat} :
    ∀ (ls : List (LinearForm F n)) (d : Nat),
      (∀ L ∈ ls, IsMonotoneLinearForm L) →
      (ls.map LinearForm.toMvPoly).prod ≠ 0 →
      (ls.map LinearForm.toMvPoly).prod.IsHomogeneous d →
      ∃ G : HomogProdGate F n d, G.toMvPoly = (ls.map LinearForm.toMvPoly).prod
  | [], d, _, hnz, hhom => by
      simp only [List.map_nil, List.prod_nil] at hnz hhom ⊢
      have hd0 : d = 0 := by
        have h1 : ((1 : MvPolynomial (Fin n) F).coeff 0) ≠ 0 := by simp
        have := hhom h1
        simpa using this.symm
      subst hd0
      refine ⟨⟨1, fun j => Fin.elim0 j⟩, ?_⟩
      simp [HomogProdGate.toMvPoly]
  | L :: tl, d, hls, hnz, hhom => by
      simp only [List.map_cons, List.prod_cons] at hnz hhom ⊢
      have hL_mono := hls L List.mem_cons_self
      have htl_mono : ∀ L' ∈ tl, IsMonotoneLinearForm L' :=
        fun L' hL' => hls L' (List.mem_cons_of_mem _ hL')
      have hpL : PolyNonneg L.toMvPoly := polyNonneg_linearForm hL_mono
      have hptl : PolyNonneg (tl.map LinearForm.toMvPoly).prod :=
        polyNonneg_list_prod _ fun p hp => by
          rcases List.mem_map.mp hp with ⟨L', hL', rfl⟩
          exact polyNonneg_linearForm (htl_mono L' hL')
      have hL_nz : L.toMvPoly ≠ 0 := left_ne_zero_of_mul hnz
      have htl_nz : (tl.map LinearForm.toMvPoly).prod ≠ 0 := right_ne_zero_of_mul hnz
      obtain ⟨a, b, hab, hL_hom, htl_hom⟩ :=
        isHomogeneous_factors_of_polyNonneg_mul hpL hptl hL_nz htl_nz hhom
      obtain ⟨Gtl, hGtl⟩ := monotone_list_prod_to_homog tl b htl_mono htl_nz htl_hom
      rcases monotone_linearForm_homog_dichotomy hL_nz hL_hom with
        ⟨rfl, hL_eq⟩ | ⟨rfl, _, hL_eq⟩
      · have hbd : b = d := by omega
        subst hbd
        refine ⟨⟨L.const * Gtl.coeff, Gtl.factors⟩, ?_⟩
        unfold HomogProdGate.toMvPoly at hGtl ⊢
        rw [map_mul, mul_assoc, hGtl, hL_eq]
      · have hd_eq : b + 1 = d := by omega
        subst hd_eq
        let fs : Fin (b + 1) → HomogLinearForm F n :=
          Fin.cons (α := fun _ => HomogLinearForm F n) ⟨L.coeffs⟩ Gtl.factors
        refine ⟨⟨Gtl.coeff, fs⟩, ?_⟩
        unfold HomogProdGate.toMvPoly at hGtl ⊢
        dsimp only [fs]
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        have htail :
            (∏ i : Fin b,
              (Fin.cons (α := fun _ => HomogLinearForm F n)
                ⟨L.coeffs⟩ Gtl.factors i.succ).toMvPoly) =
            ∏ i : Fin b, (Gtl.factors i).toMvPoly := by
          refine Finset.prod_congr rfl fun i _ => by simp
        rw [htail, ← hL_eq]
        calc MvPolynomial.C Gtl.coeff * (L.toMvPoly * ∏ i : Fin b, (Gtl.factors i).toMvPoly)
            = L.toMvPoly * (MvPolynomial.C Gtl.coeff * ∏ i : Fin b, (Gtl.factors i).toMvPoly) := by
              ring
          _ = L.toMvPoly * (tl.map LinearForm.toMvPoly).prod := by rw [hGtl]

/-- **Monotone Unrestricted Depth-3 Zero-Cancellation Collapse (`monotone_depth3_homog_collapse`):**
Over any ordered field (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`), every monotone
(nonnegative-coefficient) unrestricted `SigmaPiSigma F n` circuit `C` computing a homogeneous
degree-`d` polynomial collapses without any top fan-in increase to a homogeneous circuit
`H : HomogSigmaPiSigma F n d` with `H.eval = C.toMvPoly` and `H.size ≤ C.size`. -/
theorem monotone_depth3_homog_collapse {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n d : Nat} (C : SigmaPiSigma F n)
    (hmono : IsMonotoneDepth3SPS C) (hhom : C.toMvPoly.IsHomogeneous d) :
    ∃ H : HomogSigmaPiSigma F n d, H.eval = C.toMvPoly ∧ H.size ≤ C.size := by
  have haux : ∀ gs : List (Depth3ProdGate F n),
      (∀ G ∈ gs, IsMonotoneProdGate G) →
      (gs.map Depth3ProdGate.toMvPoly).sum.IsHomogeneous d →
      ∃ hs : List (HomogProdGate F n d),
        (hs.map HomogProdGate.toMvPoly).sum = (gs.map Depth3ProdGate.toMvPoly).sum ∧
        hs.length ≤ gs.length := by
    intro gs
    induction gs with
    | nil =>
        intro _ _
        exact ⟨[], rfl, le_refl 0⟩
    | cons G tl ih =>
        intro hgs hsum_hom
        simp only [List.map_cons, List.sum_cons] at hsum_hom ⊢
        have hG_mono := hgs G List.mem_cons_self
        have htl_mono : ∀ G' ∈ tl, IsMonotoneProdGate G' :=
          fun G' hG' => hgs G' (List.mem_cons_of_mem _ hG')
        have hpG : PolyNonneg G.toMvPoly := polyNonneg_prodGate hG_mono
        have hptl : PolyNonneg (tl.map Depth3ProdGate.toMvPoly).sum :=
          polyNonneg_list_sum _ fun p hp => by
            rcases List.mem_map.mp hp with ⟨G', hG', rfl⟩
            exact polyNonneg_prodGate (htl_mono G' hG')
        obtain ⟨hG_hom, htl_hom⟩ := isHomogeneous_of_polyNonneg_add hpG hptl hsum_hom
        obtain ⟨htl_list, htl_eq, htl_len⟩ := ih htl_mono htl_hom
        by_cases hG0 : G.toMvPoly = 0
        · refine ⟨htl_list, ?_, htl_len.trans (Nat.le_succ _)⟩
          rw [hG0, zero_add, htl_eq]
        · unfold Depth3ProdGate.toMvPoly at hG0 hG_hom
          have hc_nz : G.coeff ≠ 0 := fun hc => by
            apply hG0; rw [hc, map_zero, zero_mul]
          have hprod_nz : (G.factors.map LinearForm.toMvPoly).prod ≠ 0 :=
            right_ne_zero_of_mul hG0
          have hprod_hom : (G.factors.map LinearForm.toMvPoly).prod.IsHomogeneous d := by
            intro μ hμ
            apply hG_hom
            rw [MvPolynomial.coeff_C_mul]
            exact mul_ne_zero hc_nz hμ
          obtain ⟨HG, hHG⟩ :=
            monotone_list_prod_to_homog G.factors d hG_mono.2 hprod_nz hprod_hom
          let HG' : HomogProdGate F n d := ⟨G.coeff * HG.coeff, HG.factors⟩
          have hHG'_eq : HG'.toMvPoly = G.toMvPoly := by
            unfold HG' HomogProdGate.toMvPoly Depth3ProdGate.toMvPoly
            rw [map_mul, mul_assoc]
            exact congrArg (MvPolynomial.C G.coeff * ·) hHG
          refine ⟨HG' :: htl_list, ?_, Nat.succ_le_succ htl_len⟩
          simp only [List.map_cons, List.sum_cons, hHG'_eq, htl_eq]
  obtain ⟨hs, hhs_eq, hhs_len⟩ := haux C.gates hmono hhom
  exact ⟨⟨hs⟩, hhs_eq, hhs_len⟩

/-- **Exponential Lower Bound for Monotone Unrestricted Depth-3 Circuits Computing `e_d^{2d}`
(`nw97_monotone_unrestricted_depth3_esym_exp_lb`):**
Over any ordered field `F`, every monotone (nonnegative-coefficient) **unrestricted** depth-3
`ΣΠΣ` circuit computing `esymm (Fin (2 * d)) F d` (`d ≥ 2`) requires top fan-in
`2 ^ (d / 2 - 1) ≤ C.size` (and `2 ^ k ≤ C.size` at `d = 2 * k`), even with arbitrary product
fan-in and affine linear forms. -/
theorem nw97_monotone_unrestricted_depth3_esym_exp_lb {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : Nat} (hd : 2 ≤ d) (C : SigmaPiSigma F (2 * d))
    (hmono : IsMonotoneDepth3SPS C)
    (hC : C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d) :
    2 ^ (d / 2) ≤ 2 * C.size ∧ 2 ^ (d / 2 - 1) ≤ C.size := by
  have hhom : C.toMvPoly.IsHomogeneous d := by
    rw [hC, ← esymmOn_univ]
    exact esymmOn_isHomogeneous Finset.univ d
  obtain ⟨H, hHeval, hHsz⟩ := monotone_depth3_homog_collapse C hmono hhom
  obtain ⟨h1, h2⟩ := nisan_wigderson_esym_half_deg_exp_lb F hd H (hHeval.trans hC)
  exact ⟨h1.trans (Nat.mul_le_mul_left 2 hHsz), h2.trans hHsz⟩

/-- **Exponential Lower Bound for Monotone Unrestricted Depth-3 Circuits Computing `Perm_n`
(`nw97_monotone_unrestricted_depth3_perm_exp_lb`):**
Over any ordered field `F`, every monotone (nonnegative-coefficient) **unrestricted** depth-3
`ΣΠΣ` circuit computing `permPoly F n` requires top fan-in `Nat.choose n (n / 2) ≤ C.size` and
`2 ^ n ≤ (n + 1) * C.size`. -/
theorem nw97_monotone_unrestricted_depth3_perm_exp_lb {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (n : Nat) (C : SigmaPiSigma F (n * n))
    (hmono : IsMonotoneDepth3SPS C) (hC : C.toMvPoly = permPoly F n) :
    Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size := by
  have hhom : C.toMvPoly.IsHomogeneous n := hC ▸ permPoly_isHomogeneous F n
  obtain ⟨H, hHeval, hHsz⟩ := monotone_depth3_homog_collapse C hmono hhom
  obtain ⟨h1, h2⟩ := nisan_wigderson_perm_homog_depth3_exp_lb F n H (hHeval.trans hC)
  exact ⟨h1.trans hHsz, h2.trans (Nat.mul_le_mul_left (n + 1) hHsz)⟩

/-- **Monotone vs. General Arithmetic Separation Bridge (`nw97_monotone_vs_general_arith_bridge`):**
Unifies the depth-3 and unbounded-depth monotone-versus-general algebraic separations over `ℚ`:
1. At depth 3, `e_d^{2d}` (`d ≥ 2`) admits Ben-Or's `O(d²)` non-monotone unrestricted `ΣΠΣ` circuit
   yet requires `2 ^ (d / 2 - 1)` top fan-in for every **monotone** unrestricted `ΣΠΣ` circuit;
2. At depth 3, `Perm_n` requires `Nat.choose n (n / 2)` top fan-in for every monotone unrestricted
   `ΣΠΣ` circuit;
3. At unbounded depth, Jerrum–Snir's rectangle method yields `mVP ⊊ mVNP` (via `permFamily`) and
   `mVP ⊊ VP` (via `arborescenceFamily`). -/
theorem nw97_monotone_vs_general_arith_bridge :
    (∀ d : Nat, 2 ≤ d →
      (∃ C : SigmaPiSigma ℚ (2 * d),
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) ℚ d ∧
        sigmaPiSigmaTotalSize C = (2 * d + 1) ^ 2) ∧
      (∀ C : SigmaPiSigma ℚ (2 * d), IsMonotoneDepth3SPS C →
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) ℚ d →
        2 ^ (d / 2 - 1) ≤ C.size)) ∧
    (∀ (n : Nat) (C : SigmaPiSigma ℚ (n * n)), IsMonotoneDepth3SPS C →
      C.toMvPoly = permPoly ℚ n →
      Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) ∧
    ((∀ F : PolyFamily, InMVP F → InMVNP F) ∧
      ∃ F : PolyFamily, F.IsMonotone ∧ InMVNP F ∧ ¬ InMVP F) ∧
    ((∀ F : PolyFamily, InMVP F → InVP F) ∧
      ∃ F : PolyFamily, F.IsMonotone ∧ InVP F ∧ ¬ InMVP F) := by
  refine ⟨fun d hd => ⟨?_, fun C hmono hC =>
      (nw97_monotone_unrestricted_depth3_esym_exp_lb hd C hmono hC).2⟩,
    fun n C hmono hC => nw97_monotone_unrestricted_depth3_perm_exp_lb n C hmono hC,
    mvp_strict_subset_mvnp, mvp_strict_subset_vp⟩
  obtain ⟨C, hC1, _, _, hC4, _, _, _⟩ := benOr_esym_complete_ub_charZero ℚ (2 * d) d
  exact ⟨C, hC1, hC4⟩

end PNP.NW97Depth3AndMonotoneArithLBTheorem
